// AQW wire protocol: the little that the game client and the server actually say to each other.
// Taken from the live game file (Game3098r27.swf, client version 4.372) rather than guessed:
//   HTTP  POST game.aq.com/game/api/login/now  {user, pass, option:1} -> {login:{sToken,...}, servers:[...]}
//   SOCK  <msg t='sys'><body action='verChk' r='0'><ver v='166'/></body></msg>        -> apiOK
//         <msg t='sys'><body action='login' r='0'><login z='zone_master'>
//           <nick><![CDATA[SPIDER#0001~<user>~4.372]]></nick><pword><![CDATA[<token>]]></pword></login></body></msg>
//         %xt%zm%firstJoin%1%%   then everything else as %xt%zm%<cmd>%<roomId>%<args...>%
// Messages are NUL-terminated. Server replies are either %xt%...% strings or {"t":"xt","b":{"o":{...}}} JSON.
// Since AQW 5.0 (Game4000r1.swf, client 5.01, 2026-10-10) bigger replies come compressed: "Z" + base64(zlib(text)).
'use strict';
const https = require('https');
const fs = require('fs');
const path = require('path');
const { P } = require('../paths');

const CLIENT_TOKEN = 'SPIDER#0001';
const ZONE = 'zone_master';
const CLIENT_VERSION = '5.31';   // fallback only: the server refuses anything older than 5.31; the live value is read from the game SWF
// The live value: Game.as `vParam`, read from the gameversion API + its SWF by resolveClientVersion() (and by the
// updater). CLIENT_VERSION is only the fallback until that check runs; AQW_GAME_VERSION overrides everything.
let clientVersion = validVersion(process.env.AQW_GAME_VERSION) || CLIENT_VERSION;
function validVersion(v) { return /^\d+(?:\.\d+)+$/.test(String(v || '').trim()) ? String(v).trim() : null; }
function setClientVersion(v) { if (validVersion(v)) clientVersion = String(v).trim(); return clientVersion; }
const API_VERSION = '166';
const GAME_VERSION_URL = 'https://game.aq.com/game/api/data/gameversion';
const GAME_FILES_URL = 'https://game.aq.com/game/gamefiles/';
const VERSION_CACHE = path.join(P.ROOT, 'aqw-client-version.json');

function getUrl(url, { timeoutMs = 20000, maxBytes = 128 * 1024 * 1024 } = {}) {
  return new Promise((resolve, reject) => {
    const req = https.get(url, {
      timeout: timeoutMs,
      headers: { 'user-agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) Seraph', referer: 'https://game.aq.com/game/gamefiles/' },
    }, (res) => {
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location) {
        res.resume();
        resolve(getUrl(new URL(res.headers.location, url).toString(), { timeoutMs, maxBytes }));
        return;
      }
      if (res.statusCode !== 200) { res.resume(); reject(new Error(`HTTP ${res.statusCode} for ${url}`)); return; }
      const chunks = [];
      let size = 0;
      res.on('data', (c) => {
        size += c.length;
        if (size > maxBytes) { res.destroy(); reject(new Error(`response too large for ${url}`)); return; }
        chunks.push(c);
      });
      res.on('end', () => resolve(Buffer.concat(chunks)));
      res.on('error', reject);
    });
    req.on('timeout', () => req.destroy(new Error(`timeout fetching ${url}`)));
    req.on('error', reject);
  });
}

// Same reading as Updater.clientVersionOf (Game.as `vParam` in the SWF string pool), kept here so the protocol
// layer has no dependency on the updater/knowledge modules.
function clientVersionOfSwf(swf) {
  const sig = swf.slice(0, 3).toString('latin1');
  const body = sig === 'CWS' ? require('zlib').inflateSync(swf.slice(8)) : sig === 'FWS' ? swf.slice(8) : null;
  if (!body) return null;
  const m = /vParam[\s\S]([0-9]+\.[0-9]+)/.exec(body.toString('latin1'));
  return m ? m[1] : null;
}

let versionInfo = { version: clientVersion, source: 'fallback', checkedAt: 0 };
let versionCheck = null;

// Resolve the game client version the login message must carry. Order: AQW_GAME_VERSION env override, cached
// version for the same SWF, updater.json record for the same SWF, then gameversion JSON -> SWF download -> vParam.
// Never throws: on failure the current (>= 5.31 fallback) version is returned with the error noted.
function resolveClientVersion({ force = false } = {}) {
  const env = validVersion(process.env.AQW_GAME_VERSION);
  if (env) {
    setClientVersion(env);
    versionInfo = { version: env, source: 'env', checkedAt: Date.now() };
    return Promise.resolve({ ...versionInfo });
  }
  const ttl = versionInfo.error ? 60000 : 10 * 60 * 1000;
  if (!force && versionInfo.checkedAt && Date.now() - versionInfo.checkedAt < ttl) return Promise.resolve({ ...versionInfo });
  if (versionCheck) return versionCheck;
  versionCheck = (async () => {
    try {
      const meta = JSON.parse((await getUrl(GAME_VERSION_URL, { timeoutMs: 15000 })).toString('utf8'));
      const sFile = String(meta.sFile || '');
      if (!/^[A-Za-z0-9._-]+\.swf$/.test(sFile)) throw new Error(`gameversion returned no usable sFile (${sFile || 'missing'})`);
      let version = null;
      let source = 'gameversion-swf';
      try {
        const c = JSON.parse(fs.readFileSync(VERSION_CACHE, 'utf8'));
        if (c && c.sFile === sFile && validVersion(c.clientVersion)) { version = validVersion(c.clientVersion); source = 'cache'; }
      } catch (e) { /* first run */ }
      if (!version) {
        try {
          const u = JSON.parse(fs.readFileSync(path.join(P.ROOT, 'updater.json'), 'utf8'));
          if (u && u.game && u.game.sFile === sFile && validVersion(u.game.clientVersion)) { version = validVersion(u.game.clientVersion); source = 'updater-cache'; }
        } catch (e) { /* no updater state */ }
      }
      if (!version) {
        const swf = await getUrl(GAME_FILES_URL + sFile, { timeoutMs: 60000 });
        version = validVersion(clientVersionOfSwf(swf));
        if (!version) throw new Error(`could not read the client version from ${sFile}`);
        try {
          fs.mkdirSync(P.ROOT, { recursive: true });
          fs.writeFileSync(VERSION_CACHE, JSON.stringify({ sFile, clientVersion: version, checkedAt: new Date().toISOString() }));
        } catch (e) { /* cache is optional */ }
      }
      setClientVersion(version);
      versionInfo = { version, source, sFile, checkedAt: Date.now() };
      return { ...versionInfo };
    } catch (e) {
      versionInfo = { version: clientVersion, source: 'fallback', error: e.message, checkedAt: Date.now() };
      return { ...versionInfo };
    } finally {
      versionCheck = null;
    }
  })();
  return versionCheck;
}

function httpPost(url, form, timeoutMs = 20000) {
  return new Promise((resolve, reject) => {
    const body = new URLSearchParams(form).toString();
    const u = new URL(url);
    const req = https.request({
      host: u.host, path: u.pathname + u.search, method: 'POST', timeout: timeoutMs,
      headers: {
        'content-type': 'application/x-www-form-urlencoded',
        'content-length': Buffer.byteLength(body),
        'user-agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/80.0.3987.163 Safari/537.36',
        'x-requested-with': 'ShockwaveFlash/32.0.0.371',
        referer: 'https://game.aq.com/game/gamefiles/',
      },
    }, (res) => {
      let b = '';
      res.setEncoding('utf8');
      res.on('data', (c) => { b += c; });
      res.on('end', () => {
        try { resolve(JSON.parse(b)); } catch (e) { reject(new Error(`login returned ${res.statusCode}: ${b.slice(0, 200)}`)); }
      });
    });
    req.on('timeout', () => req.destroy(new Error('login timed out')));
    req.on('error', reject);
    req.end(body);
  });
}

// Returns { token, username, userId, level, upgradeDays, servers }.
async function login(username, password) {
  const j = await httpPost(`https://game.aq.com/game/api/login/now?ran=${Math.random()}`, { user: username, pass: password, option: 1 });
  const l = j.login || j;
  if (String(l.bSuccess) !== '1') throw new Error(`login failed: ${l.sMsg || l.message || 'unknown reason'}`);
  return {
    token: l.sToken, username: l.unm || username, userId: l.userid, level: l.iLevel,
    upgradeDays: l.iUpgDays, email: l.strEmail, servers: j.servers || l.servers || [],
  };
}

// The public server list (no account needed): who is online and how full. Shared by every character for 4 s, so the
// wait for a seat on a full Artix polls it every 5 s without logging in each time (hub.reconnect).
let serversCache = null;
function servers(timeoutMs = 10000) {
  if (serversCache && Date.now() - serversCache.at < 1500) return serversCache.p;
  const p = new Promise((resolve, reject) => {
    const req = https.get('https://game.aq.com/game/api/data/servers', { timeout: timeoutMs, headers: { 'user-agent': 'Mozilla/5.0', referer: 'https://game.aq.com/game/gamefiles/' } }, (res) => {
      let b = '';
      res.setEncoding('utf8');
      res.on('data', (c) => { b += c; });
      res.on('end', () => { try { resolve(JSON.parse(b)); } catch (e) { reject(new Error(`server list returned ${res.statusCode}`)); } });
    });
    req.on('timeout', () => req.destroy(new Error('server list timed out')));
    req.on('error', reject);
  });
  serversCache = { at: Date.now(), p };
  p.catch(() => { serversCache = null; });
  return p;
}

const verChk = () => `<msg t='sys'><body action='verChk' r='0'><ver v='${API_VERSION}' /></body></msg>`;
const loginMsg = (username, token) => `<msg t='sys'><body action='login' r='0'><login z='${ZONE}'>`
  + `<nick><![CDATA[${CLIENT_TOKEN}~${username}~${clientVersion}]]></nick><pword><![CDATA[${token}]]></pword></login></body></msg>`;
const xt = (cmd, args, room) => `%xt%zm%${cmd}%${room}%${args.map((a) => (a === undefined || a === null ? '' : String(a))).join('%')}%`;

// AQW 5.0 compresses bigger server messages: "Z" + base64(zlib(utf8 text)). The game unpacks them before anything
// else reads them (SmartFoxClient.handleMessage -> unpack), so parse() does too. Every login stalled for a day
// (2026-10-10) because loadPrefs, moveToArea and loadInventoryBig came this way and parse() called them 'bad'.
// A message that does not inflate is passed on unchanged, as Skua 1.4.5.0's CaptureProxy does.
const UNPACK_MAX = 16 * 1024 * 1024;
function unpack(msg) {
  if (typeof msg !== 'string' || msg[0] !== 'Z' || msg.length < 9) return msg;
  try {
    return require('zlib').inflateSync(Buffer.from(msg.slice(1), 'base64'), { maxOutputLength: UNPACK_MAX }).toString('utf8');
  } catch (e) { return msg; }
}

// Splits a server message into something usable: {kind:'json'|'xt'|'sys', cmd, args, data}.
function parse(msg) {
  msg = unpack(msg);
  if (msg[0] === '{') {
    let o;
    try { o = JSON.parse(msg); } catch (e) { return { kind: 'bad', raw: msg }; }
    const data = o.b && o.b.o ? o.b.o : o;
    return { kind: 'json', cmd: data.cmd || null, data, room: o.b && o.b.r };
  }
  if (msg[0] === '%') {
    const p = msg.split('%').filter((x, i) => i > 0);   // ['xt', cmd, room, ...args, '']
    if (p[p.length - 1] === '') p.pop();
    return { kind: 'xt', cmd: p[1], room: Number(p[2]), args: p.slice(3) };
  }
  if (msg[0] === '<') {
    const action = /action='([^']+)'/.exec(msg);
    const room = /<body[^>]*r='(-?\d+)'/.exec(msg);
    return { kind: 'sys', cmd: action ? action[1] : null, room: room ? Number(room[1]) : null, raw: msg };
  }
  return { kind: 'bad', raw: msg };
}

module.exports = { login, servers, httpPost, verChk, loginMsg, xt, parse, unpack, CLIENT_VERSION, CLIENT_TOKEN, ZONE, setClientVersion, clientVersion: () => clientVersion, resolveClientVersion, clientVersionOfSwf };

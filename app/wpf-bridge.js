// WPF bridge: one AQW character for a Skua.App.WPF window.
//
// The WPF process is Skua.Core + Skua.WPF (the "host" side of Seraph's JSON line protocol). This process is the
// Node side: one HeadlessClient + the SwfWorld model, with SkuaEngine in externalHost mode doing the same Flash-call
// answering, packet forwarding and state revisions/mirror as the normal Seraph engine.
//
//   WPF -> bridge  {"t":"c","i":7,"f":"getGameObject","a":["world.strFrame"]}   a Flash call
//   bridge -> WPF  {"t":"r","i":7,"v":"\"Enter\""}                              its answer
//   bridge -> WPF  {"t":"f","f":"pext","a":["{...}"]}                           a Flash callback
//   WPF -> bridge  {"t":"cmd","i":8,"op":"login","username":"...","password":"...","server":"Twilly"}
//   bridge -> WPF  {"t":"ev","e":"ready","d":{...}} / {"t":"log","k":"...","m":"..."}
//
// Passwords and raw login frames are never logged or echoed back. The bridge runs no Hub, brain or autopilot: the
// WPF window is a single manual account by construction.
'use strict';
const path = require('path');
const readline = require('readline');
const { P } = require('./lib/paths');
const { HeadlessClient } = require('./lib/net/headless');
const protocol = require('./lib/net/protocol');
const { SkuaEngine } = require('./lib/skua/engine');

const out = process.stdout;
const send = (o) => { try { if (out.writable !== false) out.write(JSON.stringify(o) + '\n'); } catch (e) { /* WPF is gone */ } };
const log = (kind, msg) => send({ t: 'log', k: kind, m: String(msg) });
const event = (name, data) => send({ t: 'ev', e: name, d: data });

let client = null;
let engine = null;
let loginBusy = false;
let exiting = false;

// Pending drops as the server offered them (dropItem) until picked up (getDrop), rejected locally or cleared by a
// map change/logout. Keyed by ItemID; only IDs present at the moment of a reject are removed, so a drop that arrives
// afterwards (even with the same item ID) is never swallowed by an older reject.
const pendingDrops = new Map();

function emitRejected(ids) {
  if (!ids.length) return;
  send({ t: 'f', f: 'dropsRejected', a: ids, k: 'c' });
}

function rejectAllPending(reason) {
  if (!pendingDrops.size) return;
  const ids = [...pendingDrops.keys()];
  pendingDrops.clear();
  emitRejected(ids);
  log('debug', `drops: cleared ${ids.length} pending drop(s) locally (${reason})`);
}

// skua.swf's rejectExcept receives the comma-separated names to KEEP (ScriptDrop.RejectExceptCore) and closes the
// popup of every other drop. Headless has no popup and no server reject packet, so close them in this pending list
// and tell WPF which item IDs to forget; the server's drops simply expire on their own.
function rejectExcept(keepCsv) {
  const keep = new Set(String(keepCsv || '').split(',').map((s) => s.trim().toLowerCase()).filter(Boolean));
  const rejected = [];
  for (const [id, d] of [...pendingDrops.entries()]) {
    const name = String(d.name || '').trim().toLowerCase();
    if (!name || !keep.has(name)) {
      rejected.push(id);
      pendingDrops.delete(id);
    }
  }
  emitRejected(rejected);
  if (rejected.length)
    log('debug', `drops: closed ${rejected.length} pending drop(s) locally (no server reject packet in headless)`);
  return 'true';
}

// UI Reject: close exactly one pending drop by item ID (no name ambiguity when two drops share a name).
function rejectDropById(rawId) {
  const id = Number(rawId);
  if (!Number.isFinite(id) || !pendingDrops.has(id)) return 'false';
  pendingDrops.delete(id);
  emitRejected([id]);
  log('debug', `drops: closed 1 pending drop locally by id ${id} (no server reject packet in headless)`);
  return 'true';
}

function trackPacket(p) {
  if (!p || p.kind !== 'json' || !p.data) return;
  const d = p.data;
  if (d.cmd === 'dropItem' && d.items && typeof d.items === 'object') {
    for (const [key, it] of Object.entries(d.items)) {
      if (!it) continue;
      const id = Number(it.ItemID !== undefined ? it.ItemID : key);
      if (!Number.isFinite(id)) continue;
      const prev = pendingDrops.get(id);
      const name = typeof it.sName === 'string' && it.sName ? it.sName : (prev && prev.name) || '';
      const add = Number(it.iQty || 0);
      pendingDrops.set(id, { id, name, qty: (prev ? prev.qty : 0) + (add > 0 ? add : prev ? 0 : 1) });
    }
  } else if (d.cmd === 'getDrop') {
    if (Number(d.bSuccess) === 1 && d.ItemID !== undefined)
      pendingDrops.delete(Number(d.ItemID));
  } else if (d.cmd === 'moveToArea') {
    rejectAllPending('map change');
  }
}

function snapshot() {
  const w = (client && ((client.swf && client.swf.w) || client.w)) || null;
  const classes = {};
  try {
    const avatars = (client && client.swf && client.swf.w && client.swf.w.avatars) || {};
    for (const avt of Object.values(avatars)) {
      const o = avt && avt.objData;
      if (o && o.strUsername && o.strClassName)
        classes[String(o.strUsername).toLowerCase()] = o.strClassName;
    }
  } catch (e) { /* class names are optional decoration */ }
  const party = (client && client.w && client.w.partyMembers) || (w && w.partyMembers) || [];
  return {
    connected: !!(client && client.state && client.state.loaded),
    username: (client && client.login && client.login.username)
      || (client && w && w.myAvatar && w.myAvatar.objData && w.myAvatar.objData.strUsername) || '',
    serverName: (client && client.serverName) || '',
    mapName: (w && w.strMapName) || '',
    cell: (w && w.strFrame) || '',
    pad: (w && w.strPad) || '',
    partyMembers: party.map((x) => String(x).toLowerCase()),
    classes,
  };
}

function wireClient(c) {
  c.on('sfs', (p) => { try { trackPacket(p); } catch (e) { log('debug', `drop tracking: ${e.message}`); } });
  c.on('loaded', () => {
    // Skua.Core's ScriptInterface starts its timer on the 'loaded' Flash callback (and SkuaStartupHandler starts
    // a --run-script script then). Seraph's headless host gets the equivalent via the 'loaded' command.
    send({ t: 'f', f: 'loaded', a: [] });
    event('status', snapshot());
  });
  c.on('disconnected', () => {
    rejectAllPending('disconnect');
    log('state', 'disconnected');
    event('status', snapshot());
  });
  c.on('loginFailed', (raw) => {
    const msg = String(raw || '').replace(/%/g, ' ').trim().slice(0, 200);
    log('error', `login refused by the game server${msg ? `: ${msg}` : ''}`);
    event('status', snapshot());
  });
  c.on('dead', (d) => log('error', `connection dead: nothing from the server for ${d && d.silentSec} s`));
  c.on('multiLogin', () => log('state', 'logged in somewhere else'));
  c.on('server', (text) => log('state', String(text).slice(0, 300)));
}

function slug(s) {
  return String(s || 'wpf').toLowerCase().replace(/[^a-z0-9._-]+/g, '_').replace(/^_+|_+$/g, '') || 'wpf';
}

async function startLogin(username, password, server) {
  if (loginBusy) throw new Error('a login is already in progress');
  const user = String(username || '').trim();
  if (!user || !password) throw new Error('username and password are required');
  loginBusy = true;
  try {
    if (engine) { try { engine.dispose(); } catch (e) { /* old bridge */ } engine = null; }
    if (client) { try { client.removeAllListeners(); client.disconnect(); } catch (e) { /* old client */ } client = null; }
    pendingDrops.clear();
    const acc = { id: `wpf-${slug(user)}`, username: user, label: user };
    const c = new HeadlessClient(acc, { server: server ? String(server) : undefined });
    const e = new SkuaEngine(c, { externalHost: true, io: { output: out }, answers: { yesno: false } });
    client = c;
    engine = e;
    e.on('log', (line) => { if (line && line.msg !== undefined) log(line.kind || 'debug', line.msg); });
    wireClient(c);
    await e.start();
    const info = await c.scriptLogin(user, password);
    c.swf.setLogin(info, password);
    c.login = info;
    c.w.myAvatar.objData.strUsername = info.username;
    const s = c.pickServer(info.servers || []);
    if (!s) throw new Error('no game server is online');
    c.serverName = s.sName;
    c.swf.setServer(s);
    const vinfo = await protocol.resolveClientVersion();
    log('state', `AQW client version ${vinfo.version} (${vinfo.source}${vinfo.sFile ? `, ${vinfo.sFile}` : ''}${vinfo.error ? `; fallback: ${vinfo.error}` : ''})`);
    log('state', `connecting as ${info.username} on ${s.sName} (${s.iCount}/${s.iMax}, ${(info.servers || []).length} servers)`);
    await c.connect(s, info);
    log('state', `connected as ${info.username} on ${s.sName}`);
    event('status', snapshot());
    return { ok: true, username: info.username, server: s.sName };
  } catch (err) {
    const msg = (err && err.message) || String(err);
    log('error', `login failed: ${msg}`);
    event('status', snapshot());
    throw err;
  } finally {
    loginBusy = false;
  }
}

function logout() {
  try { if (client) client.disconnect(); } catch (e) { /* already gone */ }
  rejectAllPending('logout');
  event('status', snapshot());
  return { ok: true };
}

function shutdown(code) {
  if (exiting) return;
  exiting = true;
  try { if (engine) engine.dispose(); } catch (e) { /* going away */ }
  try { if (client) client.disconnect(); } catch (e) { /* going away */ }
  try { if (rl) rl.close(); } catch (e) { /* going away */ }
  setTimeout(() => process.exit(code), 150);
}

let rl = null;

async function onCommand(m) {
  const id = m.i;
  const reply = (v) => { if (id !== undefined) send({ t: 'r', i: id, v }); };
  try {
    switch (m.op) {
      case 'login': reply(await startLogin(m.username, m.password, m.server)); return;
      case 'logout': reply(logout()); return;
      case 'snapshot': reply(snapshot()); return;
      case 'exit': reply({ ok: true }); shutdown(0); return;
      default: reply({ error: `unknown op '${String(m.op)}'` });
    }
  } catch (e) {
    reply({ error: (e && e.message) || String(e) });
  }
}

function main() {
  rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
  rl.on('line', (line) => {
    if (!line) return;
    let m;
    try { m = JSON.parse(line); } catch (e) { log('debug', 'unreadable line from WPF'); return; }
    if (m.t === 'cmd') { onCommand(m); return; }
    if (m.t !== 'c') return;
    if (m.f === 'rejectExcept') {
      send({ t: 'r', i: m.i, v: rejectExcept(m.a && m.a.length ? m.a[0] : '') });
      return;
    }
    if (m.f === 'rejectDropById') {
      send({ t: 'r', i: m.i, v: rejectDropById(m.a && m.a.length ? m.a[0] : -1) });
      return;
    }
    if (m.f === 'getBridgeSnapshot') {
      send({ t: 'r', i: m.i, v: JSON.stringify(snapshot()) });
      return;
    }
    if (!engine) {
      // Before the first login the WPF process may poll a few state checks; answer those quietly instead of logging
      // an error every tick, and report anything else as an ordinary Flash error.
      let v = { error: 'bridge is not connected yet' };
      if (m.f === 'isNull' || m.f === 'isNullS') v = 'true';
      else if (m.f === 'isLoggedIn' || m.f === 'isKicked') v = 'false';
      send({ t: 'r', i: m.i, v });
      return;
    }
    engine.onLine(line);
  });

  rl.on('close', () => shutdown(0));
  process.on('SIGTERM', () => shutdown(0));
  process.on('SIGINT', () => shutdown(0));
  out.on('error', () => shutdown(0));
  process.on('uncaughtException', (e) => {
    const msg = (e && e.message) || String(e);
    log('error', `bridge crash: ${msg}`);
    event('error', { message: msg });
  });
  process.on('unhandledRejection', (e) => {
    log('error', `bridge rejection: ${(e && e.message) || e}`);
  });

  // Build the live script-fix set once at startup; WPF points SERAPH_FIXES_DIR at fixesDir before compiling scripts.
  let fixesDir = null;
  let fixesError = null;
  try {
    const scriptfix = require('./lib/scriptfix');
    try { scriptfix.refresh({ scriptsDir: P.SCRIPTS }); } catch (e) {
      fixesError = e.message;
      log('error', `script fixes refresh failed: ${e.message}`);
    }
    fixesDir = scriptfix.engineDir();
  } catch (e) {
    fixesError = e.message;
    log('error', `script fixes unavailable: ${e.message}`);
  }
  event('ready', { fixesDir, scriptsDir: P.SCRIPTS, root: P.ROOT, app: P.APP, error: fixesError });
  log('state', `bridge ready (root ${P.ROOT}, scripts ${P.SCRIPTS})`);
}

if (require.main === module) main();

module.exports = { snapshot, rejectExcept, rejectDropById, trackPacket, pendingDrops, _setClientForTest: (c) => { client = c; } };

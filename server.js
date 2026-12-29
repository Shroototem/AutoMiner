#!/usr/bin/env node
// AutoMiner server: the brain of a swarm of CC:Tweaked mining turtles, plus
// the 3D web viewer and remote control. No dependencies.
//
// Turtles run a tiny agent (turtle/agent.lua) that connects here over a
// websocket and executes the commands it's sent. Mapping, path planning,
// mining, fuel, unloading and swarm coordination all happen in this process.
//
//   npm start                      then open http://localhost:8765
//   node server.js --port 9000 --data ./data
//   node server.js --public my.domain   the address turtles on a remote Minecraft server use
//                                  (same port; from outside only turtles get in, not the viewer)
// The modpack folder that block images come from is "modpack" in config/global.jsonc.
"use strict";
const fs = require("fs");
const os = require("os");
const path = require("path");
const http = require("http");
const zlib = require("zlib");
const createAssets = require("./lib/assets");
const createCatalog = require("./lib/catalog");
const ws = require("./lib/ws");
const { World } = require("./lib/world");
const { Cells } = require("./lib/fluids");
const { Config } = require("./lib/config");
const { Fleet } = require("./lib/fleet");
const gzipAsync = (buf, opts) => new Promise((res, rej) => zlib.gzip(buf, opts, (e, out) => (e ? rej(e) : res(out))));

// ------------------------------------------------------------------ options
const LODESTONE = path.join(os.homedir(), ".local/share/lodestone");
const opt = {
  port: 8765,
  instance: "", // modpack folder; normally "modpack" in config/global.jsonc
  vanilla: "",  // Minecraft jar; normally found from the modpack's version
  data: path.join(__dirname, "data"),
  config: path.join(__dirname, "config"),
  public: "", // address turtles on a remote Minecraft server use to reach this machine ("" = this machine only)
};
const LOCAL = path.join(__dirname, "local.json"); // options for this machine only (not in git), like { "public": "my.domain" }
if (fs.existsSync(LOCAL)) Object.assign(opt, JSON.parse(fs.readFileSync(LOCAL, "utf8")));
for (let i = 2; i < process.argv.length; i += 2) {
  const k = process.argv[i].replace(/^--/, "");
  if (!(k in opt)) { console.error(`unknown option --${k} (use: ${Object.keys(opt).map((o) => "--" + o).join(" ")})`); process.exit(1); }
  opt[k] = k === "port" ? Number(process.argv[i + 1]) : process.argv[i + 1];
}
const HERE = __dirname;
const config = new Config(opt.config);
if (!opt.instance) opt.instance = String(config.globalCfg.modpack || "").trim().replace(/^~(?=\/)/, os.homedir());
if (!fs.existsSync(path.join(opt.instance, "mods"))) console.warn(`WARNING: no mods folder in "${opt.instance}": check "modpack" in config/global.jsonc`);
if (!opt.vanilla) opt.vanilla = findVanilla(opt.instance);
// The launcher's jar for the Minecraft version that most of the pack's mod files name.
function findVanilla(instance) {
  const versions = path.join(LODESTONE, "meta/versions");
  const list = (d) => { try { return fs.readdirSync(d); } catch { return []; } };
  const mods = list(path.join(instance, "mods"));
  let best = "", most = 0;
  for (const v of list(versions)) {
    const jar = path.join(versions, v, `${v}.jar`);
    if (!/^[\d.]+$/.test(v) || !fs.existsSync(jar)) continue;
    const re = new RegExp(`(?<![\\d.])${v.replace(/\./g, "\\.")}(?!\\d|\\.\\d)`);
    const n = mods.filter((f) => re.test(f)).length;
    if (n > most) { most = n; best = jar; }
  }
  return best;
}
fs.mkdirSync(opt.data, { recursive: true });
const readBuf = (p) => { try { return fs.readFileSync(p); } catch { return null; } };

console.log(`block images from: ${opt.instance}  (Minecraft ${path.basename(opt.vanilla, ".jar") || "version not found"})`);
// The NeoForge/Forge jar for the same Minecraft version (1.21.1 -> neoforge-21.1.x), if the launcher has one.
function findLoader(vanilla) {
  const v = path.basename(vanilla, ".jar"), dir = path.join(LODESTONE, "meta/libraries");
  let files = [];
  try { files = fs.readdirSync(dir).sort(); } catch {}
  const hit = v && files.filter((f) => /-universal\.jar$/.test(f) && (f.startsWith(`neoforge-${v.replace(/^1\./, "")}.`) || f.startsWith(`forge-${v}-`))).pop();
  return hit ? path.join(dir, hit) : "";
}
const assets = createAssets(opt.instance, opt.vanilla, findLoader(opt.vanilla));
const catalog = createCatalog(assets);
console.log(`${catalog.blocks} blocks and ${catalog.items} items in the pack`);
const world = new World(path.join(opt.data, "world"));

// ------------------------------------------------------------------ live push (server-sent events)
const clients = new Set();
const sse = (event, text) => `event: ${event}\ndata: ${text}\n\n`;
function broadcast(event, data) { sendAll(event, JSON.stringify(data)); }
function sendAll(event, text) { const m = sse(event, text); for (const c of clients) c.write(m); }

const pendingCells = new Map(); // dim -> Cells(pid)
let palFrom = null;
let cellTimer = null;
function flushCells() {
  cellTimer = null;
  if (palFrom !== null) {
    broadcast("palette", { from: palFrom, entries: world.palette.slice(palFrom) });
    palFrom = null;
  }
  for (const [d, cells] of pendingCells) {
    const flat = [];
    for (const s of cells.secs.values()) {
      for (const [i, pid] of s) flat.push(s.x + (i & 15), s.y + (i >> 8), s.z + ((i >> 4) & 15), pid);
    }
    if (flat.length) broadcast("cells", { d, c: flat });
  }
  pendingCells.clear();
}
world.onChange((kind, d, x, y, z, pid) => {
  if (!clients.size) return;
  if (kind !== "cell") { if (palFrom === null || d < palFrom) palFrom = d; }
  else {
    let a = pendingCells.get(d);
    if (!a) { a = new Cells(); pendingCells.set(d, a); }
    a.set(x, y, z, pid); // (only what it became last, zero string keys)
  }
  if (!cellTimer) cellTimer = setTimeout(flushCells, 80);
});

const pendingLogs = [];
let logTimer = null;
function flushLogs() {
  logTimer = null;
  if (!pendingLogs.length) return;
  const batch = pendingLogs.splice(0, pendingLogs.length);
  if (clients.size) broadcast("logs", batch);
}

const botsNew = new Set(), botSent = new Map(); // turtles with news, and id -> what the page was told last
let botTimer = null;
function sameValue(k, a, b) {
  if (a === b) return true;
  if (!a || !b || typeof a !== "object" || typeof b !== "object") return false;
  if (k === "pos") return a.x === b.x && a.y === b.y && a.z === b.z && a.f === b.f;
  if (k === "stats") return a.ores === b.ores && a.dug === b.dug && a.moves === b.moves && a.trips === b.trips && a.delivered === b.delivered && a.lava === b.lava && a.filled === b.filled;
  if (k === "tools") return a.left === b.left && a.right === b.right;
  if (k === "chest") return a.x === b.x && a.y === b.y && a.z === b.z;
  if (k === "inv") {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      const x = a[i], y = b[i];
      if (x === y) continue;
      if (!x || !y || x.name !== y.name || x.count !== y.count) return false;
    }
    return true;
  }
  if (k === "levels") {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }
  if (k === "misplaced") return a.ad === b.ad && a.found === b.found && a.gps === b.gps;
  return JSON.stringify(a) === JSON.stringify(b);
}
// What changed since the last time. A route is sent once, after that only how far along it is (`step`).
function news(bot) {
  const s = snapshot(bot), was = botSent.get(bot.id), out = { id: bot.id }, now = {}, r = bot.route;
  let any = false;
  delete s.route;
  if (s.online) delete s.lastSeen; // (only shown for one that's offline)
  s.stats = { ...s.stats };
  for (const k in s) { now[k] = s[k]; if (!was || !sameValue(k, s[k], was.s[k])) { if (k !== "id") any = true; out[k] = s[k]; } }
  if (was && was.route === r) { now.step = was.len - r.length; if (now.step !== was.step) { out.step = now.step; any = true; } } else { out.route = r; now.step = out.step = 0; any = true; }
  botSent.set(bot.id, { s: now, route: r, len: was && was.route === r ? was.len : r.length, step: now.step });
  return any ? out : null;
}
function flushBots() {
  botTimer = null;
  const list = [];
  for (const b of botsNew) { const n = news(b); if (n) list.push(n); }
  botsNew.clear();
  if (list.length) broadcast("bots", list);
}
function snapshot(bot) {
  const s = bot.snapshot();
  s.jobsLeft = fleet.jobsLeft(bot);
  s.agentLatest = agentVersion();
  return s;
}
const fleet = new Fleet({
  world, config, dataDir: opt.data,
  onBot: (bot) => {
    if (!clients.size) return;
    botsNew.add(bot);
    if (!botTimer) botTimer = setTimeout(flushBots, 120);
  },
  onLog: (bot, line) => {
    if (!clients.size) return;
    pendingLogs.push({ id: bot.id, line });
    if (pendingLogs.length >= 64) { clearTimeout(logTimer); flushLogs(); }
    else if (!logTimer) logTimer = setTimeout(flushLogs, 150);
  },
  updateAgent: (bot) => runCommand(bot, "update", {}),
  modpack: opt.instance,
  onFind: () => broadcast("missing", fleet.finder.state()),
  onRemove: (id) => { for (const b of botsNew) if (b.id === id) botsNew.delete(b); botSent.delete(id); broadcast("botgone", { id }); },
});
setInterval(() => { world.flushAsync().catch((e) => console.error("map save failed:", e.message)); }, 3000).unref();
setInterval(() => { for (const c of clients) c.write(": ping\n\n"); }, 20000).unref();
config.onChange(() => broadcast("config", {}));

// ------------------------------------------------------------------ turtle installer
const agentSrc = () => fs.readFileSync(path.join(HERE, "turtle", "agent.lua"), "utf8");
let agentVer = 0, agentRead = -1e9; // (asked for with every status update: read again after 5 seconds)
function agentVersion() {
  if (performance.now() - agentRead > 5000) { agentRead = performance.now(); agentVer = Number((agentSrc().match(/local VERSION = (\d+)/) || [])[1]) || 0; }
  return agentVer;
}
function installLua(base) {
  return `-- AutoMiner agent installer
local base = ${JSON.stringify(base)}
print("Installing AutoMiner agent from " .. base)
local r, err = http.get(base .. "/agent.lua")
if not r then error("download failed: " .. tostring(err), 0) end
local code = r.readAll()
r.close()
local h = fs.open("/agent.lua", "w")
h.write(code)
h.close()
if fs.exists("/startup.lua") then
  local s = fs.open("/startup.lua", "r")
  local old = s.readAll()
  s.close()
  if not old:find("agent.lua", 1, true) then
    if fs.exists("/startup.old.lua") then fs.delete("/startup.old.lua") end
    fs.move("/startup.lua", "/startup.old.lua")
    print("Old startup.lua kept as startup.old.lua")
  end
end
h = fs.open("/startup.lua", "w")
h.write('shell.run("/agent.lua")\\n')
h.close()
print("Done. Starting the agent (it also starts on boot)...")
shell.run("/agent.lua")
`;
}

// ------------------------------------------------------------------ public access (--public)
// Turtles on a remote Minecraft server use the same port. From outside, only the installer, the
// agent and the turtle websocket answer; the viewer and its API are for this machine only.
const LOCAL_BASE = `http://127.0.0.1:${opt.port}`;
const isLocal = (req) => /^(::ffff:)?127\.|^::1$/.test(req.socket.remoteAddress || "");
if (opt.public && !/^[A-Za-z0-9.-]+(:\d+)?$/.test(opt.public)) { console.error("--public needs host or host:port"); process.exit(1); }
const publicBase = opt.public && `http://${opt.public}${opt.public.includes(":") ? "" : ":" + opt.port}`;
const installCmd = () => `wget run ${publicBase || LOCAL_BASE}/install.lua`;

// ------------------------------------------------------------------ commands
async function runCommand(bot, cmd, args) {
  switch (cmd) {
    case "lua": {
      const r = await bot.exec([["lua", String(args.code || "")]]);
      const [ok, out] = r[0] || [false, "no answer"];
      return { ok, output: out == null ? "" : String(out) };
    }
    case "setpos": {
      const { x, y, z } = args;
      const f = typeof args.f === "number" ? args.f : { n: 0, e: 1, s: 2, w: 3 }[String(args.f || "n")[0].toLowerCase()];
      if (![x, y, z, f].every(Number.isFinite)) throw new Error("need x, y, z and facing");
      bot.command("halt");
      await bot.setPos(Math.round(x), Math.round(y), Math.round(z), f);
      return { ok: true, output: "position set; press Start to mine" };
    }
    case "refuel": {
      const out = await bot.refuelNow(Number(args.target));
      return { ok: !/^no fuel/.test(out), output: out };
    }
    case "fillup": { // the Refuel button: go after fuel until it's 99% full ({ stop: true }: never mind)
      if (!args.stop && bot.full()) return { ok: true, output: Number.isFinite(bot.fuelLimit) ? `already ${bot.fuelPct()}% full` : "this turtle has unlimited fuel" };
      if (bot.lost) return { ok: false, output: "nobody knows where it is. Click Find missing, or set its position" };
      bot.command("fillup", args);
      return { ok: true, output: args.stop ? "stopped refuelling" : `refuelling until it's 99% full (now ${bot.fuelPct()}%)` };
    }
    case "dry": { // the Remove water button ({ stop: true }: never mind)
      if (bot.lost) return { ok: false, output: "nobody knows where it is. Click Find missing, or set its position" };
      bot.command("dry", args);
      return { ok: true, output: args.stop ? "stopped removing water" : "removing water" };
    }
    case "survey": { // the Survey mode button ({ stop: true }: never mind)
      if (bot.lost) return { ok: false, output: "nobody knows where it is. Click Find missing, or set its position" };
      bot.command("survey", args);
      return { ok: true, output: args.stop ? "stopped the survey" : "surveying the mining area" };
    }
    case "update": { // install the latest agent on the turtle and restart it
      const url = `http://${(bot.sock && bot.sock.req.headers.host) || `127.0.0.1:${opt.port}`}/agent.lua`; // the way this turtle reached us
      const from = bot.agentVer, to = agentVersion();
      bot.log(1, `updating the agent (v${from} -> v${to})`);
      const [ok, out] = (await bot.exec([["update", url]]))[0] || [false, "no answer"];
      return { ok, output: ok ? `updating v${from} -> v${to}, rebooting` : String(out) };
    }
    default:
      bot.command(cmd, args);
      return { ok: true, output: { start: "started", home: "going home, will stop there", halt: "halted", pause: "pausing",
        resume: "resumed", goto: "moving" }[cmd] || "ok" };
  }
}

// config for the viewer (functions stripped)
function plainConfig(c) {
  const out = {};
  for (const [k, v] of Object.entries(c)) if (typeof v !== "function" && k !== "match") out[k] = v;
  return out;
}

// ------------------------------------------------------------------ HTTP
function send(res, code, body, type = "application/json", cache = false) {
  if (!Buffer.isBuffer(body) && typeof body !== "string") body = JSON.stringify(body);
  res.writeHead(code, { "Content-Type": type, "Cache-Control": cache ? "max-age=86400" : "no-store" });
  res.end(body);
}
async function readJson(req) {
  let raw = "";
  for await (const chunk of req) raw += chunk;
  return JSON.parse(raw || "{}");
}
const validId = (id) => /^[a-z0-9_.-]+:[a-z0-9_./-]+$/.test(id);

const server = http.createServer(async (req, res) => {
  if (!isLocal(req) && !(req.method === "GET" && (req.url === "/install.lua" || req.url === "/agent.lua"))) return send(res, 404, "not found", "text/plain");
  const u = new URL(req.url, "http://localhost");
  const p = u.pathname;
  if (req.method === "POST") {
    // Only this page may send commands: other websites can't set a JSON content type
    // without a CORS preflight (which is never answered), and their Origin won't match.
    const origin = req.headers.origin;
    if (!String(req.headers["content-type"] || "").startsWith("application/json") ||
        (origin && origin !== `http://${req.headers.host}`)) return send(res, 403, { error: "forbidden" });
  }
  try {
    if (req.method === "GET" && (p === "/" || p === "/index.html")) {
      return send(res, 200, readBuf(path.join(HERE, "index.html")), "text/html; charset=utf-8");
    }
    if (req.method === "GET" && p === "/install.lua") {
      return send(res, 200, installLua(`http://${req.headers.host}`), "text/plain; charset=utf-8");
    }
    if (req.method === "GET" && p === "/agent.lua") {
      return send(res, 200, agentSrc().replace("__URL__", `ws://${req.headers.host}/turtle`), "text/plain; charset=utf-8");
    }
    if (req.method === "GET" && p === "/api/install") return send(res, 200, { cmd: installCmd() });
    if (req.method === "GET" && p === "/api/events") {
      res.writeHead(200, { "Content-Type": "text/event-stream", "Cache-Control": "no-store", Connection: "keep-alive" });
      res.write("retry: 1000\n\n");
      clients.add(res);
      botSent.clear(); // (a new page knows what "hello" says, not what was sent before)
      req.on("close", () => clients.delete(res));
      res.write(sse("hello", JSON.stringify({
        palette: world.palette, defaultDim: config.globalCfg.dimension || "overworld",
        bots: [...fleet.bots.values()].map(snapshot), missing: fleet.finder.state(),
        logs: Object.fromEntries([...fleet.bots.values()].map((b) => [b.id, b.logs.slice(-150)])),
      })));
      return;
    }
    if (req.method === "GET" && p === "/api/world.bin") {
      const d = String(u.searchParams.get("d") || "overworld");
      const gz = await gzipAsync(world.encode(d), { level: 4 });
      res.writeHead(200, { "Content-Type": "application/octet-stream", "Content-Encoding": "gzip", "Cache-Control": "no-store" });
      return res.end(gz);
    }
    if (req.method === "GET" && p === "/api/bots") return send(res, 200, [...fleet.bots.values()].map(snapshot));
    if (req.method === "GET" && p === "/api/log") {
      const b = fleet.bots.get(Number(u.searchParams.get("id")));
      return send(res, b ? 200 : 404, b ? b.logs : { error: "no such turtle" });
    }
    if (p === "/api/config/raw") { // config/global.jsonc as text, so comments survive editing in the viewer
      if (req.method === "GET") return send(res, 200, { text: config.globalText(), errors: config.errors });
      if (req.method === "POST") {
        const { text } = await readJson(req);
        if (typeof text !== "string" || !text.trim()) return send(res, 400, { error: "empty file" });
        const err = config.saveGlobalText(text);
        return send(res, 200, err ? { ok: false, error: err } : { ok: true });
      }
    }
    if (req.method === "POST" && p === "/api/config/set") { // some global settings, from the settings screen
      const { changes } = await readJson(req);
      if (!changes || typeof changes !== "object" || Array.isArray(changes)) return send(res, 400, { error: "changes must be an object" });
      const err = config.setGlobal(changes);
      return send(res, 200, err ? { ok: false, error: err } : { ok: true });
    }
    if (p === "/api/config") {
      if (req.method === "GET") {
        const id = u.searchParams.get("id");
        return send(res, 200, {
          global: plainConfig(config.globalCfg), overrides: id ? config.overrides(id) : null,
          effective: id ? plainConfig(config.forBot(id)) : null, errors: config.errors,
        });
      }
      if (req.method === "POST") {
        const body = await readJson(req);
        if (!/^\d+$/.test(String(body.id))) return send(res, 400, { error: "bad id" });
        if (!body.overrides || typeof body.overrides !== "object" || Array.isArray(body.overrides)) return send(res, 400, { error: "overrides must be an object" });
        config.saveOverrides(body.id, body.overrides);
        return send(res, 200, { ok: true, effective: plainConfig(config.forBot(body.id)) });
      }
    }
    if (req.method === "POST" && p === "/api/cmd") {
      const body = await readJson(req);
      const cmd = String(body.cmd || "");
      const targets = body.id === "all" ? [...fleet.bots.values()].filter((b) => b.online) : [fleet.bots.get(Number(body.id))].filter(Boolean);
      if (!targets.length) return send(res, 200, { ok: false, output: body.id === "all" ? "no turtles online" : "no such turtle" });
      const results = await Promise.all(targets.map(async (b) => {
        if (!b.online && (cmd === "lua" || cmd === "setpos" || cmd === "refuel" || cmd === "fillup" || cmd === "dry" || cmd === "survey" || cmd === "update")) return { id: b.id, ok: false, output: "turtle is offline" };
        try { return { id: b.id, ...(await runCommand(b, cmd, body.args || {})) }; }
        catch (e) { return { id: b.id, ok: false, output: String(e.message || e) }; }
      }));
      if (results.length === 1) return send(res, 200, results[0]);
      return send(res, 200, { ok: results.every((r) => r.ok), output: results.map((r) => `#${r.id}: ${r.output}`).join("\n"), results });
    }
    if (req.method === "POST" && p === "/api/find") { // turtles without a modem go up to the open sky, where the minimap shows them
      const body = await readJson(req);
      return send(res, 200, body.stop ? fleet.finder.stop() : fleet.finder.start());
    }
    if (req.method === "POST" && p === "/api/come") { // the selected turtle, or every one, comes to a place
      const { id, x, y, z, dim } = await readJson(req);
      if (![x, y, z].every(Number.isInteger) || Math.abs(x) > 3e7 || Math.abs(z) > 3e7 || Math.abs(y) > 1e5) return send(res, 400, { ok: false, output: "bad position" });
      return send(res, 200, fleet.call(String(dim || "overworld"), { x, y, z }, id === "all" ? id : Number(id)));
    }
    if (req.method === "POST" && p === "/api/rescue") return send(res, 200, fleet.rescue((await readJson(req)).id)); // another turtle restarts an offline one
    if (req.method === "POST" && p === "/api/remove") { // forget a turtle, or every offline one
      const body = await readJson(req);
      if (body.id === "offline") {
        const gone = [...fleet.bots.values()].filter((b) => !b.online).map((b) => fleet.removeBot(b.id));
        return send(res, 200, { ok: true, output: gone.length ? gone.map((r) => r.output).join("\n") : "no offline turtles" });
      }
      if (!/^\d+$/.test(String(body.id))) return send(res, 400, { ok: false, output: "bad id" });
      return send(res, 200, fleet.removeBot(Number(body.id)));
    }
    if (req.method === "GET" && p === "/api/catalog") { // every block, item and block group in the pack
      res.writeHead(200, { "Content-Type": "application/json", "Content-Encoding": "gzip", "Cache-Control": "no-store" });
      return res.end(catalog.body);
    }
    if (req.method === "GET" && ["/api/icons", "/api/groups", "/api/blocks"].includes(p)) { // (blocks: how each one looks)
      const ids = String(u.searchParams.get("ids") || "").split(",").filter(validId).slice(0, 400);
      const get = { "/api/icons": catalog.icon, "/api/groups": catalog.members, "/api/blocks": assets.blockInfo }[p];
      return send(res, 200, Object.fromEntries(ids.map((id) => [id, get(id)])));
    }
    if (req.method === "GET" && /^\/ui\/[a-z]+\.(js|css)$/.test(p)) {
      const file = readBuf(path.join(HERE, p));
      return file ? send(res, 200, file, p.endsWith(".js") ? "text/javascript; charset=utf-8" : "text/css; charset=utf-8") : send(res, 404, "not found", "text/plain");
    }
    if (req.method === "GET" && p === "/api/model") {
      const id = String(u.searchParams.get("id") || "");
      if (!validId(id)) return send(res, 400, { error: "bad id" });
      return send(res, 200, assets.modelData(id));
    }
    if (req.method === "GET" && p.startsWith("/texid/")) { // a texture by its id, e.g. /texid/minecraft/block/grass_block_top
      const rest = decodeURIComponent(p.slice(7));
      const slash = rest.indexOf("/");
      const ns = rest.slice(0, slash), tp = rest.slice(slash + 1);
      if (!/^[a-z0-9_.-]+$/.test(ns) || !/^[a-z0-9_./-]+$/.test(tp) || tp.includes("..")) return send(res, 400, "bad id", "text/plain");
      const png = assets.asset(`assets/${ns}/textures/${tp}.png`);
      if (!png) return send(res, 404, "no texture", "text/plain");
      return send(res, 200, png, "image/png", true);
    }
    if (req.method === "GET" && p.startsWith("/tex/")) {
      const block = decodeURIComponent(p.slice(5)).replace("/", ":");
      if (!validId(block)) return send(res, 400, "bad id", "text/plain");
      const png = assets.texturePng(block);
      if (!png) return send(res, 404, "no texture", "text/plain");
      return send(res, 200, png, "image/png", true);
    }
    send(res, 404, "not found", "text/plain");
  } catch (err) {
    send(res, 500, { error: String(err && err.stack || err) });
  }
});

ws.attach(server, "/turtle", (sock) => fleet.connect(sock));

server.listen(opt.port, publicBase ? "0.0.0.0" : "127.0.0.1", () => {
  console.log(`AutoMiner server: http://localhost:${opt.port}`);
  console.log(`Install on a turtle in singleplayer:  wget run ${LOCAL_BASE}/install.lua`);
  if (publicBase) console.log(`Install on a turtle on a server:      ${installCmd()}`);
  console.log(`${world.count(config.globalCfg.dimension || "overworld")} blocks in the map, ${fleet.bots.size} known turtles`);
});

function shutdown() {
  try { world.flush(); fleet.save(); } catch (e) { console.error(e); }
  process.exit(0);
}
process.on("SIGINT", shutdown);
process.on("SIGTERM", shutdown);

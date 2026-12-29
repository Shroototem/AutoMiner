// One turtle's brain. The turtle itself only runs primitive commands sent as
// batches ("dig, move, inspect up, inspect down..."); everything else -
// mapping, planning, mining, fuel, unloading, swarm traffic - happens here.
"use strict";
const { AsyncLocalStorage } = require("async_hooks");
const { performance } = require("perf_hooks");
const { PASS, MINE, FORBID, RES } = require("./config");
const { plan, astar, DX, DY, DZ, OPP } = require("./planner");
const { secKey } = require("./world");
const { AIR, LAVA, WATER, BUBBLE, UP, DOWN, cs, dist3, fluidLevel, sleep } = require("./util");

// Cooperative event-loop budget for simultaneous multi-bot replans: if bots have already spent >= 3ms
// planning synchronously in the current tick, yield once via setImmediate so WebSocket/SSE/HTTP never stall.
let planTickMs = 0, planTickReset = false;
const PLAN_TICK_BUDGET_MS = 3;
function yieldIfPlanBusy() {
  if (planTickMs < PLAN_TICK_BUDGET_MS) return null;
  return new Promise((r) => setImmediate(r));
}
function notePlanTime(ms) {
  planTickMs += ms;
  if (!planTickReset) {
    planTickReset = true;
    setImmediate(() => { planTickMs = 0; planTickReset = false; });
  }
}

const BLOCKED = 9;
const SAFE_AGENT = 4; // first turtle program that checks the real block before it digs
const TURNS = [0, 1, 2, 1];
const DIRNAME = ["N", "E", "S", "W", "U", "D"];
const GPS_EVERY = 40; // moves between two looks at the GPS
const LOW_FUEL = 5000; // with less than this, lava is worth a long way
const MOVES = 8; // so many moves at most in one message
const WAIT = 5e3; // removing water: wait this long at most for the others, or for water to dry up
const CLOSE = 5; // a turtle that's called is there when it's this close
const FILL = /^minecraft:(cobblestone|cobbled_deepslate|stone|deepslate|granite|diorite|andesite|tuff|dirt|netherrack|blackstone|basalt|smooth_basalt|calcite|sandstone|red_sandstone)$/; // plain blocks that stay where they're put
const NEVER_WATERLOG = /^minecraft:(air|cave_air|water|lava|bubble_column|bedrock|stone|deepslate|cobblestone|cobbled_deepslate|blackstone|basalt|smooth_basalt|tuff|calcite|granite|diorite|andesite|dirt|grass_block|gravel|sand|red_sand|sandstone|red_sandstone|netherrack|obsidian|crying_obsidian|sculk|magma_block|deepslate_bricks|deepslate_tiles|tuff_bricks|stone_bricks)$/; // full cubes that can never be waterlogged
const DROPS = { "minecraft:stone": "minecraft:cobblestone", "minecraft:deepslate": "minecraft:cobbled_deepslate" };
const AROUND = []; // the blocks within 8 (5 up and down), nearest first
for (let x = -8; x <= 8; x++) for (let y = -5; y <= 5; y++) for (let z = -8; z <= 8; z++) AROUND.push([x, y, z, dist3(0, 0, 0, x, y, z)]);
AROUND.sort((a, b) => a[3] - b[3]);
const SEARCH = 24, SEARCH_MOVES = 500; // how far around the place it was last seen to look for a turtle that's offline, and for how long
const HOP = 28; // how far a turtle that's called plans ahead through blocks nobody has seen
const MODEM = /^computercraft:wireless_modem/; // (the ender modem is wireless_modem_advanced)
const CHEST = /(^|[:_/])(chest|barrel|crate|shulker_box|drawers?|vault|locker|cabinet)([_/]|$)/;
const brain = new AsyncLocalStorage(); // which life of which turtle this code belongs to

class Disconnected extends Error { constructor() { super("turtle disconnected"); } }
class Misplaced extends Error { // no chest where the chest should be: the turtle isn't where it thinks it is
  constructor(ad, found, gps) { super("position is off"); this.ad = ad; this.found = found; this.gps = gps; }
}
class Relocated extends Error { constructor() { super("position corrected by GPS"); } } // plan again from the real position
class Stopped extends Error { constructor() { super("stopped"); } }

class Bot {
  constructor(fleet, id, saved = {}) {
    this.fleet = fleet;
    this.id = id;
    this.online = false;
    this.sock = null;
    this.pos = saved.pos || null;
    this.fuel = saved.fuel ?? 0;
    this.fuelLimit = saved.fuelLimit ?? 20000;
    this.inv = saved.inv || new Array(16).fill(null);
    this.tools = saved.tools || {};
    this.label = saved.label || null;
    this.stats = Object.assign({ ores: 0, dug: 0, moves: 0, trips: 0, delivered: 0, lava: 0 }, saved.stats);
    this.active = saved.active ?? true;
    this.lastSeen = saved.lastSeen || 0;
    this.paused = false;
    this.recall = false;
    this.hardStop = false;
    this.returnFlag = false;
    this.returnWhy = null;
    this.status = "Offline";
    this.jobText = "-";
    this.route = [];
    this.temp = new Map(); // "x,y,z" -> expiry ms: cells to avoid for a while
    this.reserved = null; // cell being moved into
    this.ahead = []; // cells of the moves it's making in one go
    this.dockClaim = null;
    this.releaseDockOnLeave = false;
    this.waiting = false; // idle and willing to step aside for others
    this.yieldReq = null;
    this.task = null; // manual task while not mining: { type: "goto", x, y, z }
    this.target = null; // where the current job is (other turtles keep away from it)
    this.seq = 0;
    this.pending = null;
    this.chain = Promise.resolve();
    this.gen = 0;
    this.logs = [];
    this.veinLeft = 0;
    this.lavaTarget = null;
    this.thrifty = false; // it works with little fuel, because there's none to be had
    this.filling = saved.filling || false; // told to refuel: it goes after fuel until the tank is 99% full
    this.fillFrom = null; // where it was stopped when it was told that, to go back to
    this.waterTarget = null;
    this.fillTarget = null;
    this.drying = saved.drying || false; // told to remove water: it fills sources until there are none left
    this.sunk = 0; // how often it went down to look for blocks
    this.dryFrom = null; // where it was stopped when it was told that
    this.wet = null; // the flowing water it's in: that's back too, if there's still something feeding it
    this.gone = false; // offline, and not where it was last seen
    this.looked = null; // the blocks it has seen while it's looking for another turtle
    this.boxedIn = false; // it can't leave the edge without digging through it
    this.waitFrom = 0; // removing water: waiting since then
    this.waited = null; // the edge() it waited for: it goes on without the rest of that
    this.patch = null; // the part of the mining area's edge it's closing
    this.under = null; // the water source it's standing in: { k, pid }. A turtle doesn't take it away, it's back when the turtle leaves
    this.burnNext = this.peekNext = this.fuelChestNext = 0; // don't try these again before this time
    this.updateTries = 0;
    this.spot = null; // where it is waiting or parked (or on its way to)
    this.known = saved.known || false; // its position was put right, by hand or by finding it, so it isn't missing
    this.homing = saved.homing || false; // it was found and is on its way home
    this.misplaced = saved.misplaced || null; // { ad, found }: found no chest on the side the chest should be
    this.lost = saved.lost || false; // nobody knows where it really is: stay put
    this.noOres = false; // it leaves ores alone: on the way home after it was found
    this.foundPos = saved.foundPos || null; // found while offline: where it really is
    this.facingSuspect = !!saved.facingSuspect; // the position was wrong, so which way it faces is anyone's guess
    this.resetGps();
  }

  get cfg() { // (kept until a setting changes)
    const c = this.fleet.config;
    if (this.cfgRev !== c.rev) { this.cfgNow = c.forBot(this.id); this.cfgRev = c.rev; }
    return this.cfgNow;
  }
  get dim() { return this.cfg.dimension || "overworld"; }
  get name() { return this.cfg.name || this.label || `Turtle ${this.id}`; }
  get world() { return this.fleet.world; }

  // ---------------------------------------------------------------- logging / status
  log(level, msg) {
    if (level > (this.cfg.logLevel || 2)) return;
    const line = { t: Date.now(), l: level, m: msg };
    this.logs.push(line);
    if (this.logs.length > 400) this.logs.splice(0, this.logs.length - 400);
    this.fleet.onLog(this, line);
  }
  setStatus(s) {
    if (s === this.status) return;
    this.status = s;
    if (this.online) this.send({ t: "note", text: s });
    this.changed();
  }
  changed() { this.fleet.botChanged(this); }

  // ---------------------------------------------------------------- connection
  send(obj) { if (this.sock) this.sock.send(JSON.stringify(obj)); }

  attach(sock, hello) {
    if (this.sock && this.sock !== sock) this.detach();
    this.sock = sock;
    this.online = true;
    this.gone = false;
    this.label = hello.label || null;
    this.agentVer = Number(hello.ver) || 0;
    this.tools = { left: hello.tools && hello.tools.left || null, right: hello.tools && hello.tools.right || null };
    this.fuelLimit = hello.fuelLimit === "unlimited" ? Infinity : Number(hello.fuelLimit) || 20000;
    this.resetGps();
    this.applyStatus(hello);
    this.lastSeen = Date.now();
    this.log(1, `connected (agent v${hello.ver}), fuel ${this.fuel}, ${this.pos ? "at " + this.posText() : "position unknown"}`);
    this.paused = false; // (a recall goes on where it was)
    this.changed();
    this.life();
    if (this.foundPos) this.putRight().catch(() => {});
    else if (this.homing && this.pos) this.comeHome();
    else if (this.fleet.finder.ids.has(this.id)) this.fleet.finder.run(this);
  }
  // Where a turtle is now that was at `at` (in its own coordinates) when its real place p was found.
  realPos(p) {
    const q = this.pos, a = p.at, off = (e) => Math.abs(q.x - e.x) + Math.abs(q.y - e.y) + Math.abs(q.z - e.z);
    if (!q || !a) return p;
    if (off(p) <= 3 && off(a) > 3) return q; // (it did get the message)
    const r = (p.f - a.f + 4) % 4, dx = q.x - a.x, dz = q.z - a.z, [X, Z] = [[dx, dz], [-dz, dx], [-dx, -dz], [dz, -dx]][r];
    return { x: p.x + X, y: p.y + q.y - a.y, z: p.z + Z, f: (q.f + r) % 4 };
  }
  detach() {
    if (!this.online) return;
    this.online = false;
    this.sock = null;
    this.gen++;
    this.lastSeen = Date.now();
    if (this.pending) { clearTimeout(this.pending.timer); this.pending.reject(new Disconnected()); this.pending = null; }
    this.reserved = null;
    this.ahead = [];
    this.fleet.leaveQueues(this);
    if (this.dockClaim && !(this.pos && cs(this.pos.x, this.pos.y, this.pos.z) === this.dockClaim.cell)) this.fleet.releaseDock(this);
    this.status = "Offline";
    this.log(1, "disconnected");
    this.changed();
  }
  onMessage(msg) {
    this.lastSeen = Date.now();
    if (msg.pos !== undefined) this.applyStatus(msg);
    if (msg.t === "res") {
      const p = this.pending;
      if (p && msg.n === p.n) {
        this.pending = null;
        clearTimeout(p.timer);
        p.resolve(Array.isArray(msg.r) ? msg.r : []);
      }
    } else if (msg.t === "key" && msg.k === "q") {
      this.log(1, "recall requested on the turtle (Q)");
      this.command("home");
    } else if (msg.t === "err") {
      this.log(1, "agent error: " + msg.e);
    }
  }
  applyStatus(msg) {
    const old = this.pos;
    if (Array.isArray(msg.pos)) this.pos = { x: msg.pos[0], y: msg.pos[1], z: msg.pos[2], f: msg.pos[3] };
    else if (msg.pos === false) this.pos = null;
    if (msg.fuel !== undefined) this.fuel = msg.fuel === "unlimited" ? Infinity : Number(msg.fuel);
    if (typeof msg.sel === "number") this.sel = msg.sel;
    if (Array.isArray(msg.inv)) this.inv = msg.inv.map((e) => (Array.isArray(e) ? { name: e[0], count: e[1] } : null));
    if (this.pos && (!old || old.x !== this.pos.x || old.y !== this.pos.y || old.z !== this.pos.z)) {
      if (!this.lost && (!this.hasModem() || this.facingSure)) this.record(this.pos.x, this.pos.y, this.pos.z, AIR);
      const c = this.dockClaim;
      if (c && this.releaseDockOnLeave && c.cell !== cs(this.pos.x, this.pos.y, this.pos.z)) {
        this.fleet.releaseDock(this);
        this.releaseDockOnLeave = false;
      }
    }
    this.changed();
  }

  // After a reconnect a new life starts: the old one has to end, also if it slept through it.
  stale() { const g = brain.getStore(); return !!g && g.bot === this && g.gen !== this.gen; }
  // Send something the turtle answers, once it has answered everything before it.
  ask(msg, ms) {
    const run = () => {
      if (!this.online || this.stale()) return Promise.reject(new Disconnected());
      const n = ++this.seq;
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          if (this.pending && this.pending.n === n) { this.pending = null; reject(new Error("turtle did not answer")); }
        }, ms);
        this.pending = { n, resolve, reject, timer };
        this.send({ ...msg, n });
      });
    };
    const p = this.chain.then(run, run);
    this.chain = p.catch(() => {});
    return p;
  }
  // Run a batch of turtle commands; resolves with one [ok, value] per command.
  // Commands ending in "!" stop the batch when they fail.
  exec(ops) { return this.ask({ t: "do", ops }, 30000 + ops.length * 3000); }

  async setPos(x, y, z, f) {
    if (!this.online) throw new Error("turtle is offline");
    await this.ask({ t: "setpos", x, y, z, f }, 10000);
    this.facingSuspect = this.facingSure = false;
    this.lastFix = null;
    this.foundPos = null;
    this.known = true;
    this.fleet.finder.settled(this);
    if (this.misplaced) { this.misplaced = null; if (!this.active) this.setStatus("Idle - press Start"); }
    this.log(1, `position set to ${x} ${y} ${z} facing ${DIRNAME[f]}`);
  }

  // ---------------------------------------------------------------- GPS
  resetGps() {
    this.gps = false; // true while the GPS answers
    this.gpsNext = 0; // don't ask again before this time
    this.sinceGps = 0; // moves since the last look
    this.lastFix = null; // where the GPS last agreed with us
    this.facingSure = false; // the GPS has confirmed which way it faces
  }
  hasModem() { return [this.tools.left, this.tools.right].some((n) => n && MODEM.test(n)); }
  // A modem in the inventory goes on the free side.
  async equipModem() {
    if (this.hasModem()) return;
    const slot = this.inv.findIndex((s) => s && MODEM.test(s.name)) + 1;
    const side = !this.tools.left ? "left" : !this.tools.right ? "right" : null;
    if (!slot || !side || Date.now() < this.gpsNext) return;
    const name = this.inv[slot - 1].name;
    const r = await this.exec([["s", slot], ["eq", side], ["s", 1]]);
    if (r[1] && r[1][0]) {
      this.tools = { ...this.tools, [side]: name };
      this.log(1, `equipped the modem on the ${side}`);
      this.changed();
    } else { this.gpsNext = Date.now() + 30000; this.log(1, `couldn't equip the modem: ${r[1] && r[1][1]}`); }
  }
  async readGps() {
    const r = (await this.exec([["lua", "gps.locate(2)"]]))[0];
    const v = r && r[0] ? String(r[1]).split("\n").map(Number) : [];
    if (v.length !== 3 || !v.every(Number.isFinite)) return null;
    const [x, y, z] = v.map((n) => Math.round(n) + 0);
    if (Math.abs(v[0] - x) + Math.abs(v[1] - y) + Math.abs(v[2] - z) > 0.1) {
      this.log(1, `ignoring the GPS: it says ${v.join(" ")}, which isn't a whole block. Check the coordinates typed into the GPS computers`);
      return null;
    }
    return { x, y, z };
  }
  // Put the position right if the GPS says it's wrong. Never moves. True if it was wrong.
  async syncGps() {
    this.sinceGps = 0;
    const g = await this.readGps();
    const had = this.gps;
    this.gps = !!g;
    if (had !== this.gps) this.changed();
    if (!g) { this.gpsNext = Date.now() + (this.pos ? 30000 : 10000); return false; }
    const p = this.pos;
    if (p && this.at(g.x, g.y, g.z)) {
      this.fleet.finder.settled(this);
      if (this.lastFix && (this.lastFix.x !== g.x || this.lastFix.z !== g.z)) { this.facingSure = true; this.facingSuspect = false; }
      this.lastFix = g;
      return false;
    }
    const again = await this.readGps(); // (never on a single reading)
    if (!again || again.x !== g.x || again.y !== g.y || again.z !== g.z) return false;
    this.log(1, p ? `GPS: this turtle is at ${g.x} ${g.y} ${g.z}, not ${p.x} ${p.y} ${p.z}. Corrected` : `GPS: found at ${g.x} ${g.y} ${g.z}`);
    await this.setPos(g.x, g.y, g.z, p ? p.f : 0);
    this.facingSuspect = true;
    this.temp.clear();
    return true;
  }
  // Which way does it face? Step into a free block, see which way the GPS moved, and step back.
  async findFacing() {
    this.setStatus("Checking which way it faces");
    for (const climb of [null, UP, DOWN]) { // walled in: try one block higher or lower
      if (climb !== null && !((await this.exec([["m", climb]]))[0] || [])[0]) continue;
      for (let turn = 0; turn < 4; turn++) {
        const from = { ...this.pos };
        for (const back of [false, true]) {
          const r = (await this.exec([back ? ["b"] : ["m", from.f]]))[0];
          if (!r || !r[0]) continue;
          const g = await this.readGps();
          const d = g && g.y === from.y ? [0, 1, 2, 3].find((i) => DX[i] === g.x - from.x && DZ[i] === g.z - from.z) : undefined;
          if (d === undefined) { await this.exec([back ? ["m", from.f] : ["b"]]); return false; }
          const real = back ? OPP[d] : d;
          if (real !== from.f) {
            this.log(1, `GPS: this turtle faces ${DIRNAME[real]}, not ${DIRNAME[from.f]}. Corrected`);
            await this.setPos(g.x, g.y, g.z, real);
          }
          await this.exec([back ? ["m", real] : ["b"]]);
          this.facingSure = true;
          this.facingSuspect = false;
          return true;
        }
        await this.exec([["f", (from.f + 1) % 4]]);
      }
    }
    return false;
  }
  // While working: look at the GPS, and start over from the real position if ours was wrong.
  async checkGps(now) {
    await this.equipModem();
    if (this.hasModem() && (now || Date.now() >= this.gpsNext) && await this.syncGps()) throw new Relocated();
  }
  // No chest where it should be. With GPS we can tell why: wrong position, wrong facing, or really no chest.
  async noChest(ad, found) {
    if (this.hasModem()) {
      this.gpsNext = 0;
      await this.checkGps();
      if (this.gps) {
        const f = this.pos.f;
        if (await this.findFacing() && this.pos.f !== f) throw new Relocated();
      }
    }
    throw new Misplaced(ad, found, this.gps);
  }

  // ---------------------------------------------------------------- a missing turtle that was found (see finder.js)
  // Its real place is known: tell it, once it stands still, and let it come home.
  async putRight() {
    for (let i = 0; this.online && this.foundPos; i++) {
      for (let k = 0; this.pending && k < 100; k++) await sleep(300);
      const p = this.realPos(this.foundPos);
      try { await this.setPos(p.x, p.y, p.z, p.f); } catch (e) { if (i > 3) throw e; }
    }
    if (!this.online || this.foundPos) return; // (when it connects)
    this.misplaced = null;
    this.comeHome();
  }
  // Straight down the way it came, then home. It goes on with that if it was switched off on the way.
  async comeHome() {
    const gen = this.gen, on = () => this.online && this.gen === gen && this.homing && !this.active;
    this.active = this.recall = false;
    this.task = null;
    this.homing = true;
    this.setStatus("Found: coming down");
    while (on() && this.pos.y > 40) {
      const y = this.pos.y;
      try { await this.exec(Array(16).fill(["m!", DOWN])); } catch { await sleep(3000); continue; }
      if (this.pos.y !== y - 16) break;
    }
    if (!on()) return;
    this.command("home");
    this.noOres = this.homing = true;
  }

  // ---------------------------------------------------------------- commands from the viewer
  command(cmd, args = {}) {
    if (this.lost && ["start", "home", "goto", "fillup", "dry"].includes(cmd)) { this.log(1, `ignored "${cmd}": nobody knows where it is. Click Find missing, or set its position`); return true; }
    if (cmd === "halt") this.fleet.finder.drop(this);
    if (!["pause", "resume", "fillup", "dry"].includes(cmd)) this.noOres = this.homing = this.filling = this.drying = false;
    switch (cmd) {
      case "start": this.active = true; this.recall = false; this.paused = false; this.task = null; this.log(1, "started"); break;
      case "home":
        this.recall = this.active = true; this.paused = false; this.task = null;
        this.log(1, "recall: going home to unload, then stopping");
        break;
      case "halt": this.active = false; this.recall = false; this.task = null; this.hardStop = true; this.log(1, "halted in place"); break;
      case "pause": this.paused = true; this.log(1, "pause requested"); break;
      case "resume": this.paused = false; break;
      case "goto":
        this.active = this.recall = false; this.hardStop = true;
        this.task = { type: "goto", x: Math.round(args.x), y: Math.round(args.y), z: Math.round(args.z), near: args.near || null, rescue: args.rescue };
        this.log(1, `manual move to ${this.task.x} ${this.task.y} ${this.task.z}`);
        break;
      case "fillup": // go after fuel until the tank is 99% full, or with args.stop: never mind
        this.filling = !args.stop; this.fillFrom = null; this.paused = false;
        if (this.task) { this.active = !!(this.task.near || this.task.was); this.task = null; }
        if (!this.recall) this.hardStop = true; // (on its way home to stop, it goes there first)
        this.log(1, args.stop ? "stopped refuelling" : `refuelling until the tank is 99% full (now ${this.fuelPct()}%)`);
        break;
      case "dry": // fill water sources until there are none left, or with args.stop: never mind
        this.drying = !args.stop; this.dryFrom = null; this.sunk = 0; this.paused = false;
        this.waterPatch = null; this.waited = null;
        if (this.task) { this.active = !!(this.task.near || this.task.was); this.task = null; }
        if (!this.recall) this.hardStop = true;
        if (this.drying) {
          this.fleet.water.forgetFollowed();
          if (this.cfg.chest) this.fleet.edge(this, true);
        }
        this.log(1, args.stop ? "stopped removing water" : "removing water");
        break;
      default: throw new Error("unknown command " + cmd);
    }
    this.changed();
    return true;
  }

  // ---------------------------------------------------------------- world helpers
  posText() { const p = this.pos; return p ? `${p.x} ${p.y} ${p.z} ${DIRNAME[p.f]}` : "?"; }
  pidAt(x, y, z) { return this.world.get(this.dim, x, y, z); }
  // Cached Int8Array classification table by palette id (rebuilt only when palette grows or config reloads).
  clsTable(noOres = false) {
    const cfg = this.cfg, pal = this.world.palette, plen = pal.length;
    let c = cfg._clsCache;
    if (!c || c.plen !== plen || c.pal !== pal) {
      const norm = new Int8Array(plen), noOre = new Int8Array(plen);
      norm[0] = -1; noOre[0] = -1;
      for (let i = 1; i < plen; i++) {
        const cl = cfg.classify(i, pal);
        norm[i] = cl;
        noOre[i] = cl === RES ? FORBID : cl;
      }
      c = { plen, pal, norm, noOre };
      Object.defineProperty(cfg, "_clsCache", { value: c, configurable: true, enumerable: false });
    }
    return noOres ? c.noOre : c.norm;
  }
  fillPidTable() {
    const w = this.world, pal = w.palette, plen = pal.length;
    if (w._fillPids && w._fillPids.length === plen) return w._fillPids;
    const t = new Uint8Array(plen);
    for (let i = 1; i < plen; i++) if (pal[i] && FILL.test(pal[i].name)) t[i] = 1;
    w._fillPids = t;
    return t;
  }
  clsAt(x, y, z) { const p = this.pidAt(x, y, z); return p ? this.clsTable(false)[p] : -1; }
  nb(d, p = this.pos) { return [p.x + DX[d], p.y + DY[d], p.z + DZ[d]]; }
  here() { return cs(this.pos.x, this.pos.y, this.pos.z); }
  at(x, y, z) { return this.pos.x === x && this.pos.y === y && this.pos.z === z; }
  record(x, y, z, name, tags, level) {
    const pid = this.world.pid(name, tags, level);
    this.world.set(this.dim, x, y, z, pid);
    if (name === AIR && this.fleet.placed.size && this.fleet.unmarkPlaced(x, y, z) && this.fleet.edgeTest(this)(x, y, z) === 1) this.fleet.opened(this.fleet.edge(this), x, y, z); // (close it again)
    if (this.looked) this.looked.add(cs(x, y, z));
    if (this.fleet.strangers.size) this.fleet.strangers.delete(cs(x, y, z));
    return this.clsTable(false)[pid];
  }
  markTemp(x, y, z, ms = 120000) { this.temp.set(cs(x, y, z), { x, y, z, until: Date.now() + ms }); }
  isTemp(k) { const e = this.temp.get(k); if (e === undefined) return false; if (e.until < Date.now()) { this.temp.delete(k); return false; } return true; }
  liveTemp() {
    if (!this.temp.size) return null;
    const now = Date.now(), out = [];
    for (const [k, e] of this.temp) if (e.until > now) out.push([e.x, e.y, e.z]); else this.temp.delete(k);
    return out.length ? out : null;
  }

  // ---------------------------------------------------------------- inventory
  freeSlots() { return this.inv.filter((s) => !s).length; }
  isJunk(name) { return this.cfg.isJunk(name) && !this.fleet.keep.has(name); }
  findItem(name) { const i = this.inv.findIndex((s) => s && s.name === name); return i < 0 ? 0 : i + 1; }
  hasLoot() { return this.inv.some((s) => s && (this.cfg.storeJunk || !this.isJunk(s.name)) && s.name !== "minecraft:bucket"); }
  invCounts() { return this.inv.map((s) => (s ? s.count : 0)); }
  learn(before) {
    this.inv.forEach((s, i) => {
      if (s && s.count > before[i] && this.fleet.learnKeeper(s.name)) this.log(1, `learned keeper item ${s.name}`);
    });
  }
  async purge() {
    const junk = [];
    let kept = 0; // (blocks to fill water with stay on board)
    this.inv.forEach((s, i) => { if (s && this.isJunk(s.name) && !(this.drying && this.canFill(s.name) && kept++ < 6)) junk.push(i + 1); });
    if (!junk.length) return false;
    const p = this.pos;
    const dir = this.clsAt(p.x, p.y - 1, p.z) === PASS ? DOWN : this.clsAt(p.x, p.y + 1, p.z) === PASS ? UP : p.f;
    const ops = [];
    for (const s of junk) ops.push(["s", s], ["dr", dir]);
    ops.push(["s", 1]);
    await this.exec(ops);
    this.log(3, `purged ${junk.length} junk stacks`);
    return true;
  }
  async checkInv() {
    if (this.freeSlots() <= 1) {
      if (!(this.cfg.storeJunk && (this.recall || this.returnFlag))) await this.purge();
      if (this.freeSlots() === 0) {
        if (!this.returnFlag) this.log(1, "inventory full of keepers -> return");
        this.returnFlag = true;
        this.returnWhy = "inventory full";
      }
    }
  }

  // ---------------------------------------------------------------- fuel
  // Burn fuel items (fuelItems) until there's `target` fuel. Returns how many. Every batch
  // selects its own slot, so this is safe to run while the turtle is busy mining.
  async burnItems(target) {
    let used = 0;
    for (let s = 1; s <= 16 && this.fuel < target; s++) {
      const it = this.inv[s - 1];
      if (!it || !this.cfg.match.fuel(it.name)) continue;
      const burn = async (n) => { const r = await this.exec([["s", s], ["r", n], ["s", 1]]), ok = !!(r[1] && r[1][0]); if (ok) used += n; return ok; };
      const before = this.fuel;
      if (!(await burn(1))) continue;
      const per = this.fuel - before, left = this.inv[s - 1]; // (one shows how much an item gives; a lava bucket leaves an empty one)
      if (per > 0 && this.fuel < target && left && left.name === it.name) await burn(Math.min(Math.ceil((target - this.fuel) / per), left.count));
    }
    return used;
  }
  async refuelInv(target) {
    target = Math.min(target, this.fuelLimit);
    const start = this.fuel;
    await this.burnItems(target);
    if (this.fuel > start) this.log(2, `refuelled ${start} -> ${this.fuel} (target ${target})`);
    return this.fuel >= target;
  }
  // Manual refuel from the viewer: burn what's on board, up to `target` (default: a full tank).
  async refuelNow(target) {
    if (!this.online) throw new Error("turtle is offline");
    const limit = Number.isFinite(this.fuelLimit) ? this.fuelLimit : Infinity;
    target = Math.min(Number.isFinite(target) && target > 0 ? target : limit, limit);
    if (!Number.isFinite(target)) return "this turtle has unlimited fuel";
    const start = this.fuel;
    if (start >= target) return `already at ${start} (target ${target})`;
    const used = await this.burnItems(target);
    if (this.fuel > start) {
      this.log(1, `refuelled on request: ${start} -> ${this.fuel}`);
      this.changed();
      return `refuelled ${start} -> ${this.fuel} (${used} item${used === 1 ? "" : "s"} burned)`;
    }
    return "no fuel in the inventory - put coal (or anything listed in fuelItems) in the turtle";
  }
  fuelPct() { return Number.isFinite(this.fuelLimit) ? Math.floor(this.fuel / this.fuelLimit * 100) : 100; }
  full() { return this.fuel >= 0.99 * this.fuelLimit; }
  // A turtle only tells what it carries when it answers something, so one with nothing to do is asked now and then.
  async peek() {
    if (Date.now() < this.peekNext) return;
    this.peekNext = Date.now() + 5000;
    await this.exec([["f", UP]]); // (does nothing)
  }
  // Lava buckets on board go in the tank as soon as they fit.
  async burnLava() {
    const fits = () => this.fuelLimit - this.fuel >= 1000 || (this.filling && !this.full());
    for (let slot; Number.isFinite(this.fuelLimit) && fits() && (slot = this.findItem("minecraft:lava_bucket"));) {
      if (Date.now() < this.burnNext || !this.cfg.match.fuel("minecraft:lava_bucket")) return;
      const before = this.fuel;
      await this.exec([["s", slot], ["r", 1], ["s", 1]]);
      if (this.fuel > before) this.log(2, `burned a lava bucket: ${before} -> ${this.fuel}`); else this.burnNext = Date.now() + 60000;
    }
  }
  // An empty bucket's slot (a full one is burned first to empty it), or 0.
  async emptyBucket() {
    const slot = this.findItem("minecraft:bucket");
    if (slot) return slot;
    const full = this.findItem("minecraft:lava_bucket");
    if (full) await this.exec([["s", full], ["r", 1], ["s", 1]]);
    return this.findItem("minecraft:bucket");
  }
  wantsLava() {
    if (!this.cfg.lavaRefuel || !Number.isFinite(this.fuelLimit)) return false;
    if (this.filling) return !this.full();
    return this.fuelLimit - this.fuel >= 1000 && (this.fuel < this.fuelLimit / 2 || !this.fleet.needy(this));
  }
  // Drink every lava source touching the turtle.
  async drinkAround() {
    for (let d = 0; d < 6; d++) {
      const [x, y, z] = this.nb(d);
      if (!this.fleet.lava.isSource(this.dim, x, y, z)) continue;
      if (!this.wantsLava()) return;
      const slot = await this.emptyBucket();
      if (!slot) return;
      const before = this.fuel;
      const r = await this.exec([["s", slot], ["p", d], ["r", 1]]);
      if (r[0] && r[0][0] && r[1] && r[1][0]) {
        this.record(x, y, z, AIR);
        // from a stack of buckets, the full one lands in another slot
        if (!(r[2] && r[2][0])) {
          const full = this.findItem("minecraft:lava_bucket");
          if (full) await this.exec([["s", full], ["r", 1]]);
        }
        if (this.fuel > before) { this.stats.lava++; this.log(2, `drank lava ${DIRNAME[d]}, fuel now ${this.fuel}`); }
      } else this.fleet.lava.forget(this.dim, x, y, z); // gone, or it was only flowing
      await this.exec([["s", 1]]);
    }
  }
  // Flowing lava comes from a source nearby: go to it and look which way is up. What it sees leads on, or is the source.
  async followFlow(t) {
    const key = cs(t.x, t.y, t.z), at = () => this.fleet.lava.level(this.dim, t.x, t.y, t.z); // (0: the source itself, -1: not known)
    const near = () => dist3(this.pos.x, this.pos.y, this.pos.z, t.x, t.y, t.z), lava = () => !!at();
    if (near() > 1) await this.travelTo(t.x, t.y, t.z, { until: () => this.recall || near() <= 1 || !lava() });
    let level;
    if (near() === 1) {
      const d = [0, 1, 2, 3, 4, 5].find((e) => cs(...this.nb(e)) === key);
      await this.look([d]); // (is it still there, and isn't it the source itself?)
      if (at() > 0) level = at();
      if (lava()) await this.step(d, { scan: "none" });
    }
    this.fleet.lava.didFollow(this.dim, t.x, t.y, t.z);
    if (!near()) { if (level === undefined) await this.scanAll(); else await this.lookUphill(level, this.fleet.lava); }
    await this.drinkAround();
  }
  // Standing in a flow of this level: find the block it came from. That's the one above if it fell, else the side with a lower level.
  async lookUphill(level, fluid) {
    if (level >= 8) {
      const had = this.fuel;
      await this.look([UP]);
      if (this.fuel > had || this.world.name(this.pidAt(...this.nb(UP))) === fluid.name) return;
    }
    const beside = (d) => fluid.strength(this.dim, ...this.nb(d)), f = this.pos.f;
    // sides nobody has seen first, then open ones (lava may have come back there); straight on from where it flows to is the best guess
    const cost = (d) => (this.pidAt(...this.nb(d)) ? 10 : 0) + TURNS[(d - f + 4) % 4] - (beside(OPP[d]) > level ? 2 : 0);
    for (const d of [0, 1, 2, 3].filter((e) => { const c = this.clsAt(...this.nb(e)); return c === PASS || c < 0; }).sort((a, b) => cost(a) - cost(b))) {
      const had = this.fuel;
      await this.look([d]);
      if (beside(d) < level || this.fuel > had) return; // (more fuel: it was the source, and it's drunk already)
    }
  }
  // Go and drink known lava sources. The emptier the tank, the further it is worth going;
  // `low` = we'd have to go home for fuel otherwise. True if we got any.
  async seekLava(low = false) {
    const start = this.fuel;
    try {
      for (let i = 0; i < 100 && this.wantsLava() && !this.recall; i++) {
        if (!(await this.emptyBucket())) break;
        const half = this.filling || this.fuel < this.fuelLimit / 2;
        const range = this.filling || (low && this.fuel < LOW_FUEL) ? 400 : low ? 64 : half ? 24 : 8;
        let t = this.fleet.nearestLava(this, range, low), flow = false;
        if (!t && half && (t = this.fleet.nearestFlow(this, range))) flow = true;
        if (!t) break;
        this.lavaTarget = t;
        this.jobText = `lava at ${t.x} ${t.y} ${t.z}`;
        this.setStatus(flow ? `Looking for lava: following a flow${t.level === undefined ? "" : t.level >= 8 ? " up" : ` (level ${t.level})`}` : "Getting lava for fuel");
        if (flow) { await this.followFlow(t); continue; }
        const known = () => this.fleet.lava.isSource(this.dim, t.x, t.y, t.z);
        await this.drinkAround();
        if (known()) await this.travelTo(t.x, t.y, t.z, { scan: this.cfg.mineOnTravel, until: () => this.recall || !known() });
        if (known() && !this.recall) this.fleet.lava.forget(this.dim, t.x, t.y, t.z); // can't get to it
      }
    } finally { this.lavaTarget = null; }
    return this.fuel > start;
  }
  // Told to refuel: whatever is on board, then lava, then the fuel chest.
  async getFuel() {
    const goal = Math.ceil(0.99 * this.fuelLimit);
    await this.refuelInv(goal);
    await this.seekLava(this.fuel < LOW_FUEL);
    if (this.filling && !this.full() && !this.recall && this.cfg.fuelChest && Date.now() >= this.fuelChestNext) {
      const had = this.fuel;
      await this.takeFuel(goal);
      if (this.fuel <= had) this.fuelChestNext = Date.now() + 5 * 60e3; // (it's empty)
    }
    if (this.filling && this.full()) { this.filling = false; this.log(1, `refuelled: ${this.fuel} (${this.fuelPct()}%)`); this.changed(); }
  }
  // The same for a turtle that was stopped. With no fuel to be had it waits for some, and when it's done it goes back.
  async fillUp() {
    const from = this.fillFrom = this.fillFrom || { ...this.pos };
    await this.getFuel();
    if (this.filling) {
      const why = !this.cfg.lavaRefuel ? "give it a lava bucket (lavaRefuel is off)" : !this.findItem("minecraft:bucket") ? "it needs a bucket, or a lava bucket" : "no lava source found. Give it a lava bucket, or let the others find some";
      this.setStatus(`Refuelling (${this.fuelPct()}%): ${why}`);
      return this.idleWait(3000);
    }
    this.fillFrom = null;
    if (this.at(from.x, from.y, from.z)) return;
    this.setStatus("Refuelled: going back");
    await this.travelTo(from.x, from.y, from.z);
  }
  // ---------------------------------------------------------------- removing water
  // Can it fill water with this? Only with what it throws away anyway, and may dig up again later.
  canFill(name) { return FILL.test(name) && this.isJunk(name) && this.cfg.classify(this.world.pid(name), this.world.palette) === MINE; }
  fillSlot() { return this.inv.findIndex((s) => s && this.canFill(s.name)) + 1; }
  // It moved in from `from`, into what the map had as `was`: a source it stood in is back there now.
  didMove(from, was) {
    const u = this.under;
    const wet = this.wet, nm = this.world.name(was), level = nm === BUBBLE ? 0 : nm === WATER ? this.world.level(was) : null;
    this.under = level !== null && !level ? { k: this.here(), pid: was } : null; // (level 0, or not known)
    this.wet = level ? { k: this.here(), pid: was, level } : null;
    if (wet && wet.k === cs(from.x, from.y, from.z)) {
      // Never erase real water off the live map just by leaving it: restore wet.pid unless dryUnderFeet() already cleared `this.wet`!
      this.world.set(this.dim, from.x, from.y, from.z, wet.pid);
    }
    this.soaked();
    if (!u || u.k !== cs(from.x, from.y, from.z)) return this.drying && this.refills(from.x, from.y, from.z);
    this.world.set(this.dim, from.x, from.y, from.z, u.pid);
    return true;
  }
  // Between >=2 orthogonal sources over non-draining ground, Minecraft forms a new water source where the turtle stands.
  // (A single adjacent source only creates flowing water, never a new source.)
  soaked() {
    if (!this.drying || !this.pos || (this.under && this.world.level(this.under.pid) === 0)) return;
    const p = this.pos, w = this.fleet.water;
    if (w.drains(this.dim, p.x, p.y - 1, p.z)) return;
    let n = 0;
    for (let d = 0; d < 4; d++) if (w.isSource(this.dim, p.x + DX[d], p.y, p.z + DZ[d])) n++;
    if (n >= 2) this.under = { k: this.here(), pid: this.world.pid(WATER, undefined, 0) };
  }
  // An empty block between >=2 orthogonal sources over non-draining ground becomes a new source.
  refills(x, y, z, least = 2) {
    const w = this.fleet.water;
    if (w.drains(this.dim, x, y - 1, z)) return false;
    let n = 0;
    for (let d = 0; d < 4; d++) if (w.isSource(this.dim, x + DX[d], y, z + DZ[d])) n++;
    if (n < least) return false;
    this.world.set(this.dim, x, y, z, this.world.pid(WATER, undefined, 0));
    return true;
  }
  // A source with everything around it seen (and no deeper source directly beneath it), or an opening in the edge of the mining area.
  canClose(x, y, z) {
    const f = this.fleet, w = f.water;
    if (this.clsAt(x, y, z) === PASS && f.edge(this).openings.has(cs(x, y, z))) return true;
    if (!w.isSource(this.dim, x, y, z) || !f.inArea(this, x, y, z) || !f.seenAround(this, x, y, z)) return false;
    return !w.isSource(this.dim, x, y - 1, z) && !(w.isHeld && w.isHeld(this.dim, x, y - 1, z));
  }
  // If this turtle is standing in flowing water (`this.wet`) whose feeder was just closed, cascade drying through its own feet too!
  dryUnderFeet(airPid) {
    if (!this.wet || !this.pos) return;
    const p = this.pos, w = this.fleet.water;
    if (w.fed(this.dim, p.x, p.y, p.z, this.wet.level) === false) {
      this.wet = null;
      w.dried(this.dim, p.x, p.y, p.z, airPid, false, this.fleet.placed);
    }
  }
  // Put a block in the water source in direction d, if there is one and everything around it was seen.
  async fill(d) {
    const [x, y, z] = this.nb(d), w = this.fleet.water, slot = this.fillSlot();
    if (!slot || !this.canClose(x, y, z)) return;
    if (!this.fleet.tryReserve(this, x, y, z)) return;
    const name = this.inv[slot - 1].name;
    const wasSource = w.level(this.dim, x, y, z) <= 0;
    try {
      const g = this.fleet.edge(this);
      const ops = slot !== this.sel ? [["s", slot], ["p", d]] : [["p", d]];
      const r = await this.exec(ops), pr = r[ops.length - 1];
      if (pr && pr[0]) {
        this.record(x, y, z, name);
        this.fleet.markPlaced(x, y, z);
        if (g.openings.delete(cs(x, y, z))) g.closed++;
        const airPid = this.world.pid(AIR);
        w.dried(this.dim, x, y, z, airPid, wasSource, this.fleet.placed);
        this.dryUnderFeet(airPid);
        this.stats.filled = (this.stats.filled || 0) + 1;
        return;
      }
      const at = { ...this.pos };
      this.applyLooks([d], await this.exec([["i", d]]), at); // gone, or something is in the way (a fish?)
      this.log(2, `couldn't fill the water at ${x} ${y} ${z}: ${(pr && pr[1]) || "no answer"}`);
      if (w.has(this.dim, x, y, z)) { w.didFollow(this.dim, x, y, z); await this.exec([["a", d]]); }
    } finally { this.fleet.unreserve(this); }
  }
  // Fill every adjacent closable water source/opening in minimum-turn order, batching into one message when one stack covers them.
  async fillAround() {
    this.soaked();
    const f = this.pos.f, w = this.fleet.water;
    const order = [DOWN, UP, f, (f + 1) % 4, (f + 2) % 4, (f + 3) % 4];
    const dirs = order.filter((d) => this.canClose(...this.nb(d)));
    if (!dirs.length) return;
    if (dirs.length === 1) return this.fill(dirs[0]);
    // Order horizontal faces by minimum total turns (clockwise vs counter-clockwise)
    const vert = dirs.filter((d) => d >= 4);
    const cw = [0, 1, 2, 3].map((r) => (f + r) % 4).filter((d) => dirs.includes(d));
    const ccw = [0, 3, 2, 1].map((r) => (f + r) % 4).filter((d) => dirs.includes(d));
    const turnCount = (l) => { let n = 0, cur = f; for (const d of l) { n += TURNS[(d - cur + 4) % 4]; cur = d; } return n; };
    const sorted = vert.concat(turnCount(ccw) < turnCount(cw) ? ccw : cw);
    const slot = this.fillSlot();
    if (!slot) return;
    const item = this.inv[slot - 1];
    if (!item || item.count < sorted.length) {
      for (const d of sorted) await this.fill(d);
      return;
    }
    const cells = sorted.map((d) => this.nb(d));
    if (cells.some((c) => this.fleet.occupant(this, ...c))) {
      for (const d of sorted) await this.fill(d);
      return;
    }
    const name = item.name;
    const wasSources = cells.map(([x, y, z]) => w.level(this.dim, x, y, z) <= 0);
    const needSel = slot !== this.sel;
    const ops = needSel ? [["s", slot]] : [];
    for (const d of sorted) ops.push(["p", d]);
    this.ahead = cells;
    let r;
    try { r = await this.exec(ops); } finally { this.ahead = []; }
    const g = this.fleet.edge(this), airPid = this.world.pid(AIR), off = needSel ? 1 : 0;
    const failed = [];
    for (let i = 0; i < sorted.length; i++) {
      const [x, y, z] = cells[i], pr = r[i + off];
      if (pr && pr[0]) {
        this.record(x, y, z, name);
        this.fleet.markPlaced(x, y, z);
        if (g.openings.delete(cs(x, y, z))) g.closed++;
        w.dried(this.dim, x, y, z, airPid, wasSources[i], this.fleet.placed);
        this.dryUnderFeet(airPid);
        this.stats.filled = (this.stats.filled || 0) + 1;
      } else failed.push([sorted[i], x, y, z, pr && pr[1]]);
    }
    if (failed.length) {
      const at = { ...this.pos };
      this.applyLooks(failed.map((e) => e[0]), await this.exec(failed.map((e) => ["i", e[0]])), at);
      for (const [d, x, y, z, err] of failed) {
        this.log(2, `couldn't fill the water at ${x} ${y} ${z}: ${err || "no answer"}`);
        if (w.has(this.dim, x, y, z)) { w.didFollow(this.dim, x, y, z); await this.exec([["a", d]]); }
      }
    }
  }
  // Out of blocks to fill with: mine a right-sized stock using zero-turn straight boring, falling back to global mapped whitelisted blocks.
  async getBlocks() {
    this.sunk = 0;
    const count = () => this.inv.reduce((n, s) => n + (s && this.canFill(s.name) ? s.count : 0), 0);
    const w = this.fleet.water, l = w.list(this.dim);
    let inSrc = this.fleet.edge(this).openings.size, inTop = 0;
    for (const s of l.sources.secs.values()) for (const t of s.values()) if (this.fleet.inArea(this, t.x, t.y, t.z)) inSrc++;
    for (const s of l.tops.secs.values()) for (const t of s.values()) if (this.fleet.inArea(this, t.x, t.y, t.z)) inTop++;
    const dryBots = Math.max(1, this.fleet.sameDim(this).filter((o) => o.online && o.drying).length);
    const need = inSrc + Math.ceil(inTop / 6);
    const minStock = inSrc ? 32 : 16;
    const target = Math.min(128, Math.max(minStock, Math.ceil((need * 2) / dryBots)));
    const edge = this.fleet.edgeTest(this), chest = this.cfg.chest;
    const diggable = (x, y, z) => {
      const name = this.world.name(this.pidAt(x, y, z));
      if (!name || !FILL.test(name) || !this.fleet.inArea(this, x, y, z) || this.clsAt(x, y, z) !== MINE || !this.canFill(DROPS[name] || name) || edge(x, y, z) !== 0 || this.fleet.placedCells.get(x, y, z) || this.isTemp(cs(x, y, z))) return null;
      if (chest && dist3(x, y, z, chest.x, chest.y, chest.z) < 6) return null;
      let wet = 0, srcs = 0;
      for (let d = 0; d < 6; d++) {
        const lv = w.level(this.dim, x + DX[d], y + DY[d], z + DZ[d]);
        if (lv !== undefined) { wet++; if (lv === 0) srcs++; }
      }
      if (srcs >= 2) return null; // never break a wall between >=2 water sources (creates infinite water!)
      return { name, wet };
    };
    try {
      for (let i = 0; i < 240 && this.drying && !this.recall && count() < target; i++) {
        await this.checkpoint();
        if (this.freeSlots() <= 1 && count() >= 32) break;
        const p = this.pos, f = p.f, rem = target - count();
        // 1. Zero-turn straight boring along current heading `f`: dig UP / DOWN / f + step f + scan (UP, DOWN, f) in ONE round-trip!
        const front = [];
        for (const d of [UP, DOWN, f]) {
          if (front.length >= rem) break;
          const [ax, ay, az] = this.nb(d), ok = diggable(ax, ay, az);
          if (ok && ok.wet === 0) front.push([d, ax, ay, az, ok.name]);
        }
        if (front.length) {
          this.setStatus("Removing water: getting blocks to fill it with");
          const [fx, fy, fz] = this.nb(f);
          const fItem = front.find((e) => e[0] === f);
          const wantMove = count() + front.length < target && (fItem || this.clsAt(fx, fy, fz) === PASS)
            && this.fleet.inArea(this, fx, fy, fz) && edge(fx, fy, fz) === 0 && !this.fleet.occupant(this, fx, fy, fz);
          const reserved = wantMove && this.fleet.tryReserve(this, fx, fy, fz);
          const at = { ...this.pos }, ops = [];
          const pre = front.filter((e) => e[0] !== f);
          for (const [d, , , , nm] of pre) ops.push(["d", d, nm]);
          if (fItem) ops.push([reserved ? "d!" : "d", f, fItem[4]]);
          let sdirs = [];
          const was = reserved ? this.pidAt(fx, fy, fz) : 0;
          if (reserved) {
            ops.push(["m!", f]);
            sdirs = this.scanDirs(fx, fy, fz, f, "udf");
            for (const sd of sdirs) ops.push(["i", sd]);
          }
          let res;
          try { res = await this.exec(ops); } finally { if (reserved) this.fleet.unreserve(this); }
          let idx = 0;
          for (const [d, ax, ay, az] of pre) {
            const r = res[idx++] || [];
            if (r[0]) { this.record(ax, ay, az, AIR); if (r[1] !== "air") this.stats.dug++; }
            else if (r[1] && r[1].n) this.applyLooks([d], [[true, r[1]]], at);
            else this.markTemp(ax, ay, az);
          }
          if (fItem) {
            const r = res[idx++] || [];
            if (r[0]) { this.record(fx, fy, fz, AIR); if (r[1] !== "air") this.stats.dug++; }
            else if (r[1] && r[1].n) this.applyLooks([f], [[true, r[1]]], at);
            else this.markTemp(fx, fy, fz);
          }
          if (reserved) {
            const mr = res[idx++];
            if (mr && mr[0]) {
              this.stats.moves++;
              this.didMove(at, was);
              this.record(fx, fy, fz, AIR);
              if (sdirs.length) this.applyLooks(sdirs, res.slice(idx), { x: fx, y: fy, z: fz });
              if (++this.sinceGps >= GPS_EVERY) await this.checkGps();
            }
          }
          continue;
        }
        // 2. Otherwise turn once into an adjacent dry rock face so the next step bores straight ahead with 0 turns!
        const side = [(f + 1) % 4, (f + 3) % 4, (f + 2) % 4].map((d) => {
          const [ax, ay, az] = this.nb(d), ok = diggable(ax, ay, az);
          return ok && ok.wet === 0 ? [d, ax, ay, az, ok.name] : null;
        }).find(Boolean);
        if (side) {
          this.setStatus("Removing water: getting blocks to fill it with");
          const [d, ax, ay, az, nm] = side;
          if (count() + 1 < target && !this.fleet.occupant(this, ax, ay, az)) {
            await this.step(d, { scan: "udf", noWait: true });
          } else {
            const at = { ...this.pos }, r = (await this.exec([["d", d, nm]]))[0] || [];
            if (r[0]) { this.record(ax, ay, az, AIR); if (r[1] !== "air") this.stats.dug++; }
            else if (r[1] && r[1].n) this.applyLooks([d], [[true, r[1]]], at);
            else this.markTemp(ax, ay, az);
          }
          continue;
        }
        let best = null, bs = 24;
        for (const [dx, dy, dz, far] of AROUND) {
          if (far >= bs) break;
          const x = p.x + dx, y = p.y + dy, z = p.z + dz, ok = diggable(x, y, z);
          if (!ok) continue;
          const s = far + (ok.wet ? 10 : 0);
          if (s < bs) { bs = s; best = { x, y, z, name: ok.name }; }
        }
        this.setStatus("Removing water: getting blocks to fill it with");
        const unseen = this.scanDirs(p.x, p.y, p.z, p.f, true);
        if (bs > 1 && unseen.length) { await this.look(unseen); continue; }
        if (!best) {
          // Nothing within +-8 (e.g. parked near the chest or floating in an open cavern): search the whole mapped mining area for whitelisted fill blocks!
          // Spread bots across 8x8x8 patches and prefer exposed dry rock faces (adjacent to PASS) so 30 bots never pile onto one block.
          const pal = this.world.palette, fillOk = new Uint8Array(pal.length);
          for (let pid = 1; pid < pal.length; pid++) {
            const nm = pal[pid] && pal[pid].name;
            if (nm && FILL.test(nm) && this.cfg.classify(pid, pal) === MINE && this.canFill(DROPS[nm] || nm)) fillOk[pid] = 1;
          }
          const patchBots = new Map();
          for (const o of this.fleet.bots.values()) {
            if (this.fleet.isPeer(o, this) && o.online && o.fillTarget) patchBots.set(o.fillTarget.patch, (patchBots.get(o.fillTarget.patch) || 0) + 1);
          }
          const ab = this.fleet.areaBounds(this), secs = [];
          for (const [k, s] of this.world.dim(this.dim)) {
            const sy = (k % 256) - 128, r = Math.floor(k / 256), sx = Math.floor(r / 4194304) - (2 ** 21), sz = (r % 4194304) - (2 ** 21);
            const bx = sx * 16, by = sy * 16, bz = sz * 16;
            if (ab && (bx + 15 < ab.x0 || bx > ab.x1 || by + 15 < ab.y0 || by > ab.y1 || bz + 15 < ab.z0 || bz > ab.z1)) continue;
            const dx = p.x < bx ? bx - p.x : p.x > bx + 15 ? p.x - bx - 15 : 0;
            const dy = p.y < by ? by - p.y : p.y > by + 15 ? p.y - by - 15 : 0;
            const dz = p.z < bz ? bz - p.z : p.z > bz + 15 ? p.z - bz - 15 : 0;
            secs.push([dx + dy + dz, bx, by, bz, s]);
          }
          secs.sort((a, b) => a[0] - b[0]);
          let gbs = Infinity;
          for (const [far, bx, by, bz, s] of secs) {
            if (far >= gbs) break;
            for (let idx = 0; idx < 4096; idx++) {
              const pid = s[idx];
              if (!pid || !fillOk[pid]) continue;
              const x = bx + (idx & 15), y = by + (idx >> 8), z = bz + ((idx >> 4) & 15);
              const d0 = dist3(p.x, p.y, p.z, x, y, z);
              if (d0 >= gbs) continue;
              const ok = diggable(x, y, z);
              if (!ok) continue;
              let exposed = false;
              for (let e = 0; e < 6; e++) if (this.clsAt(x + DX[e], y + DY[e], z + DZ[e]) === PASS) { exposed = true; break; }
              const pk = secKey(x >> 3, y >> 3, z >> 3);
              const sc = d0 + (ok.wet ? 10 : 0) + (exposed ? 0 : 12) + Math.min(48, (patchBots.get(pk) || 0) * 16);
              if (sc < gbs) { gbs = sc; best = { x, y, z, name: ok.name, patch: pk }; }
            }
          }
        }
        if (!best) { // genuinely nothing mapped yet: sink down to look for ground
          if (this.sunk++ > 3 || !this.fleet.inArea(this, p.x, p.y - 5, p.z) || !(await this.travelTo(p.x, p.y - 5, p.z, { noWallScan: true }))) break;
          continue;
        }
        this.fillTarget = { x: best.x, y: best.y, z: best.z, patch: best.patch || secKey(best.x >> 3, best.y >> 3, best.z >> 3) };
        const { x, y, z } = best, near = () => dist3(this.pos.x, this.pos.y, this.pos.z, x, y, z) <= 1;
        if (!near()) await this.travelTo(x, y, z, { noWallScan: true, until: () => this.recall || !this.drying || near() });
        const d = [0, 1, 2, 3, 4, 5].find((e) => cs(...this.nb(e)) === cs(x, y, z));
        if (d === undefined || this.clsAt(x, y, z) !== MINE) { this.markTemp(x, y, z); continue; }
        const at = { ...this.pos }, r = (await this.exec([["d", d, best.name]]))[0] || [];
        if (r[0]) {
          this.record(x, y, z, AIR); this.refills(x, y, z); if (r[1] !== "air") this.stats.dug++;
          // Step straight into the newly opened vein block so zero-turn boring harvests adjacent blocks without re-planning!
          if (count() < target && this.clsAt(x, y, z) === PASS && !this.fleet.occupant(this, x, y, z) && !w.has(this.dim, x, y, z)) {
            await this.step(d, { scan: "udf", noWait: true });
          }
        } else if (r[1] && r[1].n) this.applyLooks([d], [[true, r[1]]], at); else this.markTemp(x, y, z);
      }
    } finally { this.fillTarget = null; }
    return count() > 0;
  }
  // Leave the source/opening it's standing in, preferring cells inside the mining area so a ceiling leak never sends a turtle above the roof.
  async stepOut() {
    const inside = this.fleet.inArea(this, this.pos.x, this.pos.y, this.pos.z);
    for (const inOnly of inside ? [true, false] : [false]) {
      for (const want of [PASS, MINE]) for (const d of [UP, this.pos.f, 0, 1, 2, 3, DOWN]) {
        const [x, y, z] = this.nb(d);
        if (inOnly && !this.fleet.inArea(this, x, y, z)) continue;
        if (this.clsAt(x, y, z) === want && (await this.step(d, { scan: "none" })).ok) return true;
      }
    }
    return false;
  }
  // Told to remove water. Moving into a source doesn't do it (it comes back), so every source gets a block, and flows are followed to
  // theirs. A source with unseen blocks around it is entered first, to see if there's more behind it.
  async dryUp() {
    const from = this.dryFrom = this.dryFrom || { ...this.pos }, w = this.fleet.water, start = this.stats.filled || 0;
    let why = "";
    try {
      while (this.drying && !this.recall && !(this.active && this.returnFlag)) {
        await this.checkpoint();
        if (this.fuel < 1000 && !(await this.refuelInv(2000))) await this.seekLava(true);
        // Standing right inside a wet boundary opening? Step out and plug it immediately!
        if (this.fleet.edge(this).openings.has(this.here()) && (this.fillSlot() || await this.getBlocks())) {
          if (await this.stepOut()) { await this.fillAround(); continue; }
        }
        let t = this.fleet.nearestWater(this);
        this.waterTarget = null;
        if (t === "wait") {
          this.waitFrom = this.waitFrom || Date.now();
          if (Date.now() - this.waitFrom < WAIT) { this.setStatus("Removing water: waiting for the rest to dry up"); await this.idleWait(1000); continue; }
          const g = this.fleet.edge(this);
          if (this.waited !== g) { this.waited = g; continue; } // (on to the water further in)
          t = null; // (the others are on what's left)
        } else this.waitFrom = 0;
        const wf = this.wet && this.wet.k === this.here() ? w.follow(this.dim, this.pos.x, this.pos.y, this.pos.z) : null;
        if (!t && ((this.under && this.under.k === this.here()) || (this.wet && this.wet.k === this.here() && (!wf || wf.n < 3))) && await this.stepOut()) continue; // (the last one is where it stands)
        if (!t || t === "fuel") { this.drying = false; if (t) why = ", not enough fuel for the rest"; break; }
        this.waterTarget = t;
        const inside = () => this.fleet.inArea(this, this.pos.x, this.pos.y, this.pos.z);
        if (!this.fillSlot() && inside() && !(await this.getBlocks())) { // (from outside the mining area it goes there first)
          this.setStatus("Removing water: it needs blocks to fill it with, such as cobblestone (one that's on the Whitelist)");
          this.waterTarget = null;
          await this.idleWait(3000);
          continue;
        }
        this.jobText = `water at ${t.x} ${t.y} ${t.z}`;
        this.setStatus(t.plug ? "Removing water: closing a leak" : t.waterlogDig ? "Removing water: clearing a waterlogged block" : t.level ? `Removing water: following a flow${t.level >= 8 ? " up" : ` (level ${t.level})`}` : "Removing water");
        const at = [this.dim, t.x, t.y, t.z], near = () => dist3(this.pos.x, this.pos.y, this.pos.z, t.x, t.y, t.z);
        if (t.plug) {
          const g = this.fleet.edge(this), o = g.openings, k = cs(t.x, t.y, t.z);
          let tr = true;
          if (near() > 1) tr = await this.travelTo(t.x, t.y, t.z, { noWallScan: true, until: () => this.recall || !this.drying || near() <= 1 || !o.has(k) });
          if (tr === false && this.sealed) { o.delete(k); g.sealed.add(k); continue; } // permanently walled off from inside
          if (!near()) await this.stepOut();
          await this.fillAround();
          if (this.drying && !this.recall && o.has(k)) o.get(k).tried.add(this.id); // (no way to it, or something is in it)
          continue;
        }
        if (t.waterlogDig) {
          const k = cs(t.x, t.y, t.z);
          let tr = true;
          if (near() > 1) tr = await this.travelTo(t.x, t.y, t.z, { noWallScan: true, until: () => this.recall || !this.drying || near() <= 1 || !this.fleet.waterloggedDim(this.dim).get(t.x, t.y, t.z) });
          if (tr === false && this.sealed) { this.fleet.clearWaterlogged(this.dim, t.x, t.y, t.z); continue; }
          if (near() === 1) {
            const d = [0, 1, 2, 3, 4, 5].find((e) => cs(...this.nb(e)) === k);
            const cls = this.clsAt(t.x, t.y, t.z);
            if (d !== undefined && (cls === MINE || cls === RES)) {
              const here = { ...this.pos };
              // Break the whitelisted waterlogged block (e.g. sculk_vein / glow_lichen), then immediately inspect to catch & plug the exposed water:0 source!
              const res = await this.exec([["d!", d, t.waterlogDig], ["i", d]]);
              const dr = res[0] || [];
              if (dr[0]) {
                this.fleet.clearWaterlogged(this.dim, t.x, t.y, t.z);
                if (dr[1] !== "air") this.stats.dug++;
                if (res[1]) this.applyLooks([d], [res[1]], here);
                else this.record(t.x, t.y, t.z, AIR);
                await this.fillAround();
              } else if (dr[1] && dr[1].n) {
                this.applyLooks([d], [[true, dr[1]]], here);
              } else {
                w.didFollow(...at);
              }
            } else {
              this.fleet.clearWaterlogged(this.dim, t.x, t.y, t.z);
            }
          }
          continue;
        }
        const closed = () => this.canClose(t.x, t.y, t.z);
        const hasWater = () => w.has(...at) || !!(w.isHeld && w.isHeld(...at, true));
        // When a source is already closable and the block above it is open, hover at (t.x, t.y+1, t.z) to sweep rows with zero-turn placeDown!
        const hover = closed() && this.pos.y >= t.y && this.clsAt(t.x, t.y + 1, t.z) === PASS && !this.fleet.occupant(this, t.x, t.y + 1, t.z);
        let tr = true;
        if (hover && !this.at(t.x, t.y + 1, t.z)) {
          tr = await this.travelTo(t.x, t.y + 1, t.z, { noWallScan: true, until: () => this.recall || !this.drying || this.at(t.x, t.y + 1, t.z) || !hasWater() });
        }
        if ((!hover || (tr === false && this.sealed)) && near() > 1 && hasWater()) {
          tr = await this.travelTo(t.x, t.y, t.z, { noWallScan: true, until: () => this.recall || !this.drying || near() <= 1 || !hasWater() });
        }
        if (tr === false && this.sealed) { w.seal(...at); continue; } // permanently walled off behind forbidden/sealed barrier
        if (near() === 1) {
          const d = [0, 1, 2, 3, 4, 5].find((e) => cs(...this.nb(e)) === cs(t.x, t.y, t.z));
          // Only re-inspect before stepping if it's a flow/unknown level (might have dried already); known sources skip the extra round-trip!
          if (!closed() && w.level(...at) !== 0) await this.look([d]);
          if (w.has(...at) && !closed()) {
            const level = Math.max(0, w.level(...at));
            // Combine move + uphill scan in ONE batch:
            // - "u!" for falling water: inspects UP even if mapped as stale AIR (rediscovers floods & climbs at 1 round-trip/block with 0 turns!)
            // - "uf" for horizontal flow: inspects UP + forward (0 turns, never scans DOWN!)
            // - "all" for sources (needs all 6 neighbors for seenAround & 3D lake layers)
            const sr = await this.step(d, { scan: level >= 8 ? "u!" : level > 0 ? "uf" : "all" });
            if (!near()) {
              if (level) {
                const scanned = new Set(sr.scanned || []);
                let needSides = false;
                if (level >= 8) {
                  // Falling water usually comes from UP (check UP first, 0 turns); if UP is NOT water (e.g. under a roof or falling level 9..15!), check horizontal sides too!
                  if (!w.has(this.dim, ...this.nb(UP)) && !scanned.has(UP)) await this.look([UP]);
                  if (!w.has(this.dim, ...this.nb(UP))) needSides = true;
                } else if (w.fed(this.dim, this.pos.x, this.pos.y, this.pos.z, level) !== true) {
                  needSides = true;
                }
                if (needSides) {
                  // Inspect remaining unseen/passable uphill faces (including stale AIR!), PLUS any potentially waterlogged block beside level 1/8/9!
                  const mayWl = level === 1 || level >= 8;
                  const check = (level >= 8 ? [0, 1, 2, 3] : [UP, 0, 1, 2, 3]).filter((e) => {
                    if (scanned.has(e)) return false;
                    const nb = this.nb(e), cls = this.clsAt(...nb);
                    if (cls === PASS || cls < 0) return true;
                    if (!mayWl) return false;
                    const nm = this.world.name(this.pidAt(...nb));
                    return !!nm && !NEVER_WATERLOG.test(nm);
                  });
                  if (check.length) {
                    const f = this.pos.f, vert = check.filter((e) => e >= 4);
                    const cw = [0, 1, 2, 3].map((r) => (f + r) % 4).filter((e) => check.includes(e));
                    const ccw = [0, 3, 2, 1].map((r) => (f + r) % 4).filter((e) => check.includes(e));
                    const tc = (l) => { let n = 0, cur = f; for (const e of l) { n += TURNS[(e - cur + 4) % 4]; cur = e; } return n; };
                    await this.look(vert.concat(tc(ccw) < tc(cw) ? ccw : cw));
                  }
                }
                w.didFollow(...at);
              }
            }
          }
        }
        await this.fillAround();
        if (near() && w.has(...at)) w.didFollow(...at); // couldn't get to it, or couldn't fill it
      }
    } finally { this.waterTarget = null; this.waitFrom = 0; }
    if (this.drying || this.recall) return;
    this.log(1, `done removing water: ${(this.stats.filled || 0) - start} blocks placed${why}`);
    this.dryFrom = null;
    this.changed();
    // Never dig open a block we just placed to return to `from`!
    if (this.active || this.at(from.x, from.y, from.z) || this.fleet.placed.has(cs(from.x, from.y, from.z)) || this.clsAt(from.x, from.y, from.z) !== PASS) return;
    this.setStatus("Water removed: going back");
    await this.travelTo(from.x, from.y, from.z);
  }
  dockPoint() { // primary dock of the home chest (for fuel estimates)
    const c = this.cfg.chest;
    return c ? { x: c.x, y: c.y + 1, z: c.z } : this.pos;
  }
  dockDist() { const d = this.dockPoint(); return dist3(this.pos.x, this.pos.y, this.pos.z, d.x, d.y, d.z); }
  async mustReturn() {
    if (this.recall || this.returnFlag) return true;
    const cfg = this.cfg;
    const need = Math.floor(this.dockDist() * cfg.fuelPathFactor) + cfg.fuelReserve;
    if (this.fuel < need) {
      if (cfg.useMinedFuel && await this.refuelInv(need + 1000)) return false;
      this.log(1, `low fuel ${this.fuel} (need ${need}, ${this.dockDist()} from dock) -> return`);
      this.returnFlag = true;
      this.returnWhy = "low fuel";
      return true;
    }
    return false;
  }

  // ---------------------------------------------------------------- waiting
  async checkpoint() {
    if (!this.online || this.stale()) throw new Disconnected();
    if (this.hardStop) { this.hardStop = false; throw new Stopped(); }
    // Going round without asking the turtle anything? Then wait a bit: without a pause nothing else on the server would get a turn.
    if (this.seq !== this.lastSeq) { this.lastSeq = this.seq; this.spins = 0; } else if (++this.spins > 5) await sleep(100);
    if (this.paused) {
      this.log(1, `paused at ${this.posText()}`);
      const before = this.status;
      this.setStatus("Paused");
      while (this.paused) {
        await sleep(300);
        if (!this.online) throw new Disconnected();
        if (this.hardStop) { this.hardStop = false; this.paused = false; throw new Stopped(); }
      }
      this.log(1, "resumed");
      this.setStatus(before);
    }
  }
  // Sleep while idle; steps out of the way when another turtle asks.
  async idleWait(ms) {
    const end = Date.now() + ms;
    this.waiting = true;
    this.changed();
    try {
      while (Date.now() < end) {
        if (!this.online || this.stale()) throw new Disconnected();
        if (this.yieldReq) await this.stepAside();
        if (this.hardStop || this.task || (this.active && this.status.startsWith("Idle"))) break;
        await sleep(Math.max(1, Math.min(150, end - Date.now())));
      }
    } finally { this.waiting = false; }
  }
  // Best neighbouring cell for getting out of the way: never on `avoid`, ideally off
  // every other turtle's route - a dead end, or a fresh one-block pocket dug into
  // the tunnel wall - rather than further along a shared tunnel or shaft.
  pickAside(avoid) {
    const p = this.pos;
    const busy = new Set();
    for (const o of this.fleet.sameDim(this)) {
      busy.add(cs(o.pos.x, o.pos.y, o.pos.z));
      for (const c of o.route) busy.add(c.join(","));
    }
    const docks = this.cfg.chest ? new Set(this.fleet.dockCells(this, "chest").map((c) => c.cell)) : new Set();
    const order = [(p.f + 1) % 4, (p.f + 3) % 4, p.f, (p.f + 2) % 4, UP, DOWN];
    let best = -1, bs = Infinity;
    order.forEach((d, rank) => {
      const [x, y, z] = this.nb(d);
      const k = cs(x, y, z);
      if (avoid.has(k) || docks.has(k) || this.isTemp(k) || this.fleet.occupant(this, x, y, z)) return;
      const c = this.clsAt(x, y, z);
      let s;
      if (c === PASS) {
        let open = 0;
        for (let e = 0; e < 6; e++) if (e !== OPP[d] && this.clsAt(x + DX[e], y + DY[e], z + DZ[e]) === PASS) open++;
        s = open === 0 ? 0 : 20 + open * 5; // a dead end is ideal; an open cell is someone's road
      } else if (c === MINE) s = 8; // dig a pocket
      else return;
      if (busy.has(k)) s += 100;
      if (d >= 4) s += 30; // up/down usually just moves along the shaft
      s += rank * 0.1;
      if (s < bs) { bs = s; best = d; }
    });
    return best;
  }
  async stepAside() {
    const req = this.yieldReq;
    this.yieldReq = null;
    if (!req || !this.pos || this.misplaced || this.facingSuspect || this.lost) return;
    const d = this.pickAside(new Set(req.avoid));
    if (d < 0) { this.log(2, `can't make way for turtle #${req.from}`); return; }
    this.log(2, `making way for turtle #${req.from}`);
    this.waiting = false;
    await this.step(d, { scan: "none", noWait: true });
    this.waiting = true;
  }
  // Head-on in a one-wide tunnel: step into a side pocket, let the other turtle
  // pass, then carry on along the same tunnel (instead of digging a new one).
  async pullOver(other) {
    const avoid = new Set([cs(other.pos.x, other.pos.y, other.pos.z), ...other.route.map((c) => c.join(","))]);
    const d = this.pickAside(avoid);
    if (d < 0) return false;
    const from = this.here();
    this.log(2, `pulling over to let turtle #${other.id} pass`);
    const s = await this.step(d, { scan: "none", noWait: true });
    if (!s.ok) return false;
    this.route = [];
    this.changed();
    const t0 = Date.now();
    this.waiting = true;
    try {
      while (Date.now() - t0 < 20000) {
        await sleep(200);
        await this.checkpoint();
        if (this.yieldReq) await this.stepAside();
        if (!other.online || !other.pos) break;
        const passed = cs(other.pos.x, other.pos.y, other.pos.z) !== from && !other.route.some((c) => c.join(",") === from);
        if (passed) break;
      }
    } finally { this.waiting = false; }
    return true;
  }

  // ---------------------------------------------------------------- sensing
  // Unknown neighbours of a cell, ordered for the fewest turns. (`next`: which way it goes after looking, if that's known)
  scanDirs(x, y, z, f, all, next = -1) {
    const unknown = (d) => this.pidAt(x + DX[d], y + DY[d], z + DZ[d]) === 0;
    const dirs = [];
    if (all === "u!") { if (!this.fleet.water.has(this.dim, x, y + 1, z)) dirs.push(UP); return dirs; }
    if (unknown(UP)) dirs.push(UP);
    if (all === "u") return dirs;
    if (all === "uf") { if (unknown(f)) dirs.push(f); return dirs; }
    if (unknown(DOWN)) dirs.push(DOWN);
    if (all === "udf") { if (unknown(f)) dirs.push(f); return dirs; }
    if (!all) return dirs;
    if (unknown(f)) dirs.push(f);
    const clockwise = [1, 2, 3].map((r) => (f + r) % 4).filter(unknown), other = clockwise.slice().reverse();
    const turns = (l) => { let n = 0, at = f; for (const d of next >= 0 && next < 4 ? [...l, next] : l) { n += TURNS[(d - at + 4) % 4]; at = d; } return n; };
    return dirs.concat(turns(other) < turns(clockwise) ? other : clockwise);
  }
  applyLooks(dirs, res, at) {
    const out = [];
    dirs.forEach((d, i) => {
      const r = res[i];
      if (!r) { out.push(undefined); return; }
      const x = at.x + DX[d], y = at.y + DY[d], z = at.z + DZ[d];
      if (!r[0]) {
        const w = this.fleet.water, prevLv = w.level(this.dim, x, y, z);
        this.fleet.clearWaterlogged(this.dim, x, y, z);
        out.push(this.record(x, y, z, AIR));
        if (this.drying && !this.fleet.occupant(this, x, y, z)) this.refills(x, y, z, 2);
        // Cascade drying only when a former water block actually became AIR (never wipe side-fed falling water just because an unseen roof/air cell was scanned!).
        if (prevLv !== undefined) {
          w.dried(this.dim, x, y, z, this.world.pid(AIR), prevLv <= 0, this.fleet.placed);
        }
        return;
      }
      const info = r[1] || {};
      const name = String(info.n || "unknown:block");
      if (/^computercraft:turtle/.test(name)) { // another turtle: never part of the map
        if (!this.fleet.occupant(this, x, y, z)) { this.markTemp(x, y, z, 15000); this.fleet.strangers.set(cs(x, y, z), { x, y, z, dim: this.dim }); }
        out.push(BLOCKED);
        return;
      }
      const w = this.fleet.water;
      const prevLv = w.level(this.dim, x, y, z);
      const level = name === BUBBLE ? 0 : fluidLevel(name, info.s);
      // Always record what Minecraft actually reports (never suppress real inspected water on the live map!).
      const c = this.record(x, y, z, name, Array.isArray(info.t) ? info.t : undefined, level);
      if (info.s && info.s.waterlogged === true) this.fleet.noteWaterlogged(this, x, y, z, name);
      else this.fleet.clearWaterlogged(this.dim, x, y, z);
      if (name === LAVA && info.s) {
        this.fleet.lava.add(this.dim, x, y, z, level);
      }
      // Cascade drying only when a former water block turned solid or weakened (compare effective horizontal strengths for 9..15).
      const eff = (lv) => (lv === 8 ? 0 : lv >= 9 ? lv - 8 : lv);
      if (prevLv !== undefined && ((name !== WATER && name !== BUBBLE) || (level > 0 && (prevLv <= 0 || eff(level) > eff(prevLv))))) {
        w.dried(this.dim, x, y, z, this.world.pid(AIR), prevLv <= 0, this.fleet.placed);
      }
      out.push(c);
    });
    return out;
  }
  async look(dirs) {
    if (!dirs.length) return [];
    const at = { ...this.pos };
    const res = await this.exec(dirs.map((d) => ["i", d]));
    const out = this.applyLooks(dirs, res, at);
    await this.drinkAround();
    return out;
  }
  scanAll() { return this.look(this.scanDirs(this.pos.x, this.pos.y, this.pos.z, this.pos.f, true)); }

  // ---------------------------------------------------------------- movement
  // Wait for another turtle to clear cell x,y,z. true = free, "moved" = we pulled
  // over (replan from here), else the turtle still in the way (route around it).
  //  - moving away (we're following it): wait, it'll be gone in a moment
  //  - head-on: the higher id pulls over into a pocket, the lower id waits
  //  - waiting/idle: ask it to step aside
  // In the open (`around`) nobody waits for long: it's quicker to go round.
  async traffic(x, y, z, around) {
    let other = this.fleet.occupant(this, x, y, z);
    if (!other) return true;
    if (around) {
      let ways = 0;
      for (let d = 0; d < 6; d++) {
        const [a, b, c] = this.nb(d);
        if ((a !== x || b !== y || c !== z) && this.clsAt(a, b, c) === PASS && !this.fleet.occupant(this, a, b, c)) ways++;
      }
      if (ways >= 2) {
        const moving = other.online && !other.waiting && other.route.length > 0;
        const end = Date.now() + (moving ? (this.id < other.id ? 700 : 250) : 0);
        while (Date.now() < end) {
          await sleep(50);
          await this.checkpoint();
          if (!(other = this.fleet.occupant(this, x, y, z))) return true;
        }
        return other;
      }
    }
    const base = (this.cfg.yieldWait || 1.5) * 1000;
    const t0 = Date.now();
    let asked = false, pulled = false, logged = false;
    while (other) {
      const here = this.here();
      const headOn = other.route.length > 0 && other.route[0].join(",") === here;
      if (headOn && other.online && this.id > other.id && !pulled) {
        pulled = true;
        if (await this.pullOver(other)) return "moved";
      }
      if (!asked && other.waiting && other.online) {
        this.fleet.requestYield(other, this);
        asked = true;
      }
      const moving = other.online && other.active && !other.waiting && other.route.length > 0;
      const patience = !other.online ? 0 : headOn ? base * 3 : moving ? base * 5 : asked ? base * 4 : base * (this.id < other.id ? 2 : 1);
      const why = !other.online ? "offline" : headOn ? "head-on" : moving ? "following it" : other.waiting ? "it's waiting" : "it's busy";
      if (!logged && Date.now() - t0 > 2000) { logged = true; this.log(2, `waiting for turtle #${other.id} at ${x} ${y} ${z} (${why})`); }
      if (Date.now() - t0 >= patience) {
        this.log(2, `turtle #${other.id} still in the way after ${((Date.now() - t0) / 1000).toFixed(1)}s (${why}), going around it`);
        return other;
      }
      await sleep(150);
      await this.checkpoint();
      other = this.fleet.occupant(this, x, y, z);
    }
    return true;
  }

  // Move one block in direction d, digging if allowed, and inspect what's new
  // around the destination in the same round trip.
  // opt.scan: "all" | "ud" | "none". opt.next: the direction after this one.  Returns { ok, cls } | { ok: false, why, other }
  async step(d, opt = {}) {
    const scan = opt.scan || (this.cfg.scanWalls ? "all" : "ud");
    let force = false;
    for (let attempt = 1; attempt <= 64; attempt++) {
      await this.checkpoint();
      const [tx, ty, tz] = this.nb(d);
      if (!opt.noWait) {
        const t = await this.traffic(tx, ty, tz, opt.around);
        if (t === "moved") return { ok: false, why: "pulled over" };
        if (t !== true) return { ok: false, why: "bot", other: t };
      } else if (this.fleet.occupant(this, tx, ty, tz)) return { ok: false, why: "bot" };
      let c = this.clsAt(tx, ty, tz);
      const justLooked = c < 0 || force;
      if (justLooked) [c] = await this.look([d]);
      if (c === FORBID) { this.log(3, `step ${DIRNAME[d]}: forbidden ${this.world.name(this.pidAt(tx, ty, tz))}`); return { ok: false, why: "forbidden" }; }
      if (c === BLOCKED) {
        if (attempt > 12) { this.markTemp(tx, ty, tz, 20000); return { ok: false, why: "turtle" }; }
        force = true;
        await sleep(500);
        continue;
      }
      if (c === RES && this.noOres) return { ok: false, why: "ore, not now" }; // (on the way home after it was found)
      const digIt = c !== PASS;
      if (digIt && c !== MINE && c !== RES) return { ok: false, why: "forbidden" };
      if (digIt && this.drying && !this.boxedIn && this.fleet.placed.has(cs(tx, ty, tz)) && this.fleet.inArea(this, this.pos.x, this.pos.y, this.pos.z)) return { ok: false, why: "closed" }; // (someone closed it since the route was planned)
      if (digIt && this.agentVer < SAFE_AGENT) return { ok: false, why: "old turtle program" };
      const want = digIt ? this.world.name(this.pidAt(tx, ty, tz)) : null;
      if (digIt && c === RES && this.freeSlots() === 0) await this.purge();
      const before = digIt && c === RES ? this.invCounts() : null;
      const ops = [];
      if (digIt) ops.push(["d!", d, want]); // (the turtle only breaks it if it really is that block)
      // When leaving a water source horizontally, backing out (`b!`) while facing `OPP[d]` saves 2 turns when perpendicular or already facing `OPP[d]`!
      const leaving = !digIt && this.drying && this.under && this.canClose(this.pos.x, this.pos.y, this.pos.z) && this.fillSlot();
      const useBack = !digIt && this.drying && this.under && d < 4 && (this.pos.f === OPP[d] || (leaving && this.pos.f !== d));
      const faceBack = useBack && this.pos.f !== OPP[d];
      if (faceBack) ops.push(["f", OPP[d]]);
      let was = this.pidAt(tx, ty, tz);
      // During drying, probe stale AIR ahead in the same batch (0 extra turns/round-trips) so flooded tunnels appear on the live map immediately!
      const probeAhead = !digIt && !useBack && !justLooked && this.drying && (was === 1 || this.world.name(was) === "minecraft:cave_air");
      if (probeAhead) ops.push(["i", d]);
      ops.push(useBack ? ["b!"] : ["m!", d]);
      const nf = useBack ? OPP[d] : (d < 4 ? d : this.pos.f);
      const sdirs = scan === "none" ? [] : this.scanDirs(tx, ty, tz, nf, scan === "all" ? true : (scan === "u" || scan === "u!" || scan === "uf" || scan === "udf") ? scan : false, leaving ? OPP[d] : opt.next);
      for (const sd of sdirs) ops.push(["i", sd]);
      if (!this.fleet.tryReserve(this, tx, ty, tz)) { await sleep(100); continue; }
      was = this.pidAt(tx, ty, tz);
      let res;
      try { res = await this.exec(ops); } finally { this.fleet.unreserve(this); }
      let i = 0;
      let dug = false;
      if (digIt) {
        const dr = res[i++];
        if (dr && !dr[0] && dr[1] && dr[1].n) { // something else is there: remember it and decide again
          this.log(2, `left ${dr[1].n} at ${tx} ${ty} ${tz} alone (the map said ${want})`);
          this.applyLooks([d], [[true, dr[1]]], { ...this.pos });
          continue;
        }
        dug = !!(dr && dr[0]) && dr[1] !== "air";
        if (dug) {
          this.stats.dug++;
          if (c === RES) {
            this.stats.ores++;
            this.learn(before);
            this.log(2, `ore ${want} at ${tx} ${ty} ${tz}`);
          }
        }
      }
      if (faceBack) i++;
      if (probeAhead) {
        this.applyLooks([d], [res[i++]], { x: tx - DX[d], y: ty - DY[d], z: tz - DZ[d] });
        was = this.pidAt(tx, ty, tz);
      }
      const mr = res[i++];
      if (mr && mr[0]) {
        this.stats.moves++;
        const left = this.didMove({ x: tx - DX[d], y: ty - DY[d], z: tz - DZ[d] }, was);
        this.record(tx, ty, tz, AIR);
        if (sdirs.length) {
          this.applyLooks(sdirs, res.slice(i), { x: tx, y: ty, z: tz });
          this.soaked();
        }
        if (left && this.drying) await this.fill(OPP[d]);
        await this.drinkAround();
        await this.burnLava();
        this.log(3, `at ${this.posText()} fuel ${this.fuel}`);
        await this.checkInv();
        if (++this.sinceGps >= GPS_EVERY) await this.checkGps();
        return { ok: true, cls: c, scanned: sdirs };
      }
      const err = String((mr && mr[1]) || "");
      if (/fuel/i.test(err)) {
        this.log(1, `OUT OF FUEL at ${this.posText()}`);
        if (!(await this.refuelInv(this.fuel + 1000)) && this.fuel <= 0) {
          await this.waitForFuel(Math.min(1000, this.fuelLimit));
          if (this.fuel <= 0) return { ok: false, why: "fuel" };
        }
      } else if (/too (low|high) to move/i.test(err)) { // the bottom or top of the world
        this.markTemp(tx, ty, tz);
        return { ok: false, why: "edge of the world" };
      } else {
        this.log(3, `move ${DIRNAME[d]} failed: ${err} (attempt ${attempt})`);
        force = true;
        if (attempt > 2) await this.exec([["a", d]]);
      }
      if (digIt && !dug && attempt > 4) {
        this.log(1, `can't dig ${this.world.name(this.pidAt(tx, ty, tz))} at ${tx} ${ty} ${tz}`);
        this.markTemp(tx, ty, tz);
        return { ok: false, why: "undiggable" };
      }
    }
    this.log(1, `step ${DIRNAME[d]} from ${this.posText()}: gave up after 64 attempts`);
    this.markTemp(...this.nb(d));
    return { ok: false, why: "blocked" };
  }

  // How many of the next moves can go in one message: only through blocks known to be air, with everything around them seen, nobody
  // in the way and nothing to do there (ores, lava to drink, fillable water). The turtle stops at the first move that fails.
  clearAhead(path, i, scan, grab) {
    if (this.under || this.wet || this.sinceGps + MOVES >= GPS_EVERY) return [];
    const out = [], lava = this.wantsLava(), l = this.fleet.lava;
    let { x, y, z, f } = this.pos;
    for (; out.length < MOVES && i < path.length; i++) {
      const d = path[i];
      x += DX[d]; y += DY[d]; z += DZ[d];
      if (d < 4) f = d;
      const pid = this.pidAt(x, y, z), nm = pid === 1 ? AIR : this.world.name(pid);
      if ((nm !== AIR && nm !== "minecraft:cave_air") || this.fleet.occupant(this, x, y, z)) break;
      if (scan !== "none" && this.scanDirs(x, y, z, f, scan === "all").length) break;
      let stop = false;
      if (grab || lava || this.drying) for (let e = 0; e < 6 && !stop; e++) {
        const a = x + DX[e], b = y + DY[e], c = z + DZ[e];
        stop = (grab && this.clsAt(a, b, c) === RES) || (lava && l.isSource(this.dim, a, b, c)) || (this.drying && this.canClose(a, b, c));
      }
      if (stop) break;
      out.push([x, y, z]);
    }
    return out;
  }
  // Returns how many of them it made.
  async stepMany(path, i, cells) {
    await this.checkpoint();
    if (cells.some((c) => this.fleet.occupant(this, ...c))) return 0;
    this.ahead = cells;
    this.gliding = cells.length;
    this.changed();
    const start = { ...this.pos }, probe = this.drying;
    const ops = [];
    for (let k = 0; k < cells.length; k++) {
      const d = path[i + k];
      // During drying, probe each stale-AIR cell ahead in the same batch (0 extra turns/round-trips) so flooded caverns light up on the live map!
      if (probe) ops.push(["i", d]);
      ops.push(["m!", d]);
    }
    let r;
    try { r = await this.exec(ops); } finally { this.ahead = []; this.gliding = 0; this.changed(); }
    let n = 0, px = start.x, py = start.y, pz = start.z;
    const stride = probe ? 2 : 1;
    while (n < cells.length) {
      const d = path[i + n];
      const ir = probe ? r[n * 2] : null;
      const mr = r[n * stride + (probe ? 1 : 0)];
      if (probe && ir) this.applyLooks([d], [ir], { x: px, y: py, z: pz });
      if (!mr || !mr[0]) break;
      const [cx, cy, cz] = cells[n];
      if (probe) {
        const was = this.pidAt(cx, cy, cz), savedPos = this.pos;
        try {
          this.pos = { x: cx, y: cy, z: cz, f: d < 4 ? d : savedPos.f };
          this.didMove({ x: px, y: py, z: pz }, was);
        } finally { this.pos = savedPos; }
      }
      this.record(cx, cy, cz, AIR);
      this.stats.moves++;
      this.route.shift();
      px = cx; py = cy; pz = cz;
      n++;
    }
    if (n) {
      this.sinceGps += n;
      this.log(3, `at ${this.posText()} fuel ${this.fuel} (${n} moves)`);
      await this.drinkAround();
      await this.burnLava();
      await this.checkInv();
    }
    return n;
  }

  // Undo a move made in direction d (steps backwards when that saves turns).
  async goBack(d) {
    const od = OPP[d];
    const f = this.pos.f;
    if (d >= 4 || TURNS[(od - f + 4) % 4] < TURNS[(d - f + 4) % 4]) return this.step(od, { scan: "none" });
    const [tx, ty, tz] = this.nb(od);
    const t = await this.traffic(tx, ty, tz);
    if (t === "moved") return { ok: false, why: "pulled over" };
    if (t !== true || !this.fleet.tryReserve(this, tx, ty, tz)) return this.step(od, { scan: "none" });
    let r;
    const from = { ...this.pos }, was = this.pidAt(tx, ty, tz);
    try { r = await this.exec([["f", d], ["b"]]); } finally { this.fleet.unreserve(this); }
    if (r[1] && r[1][0]) { this.stats.moves++; this.didMove(from, was); return { ok: true }; }
    return this.step(od, { scan: "none" });
  }

  // ---------------------------------------------------------------- planning + travel
  planRoute(g, forbidHits = 0) {
    const t0 = performance.now();
    const { blocked: all, soft } = this.fleet.obstacles(this);
    const blocked = [];
    for (let i = 0; i < all.length; i++) {
      const c = all[i];
      if (c[0] !== g.x || c[1] !== g.y || c[2] !== g.z) blocked.push(c); // someone on the goal itself: go up to them
    }
    // During drying, prefer open tunnels over digging sculk/stone shortcuts or probing unmapped walls.
    // On repeated forbidden-block hits (e.g. Trial Chamber / Ancient City wall), escalate unknownCost sharply to detour via known air!
    let unk = this.drying ? Math.max(this.cfg.unknownCost, 6) : this.cfg.unknownCost;
    if (forbidHits >= 2) unk = Math.min(60, unk * (2 ** Math.min(forbidHits - 1, 4)));
    const dg = this.drying ? Math.max(this.cfg.digCost, 6) : this.cfg.digCost;
    const cfg = (unk !== this.cfg.unknownCost || dg !== this.cfg.digCost) ? { ...this.cfg, unknownCost: unk, digCost: dg } : this.cfg;
    const clsArr = this.clsTable(this.noOres);
    const worldDim = this.world.dim(this.dim);
    const read = this.world.reader(this.dim);
    const ctx = { read, worldDim, cls: (p) => clsArr[p], clsArr, cfg, blocked, soft, temp: this.liveTemp() };
    let use = ctx;
    const f = this.fleet, inside = f.inArea(this, this.pos.x, this.pos.y, this.pos.z) && f.inArea(this, g.x, g.y, g.z);
    let r, how = "planner";
    if (inside) { // not out of the mining area, not through its edge, and not through a block that keeps water out: only if there's no other way
      const b = f.areaBounds(this), hasPlaced = f.placed.size > 0;
      const insideOpt = {
        x0: b.x0, x1: b.x1, y0: b.y0, y1: b.y1, z0: b.z0, z1: b.z1,
        hasPlaced, placedCells: hasPlaced ? f.placedCells : null, fillPids: hasPlaced ? this.fillPidTable() : null,
      };
      use = { ...ctx, inside: insideOpt };
      r = plan(use, this.pos, g);
    }
    this.boxedIn = inside && !r.path && r.sealed && !r.waitable && !!r.hitFence; // (walled in by placed blocks or closed edge: allow digging out)
    // Skip redundant second search if the first failed as sealed WITHOUT ever hitting the mining-area boundary or a placed block!
    const needFallback = !inside || (!r.path && (!r.sealed || r.hitFence) && (!this.drying || this.boxedIn));
    if (needFallback) r = plan(use = ctx, this.pos, g);
    if (!r.path && !r.sealed) {
      // For wide-space astar fallback, keep read-closure semantics if inside fence mattered
      if (use.inside) {
        const { x0, x1, y0, y1, z0, z1, hasPlaced, placedCells, fillPids } = use.inside;
        const wall = this.world.pid("minecraft:bedrock");
        use = {
          ...ctx,
          read: (x, y, z) => {
            if (x < x0 || x > x1 || y < y0 || y > y1 || z < z0 || z > z1) return wall;
            const p = read(x, y, z);
            if (p && clsArr[p] === PASS) return p;
            if (y === y1 || x === x0 || x === x1 || z === z0 || z === z1) return wall;
            if (hasPlaced && p && fillPids[p] && placedCells.get(x, y, z)) return wall;
            return p;
          },
        };
      }
      r = astar(use, this.pos, g);
      how = "greedy";
    }
    const elapsed = performance.now() - t0;
    notePlanTime(elapsed);
    r.ms = Math.round(elapsed);
    r.how = how;
    return r;
  }
  setRoute(path) {
    const out = [];
    let { x, y, z } = this.pos;
    for (const d of path.slice(0, 96)) { x += DX[d]; y += DY[d]; z += DZ[d]; out.push([x, y, z]); }
    this.route = out;
    this.changed();
  }

  // opt.abortable: stop when we must head home. opt.scan: grab ores met on the way.
  // opt.until(): stop early when it returns true.
  // False if it can't get there; then `sealed` tells if that's because blocks it may not dig are all around it.
  async travelTo(gx, gy, gz, opt = {}) {
    let fails = 0, forbidHits = 0;
    this.sealed = false;
    try {
      for (let iter = 0; iter < 80; iter++) {
        await this.checkpoint();
        if (this.at(gx, gy, gz)) return true;
        if (this.clsAt(gx, gy, gz) === FORBID) return false;
        if (opt.abortable && await this.mustReturn()) return "abort";
        if (opt.until && opt.until()) return "until";
        const yld = yieldIfPlanBusy();
        if (yld) { await yld; await this.checkpoint(); }
        const r = this.planRoute({ x: gx, y: gy, z: gz }, forbidHits);
        this.log(2, `path ${this.posText()} -> ${gx} ${gy} ${gz}: ${r.how} ${r.found ? "full" : r.path ? "partial" : "NONE"}, ` +
          `${r.path ? r.path.length : 0} steps (${r.walked || 0} through known tunnels), cost ${(r.cost || 0).toFixed(1)}, ${r.expanded} nodes, ${r.ms}ms`);
        if (!r.path) {
          if (r.sealed && !r.waitable) { // waiting won't help (the pause is for callers that try again right away)
            this.sealed = true;
            await sleep(250);
            return false;
          }
          if (++fails > 6) return false;
          this.temp.clear();
          await sleep(1000 * fails);
          continue;
        }
        this.setRoute(r.path);
        const start = this.here();
        const path = r.path;
        let failed = -1;
        for (let i = 0; i < path.length; i++) {
          if (opt.abortable && await this.mustReturn()) return "abort";
          if (opt.until && opt.until()) return "until";
          const grab = opt.scan && !this.returnFlag;
          const scan = this.recall || opt.noWallScan ? "none" : this.cfg.scanWalls ? "all" : grab ? "ud" : "none";
          const cells = failed === i ? [] : this.clearAhead(path, i, scan, grab);
          while (opt.until && cells.length && dist3(...cells[cells.length - 1], gx, gy, gz) < 3) cells.pop(); // (it may want to stop just before it's there)
          if (cells.length > 1) {
            const n = await this.stepMany(path, i, cells);
            if (n < cells.length) failed = i + n; // (something's there: one by one)
            i += n - 1;
            continue;
          }
          const s = await this.step(path[i], { scan, around: i < path.length - 1, next: path[i + 1] });
          if (!s.ok) {
            this.log(2, `path step ${i + 1}/${path.length} ${DIRNAME[path[i]]} blocked (${s.why}${s.other ? " #" + s.other.id : ""}), replanning`);
            if (s.why === "fuel") return false;
            if (s.why === "forbidden") forbidHits++;
            break;
          }
          this.route.shift();
          if (grab) {
            if (!this.cfg.scanWalls && s.cls === RES) await this.scanAll();
            const here = this.here();
            this.veinLeft = this.cfg.maxVein;
            await this.mineNeighbors(0, path[i + 1] ?? -1);
            if (this.here() !== here) break;
          }
        }
        if (this.here() === start) {
          if (++fails > 8) { this.log(1, `travel to ${gx} ${gy} ${gz} failed: no progress`); return false; }
          await sleep(250 * fails);
        } else fails = 0;
      }
      return this.at(gx, gy, gz);
    } finally {
      this.route = [];
      this.changed();
    }
  }

  // Mine every known resource next to us, following veins depth-first (never out of the mining area).
  async mineNeighbors(depth, exclude) {
    const tried = new Set();
    while (!this.returnFlag && !this.recall && this.veinLeft > 0) {
      let best = -1, bestCost = 0;
      for (let d = 0; d < 6; d++) {
        if (d === exclude) continue;
        const [x, y, z] = this.nb(d);
        const k = cs(x, y, z);
        if (this.clsAt(x, y, z) === RES && this.fleet.inArea(this, x, y, z) && !tried.has(k) && !this.isTemp(k) && !this.fleet.occupant(this, x, y, z)) {
          const c = d >= 4 ? 0 : TURNS[(d - this.pos.f + 4) % 4];
          if (best < 0 || c < bestCost) { best = d; bestCost = c; }
        }
      }
      if (best < 0) return;
      tried.add(cs(...this.nb(best)));
      if (this.freeSlots() === 0) {
        await this.purge();
        if (this.freeSlots() === 0) { this.returnFlag = true; this.returnWhy = "inventory full"; return; }
      }
      const here = this.here();
      const deeper = depth < this.cfg.maxVeinDepth;
      const s = await this.step(best, { scan: deeper ? "all" : "none", noWait: true });
      if (!s.ok) continue;
      this.veinLeft--;
      const child = this.here();
      if (deeper) await this.mineNeighbors(depth + 1, -1);
      if (this.here() !== child) return;
      await this.goBack(best);
      if (this.here() !== here) return;
    }
  }

  // ---------------------------------------------------------------- jobs
  jobCell(j, a) { return j.axis === "x" ? [a, j.y, j.c] : [j.c, j.y, a]; }

  async runBranch(j, end) {
    const fromLo = end === 1;
    const stepA = fromLo ? 1 : -1;
    const dir = j.axis === "x" ? (fromLo ? 1 : 3) : (fromLo ? 2 : 0);
    let a = fromLo ? j.lo : j.hi;
    this.jobText = `y${j.y} ${j.axis === "x" ? "z" : "x"}${j.c} ${j.lo}..${j.hi}`;
    this.setStatus("Travelling to tunnel");
    this.log(2, `job ${j.id} from ${fromLo ? "lo" : "hi"} end (${j.lo}..${j.hi})`);
    let [tx, ty, tz] = this.jobCell(j, a);
    const r = await this.travelTo(tx, ty, tz, { abortable: true, scan: this.cfg.mineOnTravel });
    if (r !== true) {
      const no = this.clsAt(tx, ty, tz) === FORBID;
      if (r === false && (no || this.sealed)) {
        this.log(2, `job ${j.id}: ${tx} ${ty} ${tz} is ${no ? this.world.name(this.pidAt(tx, ty, tz)) : "walled in"}, skipping it`);
        this.fleet.advance(j, a, fromLo);
        return true;
      }
      return r;
    }
    this.setStatus("Digging tunnel");
    for (;;) {
      if (j.owner !== this.id) return true; // (job reassigned)
      const p = this.pos;
      const dirs = this.scanDirs(p.x, p.y, p.z, p.f, false);
      for (const sd of [(dir + 3) % 4, (dir + 1) % 4]) {
        const [x, y, z] = this.nb(sd);
        if (!this.pidAt(x, y, z)) dirs.push(sd);
      }
      await this.look(dirs);
      this.veinLeft = this.cfg.maxVein;
      await this.mineNeighbors(0, dir);
      if (!this.at(tx, ty, tz)) {
        const r2 = await this.travelTo(tx, ty, tz, { abortable: true });
        if (r2 !== true) return r2;
      }
      this.fleet.advance(j, a, fromLo);
      this.jobText = `y${j.y} ${j.axis === "x" ? "z" : "x"}${j.c} ${j.lo}..${j.hi}`;
      if (j.done) { this.log(2, `job ${j.id} done`); return true; }
      if (await this.mustReturn()) return "abort";
      a += stepA;
      [tx, ty, tz] = this.jobCell(j, a);
      const s = await this.step(dir, { scan: "all" });
      if (!s.ok) {
        if (s.why === "fuel") return false;
        if (s.why === "bot") return "bot";
        this.log(2, `job ${j.id}: can't pass ${tx} ${ty} ${tz} (${s.why}), skipping block`);
        this.fleet.advance(j, a, fromLo);
        return true;
      }
    }
  }

  async runOre(t) {
    this.jobText = `ore at ${t.x} ${t.y} ${t.z}`;
    this.setStatus("Fetching known ore");
    const r = await this.travelTo(t.x, t.y, t.z, { abortable: true, scan: true });
    if (r === "abort") return r;
    if (r !== true) {
      this.log(2, `ore at ${t.x} ${t.y} ${t.z} unreachable, skipping`);
      this.fleet.skipOre(this, t.k);
      return false;
    }
    return true;
  }

  // ---------------------------------------------------------------- home
  // Get a free side of the chest and park there. Sides are handed out first come,
  // first served once a turtle is close (claimRadius); when all are taken it waits
  // in a spot of its own near the chest, out of everyone's way.
  async gotoDock(kind) {
    let wait = 2000, parked = false;
    this.spot = null;
    const dist = (c) => dist3(this.pos.x, this.pos.y, this.pos.z, c.x, c.y, c.z);
    try {
      for (;;) {
        await this.checkpoint();
        const dp = this.fleet.dockCells(this, kind)[0];
        const claimR = this.cfg.claimRadius || 16, waitR = this.cfg.waitRadius || 6;
        const going = kind === "fuel" ? "Going to the fuel chest" : `Going home: ${this.returnWhy || "unload"}`;
        if (!this.dockClaim && dist(dp) > claimR) {
          this.setStatus(going);
          const r = await this.travelTo(dp.x, dp.y, dp.z, { until: () => dist(dp) <= claimR });
          if (r === false) {
            this.log(1, `can't get near the ${kind === "fuel" ? "fuel chest" : "chest"}, retrying`);
            this.temp.clear();
            await this.idleWait(wait);
            wait = Math.min(wait * 2, 30000);
          }
          continue;
        }
        const claim = this.fleet.acquireDock(this, kind);
        if (claim) {
          parked = false;
          this.spot = null;
          if (claim.i > 0 && this.clsAt(claim.x, claim.y, claim.z) !== PASS && !(await this.checkSide(claim))) { this.fleet.releaseDock(this); continue; }
          if (this.at(claim.x, claim.y, claim.z)) { if (claim.ad < 4) await this.exec([["f", claim.ad]]); return claim; }
          this.setStatus(going);
          const r = await this.travelTo(claim.x, claim.y, claim.z, {});
          if (r === true) { if (claim.ad < 4) await this.exec([["f", claim.ad]]); return claim; }
          this.log(1, `can't reach ${kind} dock ${claim.side} (${claim.x} ${claim.y} ${claim.z}), retrying`);
          this.fleet.releaseDock(this);
          this.temp.clear();
          this.markTemp(claim.x, claim.y, claim.z, 20000); // try another side first
          await this.idleWait(wait);
          wait = Math.min(wait * 2, 30000);
          continue;
        }
        // every side taken: wait our turn in a spot of our own
        const turn = () => this.fleet.canAcquire(this, kind);
        if (kind === "chest" && !this.spot && (this.spot = this.fleet.parkingSpot(this, 4))) {
          const s = this.spot;
          this.setStatus("Going home (chest busy)");
          const r = await this.travelTo(s.x, s.y, s.z, { until: turn });
          if (r === false) { this.markTemp(s.x, s.y, s.z); this.spot = null; }
          continue;
        }
        if (this.spot) parked = true;
        if (!this.spot && dist(dp) > waitR) {
          this.setStatus("Going home (chest busy)");
          if ((await this.travelTo(dp.x, dp.y, dp.z, { until: () => dist(dp) <= waitR || this.fleet.canAcquire(this, kind) })) === false) await this.idleWait(1000);
          continue;
        }
        if (!parked) {
          parked = true;
          const d = this.pickAside(new Set());
          if (d >= 0) {
            this.log(2, "chest busy: waiting in a side pocket");
            await this.step(d, { scan: "none", noWait: true });
          }
        }
        const ahead = this.fleet.queueAhead(this, kind);
        this.setStatus(`Waiting for a free chest side (${ahead} ahead)`);
        await this.idleWait(400);
      }
    } finally { this.spot = null; this.fleet.leaveQueue(this, kind); }
  }
  // The map says something is in the way on this side of the chest: go and look before using it.
  async checkSide(c) {
    const near = [];
    for (let d = 0; d < 6; d++) {
      const x = c.x + DX[d], y = c.y + DY[d], z = c.z + DZ[d];
      if (d !== c.ad && this.clsAt(x, y, z) === PASS) near.push({ x, y, z, d: OPP[d], far: dist3(this.pos.x, this.pos.y, this.pos.z, x, y, z) });
    }
    near.sort((a, b) => a.far - b.far);
    for (const n of near.slice(0, 2)) {
      if ((await this.travelTo(n.x, n.y, n.z, {})) !== true) continue;
      if ((await this.look([n.d]))[0] === PASS) { this.log(2, `the ${c.side} side of the chest is open`); return true; }
      break;
    }
    this.fleet.sideBlocked(this, c.cell);
    this.log(2, `the ${c.side} side of the chest is blocked by ${this.world.name(this.pidAt(c.x, c.y, c.z))}`);
    return false;
  }
  // Is there really a chest in direction `ad`? true, or what is there instead.
  async lookForChest(ad) {
    const r = (await this.exec([["i", ad]]))[0];
    const name = r && r[0] && r[1] ? String(r[1].n) : null;
    if (!name || CHEST.test(name)) return name ? true : "nothing";
    if (/pipe|cable|conduit|duct|turtle/.test(name)) return name;
    const p = (await this.exec([["lua", `peripheral.hasType("${ad === UP ? "top" : ad === DOWN ? "bottom" : "front"}", "inventory")`]]))[0];
    return p && p[0] && p[1] === "true" ? true : name; // (any other block that holds items)
  }
  misplacedText() {
    if (this.misplaced.gps) return `No chest at the chest position: found ${this.misplaced.found}. Check it in Config`;
    return `Position is off: ${this.misplaced.found} where the chest should be. Set its position`;
  }

  // Unload everything worth keeping into the chest in direction `ad`.
  async dump(ad) {
    let found = await this.lookForChest(ad);
    if (found !== true) await this.noChest(ad, found);
    if (this.cfg.useMinedFuel) await this.refuelInv(this.cfg.fuelTarget);
    await this.burnLava();
    let total = 0;
    for (let waits = 0; ; waits++) {
      if (waits && (found = await this.lookForChest(ad)) !== true) await this.noChest(ad, found);
      // never unload the last bucket, even when it's full of lava
      let keptBucket = false;
      const lastFull = this.findItem("minecraft:bucket") ? -1 : this.findItem("minecraft:lava_bucket") - 1;
      const slots = [];
      // keep the biggest stack of fuel on board as a reserve (the rest goes in the chest)
      let fuelSlot = -1;
      if (this.cfg.keepFuelStack !== false) {
        this.inv.forEach((s, i) => {
          if (s && s.name !== "minecraft:lava_bucket" && this.cfg.match.fuel(s.name) && (fuelSlot < 0 || s.count > this.inv[fuelSlot].count)) fuelSlot = i;
        });
      }
      this.inv.forEach((s, i) => {
        if (!s) return;
        let keepIt = (!this.cfg.storeJunk && this.isJunk(s.name)) || i === fuelSlot || i === lastFull;
        if (s.name === "minecraft:bucket" && !keptBucket) { keptBucket = true; keepIt = true; }
        if (!keepIt) slots.push(i + 1);
      });
      if (!slots.length) break;
      const before = this.invCounts();
      const names = slots.map((s) => this.inv[s - 1].name);
      const ops = [];
      for (const s of slots) ops.push(["s", s], ["dr", ad]);
      ops.push(["s", 1]);
      await this.exec(ops);
      let moved = 0, left = false;
      slots.forEach((s, i) => {
        const n = before[s - 1] - (this.inv[s - 1] ? this.inv[s - 1].count : 0);
        if (n > 0) { moved += n; this.log(2, `unloaded ${n}x ${names[i]}`); }
        if (this.inv[s - 1]) left = true;
      });
      total += moved;
      this.stats.delivered += moved;
      if (!left) break;
      if (waits >= 30) { this.log(1, "chest still full after 5 min, keeping the rest"); break; }
      this.log(1, "chest full (or missing), waiting");
      this.setStatus("Chest full! Waiting...");
      await this.idleWait(10000);
    }
    this.log(1, `unloaded ${total} items into the chest`);
    return total;
  }

  async waitForFuel(need) {
    while (this.fuel < need && !this.recall) {
      this.log(1, `waiting for fuel: have ${this.fuel} need ${need}`);
      this.setStatus(`Need fuel ${this.fuel}/${need}: put a ${(this.cfg.fuelItems || []).slice(0, 3).map((n) => n.replace(/^.*:/, "").replace(/_/g, " ")).join(" or ") || "lava bucket"} in the turtle`);
      const key = JSON.stringify(this.inv);
      const end = Date.now() + 15000;
      while (Date.now() < end && JSON.stringify(this.inv) === key) {
        await this.checkpoint(); // (it may be sent somewhere, or halted)
        await this.peek();
        if (await this.seekLava(true)) return; // (maybe another turtle found some)
        await this.idleWait(500);
      }
      await this.refuelInv(Math.max(need, this.cfg.fuelTarget));
    }
  }

  async refuelAtHome(need) {
    need = Math.min(need, this.fuelLimit);
    if (this.fuel >= need) return;
    await this.refuelInv(Math.max(need, this.cfg.fuelTarget));
    if (this.fuel < need && this.cfg.fuelChest) {
      await this.takeFuel(Math.max(need, Math.min(this.cfg.fuelTarget, this.fuelLimit)));
    }
    await this.waitForFuel(need);
  }
  // Burn what's in the fuel chest, up to `target`.
  async takeFuel(target) {
    const claim = await this.gotoDock("fuel");
    try {
      for (let i = 0; i < 16 && this.fuel < target && this.freeSlots(); i++) {
        const r = await this.exec([["su", claim.ad]]);
        if (!(r[0] && r[0][0])) break;
        await this.refuelInv(target);
      }
    } finally { this.releaseDockOnLeave = true; }
  }

  async goHome(reason) {
    this.log(1, `going home (${reason}) from ${this.posText()}, fuel ${this.fuel}, ${this.freeSlots()} free slots`);
    this.jobText = "-";
    this.returnWhy = this.returnWhy || reason;
    if (!this.cfg.storeJunk) await this.purge();
    const t0 = Date.now();
    const claim = await this.gotoDock("chest");
    this.log(1, `home after ${((Date.now() - t0) / 1000).toFixed(1)}s, unloading at the ${claim.side} side`);
    this.setStatus("Unloading");
    try {
      await this.dump(claim.ad);
    } finally {
      this.releaseDockOnLeave = true;
    }
    this.returnFlag = false;
    this.returnWhy = null;
    this.temp.clear();
    this.stats.trips++;
  }

  // After stopping on a dock, move aside so other turtles can unload.
  async park() {
    if (!this.dockClaim || !this.fleet.othersActive(this)) return;
    for (let i = 0; i < 3; i++) {
      const s = this.spot = this.fleet.parkingSpot(this, 7);
      if (!s) { // (nothing known around here yet: at least get off the chest)
        const d = this.pickAside(new Set());
        if (d >= 0) await this.step(d, { scan: "all", noWait: true });
        return;
      }
      this.setStatus("Parking near the chest");
      if ((await this.travelTo(s.x, s.y, s.z, {})) === true) {
        await this.look([4, 5, 0, 1, 2, 3].map((r) => (r > 3 ? r : (this.pos.f + r) % 4))); // keep the map around the chest right
        return;
      }
      this.markTemp(s.x, s.y, s.z);
    }
  }

  // ---------------------------------------------------------------- main loop
  async mainLoop() {
    this.spot = null;
    if (this.misplaced) { // (fixed if the chest is there after all)
      const found = await this.lookForChest(this.misplaced.ad);
      if (found !== true) await this.noChest(this.misplaced.ad, found);
      this.misplaced = null;
    }
    if (this.hasLoot()) {
      const claim = this.dockClaim || this.fleet.dockAt(this);
      if (claim && this.at(claim.x, claim.y, claim.z)) {
        this.setStatus("Unloading");
        if (claim.ad < 4) await this.exec([["f", claim.ad]]);
        await this.dump(claim.ad);
        this.releaseDockOnLeave = true;
      } else if (this.freeSlots() <= 3) {
        this.returnFlag = true;
        this.returnWhy = "inventory nearly full";
      }
    }
    for (;;) {
      await this.checkpoint();
      await this.checkGps();
      if (this.recall) {
        await this.goHome("recalled");
        this.recall = false;
        this.active = false;
        this.homing = false;
        await this.park();
        this.setStatus("Stopped at home. Press Start to continue.");
        return;
      }
      if (!this.returnFlag || this.returnWhy === "low fuel") {
        const low = this.returnFlag, had = this.fuel;
        if (this.filling) await this.getFuel(); else await this.seekLava(low || this.fuel < LOW_FUEL);
        if (low && this.fuel > had) { this.returnFlag = false; this.returnWhy = null; }
        if (this.recall) continue;
      }
      if (this.returnFlag) await this.goHome(this.returnWhy || "return");
      if (this.drying) { await this.dryUp(); continue; }
      const pick = this.fleet.pickJob(this);
      if (!pick && !this.cfg.levels.length) {
        this.log(1, "no tunnel heights set, so there is nowhere to dig (Config > Mining area)");
        if (this.hasLoot() || !this.fleet.dockAt(this)) await this.goHome("nothing to do");
        this.active = false;
        await this.park();
        this.setStatus("No tunnel heights: set them in Config > Mining area, then press Start");
        return;
      }
      if (!pick) {
        this.log(1, "all jobs complete");
        await this.goHome("all done");
        this.active = false;
        await this.park();
        this.setStatus("All tunnels dug! For more, raise How far out (Config > Mining area), then press Start");
        return;
      }
      const cfg = this.cfg;
      const [x, y, z] = pick.ore ? [pick.x, pick.y, pick.z] : this.jobCell(pick.job, pick.end === 1 ? pick.job.lo : pick.job.hi);
      const dp = this.dockPoint();
      const need = Math.floor((dist3(this.pos.x, this.pos.y, this.pos.z, x, y, z) + dist3(x, y, z, dp.x, dp.y, dp.z)) * cfg.fuelPathFactor) +
        cfg.fuelReserve + (this.thrifty ? 60 : cfg.minWorkFuel);
      if (this.fuel >= LOW_FUEL) this.thrifty = false;
      if (need > this.fuelLimit) {
        this.log(1, `target ${x} ${y} ${z} needs ${need} fuel > limit, skipping`);
        if (pick.ore) this.fleet.skipOre(this, pick.k); else this.fleet.finishJob(pick.job);
        continue;
      }
      if (this.fuel < need && !(await this.refuelInv(need + 500))) {
        this.log(1, `not enough fuel for ${x} ${y} ${z} (have ${this.fuel} need ${need})`);
        this.fleet.releaseJob(this, pick);
        if (await this.seekLava(true)) continue;
        if (!cfg.fuelChest && !this.thrifty) { // nothing to wait for at home: work with what's left (it always keeps enough to get back)
          this.thrifty = true;
          this.log(1, `no fuel to be had: working with the ${this.fuel} that's left, and looking for lava on the way`);
          continue;
        }
        const claim = this.fleet.dockAt(this);
        if (claim) await this.refuelAtHome(need);
        else { this.returnFlag = true; this.returnWhy = "low fuel"; }
        continue;
      }
      let r;
      try {
        r = pick.ore ? await this.runOre(pick) : await this.runBranch(pick.job, pick.end);
      } finally {
        if (r !== "bot") this.fleet.releaseJob(this, pick);
      }
      if (r === false && !pick.ore) {
        pick.job.fail++;
        this.log(1, `job ${pick.job.id} failed (${pick.job.fail}/3)`);
        if (pick.job.fail >= 3) this.fleet.finishJob(pick.job);
      }
      if (r === "bot") await this.idleWait(500);
    }
  }

  async runTask() {
    const t = this.task;
    if (t.rescue !== undefined) {
      const why = await this.restartOther(t), o = this.fleet.bots.get(t.rescue);
      if (this.task !== t) return; // (it got another command)
      this.task = null;
      this.log(1, why ? `couldn't restart #${t.rescue}: ${why}` : `restarted #${t.rescue}`);
      if (why && o && !o.online) o.setStatus(`Offline: #${this.id} couldn't restart it, ${why}`);
      this.active = t.was;
      if (!t.was) this.setStatus(why ? `Couldn't restart #${t.rescue}. Idle` : "Idle - press Start");
      this.changed();
      return;
    }
    this.setStatus(`Moving to ${t.x} ${t.y} ${t.z}`);
    const r = t.near ? await this.comeTo(t) : await this.travelTo(t.x, t.y, t.z, {});
    if (this.task !== t) return; // (it got another command)
    this.task = null;
    if (!t.near) { this.setStatus(r === true ? "Arrived. Idle" : "Couldn't reach the target. Idle"); return; }
    this.log(1, (r ? "there" : "can't get any closer") + ": back to work from here");
    this.active = true;
    this.changed();
  }
  // Go to a turtle that's offline and start it, which works from right beside it: in front, above or below. If it isn't where
  // it was last seen, look for it around there. Others it comes across that are offline get started too. Returns why not, if it didn't work.
  async restartOther(t) {
    const { bots, strangers } = this.fleet, o = bots.get(t.rescue), back = () => !o || o.online, near = (c) => dist3(this.pos.x, this.pos.y, this.pos.z, c.x, c.y, c.z);
    if (back()) return null;
    const last = { ...o.pos }, places = this.fleet.around(o), moves = this.stats.moves + near(last), seen = this.looked = new Set([this.here()]);
    const start = async (d) => { // the id of the turtle on that side. "reboot" does nothing to one that's switched off
      const off = [...bots.values()].filter((b) => !b.online).map((b) => `[${b.id}]=1`).join();
      const r = await this.exec([["f", d], ["lua", `(function() local s = "${d === UP ? "top" : d === DOWN ? "bottom" : "front"}" if peripheral.getType(s) ~= "turtle" then return -1 end local id = peripheral.call(s, "getID") if ({${off}})[id] then peripheral.call(s, peripheral.call(s, "isOn") and "reboot" or "turnOn") end return id end)()`]]);
      return r[1] && r[1][0] ? Number(r[1][1]) : -1;
    };
    this.setStatus(`Going to restart #${o.id}`);
    this.noOres = true;
    try {
      let found = false;
      while (!found && this.stats.moves - moves < SEARCH_MOVES) {
        await this.checkpoint();
        if (back()) return null;
        let to = null, bs = Infinity;
        const offer = (c, d) => { const v = near(c) + d; if (v < bs && !seen.has(cs(c.x, c.y, c.z))) { bs = v; to = c; } };
        offer(last, 0);
        for (const c of strangers.values()) if (c.dim === this.dim && dist3(c.x, c.y, c.z, last.x, last.y, last.z) <= SEARCH) offer(c, 0); // (someone saw a turtle there that nobody knows)
        for (const c of places) offer(c, c.d);
        if (!to) break;
        const n = strangers.size;
        if (near(to) > 1) await this.travelTo(to.x, to.y, to.z, { until: () => back() || near(to) <= 1 || strangers.size > n });
        if (back()) return null;
        if (near(to) > 1) { if (strangers.size <= n) seen.add(cs(to.x, to.y, to.z)); continue; } // (can't get there)
        const dirs = [UP, DOWN, 0, 1, 2, 3].filter((d) => { const c = this.nb(d); return !seen.has(c.join()) && (d === UP || d === DOWN || c.join() === cs(to.x, to.y, to.z)); }), res = await this.look(dirs);
        seen.add(cs(to.x, to.y, to.z));
        for (let i = 0; i < dirs.length; i++) {
          if (res[i] !== BLOCKED) continue;
          const [x, y, z] = this.nb(dirs[i]), id = await start(dirs[i]), b = bots.get(id);
          seen.add(cs(x, y, z)); strangers.delete(cs(x, y, z));
          if (!b || b.online) continue;
          b.pos = { x, y, z, f: b.pos ? b.pos.f : 0 }; b.gone = false; b.changed();
          this.log(1, `found #${id} at ${x} ${y} ${z} and started it`);
          if (b === o) found = true;
        }
        for (const b of bots.values()) if (!b.online && !b.gone && b.pos && b.dim === this.dim && seen.has(cs(b.pos.x, b.pos.y, b.pos.z)) && !(found && b === o)) b.gone = true;
        if (!found && o.gone) this.setStatus(`Looking for #${o.id} around ${last.x} ${last.y} ${last.z}`);
      }
      if (!found) return "it isn't anywhere near where it was last seen";
      this.setStatus(`Restarted #${o.id}, waiting for it to connect`);
      for (let i = 0; i < 60 && !back(); i++) { await this.checkpoint(); await sleep(500); }
      return back() ? null : "it was restarted but didn't connect. Look at its screen";
    } finally { this.noOres = false; this.looked = null; }
  }
  // Called to a place (see Fleet.call). It leaves ores alone on the way. Through blocks nobody has seen it goes a part
  // at a time (planning it all at once takes too long), and if its spot turns out to be walled in it takes another.
  // Close to the place is good enough: from there it goes back to work.
  async comeTo(t) {
    const tried = new Set(), to = (o) => dist3(this.pos.x, this.pos.y, this.pos.z, o.x, o.y, o.z), until = () => to(t.near) <= CLOSE;
    this.fleet.leaveQueues(this);
    if (this.dockClaim) { if (this.at(this.dockClaim.x, this.dockClaim.y, this.dockClaim.z)) this.releaseDockOnLeave = true; else this.fleet.releaseDock(this); }
    if (this.returnWhy === "low fuel") { this.returnFlag = false; this.returnWhy = null; } // (being called comes first)
    this.noOres = true;
    try {
      for (let best = Infinity, fails = 0; ;) {
        const d = to(t), p = this.pos;
        if (!d || until()) return true;
        if (d <= best - 4) { best = d; fails = 0; } else if (++fails > 3) return false;
        const hop = d > HOP + 12 && this.clsAt(t.x, t.y, t.z) !== PASS, part = (e) => Math.round(p[e] + (t[e] - p[e]) * HOP / d);
        const g = hop && this.fleet.spotNear(this, { x: part("x"), y: part("y"), z: part("z") }) || t;
        if ((await this.travelTo(g.x, g.y, g.z, { until })) !== false || g !== t) continue;
        tried.add(cs(t.x, t.y, t.z));
        const s = this.fleet.spotNear(this, t.near, tried);
        if (!s) return false;
        Object.assign(t, s);
      }
    } finally { this.noOres = false; }
  }

  // A turtle with an older program would dig without checking, so it gets the new one before anything else.
  async updateAgent() {
    if (this.updateTries < 2) {
      this.updateTries++;
      this.setStatus("Updating the turtle's program");
      const r = await this.fleet.updateAgent(this);
      if (r.ok) { for (let i = 0; i < 100 && this.online; i++) await sleep(200); return; } // (it reboots and reconnects)
      this.log(1, `couldn't update the turtle's program: ${r.output}`);
    }
    this.setStatus("Won't dig: this turtle needs the new program. Press update");
    await sleep(1000);
  }

  life() { const gen = ++this.gen; return brain.run({ bot: this, gen }, () => this.live(gen)); }
  async live(gen) {
    while (this.online && this.gen === gen) {
      try {
        this.hardStop = false;
        if (this.agentVer < SAFE_AGENT) { await this.updateAgent(); continue; }
        this.updateTries = 0;
        await this.peek();
        await this.burnLava();
        await this.equipModem();
        if (this.hasModem() && !this.gps && Date.now() >= this.gpsNext) await this.syncGps();
        if (!this.pos) {
          this.setStatus(this.hasModem() ? "Position unknown: no GPS signal" : "Position unknown: give it a wireless modem for GPS, or set it by hand");
          await this.idleWait(1000);
          continue;
        }
        if ((this.task || this.active || this.filling || this.drying) && this.gps && !this.facingSure && !(await this.findFacing()) && this.facingSuspect) {
          this.setStatus("Position: walled in, can't tell which way it faces. Clear a block beside it");
          await this.idleWait(3000);
          continue;
        }
        if (this.task) { await this.runTask(); continue; }
        if (!this.active) {
          if (this.lost) { if (!/^Missing/.test(this.status)) this.setStatus("Missing: waiting to be found"); await this.idleWait(1000); continue; }
          if (this.misplaced) { this.setStatus(this.misplacedText()); await this.idleWait(1000); continue; }
          if (this.filling) { await this.fillUp(); continue; }
          if (this.drying) { await this.dryUp(); continue; }
          if (!/^(Stopped|All tunnels|No tunnel|Arrived|Couldn't|Halted|Idle|Found)/.test(this.status)) this.setStatus("Idle - press Start");
          await this.idleWait(1000);
          continue;
        }
        await this.mainLoop();
      } catch (e) {
        if (e instanceof Disconnected || !this.online || this.gen !== gen) return;
        if (e instanceof Stopped) { this.route = []; if (!this.task && !this.active && !this.filling && !this.drying) this.setStatus("Halted"); continue; }
        if (e instanceof Relocated) {
          this.route = [];
          if (this.dockClaim && !this.at(this.dockClaim.x, this.dockClaim.y, this.dockClaim.z)) this.fleet.releaseDock(this);
          continue;
        }
        if (e instanceof Misplaced) {
          this.known = false;
          this.misplaced = { ad: e.ad, found: e.found, gps: e.gps };
          this.active = this.recall = this.returnFlag = this.homing = false;
          this.route = [];
          this.fleet.releaseDock(this);
          this.log(1, `stopped without unloading: found ${e.found} where the chest should be, ${e.gps ? "and the GPS says the position is right. Check the chest position" : `so this turtle isn't at ${this.posText()}. Set its position`}, then press Start`);
          this.setStatus(this.misplacedText());
          continue;
        }
        this.log(1, `error: ${e && e.stack || e}`);
        this.setStatus(`Error: ${e && e.message} (retrying)`);
        await sleep(5000);
      }
    }
  }

  // ---------------------------------------------------------------- for the viewer / persistence
  snapshot() {
    return {
      id: this.id, name: this.name, online: this.online, pos: this.pos,
      fuel: Number.isFinite(this.fuel) ? this.fuel : "unlimited", fuelLimit: Number.isFinite(this.fuelLimit) ? this.fuelLimit : null,
      tools: this.tools, inv: this.inv, status: this.status, job: this.jobText, active: this.active,
      paused: this.paused, recall: this.recall, filling: this.filling, drying: this.drying, returnWhy: this.returnWhy, waiting: this.waiting,
      misplaced: this.misplaced, gps: this.gps, known: this.known, lost: this.lost, stats: this.stats, levels: this.cfg.levels, dim: this.dim, route: this.route,
      ahead: this.gliding || 0, dock: this.dockClaim ? this.dockClaim.side : null, lastSeen: this.lastSeen, agentVer: this.agentVer || null,
      chest: this.cfg.chest || null,
    };
  }
  persist() {
    return {
      pos: this.pos, fuel: Number.isFinite(this.fuel) ? this.fuel : 0, fuelLimit: Number.isFinite(this.fuelLimit) ? this.fuelLimit : 1e9,
      inv: this.inv, tools: this.tools, label: this.label, stats: this.stats, active: this.active, lastSeen: this.lastSeen, misplaced: this.misplaced || undefined, facingSuspect: this.facingSuspect || undefined, foundPos: this.foundPos || undefined, known: this.known || undefined, homing: this.homing || undefined, lost: this.lost || undefined, filling: this.filling || undefined, drying: this.drying || undefined,
    };
  }
}

module.exports = { LOW_FUEL, SEARCH, Bot };

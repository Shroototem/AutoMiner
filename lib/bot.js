// One turtle's brain. The turtle itself only runs primitive commands sent as
// batches ("dig, move, inspect up, inspect down..."); everything else -
// mapping, planning, mining, fuel, unloading, swarm traffic - happens here.
"use strict";
const fs = require("fs");
const path = require("path");
const { AsyncLocalStorage } = require("async_hooks");
const { PASS, MINE, FORBID, RES } = require("./config");
const { plan, astar, DX, DY, DZ, OPP } = require("./planner");

const UP = 4, DOWN = 5, BLOCKED = 9;
const SAFE_AGENT = 4; // first turtle program that checks the real block before it digs
const TURNS = [0, 1, 2, 1];
const DIRNAME = ["N", "E", "S", "W", "U", "D"];
const AIR = "minecraft:air";
const GPS_EVERY = 40; // moves between two looks at the GPS
const LOW_FUEL = 5000; // with less than this, lava is worth a long way
const CLOSE = 5; // a turtle that's called is there when it's this close
const HOP = 28; // how far a turtle that's called plans ahead through blocks nobody has seen
const MODEM = /^computercraft:wireless_modem/; // (the ender modem is wireless_modem_advanced)
const CHEST = /(^|[:_/])(chest|barrel|crate|shulker_box|drawers?|vault|locker|cabinet)([_/]|$)/;
const cs = (x, y, z) => `${x},${y},${z}`;
const brain = new AsyncLocalStorage(); // which life of which turtle this code belongs to
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const dist3 = (ax, ay, az, bx, by, bz) => Math.abs(ax - bx) + Math.abs(ay - by) + Math.abs(az - bz);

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

  get cfg() { return this.fleet.config.forBot(this.id); }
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
    this.label = hello.label || null;
    this.agentVer = Number(hello.ver) || 0;
    this.tools = { left: hello.tools && hello.tools.left || null, right: hello.tools && hello.tools.right || null };
    this.fuelLimit = hello.fuelLimit === "unlimited" ? Infinity : Number(hello.fuelLimit) || 20000;
    this.resetGps();
    this.applyStatus(hello);
    this.lastSeen = Date.now();
    this.log(1, `connected (agent v${hello.ver}), fuel ${this.fuel}, ${this.pos ? "at " + this.posText() : "position unknown"}`);
    this.paused = false; // (a recall goes on where it was)
    if (!this.pos && !this.foundPos) {
      const s = this.cfg.start;
      if (s && Number.isFinite(s.x)) this.setPos(s.x, s.y, s.z, s.f || 0).catch(() => {});
    }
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
    if (Array.isArray(msg.inv)) this.inv = msg.inv.map((e) => (Array.isArray(e) ? { name: e[0], count: e[1] } : null));
    if (msg.sel) this.sel = msg.sel;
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

  // Run a batch of turtle commands; resolves with one [ok, value] per command.
  // Commands ending in "!" stop the batch when they fail.
  // After a reconnect a new life starts: the old one has to end, also if it slept through it.
  stale() { const g = brain.getStore(); return !!g && g.bot === this && g.gen !== this.gen; }
  exec(ops) {
    const run = () => {
      if (!this.online || this.stale()) return Promise.reject(new Disconnected());
      const n = ++this.seq;
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          if (this.pending && this.pending.n === n) { this.pending = null; reject(new Error("turtle did not answer")); }
        }, 30000 + ops.length * 3000);
        this.pending = { n, resolve, reject, timer, t0: Date.now() };
        this.send({ t: "do", n, ops });
      });
    };
    const p = this.chain.then(run, run);
    this.chain = p.catch(() => {});
    return p;
  }

  async setPos(x, y, z, f) {
    if (!this.online) throw new Error("turtle is offline");
    const run = () => new Promise((resolve, reject) => {
      if (!this.online) return reject(new Disconnected());
      const n = ++this.seq;
      const timer = setTimeout(() => { if (this.pending && this.pending.n === n) this.pending = null; reject(new Error("turtle did not answer")); }, 10000);
      this.pending = { n, resolve, reject, timer };
      this.send({ t: "setpos", n, x, y, z, f });
    });
    const p = this.chain.then(run, run);
    this.chain = p.catch(() => {});
    await p;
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
    this.fleet.saveSoon();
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
          this.fleet.saveSoon();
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
    if (this.lost && ["start", "home", "recall", "stop", "goto"].includes(cmd)) { this.log(1, `ignored "${cmd}": nobody knows where it is. Click Find missing, or set its position`); return true; }
    if (cmd === "halt") this.fleet.finder.drop(this);
    if (cmd !== "pause" && cmd !== "resume") this.noOres = this.homing = false;
    switch (cmd) {
      case "start": this.active = true; this.recall = false; this.paused = false; this.task = null; this.log(1, "started"); break;
      case "home": case "recall": case "stop":
        this.recall = true; this.paused = false; this.task = null;
        if (!this.active) { this.active = true; this.recallOnly = true; }
        this.log(1, "recall: going home to unload, then stopping");
        break;
      case "halt": this.active = false; this.recall = false; this.task = null; this.hardStop = true; this.log(1, "halted in place"); break;
      case "pause": this.paused = true; this.log(1, "pause requested"); break;
      case "resume": this.paused = false; break;
      case "goto":
        this.active = this.recall = this.recallOnly = false; this.hardStop = true;
        this.task = { type: "goto", x: Math.round(args.x), y: Math.round(args.y), z: Math.round(args.z), near: args.near || null, rescue: args.rescue };
        this.log(1, `manual move to ${this.task.x} ${this.task.y} ${this.task.z}`);
        break;
      default: throw new Error("unknown command " + cmd);
    }
    this.changed();
    return true;
  }

  // ---------------------------------------------------------------- world helpers
  posText() { const p = this.pos; return p ? `${p.x} ${p.y} ${p.z} ${DIRNAME[p.f]}` : "?"; }
  pidAt(x, y, z) { return this.world.get(this.dim, x, y, z); }
  clsAt(x, y, z) { const p = this.pidAt(x, y, z); return p ? this.cfg.classify(p, this.world.palette) : -1; }
  nb(d, p = this.pos) { return [p.x + DX[d], p.y + DY[d], p.z + DZ[d]]; }
  here() { return cs(this.pos.x, this.pos.y, this.pos.z); }
  at(x, y, z) { return this.pos.x === x && this.pos.y === y && this.pos.z === z; }
  record(x, y, z, name, tags) {
    const pid = this.world.pid(name, tags);
    this.world.set(this.dim, x, y, z, pid);
    return this.cfg.classify(pid, this.world.palette);
  }
  markTemp(x, y, z, ms = 120000) { this.temp.set(cs(x, y, z), Date.now() + ms); }
  isTemp(k) { const t = this.temp.get(k); if (t === undefined) return false; if (t < Date.now()) { this.temp.delete(k); return false; } return true; }
  liveTemp() { const now = Date.now(); const s = new Set(); for (const [k, t] of this.temp) if (t > now) s.add(k); else this.temp.delete(k); return s; }

  // ---------------------------------------------------------------- inventory
  freeSlots() { return this.inv.filter((s) => !s).length; }
  isJunk(name) { return this.cfg.isJunk(name) && !this.fleet.keep.has(name); }
  findItem(name) { const i = this.inv.findIndex((s) => s && s.name === name); return i < 0 ? 0 : i + 1; }
  hasLoot() { return this.inv.some((s) => s && !this.isJunk(s.name) && s.name !== "minecraft:bucket"); }
  invCounts() { return this.inv.map((s) => (s ? s.count : 0)); }
  learn(before) {
    this.inv.forEach((s, i) => {
      if (s && s.count > before[i] && this.fleet.learnKeeper(s.name)) this.log(1, `learned keeper item ${s.name}`);
    });
  }
  async purge() {
    const junk = [];
    this.inv.forEach((s, i) => { if (s && this.isJunk(s.name)) junk.push(i + 1); });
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
      await this.purge();
      if (this.freeSlots() === 0) {
        if (!this.returnFlag) this.log(1, "inventory full of keepers -> return");
        this.returnFlag = true;
        this.returnWhy = "inventory full";
      }
    }
  }

  // ---------------------------------------------------------------- fuel
  async refuelInv(target) {
    target = Math.min(target, this.fuelLimit);
    if (this.fuel >= target) return true;
    const start = this.fuel;
    for (let s = 1; s <= 16; s++) {
      const it = this.inv[s - 1];
      if (!it || !this.cfg.match.fuel(it.name)) continue;
      const before = this.fuel;
      const r = await this.exec([["s", s], ["r", 1]]);
      if (r[1] && r[1][0]) {
        const per = this.fuel - before;
        const left = this.inv[s - 1];
        if (per > 0 && this.fuel < target && left) {
          await this.exec([["r", Math.min(Math.ceil((target - this.fuel) / per), left.count)]]);
        }
      }
      if (this.fuel >= target) break;
    }
    await this.exec([["s", 1]]);
    if (this.fuel > start) this.log(2, `refuelled ${start} -> ${this.fuel} (target ${target})`);
    return this.fuel >= target;
  }
  // Manual refuel from the viewer: burn fuel items (fuelItems) up to `target`
  // (default: a full tank). Every batch selects its own slot, so this is safe
  // to run while the turtle is busy mining.
  async refuelNow(target) {
    if (!this.online) throw new Error("turtle is offline");
    const limit = Number.isFinite(this.fuelLimit) ? this.fuelLimit : Infinity;
    target = Math.min(Number.isFinite(target) && target > 0 ? target : limit, limit);
    if (!Number.isFinite(target)) return "this turtle has unlimited fuel";
    const start = this.fuel;
    if (start >= target) return `already at ${start} (target ${target})`;
    let used = 0;
    for (let s = 1; s <= 16 && this.fuel < target; s++) {
      const it = this.inv[s - 1];
      if (!it || !this.cfg.match.fuel(it.name)) continue;
      const before = this.fuel;
      const r = await this.exec([["s", s], ["r", 1]]);
      if (!(r[1] && r[1][0])) continue;
      used++;
      const per = this.fuel - before;
      const left = this.inv[s - 1];
      if (per > 0 && this.fuel < target && left && left.count > 0) {
        const n = Math.min(Math.ceil((target - this.fuel) / per), left.count);
        const r2 = await this.exec([["s", s], ["r", n]]);
        if (r2[1] && r2[1][0]) used += n;
      }
    }
    await this.exec([["s", 1]]);
    if (this.fuel > start) {
      this.log(1, `refuelled on request: ${start} -> ${this.fuel}`);
      this.changed();
      return `refuelled ${start} -> ${this.fuel} (${used} item${used === 1 ? "" : "s"} burned)`;
    }
    return "no fuel in the inventory - put coal (or anything listed in fuelItems) in the turtle";
  }
  // An empty bucket's slot (a full one is burned first to empty it), or 0.
  async emptyBucket() {
    const slot = this.findItem("minecraft:bucket");
    if (slot) return slot;
    const full = this.findItem("minecraft:lava_bucket");
    if (full) await this.exec([["s", full], ["r", 1], ["s", 1]]);
    return this.findItem("minecraft:bucket");
  }
  wantsLava() { return this.cfg.lavaRefuel && Number.isFinite(this.fuelLimit) && this.fuelLimit - this.fuel >= 1000 && (this.fuel < this.fuelLimit / 2 || !this.fleet.needy(this)); }
  // Drink every lava source touching the turtle.
  async drinkAround() {
    for (let d = 0; d < 6; d++) {
      const [x, y, z] = this.nb(d);
      if (!this.fleet.isLava(this.dim, x, y, z)) continue;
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
      } else this.fleet.forgetLava(this.dim, x, y, z); // gone, or it was only flowing
      await this.exec([["s", 1]]);
    }
  }
  // Flowing lava comes from a source nearby: go to it and look around there. What it sees leads on, or is the source.
  async followFlow(t) {
    const near = () => dist3(this.pos.x, this.pos.y, this.pos.z, t.x, t.y, t.z), lava = () => this.fleet.flowMap(this.dim).has(cs(t.x, t.y, t.z));
    if (near() > 1) await this.travelTo(t.x, t.y, t.z, { until: () => this.recall || near() <= 1 || !lava() });
    if (near() === 1) {
      const d = [0, 1, 2, 3, 4, 5].find((e) => cs(...this.nb(e)) === cs(t.x, t.y, t.z));
      await this.look([d]); // (is it still there, and isn't it the source itself?)
      if (lava()) await this.step(d, { scan: "none" });
    }
    if (!near()) await this.scanAll();
    this.fleet.followed.add(`${this.dim}|${cs(t.x, t.y, t.z)}`);
    await this.drinkAround();
  }
  // Go and drink known lava sources. The emptier the tank, the further it is worth going;
  // `low` = we'd have to go home for fuel otherwise. True if we got any.
  async seekLava(low = false) {
    const start = this.fuel;
    try {
      for (let i = 0; i < 100 && this.wantsLava() && !this.recall; i++) {
        if (!(await this.emptyBucket())) break;
        const half = this.fuel < this.fuelLimit / 2, range = low ? (this.fuel < LOW_FUEL ? 400 : 64) : half ? 24 : 8;
        let t = this.fleet.nearestLava(this, range, low), flow = false;
        if (!t && half && (t = this.fleet.nearestFlow(this, range))) flow = true;
        if (!t) break;
        this.lavaTarget = t;
        this.jobText = `lava at ${t.x} ${t.y} ${t.z}`;
        this.setStatus(flow ? "Looking for lava: following a flow" : "Getting lava for fuel");
        if (flow) { await this.followFlow(t); continue; }
        const known = () => this.fleet.isLava(this.dim, t.x, t.y, t.z);
        await this.drinkAround();
        if (known()) await this.travelTo(t.x, t.y, t.z, { scan: this.cfg.mineOnTravel, until: () => this.recall || !known() });
        if (known() && !this.recall) this.fleet.forgetLava(this.dim, t.x, t.y, t.z); // can't get to it
      }
    } finally { this.lavaTarget = null; }
    return this.fuel > start;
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
        await sleep(Math.min(150, end - Date.now()));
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
  // Unknown neighbours of a cell, ordered for the fewest turns.
  scanDirs(x, y, z, f, all, unknown = (d) => this.pidAt(x + DX[d], y + DY[d], z + DZ[d]) === 0) {
    const dirs = [];
    if (unknown(UP)) dirs.push(UP);
    if (unknown(DOWN)) dirs.push(DOWN);
    if (!all) return dirs;
    const need = [0, 1, 2, 3].map((r) => unknown((f + r) % 4));
    if (need[0]) dirs.push(f);
    if (!(need[1] || need[2] || need[3])) return dirs;
    const hi = need[3] ? 3 : need[2] ? 2 : 1, lo = need[1] ? 1 : need[2] ? 2 : 3;
    if (hi <= 4 - lo) { for (let r = 1; r <= hi; r++) if (need[r]) dirs.push((f + r) % 4); }
    else for (let r = 3; r >= lo; r--) if (need[r]) dirs.push((f + r) % 4);
    return dirs;
  }
  applyLooks(dirs, res, at) {
    const out = [];
    dirs.forEach((d, i) => {
      const r = res[i];
      if (!r) { out.push(undefined); return; }
      const x = at.x + DX[d], y = at.y + DY[d], z = at.z + DZ[d];
      if (!r[0]) { out.push(this.record(x, y, z, AIR)); return; }
      const info = r[1] || {};
      const name = String(info.n || "unknown:block");
      if (/^computercraft:turtle/.test(name)) { // another turtle: never part of the map
        if (!this.fleet.occupant(this, x, y, z)) this.markTemp(x, y, z, 15000);
        out.push(BLOCKED);
        return;
      }
      const c = this.record(x, y, z, name, Array.isArray(info.t) ? info.t : undefined);
      if (name === "minecraft:lava" && info.s) {
        if (info.s.level === 0) this.fleet.addLava(this.dim, x, y, z); else this.fleet.addFlow(this.dim, x, y, z, info.s.level);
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
  scanUD() { return this.look(this.scanDirs(this.pos.x, this.pos.y, this.pos.z, this.pos.f, false)); }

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
  // opt.scan: "all" | "ud" | "none".  Returns { ok, cls } | { ok: false, why, other }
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
      if (c < 0 || force) [c] = await this.look([d]);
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
      if (digIt && this.agentVer < SAFE_AGENT) return { ok: false, why: "old turtle program" };
      const want = digIt ? this.world.name(this.pidAt(tx, ty, tz)) : null;
      if (digIt && c === RES && this.freeSlots() === 0) await this.purge();
      const before = digIt && c === RES ? this.invCounts() : null;
      const oreName = c === RES ? this.world.name(this.pidAt(tx, ty, tz)) : null;
      const ops = [];
      if (digIt) ops.push(["d!", d, want]); // (the turtle only breaks it if it really is that block)
      ops.push(["m!", d]);
      const nf = d < 4 ? d : this.pos.f;
      const sdirs = scan === "none" ? [] : this.scanDirs(tx, ty, tz, nf, scan === "all");
      for (const sd of sdirs) ops.push(["i", sd]);
      if (!this.fleet.tryReserve(this, tx, ty, tz)) { await sleep(100); continue; }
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
            this.log(2, `ore ${oreName} at ${tx} ${ty} ${tz}`);
          }
        }
      }
      const mr = res[i++];
      if (mr && mr[0]) {
        this.stats.moves++;
        this.record(tx, ty, tz, AIR);
        if (sdirs.length) {
          this.applyLooks(sdirs, res.slice(i), { x: tx, y: ty, z: tz });
        }
        await this.drinkAround();
        this.log(3, `at ${this.posText()} fuel ${this.fuel}`);
        await this.checkInv();
        if (++this.sinceGps >= GPS_EVERY) await this.checkGps();
        return { ok: true, cls: c };
      }
      const err = String((mr && mr[1]) || "");
      if (/fuel/i.test(err)) {
        this.log(1, `OUT OF FUEL at ${this.posText()}`);
        if (!(await this.refuelInv(this.fuel + 1000)) && this.fuel <= 0) {
          await this.waitForFuel(Math.min(1000, this.fuelLimit));
          if (this.fuel <= 0) return { ok: false, why: "fuel" };
        }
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
    try { r = await this.exec([["f", d], ["b"]]); } finally { this.fleet.unreserve(this); }
    if (r[1] && r[1][0]) { this.stats.moves++; return { ok: true }; }
    return this.step(od, { scan: "none" });
  }

  // ---------------------------------------------------------------- planning + travel
  planRoute(g) {
    const { blocked, soft } = this.fleet.obstacles(this);
    blocked.delete(cs(g.x, g.y, g.z)); // someone on the goal itself: go up to them (there is no route "around" a goal)
    const cfg = this.cfg, pal = this.world.palette;
    const ctx = { read: this.world.reader(this.dim), cls: this.noOres ? (p) => { const c = cfg.classify(p, pal); return c === RES ? FORBID : c; } : (p) => cfg.classify(p, pal), cfg, blocked, soft, temp: this.liveTemp() };
    const t0 = Date.now();
    let r = plan(ctx, this.pos, g), how = "planner";
    if (!r.path) { r = astar(ctx, this.pos, g); how = "greedy"; }
    r.ms = Date.now() - t0;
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
  async travelTo(gx, gy, gz, opt = {}) {
    let fails = 0;
    try {
      for (let iter = 0; iter < 80; iter++) {
        await this.checkpoint();
        if (this.at(gx, gy, gz)) return true;
        if (this.clsAt(gx, gy, gz) === FORBID) return false;
        if (opt.abortable && await this.mustReturn()) return "abort";
        if (opt.until && opt.until()) return "until";
        const r = this.planRoute({ x: gx, y: gy, z: gz });
        this.log(2, `path ${this.posText()} -> ${gx} ${gy} ${gz}: ${r.how} ${r.found ? "full" : r.path ? "partial" : "NONE"}, ` +
          `${r.path ? r.path.length : 0} steps (${r.walked || 0} through known tunnels), cost ${(r.cost || 0).toFixed(1)}, ${r.expanded} nodes, ${r.ms}ms`);
        if (!r.path) {
          if (++fails > 6) return false;
          this.temp.clear();
          await sleep(1000 * fails);
          continue;
        }
        this.setRoute(r.path);
        const start = this.here();
        const path = r.path;
        for (let i = 0; i < path.length; i++) {
          if (opt.abortable && await this.mustReturn()) return "abort";
          if (opt.until && opt.until()) return "until";
          const grab = opt.scan && !this.returnFlag;
          const s = await this.step(path[i], { scan: this.recall ? "none" : this.cfg.scanWalls ? "all" : grab ? "ud" : "none", around: i < path.length - 1 });
          if (!s.ok) {
            this.log(2, `path step ${i + 1}/${path.length} ${DIRNAME[path[i]]} blocked (${s.why}${s.other ? " #" + s.other.id : ""}), replanning`);
            if (s.why === "fuel") return false;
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
      if (r === false && this.clsAt(tx, ty, tz) === FORBID) {
        this.log(2, `job ${j.id}: endpoint is ${this.world.name(this.pidAt(tx, ty, tz))}, skipping it`);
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
          await this.travelTo(dp.x, dp.y, dp.z, { until: () => dist(dp) <= waitR || this.fleet.canAcquire(this, kind) });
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
        let keepIt = this.isJunk(s.name) || i === fuelSlot || i === lastFull;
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
      const claim = await this.gotoDock("fuel");
      try {
        for (let i = 0; i < 16; i++) {
          if (this.fuel >= Math.max(need, Math.min(this.cfg.fuelTarget, this.fuelLimit)) || !this.freeSlots()) break;
          const r = await this.exec([["su", claim.ad]]);
          if (!(r[0] && r[0][0])) break;
          await this.refuelInv(Math.max(need, this.cfg.fuelTarget));
        }
      } finally { this.releaseDockOnLeave = true; }
    }
    await this.waitForFuel(need);
  }

  async goHome(reason) {
    this.log(1, `going home (${reason}) from ${this.posText()}, fuel ${this.fuel}, ${this.freeSlots()} free slots`);
    this.jobText = "-";
    this.returnWhy = this.returnWhy || reason;
    await this.purge();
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
    this.fleet.saveSoon();
  }

  // After stopping on a dock, move aside so other turtles can unload.
  async park() {
    if (!this.dockClaim || !this.fleet.othersActive(this)) return;
    for (let i = 0; i < 3; i++) {
      const s = this.spot = this.fleet.parkingSpot(this, 7);
      if (!s) return;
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
    this.recall = this.recall || false;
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
        this.recallOnly = this.homing = false;
        this.fleet.saveSoon();
        await this.park();
        this.setStatus("Stopped at home. Press Start to continue.");
        return;
      }
      if (!this.returnFlag || this.returnWhy === "low fuel") {
        const low = this.returnFlag;
        if (await this.seekLava(low || this.fuel < LOW_FUEL) && low) { this.returnFlag = false; this.returnWhy = null; }
        if (this.recall) continue;
      }
      if (this.returnFlag) await this.goHome(this.returnWhy || "return");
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
      this.fleet.saveSoon();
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
  // Go to a turtle that's offline and restart it, which works from right beside it: in front, above or below.
  // Returns why not, if it didn't work.
  async restartOther(t) {
    const o = this.fleet.bots.get(t.rescue), p = { x: t.x, y: t.y, z: t.z }, near = () => dist3(this.pos.x, this.pos.y, this.pos.z, p.x, p.y, p.z);
    const back = () => !o || o.online, side = (d) => (d === UP ? "top" : d === DOWN ? "bottom" : "front");
    const press = async (d) => { // true if the turtle on that side is the one, and it was restarted
      const s = side(d), r = await this.exec([["f", d], ["lua", `(function() local s, id = "${s}", ${t.rescue} if peripheral.getType(s) ~= "turtle" then return "nobody" end if peripheral.call(s, "getID") ~= id then return "another" end peripheral.call(s, "reboot") return "ok" end)()`]]);
      return !!(r[1] && r[1][0] && r[1][1] === "ok");
    };
    this.setStatus(`Going to restart #${t.rescue}`);
    this.noOres = true;
    try {
      if (near() > 1) await this.travelTo(p.x, p.y, p.z, { until: () => back() || near() <= 1 });
      if (back()) return null;
      if (near() > 1) return "it can't get to it";
      let done = false;
      if (near() === 1) {
        const d = [0, 1, 2, 3, 4, 5].find((e) => this.nb(e).join() === [p.x, p.y, p.z].join());
        done = await press(d);
        if (!done) await this.exec([["m!", d]]); // (it stopped in the middle of a step: then it's one further)
      }
      if (!done && !near()) {
        const f = this.pos.f, dirs = [UP, DOWN, f, (f + 1) % 4, (f + 2) % 4, (f + 3) % 4], seen = await this.look(dirs);
        for (let i = 0; i < 6 && !done; i++) if (seen[i] === BLOCKED) done = await press(dirs[i]);
      }
      if (!done) return "it isn't where it was last seen";
      this.setStatus(`Restarted #${t.rescue}, waiting for it to connect`);
      for (let i = 0; i < 60 && !back(); i++) { await this.checkpoint(); await sleep(500); }
      return back() ? null : "it was restarted but didn't connect. Look at its screen";
    } finally { this.noOres = false; }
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
        await this.equipModem();
        if (this.hasModem() && !this.gps && Date.now() >= this.gpsNext) await this.syncGps();
        if (!this.pos) {
          this.setStatus(this.hasModem() ? "Position unknown: no GPS signal" : "Position unknown: give it a wireless modem for GPS, or set it by hand");
          await this.idleWait(1000);
          continue;
        }
        if ((this.task || this.active) && this.gps && !this.facingSure && !(await this.findFacing()) && this.facingSuspect) {
          this.setStatus("Position: walled in, can't tell which way it faces. Clear a block beside it");
          await this.idleWait(3000);
          continue;
        }
        if (this.task) { await this.runTask(); continue; }
        if (!this.active) {
          if (this.lost) { if (!/^Missing/.test(this.status)) this.setStatus("Missing: waiting to be found"); await this.idleWait(1000); continue; }
          if (this.misplaced) { this.setStatus(this.misplacedText()); await this.idleWait(1000); continue; }
          if (!/^(Stopped|All tunnels|No tunnel|No mining|Arrived|Couldn't|Halted|Idle|Found)/.test(this.status)) this.setStatus("Idle - press Start");
          await this.idleWait(1000);
          continue;
        }
        await this.mainLoop();
      } catch (e) {
        if (e instanceof Disconnected || !this.online || this.gen !== gen) return;
        if (e instanceof Stopped) { this.route = []; if (!this.task) this.setStatus("Halted"); continue; }
        if (e instanceof Relocated) {
          this.route = [];
          if (this.dockClaim && !this.at(this.dockClaim.x, this.dockClaim.y, this.dockClaim.z)) this.fleet.releaseDock(this);
          continue;
        }
        if (e instanceof Misplaced) {
          this.known = false;
          this.misplaced = { ad: e.ad, found: e.found, gps: e.gps };
          this.active = this.recall = this.recallOnly = this.returnFlag = this.homing = false;
          this.route = [];
          this.fleet.releaseDock(this);
          this.log(1, `stopped without unloading: found ${e.found} where the chest should be, ${e.gps ? "and the GPS says the position is right. Check the chest position" : `so this turtle isn't at ${this.posText()}. Set its position`}, then press Start`);
          this.setStatus(this.misplacedText());
          this.fleet.saveSoon();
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
      id: this.id, name: this.name, label: this.label, online: this.online, pos: this.pos,
      fuel: Number.isFinite(this.fuel) ? this.fuel : "unlimited", fuelLimit: Number.isFinite(this.fuelLimit) ? this.fuelLimit : null,
      tools: this.tools, inv: this.inv, status: this.status, job: this.jobText, active: this.active,
      paused: this.paused, recall: this.recall, returnWhy: this.returnWhy, waiting: this.waiting,
      misplaced: this.misplaced, gps: this.gps, known: this.known, lost: this.lost, stats: this.stats, levels: this.cfg.levels, dim: this.dim, route: this.route,
      dock: this.dockClaim ? this.dockClaim.side : null, lastSeen: this.lastSeen, agentVer: this.agentVer || null,
      chest: this.cfg.chest || null, overrides: Object.keys(this.fleet.config.overrides(this.id)),
    };
  }
  persist() {
    return {
      pos: this.pos, fuel: Number.isFinite(this.fuel) ? this.fuel : 0, fuelLimit: Number.isFinite(this.fuelLimit) ? this.fuelLimit : 1e9,
      inv: this.inv, tools: this.tools, label: this.label, stats: this.stats, active: this.active, lastSeen: this.lastSeen, misplaced: this.misplaced || undefined, facingSuspect: this.facingSuspect || undefined, foundPos: this.foundPos || undefined, known: this.known || undefined, homing: this.homing || undefined, lost: this.lost || undefined,
    };
  }
}

module.exports = { LOW_FUEL, Bot, Disconnected, Stopped, cs, UP, DOWN };

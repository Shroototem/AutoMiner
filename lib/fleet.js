// The swarm: every turtle, plus what they share - branch jobs, known ores,
// chest sides (docks) with a queue, cell reservations for traffic, and the
// items learned as worth keeping.
"use strict";
const fs = require("fs");
const path = require("path");
const { Bot, cs, LOW_FUEL } = require("./bot");
const { PASS, FORBID, RES, compile } = require("./config");
const { Finder } = require("./finder");
const { DX, DY, DZ, OPP, openDistances } = require("./planner");
const { writeAtomic } = require("./world");

const ORE_FIRST = 64; // go this many blocks out of the way for an ore that was seen but not mined
const SECTION = 16; // blocks per tunnel section
const mod = (a, b) => ((a % b) + b) % b;
const SIDE_RECHECK = 10 * 60e3; // look again at a blocked chest side after this long
const SIDES = { north: 0, east: 1, south: 2, west: 3, up: 4, down: 5 };
const dist3 = (ax, ay, az, bx, by, bz) => Math.abs(ax - bx) + Math.abs(ay - by) + Math.abs(az - bz);

class Fleet {
  constructor({ world, config, dataDir, onBot, onLog, onRemove, updateAgent, modpack, onFind }) {
    this.world = world;
    this.config = config;
    this.dir = dataDir;
    this.botDir = path.join(dataDir, "bots");
    this.logDir = path.join(dataDir, "logs");
    fs.mkdirSync(this.botDir, { recursive: true });
    fs.mkdirSync(this.logDir, { recursive: true });
    this.bots = new Map();
    this.bases = new Map();
    this.keep = new Set();
    this.ores = new Map(); // dim -> Set("x,y,z") of resource blocks not yet mined
    this.lava = new Map(); // dim -> Set("x,y,z") of lava sources seen
    this.flows = new Map(); // dim -> Map("x,y,z" -> level) of flowing lava: a bucket can't take it, but it leads to a source
    this.followed = new Set(); // "dim|x,y,z" of flowing lava that was followed already
    this.oreClaims = new Map(); // "dim|x,y,z" -> bot id
    this.cbBot = onBot || (() => {});
    this.cbLog = onLog || (() => {});
    this.cbRemove = onRemove || (() => {});
    this.updateAgent = updateAgent || (async () => ({ ok: false, output: "not available" }));
    this.finder = new Finder(this, modpack, onFind);
    this.dirty = false;
    this.load();
    this.rebuildOres();
    for (const d of world.dimensions()) world.forEach(d, (x, y, z, pid) => { if (world.name(pid) === "minecraft:lava" && !this.isLava(d, x, y, z)) this.addFlow(d, x, y, z); });
    world.onChange((kind, d, x, y, z, pid) => {
      if (kind === "palette") { this.resPids = null; return; }
      if (kind !== "cell") return;
      if (world.name(pid) !== "minecraft:lava") this.forgetLava(d, x, y, z);
      const set = this.oreSet(d);
      if (this.isResPid(pid)) set.add(cs(x, y, z)); else set.delete(cs(x, y, z));
    });
    config.onChange(() => { this.resPids = null; this.rebuildOres(); for (const b of this.bots.values()) b.changed(); });
    setInterval(() => this.save(), 5000).unref();
  }

  // ---------------------------------------------------------------- persistence
  load() {
    for (const f of fs.readdirSync(this.botDir)) {
      const m = f.match(/^(\d+)\.json$/);
      if (!m) continue;
      try { this.addBot(Number(m[1]), JSON.parse(fs.readFileSync(path.join(this.botDir, f), "utf8"))); } catch {}
    }
    try {
      const s = JSON.parse(fs.readFileSync(path.join(this.dir, "fleet.json"), "utf8"));
      for (const k of s.keep || []) this.keep.add(k);
      for (const [d, list] of Object.entries(s.lava || {})) this.lava.set(d, new Set(list));
      for (const b of s.bases || []) {
        const base = this.baseFor(b.dim, b.chest);
        for (const j of b.jobs || []) if (String(j.id).startsWith("t|")) base.jobs.set(j.id, { ...j, owner: j.owner ?? null });
        for (const k of b.skip || []) base.skip.add(k);
      }
    } catch {}
    const old = path.join(this.dir, "trails"); // (from an older version: which turtles were still missing)
    if (fs.existsSync(old)) {
      for (const b of this.bots.values()) {
        if (!Finder.isLost(b) || !fs.existsSync(path.join(old, b.id + ".json"))) continue;
        b.lost = true;
        writeAtomic(path.join(this.botDir, `${b.id}.json`), JSON.stringify(b.persist()));
      }
      fs.rmSync(old, { recursive: true, force: true });
    }
  }
  saveSoon() { this.dirty = true; }
  save() {
    for (const b of this.bots.values()) {
      const s = JSON.stringify(b.persist());
      if (s !== b._saved) { b._saved = s; writeAtomic(path.join(this.botDir, `${b.id}.json`), s); }
    }
    const state = {
      keep: [...this.keep].sort(),
      lava: Object.fromEntries([...this.lava].map(([d, set]) => [d, [...set]])),
      bases: [...this.bases.values()].map((b) => ({
        dim: b.dim, chest: b.chest, skip: [...b.skip],
        jobs: [...b.jobs.values()].filter((j) => j.done || j.owner != null || j.fail || j.hi - j.lo < SECTION - 1).map(({ id, y, c, axis, lo, hi, done, fail, owner }) => ({ id, y, c, axis, lo, hi, done, fail, owner })),
      })),
    };
    const s = JSON.stringify(state);
    if (s !== this._saved) { this._saved = s; writeAtomic(path.join(this.dir, "fleet.json"), s); }
    this.dirty = false;
  }

  // ---------------------------------------------------------------- lava sources
  lavaSet(d) { let s = this.lava.get(d); if (!s) this.lava.set(d, s = new Set()); return s; }
  isLava(d, x, y, z) { return this.lavaSet(d).has(cs(x, y, z)); }
  addLava(d, x, y, z) { this.flowMap(d).delete(cs(x, y, z)); this.lavaSet(d).add(cs(x, y, z)); this.saveSoon(); }
  forgetLava(d, x, y, z) { this.flowMap(d).delete(cs(x, y, z)); if (this.lavaSet(d).delete(cs(x, y, z))) this.saveSoon(); }
  flowMap(d) { let m = this.flows.get(d); if (!m) this.flows.set(d, m = new Map()); return m; }
  addFlow(d, x, y, z, level) { if (this.lavaSet(d).delete(cs(x, y, z))) this.saveSoon(); this.flowMap(d).set(cs(x, y, z), level); }
  // Is another turtle nearly out of fuel? Then the full ones leave the lava to it.
  needy(bot) { return this.sameDim(bot).some((o) => o.online && o.fuel < LOW_FUEL && o.findItem("minecraft:bucket")); }
  // Nearest flowing lava with a side nobody has seen: its source may be there. (Level: 1 is right beside the source.)
  nearestFlow(bot, range) {
    const p = bot.pos, cfg = bot.cfg, dp = bot.dockPoint(), get = this.world.reader(bot.dim);
    const taken = this.sameDim(bot).filter((o) => o.online && o.lavaTarget).map((o) => o.lavaTarget);
    let best = null, bs = Infinity;
    for (const [k, level] of this.flowMap(bot.dim)) {
      if (this.followed.has(`${bot.dim}|${k}`)) continue;
      const [x, y, z] = k.split(",").map(Number), s = dist3(p.x, p.y, p.z, x, y, z), v = s + (level === undefined ? 4 : level);
      if (s > range || v >= bs || y < cfg.minY || y > cfg.maxY || taken.some((t) => dist3(t.x, t.y, t.z, x, y, z) < 4)) continue;
      if (bot.fuel < (s + dist3(x, y, z, dp.x, dp.y, dp.z)) * cfg.fuelPathFactor + 50) continue; // (it has to get home without finding any)
      if (level !== undefined && [0, 1, 2, 3, 4].every((d) => get(x + DX[d], y + DY[d], z + DZ[d]))) continue;
      bs = v; best = { x, y, z };
    }
    return best;
  }
  // Nearest source a turtle can reach and still get home from, away from ones others are after.
  nearestLava(bot, range, low) {
    const p = bot.pos, cfg = bot.cfg, dp = bot.dockPoint();
    const taken = this.sameDim(bot).filter((o) => o.online && o.lavaTarget).map((o) => o.lavaTarget);
    let best = null, bs = range + 1;
    for (const k of this.lavaSet(bot.dim)) {
      const [x, y, z] = k.split(",").map(Number);
      const s = dist3(p.x, p.y, p.z, x, y, z);
      if (s >= bs || y < cfg.minY || y > cfg.maxY || taken.some((t) => dist3(t.x, t.y, t.z, x, y, z) < 4)) continue;
      const home = dist3(x, y, z, dp.x, dp.y, dp.z);
      if (bot.fuel < (low && s <= 64 ? s * cfg.fuelPathFactor + home + 10 : (s + home) * cfg.fuelPathFactor + cfg.fuelReserve)) continue;
      bs = s; best = { x, y, z };
    }
    return best;
  }

  // ---------------------------------------------------------------- bots
  addBot(id, saved) {
    let b = this.bots.get(id);
    if (!b) {
      b = new Bot(this, id, saved || { active: this.config.forBot(id).autoStart !== false });
      this.bots.set(id, b);
    }
    return b;
  }
  // Forget an offline turtle: its saved state, log and every claim it held.
  // (Its config overrides stay. If it connects again it simply rejoins.)
  removeBot(id) {
    const bot = this.bots.get(id);
    if (!bot) return { ok: false, output: "no such turtle" };
    if (bot.online) return { ok: false, output: `#${id} is online and would rejoin right away. Halt it and break it (or stop its program) first.` };
    bot.gen++;
    this.finder.stuck.delete(id);
    this.finder.drop(bot);
    this.bots.delete(id);
    for (const base of this.bases.values()) {
      for (const j of base.jobs.values()) if (j.owner === id) j.owner = null;
      for (const [k, v] of base.claims) if (v === id) base.claims.delete(k);
      for (const q of Object.values(base.queues)) for (let i = q.length - 1; i >= 0; i--) if (q[i] === id) q.splice(i, 1);
    }
    for (const [k, v] of this.oreClaims) if (v === id) this.oreClaims.delete(k);
    for (const f of [path.join(this.botDir, `${id}.json`), path.join(this.logDir, `${id}.log`)]) { try { fs.unlinkSync(f); } catch {} }
    this.saveSoon();
    this.cbRemove(id);
    return { ok: true, output: `removed #${id} ${bot.name}` };
  }
  // A turtle connected: wait for its hello, then hand it the socket.
  connect(sock) {
    let bot = null;
    sock.on("message", (text) => {
      let msg;
      try { msg = JSON.parse(text); } catch { return; }
      if (!bot) {
        if (msg.t !== "hello" || !Number.isInteger(msg.id)) return;
        bot = this.addBot(msg.id);
        bot.attach(sock, msg);
        return;
      }
      bot.onMessage(msg);
    });
    sock.on("close", () => { if (bot && bot.sock === sock) bot.detach(); });
  }
  botChanged(bot) { if (this.bots.get(bot.id) === bot) this.cbBot(bot); }
  onLog(bot, line) {
    if (this.bots.get(bot.id) !== bot) return;
    this.cbLog(bot, line);
    const file = path.join(this.logDir, `${bot.id}.log`);
    const text = `${new Date(line.t).toISOString()} ${line.l} ${line.m}\n`;
    fs.appendFile(file, text, () => {});
    if (Math.random() < 0.01) fs.stat(file, (e, st) => { if (!e && st.size > 2e6) fs.rename(file, file + ".old", () => {}); });
  }
  // (a turtle whose position is wrong isn't where it says it is, so it's left out)
  sameDim(bot) { return [...this.bots.values()].filter((o) => o !== bot && o.pos && !o.misplaced && !o.lost && o.dim === bot.dim); }
  othersActive(bot) { return this.sameDim(bot).some((o) => o.online && o.active); }

  // ---------------------------------------------------------------- traffic
  // The turtle standing in (or moving into) a cell, other than `bot`.
  occupant(bot, x, y, z) {
    const k = cs(x, y, z);
    for (const o of this.bots.values()) {
      if (o === bot || !o.pos || o.misplaced || o.lost || o.dim !== bot.dim) continue;
      if ((o.pos.x === x && o.pos.y === y && o.pos.z === z) || o.reserved === k) return o;
    }
    return null;
  }
  tryReserve(bot, x, y, z) {
    if (this.occupant(bot, x, y, z)) return false;
    bot.reserved = cs(x, y, z);
    return true;
  }
  unreserve(bot) { bot.reserved = null; }
  // Other turtles for route planning: where they are (hard) and where they're heading (soft).
  obstacles(bot) {
    const blocked = new Set(), soft = new Map();
    for (const o of this.sameDim(bot)) {
      blocked.add(cs(o.pos.x, o.pos.y, o.pos.z));
      if (o.reserved) blocked.add(o.reserved);
      for (const c of o.route.slice(0, 8)) soft.set(c.join(","), 1.5); // (a light nudge: following is fine)
    }
    return { blocked, soft };
  }
  requestYield(other, from) {
    const avoid = [from.here(), ...from.route.map((c) => c.join(","))];
    other.yieldReq = { from: from.id, avoid };
  }

  // ---------------------------------------------------------------- bases (one per chest)
  baseFor(dim, chest) {
    const key = `${dim}|${chest.x},${chest.y},${chest.z}`;
    let b = this.bases.get(key);
    if (!b) {
      b = { key, dim, chest: { x: chest.x, y: chest.y, z: chest.z }, jobs: new Map(), skip: new Set(),
        claims: new Map(), queues: { chest: [], fuel: [] },
        blockedSides: new Map() }; // chest side -> when a turtle last looked and found it blocked
      this.bases.set(key, b);
    }
    return b;
  }
  base(bot) {
    const c = bot.cfg.chest;
    if (!c) throw new Error('no chest set: set "chest" in config/global.jsonc');
    return this.baseFor(bot.dim, c);
  }

  // Tunnels for this turtle, shared with every turtle of the base. Seen from the front they sit
  // two up and one over from each other: a tunnel and the four blocks around it make a plus, and
  // the pluses fit together without gaps, so every block is looked at exactly once.
  // Each tunnel is split into sections, so reaching further out only adds new ones.
  jobsFor(bot) {
    const cfg = bot.cfg, base = this.base(bot), chest = base.chest;
    if (cfg._jobs && cfg._jobs.base === base) return cfg._jobs.out; // (cfg is replaced when a setting changes)
    const across = cfg.axis === "x" ? chest.z : chest.x, along = cfg.axis === "x" ? chest.x : chest.z;
    const R = Math.max(1, Math.round(cfg.reach)), n = Math.ceil(R / SECTION), out = [];
    const rows = [], has = new Set(cfg.levels), from = across - R - 1;
    for (const y of cfg.levels) {
      rows.push([y, y]);
      // the edges of a range also get the tunnels that would sit just outside it, moved inside
      if (has.has(y - 1) && !has.has(y + 1)) rows.push([y, y + 1]);
      if (has.has(y + 1) && !has.has(y - 1)) rows.push([y, y - 1]);
    }
    for (const [y, row] of rows) {
      for (let c = from + mod(3 * row - from, 5); c <= across + R + 1; c += 5) {
        for (let i = -n; i < n; i++) {
          const id = `t|${y}|${c}|${cfg.axis}|${i}`;
          let j = base.jobs.get(id);
          if (!j) {
            const lo = along + i * SECTION;
            j = { id, y, c, axis: cfg.axis, lo, hi: lo + SECTION - 1, done: false, fail: 0, owner: null };
            base.jobs.set(id, j);
          }
          out.push(j);
        }
      }
    }
    Object.defineProperty(cfg, "_jobs", { value: { base, out }, configurable: true, enumerable: false });
    return out;
  }
  // Is a block inside the mining area (the outline in the viewer)? Ores outside it are left alone.
  // That's the tunnels plus the one layer around them, which they look at too.
  inArea(bot, x, y, z) {
    const cfg = bot.cfg, L = cfg.levels, chest = cfg.chest;
    if (!chest || !L.length || y < L[0] - 1 || y > L[L.length - 1] + 1) return false;
    const R = Math.max(1, Math.round(cfg.reach)), n = Math.ceil(R / SECTION) * SECTION, X = cfg.axis === "x";
    const along = X ? x - chest.x : z - chest.z, across = X ? z - chest.z : x - chest.x;
    return along >= -n - 1 && along <= n && Math.abs(across) <= R + 2;
  }
  jobsLeft(bot) { try { return this.jobsFor(bot).filter((j) => !j.done).length; } catch { return null; } }
  ownerAlive(j) {
    if (j.owner == null) return false;
    const o = this.bots.get(j.owner);
    return !!o && (o.online || Date.now() - o.lastSeen < 5 * 60e3) && o.active;
  }

  // Best next thing to do: the nearest unclaimed branch end, or a known ore.
  // Jobs next to other turtles' work cost extra so the swarm spreads out.
  pickJob(bot) {
    const base = this.base(bot), p = bot.pos;
    const dp = { x: base.chest.x, y: base.chest.y + 1, z: base.chest.z };
    const others = this.sameDim(bot).filter((o) => o.online);
    // where the other turtles are working or heading: keep well away from those
    const targets = others.map((o) => o.target).filter(Boolean);
    const nearTarget = (x, y, z, r) => targets.some((t) => dist3(t.x, t.y, t.z, x, y, z) < r);
    const nearBot = (x, y, z, r) => others.some((o) => dist3(o.pos.x, o.pos.y, o.pos.z, x, y, z) < r);
    const busy = []; // other turtles' current jobs
    for (const j of base.jobs.values()) if (j.owner != null && j.owner !== bot.id && this.ownerAlive(j)) busy.push(j);
    let best = null, bs = Infinity;
    for (const j of this.jobsFor(bot)) {
      if (j.done || (j.owner != null && j.owner !== bot.id && this.ownerAlive(j))) continue;
      let crowd = 0;
      for (const b of busy) if (Math.abs(b.y - j.y) <= 2 && Math.abs(b.c - j.c) <= 5 && b.lo <= j.hi + SECTION && b.hi >= j.lo - SECTION) crowd += 16;
      for (let e = 1; e <= 2; e++) {
        const [x, y, z] = bot.jobCell(j, e === 1 ? j.lo : j.hi);
        let s = dist3(p.x, p.y, p.z, x, y, z) + 0.25 * dist3(dp.x, dp.y, dp.z, x, y, z) + crowd;
        if (nearBot(x, y, z, 6)) s += 10;
        if (nearTarget(x, y, z, 12)) s += 25;
        if (j.owner === bot.id) s -= 1000; // finish what we started
        if (s < bs) { bs = s; best = { job: j, end: e }; }
      }
    }
    const set = this.oreSet(bot.dim);
    const pal = this.world.palette, cfg = bot.cfg;
    for (const k of set) {
      if (base.skip.has(k) || bot.isTemp(k)) continue;
      const claim = this.oreClaims.get(`${bot.dim}|${k}`);
      if (claim != null && claim !== bot.id && this.bots.get(claim)?.online) continue;
      const [x, y, z] = k.split(",").map(Number);
      if (!this.inArea(bot, x, y, z)) continue;
      if (cfg.classify(this.world.get(bot.dim, x, y, z), pal) !== RES) continue;
      // one turtle per vein: the first one there mines the whole vein anyway
      if (nearTarget(x, y, z, 10) || nearBot(x, y, z, 6)) continue;
      const s = dist3(p.x, p.y, p.z, x, y, z) + 0.25 * dist3(dp.x, dp.y, dp.z, x, y, z) - ORE_FIRST;
      if (s < bs) { bs = s; best = { ore: true, k, x, y, z }; }
    }
    if (best && best.job) {
      best.job.owner = bot.id;
      const [x, y, z] = bot.jobCell(best.job, best.end === 1 ? best.job.lo : best.job.hi);
      bot.target = { x, y, z };
      this.saveSoon();
    }
    if (best && best.ore) { this.oreClaims.set(`${bot.dim}|${best.k}`, bot.id); bot.target = { x: best.x, y: best.y, z: best.z }; }
    return best;
  }
  releaseJob(bot, pick) {
    bot.target = null;
    if (!pick) return;
    if (pick.job && pick.job.owner === bot.id && (pick.job.done || bot.recall || bot.returnFlag || !bot.active)) pick.job.owner = null;
    if (pick.ore) this.oreClaims.delete(`${bot.dim}|${pick.k}`);
  }
  finishJob(j) { j.done = true; j.owner = null; this.saveSoon(); }
  advance(j, a, fromLo) {
    if (fromLo) j.lo = Math.max(j.lo, a + 1); else j.hi = Math.min(j.hi, a - 1);
    if (j.lo > j.hi) { j.done = true; j.owner = null; }
    this.saveSoon();
  }
  skipOre(bot, k) { this.base(bot).skip.add(k); this.oreClaims.delete(`${bot.dim}|${k}`); this.saveSoon(); }

  // ---------------------------------------------------------------- known ores
  oreSet(d) { let s = this.ores.get(d); if (!s) { s = new Set(); this.ores.set(d, s); } return s; }
  isResPid(pid) {
    if (!this.resPids) {
      // a block counts if any turtle's settings call it a resource
      const ms = [compile(this.config.globalCfg.resources || [])];
      for (const o of Object.values(this.config.bots)) if (o.resources) ms.push(compile(o.resources));
      this.resPids = this.world.palette.map((p) => !!p && ms.some((m) => m(p.name, p.tags)));
    }
    const v = this.resPids[pid];
    if (v === undefined) { this.resPids = null; return this.isResPid(pid); }
    return v;
  }
  rebuildOres() {
    this.ores.clear();
    for (const d of this.world.dimensions()) {
      const set = this.oreSet(d);
      this.world.forEach(d, (x, y, z, pid) => { if (this.isResPid(pid)) set.add(cs(x, y, z)); });
    }
  }
  learnKeeper(name) {
    if (this.keep.has(name)) return false;
    this.keep.add(name);
    this.saveSoon();
    return true;
  }

  // ---------------------------------------------------------------- docks
  dockCells(bot, kind) {
    const cfg = bot.cfg;
    const chest = kind === "fuel" ? cfg.fuelChest : cfg.chest;
    let sides = kind === "fuel" ? cfg.fuelDocks : cfg.docks;
    if (!Array.isArray(sides) || !sides.length) sides = [cfg.dock || "up"];
    return sides.filter((s) => s in SIDES).map((side, i) => {
      const d = SIDES[side];
      const x = chest.x + DX[d], y = chest.y + DY[d], z = chest.z + DZ[d];
      return { side, i, x, y, z, ad: OPP[d], cell: cs(x, y, z), kind };
    });
  }
  // A free spot to wait or park in, at least `min` steps from the chest. Spots are two apart in
  // every direction and only in the open, so there is always a way past the turtles in them.
  // ---------------------------------------------------------------- called to a place (Ctrl + Space in the viewer)
  // Every turtle gets a spot of its own around it. The nearest one gets the innermost, so nobody has to squeeze past.
  call(dim, at, id = "all") { // (id: just that one)
    const one = id === "all" ? null : this.bots.get(Number(id));
    if (id !== "all" && !one) return { ok: false, output: "no such turtle" };
    if (one && !one.online) return { ok: false, output: `#${one.id} is offline` };
    const go = [], stay = [], top = dim === "overworld" ? 318 : 254;
    for (const b of this.bots.values()) {
      if (!b.online || b.dim !== dim || (one && b !== one)) continue;
      if (!b.pos || b.lost || b.misplaced) { stay.push(`#${b.id} doesn't know where it is`); continue; }
      go.push({ b, d: dist3(b.pos.x, b.pos.y, b.pos.z, at.x, at.y, at.z) }); // (however little fuel it has: the user decides)
    }
    if (!go.length) return { ok: false, output: stay.length ? `Nobody can come: ${stay.join(", ")}` : "No turtles online here" };
    const y = Math.min(top, go[0].b.cfg.maxY, Math.max(go[0].b.cfg.minY, at.y)), F = { x: at.x, y, z: at.z }, going = new Set(go.map((o) => o.b));
    for (const { b } of go) b.task = null;
    let n = 0;
    for (const { b } of go.sort((p, q) => p.d - q.d)) {
      const s = this.spotNear(b, F, null, going);
      if (s) { b.command("goto", { ...s, near: F }); n++; } else stay.push(`#${b.id} finds no room there`);
    }
    return { ok: n > 0, output: `${one && n ? `#${one.id} is` : `${n} turtle${n === 1 ? " is" : "s are"}`} coming to ${F.x} ${F.y} ${F.z}` + (stay.length ? `. Not coming: ${stay.join(", ")}` : "") };
  }
  // Send the nearest free turtle to switch on one that's offline (see Bot.restartOther).
  rescue(id) {
    const o = this.bots.get(Number(id));
    if (!o) return { ok: false, output: "no such turtle" };
    if (o.online) return { ok: false, output: `#${o.id} is online` };
    if (!o.pos || o.lost || o.misplaced) return { ok: false, output: `Nobody knows where #${o.id} is` };
    const p = o.pos, all = this.sameDim(o).filter((b) => b.online), at = all.find((b) => b.task && b.task.rescue === o.id);
    if (at) return { ok: false, output: `#${at.id} is already on its way to #${o.id}` };
    const d = (b) => dist3(b.pos.x, b.pos.y, b.pos.z, p.x, p.y, p.z);
    const free = all.filter((b) => !b.task && !b.recall && !b.returnFlag && !b.climbing && (b.gps || b.known)).sort((a, b) => d(a) - d(b));
    const b = free.find((e) => { const c = e.dockPoint(); return e.fuel >= (d(e) + dist3(p.x, p.y, p.z, c.x, c.y, c.z)) * e.cfg.fuelPathFactor + e.cfg.fuelReserve; });
    if (!b) return { ok: false, output: free.length ? "The free turtles have too little fuel to go there" : "No turtle is free to go: try again in a moment" };
    const was = b.active;
    b.command("goto", { ...p, rescue: o.id });
    b.task.was = was;
    return { ok: true, output: `#${b.id} is going to restart #${o.id}, ${d(b)} blocks away` };
  }
  // A free spot for a turtle near a place: open if possible, not right beside another turtle's or in front of the chest.
  spotNear(bot, at, tried, going) {
    const cfg = bot.cfg, chest = cfg.chest, taken = [];
    for (const o of this.sameDim(bot)) { if (o.task && o.task.near) taken.push(o.task); else if (!going || !going.has(o)) taken.push(o.pos); }
    let best = null, bs = Infinity;
    for (let dx = -9; dx <= 9; dx++) for (let dy = -4; dy <= 4; dy++) for (let dz = -9; dz <= 9; dz++) {
      const x = at.x + dx, y = at.y + dy, z = at.z + dz, near = Math.abs(dx) + 1.5 * Math.abs(dy) + Math.abs(dz);
      if (near >= bs || (tried && tried.has(cs(x, y, z)))) continue;
      const c = bot.clsAt(x, y, z);
      if (c === FORBID || c === RES || (c !== PASS && (y < cfg.minY || y > cfg.maxY))) continue;
      const s = near + (c === PASS ? 0 : 4);
      if (s >= bs || (chest && dist3(x, y, z, chest.x, chest.y, chest.z) < 3) || taken.some((o) => dist3(o.x, o.y, o.z, x, y, z) < 2)) continue;
      bs = s; best = { x, y, z };
    }
    return best;
  }
  parkingSpot(bot, min) {
    const c = this.base(bot).chest, pal = this.world.palette, cfg = bot.cfg, up = this.dockCells(bot, "chest")[0];
    const ctx = { read: this.world.reader(bot.dim), cls: (p) => cfg.classify(p, pal) };
    const others = this.sameDim(bot), taken = new Set();
    for (const o of others) { taken.add(cs(o.pos.x, o.pos.y, o.pos.z)); if (o.spot) taken.add(cs(o.spot.x, o.spot.y, o.spot.z)); }
    let best = null, bs = Infinity;
    for (const s of openDistances(ctx, up, 26)) {
      if (dist3(s.x, s.y, s.z, c.x, c.y, c.z) < min || !((s.x - c.x) & 1) || !((s.y - c.y) & 1) || !((s.z - c.z) & 1)) continue;
      const k = cs(s.x, s.y, s.z);
      if (taken.has(k) || bot.isTemp(k)) continue;
      let open = 0;
      for (let d = 0; d < 6; d++) if (bot.clsAt(s.x + DX[d], s.y + DY[d], s.z + DZ[d]) === 0) open++;
      if (open < 4) continue;
      const v = s.d + 0.5 * dist3(bot.pos.x, bot.pos.y, bot.pos.z, s.x, s.y, s.z);
      if (v < bs) { bs = v; best = { x: s.x, y: s.y, z: s.z }; }
    }
    return best;
  }
  sideBlocked(bot, cell) { this.base(bot).blockedSides.set(cell, Date.now()); }
  dockAt(bot) { // the dock we are standing on, if any
    if (!bot.pos || !bot.cfg.chest) return null;
    const c = this.dockCells(bot, "chest").find((c) => bot.at(c.x, c.y, c.z));
    return c || null;
  }
  freeDocks(bot, kind) {
    const base = this.base(bot);
    return this.dockCells(bot, kind).filter((c) => {
      if (bot.isTemp(c.cell)) return false;
      // a side the map says is blocked is worth a look, but not over and over
      if (c.i > 0 && bot.clsAt(c.x, c.y, c.z) !== 0 && Date.now() - (base.blockedSides.get(c.cell) || 0) < SIDE_RECHECK) return false;
      const holder = base.claims.get(`${kind}|${c.cell}`);
      const h = holder != null && holder !== bot.id ? this.bots.get(holder) : null;
      if (h && h.online && h.active) return false; // (a stopped turtle on a dock makes way)
      const occ = this.occupant(bot, c.x, c.y, c.z);
      return !occ || (occ.online && !occ.active); // an idle turtle will make way
    });
  }
  queue(bot, kind) {
    const q = this.base(bot).queues[kind];
    for (let i = q.length - 1; i >= 0; i--) if (!this.bots.get(q[i])?.online) q.splice(i, 1);
    if (!q.includes(bot.id)) q.push(bot.id);
    return q;
  }
  queueAhead(bot, kind) { return this.queue(bot, kind).indexOf(bot.id); }
  canAcquire(bot, kind) { return this.queueAhead(bot, kind) < this.freeDocks(bot, kind).length; }
  acquireDock(bot, kind) {
    if (bot.dockClaim && bot.dockClaim.kind === kind) return bot.dockClaim;
    if (bot.dockClaim) this.releaseDock(bot);
    const free = this.freeDocks(bot, kind);
    const ahead = this.queueAhead(bot, kind);
    if (ahead >= free.length) return null;
    const p = bot.pos;
    const shut = (c) => (c.i > 0 && bot.clsAt(c.x, c.y, c.z) !== 0 ? 1 : 0); // sides known to be open first
    free.sort((a, b) => shut(a) - shut(b) || dist3(p.x, p.y, p.z, a.x, a.y, a.z) - dist3(p.x, p.y, p.z, b.x, b.y, b.z) || a.i - b.i);
    const c = free[0];
    this.base(bot).claims.set(`${kind}|${c.cell}`, bot.id);
    bot.dockClaim = c;
    bot.releaseDockOnLeave = false;
    this.leaveQueue(bot, kind);
    bot.log(2, `claimed the ${c.side} side of the ${kind === "fuel" ? "fuel chest" : "chest"}`);
    bot.changed();
    return c;
  }
  releaseDock(bot) {
    const c = bot.dockClaim;
    if (!c) return;
    try {
      const claims = this.base(bot).claims;
      if (claims.get(`${c.kind}|${c.cell}`) === bot.id) claims.delete(`${c.kind}|${c.cell}`);
    } catch {}
    bot.dockClaim = null;
    bot.releaseDockOnLeave = false;
    bot.changed();
  }
  leaveQueue(bot, kind) {
    try { const q = this.base(bot).queues[kind]; const i = q.indexOf(bot.id); if (i >= 0) q.splice(i, 1); } catch {}
  }
  leaveQueues(bot) { this.leaveQueue(bot, "chest"); this.leaveQueue(bot, "fuel"); }
}

module.exports = { Fleet };

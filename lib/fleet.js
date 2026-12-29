// The swarm: every turtle, plus what they share - branch jobs, known ores,
// chest sides (docks) with a queue, cell reservations for traffic, and the
// items learned as worth keeping.
"use strict";
const fs = require("fs");
const path = require("path");
const { Bot, LOW_FUEL, SEARCH } = require("./bot");
const { PASS, MINE, FORBID, RES, compile } = require("./config");
const { Finder } = require("./finder");
const { DX, DY, DZ, OPP, openDistances } = require("./planner");
const { Fluids, Cells } = require("./fluids");
const { LAVA, WATER, BUBBLE, UP, DOWN, cs, dist3 } = require("./util");
const { secKey, writeAtomic, writeAtomicAsync } = require("./world");

const ORE_FIRST = 64; // go this many blocks out of the way for an ore that was seen but not mined
const SETTLE = 20e3, SETTLE_WATER = 5e3; // lava flows a block every 1.5 s, water settle wait = 5 s
const GIVE_UP = 3; // look at water that won't go away this often
const SECTION = 16; // blocks per tunnel section
const mod = (a, b) => ((a % b) + b) % b;
const SIDE_RECHECK = 10 * 60e3; // look again at a blocked chest side after this long
const SIDES = { north: 0, east: 1, south: 2, west: 3, up: 4, down: 5 };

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
    this.ores = new Map(); // dim -> Map("x,y,z" -> { x, y, z }) of resource blocks not yet mined
    this.lava = new Fluids(world, LAVA, SETTLE);
    this.water = new Fluids(world, WATER, SETTLE_WATER, (d, x, y, z, includeFlow) => {
      for (const o of this.bots.values()) {
        if (!o.under && !(includeFlow && o.wet)) continue;
        if (!o.online || o.dim !== d || !o.pos || o.pos.x !== x || o.pos.y !== y || o.pos.z !== z) continue;
        if (o.under && o.under.k === cs(x, y, z)) return true;
        if (includeFlow && o.wet && o.wet.k === cs(x, y, z)) return true;
      }
      return false;
    });
    this.oreClaims = new Map(); // "dim|x,y,z" -> bot id
    this.edges = new Map(); // see edge()
    this.placed = new Set(); // "x,y,z" of the blocks that keep water out: left alone unless there's no other way
    this.placedCells = new Cells(); // numeric mirror of `placed` for zero-allocation pathfinding checks
    this.waterlogged = new Map(); // dim -> Cells of { x, y, z, name } for known waterlogged blocks
    this.strangers = new Map(); // "x,y,z" -> { x, y, z, dim }: a turtle was seen there, but nobody knows of one. Maybe one that's offline
    this.doneCount = 0; // goes up when a tunnel section is done (see jobsLeft)
    this.cbBot = onBot || (() => {});
    this.cbLog = onLog || (() => {});
    this.cbRemove = onRemove || (() => {});
    this.updateAgent = updateAgent || (async () => ({ ok: false, output: "not available" }));
    this.finder = new Finder(this, modpack, onFind);
    this.load();
    this.rebuildOres();
    for (const d of world.dimensions()) world.forEach(d, (x, y, z, pid) => {
      const name = world.name(pid);
      if (name === LAVA && !this.lava.isSource(d, x, y, z)) this.lava.add(d, x, y, z, world.level(pid) || undefined); // (sources are in fleet.json)
      if (name === WATER || name === BUBBLE) this.water.add(d, x, y, z, name === BUBBLE ? 0 : world.level(pid));
    });
    world.onChange((kind, d, x, y, z, pid) => {
      if (kind === "palette") { this.resPids = null; return; }
      if (kind === "tags") { config.forget(d); this.resPids = null; this.rebuildOres(); return; } // (it may be on a list by its group)
      if (kind !== "cell") return;
      const name = world.name(pid);
      if (name !== LAVA) this.lava.forget(d, x, y, z);
      if (name === WATER || name === BUBBLE) {
        this.water.add(d, x, y, z, name === BUBBLE ? 0 : world.level(pid));
        this.clearWaterlogged(d, x, y, z);
        this.noteWetEdge(d, x, y, z);
      } else {
        this.water.forget(d, x, y, z);
        if (name === "minecraft:air" || name === "minecraft:cave_air") this.clearWaterlogged(d, x, y, z);
      }
      if (this.waterlogged.has(d)) this.checkWaterloggedAdj(d, x, y, z);
      for (const base of this.bases.values()) {
        if (base._parkCache && base.dim === d && Math.abs(x - base.chest.x) + Math.abs(y - base.chest.y) + Math.abs(z - base.chest.z) <= 28) base._parkCache = null;
      }
      const set = this.oreSet(d);
      if (this.isResPid(pid)) set.set(cs(x, y, z), { x, y, z }); else set.delete(cs(x, y, z));
    });
    config.onChange(() => {
      this.resPids = null; this.rebuildOres();
      for (const base of this.bases.values()) base._parkCache = null;
      for (const b of this.bots.values()) b.changed();
    });
    this._savingBots = false;
    this._savingFleet = false;
    this._logBuf = new Map();
    this._logFlushing = false;
    setInterval(() => this.saveAsync().catch(() => {}), 5000).unref();
    setInterval(() => this.saveBotsAsync().catch(() => {}), 3000).unref();
    setInterval(() => this.flushLogsAsync().catch(() => {}), 500).unref();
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
      for (const k of s.placed || []) {
        this.placed.add(k);
        const p = k.split(",");
        if (p.length === 3) this.placedCells.set(+p[0], +p[1], +p[2], 1);
      }
      for (const [d, list] of Object.entries(s.lava || {})) for (const k of list) this.lava.add(d, ...k.split(",").map(Number), 0);
      for (const [d, list] of Object.entries(s.waterlogged || {})) for (const e of list) if (Array.isArray(e) && e.length === 4) this.waterloggedDim(d).set(e[0], e[1], e[2], { x: e[0], y: e[1], z: e[2], name: e[3] });
      for (const b of s.bases || []) {
        const base = this.baseFor(b.dim, b.chest);
        for (const j of b.jobs || []) {
          const again = j.done && j.fail >= 3 && j.lo <= j.hi; // it was given up with blocks left: have another go
          base.jobs.set(j.id, { ...j, owner: j.owner ?? null, ...(again && { done: false, fail: 0 }) });
          if (j.owner != null) base.owned.add(base.jobs.get(j.id));
        }
        for (const k of b.skip || []) base.skip.add(k);
      }
    } catch {}
  }
  saveBots() {
    for (const b of this.bots.values()) {
      if (!b._saveDirty && b._saved) continue;
      b._saveDirty = false;
      const s = JSON.stringify(b.persist());
      if (s !== b._saved) { b._saved = s; writeAtomic(path.join(this.botDir, `${b.id}.json`), s); }
    }
  }
  async saveBotsAsync() {
    if (this._savingBots) return;
    this._savingBots = true;
    try {
      for (const b of this.bots.values()) {
        if (!b._saveDirty && b._saved) continue;
        b._saveDirty = false;
        const s = JSON.stringify(b.persist());
        if (s !== b._saved) { b._saved = s; await writeAtomicAsync(path.join(this.botDir, `${b.id}.json`), s); }
      }
    } finally { this._savingBots = false; }
  }
  fleetStateJson() {
    const wl = {};
    for (const [d, c] of this.waterlogged) {
      const list = [];
      for (const sec of c.secs.values()) for (const v of sec.values()) list.push([v.x, v.y, v.z, v.name]);
      if (list.length) wl[d] = list;
    }
    const state = {
      keep: [...this.keep].sort(), placed: [...this.placed],
      lava: Object.fromEntries([...this.lava.dims.keys()].map((d) => [d, this.lava.sourceList(d)])),
      ...(Object.keys(wl).length ? { waterlogged: wl } : {}),
      bases: [...this.bases.values()].map((b) => ({
        dim: b.dim, chest: b.chest, skip: [...b.skip],
        jobs: [...b.jobs.values()].filter((j) => j.done || j.owner != null || j.fail || j.hi - j.lo < SECTION - 1).map(({ id, y, c, axis, lo, hi, done, fail, owner }) => ({ id, y, c, axis, lo, hi, done, fail, owner })),
      })),
    };
    return JSON.stringify(state);
  }
  save() {
    this.saveBots();
    this.flushLogsSync();
    const s = this.fleetStateJson();
    if (s !== this._saved) { this._saved = s; writeAtomic(path.join(this.dir, "fleet.json"), s); }
  }
  async saveAsync() {
    if (this._savingFleet) return;
    this._savingFleet = true;
    try {
      await this.saveBotsAsync();
      const s = this.fleetStateJson();
      if (s !== this._saved) { this._saved = s; await writeAtomicAsync(path.join(this.dir, "fleet.json"), s); }
    } finally { this._savingFleet = false; }
  }
  flushLogsSync() {
    if (!this._logBuf.size) return;
    for (const [id, text] of this._logBuf) {
      try { fs.appendFileSync(path.join(this.logDir, `${id}.log`), text); } catch {}
    }
    this._logBuf.clear();
  }
  async flushLogsAsync() {
    if (this._logFlushing || !this._logBuf.size) return;
    this._logFlushing = true;
    try {
      const batch = [...this._logBuf.entries()];
      this._logBuf.clear();
      for (const [id, text] of batch) {
        const file = path.join(this.logDir, `${id}.log`);
        try {
          await fs.promises.appendFile(file, text);
          if (Math.random() < 0.05) {
            const st = await fs.promises.stat(file).catch(() => null);
            if (st && st.size > 2e6) await fs.promises.rename(file, file + ".old").catch(() => {});
          }
        } catch {}
      }
    } finally { this._logFlushing = false; }
  }

  // ---------------------------------------------------------------- lava sources
  // Is another turtle nearly out of fuel? Then the full ones leave the lava to it.
  needy(bot) {
    for (const o of this.bots.values()) if (this.isPeer(o, bot) && o.online && o.fuel < LOW_FUEL && o.findItem("minecraft:bucket")) return true;
    return false;
  }
  // Nearest flowing lava to go and look at for its source.
  nearestFlow(bot, range) {
    const p = bot.pos, cfg = bot.cfg, dp = bot.dockPoint();
    const taken = this.sameDim(bot).filter((o) => o.online && o.lavaTarget).map((o) => o.lavaTarget);
    const up = this.lava.above(bot.dim, p), now = Date.now();
    let best = null, bs = Infinity;
    this.lava.list(bot.dim).tops.near(p, () => (up ? Infinity : Math.min(bs, range + 1)), (t) => {
      const { x, y, z, level } = t;
      if (now < this.lava.follow(bot.dim, x, y, z)?.next) return;
      const s = dist3(p.x, p.y, p.z, x, y, z), v = up && up.x === x && up.y === y && up.z === z ? -1 : s + (level === undefined ? 4 : level >= 8 ? 2 : level); // (lava coming down on it: always climb)
      if (!s || s > range || v >= bs || y > cfg.maxY || taken.some((t) => dist3(t.x, t.y, t.z, x, y, z) < 4)) return;
      if (bot.fuel < (s + dist3(x, y, z, dp.x, dp.y, dp.z)) * cfg.fuelPathFactor + 50) return; // (it has to get home without finding any)
      bs = v; best = t;
    });
    return best;
  }
  // Nearest source a turtle can reach and still get home from, away from ones others are after.
  nearestLava(bot, range, low) {
    const p = bot.pos, cfg = bot.cfg, dp = bot.dockPoint();
    const taken = this.sameDim(bot).filter((o) => o.online && o.lavaTarget).map((o) => o.lavaTarget);
    let best = null, bs = range + 1;
    this.lava.list(bot.dim).sources.near(p, () => bs, ({ x, y, z }) => {
      const s = dist3(p.x, p.y, p.z, x, y, z);
      if (!s || s >= bs || y > cfg.maxY || taken.some((t) => dist3(t.x, t.y, t.z, x, y, z) < 4)) return;
      const home = dist3(x, y, z, dp.x, dp.y, dp.z);
      if (bot.fuel < (low && s <= 64 ? s * cfg.fuelPathFactor + home + 10 : (s + home) * cfg.fuelPathFactor + cfg.fuelReserve)) return;
      bs = s; best = { x, y, z };
    });
    return best;
  }

  // ---------------------------------------------------------------- water to remove
  waterloggedDim(d) { let c = this.waterlogged.get(d); if (!c) this.waterlogged.set(d, c = new Cells()); return c; }
  // Track a block whose blockstate has waterlogged=true: whitelisted blocks are dug & plugged; non-whitelisted blocks have their open outflow faces sealed.
  noteWaterlogged(bot, x, y, z, name) {
    this.waterloggedDim(bot.dim).set(x, y, z, { x, y, z, name });
    const cls = bot.clsAt(x, y, z);
    if (cls !== MINE && cls !== RES) this.sealWaterloggedExits(bot, x, y, z);
  }
  clearWaterlogged(d, x, y, z) { const c = this.waterlogged.get(d); if (c) c.delete(x, y, z); }
  // Seal the 5 outflow faces (N, E, S, W, DOWN) of a non-whitelisted waterlogged block without ever breaking the block itself.
  sealWaterloggedExits(bot, wx, wy, wz, g = null) {
    g = g || this.edge(bot);
    if (!g || !g.edgeFn) return;
    for (const d of [0, 1, 2, 3, DOWN]) {
      const nx = wx + DX[d], ny = wy + DY[d], nz = wz + DZ[d];
      if (!this.inArea(bot, nx, ny, nz) || bot.clsAt(nx, ny, nz) !== PASS) continue;
      const k = cs(nx, ny, nz);
      if (g.openings.has(k) || g.sealed.has(k) || !this.edgeReachable(bot, g.edgeFn, nx, ny, nz)) continue;
      this.opened(g, nx, ny, nz);
    }
  }
  // If a cell becomes open/water next to a known non-whitelisted waterlogged block, add it as a leak to seal.
  checkWaterloggedAdj(dim, x, y, z) {
    if (!this.edges.size) return;
    const wl = this.waterlogged.get(dim);
    if (!wl) return;
    for (const d of [0, 1, 2, 3, UP]) {
      const wx = x + DX[d], wy = y + DY[d], wz = z + DZ[d];
      const entry = wl.get(wx, wy, wz);
      if (!entry) continue;
      for (const g of this.edges.values()) {
        if (g.dim !== dim || !g.edgeFn) continue;
        const cls = g.bot.clsAt(wx, wy, wz);
        if (cls !== MINE && cls !== RES) this.sealWaterloggedExits(g.bot, wx, wy, wz, g);
      }
    }
  }
  markPlaced(x, y, z) { this.placed.add(cs(x, y, z)); this.placedCells.set(x, y, z, 1); }
  unmarkPlaced(x, y, z) { this.placedCells.delete(x, y, z); return this.placed.delete(cs(x, y, z)); }
  // Cached numeric bounding box of the mining area (shared by inArea, edgeBounds, and spatial pruning).
  areaBounds(bot) {
    const cfg = bot.cfg;
    let b = cfg._areaBounds;
    if (b === undefined) {
      const { chest, reach, levels: L, axis } = cfg;
      if (!chest || !L.length) b = null;
      else {
        const R = Math.max(1, Math.round(reach)), n = Math.ceil(R / SECTION) * SECTION, X = axis === "x";
        b = X
          ? { x0: chest.x - n - 1, x1: chest.x + n, y0: L[0] - 1, y1: L[L.length - 1] + 1, z0: chest.z - R - 2, z1: chest.z + R + 2 }
          : { x0: chest.x - R - 2, x1: chest.x + R + 2, y0: L[0] - 1, y1: L[L.length - 1] + 1, z0: chest.z - n - 1, z1: chest.z + n };
      }
      Object.defineProperty(cfg, "_areaBounds", { value: b, configurable: true, enumerable: false });
    }
    return b;
  }
  // Bounding box of the mining area for fast numeric edge tests inside the planner.
  edgeBounds(bot) { return this.areaBounds(bot); }
  // Was every inside neighbor around it seen? (Blocks outside the mining area don't matter.)
  seenAround(bot, x, y, z) {
    for (let d = 0; d < 6; d++) {
      const nx = x + DX[d], ny = y + DY[d], nz = z + DZ[d];
      if (this.inArea(bot, nx, ny, nz) && !bot.pidAt(nx, ny, nz)) return false;
    }
    return true;
  }
  // The outermost blocks of the mining area, at the top and the sides: a hole there lets water in.
  // 1: such a block, 0: further in, -1: outside.
  edgeTest(bot) {
    const { chest, reach, levels: L, axis } = bot.cfg, R = Math.max(1, Math.round(reach)), n = Math.ceil(R / SECTION) * SECTION, X = axis === "x", top = L[L.length - 1] + 1;
    return (x, y, z) => {
      const along = X ? x - chest.x : z - chest.z, across = Math.abs(X ? z - chest.z : x - chest.x);
      if (y > top || y < L[0] - 1 || along < -n - 1 || along > n || across > R + 2) return -1;
      return y === top || along === n || along === -n - 1 || across === R + 2 ? 1 : 0;
    };
  }
  // Can a turtle reach an edge cell from inside the mining area (i.e. at least one non-forbidden, non-placed inside neighbor)?
  edgeReachable(bot, edgeFn, x, y, z) {
    for (let d = 0; d < 6; d++) {
      const nx = x + DX[d], ny = y + DY[d], nz = z + DZ[d];
      if (edgeFn(nx, ny, nz) < 0) continue;
      const c = bot.clsAt(nx, ny, nz);
      if (c === FORBID) continue;
      if (c !== PASS && this.placedCells.get(nx, ny, nz)) continue;
      return true;
    }
    return false;
  }
  // When new water is mapped at or just outside a cached boundary, mark the wet edge cell as an opening immediately.
  noteWetEdge(dim, x, y, z) {
    if (!this.edges.size) return;
    const w = this.water;
    for (const g of this.edges.values()) {
      if (g.dim !== dim || !g.edgeFn) continue;
      const tryAdd = (ex, ey, ez) => {
        if (g.edgeFn(ex, ey, ez) !== 1) return;
        const k = cs(ex, ey, ez);
        if (g.openings.has(k) || g.sealed.has(k)) return;
        const p = this.world.get(dim, ex, ey, ez);
        if (!p || g.bot.clsAt(ex, ey, ez) !== PASS) return;
        if (!this.edgeReachable(g.bot, g.edgeFn, ex, ey, ez)) return;
        // Must have an open/unseen/wet outside face so plugging it actually stops outside water
        const outWet = g.edgeFn(ex, ey + 1, ez) < 0 && (!this.world.get(dim, ex, ey + 1, ez) || g.bot.clsAt(ex, ey + 1, ez) === PASS)
          || [0, 1, 2, 3].some((e) => g.edgeFn(ex + DX[e], ey, ez + DZ[e]) < 0 && (!this.world.get(dim, ex + DX[e], ey, ez + DZ[e]) || g.bot.clsAt(ex + DX[e], ey, ez + DZ[e]) === PASS));
        if (outWet && (w.has(dim, ex, ey, ez) || w.has(dim, ex, ey + 1, ez) || [0, 1, 2, 3].some((e) => w.has(dim, ex + DX[e], ey, ez + DZ[e])))) {
          this.opened(g, ex, ey, ez);
        }
      };
      tryAdd(x, y, z);
      for (let d = 0; d < 6; d++) tryAdd(x + DX[d], y + DY[d], z + DZ[d]);
    }
  }
  // Wet openings in the edge of the mining area ("x,y,z" -> { x, y, z, patch, tried }): ONLY where water is
  // actually present or touching an outside face (dry caves aren't walled off, and sealed pockets are skipped).
  // Scans only water sections intersecting the 5 boundary faces instead of 50,000+ dry stone/air cells.
  edge(bot, again) {
    const { chest, reach, levels, axis } = bot.cfg, X = axis === "x", key = chest && levels.length && [bot.dim, cs(chest.x, chest.y, chest.z), X, reach, levels[0], levels[levels.length - 1]].join("|");
    if (!key) return { openings: new Map(), sealed: new Set(), closed: 0 }; // (no mining area)
    const had = this.edges.get(key);
    if (had && !(again && Date.now() - had.at > 5000)) return had;
    const edgeFn = this.edgeTest(bot), ab = this.areaBounds(bot);
    const g = { at: Date.now(), dim: bot.dim, bot, edgeFn, openings: new Map(), sealed: had ? had.sealed : new Set(), closed: 0 };
    this.edges.set(key, g);
    const w = this.water, d = bot.dim, clsArr = bot.clsTable ? bot.clsTable(false) : null;
    const read = this.world.reader(d), pal = this.world.palette, cfg = bot.cfg;
    const open = (x, y, z) => { const p = read(x, y, z); return p ? (clsArr ? clsArr[p] : cfg.classify(p, pal)) === PASS : false; };
    const lets = (x, y, z) => { const p = read(x, y, z); return !p || (clsArr ? clsArr[p] : cfg.classify(p, pal)) === PASS; };
    const checkEdgeCell = (x, y, z) => {
      if (y < ab.y0 || y > ab.y1 || x < ab.x0 || x > ab.x1 || z < ab.z0 || z > ab.z1) return;
      if (y !== ab.y1 && x !== ab.x0 && x !== ab.x1 && z !== ab.z0 && z !== ab.z1) return;
      const k = cs(x, y, z);
      if (g.openings.has(k) || g.sealed.has(k) || !open(x, y, z)) return;
      const leaks = (y === ab.y1 && lets(x, y + 1, z))
        || (x === ab.x0 && lets(x - 1, y, z)) || (x === ab.x1 && lets(x + 1, y, z))
        || (z === ab.z0 && lets(x, y, z - 1)) || (z === ab.z1 && lets(x, y, z + 1));
      if (!leaks || !this.edgeReachable(bot, edgeFn, x, y, z)) return;
      const old = had && had.openings.get(k);
      this.opened(g, x, y, z, old && old.tried);
    };
    // Any wet boundary opening either IS water or is adjacent to water on its outside face (within 1 block of the 5 faces).
    const wSecs = w.dim(d).level.secs;
    for (const s of wSecs.values()) {
      if (!s.size) continue;
      if (s.x + 15 < ab.x0 - 1 || s.x > ab.x1 + 1 || s.y + 15 < ab.y0 || s.y > ab.y1 + 1 || s.z + 15 < ab.z0 - 1 || s.z > ab.z1 + 1) continue;
      // Skip interior sections that don't touch any of the 5 boundary faces (+/- 1 block)
      const nearFace = s.y + 15 >= ab.y1 || s.x <= ab.x0 + 1 || s.x + 15 >= ab.x1 - 1 || s.z <= ab.z0 + 1 || s.z + 15 >= ab.z1 - 1;
      if (!nearFace) continue;
      for (const i of s.keys()) {
        const wx = s.x + (i & 15), wy = s.y + (i >> 8), wz = s.z + ((i >> 4) & 15);
        checkEdgeCell(wx, wy, wz);
        if (wy === ab.y1 + 1) checkEdgeCell(wx, wy - 1, wz);
        if (wx === ab.x0 - 1) checkEdgeCell(wx + 1, wy, wz);
        else if (wx === ab.x1 + 1) checkEdgeCell(wx - 1, wy, wz);
        if (wz === ab.z0 - 1) checkEdgeCell(wx, wy, wz + 1);
        else if (wz === ab.z1 + 1) checkEdgeCell(wx, wy, wz - 1);
      }
    }
    // Also include open outflow faces of any known non-whitelisted waterlogged blocks (never broken, sealed off around them).
    const wl = this.waterlogged.get(d);
    if (wl) for (const sec of wl.secs.values()) for (const e of sec.values()) {
      const cls = bot.clsAt(e.x, e.y, e.z);
      if (cls !== MINE && cls !== RES) this.sealWaterloggedExits(bot, e.x, e.y, e.z, g);
    }
    return g;
  }
  opened(g, x, y, z, tried = new Set()) { g.openings.set(cs(x, y, z), { x, y, z, patch: secKey(x >> 3, y >> 3, z >> 3), tried }); }
  // The next water to go to: wet edge leaks first, then water coming down on the turtle, then sources
  // (bottom-up / same-layer to sweep 3D pools cleanly without trapping deeper water), else flow tops
  // (top-down with capped Y preference so turtles never yo-yo 50 blocks across the cavern).
  nearestWater(bot) {
    const w = this.water, p = bot.pos, cfg = bot.cfg, dp = bot.dockPoint(), now = Date.now(), { sources, tops, unsure } = w.list(bot.dim);
    const ab = this.areaBounds(bot);
    const taken = [], patchBots = new Map();
    for (const o of this.bots.values()) {
      if (!this.isPeer(o, bot) || !o.online || !o.waterTarget) continue;
      taken.push(o.waterTarget);
      const pk = o.waterPatch;
      if (pk) patchBots.set(pk, (patchBots.get(pk) || 0) + 1);
    }
    const up = w.above(bot.dim, p);
    let best = null, bs = Infinity, other = null;
    let coolDist = Infinity, coolWait = Infinity; // nearest local block currently in settle cooldown (prevents 140-block cross-cavern bouncing!)
    const offer = ({ x, y, z, level, plug, waterlogDig }, extra, fed) => {
      // Fast numeric area bounds rejection FIRST (avoids all per-cell work for water outside the mining area!)
      if (!ab || x < ab.x0 || x > ab.x1 || y < ab.y0 || y > ab.y1 || z < ab.z0 || z > ab.z1) return;
      const s = dist3(p.x, p.y, p.z, x, y, z);
      if (!plug && !s) return;
      const dy = y - p.y;
      // Flows (level > 0 or undefined): strong top-down priority (-2*dy, capped +-64) so bots cut waterfalls off at the ceiling instead of chasing floor puddles.
      // Sources (level === 0): prefer same/lower layer (bottom-up, capped +-6).
      const yBias = plug || waterlogDig ? 0 : (level === 0 ? Math.max(-6, Math.min(6, dy)) : -Math.max(-64, Math.min(64, dy)) * 2);
      // Fast lower-bound rejection before expensive neighbor/held/patch checks
      if (s + extra + yBias - 15 >= bs) return;
      // In a 3D flooded lake, skip any source that still has another water source directly below it:
      // fill bottom-up so turtles never trap deeper water or wall themselves in!
      if (!plug && !waterlogDig && level === 0 && (w.isSource(bot.dim, x, y - 1, z) || (w.isHeld && w.isHeld(bot.dim, x, y - 1, z)))) return;
      // Tie-break sources in the direction that needs fewest turns (straight forward when hovering; backing straight when standing in a source)
      let turnBias = 0;
      if (!plug && !waterlogDig && level === 0 && (x !== p.x || z !== p.z)) {
        const hd = Math.abs(x - p.x) >= Math.abs(z - p.z) ? (x > p.x ? 1 : 3) : (z > p.z ? 2 : 0);
        const wantF = bot.under ? (p.f + 2) % 4 : p.f;
        const dt = (hd - wantF + 4) % 4;
        turnBias = dt === 2 ? 1.2 : dt ? 0.6 : 0;
      }
      // Prefer waterfalls pouring from an UNSEEN ceiling over horizontal floor puddles (cuts off water at the top first)
      const upBonus = !plug && !waterlogDig && level && !bot.pidAt(x, y + 1, z) ? -5 : 0;
      const pk = plug || secKey(x >> 3, y >> 3, z >> 3);
      const pb = patchBots.get(pk) || 0;
      const sticky = pk === bot.waterPatch ? -10 : (pb ? Math.min(18, pb * 8) : 0);
      const v = s + extra + yBias + turnBias + upBonus + sticky;
      if (v >= bs || (fed && w.uphill(bot.dim, x, y, z))) return;
      const f = plug ? null : w.follow(bot.dim, x, y, z);
      if (f && f.n >= GIVE_UP) return;
      // Prevent late-stage overcrowding: cap active flow bots per 8x8x8 patch (sources, plugs, waterlogged, and vertical climbs are never capped).
      if (level && !plug && !waterlogDig && extra >= -1000) {
        if (pb >= 3 || (pb >= 2 && pk !== bot.waterPatch && s > 12)) { other = "wait"; return; }
      }
      // Only yield on a vertical waterfall to a peer AT OR ABOVE us (never let a bot 40 blocks below kick a climbing bot off the top!).
      let busy = false;
      for (let i = 0; i < taken.length; i++) {
        const t = taken[i];
        if (t.x === x && t.y === y && t.z === z) { busy = true; break; }
        if (level && t.level) {
          if (Math.abs(t.x - x) + Math.abs(t.z - z) >= 3) continue;
          if (t.y >= y ? (level >= 8 || t.level >= 8 || t.y - y < 8) : (extra >= -1000 && y - t.y < 8)) { busy = true; break; }
        } else if (dist3(t.x, t.y, t.z, x, y, z) < 2) { busy = true; break; }
      }
      if (busy) { other = "wait"; return; }
      if (bot.fuel < (s + dist3(x, y, z, dp.x, dp.y, dp.z)) * cfg.fuelPathFactor + 50) { other = other || "fuel"; return; }
      if (f && now < f.next) {
        other = "wait";
        if (s < coolDist) { coolDist = s; coolWait = f.next - now; }
        return;
      }
      bs = v; best = { x, y, z, level, plug, waterlogDig, patch: pk };
    };
    // 1. Wet boundary leaks & non-whitelisted waterlogged seals first (stop incoming water at the source/border)
    const g = this.edge(bot), { openings } = g;
    let nearLeft = 0;
    for (const [k, t] of openings) {
      if (bot.clsAt(t.x, t.y, t.z) !== PASS) { openings.delete(k); continue; }
      if (t.tried.size >= GIVE_UP || t.tried.has(bot.id)) continue;
      if (dist3(p.x, p.y, p.z, t.x, t.y, t.z) <= 24) nearLeft++;
      offer({ x: t.x, y: t.y, z: t.z, level: 0, plug: t.patch }, 0);
    }
    if (best) { bot.waterPatch = best.patch; return best; }
    // 2. Water coming straight down on this turtle: climb immediately (even if stale AIR sits above it on the map!)
    if (up) offer(up, -1e4);
    // 3. Known sources & whitelisted waterlogged blocks (bounded bonus <= 23 -> Cells.near() spatial pruning stays exact!)
    const limit = () => bs + 25;
    const wl = this.waterlogged.get(bot.dim);
    if (wl) wl.near(p, limit, (t) => {
      const cls = bot.clsAt(t.x, t.y, t.z);
      if (cls === MINE || cls === RES) offer({ x: t.x, y: t.y, z: t.z, level: 0, waterlogDig: t.name }, 0);
    }, ab);
    sources.near(p, limit, (t) => offer(t, 0), ab);
    if (best) { bot.waterPatch = best.patch; return best; }
    // Only wait briefly if a nearby boundary leak is actively being closed by another turtle
    if (nearLeft && bot.waited !== g) return other || "wait";
    if (bot.waited === g) other = null;
    // 4. Flow tops and unsure blocks (strong top-down priority; pruning bound matches max negative bonus <= 150)
    const topLimit = () => bs + 150;
    tops.near(p, topLimit, (t) => offer(t, t.level === undefined ? 0 : 8), ab);
    unsure.near(p, topLimit, (t) => offer(t, 0, true), ab);
    // If a local flow right near us is settling and the only available target is a longer flight at the same/lower height,
    // wait the full settle window instead of flying away and bouncing back (never wait when there is a much higher waterfall top to cut off!).
    if (best && best.level && !best.plug && best.y <= p.y + 8 && coolDist <= 20 && coolWait <= this.water.settle + 500 && (!bot.waitFrom || now - bot.waitFrom < this.water.settle + 500)) {
      const far = dist3(p.x, p.y, p.z, best.x, best.y, best.z);
      if (far > 28 && far * 400 > coolWait + coolDist * 400) return "wait";
    }
    if (best) { bot.waterPatch = best.patch; return best; }
    if (!other && g.closed) { // re-check edge once if plugs were placed
      g.closed = 0; g.at = 0; this.edge(bot, true);
      if (this.edge(bot).openings.size) return this.nearestWater(bot);
    }
    return other;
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
        // (a name comes from the game, so no control characters in the terminal)
        console.log(`#${bot.id} ${bot.name} connected from ${sock.req.socket.remoteAddress}`.replace(/[\x00-\x1f\x7f-\x9f]/g, ""));
        return;
      }
      bot.onMessage(msg);
    });
    sock.on("close", () => { if (bot && bot.sock === sock) bot.detach(); });
  }
  botChanged(bot) {
    if (this.bots.get(bot.id) !== bot) return;
    bot._saveDirty = true;
    this.cbBot(bot);
  }
  onLog(bot, line) {
    if (this.bots.get(bot.id) !== bot) return;
    this.cbLog(bot, line);
    const text = `${new Date(line.t).toISOString()} ${line.l} ${line.m}\n`;
    const prev = this._logBuf.get(bot.id);
    this._logBuf.set(bot.id, prev ? prev + text : text);
  }
  isPeer(o, bot) { return o !== bot && !!o.pos && !o.misplaced && !o.lost && !o.gone && o.dim === bot.dim; }
  // (a turtle whose position is wrong isn't where it says it is, so it's left out)
  sameDim(bot) {
    const out = [];
    for (const o of this.bots.values()) if (this.isPeer(o, bot)) out.push(o);
    return out;
  }

  // ---------------------------------------------------------------- traffic
  // The turtle standing in (or moving into) a cell, other than `bot`.
  occupant(bot, x, y, z) {
    for (const o of this.bots.values()) {
      if (!this.isPeer(o, bot)) continue;
      const p = o.pos, r = o.reserved;
      if ((p.x === x && p.y === y && p.z === z) || (r && r[0] === x && r[1] === y && r[2] === z)) return o;
      const a = o.ahead;
      for (let i = 0; i < a.length; i++) {
        const c = a[i];
        if (c[0] === x && c[1] === y && c[2] === z) return o;
      }
    }
    return null;
  }
  tryReserve(bot, x, y, z) {
    if (this.occupant(bot, x, y, z)) return false;
    bot.reserved = [x, y, z];
    return true;
  }
  unreserve(bot) { bot.reserved = null; }
  // Other turtles for route planning: where they are (hard) and where they're heading (soft).
  obstacles(bot) {
    const blocked = [], soft = [];
    for (const o of this.bots.values()) {
      if (!this.isPeer(o, bot)) continue;
      blocked.push([o.pos.x, o.pos.y, o.pos.z]);
      if (o.reserved) blocked.push(o.reserved);
      const a = o.ahead;
      for (let i = 0; i < a.length; i++) blocked.push(a[i]);
      const r = o.route, rn = r.length < 8 ? r.length : 8;
      for (let i = 0; i < rn; i++) soft.push([r[i], 1.5]); // (a light nudge: following is fine)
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
      b = { key, dim, chest: { x: chest.x, y: chest.y, z: chest.z }, jobs: new Map(), skip: new Set(), owned: new Set(), // (owned: the jobs somebody has)
       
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
    const b = this.areaBounds(bot);
    return !!b && x >= b.x0 && x <= b.x1 && y >= b.y0 && y <= b.y1 && z >= b.z0 && z <= b.z1;
  }
  jobsLeft(bot) { // (counted again only when a section was finished)
    try {
      const jobs = this.jobsFor(bot), c = bot.cfg._jobs;
      if (c.at !== this.doneCount) { c.at = this.doneCount; c.left = jobs.reduce((n, j) => n + !j.done, 0); }
      return c.left;
    } catch { return null; }
  }
  ownerAlive(j) {
    if (j.owner == null) return false;
    const o = this.bots.get(j.owner);
    return !!o && (o.online || Date.now() - o.lastSeen < 5 * 60e3) && o.active;
  }

  // The sections that aren't done, by height.
  openRows(bot, all) {
    const c = bot.cfg._jobs;
    if (!(this.doneCount - c.rowsAt < 100)) { // (a few that are done don't matter)
      const rows = new Map();
      for (const j of all) if (!j.done) { const r = rows.get(j.y); if (r) r.push(j); else rows.set(j.y, [j]); }
      c.rowsAt = this.doneCount; c.rows = [...rows].map(([y, jobs]) => ({ y, jobs }));
    }
    return c.rows;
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
    for (const j of base.owned) { if (j.owner == null) base.owned.delete(j); else if (j.owner !== bot.id && this.ownerAlive(j)) busy.push(j); }
    let best = null, bs = Infinity;
    const far = (x, y, z) => dist3(p.x, p.y, p.z, x, y, z) + 0.25 * dist3(dp.x, dp.y, dp.z, x, y, z);
    const consider = (j) => {
      if (j.done) return;
      const mine = j.owner === bot.id, X = j.axis === "x", own = mine ? 1000 : 0; // (finish what we started)
      const ends = [X ? far(j.lo, j.y, j.c) : far(j.c, j.y, j.lo), X ? far(j.hi, j.y, j.c) : far(j.c, j.y, j.hi)];
      if (Math.min(ends[0], ends[1]) - own >= bs) return; // too far already, and everything below only adds to it
      if (j.owner != null && !mine && this.ownerAlive(j)) return;
      let crowd = 0;
      for (const b of busy) if (Math.abs(b.y - j.y) <= 2 && Math.abs(b.c - j.c) <= 5 && b.lo <= j.hi + SECTION && b.hi >= j.lo - SECTION) crowd += 16;
      for (let e = 1; e <= 2; e++) {
        const [x, y, z] = bot.jobCell(j, e === 1 ? j.lo : j.hi);
        let s = ends[e - 1] + crowd - own;
        if (s >= bs) continue;
        if (nearBot(x, y, z, 6)) s += 10;
        if (nearTarget(x, y, z, 12)) s += 25;
        if (s < bs) { bs = s; best = { job: j, end: e }; }
      }
    };
    const all = this.jobsFor(bot), rows = this.openRows(bot, all);
    for (const j of base.owned) if (j.owner === bot.id && rows.some((r) => r.jobs.includes(j))) consider(j);
    for (const { y, jobs } of rows) if (Math.abs(p.y - y) + 0.25 * Math.abs(dp.y - y) < bs) for (const j of jobs) consider(j);
    const set = this.oreSet(bot.dim);
    const pal = this.world.palette, cfg = bot.cfg;
    for (const [k, { x, y, z }] of set) {
      const s = far(x, y, z) - ORE_FIRST;
      if (s >= bs || base.skip.has(k) || bot.isTemp(k)) continue;
      const claim = this.oreClaims.get(`${bot.dim}|${k}`);
      if (claim != null && claim !== bot.id && this.bots.get(claim)?.online) continue;
      if (!this.inArea(bot, x, y, z)) continue;
      if (cfg.classify(this.world.get(bot.dim, x, y, z), pal) !== RES) continue;
      // one turtle per vein: the first one there mines the whole vein anyway
      if (nearTarget(x, y, z, 10) || nearBot(x, y, z, 6)) continue;
      bs = s; best = { ore: true, k, x, y, z };
    }
    if (best && best.job) {
      best.job.owner = bot.id;
      base.owned.add(best.job);
      const [x, y, z] = bot.jobCell(best.job, best.end === 1 ? best.job.lo : best.job.hi);
      bot.target = { x, y, z };
    }
    if (best && best.ore) { this.oreClaims.set(`${bot.dim}|${best.k}`, bot.id); bot.target = { x: best.x, y: best.y, z: best.z }; }
    return best;
  }
  othersActive(bot) {
    for (const o of this.bots.values()) if (this.isPeer(o, bot) && o.online && o.active) return true;
    return false;
  }
  releaseJob(bot, pick) {
    bot.target = null;
    if (!pick) return;
    if (pick.job && pick.job.owner === bot.id && (pick.job.done || bot.recall || bot.returnFlag || !bot.active)) pick.job.owner = null;
    if (pick.ore) this.oreClaims.delete(`${bot.dim}|${pick.k}`);
  }
  finishJob(j) { j.done = true; j.owner = null; this.doneCount++; }
  advance(j, a, fromLo) {
    if (fromLo) j.lo = Math.max(j.lo, a + 1); else j.hi = Math.min(j.hi, a - 1);
    if (j.lo > j.hi) this.finishJob(j);
  }
  skipOre(bot, k) { this.base(bot).skip.add(k); this.oreClaims.delete(`${bot.dim}|${k}`); }

  // ---------------------------------------------------------------- known ores
  oreSet(d) { let s = this.ores.get(d); if (!s) { s = new Map(); this.ores.set(d, s); } return s; }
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
      this.world.forEach(d, (x, y, z, pid) => { if (this.isResPid(pid)) set.set(cs(x, y, z), { x, y, z }); });
    }
  }
  learnKeeper(name) {
    if (this.keep.has(name)) return false;
    this.keep.add(name);
    return true;
  }

  // ---------------------------------------------------------------- docks
  dockCells(bot, kind) {
    const cfg = bot.cfg;
    const chest = kind === "fuel" ? cfg.fuelChest : cfg.chest;
    let sides = kind === "fuel" ? cfg.fuelDocks : cfg.docks;
    if (!Array.isArray(sides) || !sides.length) sides = ["up"];
    return sides.filter((s) => s in SIDES).map((side, i) => {
      const d = SIDES[side];
      const x = chest.x + DX[d], y = chest.y + DY[d], z = chest.z + DZ[d];
      return { side, i, x, y, z, ad: OPP[d], cell: cs(x, y, z), kind };
    });
  }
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
    const y = Math.min(top, go[0].b.cfg.maxY, at.y), F = { x: at.x, y, z: at.z }, going = new Set(go.map((o) => o.b));
    for (const { b } of go) b.task = null;
    let n = 0;
    for (const { b } of go.sort((p, q) => p.d - q.d)) {
      const s = this.spotNear(b, F, null, going);
      if (s) { b.command("goto", { ...s, near: F }); n++; } else stay.push(`#${b.id} finds no room there`);
    }
    return { ok: n > 0, output: `${one && n ? `#${one.id} is` : `${n} turtle${n === 1 ? " is" : "s are"}`} coming to ${F.x} ${F.y} ${F.z}` + (stay.length ? `. Not coming: ${stay.join(", ")}` : "") };
  }
  // Where a turtle that's offline could be: the open blocks around the place it was last seen, nearest first.
  around(o) {
    const pal = this.world.palette, ctx = { read: this.world.reader(o.dim), cls: (p) => o.cfg.classify(p, pal) };
    return openDistances(ctx, o.pos, SEARCH);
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
    const free = all.filter((b) => !b.task && !b.recall && !b.returnFlag && !b.climbing && !b.filling && !b.drying && (b.gps || b.known)).sort((a, b) => d(a) - d(b));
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
      if (c === FORBID || c === RES || (c !== PASS && y > cfg.maxY)) continue;
      const s = near + (c === PASS ? 0 : 4);
      if (s >= bs || (chest && dist3(x, y, z, chest.x, chest.y, chest.z) < 3) || taken.some((o) => dist3(o.x, o.y, o.z, x, y, z) < 2)) continue;
      bs = s; best = { x, y, z };
    }
    return best;
  }
  // A free spot to wait or park in, at least `min` steps from the chest. Spots are two apart in
  // every direction and only in the open, so there is always a way past the turtles in them.
  parkingSpot(bot, min) {
    const base = this.base(bot), c = base.chest, now = Date.now();
    let cache = base._parkCache;
    if (!cache || now - cache.at > 5000) {
      const pal = this.world.palette, cfg = bot.cfg, up = this.dockCells(bot, "chest")[0];
      const read = this.world.reader(bot.dim);
      const clsArr = bot.clsTable ? bot.clsTable(false) : null;
      const ctx = { read, cls: clsArr ? (p) => clsArr[p] : (p) => cfg.classify(p, pal), clsArr, worldDim: this.world.dim(bot.dim) };
      const spots = [];
      for (const s of openDistances(ctx, up, 26)) {
        if (!((s.x - c.x) & 1) || !((s.y - c.y) & 1) || !((s.z - c.z) & 1)) continue;
        let open = 0;
        for (let d = 0; d < 6; d++) {
          const p = read(s.x + DX[d], s.y + DY[d], s.z + DZ[d]);
          if (p && (clsArr ? clsArr[p] : cfg.classify(p, pal)) === 0) open++;
        }
        if (open < 4) continue;
        spots.push({ x: s.x, y: s.y, z: s.z, d: s.d, dc: dist3(s.x, s.y, s.z, c.x, c.y, c.z), k: cs(s.x, s.y, s.z) });
      }
      base._parkCache = cache = { at: now, spots };
    }
    const taken = new Set();
    for (const o of this.bots.values()) {
      if (!this.isPeer(o, bot)) continue;
      taken.add(cs(o.pos.x, o.pos.y, o.pos.z));
      if (o.spot) taken.add(cs(o.spot.x, o.spot.y, o.spot.z));
    }
    const bp = bot.pos, hasTemp = bot.temp.size > 0;
    let best = null, bs = Infinity;
    for (let i = 0; i < cache.spots.length; i++) {
      const s = cache.spots[i];
      if (s.dc < min || s.d >= bs) continue;
      if (taken.has(s.k) || (hasTemp && bot.isTemp(s.k))) continue;
      const v = s.d + 0.5 * dist3(bp.x, bp.y, bp.z, s.x, s.y, s.z);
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

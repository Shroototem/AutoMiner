// Route planning over the global map.
//
// plan(): the cheapest route it can find quickly, mixing walking through known tunnels and digging. It searches from the turtle
// towards the goal (weighted A*, turns count), which settles nearly every trip at once. A reverse search from the goal joins in
// early to detect sealed/boxed-in pockets immediately, and if the route digs a lot two more searches join in (dig-focused and
// walk-focused). Everything lives in reusable typed-array pools (zero allocations, zero GC, zero hash probes on pop/reconstruct).
// astar(): the same idea in plain Maps, for trips beyond the near-space bounds.
//
// Other turtles are obstacles (`blocked`) and their upcoming paths cost extra (`soft`), so routes avoid each other.
"use strict";
const { PASS, FORBID } = require("./config");

const DX = [0, 1, 0, -1, 0, 0], DY = [0, 0, 0, 0, 1, -1], DZ = [-1, 0, 1, 0, 0, 0];
const OPP = [2, 3, 0, 1, 5, 4];
const abs = Math.abs;
const SOFF = 2 ** 21;

class Heap { // binary min-heap on f, carrying (id/key, g) in unboxed typed arrays (zero GC / double boxing)
  constructor(cap = 4096, wide = false) {
    this.wide = wide;
    this.cap = cap;
    this.k = wide ? new Float64Array(cap) : new Int32Array(cap);
    this.f = new Float32Array(cap);
    this.g = new Float32Array(cap);
    this.n = 0;
    this.lastG = 0;
  }
  grow() {
    const cap = this.cap * 2;
    const nk = this.wide ? new Float64Array(cap) : new Int32Array(cap);
    const nf = new Float32Array(cap);
    const ng = new Float32Array(cap);
    nk.set(this.k); nf.set(this.f); ng.set(this.g);
    this.k = nk; this.f = nf; this.g = ng; this.cap = cap;
  }
  push(k, f, g) {
    if (this.n >= this.cap) this.grow();
    let i = this.n++;
    const K = this.k, F = this.f, G = this.g;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (F[p] <= f) break;
      K[i] = K[p]; F[i] = F[p]; G[i] = G[p];
      i = p;
    }
    K[i] = k; F[i] = f; G[i] = g;
  }
  pop() {
    const K = this.k, F = this.f, G = this.g;
    const rk = K[0], rg = G[0];
    const n = --this.n;
    const lk = K[n], lf = F[n], lg = G[n];
    let i = 0;
    for (;;) {
      let c = i * 2 + 1;
      if (c >= n) break;
      if (c + 1 < n && F[c + 1] < F[c]) c++;
      if (F[c] >= lf) break;
      K[i] = K[c]; F[i] = F[c]; G[i] = G[c];
      i = c;
    }
    K[i] = lk; F[i] = lf; G[i] = lg;
    this.lastG = rg;
    return rk;
  }
}

// Blocks are numbered around a start. Near it the numbers fit in 30 bits, which a flat hash table looks up much
// faster than the wide ones a long trip needs. A search that gets to the edge of the near space
// (`edge`) has to be done again with wide numbers.
const NEAR = 512, FLOOR = 256; // near space: 512 blocks to every side, y from -256 to 767
const isNear = (s, g) => abs(s.x - g.x) <= 400 && abs(s.z - g.z) <= 400 && Math.min(s.y, g.y) > -200 && Math.max(s.y, g.y) < 700;
const DK_NEAR = [-1024, 1048576, 1024, -1048576, 1, -1];
const OFF = 131072, SPAN = 262144, YSPAN = 4096; // the wide numbers

function parseCoord(c) {
  if (typeof c !== "string") return c;
  const a = c.indexOf(","), b = c.indexOf(",", a + 1);
  return [+c.slice(0, a), +c.slice(a + 1, b), +c.slice(b + 1)];
}

function makeSpace(ctx, ox, oz, near, inWayTbl) {
  const { read, cls, clsArr } = ctx;
  const S = near ? {
    DK: DK_NEAR, edge: false,
    key: (x, y, z) => (x - ox + NEAR) << 20 | (z - oz + NEAR) << 10 | (y + FLOOR),
    fits: (x, y, z) => abs(x - ox) < NEAR && abs(z - oz) < NEAR && y >= -FLOOR && y < 1024 - FLOOR,
    X: (k) => (k >> 20) - NEAR + ox, Y: (k) => (k & 1023) - FLOOR, Z: (k) => (k >> 10 & 1023) - NEAR + oz,
    classAt: (k) => {
      const a = k >> 20, b = k & 1023, c = k >> 10 & 1023;
      if (a < 1 || a > 1022 || b < 1 || b > 1022 || c < 1 || c > 1022) { S.edge = true; return FORBID; }
      const p = read(a - NEAR + ox, b - FLOOR, c - NEAR + oz);
      return clsArr ? clsArr[p] : (p ? cls(p) : -1);
    },
  } : {
    DK: [-YSPAN, SPAN * YSPAN, YSPAN, -SPAN * YSPAN, 1, -1], edge: false,
    key: (x, y, z) => ((x - ox + OFF) * SPAN + (z - oz + OFF)) * YSPAN + (y + 2048),
    fits: () => true,
    X: (k) => Math.floor(k / (SPAN * YSPAN)) - OFF + ox, Y: (k) => (k % YSPAN) - 2048, Z: (k) => (Math.floor(k / YSPAN) % SPAN) - OFF + oz,
    classAt: (k) => {
      const r = Math.floor(k / YSPAN), p = read(Math.floor(r / SPAN) - OFF + ox, (k % YSPAN) - 2048, (r % SPAN) - OFF + oz);
      return clsArr ? clsArr[p] : (p ? cls(p) : -1);
    },
  };
  if (inWayTbl) {
    inWayTbl.reset();
    const soft = ctx.soft;
    if (soft) for (let i = 0; i < soft.length; i++) {
      const e = soft[i], p = parseCoord(e[0]);
      if (S.fits(p[0], p[1], p[2])) inWayTbl.set(S.key(p[0], p[1], p[2]), e[1]);
    }
    const blk = ctx.blocked;
    if (blk) for (let i = 0; i < blk.length; i++) {
      const p = parseCoord(blk[i]);
      if (S.fits(p[0], p[1], p[2])) inWayTbl.set(S.key(p[0], p[1], p[2]), -1);
    }
    const tmp = ctx.temp;
    if (tmp) for (const c of tmp) {
      const p = parseCoord(c);
      if (S.fits(p[0], p[1], p[2])) inWayTbl.set(S.key(p[0], p[1], p[2]), -1);
    }
    return S;
  }
  S.blocked = new Set(); S.temp = new Set(); S.soft = new Map();
  const at = (c, set) => { const p = parseCoord(c); if (S.fits(p[0], p[1], p[2])) set(S.key(p[0], p[1], p[2])); };
  for (const c of ctx.blocked || []) at(c, (k) => S.blocked.add(k));
  for (const c of ctx.temp || []) at(c, (k) => S.temp.add(k));
  for (const [c, v] of ctx.soft || []) at(c, (k) => S.soft.set(k, v));
  return S;
}

// Stamp-reset open-addressing map: int32 key -> int32 value (nodeId or distance).
class IdxTable {
  constructor(bits) { this.make(1 << bits); this.stamp = 0; this.reset(); }
  make(n) {
    this.mask = n - 1;
    this.keys = new Int32Array(n);
    this.stamps = new Uint32Array(n);
    this.vals = new Int32Array(n);
  }
  reset() { if (++this.stamp > 4e9) { this.stamps.fill(0); this.stamp = 1; } this.used = 0; }
  find(k) {
    const mask = this.mask, stamp = this.stamp, keys = this.keys, stamps = this.stamps;
    for (let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask; stamps[i] === stamp; i = i + 1 & mask) {
      if (keys[i] === k) return this.vals[i];
    }
    return -1;
  }
  set(k, v) {
    if (this.used * 2 >= this.mask) this.grow();
    const mask = this.mask, stamp = this.stamp, keys = this.keys, stamps = this.stamps;
    let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask;
    for (; stamps[i] === stamp; i = i + 1 & mask) {
      if (keys[i] === k) { this.vals[i] = v; return; }
    }
    stamps[i] = stamp; keys[i] = k; this.vals[i] = v; this.used++;
  }
  grow() {
    const { keys, stamps, vals, stamp } = this;
    this.make(keys.length * 2); this.used = 0;
    const mask = this.mask, nKeys = this.keys, nStamps = this.stamps, nVals = this.vals;
    for (let i = 0; i < keys.length; i++) {
      if (stamps[i] !== stamp) continue;
      const k = keys[i];
      let j = Math.imul(k, 0x9e3779b1) >>> 8 & mask;
      while (nStamps[j] === stamp) j = j + 1 & mask;
      nStamps[j] = stamp; nKeys[j] = k; nVals[j] = vals[i]; this.used++;
    }
  }
}

// Stamp-reset open-addressing map: int32 key -> float32 penalty (-1 = blocked, >0 = soft cost).
class InWayTable {
  constructor(bits) { this.make(1 << bits); this.stamp = 0; this.reset(); }
  make(n) {
    this.mask = n - 1;
    this.keys = new Int32Array(n);
    this.stamps = new Uint32Array(n);
    this.g = new Float32Array(n);
  }
  reset() { if (++this.stamp > 4e9) { this.stamps.fill(0); this.stamp = 1; } this.used = 0; }
  find(k) {
    const mask = this.mask, stamp = this.stamp, keys = this.keys, stamps = this.stamps;
    for (let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask; stamps[i] === stamp; i = i + 1 & mask) {
      if (keys[i] === k) return i;
    }
    return -1;
  }
  set(k, v) {
    if (this.used * 2 >= this.mask) this.grow();
    const mask = this.mask, stamp = this.stamp, keys = this.keys, stamps = this.stamps;
    let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask;
    for (; stamps[i] === stamp; i = i + 1 & mask) {
      if (keys[i] === k) { this.g[i] = v; return; }
    }
    stamps[i] = stamp; keys[i] = k; this.g[i] = v; this.used++;
  }
  grow() {
    const { keys, stamps, g, stamp } = this;
    this.make(keys.length * 2); this.used = 0;
    const mask = this.mask, nKeys = this.keys, nStamps = this.stamps, nG = this.g;
    for (let i = 0; i < keys.length; i++) {
      if (stamps[i] !== stamp) continue;
      const k = keys[i];
      let j = Math.imul(k, 0x9e3779b1) >>> 8 & mask;
      while (nStamps[j] === stamp) j = j + 1 & mask;
      nStamps[j] = stamp; nKeys[j] = k; nG[j] = g[i]; this.used++;
    }
  }
}

// Compact sequential node storage indexed by nodeId (heaps store nodeId -> zero hash lookup on pop/reconstruct).
class NodePool {
  constructor(cap) { this.allocArrays(cap); this.len = 0; }
  allocArrays(n) {
    this.cap = n;
    this.key = new Int32Array(n);
    this.x = new Int32Array(n);
    this.y = new Int32Array(n);
    this.z = new Int32Array(n);
    this.g = new Float32Array(n);
    this.par = new Int32Array(n);
    this.dir = new Uint8Array(n);
    this.face = new Uint8Array(n);
    this.done = new Uint8Array(n);
    this.pass = new Uint8Array(n);
  }
  reset() { this.len = 0; }
  grow() {
    const cap = this.cap * 2;
    const copy = (old, Ctor) => { const a = new Ctor(cap); a.set(old); return a; };
    this.key = copy(this.key, Int32Array);
    this.x = copy(this.x, Int32Array);
    this.y = copy(this.y, Int32Array);
    this.z = copy(this.z, Int32Array);
    this.g = copy(this.g, Float32Array);
    this.par = copy(this.par, Int32Array);
    this.dir = copy(this.dir, Uint8Array);
    this.face = copy(this.face, Uint8Array);
    this.done = copy(this.done, Uint8Array);
    this.pass = copy(this.pass, Uint8Array);
    this.cap = cap;
  }
  add(k, x, y, z) {
    if (this.len >= this.cap) this.grow();
    const id = this.len++;
    this.key[id] = k; this.x[id] = x; this.y[id] = y; this.z[id] = z;
    this.g[id] = Infinity; this.done[id] = 0; this.pass[id] = 0;
    return id;
  }
}

const seenIdx = new IdxTable(16), backIdx = new IdxTable(13), inWay = new InWayTable(11);
const fwd = new NodePool(16384), bwd = new NodePool(4096);
const main = new Heap(8192), dig = new Heap(4096), walk = new Heap(4096), probe = new Heap(4096);
// Reusable 8-slot 2x2x2 section cache with 30-bit integer keys (eliminates Float64 secKey math on ~96% cache hits).
const secK32 = new Int32Array(8), secArr = new Array(8);
// Reusable BFS buffers for openDistances()
const bfsIdx = new IdxTable(14);
let bfsQ = new Int32Array(8192), bfsD = new Int32Array(8192);

const EARLY_BACK = 256; // start lightweight reverse pocket check early so walled-in goals fail in <0.2ms
const WALK_EXP = 250; // start PASS-only greedy tunnel racer early so long cavern/shaft trips finish in ~400 nodes instead of 5000!
const HARD_DUG = 600, HARD_EXP = 2400, DIG_WEIGHT = 1.12, WALKS = 3000;

function plan(ctx, start, goal) {
  const { cfg, read, cls, clsArr, worldDim, inside } = ctx;
  const { x: sx, y: sy, z: sz } = start, { x: gx, y: gy, z: gz } = goal;
  if (!isNear(start, goal)) return { path: null, found: false, expanded: 0 };
  const S = makeSpace(ctx, sx, sz, true, inWay);
  const sk = S.key(sx, sy, sz), gk = S.key(gx, gy, gz);
  if (sk === gk) return { path: [], found: true, expanded: 0, cost: 0, walked: 0 };

  const dg = cfg.digCost, unk = cfg.unknownCost, tc = cfg.turnCost, maxY = cfg.maxY, limit = cfg.pathNodeLimit;
  const noUnknown = !!ctx.noUnknown;
  const w = cfg.heuristicWeight, wWalk = Math.max(3.2, w * 2.5), wDig = Math.max(dg, unk) * DIG_WEIGHT;
  const hasInWay = inWay.used > 0;
  const xMin = sx - NEAR + 1, xMax = sx - NEAR + 1022, zMin = sz - NEAR + 1, zMax = sz - NEAR + 1022, yMin = -FLOOR + 1, yMax = -FLOOR + 1022;

  const hasInside = !!inside;
  const ix0 = hasInside ? inside.x0 : 0, ix1 = hasInside ? inside.x1 : 0;
  const iy0 = hasInside ? inside.y0 : 0, iy1 = hasInside ? inside.y1 : 0;
  const iz0 = hasInside ? inside.z0 : 0, iz1 = hasInside ? inside.z1 : 0;
  const placedCells = hasInside ? inside.placedCells : null;
  const fillPids = hasInside ? inside.fillPids : null;
  const hasPlaced = !!(placedCells && fillPids && inside.hasPlaced);
  const directWorld = !!(worldDim && clsArr);
  if (directWorld) secK32.fill(-1);

  let met = false, hitFence = false, lastCl = -1;
  const readPid = directWorld ? (x, y, z) => {
    const cx = x >> 4, cy = y >> 4, cz = z >> 4;
    const slot = (cx & 1) | ((cz & 1) << 1) | ((cy & 1) << 2);
    const k32 = ((cx & 1023) << 20) | ((cz & 1023) << 10) | (cy & 1023);
    let s = secArr[slot];
    if (secK32[slot] !== k32) {
      secK32[slot] = k32;
      s = secArr[slot] = worldDim.get(((cx + SOFF) * 4194304 + (cz + SOFF)) * 256 + (cy + 128)) || null;
    }
    return s ? s[(x & 15) | ((z & 15) << 4) | ((y & 15) << 8)] : 0;
  } : read;

  const enterAt = (k, x, y, z) => { // cost of entering block (x,y,z) with key k, or 0 = impossible
    if (x < xMin || x > xMax || y < yMin || y > yMax || z < zMin || z > zMax) { S.edge = true; lastCl = FORBID; return 0; }
    if (hasInside && (x < ix0 || x > ix1 || y < iy0 || y > iy1 || z < iz0 || z > iz1)) { hitFence = true; lastCl = FORBID; return 0; }
    const p = readPid(x, y, z);
    const cl = clsArr ? clsArr[p] : (p ? cls(p) : -1);
    if (hasInside && cl !== PASS) {
      if (y === iy1 || x === ix0 || x === ix1 || z === iz0 || z === iz1) { hitFence = true; lastCl = FORBID; return 0; }
      if (hasPlaced && p && fillPids[p] && placedCells.get(x, y, z)) { hitFence = true; lastCl = FORBID; return 0; }
    }
    lastCl = cl;
    if (hasInWay) {
      const wi = inWay.find(k);
      if (wi >= 0) {
        const extra = inWay.g[wi];
        if (extra < 0) { if (cl !== FORBID) met = true; return 0; }
        if (cl === FORBID || (cl < 0 && (noUnknown || y > maxY))) return 0;
        return (cl === PASS ? 1 : cl < 0 ? unk : dg) + extra;
      }
    }
    if (cl === FORBID || (cl < 0 && (noUnknown || y > maxY))) return 0;
    return cl === PASS ? 1 : cl < 0 ? unk : dg;
  };

  if (!enterAt(gk, gx, gy, gz)) return { path: null, found: false, expanded: 0, sealed: true, waitable: met, hitFence };
  const goalPass = lastCl === PASS ? 1 : 0;

  // Instant 6-neighbor check around goal: if goal is completely boxed in (bedrock or 5 turtles around dock), fail in 0 nodes!
  let goalExits = 0, goalMet = false;
  for (let d = 0; d < 6; d++) {
    const nk = gk + DK_NEAR[d];
    if (nk === sk) { goalExits = 1; break; }
    met = false;
    if (enterAt(nk, gx + DX[d], gy + DY[d], gz + DZ[d])) { goalExits = 1; break; }
    if (met) goalMet = true;
  }
  if (!goalExits) return { path: null, found: false, expanded: 0, sealed: true, waitable: goalMet, hitFence };
  met = false;

  const direct = abs(sx - gx) + abs(sy - gy) + abs(sz - gz);
  seenIdx.reset(); fwd.reset(); main.n = 0;
  const startId = fwd.add(sk, sx, sy, sz);
  seenIdx.set(sk, startId);
  fwd.g[startId] = 0; fwd.par[startId] = -1; fwd.face[startId] = start.f || 0;
  { const sp = readPid(sx, sy, sz); fwd.pass[startId] = (clsArr ? clsArr[sp] : (sp ? cls(sp) : -1)) === PASS ? 1 : 0; }
  main.push(startId, w * direct, 0);

  let expanded = 0, dug = 0, hard = false, walkStarted = false, backStarted = false, round = 0, walks = 0;
  let meetFwd = -1, meetBack = -1, cost = 0, bestId = startId, bestH = direct, metBack = false;

  const startBack = () => {
    backStarted = true;
    probe.n = 0; backIdx.reset(); bwd.reset();
    const id = bwd.add(gk, gx, gy, gz);
    backIdx.set(gk, id);
    bwd.g[id] = 0; bwd.par[id] = -1; bwd.dir[id] = 7; bwd.pass[id] = goalPass;
    probe.push(id, w * direct, 0);
  };

  const stepBack = () => { // one step back from the goal; false when there's nowhere left to go: it's walled in
    while (probe.n) {
      const id = probe.pop(), g = probe.lastG;
      if (bwd.done[id] || g > bwd.g[id]) continue;
      bwd.done[id] = 1;
      const k = bwd.key[id];
      const fj = seenIdx.find(k);
      if (fj >= 0 && fwd.done[fj]) { meetFwd = fj; meetBack = id; cost = fwd.g[fj] + g; return true; }
      const x = bwd.x[id], y = bwd.y[id], z = bwd.z[id];
      const step = enterAt(k, x, y, z);
      const next = bwd.dir[id], parId = bwd.par[id], parKey = parId >= 0 ? bwd.key[parId] : -1, before = met;
      met = false;
      for (let d = 0; d < 6; d++) {
        const p = k + DK_NEAR[d];
        if (p === parKey) continue;
        let n = backIdx.find(p);
        if (n >= 0 && bwd.done[n]) continue;
        const px = x + DX[d], py = y + DY[d], pz = z + DZ[d];
        let isPass;
        if (p === sk) { isPass = fwd.pass[startId]; }
        else {
          if (!enterAt(p, px, py, pz)) continue;
          isPass = lastCl === PASS ? 1 : 0;
        }
        const fd = OPP[d]; // forward move p -> k
        const ng = g + step + (next < 4 && fd < 4 && fd !== next ? ((fd ^ next) === 2 ? tc + tc : tc) : 0);
        if (n < 0) { n = bwd.add(p, px, py, pz); backIdx.set(p, n); }
        else if (ng >= bwd.g[n]) continue;
        bwd.g[n] = ng; bwd.par[n] = id; bwd.dir[n] = fd; bwd.done[n] = 0; bwd.pass[n] = isPass;
        probe.push(n, ng + w * (abs(px - sx) + abs(py - sy) + abs(pz - sz)), ng);
      }
      if (met) metBack = true; // (only what's around the goal says if waiting helps)
      met = before;
      return true;
    }
    return false;
  };

  const walledIn = () => ({ path: null, found: false, expanded, sealed: true, waitable: metBack, hitFence });

  while (main.n > 0) {
    if (!backStarted && expanded >= EARLY_BACK) startBack();
    if (!walkStarted && expanded >= WALK_EXP) {
      walkStarted = true;
      walk.n = 0;
      const mK = main.k, mG = main.g, mN = main.n;
      const sDone = fwd.done, sG = fwd.g, sX = fwd.x, sY = fwd.y, sZ = fwd.z, sPass = fwd.pass;
      for (let i = 0; i < mN; i++) {
        const nid = mK[i], g = mG[i];
        if (sDone[nid] || !sPass[nid] || g > sG[nid]) continue;
        walk.push(nid, g + wWalk * (abs(sX[nid] - gx) + abs(sY[nid] - gy) + abs(sZ[nid] - gz)), g);
      }
    }
    if (!hard && (dug >= HARD_DUG || expanded >= HARD_EXP)) {
      hard = true;
      dig.n = 0;
      const mK = main.k, mG = main.g, mN = main.n;
      const sDone = fwd.done, sG = fwd.g, sX = fwd.x, sY = fwd.y, sZ = fwd.z;
      for (let i = 0; i < mN; i++) {
        const nid = mK[i], g = mG[i];
        if (sDone[nid] || g > sG[nid]) continue;
        dig.push(nid, g + wDig * (abs(sX[nid] - gx) + abs(sY[nid] - gy) + abs(sZ[nid] - gz)), g);
      }
      if (!backStarted) startBack();
    }
    if (backStarted && (++round & (hard ? 3 : 7)) === 0) {
      if (!stepBack()) return walledIn();
      if (meetFwd !== -1) break;
      continue;
    }
    let heap = main;
    if (walkStarted && walk.n && walks < WALKS && (hard ? (round & 1) === 0 : (round & 3) !== 0)) { heap = walk; walks++; }
    else if (hard && dig.n && (round & 3) === 3) heap = dig;
    const id = heap.pop(), pg = heap.lastG;
    if (fwd.done[id] || pg > fwd.g[id]) continue;
    fwd.done[id] = 1;
    const g = fwd.g[id], k = fwd.key[id];
    if (k === gk) { meetFwd = id; meetBack = -1; cost = g; break; }
    if (backStarted) {
      const bj = backIdx.find(k);
      if (bj >= 0 && bwd.done[bj]) { meetFwd = id; meetBack = bj; cost = g + bwd.g[bj]; break; }
    }
    if (++expanded > limit) break;
    const x = fwd.x[id], y = fwd.y[id], z = fwd.z[id];
    const h = abs(x - gx) + abs(y - gy) + abs(z - gz);
    const face = fwd.face[id], parId = fwd.par[id], parKey = parId >= 0 ? fwd.key[parId] : -1;
    if (h < bestH) { bestH = h; bestId = id; }
    if (!hard && !fwd.pass[id]) dug++;
    for (let d = 0; d < 6; d++) {
      const nk = k + DK_NEAR[d];
      if (nk === parKey) continue;
      let j = seenIdx.find(nk);
      if (j >= 0 && fwd.done[j]) continue;
      const nx = x + DX[d], ny = y + DY[d], nz = z + DZ[d];
      let c = enterAt(nk, nx, ny, nz);
      if (!c) continue;
      if (d < 4 && d !== face) c += (d ^ face) === 2 ? tc + tc : tc;
      const ng = g + c;
      if (j < 0) { j = fwd.add(nk, nx, ny, nz); seenIdx.set(nk, j); }
      else if (ng >= fwd.g[j]) continue;
      const isPass = lastCl === PASS ? 1 : 0;
      fwd.g[j] = ng; fwd.par[j] = id; fwd.dir[j] = d; fwd.face[j] = d < 4 ? d : face; fwd.pass[j] = isPass;
      const nh = abs(nx - gx) + abs(ny - gy) + abs(nz - gz);
      main.push(j, ng + w * nh, ng);
      if (walkStarted && isPass) walk.push(j, ng + wWalk * nh, ng);
      if (hard) dig.push(j, ng + wDig * nh, ng);
    }
  }
  if (S.edge) return { path: null, found: false, expanded, hitFence };
  const found = meetFwd !== -1, endId = found ? meetFwd : bestId, closed = !found && !main.n; // (closed: the turtle itself can't get out)
  if (closed) {
    if (!backStarted) startBack();
    for (let i = 0; i < 500; i++) if (!stepBack()) return walledIn();
  }
  if (!found && (endId === startId || (closed && !met))) return { path: null, found, expanded, sealed: closed, waitable: met, hitFence };
  // Reconstruct path directly through nodeId parent pointers (zero hash lookups)
  const path = [];
  let walked = 0;
  for (let id = endId; id !== startId; id = fwd.par[id]) {
    path.push(fwd.dir[id]);
    if (fwd.pass[id]) walked++;
  }
  path.reverse();
  if (found && meetBack > 0) {
    for (let id = meetBack; id > 0; id = bwd.par[id]) {
      path.push(bwd.dir[id]);
      if (bwd.pass[bwd.par[id]]) walked++;
    }
  }
  return { path, found, expanded, cost: found ? cost : fwd.g[endId], walked, hitFence };
}

// Turn-aware weighted A*. Returns the best partial route when the budget runs out.
function astar(ctx, start, goal) {
  const { cfg } = ctx;
  const S = makeSpace(ctx, start.x, start.z, false), { DK } = S;
  const sk = S.key(start.x, start.y, start.z), gk = S.key(goal.x, goal.y, goal.z);
  const w = cfg.heuristicWeight, unk = cfg.unknownCost, dg = cfg.digCost, tc = cfg.turnCost;
  const G = new Map([[sk, 0]]), PAR = new Map(), PD = new Map(), AD = new Map([[sk, start.f]]), CL = new Set();
  const h = new Heap(1024, true);
  h.push(sk, 0, 0);
  let bestK = sk, bestH = abs(start.x - goal.x) + abs(start.y - goal.y) + abs(start.z - goal.z);
  let found = false, expanded = 0;
  while (h.n > 0) {
    const k = h.pop();
    if (CL.has(k)) continue;
    CL.add(k);
    if (k === gk) { found = true; break; }
    if (++expanded > cfg.pathNodeLimit) break;
    const x = S.X(k), y = S.Y(k), z = S.Z(k);
    const hh = abs(x - goal.x) + abs(y - goal.y) + abs(z - goal.z);
    if (hh < bestH) { bestK = k; bestH = hh; }
    const g0 = G.get(k), af = AD.get(k);
    for (let d = 0; d < 6; d++) {
      const nk = k + DK[d];
      if (CL.has(nk) || S.blocked.has(nk) || S.temp.has(nk)) continue;
      const cl = S.classAt(nk);
      let cost;
      if (cl === PASS) cost = 1;
      else if (cl === FORBID) continue;
      else if (cl >= 0) cost = dg;
      else { if (y + DY[d] > cfg.maxY) continue; cost = unk; }
      if (S.soft.has(nk)) cost += S.soft.get(nk);
      if (d < 4) { const t = (d - af + 4) % 4; if (t === 2) cost += tc + tc; else if (t) cost += tc; }
      const ng = g0 + cost;
      const og = G.get(nk);
      if (og === undefined || ng < og) {
        G.set(nk, ng); PAR.set(nk, k); PD.set(nk, d); AD.set(nk, d < 4 ? d : af);
        h.push(nk, ng + w * (abs(x + DX[d] - goal.x) + abs(y + DY[d] - goal.y) + abs(z + DZ[d] - goal.z)), ng);
      }
    }
  }
  const target = found ? gk : bestK;
  if (target === sk) return { path: null, found: false, expanded };
  const path = [];
  for (let k = target; k !== sk; k = PAR.get(k)) path.push(PD.get(k));
  path.reverse();
  return { path, found, expanded, cost: G.get(target), walked: 0 };
}

// Walking-only distances from a point through known open blocks (no digging).
// Uses reusable typed arrays + inline section cache in near space (zero Map/Set GC).
function openDistances(ctx, start, depth) {
  const ox = start.x, oz = start.z;
  if (isNear(start, start) && depth < 300) {
    const { read, cls, clsArr, worldDim } = ctx;
    const directWorld = !!(worldDim && clsArr);
    if (directWorld) secK32.fill(-1);
    const readPid = directWorld ? (x, y, z) => {
      const cx = x >> 4, cy = y >> 4, cz = z >> 4;
      const slot = (cx & 1) | ((cz & 1) << 1) | ((cy & 1) << 2);
      const k32 = ((cx & 1023) << 20) | ((cz & 1023) << 10) | (cy & 1023);
      let s = secArr[slot];
      if (secK32[slot] !== k32) {
        secK32[slot] = k32;
        s = secArr[slot] = worldDim.get(((cx + SOFF) * 4194304 + (cz + SOFF)) * 256 + (cy + 128)) || null;
      }
      return s ? s[(x & 15) | ((z & 15) << 4) | ((y & 15) << 8)] : 0;
    } : read;
    const hasBlocked = !!(ctx.blocked && ctx.blocked.length);
    if (hasBlocked) {
      inWay.reset();
      for (let i = 0; i < ctx.blocked.length; i++) {
        const p = parseCoord(ctx.blocked[i]);
        if (abs(p[0] - ox) < NEAR && abs(p[2] - oz) < NEAR && p[1] >= -FLOOR && p[1] < 1024 - FLOOR) {
          inWay.set((p[0] - ox + NEAR) << 20 | (p[2] - oz + NEAR) << 10 | (p[1] + FLOOR), -1);
        }
      }
    }
    const sk = (start.x - ox + NEAR) << 20 | (start.z - oz + NEAR) << 10 | (start.y + FLOOR);
    bfsIdx.reset();
    bfsIdx.set(sk, 0);
    bfsQ[0] = sk; bfsD[0] = 0;
    let tail = 1;
    const out = [{ x: start.x, y: start.y, z: start.z, d: 0 }];
    for (let head = 0; head < tail; head++) {
      const k = bfsQ[head], nd = bfsD[head] + 1;
      if (nd > depth) break;
      const x = (k >> 20) - NEAR + ox, y = (k & 1023) - FLOOR, z = (k >> 10 & 1023) - NEAR + oz;
      for (let i = 0; i < 6; i++) {
        const nk = k + DK_NEAR[i];
        if (bfsIdx.find(nk) >= 0) continue;
        if (hasBlocked && inWay.find(nk) >= 0) continue;
        const nx = x + DX[i], ny = y + DY[i], nz = z + DZ[i];
        const a = nk >> 20, b = nk & 1023, c = nk >> 10 & 1023;
        if (a < 1 || a > 1022 || b < 1 || b > 1022 || c < 1 || c > 1022) continue;
        const p = readPid(nx, ny, nz);
        if (!p || (clsArr ? clsArr[p] : cls(p)) !== PASS) continue;
        bfsIdx.set(nk, nd);
        if (tail >= bfsQ.length) {
          const nq = new Int32Array(bfsQ.length * 2), nda = new Int32Array(bfsD.length * 2);
          nq.set(bfsQ); nda.set(bfsD); bfsQ = nq; bfsD = nda;
        }
        bfsQ[tail] = nk; bfsD[tail] = nd; tail++;
        out.push({ x: nx, y: ny, z: nz, d: nd });
      }
    }
    return out;
  }
  const S = makeSpace(ctx, ox, oz, false), { DK } = S;
  const sk = S.key(start.x, start.y, start.z);
  const F = new Map([[sk, 0]]);
  const q = [sk];
  for (let head = 0; head < q.length; head++) {
    const k = q[head];
    const d = F.get(k) + 1;
    if (d > depth) break;
    for (let i = 0; i < 6; i++) {
      const nk = k + DK[i];
      if (!F.has(nk) && !S.blocked.has(nk) && S.classAt(nk) === PASS) { F.set(nk, d); q.push(nk); }
    }
  }
  const out = [];
  for (const [k, d] of F) out.push({ x: S.X(k), y: S.Y(k), z: S.Z(k), d });
  return out;
}

module.exports = { plan, astar, openDistances, DX, DY, DZ, OPP };

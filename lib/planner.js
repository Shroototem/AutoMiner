// Route planning over the global map.
//
// plan(): the cheapest route it can find quickly, mixing walking through known tunnels and digging. It searches from the turtle
// towards the goal (weighted A*, turns count), which settles nearly every trip at once. If that has to dig a lot, two more searches
// join in: one that pushes straight through the stone, and one that prefers open tunnels. A small search back from the goal finds
// out if it's walled in. When there's no way at all it says so (`sealed`), and whether waiting could help (`waitable`: a turtle is
// in the way). Everything is kept in number arrays that are used again for the next route: nothing to allocate or clear.
// astar(): the same idea in plain Maps, for trips too long for that.
//
// Other turtles are obstacles (`blocked`) and their upcoming paths cost extra (`soft`), so routes avoid each other.
"use strict";
const { PASS, FORBID } = require("./config");

const DX = [0, 1, 0, -1, 0, 0], DY = [0, 0, 0, 0, 1, -1], DZ = [-1, 0, 1, 0, 0, 0];
const OPP = [2, 3, 0, 1, 5, 4];
const abs = Math.abs;

class Heap { // binary min-heap on f, carrying (key, g) in unboxed typed arrays (zero GC / double boxing)
  constructor(cap = 4096, wide = false) {
    this.wide = wide;
    this.cap = cap;
    this.k = wide ? new Float64Array(cap) : new Int32Array(cap);
    this.f = new Float32Array(cap);
    this.g = new Float32Array(cap);
    this.n = 0;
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

// Blocks are numbered around a start. Near it the numbers fit in 30 bits, which a Map looks up much
// faster than the wide ones a long trip needs. A search that gets to the edge of the near space
// (`edge`) has to be done again with wide numbers.
const NEAR = 512, FLOOR = 256; // near space: 512 blocks to every side, y from -256 to 767
const isNear = (s, g) => abs(s.x - g.x) <= 400 && abs(s.z - g.z) <= 400 && Math.min(s.y, g.y) > -200 && Math.max(s.y, g.y) < 700;
function makeSpace(ctx, ox, oz, near, table) { // (table: where to put what's in the way, for plan)
  const { read, cls } = ctx;
  const S = near ? {
    DK: [-1024, 1048576, 1024, -1048576, 1, -1], edge: false,
    key: (x, y, z) => (x - ox + NEAR) << 20 | (z - oz + NEAR) << 10 | (y + FLOOR),
    fits: (x, y, z) => abs(x - ox) < NEAR && abs(z - oz) < NEAR && y >= -FLOOR && y < 1024 - FLOOR,
    X: (k) => (k >> 20) - NEAR + ox, Y: (k) => (k & 1023) - FLOOR, Z: (k) => (k >> 10 & 1023) - NEAR + oz,
    // class of block k (from the map): PASS/MINE/FORBID/RES, or -1 unknown
    classAt: (k) => {
      const a = k >> 20, b = k & 1023, c = k >> 10 & 1023;
      if (a < 1 || a > 1022 || b < 1 || b > 1022 || c < 1 || c > 1022) { S.edge = true; return FORBID; }
      const p = read(a - NEAR + ox, b - FLOOR, c - NEAR + oz);
      return p ? cls(p) : -1;
    },
  } : {
    DK: [-YSPAN, SPAN * YSPAN, YSPAN, -SPAN * YSPAN, 1, -1], edge: false,
    key: (x, y, z) => ((x - ox + OFF) * SPAN + (z - oz + OFF)) * YSPAN + (y + 2048),
    fits: () => true,
    X: (k) => Math.floor(k / (SPAN * YSPAN)) - OFF + ox, Y: (k) => (k % YSPAN) - 2048, Z: (k) => (Math.floor(k / YSPAN) % SPAN) - OFF + oz,
    classAt: (k) => {
      const r = Math.floor(k / YSPAN), p = read(Math.floor(r / SPAN) - OFF + ox, (k % YSPAN) - 2048, (r % SPAN) - OFF + oz);
      return p ? cls(p) : -1;
    },
  };
  const at = (c, set) => { const [x, y, z] = typeof c === "string" ? c.split(",").map(Number) : c; if (S.fits(x, y, z)) set(S.key(x, y, z)); };
  if (table) {
    table.reset();
    const put = (c, v) => at(c, (k) => { const i = table.put(k); table.g[i] = v; }); // (put may replace the arrays: first that)
    for (const [c, v] of ctx.soft || []) put(c, v);
    for (const l of [ctx.blocked, ctx.temp]) for (const c of l || []) put(c, -1);
    return S;
  }
  S.blocked = new Set(); S.temp = new Set(); S.soft = new Map();
  for (const c of ctx.blocked || []) at(c, (k) => S.blocked.add(k));
  for (const c of ctx.temp || []) at(c, (k) => S.temp.add(k));
  for (const [c, v] of ctx.soft || []) at(c, (k) => S.soft.set(k, v));
  return S;
}
const OFF = 131072, SPAN = 262144, YSPAN = 4096; // the wide numbers

// Blocks met by a search: a hash table that's emptied by raising `stamp`.
class Table {
  constructor(bits) { this.make(1 << bits); this.stamp = 0; this.reset(); }
  make(n) {
    this.mask = n - 1;
    this.keys = new Int32Array(n); this.stamps = new Uint32Array(n);
    this.g = new Float32Array(n); // cost so far
    this.par = new Int32Array(n); // the block before it
    this.dir = new Uint8Array(n); // the way it was entered
    this.face = new Uint8Array(n); // and the way the turtle faces then
    this.done = new Uint8Array(n);
    this.pass = new Uint8Array(n); // 1 if PASS (avoids re-reading map in hard mode!)
  }
  reset() { if (++this.stamp > 4e9) { this.stamps.fill(0); this.stamp = 1; } this.used = 0; }
  find(k) { // its place in the arrays, or -1
    const { mask, stamp, keys, stamps } = this;
    for (let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask; stamps[i] === stamp; i = i + 1 & mask) if (keys[i] === k) return i;
    return -1;
  }
  put(k) { // the same, and it's added if it's not there
    if (this.used * 2 >= this.mask) this.grow();
    const { mask, stamp, keys, stamps } = this;
    let i = Math.imul(k, 0x9e3779b1) >>> 8 & mask;
    for (; stamps[i] === stamp; i = i + 1 & mask) if (keys[i] === k) return i;
    stamps[i] = stamp; keys[i] = k; this.g[i] = Infinity; this.done[i] = 0; this.pass[i] = 0; this.used++;
    return i;
  }
  grow() {
    const { keys, stamps, g, par, dir, face, done, pass, stamp } = this;
    this.make(keys.length * 2); this.used = 0;
    for (let i = 0; i < keys.length; i++) {
      if (stamps[i] !== stamp) continue;
      const j = this.put(keys[i]);
      this.g[j] = g[i]; this.par[j] = par[i]; this.dir[j] = dir[i]; this.face[j] = face[i]; this.done[j] = done[i]; this.pass[j] = pass[i];
    }
  }
}
const seen = new Table(16), back = new Table(12), inWay = new Table(11); // from the turtle, from the goal, and other turtles
const main = new Heap(), dig = new Heap(), walk = new Heap(), probe = new Heap();
const HARD = 1200, DIG_WEIGHT = 1.12, WALKS = 2500; // (blocks dug into before the other searches join in)

function plan(ctx, start, goal) {
  const { cfg, read, cls, clsArr } = ctx, { x: sx, y: sy, z: sz } = start, { x: gx, y: gy, z: gz } = goal;
  const S = makeSpace(ctx, sx, sz, true, inWay), { DK } = S;
  if (!isNear(start, goal)) return { path: null, found: false, expanded: 0 };
  const sk = S.key(sx, sy, sz), gk = S.key(gx, gy, gz);
  if (sk === gk) return { path: [], found: true, expanded: 0, cost: 0, walked: 0 };
  const dg = cfg.digCost, unk = cfg.unknownCost, tc = cfg.turnCost, maxY = cfg.maxY, limit = cfg.pathNodeLimit;
  const w = cfg.heuristicWeight, wDig = Math.max(dg, unk) * DIG_WEIGHT;
  const hasInWay = inWay.used > 0;
  const xMin = sx - NEAR + 1, xMax = sx - NEAR + 1022, zMin = sz - NEAR + 1, zMax = sz - NEAR + 1022, yMin = -FLOOR + 1, yMax = -FLOOR + 1022;
  let met = false, lastCl = -1; // was a turtle/temp block in the way? + cached class of last evaluated cell
  const enterAt = (k, x, y, z) => { // cost of entering block (x,y,z) with key k, or 0 = impossible
    if (x < xMin || x > xMax || y < yMin || y > yMax || z < zMin || z > zMax) { S.edge = true; lastCl = FORBID; return 0; }
    const p = read(x, y, z);
    const cl = clsArr ? clsArr[p] : (p ? cls(p) : -1);
    lastCl = cl;
    if (hasInWay) {
      const wi = inWay.find(k);
      if (wi >= 0) {
        const extra = inWay.g[wi];
        if (extra < 0) { if (cl !== FORBID) met = true; return 0; }
        if (cl === FORBID || (cl < 0 && y > maxY)) return 0;
        return (cl === PASS ? 1 : cl < 0 ? unk : dg) + extra;
      }
    }
    if (cl === FORBID || (cl < 0 && y > maxY)) return 0;
    return cl === PASS ? 1 : cl < 0 ? unk : dg;
  };
  if (!enterAt(gk, gx, gy, gz)) return { path: null, found: false, expanded: 0, sealed: true, waitable: met };

  const direct = abs(sx - gx) + abs(sy - gy) + abs(sz - gz);
  seen.reset(); main.n = 0;
  const first = seen.put(sk);
  seen.g[first] = 0; seen.par[first] = -1; seen.face[first] = start.f || 0;
  { const sp = read(sx, sy, sz); seen.pass[first] = (clsArr ? clsArr[sp] : (sp ? cls(sp) : -1)) === PASS ? 1 : 0; }
  main.push(sk, w * direct, 0);
  let expanded = 0, dug = 0, hard = false, round = 0, walks = 0, meet = -1, cost = 0, best = sk, bestH = direct, metBack = false;
  const startBack = () => {
    probe.n = 0; back.reset();
    const i = back.put(gk);
    back.g[i] = 0; back.par[i] = -1; back.dir[i] = 7;
    probe.push(gk, w * direct, 0);
  };
  const stepBack = () => { // one step back from the goal; false when there's nowhere left to go: it's walled in
    while (probe.n) {
      const k = probe.pop(), g = probe.lastG, i = back.find(k);
      if (back.done[i] || g > back.g[i]) continue;
      back.done[i] = 1;
      const j = seen.find(k);
      if (j >= 0) { meet = k; cost = seen.g[j] + g; return true; }
      const x = S.X(k), y = S.Y(k), z = S.Z(k), step = enterAt(k, x, y, z), next = back.dir[i], bpar = back.par[i], before = met;
      met = false;
      for (let d = 0; d < 6; d++) {
        const p = k + DK[d];
        if (p === bpar) continue;
        let n = back.find(p);
        if (n >= 0 && back.done[n]) continue;
        const px = x + DX[d], py = y + DY[d], pz = z + DZ[d];
        if (p !== sk && !enterAt(p, px, py, pz)) continue;
        const fd = OPP[d]; // forward move p -> k
        const ng = g + step + (next < 4 && fd < 4 && fd !== next ? ((fd ^ next) === 2 ? tc + tc : tc) : 0);
        if (n < 0) n = back.put(p);
        else if (ng >= back.g[n]) continue;
        back.g[n] = ng; back.par[n] = k; back.dir[n] = fd; back.done[n] = 0;
        probe.push(p, ng + w * (abs(px - sx) + abs(py - sy) + abs(pz - sz)), ng);
      }
      if (met) metBack = true; // (only what's around the goal says if waiting helps)
      met = before;
      return true;
    }
    return false;
  };
  const walledIn = () => ({ path: null, found: false, expanded, sealed: true, waitable: metBack });
  while (main.n > 0) {
    if (!hard && (dug >= HARD || expanded >= HARD * 7)) {
      hard = true;
      dig.n = walk.n = 0;
      const mK = main.k, mG = main.g, mN = main.n;
      for (let i = 0; i < mN; i++) {
        const k = mK[i], g = mG[i], si = seen.find(k);
        if (si < 0 || seen.done[si] || g > seen.g[si]) continue;
        const f = g + wDig * (abs(S.X(k) - gx) + abs(S.Y(k) - gy) + abs(S.Z(k) - gz));
        dig.push(k, f, g);
        if (seen.pass[si]) walk.push(k, f, g);
      }
      startBack();
    }
    if (hard && (++round & 7) === 0) {
      if (!stepBack()) return walledIn();
      if (meet !== -1) break;
      continue;
    }
    let heap = main;
    if (hard) {
      if (walk.n && walks < WALKS && (round & 1) === 0) { heap = walk; walks++; } else if (dig.n && (round & 3) === 3) heap = dig;
    }
    const k = heap.pop(), pg = heap.lastG, i = seen.find(k);
    if (seen.done[i] || pg > seen.g[i]) continue;
    seen.done[i] = 1;
    const g = seen.g[i];
    if (k === gk) { meet = k; cost = g; break; }
    if (hard) { const j = back.find(k); if (j >= 0) { meet = k; cost = g + back.g[j]; break; } }
    if (++expanded > limit) break;
    const x = S.X(k), y = S.Y(k), z = S.Z(k), h = abs(x - gx) + abs(y - gy) + abs(z - gz), face = seen.face[i], par = seen.par[i];
    if (h < bestH) { bestH = h; best = k; }
    if (!hard && !seen.pass[i]) dug++;
    for (let d = 0; d < 6; d++) {
      const nk = k + DK[d];
      if (nk === par) continue;
      let j = seen.find(nk);
      if (j >= 0 && seen.done[j]) continue;
      const nx = x + DX[d], ny = y + DY[d], nz = z + DZ[d];
      let c = enterAt(nk, nx, ny, nz);
      if (!c) continue;
      if (d < 4 && d !== face) c += (d ^ face) === 2 ? tc + tc : tc;
      const ng = g + c;
      if (j < 0) j = seen.put(nk);
      else if (ng >= seen.g[j]) continue;
      const isPass = lastCl === PASS ? 1 : 0;
      seen.g[j] = ng; seen.par[j] = k; seen.dir[j] = d; seen.face[j] = d < 4 ? d : face; seen.pass[j] = isPass;
      const nh = abs(nx - gx) + abs(ny - gy) + abs(nz - gz);
      main.push(nk, ng + w * nh, ng);
      if (hard) {
        const fh = ng + wDig * nh;
        dig.push(nk, fh, ng);
        if (isPass) walk.push(nk, fh, ng);
      }
    }
  }
  if (S.edge) return { path: null, found: false, expanded };
  const found = meet !== -1, end = found ? meet : best, closed = !found && !main.n; // (closed: the turtle itself can't get out)
  if (closed) {
    if (!hard) startBack();
    for (let i = 0; i < 500; i++) if (!stepBack()) return walledIn();
  }
  if (!found && (end === sk || (closed && !met))) return { path: null, found, expanded, sealed: closed, waitable: met };
  // (with a turtle in the way: as close as it can get, so it's there when the other one has moved)
  const path = [];
  for (let k = end; k !== sk;) { const i = seen.find(k); path.push(seen.dir[i]); k = seen.par[i]; }
  path.reverse();
  if (found) for (let k = meet; k !== gk;) { const i = back.find(k); path.push(back.dir[i]); k = back.par[i]; }
  let walked = 0, k = sk;
  for (const d of path) { k += DK[d]; const si = seen.find(k); if (si >= 0 ? seen.pass[si] : S.classAt(k) === PASS) walked++; }
  return { path, found, expanded, cost: found ? cost : seen.g[seen.find(end)], walked };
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
function openDistances(ctx, start, depth) {
  const S = makeSpace(ctx, start.x, start.z, isNear(start, start) && depth < 300), { DK } = S;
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

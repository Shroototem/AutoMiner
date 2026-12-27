// Route planning over the global map.
//
// plan(): cheapest route mixing digging and walking known tunnels. A BFS gives
// walking distance to every known open block near the turtle; a search runs
// backwards from the goal (digging through stone/unknown), and wherever it
// touches a reachable tunnel "walk the rest" becomes a candidate. Branches that
// can't beat the best candidate are pruned.
// astar(): turn-aware weighted A*, used when plan() runs out of budget.
//
// Other turtles are obstacles (`blocked`) and their upcoming paths cost extra
// (`soft`), so routes avoid each other.
"use strict";
const { PASS, FORBID } = require("./config");

const OFF = 131072, SPAN = 262144, YSPAN = 4096, XSTEP = SPAN * YSPAN;
const DK = [-YSPAN, XSTEP, YSPAN, -XSTEP, 1, -1];
const DX = [0, 1, 0, -1, 0, 0], DY = [0, 0, 0, 0, 1, -1], DZ = [-1, 0, 1, 0, 0, 0];
const OPP = [2, 3, 0, 1, 5, 4];
const abs = Math.abs;

class Heap { // binary min-heap on f, carrying (key, g)
  constructor() { this.k = []; this.f = []; this.g = []; this.n = 0; }
  push(k, f, g) {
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

function makeSpace(ctx, ox, oz) {
  const key = (x, y, z) => ((x - ox + OFF) * SPAN + (z - oz + OFF)) * YSPAN + (y + 2048);
  const unkey = (k) => {
    const y = (k % YSPAN) - 2048;
    const r = Math.floor(k / YSPAN);
    return [Math.floor(r / SPAN) - OFF + ox, y, (r % SPAN) - OFF + oz];
  };
  const toKeys = (cells) => {
    const s = new Map();
    if (cells) for (const [c, v] of cells) { const [x, y, z] = c.split(",").map(Number); s.set(key(x, y, z), v); }
    return s;
  };
  const blocked = toKeys(ctx.blocked ? [...ctx.blocked].map((c) => [c, true]) : null);
  const temp = toKeys(ctx.temp ? [...ctx.temp].map((c) => [c, true]) : null);
  const soft = toKeys(ctx.soft);
  const { read, cls } = ctx;
  // class of block k (from the map): PASS/MINE/FORBID/RES, or -1 unknown
  const classAt = (k) => {
    const [x, y, z] = unkey(k);
    const p = read(x, y, z);
    return p ? cls(p) : -1;
  };
  return { key, unkey, blocked, temp, soft, classAt };
}

function plan(ctx, start, goal) {
  const { cfg } = ctx;
  const S = makeSpace(ctx, start.x, start.z);
  const sk = S.key(start.x, start.y, start.z), gk = S.key(goal.x, goal.y, goal.z);
  if (gk === sk) return { path: [], found: true, expanded: 0, cost: 0, walked: 0 };
  const unk = cfg.unknownCost, dg = cfg.digCost, tc = cfg.turnCost, w = cfg.heuristicWeight;
  const minY = cfg.minY, maxY = cfg.maxY, limit = cfg.pathNodeLimit;
  const px = start.x, py = start.y, pz = start.z;
  const direct = abs(px - goal.x) + abs(py - goal.y) + abs(pz - goal.z);

  // walking distance to known open blocks
  const depth = Math.floor(direct * Math.max(unk, dg) + 4 * tc) + 2;
  const F = new Map([[sk, 0]]);
  const q = [sk];
  for (let head = 0; head < q.length; head++) {
    const k = q[head];
    const d = F.get(k) + 1;
    if (d > depth) break;
    for (let i = 0; i < 6; i++) {
      const nk = k + DK[i];
      if (F.has(nk) || S.blocked.has(nk) || S.temp.has(nk)) continue;
      if (S.classAt(nk) === PASS) { F.set(nk, d); q.push(nk); }
    }
  }

  const EC = new Map();
  const enter = (k, y) => { // forward cost of entering block k, or 0 = impossible
    let c = EC.get(k);
    if (c !== undefined) return c;
    if (S.blocked.has(k) || S.temp.has(k)) c = 0;
    else {
      const cl = S.classAt(k);
      if (cl === PASS) c = 1;
      else if (cl === FORBID) c = 0;
      else if (cl >= 0) c = dg;
      else c = y < minY || y > maxY ? 0 : unk;
      if (c && S.soft.has(k)) c += S.soft.get(k);
    }
    EC.set(k, c);
    return c;
  };

  const G = new Map([[gk, 0]]), NX = new Map(), LD = new Map();
  const h = new Heap();
  h.push(gk, w * direct, 0);
  let best = Infinity, bestK = null, expanded = 0;
  while (h.n > 0) {
    const k = h.pop(), g = h.lastG;
    if (g > G.get(k)) continue;
    const [x, y, z] = S.unkey(k);
    const hh = abs(x - px) + abs(y - py) + abs(z - pz);
    if (g + hh >= best) continue;
    const f = F.get(k);
    if (f !== undefined && g + f < best) { best = g + f; bestK = k; }
    if (++expanded > limit) break;
    const step = k !== sk && enter(k, y);
    if (!step) continue;
    const ld = LD.get(k);
    for (let d = 0; d < 6; d++) {
      const p = k + DK[d];
      const py2 = y + DY[d];
      if (p !== sk && !enter(p, py2)) continue;
      const fd = OPP[d]; // forward move p -> k
      let cost = step;
      if (ld !== undefined && fd < 4 && ld < 4 && fd !== ld) cost += fd === OPP[ld] ? tc + tc : tc;
      const ng = g + cost;
      const og = G.get(p);
      if (og === undefined || ng < og) {
        G.set(p, ng); NX.set(p, k); LD.set(p, fd);
        h.push(p, ng + w * (abs(x + DX[d] - px) + abs(py2 - py) + abs(z + DZ[d] - pz)), ng);
      }
    }
  }
  if (bestK === null) return { path: null, found: false, expanded };

  // walk the known part: descend the distance field from bestK back to us
  const walk = [];
  let c = bestK, prev = -1;
  while (F.get(c) > 0) {
    const v = F.get(c);
    let pick = -1;
    for (let d = 0; d < 6; d++) if (F.get(c + DK[d]) === v - 1 && (pick < 0 || d === prev)) pick = d;
    walk.push(OPP[pick]);
    prev = pick;
    c += DK[pick];
  }
  const path = walk.reverse();
  for (c = bestK; c !== gk; c = NX.get(c)) path.push(LD.get(c));
  let walked = 0;
  c = sk;
  for (const d of path) { c += DK[d]; if (S.classAt(c) === PASS) walked++; }
  return { path, found: true, expanded, cost: best, walked };
}

// Turn-aware weighted A*. Returns the best partial route when the budget runs out.
function astar(ctx, start, goal) {
  const { cfg } = ctx;
  const S = makeSpace(ctx, start.x, start.z);
  const sk = S.key(start.x, start.y, start.z), gk = S.key(goal.x, goal.y, goal.z);
  const w = cfg.heuristicWeight, unk = cfg.unknownCost, dg = cfg.digCost, tc = cfg.turnCost;
  const G = new Map([[sk, 0]]), PAR = new Map(), PD = new Map(), AD = new Map([[sk, start.f]]), CL = new Set();
  const h = new Heap();
  h.push(sk, 0, 0);
  let bestK = sk, bestH = abs(start.x - goal.x) + abs(start.y - goal.y) + abs(start.z - goal.z);
  let found = false, expanded = 0;
  while (h.n > 0) {
    const k = h.pop();
    if (CL.has(k)) continue;
    CL.add(k);
    if (k === gk) { found = true; break; }
    if (++expanded > cfg.pathNodeLimit) break;
    const [x, y, z] = S.unkey(k);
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
      else { const ny = y + DY[d]; if (ny < cfg.minY || ny > cfg.maxY) continue; cost = unk; }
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
  const S = makeSpace(ctx, start.x, start.z);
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
  for (const [k, d] of F) { const [x, y, z] = S.unkey(k); out.push({ x, y, z, d }); }
  return out;
}

module.exports = { plan, astar, openDistances, DX, DY, DZ, OPP };

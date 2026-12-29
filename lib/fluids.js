// Where one kind of fluid (lava or water) is, and which way it flows.
"use strict";
const { DX, DZ } = require("./planner");
const { secKey } = require("./world");

const place = (x, y, z) => (x & 15) | ((z & 15) << 4) | ((y & 15) << 8);
// Something per block, in sections of 16x16x16 like the map: a lookup needs no text.
class Cells {
  constructor() { this.secs = new Map(); this.lastKey = NaN; this.last = null; }
  sec(x, y, z) {
    const k = secKey(x >> 4, y >> 4, z >> 4);
    if (k !== this.lastKey) { this.lastKey = k; this.last = this.secs.get(k) || null; }
    return this.last;
  }
  get(x, y, z) { const s = this.sec(x, y, z); return s ? s.get(place(x, y, z)) : undefined; }
  set(x, y, z, v) {
    let s = this.sec(x, y, z);
    if (!s) { this.last = s = new Map(); s.x = (x >> 4) * 16; s.y = (y >> 4) * 16; s.z = (z >> 4) * 16; this.secs.set(this.lastKey, s); }
    s.set(place(x, y, z), v);
  }
  delete(x, y, z) { const s = this.sec(x, y, z); return !!s && s.delete(place(x, y, z)); }
  clear() { this.secs.clear(); this.lastKey = NaN; }
  // Everything that can be closer than limit() to `p` (limit() may shrink on the way): what's nearby first.
  // Optional `bounds` ({ x0, x1, y0, y1, z0, z1 }) skips entire 16x16x16 sections outside the box in O(1).
  near(p, limit, fn, bounds = null) {
    const bx0 = bounds ? bounds.x0 : -Infinity, bx1 = bounds ? bounds.x1 : Infinity;
    const by0 = bounds ? bounds.y0 : -Infinity, by1 = bounds ? bounds.y1 : Infinity;
    const bz0 = bounds ? bounds.z0 : -Infinity, bz1 = bounds ? bounds.z1 : Infinity;
    for (let pass = 0; pass < 2; pass++) {
      const close = pass === 0;
      for (const s of this.secs.values()) {
        if (!s.size) continue;
        if (bounds && (s.x + 15 < bx0 || s.x > bx1 || s.y + 15 < by0 || s.y > by1 || s.z + 15 < bz0 || s.z > bz1)) continue;
        const dx = p.x < s.x ? s.x - p.x : p.x > s.x + 15 ? p.x - s.x - 15 : 0;
        const dy = p.y < s.y ? s.y - p.y : p.y > s.y + 15 ? p.y - s.y - 15 : 0;
        const dz = p.z < s.z ? s.z - p.z : p.z > s.z + 15 ? p.z - s.z - 15 : 0;
        const far = dx + dy + dz;
        if ((far < 16) !== close || far >= limit()) continue;
        for (const v of s.values()) fn(v);
      }
    }
  }
}
const NEW = -1; // level not known

class Fluids {
  constructor(world, name, settle, isHeld) {
    this.world = world; this.name = name;
    this.settle = settle; // how long it takes to flow or dry up, more or less
    this.onLook = null; // (d, x, y, z, real): should be dry there, someone has to look. `real`: someone did, and there's still some
    this.isHeld = isHeld || null; // optional (d, x, y, z) => true if a turtle is temporarily standing in a source there
    this.ver = 0;
    this.dims = new Map(); // dim -> { level: 0 = a source, 1-8 flowing, NEW; lists: see list(); followed: { n: how often that block was followed, next: not again before this time }; maybe: see expectDry() }
  }
  dim(d) { let m = this.dims.get(d); if (!m) this.dims.set(d, m = { level: new Cells(), lists: null, followed: new Cells(), maybe: new Cells() }); return m; }
  // What fed it is gone, so it should dry up. Nobody has seen that yet: it stays on the map as it was until a turtle has looked at it, but it's not
  // where water comes from any more. { x, y, z, at: since when }
  expectDry(d, x, y, z) {
    const m = this.dim(d);
    if (!m.level.delete(x, y, z)) return;
    m.maybe.set(x, y, z, { x, y, z, at: Date.now() });
    this.changed(d, x, y, z);
    if (this.onLook) this.onLook(d, x, y, z, false);
  }
  isExpectedDry(d, x, y, z) { return this.dim(d).maybe.get(x, y, z) !== undefined; }
  // A turtle looked, and there's really some there.
  saw(d, x, y, z, level = NEW) {
    const m = this.dim(d), e = m.maybe.get(x, y, z);
    if (!e) return;
    this.add(d, x, y, z, level);
    const until = e.at + 2 * this.settle, f = m.followed.get(x, y, z);
    if (Date.now() < until && !(f && f.next >= until)) m.followed.set(x, y, z, { n: f ? f.n : 0, next: until }); // (it may still be draining)
    if (this.onLook) this.onLook(d, x, y, z, true);
  }
  level(d, x, y, z) { return this.dim(d).level.get(x, y, z); } // undefined: none there
  isSource(d, x, y, z) { return this.level(d, x, y, z) === 0; }
  has(d, x, y, z) { return this.level(d, x, y, z) !== undefined; }
  sourceList(d) { const out = []; for (const s of this.dim(d).level.secs.values()) for (const [i, v] of s) if (v === 0) out.push(`${s.x + (i & 15)},${s.y + (i >> 8)},${s.z + (i >> 4 & 15)}`); return out; }
  forget(d, x, y, z) {
    this.dim(d).maybe.delete(x, y, z);
    if (this.dim(d).level.delete(x, y, z)) {
      const f = this.dim(d).followed.get(x, y, z);
      if (f && f.n >= 99) this.dim(d).followed.delete(x, y, z);
      this.changed(d, x, y, z);
    }
  }
  add(d, x, y, z, level = NEW) {
    const m = this.dim(d).level;
    this.dim(d).maybe.delete(x, y, z);
    if (m.get(x, y, z) === level) return;
    m.set(x, y, z, level);
    this.changed(d, x, y, z);
  }
  // Kept up to date block by block, so that nobody has to go through all of the fluid to find where to go:
  // sources, tops (where a flow comes from as far as it's known: what uphill() ends at) and unsure (level unknown, with more above it).
  // Which list a block is on only depends on the blocks beside and above it.
  list(d) {
    const m = this.dim(d);
    if (!m.lists) {
      m.lists = { sources: new Cells(), tops: new Cells(), unsure: new Cells() };
      for (const s of m.level.secs.values()) for (const i of s.keys()) this.sort(m, d, s.x + (i & 15), s.y + (i >> 8), s.z + (i >> 4 & 15));
    }
    return m.lists;
  }
  changed(d, x, y, z) {
    this.ver++;
    const m = this.dim(d);
    if (!m.lists) return; // (nobody asked yet)
    this.sort(m, d, x, y, z);
    this.sort(m, d, x, y - 1, z);
    for (let e = 0; e < 4; e++) this.sort(m, d, x + DX[e], y, z + DZ[e]);
  }
  sort(m, d, x, y, z) {
    const l = m.lists, level = m.level.get(x, y, z);
    let on = null;
    if (level === 0) on = l.sources;
    else if (level !== undefined) {
      const fed = this.has(d, x, y + 1, z);
      if (fed) { if (level === NEW) on = l.unsure; }
      else if (level === NEW || level === 8) on = l.tops;
      else {
        const eff = level >= 9 ? level - 8 : level;
        on = l.tops;
        for (let e = 0; e < 4; e++) if (this.strength(d, x + DX[e], y, z + DZ[e]) < eff) { on = null; break; }
      }
    }
    if (on !== l.sources) l.sources.delete(x, y, z);
    if (on !== l.tops) l.tops.delete(x, y, z);
    if (on !== l.unsure) l.unsure.delete(x, y, z);
    if (on) on.set(x, y, z, { x, y, z, level: level === NEW ? undefined : level });
  }
  // How far a block is from what feeds it: 0 = a source or full falling (level 8), else 1..7 (for 1..7 and falling 9..15). Undefined: not known, or none there.
  strength(d, x, y, z) { const l = this.level(d, x, y, z); return l === 8 ? 0 : l >= 9 ? l - 8 : l === NEW ? undefined : l; }
  // Would water of this level stay there, as far as the map goes? With water above it, or beside it with a stronger/feeding level.
  // Level 8 (full falling) only comes from above (or unseen above); levels 1..7 and 9..15 (falling partial) also accept stronger horizontal neighbors.
  // Undefined: not sure, a block it could come from was never seen (or not how high the water in it is).
  fed(d, x, y, z, level) {
    const held = this.isHeld;
    if (held && held(d, x, y + 1, z, true)) return true;
    const up = this.world.get(d, x, y + 1, z);
    if (this.has(d, x, y + 1, z)) return true;
    if (level === 8) return up ? false : undefined;
    let sure = !!up;
    const eff = level >= 9 ? level - 8 : level;
    for (let e = 0; e < 4; e++) {
      const a = x + DX[e], c = z + DZ[e];
      if (held && held(d, a, y, c, true)) return true;
      const nl = this.level(d, a, y, c), s = this.strength(d, a, y, c);
      if (s < eff && (nl !== 8 || this.has(d, a, y + 1, c) || !this.world.get(d, a, y + 1, c) || (held && held(d, a, y + 1, c, true)))) return true;
      if (!this.world.get(d, a, y, c) || nl === NEW) sure = false;
    }
    return sure ? false : undefined;
  }
  // Does water run off through here? (On anything else, two sources make a third one between them.)
  drains(d, x, y, z) { const n = this.world.name(this.world.get(d, x, y, z)); return /air$/.test(n || "") || this.level(d, x, y, z) > 0 || this.isExpectedDry(d, x, y, z); }
  // This block isn't `name` any more (or weakened): whatever it was feeding should dry up. Someone has to go and look: see expectDry().
  // `wasSource`: true only if the origin block was a source (level 0 / NEW), not flowing water.
  // `placed`: optional Set("x,y,z") of recently filled blocks (only two adjacent sources over solid ground can form a new source).
  dried(d, x, y, z, wasSource = false, placed = null) {
    const now = Date.now();
    const todo = [[x, y, z, wasSource]];
    for (let i = 0; i < todo.length && i < 20000; i++) {
      const [a, b, c, src] = todo[i];
      for (let e = 0; e < 5; e++) {
        const px = e < 4 ? a + DX[e] : a, py = e < 4 ? b : b - 1, pz = e < 4 ? c + DZ[e] : c;
        const level = this.level(d, px, py, pz);
        if (!(level > 0)) continue; // (NEW is below 0: could be a source)
        const f = this.fed(d, px, py, pz, level);
        if (f !== false) {
          // Immediate neighbor of the block we just closed (`i === 0`) still touches an UNSEEN cell:
          // wait `this.settle` for Minecraft to finish draining before a bot dives into it (never chain recursively!).
          if (f === undefined && i === 0) {
            const cur = this.dim(d).followed.get(px, py, pz);
            const until = now + this.settle;
            if (!cur || cur.next < until) this.dim(d).followed.set(px, py, pz, { n: cur ? cur.n : 0, next: until });
          }
          continue;
        }
        // A level-1 block only turns into a new source in Minecraft if >=2 orthogonal level-0 sources touched it over solid ground.
        // Flowing water (src=false) NEVER creates a source; only guard if the filled block was a source AND another side was also placed.
        if (level === 1 && src && !this.drains(d, px, py - 1, pz)) {
          let otherPlaced = false;
          if (placed && placed.size) {
            for (let k = 0; k < 4; k++) {
              const ox = px + DX[k], oz = pz + DZ[k];
              if ((ox !== a || oz !== c) && placed.has(`${ox},${py},${oz}`)) { otherPlaced = true; break; }
            }
          }
          if (otherPlaced) continue;
        }
        this.expectDry(d, px, py, pz);
        todo.push([px, py, pz, false]);
      }
    }
  }
  // Follow a flow up to where it comes from, as far as the map goes: { x, y, z, level } of the last block. That's worth a look even if
  // it seems to come from nowhere: then it's gone, or the map is out of date. Null if it leads to a source that's known already.
  uphill(d, x, y, z) {
    for (;;) { // (ends: it only ever goes up, or to a lower level)
      const level = this.level(d, x, y, z);
      if (!level) return null; // a source that's known already, or none there
      if (this.has(d, x, y + 1, z)) { y++; continue; }
      if (level === NEW || level === 8) return { x, y, z, level: level === NEW ? undefined : level };
      let low = level >= 9 ? level - 8 : level, to = -1;
      for (let e = 0; e < 4; e++) { const s = this.strength(d, x + DX[e], y, z + DZ[e]); if (s < low) { low = s; to = e; } }
      if (to < 0) return { x, y, z, level };
      x += DX[to]; z += DZ[to];
    }
  }
  // Is it flowing down onto `p`? Then it comes from up there: the top of that, as far as it's known.
  above(d, p) { return this.level(d, p.x, p.y + 1, p.z) ? this.uphill(d, p.x, p.y + 1, p.z) : null; }
  // A block that was followed gets another look once things have settled, then less and less often.
  didFollow(d, x, y, z) {
    const n = (this.follow(d, x, y, z)?.n || 0) + 1;
    this.dim(d).followed.set(x, y, z, { n, next: Date.now() + Math.min(this.settle * 2 ** (n - 1), 10 * 60e3) });
  }
  // A turtle came through on its way along the flow: nobody has to go there again right away.
  passed(d, x, y, z) {
    const m = this.dim(d), f = m.followed.get(x, y, z), next = Date.now() + 2 * this.settle;
    if (!f || f.next < next) m.followed.set(x, y, z, { n: f ? f.n : 0, next });
  }
  seal(d, x, y, z) { this.dim(d).followed.set(x, y, z, { n: 99, next: Infinity }); }
  follow(d, x, y, z) { return this.dim(d).followed.get(x, y, z); }
  forgetFollowed() { for (const m of this.dims.values()) { m.followed.clear(); } }
}

module.exports = { Fluids, Cells };

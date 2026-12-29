// Global block map shared by every turtle.
//
// Storage: 16x16x16 sections (Uint16Array of palette ids, 0 = never seen),
// grouped in regions of 8x8x8 sections. Each region is one file of
// deflate-compressed sections, rewritten atomically when it changes:
//   data/world/<dimension>/r.<rx>.<ry>.<rz>.bin
//   data/world/palette.json      [{ name, tags, level }]   (id = index; 0 unknown, 1 air; level: only for fluids)
// Mostly-stone sections compress to a few hundred bytes, and a lookup is one
// Map get + an array index, which keeps the path planner fast.
"use strict";
const fs = require("fs");
const path = require("path");
const zlib = require("zlib");

const SOFF = 2 ** 21;
const secKey = (sx, sy, sz) => ((sx + SOFF) * 4194304 + (sz + SOFF)) * 256 + (sy + 128);
function secCoords(k) {
  const sy = (k % 256) - 128;
  const r = Math.floor(k / 256);
  return [Math.floor(r / 4194304) - SOFF, sy, (r % 4194304) - SOFF];
}
const palKey = (name, level) => (level === undefined ? name : `${name}#${level}`);
const idx = (x, y, z) => (x & 15) | ((z & 15) << 4) | ((y & 15) << 8);
const MAGIC = Buffer.from("AMR1");
const deflateRawAsync = (buf, opts) => new Promise((res, rej) => zlib.deflateRaw(buf, opts, (e, out) => (e ? rej(e) : res(out))));

class World {
  constructor(dir) {
    this.dir = dir;
    this.palette = [null, { name: "minecraft:air", tags: [] }];
    this.pids = new Map([["minecraft:air", 1]]);
    this.dims = new Map(); // dim -> Map(secKey -> Uint16Array)
    this.counts = new Map(); // dim -> known cells
    this.dirty = new Set(); // "dim|rx|ry|rz"
    this.packed = new WeakMap(); // section -> its compressed form, until it changes
    this._secVer = new WeakMap(); // section -> mutation counter (guards async deflate caching)
    this._madeDirs = new Set();
    this._flushing = false;
    this._flushAgain = false;
    this.palDirty = false;
    this.listeners = [];
    fs.mkdirSync(dir, { recursive: true });
    this.load();
  }

  // ---------------------------------------------------------------- palette
  // (a fluid is in it once without a level, and once for every level that was seen)
  pid(name, tags, level) {
    const key = palKey(name, level), known = this.pids.get(key);
    if (known) {
      if (tags && tags.length && !this.palette[known].tags.length) {
        const sorted = tags.slice().sort();
        this.palDirty = true;
        this.palette.forEach((p, i) => { if (p && p.name === name) { p.tags = sorted; for (const fn of this.listeners) fn("tags", i); } });
      }
      return known;
    }
    const plain = level === undefined ? null : this.palette[this.pid(name, tags)]; // (turtles tell a block's tags only once)
    const id = this.palette.length;
    if (id > 65535) throw new Error("palette full");
    this.palette.push(plain ? { name, tags: plain.tags, level } : { name, tags: (tags || []).slice().sort() });
    this.pids.set(key, id);
    this.palDirty = true;
    for (const fn of this.listeners) fn("palette", id);
    return id;
  }
  name(pid) { const p = this.palette[pid]; return p ? p.name : null; }
  level(pid) { const p = this.palette[pid]; return p ? p.level : undefined; }

  // ---------------------------------------------------------------- cells
  dim(d) {
    let m = this.dims.get(d);
    if (!m) { m = new Map(); this.dims.set(d, m); this.counts.set(d, 0); }
    return m;
  }
  get(d, x, y, z) {
    const s = this.dim(d).get(secKey(x >> 4, y >> 4, z >> 4));
    return s ? s[idx(x, y, z)] : 0;
  }
  // Fast reader for one dimension (8-slot 2x2x2 section cache eliminates Map thrashing across chunk borders).
  reader(d) {
    const m = this.dim(d);
    const keys = new Float64Array(8).fill(NaN);
    const secs = new Array(8).fill(null);
    return (x, y, z) => {
      const sx = x >> 4, sy = y >> 4, sz = z >> 4;
      const slot = (sx & 1) | ((sz & 1) << 1) | ((sy & 1) << 2);
      const k = secKey(sx, sy, sz);
      let s = secs[slot];
      if (keys[slot] !== k) { keys[slot] = k; s = secs[slot] = m.get(k) || null; }
      return s ? s[idx(x, y, z)] : 0;
    };
  }
  set(d, x, y, z, pid) {
    if (y < -2048 || y > 2047) return false;
    const m = this.dim(d);
    const sx = x >> 4, sy = y >> 4, sz = z >> 4;
    const k = secKey(sx, sy, sz);
    let s = m.get(k);
    if (!s) { s = new Uint16Array(4096); m.set(k, s); }
    const i = idx(x, y, z);
    const old = s[i];
    if (old === pid) return false;
    if (!old) this.counts.set(d, this.counts.get(d) + 1);
    s[i] = pid;
    this.packed.delete(s);
    this._secVer.set(s, (this._secVer.get(s) || 0) + 1);
    this.dirty.add(`${d}|${sx >> 3}|${sy >> 3}|${sz >> 3}`);
    for (const fn of this.listeners) fn("cell", d, x, y, z, pid, old);
    return true;
  }
  onChange(fn) { this.listeners.push(fn); }
  count(d) { return this.counts.get(d) || 0; }
  dimensions() { return [...this.dims.keys()]; }

  // Every section of a dimension as one binary blob for the web viewer:
  // repeated [int32 sx, int32 sy, int32 sz, uint16 x 4096]
  encode(d) {
    const m = this.dim(d);
    const out = Buffer.alloc(m.size * (12 + 8192));
    let o = 0;
    for (const [k, s] of m) {
      const [sx, sy, sz] = secCoords(k);
      out.writeInt32LE(sx, o); out.writeInt32LE(sy, o + 4); out.writeInt32LE(sz, o + 8);
      Buffer.from(s.buffer, s.byteOffset, 8192).copy(out, o + 12);
      o += 12 + 8192;
    }
    return out;
  }
  // Visit every known cell: fn(x, y, z, pid)
  forEach(d, fn) {
    for (const [k, s] of this.dim(d)) {
      const [sx, sy, sz] = secCoords(k);
      for (let i = 0; i < 4096; i++) {
        const p = s[i];
        if (p) fn(sx * 16 + (i & 15), sy * 16 + (i >> 8), sz * 16 + ((i >> 4) & 15), p);
      }
    }
  }

  // ---------------------------------------------------------------- persistence
  load() {
    try {
      const pal = JSON.parse(fs.readFileSync(path.join(this.dir, "palette.json"), "utf8"));
      if (Array.isArray(pal) && pal[1] && pal[1].name === "minecraft:air") {
        this.palette = pal.map((p) => (p ? { name: p.name, tags: p.tags || [], level: p.level } : null));
        this.pids = new Map();
        this.palette.forEach((p, i) => { if (p) this.pids.set(palKey(p.name, p.level), i); });
      }
    } catch {}
    let dims = [];
    try { dims = fs.readdirSync(this.dir, { withFileTypes: true }).filter((e) => e.isDirectory()).map((e) => e.name); } catch {}
    for (const d of dims) {
      const m = this.dim(d);
      let n = 0;
      for (const f of fs.readdirSync(path.join(this.dir, d))) {
        const r = f.match(/^r\.(-?\d+)\.(-?\d+)\.(-?\d+)\.bin$/);
        if (!r) continue;
        const [rx, ry, rz] = r.slice(1).map(Number);
        let buf;
        try { buf = fs.readFileSync(path.join(this.dir, d, f)); } catch { continue; }
        if (buf.length < 6 || !buf.subarray(0, 4).equals(MAGIC)) continue;
        const cnt = buf.readUInt16LE(4);
        let o = 6;
        for (let i = 0; i < cnt && o + 6 <= buf.length; i++) {
          const li = buf.readUInt16LE(o), len = buf.readUInt32LE(o + 2);
          o += 6;
          const raw = zlib.inflateRawSync(buf.subarray(o, o + len));
          o += len;
          const s = new Uint16Array(4096);
          Buffer.from(s.buffer).set(raw.subarray(0, 8192));
          const sx = rx * 8 + (li & 7), sz = rz * 8 + ((li >> 3) & 7), sy = ry * 8 + (li >> 6);
          m.set(secKey(sx, sy, sz), s);
          for (let j = 0; j < 4096; j++) if (s[j]) n++;
        }
      }
      this.counts.set(d, n);
    }
  }
  flush() {
    if (this.palDirty) {
      this.palDirty = false;
      writeAtomic(path.join(this.dir, "palette.json"), JSON.stringify(this.palette));
    }
    if (!this.dirty.size) return 0;
    const regions = [...this.dirty];
    this.dirty.clear();
    for (const r of regions) {
      const [d, rx, ry, rz] = r.split("|").map((v, i) => (i ? Number(v) : v));
      const m = this.dim(d);
      const parts = [];
      let cnt = 0;
      for (let ly = 0; ly < 8; ly++) for (let lz = 0; lz < 8; lz++) for (let lx = 0; lx < 8; lx++) {
        const s = m.get(secKey(rx * 8 + lx, ry * 8 + ly, rz * 8 + lz));
        if (!s) continue;
        let z = this.packed.get(s);
        if (!z) this.packed.set(s, z = zlib.deflateRawSync(Buffer.from(s.buffer, s.byteOffset, 8192), { level: 4 }));
        const h = Buffer.alloc(6);
        h.writeUInt16LE(lx | (lz << 3) | (ly << 6), 0);
        h.writeUInt32LE(z.length, 2);
        parts.push(h, z);
        cnt++;
      }
      const head = Buffer.alloc(6);
      MAGIC.copy(head);
      head.writeUInt16LE(cnt, 4);
      const ddir = path.join(this.dir, d);
      if (!this._madeDirs.has(ddir)) { fs.mkdirSync(ddir, { recursive: true }); this._madeDirs.add(ddir); }
      writeAtomic(path.join(ddir, `r.${rx}.${ry}.${rz}.bin`), Buffer.concat([head, ...parts]));
    }
    return regions.length;
  }
  // Non-blocking flush for periodic background saves (deflates on worker threads, writes via fs.promises).
  async flushAsync() {
    if (this._flushing) { this._flushAgain = true; return 0; }
    this._flushing = true;
    let total = 0;
    try {
      do {
        this._flushAgain = false;
        if (this.palDirty) {
          this.palDirty = false;
          await writeAtomicAsync(path.join(this.dir, "palette.json"), JSON.stringify(this.palette));
        }
        if (!this.dirty.size) continue;
        const regions = [...this.dirty];
        this.dirty.clear();
        for (const r of regions) {
          const [d, rx, ry, rz] = r.split("|").map((v, i) => (i ? Number(v) : v));
          const m = this.dim(d);
          const parts = [];
          let cnt = 0;
          for (let ly = 0; ly < 8; ly++) for (let lz = 0; lz < 8; lz++) for (let lx = 0; lx < 8; lx++) {
            const s = m.get(secKey(rx * 8 + lx, ry * 8 + ly, rz * 8 + lz));
            if (!s) continue;
            let z = this.packed.get(s);
            if (!z) {
              const ver = this._secVer.get(s) || 0;
              // Copy the 8KB section before handing off to libuv deflate so live mutations can't corrupt it
              const copy = Buffer.from(new Uint8Array(s.buffer, s.byteOffset, 8192));
              z = await deflateRawAsync(copy, { level: 4 });
              if ((this._secVer.get(s) || 0) === ver) this.packed.set(s, z);
            }
            const h = Buffer.allocUnsafe(6);
            h.writeUInt16LE(lx | (lz << 3) | (ly << 6), 0);
            h.writeUInt32LE(z.length, 2);
            parts.push(h, z);
            cnt++;
          }
          const head = Buffer.allocUnsafe(6);
          MAGIC.copy(head);
          head.writeUInt16LE(cnt, 4);
          const ddir = path.join(this.dir, d);
          if (!this._madeDirs.has(ddir)) { await fs.promises.mkdir(ddir, { recursive: true }); this._madeDirs.add(ddir); }
          await writeAtomicAsync(path.join(ddir, `r.${rx}.${ry}.${rz}.bin`), Buffer.concat([head, ...parts]));
          total++;
        }
      } while (this._flushAgain || this.palDirty || this.dirty.size);
    } finally {
      this._flushing = false;
    }
    return total;
  }
}

function writeAtomic(file, data) {
  const tmp = file + ".tmp";
  fs.writeFileSync(tmp, data);
  fs.renameSync(tmp, file);
}
async function writeAtomicAsync(file, data) {
  const tmp = file + ".tmp";
  await fs.promises.writeFile(tmp, data);
  await fs.promises.rename(tmp, file);
}

module.exports = { World, secKey, writeAtomic, writeAtomicAsync };

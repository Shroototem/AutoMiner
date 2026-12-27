// Finds turtles on the player's own minimap. FTB Chunks saves its map once a minute while playing
// (<modpack>/local/ftbchunks): the top block of every column, its height, and when each chunk last changed.
// A turtle in the open air is such a top block. Only ever reads, and only files that were just saved.
"use strict";
const fsp = require("fs").promises;
const path = require("path");
const zlib = require("zlib");
const { promisify } = require("util");

const inflate = promisify(zlib.inflate), inflateRaw = promisify(zlib.inflateRaw); // (these work in the background)
const SIDE = 512; // blocks per region file
const EVERY = 2500; // ms between two looks at the folder

// One file out of a zip.
async function entry(b, want) {
  let e = b.length - 22;
  while (e >= 0 && b.readUInt32LE(e) !== 0x06054b50) e--;
  if (e < 0) throw new Error("not a whole zip (yet)");
  for (let p = b.readUInt32LE(e + 16), n = b.readUInt16LE(e + 10); n > 0; n--) {
    const len = b.readUInt16LE(p + 28);
    if (b.toString("utf8", p + 46, p + 46 + len) === want) {
      const o = b.readUInt32LE(p + 42), from = o + 30 + b.readUInt16LE(o + 26) + b.readUInt16LE(o + 28), raw = b.subarray(from, from + b.readUInt32LE(p + 20));
      return b.readUInt16LE(p + 10) ? inflateRaw(raw) : raw;
    }
    p += 46 + len + b.readUInt16LE(p + 30) + b.readUInt16LE(p + 32);
  }
  throw new Error("no " + want);
}
// An 8 bit RGB or RGBA image: { bpp, px }
async function unpng(b) {
  const type = b[25], bpp = type === 6 ? 4 : type === 2 ? 3 : 0;
  if (b.readUInt32BE(0) !== 0x89504e47 || b.readUInt32BE(16) !== SIDE || b.readUInt32BE(20) !== SIDE || b[24] !== 8 || !bpp || b[28]) throw new Error("unexpected png");
  const parts = [];
  for (let p = 8; p + 8 <= b.length;) {
    const n = b.readUInt32BE(p);
    if (b.toString("latin1", p + 4, p + 8) === "IDAT") parts.push(b.subarray(p + 8, p + 8 + n));
    p += n + 12;
  }
  const raw = await inflate(Buffer.concat(parts)), row = SIDE * bpp, px = Buffer.alloc(row * SIDE);
  for (let y = 0; y < SIDE; y++) {
    const f = raw[y * (row + 1)], s = y * (row + 1) + 1, o = y * row;
    for (let i = 0; i < row; i++) {
      const a = i >= bpp ? px[o + i - bpp] : 0, u = y ? px[o + i - row] : 0, c = y && i >= bpp ? px[o + i - row - bpp] : 0;
      let v = raw[s + i];
      if (f === 1) v += a;
      else if (f === 2) v += u;
      else if (f === 3) v += (a + u) >> 1;
      else if (f === 4) { const q = a + u - c, qa = Math.abs(q - a), qu = Math.abs(q - u), qc = Math.abs(q - c); v += qa <= qu && qa <= qc ? a : qu <= qc ? u : c; }
      px[o + i] = v;
    }
  }
  return { bpp, px };
}

class Minimap {
  constructor(modpack) {
    this.root = path.join(modpack, "local", "ftbchunks", "data");
    this.files = new Map(); // file -> { stamp, list }
    this.dir = null;
    this.from = Date.now() - 2000; // files from before this don't matter
    this.picked = this.looked = 0;
    this.busy = null;
  }
  // The turtles in chunks that changed after `since`: { x, y, z, at }
  async turtles(dim, since) {
    if (!this.busy && Date.now() - this.looked > EVERY) this.busy = this.read(dim).catch(() => {}).then(() => { this.busy = null; this.looked = Date.now(); });
    if (this.busy) await this.busy;
    return [...this.files.values()].flatMap((f) => f.list).filter((t) => t.at >= since - 1000);
  }
  // The folder of the server that's being played on: the one that was saved last.
  async pick(dim) {
    let at = 0, best = null;
    for (const id of await fsp.readdir(this.root)) {
      const d = path.join(this.root, id, "minecraft_" + dim);
      for (const s of (await this.stats(d).catch(() => []))) if (s.at > at) { at = s.at; best = d; }
    }
    if (best !== this.dir) { this.dir = best; this.files.clear(); }
    this.picked = Date.now();
  }
  async stats(dir) {
    const l = (await fsp.readdir(dir)).filter((f) => /^[0-9A-F]{5}-[0-9A-F]{5}\.zip$/i.test(f));
    return Promise.all(l.map(async (f) => { const s = await fsp.stat(path.join(dir, f)); return { f, at: s.mtimeMs, stamp: s.mtimeMs + ":" + s.size }; }));
  }
  async read(dim) {
    const since = this.from;
    if (!this.dir || Date.now() - this.picked > 120000) await this.pick(dim);
    if (!this.dir) return;
    let ids = null;
    for (const s of await this.stats(this.dir)) {
      const old = this.files.get(s.f);
      if (s.at < since || (old && old.stamp === s.stamp)) continue; // (nothing new in it)
      try {
        const file = path.join(this.dir, s.f), zip = await fsp.readFile(file), list = [];
        const [rx, rz] = s.f.slice(0, 11).split("-").map((h) => (parseInt(h, 16) - 60000) * SIDE);
        const c = await entry(zip, "chunks.dat"), chunks = [];
        for (let p = 4; p + 11 <= c.length; p += 11) { const at = Number(c.readBigInt64BE(p + 3)); if (at >= since) chunks.push([c[p + 1] * 16, c[p + 2] * 16, at]); }
        if (chunks.length) {
          if (!ids) { // the colours that mean "turtle"
            ids = new Set();
            for (const m of (await fsp.readFile(path.join(this.dir, "..", "block_map.txt"), "utf8")).matchAll(/^#([0-9A-F]{6}) computercraft:turtle_/gim)) ids.add(parseInt(m[1], 16));
          }
          const b = await unpng(await entry(zip, "blocks.png"));
          let d = null;
          for (const [cx, cz, at] of chunks) for (let z = cz; z < cz + 16; z++) for (let x = cx; x < cx + 16; x++) { // only the chunks that changed
            const i = z * SIDE + x, o = i * b.bpp;
            if (!ids.has(b.px[o] << 16 | b.px[o + 1] << 8 | b.px[o + 2])) continue;
            d = d || await unpng(await entry(zip, "data.png"));
            list.push({ x: rx + x, y: (d.px[i * 4 + 3] << 8 | d.px[i * 4]) << 16 >> 16, z: rz + z, at });
          }
        }
        const now = await fsp.stat(file);
        if (now.mtimeMs + ":" + now.size === s.stamp) this.files.set(s.f, { stamp: s.stamp, list }); // (else it was being written: next time)
      } catch {} // (half written: next time)
    }
  }
}

module.exports = { Minimap };

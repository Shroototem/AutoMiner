// Block/item assets straight out of the Minecraft and mod jars (zero dependencies):
// textures, block model info (per-face textures, tints, plants, chests) and model elements.
"use strict";
const fs = require("fs");
const path = require("path");
const zlib = require("zlib");

module.exports = function createAssets(instance, vanilla, loader) {
  // ------------------------------------------------------------------ minimal zip reader
  function openZip(file) {
    const fd = fs.openSync(file, "r");
    try {
      const size = fs.fstatSync(fd).size;
      const tlen = Math.min(size, 65557);
      const tail = Buffer.alloc(tlen);
      fs.readSync(fd, tail, 0, tlen, size - tlen);
      let e = -1;
      for (let i = tlen - 22; i >= 0; i--) if (tail.readUInt32LE(i) === 0x06054b50) { e = i; break; }
      if (e < 0) throw new Error("not a zip");
      const cdSize = tail.readUInt32LE(e + 12), cdOff = tail.readUInt32LE(e + 16);
      const cd = Buffer.alloc(cdSize);
      fs.readSync(fd, cd, 0, cdSize, cdOff);
      const entries = new Map();
      for (let p = 0; p + 46 <= cd.length && cd.readUInt32LE(p) === 0x02014b50;) {
        const nlen = cd.readUInt16LE(p + 28), elen = cd.readUInt16LE(p + 30), clen = cd.readUInt16LE(p + 32);
        entries.set(cd.toString("utf8", p + 46, p + 46 + nlen), {
          method: cd.readUInt16LE(p + 10), csize: cd.readUInt32LE(p + 20), lho: cd.readUInt32LE(p + 42) });
        p += 46 + nlen + elen + clen;
      }
      return entries;
    } finally { fs.closeSync(fd); }
  }

  function readZipEntry(file, e) {
    const fd = fs.openSync(file, "r");
    try {
      const lh = Buffer.alloc(30);
      fs.readSync(fd, lh, 0, 30, e.lho);
      const data = Buffer.alloc(e.csize);
      fs.readSync(fd, data, 0, e.csize, e.lho + 30 + lh.readUInt16LE(26) + lh.readUInt16LE(28));
      return e.method === 0 ? data : zlib.inflateRawSync(data);
    } finally { fs.closeSync(fd); }
  }

  // ------------------------------------------------------------------ block assets
  const ASSETS = new Map(); // "assets/ns/..." -> { jar, entry }
  // What the block and item catalogue (lib/catalog.js) is built from.
  const index = { blocks: new Set(), items: new Set(), langs: [], tags: new Map(), metas: [], read: (f) => (f.file ? fs.readFileSync(f.file) : readZipEntry(f.jar, f.e)) };
  const oldItems = new Set(); // item models: how packs before 1.21.4 list their items
  function indexExtra(name, f) {
    let m;
    if ((m = /^assets\/([^/]+)\/blockstates\/(.+)\.json$/.exec(name))) index.blocks.add(`${m[1]}:${m[2]}`);
    else if ((m = /^assets\/([^/]+)\/items\/(.+)\.json$/.exec(name))) index.items.add(`${m[1]}:${m[2]}`);
    else if ((m = /^assets\/([^/]+)\/models\/item\/([^/]+)\.json$/.exec(name))) oldItems.add(`${m[1]}:${m[2]}`);
    else if (/^assets\/[^/]+\/lang\/en_us\.json$/.test(name)) index.langs.push(f);
    else if ((m = /^data\/([^/]+)\/tags\/blocks?\/(.+)\.json$/.exec(name))) {
      const id = `${m[1]}:${m[2]}`;
      if (!index.tags.has(id)) index.tags.set(id, []);
      index.tags.get(id).push(f);
    } else if (/^(META-INF\/(neoforge\.)?mods\.toml|fabric\.mod\.json)$/.test(name)) index.metas.push({ ...f, name });
  }
  (function indexAssets() {
    const modDir = path.join(instance, "mods");
    let jars = [];
    try { jars = fs.readdirSync(modDir).filter((f) => /\.(jar|zip)$/.test(f)).sort().map((f) => path.join(modDir, f)); } catch {}
    if (fs.existsSync(vanilla)) jars.push(vanilla); // last: vanilla wins for minecraft:
    else console.warn("WARNING: vanilla jar not found:", vanilla);
    for (const jar of jars) {
      try {
        for (const [name, e] of openZip(jar)) {
          indexExtra(name, { jar, e });
          if (name.startsWith("assets/") && (/\/(textures\/(block|item)|models\/(block|item)|blockstates)\//.test(name) ||
              /\/textures\/.*chest.*\.png$/.test(name))) { // chest sheets live outside textures/block
            ASSETS.set(name, { jar, e });
          }
        }
      } catch { /* skip broken archives */ }
    }
    // the modpack's own images and models (KubeJS) replace the mods' ones
    const kube = path.join(instance, "kubejs");
    let loose = [];
    for (const top of ["assets", "data"]) {
      try { for (const f of fs.readdirSync(path.join(kube, top), { recursive: true })) loose.push(top + "/" + f.split(path.sep).join("/")); } catch {}
    }
    for (const name of loose) {
      indexExtra(name, { file: path.join(kube, name) });
      if (/\/(textures\/(block|item)|models\/(block|item)|blockstates)\/.*\.(png|json)$/.test(name)) ASSETS.set(name, { file: path.join(kube, name) });
    }
    if (loader) { // the mod loader's own jar holds the shared block groups (#c:ores ...)
      try { for (const [name, e] of openZip(loader)) if (name.startsWith("data/")) indexExtra(name, { jar: loader, e }); } catch {}
    }
    if (!index.items.size) index.items = oldItems;
    console.log(`indexed ${ASSETS.size} block assets from ${jars.length} jars`);
  })();

  function asset(p) {
    const a = ASSETS.get(p);
    if (!a) return null;
    try { return a.file ? fs.readFileSync(a.file) : readZipEntry(a.jar, a.e); } catch { return null; }
  }
  function assetJson(p) {
    const b = asset(p);
    if (!b) return null;
    try { return JSON.parse(b.toString("utf8")); } catch { return null; }
  }
  // A model file. Newer Minecraft versions may write a texture as { sprite: "id", ... }.
  function modelJson(ns, p) {
    const m = assetJson(`assets/${ns}/models/${p}.json`);
    for (const [k, t] of Object.entries((m && m.textures) || {})) if (t && typeof t === "object") m.textures[k] = t.sprite;
    return m;
  }
  const splitId = (id) => (id.includes(":") ? id.split(/:(.*)/s).slice(0, 2) : ["minecraft", id]);

  function modelTextures(modelId, depth = 0) {
    if (!modelId || depth > 12) return {};
    const [ns, p] = splitId(modelId);
    const m = modelJson(ns, p);
    if (!m) return {};
    return Object.assign(m.parent ? modelTextures(m.parent, depth + 1) : {}, m.textures || {});
  }

  function texturePng(block) {
    const [ns, name] = splitId(block);
    let model = null;
    const bs = assetJson(`assets/${ns}/blockstates/${name}.json`);
    if (bs && bs.variants) {
      const v = Object.values(bs.variants)[0];
      model = v && (Array.isArray(v) ? v[0] : v).model;
    } else if (bs && bs.multipart && bs.multipart[0]) {
      const a = bs.multipart[0].apply;
      model = a && (Array.isArray(a) ? a[0] : a).model;
    }
    const tex = modelTextures(model || `${ns}:block/${name}`);
    const order = ["all", "side", "texture", "end", "top", "particle", "cross"];
    const cand = order.filter((k) => k in tex).map((k) => tex[k]).concat(Object.values(tex));
    for (let t of cand) {
      for (let i = 0; i < 8 && typeof t === "string" && t.startsWith("#"); i++) t = tex[t.slice(1)];
      if (typeof t === "string" && !t.startsWith("#")) {
        const [tns, tp] = splitId(t);
        const png = asset(`assets/${tns}/textures/${tp}.png`);
        if (png) return png;
      }
    }
    const direct = asset(`assets/${ns}/textures/block/${name}.png`);
    if (direct) return direct;
    // items (inventory icons): item model layer0, then textures/item/<name>.png
    const itex = modelTextures(`${ns}:item/${name}`);
    for (const t of [itex.layer0, itex.all, itex.particle]) {
      if (typeof t === "string" && !t.startsWith("#")) {
        const [tns, tp] = splitId(t);
        const png = asset(`assets/${tns}/textures/${tp}.png`);
        if (png) return png;
      }
    }
    return asset(`assets/${ns}/textures/item/${name}.png`) ||
      (/chest$/.test(name) ? asset("assets/minecraft/textures/block/oak_planks.png") : null); // chests drawn by mod code
  }

  // Block model as the game sees it: texture + tint per face, or a cross-shaped plant.
  //   { shape: "cube", faces: { up: { tex: "minecraft:block/grass_block_top", tint: true }, ... } }
  //   { shape: "cross", tex: "minecraft:block/grass", tint: true }
  const FACES = ["down", "up", "north", "south", "east", "west"];
  const blockInfoCache = new Map();
  function blockModelId(ns, name) {
    const bs = assetJson(`assets/${ns}/blockstates/${name}.json`);
    if (bs && bs.variants) {
      const v = Object.values(bs.variants)[0];
      const m = v && (Array.isArray(v) ? v[0] : v).model;
      if (m) return m;
    } else if (bs && bs.multipart && bs.multipart[0]) {
      const a = bs.multipart[0].apply;
      const m = a && (Array.isArray(a) ? a[0] : a).model;
      if (m) return m;
    }
    return `${ns}:block/${name}`;
  }
  function blockInfo(block) {
    if (blockInfoCache.has(block)) return blockInfoCache.get(block);
    const [ns, name] = splitId(block);
    const chain = []; // child -> root
    for (let id = blockModelId(ns, name), d = 0; id && d < 16; d++) {
      const [mns, mp] = splitId(id);
      const m = modelJson(mns, mp);
      if (!m) break;
      chain.push({ id: `${mns}:${mp}`, m });
      id = m.parent;
    }
    const tex = {};
    for (let i = chain.length - 1; i >= 0; i--) Object.assign(tex, chain[i].m.textures || {});
    const exists = (t) => { const [a, b] = splitId(t); return ASSETS.has(`assets/${a}/textures/${b}.png`); };
    const resolve = (ref) => {
      let t = ref;
      for (let i = 0; i < 8 && typeof t === "string" && t.startsWith("#"); i++) t = tex[t.slice(1)];
      if (typeof t !== "string" || t.startsWith("#")) return null;
      const [a, b] = splitId(t);
      const id = `${a}:${b}`;
      return exists(id) ? id : null;
    };
    const ids = chain.map((c) => c.id);
    let info;
    // Chests are drawn by the game from a 64x64 sheet, not from block textures
    // (their block model only names oak planks for break particles).
    const CHEST_SHEETS = {
      "minecraft:chest": "minecraft:entity/chest/normal",
      "minecraft:trapped_chest": "minecraft:entity/chest/trapped",
      "minecraft:ender_chest": "minecraft:entity/chest/ender",
      "lootr:lootr_chest": "lootr:chest",
      "lootr:lootr_trapped_chest": "lootr:chest_trapped",
    };
    const noElements = !chain.some((c) => Array.isArray(c.m.elements) && c.m.elements.length);
    let sheet = CHEST_SHEETS[`${ns}:${name}`];
    if (!sheet && noElements && /chest$/.test(name)) {
      const base = name.replace(/_?chest$/, "") || "normal";
      sheet = [`${ns}:entity/chest/${base}`, `${ns}:entity/chest/${name}`, `${ns}:${name}`].find(exists);
      if (!sheet) { // mods like Iron Chests point the particle texture at their chest sheet
        const p = resolve("#particle");
        if (p && /chest/.test(p)) sheet = p;
        else if (!p) sheet = [`${ns}:entity/chest/oak`, "minecraft:entity/chest/normal"].find(exists); // chests drawn by mod code
      }
    }
    if (sheet && exists(sheet)) {
      info = { shape: "chest", sheet };
      blockInfoCache.set(block, info);
      return info;
    }
    const crossModel = ids.find((id) => /:block\/(tinted_cross|cross|crop|flower_pot_cross|tinted_flower_pot_cross)$/.test(id));
    if (crossModel) {
      info = {
        shape: "cross",
        tex: resolve("#cross") || resolve("#crop") || resolve("#plant") || resolve("#particle"),
        tint: /tinted/.test(crossModel),
      };
    } else {
      const withEl = chain.find((c) => Array.isArray(c.m.elements) && c.m.elements.length);
      const faces = {};
      // first element = the main cube; later ones (e.g. grass side overlay) only add tint layers
      const el = withEl ? withEl.m.elements[0] : null;
      const fallback = resolve("#all") || resolve("#side") || resolve("#texture") || resolve("#particle");
      for (const f of FACES) {
        const ef = el && el.faces && el.faces[f];
        let t = ef ? resolve(ef.texture) : null;
        if (!t) {
          const alias = f === "up" ? ["#up", "#top", "#end"] : f === "down" ? ["#down", "#bottom", "#end"] : [`#${f}`, f === "north" ? "#front" : "#side"];
          for (const a of alias) { t = resolve(a); if (t) break; }
        }
        faces[f] = { tex: t || fallback, tint: !!(ef && ef.tintindex !== undefined) };
      }
      info = { shape: "cube", faces };
      // modded chests (e.g. Iron Chests) map every face into one chest sheet
      const texs = new Set(FACES.map((f) => faces[f].tex));
      const only = [...texs][0];
      if (texs.size === 1 && only && /chest/.test(only) && /chest/.test(name)) info = { shape: "chest", sheet: only };
    }
    blockInfoCache.set(block, info);
    return info;
  }

  // A model's real shapes: [{ from, to, faces: { north: { tex, uv } ... } }] (Minecraft 0..16 units)
  function modelData(modelId) {
    const chain = [];
    for (let id = modelId, d = 0; id && d < 16; d++) {
      const [mns, mp] = splitId(id);
      const m = modelJson(mns, mp);
      if (!m) break;
      chain.push(m);
      id = m.parent;
    }
    const tex = {};
    for (let i = chain.length - 1; i >= 0; i--) Object.assign(tex, chain[i].textures || {});
    const resolve = (ref) => {
      let t = ref;
      for (let i = 0; i < 8 && typeof t === "string" && t.startsWith("#"); i++) t = tex[t.slice(1)];
      if (typeof t !== "string" || t.startsWith("#")) return null;
      const [a, b] = splitId(t);
      return ASSETS.has(`assets/${a}/textures/${b}.png`) ? `${a}:${b}` : null;
    };
    const owner = chain.find((m) => Array.isArray(m.elements) && m.elements.length);
    const defaultUv = (dir, [x1, y1, z1], [x2, y2, z2]) => ({
      up: [x1, z1, x2, z2], down: [x1, 16 - z2, x2, 16 - z1],
      north: [16 - x2, 16 - y2, 16 - x1, 16 - y1], south: [x1, 16 - y2, x2, 16 - y1],
      west: [z1, 16 - y2, z2, 16 - y1], east: [16 - z2, 16 - y2, 16 - z1, 16 - y1],
    })[dir];
    const elements = (owner ? owner.elements : []).map((el) => {
      const faces = {};
      for (const [dir, f] of Object.entries(el.faces || {})) {
        faces[dir] = { tex: resolve(f.texture), uv: f.uv || defaultUv(dir, el.from, el.to) };
      }
      return { from: el.from, to: el.to, faces };
    });
    return { elements };
  }

  const isFullCube = (block) => modelData(blockModelId(...splitId(block))).elements
    .some((e) => [0, 1, 2].every((i) => e.from[i] === 0 && e.to[i] === 16));

  return { asset, texturePng, blockInfo, modelData, isFullCube, index, size: () => ASSETS.size };
};

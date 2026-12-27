// Every block and item in the modpack, for the settings screen's pickers:
// names, mods, categories, block groups (tags) and how to draw each icon.
"use strict";
const zlib = require("zlib");

const pretty = (p) => { const s = p.split("/").pop().replace(/_/g, " "); return s[0] ? s[0].toUpperCase() + s.slice(1) : s; };
const split = (id) => { const i = id.indexOf(":"); return i < 0 ? ["minecraft", id] : [id.slice(0, i), id.slice(i + 1)]; };

module.exports = function createCatalog(assets) {
  const { blocks, items, langs, tags, metas, read } = assets.index;
  const text = (f) => { try { return read(f).toString("utf8").replace(/^\uFEFF/, ""); } catch { return ""; } };
  const json = (f) => { try { return JSON.parse(text(f)); } catch { return null; } };

  // ------------------------------------------------------------------ names
  const lang = new Map();
  for (const f of langs) for (const [k, v] of Object.entries(json(f) || {})) if (typeof v === "string") lang.set(k, v);
  const mods = { minecraft: "Minecraft" };
  for (const f of metas) {
    const t = text(f);
    if (f.name.endsWith(".json")) {
      try { const m = JSON.parse(t); if (m.id) mods[m.id] = m.name || m.id; } catch {}
    } else {
      for (const part of t.split(/^\s*\[\[mods\]\]/m).slice(1)) {
        const id = /^\s*modId\s*=\s*["']([^"']+)/m.exec(part), name = /^\s*displayName\s*=\s*["']([^"'\n]+)/m.exec(part);
        if (id && name && !name[1].includes("${")) mods[id[1]] = name[1];
      }
    }
  }
  const nameOf = (id, kinds) => {
    const key = id.replace(/[:/]/g, ".");
    for (const k of kinds) { const n = lang.get(`${k}.${key}`); if (n) return n.replace(/§./g, ""); }
    return null;
  };

  // ------------------------------------------------------------------ block groups (tags)
  const memo = new Map();
  function members(id, open = new Set()) {
    if (memo.has(id)) return memo.get(id);
    const out = new Set();
    if (open.has(id)) return out;
    open.add(id);
    for (const f of tags.get(id) || []) {
      const t = json(f);
      if (!t || !Array.isArray(t.values)) continue;
      if (t.replace) out.clear();
      for (const v of t.values) {
        const e = typeof v === "string" ? v : v && v.id;
        if (typeof e !== "string") continue;
        if (e.startsWith("#")) for (const b of members(split(e.slice(1)).join(":"), open)) out.add(b);
        else { const b = split(e).join(":"); if (blocks.has(b)) out.add(b); }
      }
    }
    open.delete(id);
    if (!open.size) memo.set(id, out); // (inner results can be cut short by a loop, so only outer ones are kept)
    return out;
  }

  // ------------------------------------------------------------------ categories
  const union = (...ids) => { const s = new Set(); for (const id of ids) for (const b of members(id)) s.add(b); return s; };
  const ORE = union("c:ores", "forge:ores");
  const SOIL = union("minecraft:dirt", "minecraft:sand", "c:sands", "c:gravels", "forge:sand", "forge:gravel", "minecraft:mud", "minecraft:terracotta");
  const STONE = union("minecraft:base_stone_overworld", "minecraft:base_stone_nether", "c:stones", "c:cobblestones", "c:end_stones", "c:netherracks",
    "c:sandstone/blocks", "forge:stone", "forge:cobblestone", "forge:sandstone", "forge:netherrack", "forge:end_stones");
  const PLANT = union("minecraft:logs", "minecraft:planks", "minecraft:leaves", "minecraft:flowers", "minecraft:saplings", "minecraft:crops");
  const category = (id) => {
    const p = split(id)[1];
    if (ORE.has(id) || /_ore$/.test(p) || id === "minecraft:ancient_debris") return "o";
    if (SOIL.has(id) || /^(gravel|clay|soul_sand|soul_soil|snow_block)$/.test(p)) return "d";
    if (STONE.has(id) || /(^|_)(stone|deepslate|cobblestone|sandstone|basalt|calcite|dripstone_block|obsidian)$/.test(p)) return "s";
    if (PLANT.has(id)) return "p";
    return "";
  };

  // { ns: [[path, name or 0 (= made from the path), category], ...] }
  function group(ids, kinds, cat) {
    const out = {};
    for (const id of [...ids].sort()) {
      const [ns, p] = split(id), n = nameOf(id, kinds);
      const e = [p, n && n !== pretty(p) ? n : 0];
      if (cat) { const c = cat(id); if (c) e.push(c); }
      (out[ns] = out[ns] || []).push(e);
    }
    return out;
  }
  const used = new Set([...blocks, ...items].map((id) => split(id)[0]));
  const body = zlib.gzipSync(JSON.stringify({
    mods: Object.fromEntries(Object.entries(mods).filter(([id]) => used.has(id))),
    blocks: group(blocks, ["block"], category),
    items: group(items, ["item", "block"]),
    tags: [...tags.keys()].map((id) => [id, members(id).size]).filter((t) => t[1] > 0),
  }));

  // How to draw an icon: { u, l, r } = the three visible sides of a cube ([texture, tinted]),
  // { c } = a chest sheet, {} = the flat image at /tex/<id>.
  const iconMemo = new Map();
  function icon(id) {
    if (iconMemo.has(id)) return iconMemo.get(id);
    let out = {};
    try {
      if (blocks.has(id)) {
        const info = assets.blockInfo(id);
        if (info.shape === "chest") out = { c: info.sheet };
        else if (info.shape === "cube" && assets.isFullCube(id)) {
          const f = (d) => [info.faces[d].tex, info.faces[d].tint ? 1 : 0];
          if (info.faces.up.tex && info.faces.north.tex && info.faces.east.tex) out = { u: f("up"), l: f("north"), r: f("east") };
        }
      }
    } catch {}
    iconMemo.set(id, out);
    return out;
  }

  lang.clear();
  return { body, members: (id) => [...members(id)], icon, blocks: blocks.size, items: items.size };
};

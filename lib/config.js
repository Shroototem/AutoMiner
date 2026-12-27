// Global config (config/global.jsonc) + per-turtle overrides (config/bots/<id>.json),
// with block matchers and derived mining levels. Reloads on file changes.
"use strict";
const fs = require("fs");
const path = require("path");

const PASS = 0, MINE = 1, FORBID = 2, RES = 3;

// "minecraft:stone" | "*_ore" | "#c:ores" | "!minecraft:stone" (never, even if something else matches)
// (resource entries may be { names, y })
function compile(list) {
  const exact = new Set(), globs = [], tags = [], except = new Set();
  const add = (e) => {
    if (typeof e !== "string") return;
    if (e.startsWith("!")) except.add(e.slice(1));
    else if (e.startsWith("#")) tags.push(e.slice(1));
    else if (e.includes("*")) globs.push(new RegExp("^" + e.replace(/[.+?^${}()|[\]\\]/g, "\\$&").replace(/\*/g, ".*") + "$"));
    else exact.add(e);
  };
  for (const e of list || []) {
    if (typeof e === "string") add(e);
    else if (e && typeof e === "object") for (const s of e.names || []) add(s);
  }
  return (name, tagList) => {
    if (except.has(name)) return false;
    if (exact.has(name)) return true;
    for (const g of globs) if (g.test(name)) return true;
    if (tagList && tags.length) for (const t of tags) if (tagList.includes(t)) return true;
    return false;
  };
}

// Settings that aren't in config/global.jsonc. Any of them can be added there (or to one turtle's file).
const DEFAULTS = {
  modpack: "", chest: null, fuelChest: null, tunnelY: null, reach: 32, whitelist: [], resources: [], keepItems: [],
  fuelItems: ["minecraft:coal", "minecraft:charcoal", "minecraft:coal_block", "minecraft:lava_bucket", "minecraft:blaze_rod"],
};
const ADVANCED = { // [value, what it does]
  dimension: ["overworld", "the map is kept per dimension"],
  axis: ["x", 'tunnels run east-west ("x") or north-south ("z")'],
  docks: [["up", "north", "south", "east", "west", "down"], "chest sides turtles unload from"],
  fuelDocks: [["up"], "fuel chest sides turtles refuel from"],
  minY: [-62, "never go through unknown blocks below this"],
  maxY: [320, "... or above this"],
  passable: [["minecraft:air", "minecraft:cave_air", "minecraft:water", "minecraft:lava", "minecraft:bubble_column"], "blocks turtles move straight through"],
  useMinedFuel: [true, "burn mined fuel when low instead of walking home"],
  lavaRefuel: [true, "refuel from lava turtles see or have seen nearby (needs a bucket on board)"],
  keepFuelStack: [true, "keep the biggest stack of fuel on board"],
  fuelTarget: [6000, "refuel up to this at home"],
  fuelReserve: [150, "extra fuel kept on top of the trip home"],
  minWorkFuel: [600, "don't start a job without this much to spare"],
  fuelPathFactor: [1.3, "trips home are assumed this much longer than straight"],
  autoStart: [true, "start mining as soon as a turtle connects"],
  mineOnTravel: [true, "grab ores seen while travelling"],
  scanWalls: [true, "also look at every wall while travelling"],
  maxVein: [128, "most blocks to follow per vein"],
  maxVeinDepth: [32, "furthest to follow a vein"],
  claimRadius: [16, "pick a free chest side once this close"],
  waitRadius: [6, "wait this close when the chest is busy"],
  yieldWait: [1.5, "seconds to wait for another turtle to move"],
  unknownCost: [2.2, "route planning: cost of an unknown block"],
  digCost: [2.2, "route planning: cost of digging"],
  turnCost: [1, "route planning: cost of a turn"],
  heuristicWeight: [1.3, "route planning: 1 = shortest route, higher = faster"],
  pathNodeLimit: [200000, "route planning: most steps to try"],
  logLevel: [2, "1 important, 2 normal, 3 every move"],
};
for (const [k, [v]] of Object.entries(ADVANCED)) DEFAULTS[k] = v;
// Settings of the old tunnel layout. A file that still has them is rewritten in the short form.
const RETIRED = ["branchSpacing", "branchLength", "branches", "levelStagger", "levels", "autoExpand", "expandStep", "maxBranches", "sideScan"];

// Every height that gets tunnels: all of tunnelY, plus any y given to a resource.
function deriveLevels(c) {
  const ys = new Set();
  const add = (a, b) => {
    if (!Number.isFinite(a) || !Number.isFinite(b)) return;
    const lo = Math.max(c.minY, Math.floor(Math.min(a, b))), hi = Math.min(c.maxY, Math.floor(Math.max(a, b)));
    for (let y = lo; y <= hi; y++) ys.add(y);
  };
  if (Array.isArray(c.tunnelY)) add(c.tunnelY[0], c.tunnelY[1]);
  for (const e of c.resources || []) {
    if (e && typeof e.y === "number") add(e.y, e.y);
    else if (e && Array.isArray(e.y)) add(e.y[0], e.y[1] ?? e.y[0]);
  }
  return [...ys].sort((a, b) => a - b);
}

// JSON with // and /* */ comments and trailing commas. Comments and commas are
// blanked out in place, so JSON.parse error positions still match the file.
function blankComments(text) {
  let out = "", i = 0, inStr = false;
  while (i < text.length) {
    const c = text[i], n = text[i + 1];
    if (inStr) {
      out += c;
      if (c === "\\") { out += n ?? ""; i += 2; continue; }
      if (c === '"') inStr = false;
      i++;
    } else if (c === '"') { inStr = true; out += c; i++; }
    else if (c === "/" && n === "/") { while (i < text.length && text[i] !== "\n") { out += " "; i++; } }
    else if (c === "/" && n === "*") {
      out += "  "; i += 2;
      while (i < text.length && !(text[i] === "*" && text[i + 1] === "/")) { out += text[i] === "\n" ? "\n" : " "; i++; }
      out += "  "; i += 2;
    } else { out += c; i++; }
  }
  return out;
}
function parseJsonc(text) {
  const out = blankComments(text).replace(/,(\s*[}\]])/g, " $1");
  try { return JSON.parse(out); }
  catch (e) {
    const pos = jsonErrorAt(out);
    const line = out.slice(0, pos).split("\n").length;
    const lineText = (text.split("\n")[line - 1] || "").trim();
    throw new Error(`line ${line}: syntax error near ${JSON.stringify(lineText.slice(0, 60))} (check for a missing comma, quote or bracket)`);
  }
}

// Offset of the first syntax error in strict JSON (for a useful line number).
function jsonErrorAt(s) {
  let i = 0;
  const ws = () => { while (/\s/.test(s[i] || "")) i++; };
  const fail = () => { throw i; };
  const value = () => {
    ws();
    const c = s[i];
    if (c === "{") {
      i++; ws();
      if (s[i] === "}") { i++; return; }
      for (;;) {
        ws(); if (s[i] !== '"') fail(); str(); ws(); if (s[i] !== ":") fail(); i++; value(); ws();
        if (s[i] === ",") { i++; continue; } if (s[i] === "}") { i++; return; } fail();
      }
    }
    if (c === "[") {
      i++; ws();
      if (s[i] === "]") { i++; return; }
      for (;;) { value(); ws(); if (s[i] === ",") { i++; continue; } if (s[i] === "]") { i++; return; } fail(); }
    }
    if (c === '"') return str();
    const m = /^(-?\d+(\.\d+)?([eE][-+]?\d+)?|true|false|null)/.exec(s.slice(i, i + 40));
    if (!m) fail();
    i += m[0].length;
  };
  const str = () => { i++; while (i < s.length && s[i] !== '"') { if (s[i] === "\\") i++; if (s[i] === "\n") fail(); i++; } if (s[i] !== '"') fail(); i++; };
  try { value(); ws(); if (i < s.length) fail(); } catch (p) { return typeof p === "number" ? p : 0; }
  return 0;
}

// ------------------------------------------------------------------ changing values in place
// Where each value sits in comment-blanked text: { start, end, key, kids, list }.
function scanValue(s, i) {
  const skip = (re) => { while (i < s.length && re.test(s[i])) i++; };
  skip(/\s/);
  const start = i;
  if (s[i] === "{" || s[i] === "[") {
    const obj = s[i] === "{", kids = [];
    for (i++; ;) {
      skip(/[\s,]/);
      if (i >= s.length) throw new Error("unexpected end of file");
      if (s[i] === (obj ? "}" : "]")) return { start, end: i + 1, kids, list: !obj };
      let key;
      if (obj) { const k = scanValue(s, i); key = JSON.parse(s.slice(k.start, k.end)); i = k.end; skip(/[\s:]/); }
      const v = scanValue(s, i);
      v.key = key; kids.push(v); i = v.end;
    }
  }
  if (s[i] === '"') { for (i++; i < s.length && s[i] !== '"'; i++) if (s[i] === "\\") i++; i++; }
  else while (i < s.length && !/[\s,\]}]/.test(s[i])) i++;
  return { start, end: i };
}
const one = (v) => (v && typeof v === "object" ? JSON.stringify(v, null, 1).replace(/\n\s*/g, " ").replace(/\[ /g, "[").replace(/ \]/g, "]") : JSON.stringify(v));
// List entries as lines: strings packed together, objects one per line.
function listLines(list) {
  const lines = [];
  let cur = "";
  for (const e of list) {
    const t = one(e) + ",";
    if (typeof e === "object" || cur.length + t.length > 96) { if (cur) lines.push(cur); cur = ""; }
    if (typeof e === "object") lines.push(t); else cur += (cur ? " " : "") + t;
  }
  if (cur) lines.push(cur);
  return lines.map((l) => `    ${l}\n`).join("");
}
function formatValue(v) {
  if (!Array.isArray(v)) return one(v);
  const short = one(v);
  return short.length <= 80 ? short : `[\n${listLines(v)}  ]`;
}
// Adds and removes list entries without touching the comments between them.
function editList(text, node, oldList, newList) {
  const clean = blankComments(text), edits = [];
  const left = newList.map((v) => JSON.stringify(v));
  const gone = [];
  oldList.forEach((v, i) => { const at = left.indexOf(JSON.stringify(v)); if (at >= 0) left.splice(at, 1); else gone.push(i); });
  const added = left.map((t) => JSON.parse(t));
  for (const i of gone) {
    const k = node.kids[i];
    const swap = typeof oldList[i] === "object" ? added.findIndex((a) => typeof a === "object") : -1; // a changed entry keeps its place
    if (swap >= 0) { edits.push([k.start, k.end, one(added.splice(swap, 1)[0])]); continue; }
    let a = k.start, b = k.end;
    const comma = /^\s*,/.exec(clean.slice(b));
    if (comma) b += comma[0].length;
    while (text[b] === " ") b++;
    const lineStart = text.lastIndexOf("\n", a - 1) + 1;
    if (text[b] === "\n" && !text.slice(lineStart, a).trim()) { a = lineStart; b++; }
    edits.push([a, b, ""]);
  }
  if (added.length) {
    const last = node.kids[node.kids.length - 1];
    if (last && !gone.includes(node.kids.length - 1) && !/^\s*,/.test(clean.slice(last.end))) edits.push([last.end, last.end, ","]);
    const close = node.end - 1, line = text.lastIndexOf("\n", close - 1) + 1;
    if (!text.slice(line, close).trim()) edits.push([line, line, listLines(added)]);
    else edits.push([close, close, `\n${listLines(added)}  `]);
  }
  edits.sort((x, y) => y[0] - x[0] || y[1] - x[1]);
  for (const [a, b, t] of edits) text = text.slice(0, a) + t + text.slice(b);
  return text;
}
// The settings text with one top-level value changed and everything else, comments included, kept.
function setValue(text, key, value) {
  const root = scanValue(blankComments(text), 0);
  const node = root.kids.find((k) => k.key === key);
  if (!node) {
    const clean = blankComments(text), last = root.kids[root.kids.length - 1], close = root.end - 1;
    text = text.slice(0, close).replace(/\s*$/, "\n") + `  ${JSON.stringify(key)}: ${formatValue(value)},\n` + text.slice(close);
    if (last && !/^\s*,/.test(clean.slice(last.end))) text = text.slice(0, last.end) + "," + text.slice(last.end);
    return text;
  }
  const plain = text.slice(0, node.start) + formatValue(value) + text.slice(node.end);
  const inner = text.slice(node.start, node.end);
  if (!Array.isArray(value) || !node.list || blankComments(inner) === inner) return plain;
  const same = (a, b) => JSON.stringify(a.map((x) => JSON.stringify(x)).sort()) === JSON.stringify(b.map((x) => JSON.stringify(x)).sort());
  try {
    const edited = editList(text, node, parseJsonc(text)[key], value);
    if (same(parseJsonc(edited)[key], value)) return edited;
  } catch {}
  return plain;
}

// A short settings file with the same settings: the usual ones, then whatever differs from the defaults.
function shortFile(c) {
  const v = (k) => `  ${JSON.stringify(k)}: ${formatValue(c[k] ?? DEFAULTS[k])},\n`;
  const usual = ["modpack", "chest", "fuelChest", "tunnelY", "reach", "whitelist", "resources", "keepItems", "fuelItems"];
  const extra = Object.keys(c).filter((k) => !usual.includes(k) && !RETIRED.includes(k) && JSON.stringify(c[k]) !== JSON.stringify(DEFAULTS[k]));
  return `// AutoMiner settings, shared by every turtle. The easy way to change them is the
// Config tab in the web viewer. Changes are picked up automatically.
//
// Block lists accept:  exact ids  "minecraft:stone"
//                      globs      "*_ore", "minecraft:infested_*"
//                      tags       "#c:ores", "#minecraft:base_stone_overworld"
//                      exceptions "!minecraft:tuff"
{
  // Your modpack's folder (the one with "mods" in it). Restart after changing it.
${v("modpack")}
  // The chest every turtle unloads into, and an optional one to take fuel from (or null).
${v("chest")}${v("fuelChest")}
  // Where to mine: lowest and highest y, and how far out from the chest in every direction.
${v("tunnelY")}${v("reach")}
  // Blocks turtles may dig through. Anything not listed here or in "resources" is never broken.
${v("whitelist")}
  // Blocks to hunt for: mined when seen, and the whole vein followed.
${v("resources")}
  // Extra items to bring home. What the hunted blocks drop is always kept.
${v("keepItems")}
  // Items turtles may burn.
${v("fuelItems")}${extra.length ? "\n  // Changed from the defaults below.\n" + extra.map(v).join("") : ""}
  // Everything else has a sensible default. To change one, add it here without the //.
${Object.entries(ADVANCED).filter(([k]) => !extra.includes(k)).map(([k, [d, what]]) => `  // ${JSON.stringify(k)}: ${JSON.stringify(d)},  // ${what}\n`).join("")}}
`;
}

// Problems with a global settings file, or null when it's usable.
function checkGlobal(text) {
  let c;
  try { c = parseJsonc(text); } catch (e) { return e.message; }
  if (!c || typeof c !== "object" || Array.isArray(c)) return "the file must be one { ... } object";
  const ch = c.chest;
  if (!ch || ![ch.x, ch.y, ch.z].every(Number.isFinite)) return 'chest must be { "x": .., "y": .., "z": .. } with numbers';
  for (const k of ["resources", "whitelist", "passable", "docks", "fuelItems", "keepItems"]) {
    if (c[k] !== undefined && !Array.isArray(c[k])) return `${k} must be a list [ ... ]`;
  }
  if (c.tunnelY != null && !(Array.isArray(c.tunnelY) && c.tunnelY.length === 2 && c.tunnelY.every(Number.isFinite))) return "tunnelY must be [lowest, highest] or null";
  if (c.reach !== undefined && !(Number.isFinite(c.reach) && c.reach >= 1)) return "reach must be a number of blocks";
  if (c.modpack !== undefined && typeof c.modpack !== "string") return 'modpack must be a folder path in "quotes"';
  return null;
}

class Config {
  constructor(dir) {
    this.dir = dir;
    this.botDir = path.join(dir, "bots");
    fs.mkdirSync(this.botDir, { recursive: true });
    this.version = 0;
    this.cache = new Map();
    this.listeners = [];
    this.errors = {};
    this.shorten();
    this.reload();
    let t = null;
    const kick = () => { clearTimeout(t); t = setTimeout(() => { this.reload(); for (const fn of this.listeners) fn(); }, 150); };
    try { fs.watch(dir, kick); fs.watch(this.botDir, kick); } catch {}
  }
  // Files from before the "two up, one over" tunnels: rewritten once, with the original kept next to it.
  shorten() {
    const file = path.join(this.dir, "global.jsonc");
    try {
      const text = fs.readFileSync(file, "utf8");
      const c = parseJsonc(text);
      if (checkGlobal(text) || !RETIRED.some((k) => k in c)) return;
      if (c.reach === undefined && Number.isFinite(c.branchLength) && c.branchLength >= 1) c.reach = c.branchLength;
      const short = shortFile(c);
      if (checkGlobal(short)) return;
      fs.writeFileSync(path.join(this.dir, "global.old.jsonc"), text);
      fs.writeFileSync(file, short);
      console.log("config/global.jsonc is now shorter; the old one is kept as config/global.old.jsonc");
    } catch (e) { console.log(`couldn't shorten config/global.jsonc: ${e.message}`); }
  }
  reload() {
    const file = path.join(this.dir, "global.jsonc");
    try {
      const text = fs.readFileSync(file, "utf8");
      const err = checkGlobal(text);
      if (err) throw new Error(err);
      this.globalCfg = { ...DEFAULTS, ...parseJsonc(text) };
      delete this.errors.global;
    } catch (e) {
      this.errors.global = String(e.message || e);
      console.error("config/global.jsonc:", this.errors.global);
      if (!this.globalCfg) this.globalCfg = { ...DEFAULTS };
    }
    this.bots = {};
    for (const f of fs.readdirSync(this.botDir)) {
      const m = f.match(/^(\d+)\.json$/);
      if (!m) continue;
      try { this.bots[m[1]] = JSON.parse(fs.readFileSync(path.join(this.botDir, f), "utf8")); delete this.errors[m[1]]; }
      catch (e) { this.errors[m[1]] = String(e.message || e); }
    }
    this.version++;
    this.cache.clear();
  }
  onChange(fn) { this.listeners.push(fn); }
  overrides(id) { return this.bots[String(id)] || {}; }
  globalText() { return fs.readFileSync(path.join(this.dir, "global.jsonc"), "utf8"); }
  saveGlobalText(text) { // returns an error message, or null when saved
    const err = checkGlobal(text);
    if (err) return err;
    const file = path.join(this.dir, "global.jsonc");
    fs.copyFileSync(file, file + ".bak");
    fs.writeFileSync(file, text);
    this.reload();
    for (const fn of this.listeners) fn();
    return null;
  }
  setGlobal(changes) { // { setting: value }; returns an error message, or null when saved
    let text = this.globalText();
    const now = parseJsonc(text);
    const type = (v) => (Array.isArray(v) ? "list" : v === null ? "object" : typeof v);
    for (const [k, v] of Object.entries(changes)) {
      if (!/^[A-Za-z]+$/.test(k) || v === undefined) return `bad setting ${k}`;
      if (now[k] != null && v !== null && type(now[k]) !== type(v)) return `${k} must be a ${type(now[k])}`;
      text = setValue(text, k, v);
    }
    return this.saveGlobalText(text);
  }
  saveOverrides(id, obj) {
    const file = path.join(this.botDir, `${id}.json`);
    fs.writeFileSync(file, JSON.stringify(obj, null, 2) + "\n");
    this.reload();
    for (const fn of this.listeners) fn();
  }
  // Effective settings for one turtle (cached until a file changes).
  forBot(id) {
    const key = String(id);
    if (this.cache.has(key)) return this.cache.get(key);
    const c = Object.assign({}, this.globalCfg, this.overrides(key));
    c.levels = deriveLevels(c);
    c.match = {
      white: compile(c.whitelist), resource: compile(c.resources), passable: compile(c.passable),
      keep: compile(c.keepItems), fuel: compile(c.fuelItems),
    };
    c.version = this.version;
    c.ownResources = !!this.overrides(key).resources || !!this.overrides(key).tunnelY;
    const clsCache = [];
    c.classify = (pid, palette) => { // palette entry -> PASS/MINE/FORBID/RES
      let v = clsCache[pid];
      if (v !== undefined) return v;
      const p = palette[pid];
      if (!p) return (clsCache[pid] = FORBID);
      const { name, tags } = p;
      if (name === "minecraft:air" || c.match.passable(name, tags)) v = PASS;
      else if (c.match.resource(name, tags)) v = RES;
      else if (c.match.white(name, tags)) v = MINE;
      else v = FORBID;
      return (clsCache[pid] = v);
    };
    c.isJunk = (name) => !(c.match.keep(name) || c.match.fuel(name) || name === "minecraft:bucket" || name === "minecraft:lava_bucket");
    this.cache.set(key, c);
    return c;
  }
}

module.exports = { Config, compile, parseJsonc, setValue, checkGlobal, PASS, MINE, FORBID, RES };

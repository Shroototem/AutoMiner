// The settings screen (Config tab): searchable block and item pickers in the style of the
// creative menu, forms for everything else, and the raw files under "Edit as text".
// Global settings are config/global.jsonc; one turtle's own settings are config/bots/<id>.json.

import { names, parseList } from "/ui/match.js";

const h = (tag, props = {}, ...kids) => {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(props || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k === "text") el.textContent = v;
    else if (k.startsWith("on")) el.addEventListener(k.slice(2), v);
    else if (k === "value" || k === "checked") el[k] = v;
    else el.setAttribute(k, v === true ? "" : v);
  }
  el.append(...kids.flat().filter((x) => x !== null && x !== undefined && x !== false));
  return el;
};
const svg = (name) => { const s = h("span", { class: "ci" }); s.innerHTML = `<svg class="i"><use href="#i-${name}"/></svg>`; return s.firstChild; };
const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const nice = (p) => { const s = p.split("/").pop().replace(/_/g, " "); return s ? s[0].toUpperCase() + s.slice(1) : p; };
const modOf = (id) => id.split(":")[0];
const num = (n) => n.toLocaleString();
const post = async (url, body) => (await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) })).json();

// ---------------------------------------------------------------- what's on the screen
const PICKERS = [
  { id: "whitelist", icon: "pick", title: "Whitelist", kind: "block", on: "Turtles may dig this", off: "Turtles won't dig this",
    desc: "The only blocks turtles may dig through. Anything you don't pick here or under Ores to hunt is never broken." },
  { id: "resources", icon: "gem", title: "Ores to hunt", kind: "block", on: "Turtles hunt for this", off: "Turtles ignore this", tab: "o",
    desc: "When a turtle sees one of these, it mines it and follows the whole vein." },
  { id: "keepItems", icon: "home", title: "Items to keep", kind: "item", on: "Always brought home", off: "Not on this list",
    desc: "Extra items to bring home. Drops from hunted ores are always kept, and other junk is thrown away." },
  { id: "fuelItems", icon: "flame", title: "Fuel", kind: "item", on: "Burned as fuel", off: "Not used as fuel",
    desc: "Items turtles may burn. Only pick things that burn in a furnace." },
];
const FORMS = [
  { id: "home", icon: "home", title: "Home", fields: [
    { key: "name", label: "Turtle name", type: "text", bot: true, help: "Shown in the viewer and the log." },
    { key: "chest", label: "Drop-off chest", type: "xyz", help: "Where every turtle unloads. Press F3 in game while looking at the chest." },
    { key: "fuelChest", label: "Fuel chest or lava tank", type: "xyz", optional: true, help: "Optional. Turtles take fuel from here when they're low. From a tank of lava they fill up with their bucket, from any side of it that's open." },
    { key: "storeJunk", label: "Store throwaway items", type: "bool", help: "Unload leftover stone and other throwaway items into the drop-off chest when going home instead of dropping them on the ground. Turtles still drop them if they run out of space while mining." },
  ] },
  { id: "area", icon: "layers", title: "Mining area", fields: [
    { key: "tunnelY", label: "Heights to mine", type: "range", help: "The lowest and highest Y. Tunnels are placed so every block in between gets looked at." },
    { key: "reach", label: "How far out", type: "num", min: 16, step: 16, unit: "blocks", help: "Distance from the chest in every direction. Raise it later to keep going where they left off." },
  ] },
  { id: "pack", icon: "cube", title: "Modpack", global: true, fields: [
    { key: "modpack", label: "Modpack folder", type: "path", help: "The folder with \"mods\" in it. Block images and names come from here. Restart AutoMiner after changing it." },
  ] },
];
const TABS = {
  block: [["all", "All"], ["on", "Selected"], ["seen", "Found by turtles"], ["o", "Ores"], ["s", "Stone"], ["d", "Dirt and sand"], ["p", "Wood and plants"]],
  item: [["all", "All"], ["on", "Selected"]],
};

export function initConfig({ pane, toast, turtle, palette }) {
  // ---------------------------------------------------------------- settings and unsaved changes
  const GONE = Symbol("use the global value");
  let mode = "global", asText = false, section = "whitelist";
  let botId = null, botName = "", saved = { global: {}, overrides: {} }, errors = {};
  const draft = new Map(), invalid = new Map();
  let textDirty = false, loaded = false, saving = false;

  const isDirty = () => draft.size > 0 || invalid.size > 0 || textDirty;
  const own = (key) => (draft.has(key) ? draft.get(key) !== GONE : key in saved.overrides); // set for this turtle only
  function get(key) {
    if (draft.has(key)) return draft.get(key) === GONE ? saved.global[key] : draft.get(key);
    return mode === "bot" && key in saved.overrides ? saved.overrides[key] : saved.global[key];
  }
  function set(key, v) {
    const before = mode === "bot" ? saved.overrides[key] : saved.global[key];
    if (v === GONE ? !(key in saved.overrides) : eq(v, before)) draft.delete(key); else draft.set(key, v);
    renderBar(); renderNav();
  }

  async function load(force) {
    if (saving || (isDirty() && !force)) return;
    const s = turtle();
    try {
      const r = await (await fetch(`/api/config${s ? `?id=${s.id}` : ""}`)).json();
      if (isDirty() && !force) return;
      const same = loaded && !force && botId === (s ? s.id : null) && eq(saved, { global: r.global, overrides: r.overrides || {} });
      botId = s ? s.id : null; botName = s ? `#${s.id} ${s.name}` : "";
      saved = { global: r.global, overrides: r.overrides || {} };
      errors = r.errors || {};
      draft.clear(); invalid.clear(); textDirty = false;
      if (same && !asText) return renderBar();
      loaded = true;
      render();
    } catch (e) { pane.replaceChildren(h("div", { class: "cnote", text: "Couldn't load the settings. Is AutoMiner running?" })); loaded = false; }
  }

  async function save() {
    if (saving || !isDirty()) return;
    if (invalid.size) return toast([...invalid.values()][0], "err");
    saving = true;
    let r;
    try {
      if (asText) {
        if (mode === "global") r = await post("/api/config/raw", { text: textEl.value });
        else r = await post("/api/config", { id: botId, overrides: JSON.parse(textEl.value || "{}") });
      } else {
        if (mode === "global") r = await post("/api/config/set", { changes: Object.fromEntries(draft) });
        else {
          const o = { ...saved.overrides };
          for (const [k, v] of draft) if (v === GONE) delete o[k]; else o[k] = v;
          r = await post("/api/config", { id: botId, overrides: o });
        }
      }
    } catch (e) { r = { ok: false, error: e instanceof SyntaxError ? `That isn't valid JSON: ${e.message}` : "Couldn't save. Is AutoMiner running?" }; }
    saving = false;
    if (!r.ok) return toast(r.error || "Couldn't save.", "err");
    toast(draft.has("modpack") ? "Saved. Restart AutoMiner to load the new modpack." : "Saved. Turtles use it from their next job.", "ok");
    const keep = body && body.querySelector(".cgrid") ? body.querySelector(".cgrid").scrollTop : 0;
    await load(true);
    if (keep && grid) grid.box.scrollTop = keep;
  }

  // ---------------------------------------------------------------- blocks and items
  let cat = null, catLoad = null;
  const groups = new Map(); // block group -> Set of block ids
  function loadCatalog() {
    return catLoad || (catLoad = fetch("/api/catalog").then((r) => r.json()).then((c) => {
      const flat = (g) => {
        const out = [];
        for (const [ns, list] of Object.entries(g)) for (const [p, name, k] of list) out.push(entry(`${ns}:${p}`, name || nice(p), c.mods[ns] || nice(ns), k || ""));
        return out.sort((a, b) => (modOf(b.id) === "minecraft") - (modOf(a.id) === "minecraft") || a.mod.localeCompare(b.mod) || a.name.localeCompare(b.name));
      };
      cat = { block: flat(c.blocks), item: flat(c.items), tags: c.tags, by: { block: new Map(), item: new Map() } };
      for (const k of ["block", "item"]) for (const e of cat[k]) cat.by[k].set(e.id, e);
    }).catch((e) => { catLoad = null; throw e; }));
  }
  const entry = (id, name, mod, k) => ({ id, name, mod, k, find: `${name} ${id}`.toLowerCase() });
  const info = (kind, id) => (cat && cat.by[kind].get(id)) || { ...entry(id, nice(id.split(":")[1] || id), nice(modOf(id)), ""), missing: true };

  async function loadGroups(ids) {
    const need = ids.filter((id) => !groups.has(id));
    if (!need.length) return false;
    const r = await (await fetch(`/api/groups?ids=${need.join(",")}`)).json();
    for (const id of need) groups.set(id, new Set(r[id] || []));
    // what the turtles were told in game wins over what the jars say
    for (const p of palette()) if (p) for (const t of p.tags || []) if (need.includes(t)) groups.get(t).add(p.name);
    sizes.clear();
    return true;
  }

  // ---------------------------------------------------------------- matching a list
  const NONE = new Set(), sizes = new Map(); // (sizes: how many blocks a group has, "block #c:ores" -> number)
  function rules(list) {
    const { exact, except, wide } = parseList(list);
    for (const w of wide) w.test = w.re ? (id) => w.re.test(id) : (id) => (groups.get(w.group) || NONE).has(id);
    const memo = new Map();
    // "on" = picked itself, { src } = part of a group, "except" = switched off inside a group, "" = no
    const state = (id) => {
      let v = memo.get(id);
      if (v === undefined) { v = except.has(id) ? "except" : exact.has(id) ? "on" : wide.find((w) => w.test(id)) || ""; memo.set(id, v); }
      return v;
    };
    return { exact, except, wide, state, has: (id) => { const s = state(id); return s !== "" && s !== "except"; } };
  }
  function ruleName(src) {
    if (src.startsWith("#")) return nice(src.split(":").pop().replace(/\//g, " "));
    const p = src.includes(":") ? src.split(":")[1] : src, word = p.replace(/\*/g, " ").replace(/_/g, " ").trim();
    if (!word) return src.includes(":") ? `Everything from ${nice(modOf(src))}` : "Everything";
    return p.startsWith("*") && p.endsWith("*") ? `Contains "${word}"` : p.startsWith("*") ? `Ends in "${word}"` : p.endsWith("*") ? `Starts with "${word}"` : src;
  }

  // ---------------------------------------------------------------- icons
  const specs = new Map(), images = new Map();
  let wanted = new Map(), wantTimer = null;
  const image = (url) => {
    if (!images.has(url)) images.set(url, new Promise((ok) => { const i = new Image(); i.onload = () => ok(i); i.onerror = () => ok(null); i.src = url; }));
    return images.get(url);
  };
  const texid = (t) => image(`/texid/${t.replace(":", "/")}`);
  function flushIcons() {
    wantTimer = null;
    const all = [...wanted]; wanted = new Map();
    const live = all.filter(([, list]) => list.some((c) => c.isConnected));
    for (let i = 0; i < live.length; i += 120) {
      const part = live.slice(i, i + 120);
      fetch(`/api/icons?ids=${part.map(([id]) => id).join(",")}`).then((r) => r.json()).then((r) => {
        for (const [id, list] of part) { specs.set(id, r[id] || {}); for (const c of list) draw(c, id); }
      }).catch(() => {});
    }
  }
  function icon(id, size) {
    const c = h("canvas", { width: size * 2, height: size * 2, style: `width:${size}px;height:${size}px`, "aria-hidden": "true" });
    if (specs.has(id)) draw(c, id);
    else {
      if (!wanted.has(id)) wanted.set(id, []);
      wanted.get(id).push(c);
      if (!wantTimer) wantTimer = setTimeout(flushIcons, 40);
    }
    return c;
  }
  // First frame of a texture, darkened for its side of the cube and coloured if the game tints it.
  function shaded(img, light, tint) {
    const n = img.naturalWidth || img.width, c = document.createElement("canvas");
    c.width = c.height = n;
    const x = c.getContext("2d");
    x.drawImage(img, 0, 0, n, n, 0, 0, n, n);
    x.globalCompositeOperation = "multiply";
    if (tint) { x.fillStyle = "#7fbf5a"; x.fillRect(0, 0, n, n); }
    x.fillStyle = `rgb(${light},${light},${light})`; x.fillRect(0, 0, n, n);
    x.globalCompositeOperation = "destination-in";
    x.drawImage(img, 0, 0, n, n, 0, 0, n, n);
    return c;
  }
  function cube(x, S, top, left, right) {
    const a = S * 0.44, b = a / 2, v = S * 0.5, cx = S / 2, y = (S - 2 * b - v) / 2;
    const face = (img, xx, xy, yx, yy, ox, oy) => { const n = img.width; x.setTransform(xx / n, xy / n, yx / n, yy / n, ox, oy); x.drawImage(img, 0, 0); };
    face(top, a, b, -a, b, cx, y);
    face(left, a, b, 0, v, cx - a, y + b);
    face(right, a, -b, 0, v, cx, y + 2 * b);
    x.setTransform(1, 0, 0, 1, 0, 0);
  }
  async function draw(c, id) {
    const s = specs.get(id), S = c.width, x = c.getContext("2d");
    x.imageSmoothingEnabled = false;
    if (s.u) {
      const [u, l, r] = await Promise.all([s.u, s.l, s.r].map((f) => texid(f[0])));
      if (u && l && r) return cube(x, S, shaded(u, 255, s.u[1]), shaded(l, 205, s.l[1]), shaded(r, 150, s.r[1]));
    }
    if (s.c) {
      const img = await texid(s.c);
      if (img) {
        const k = img.width / 64, side = (sx, sy, w, hh, dy, px) => { // (chest sheets are stored upside down)
          const t = px.getContext("2d");
          t.save(); t.translate(0, (dy * 2 + hh) * k); t.scale(1, -1);
          t.drawImage(img, sx * k, sy * k, w * k, hh * k, 0, dy * k, w * k, hh * k); t.restore();
        };
        const mk = () => Object.assign(document.createElement("canvas"), { width: 14 * k, height: 14 * k });
        const top = mk(), front = mk();
        side(28, 0, 14, 14, 0, top); side(14, 14, 14, 5, 0, front); side(14, 33, 14, 9, 5, front);
        return cube(x, S, shaded(top, 255), shaded(front, 205), shaded(front, 150));
      }
    }
    const [ns, p] = id.split(/:(.*)/s);
    const img = await image(`/tex/${ns}/${p}`);
    if (img) { const n = img.naturalWidth, m = S * 0.1; x.drawImage(img, 0, 0, n, Math.min(n, img.naturalHeight), m, m, S - 2 * m, S - 2 * m); return; }
    x.fillStyle = "#8a94a6"; x.textAlign = "center"; x.textBaseline = "middle"; x.font = `600 ${S * 0.3}px Inter, sans-serif`;
    x.fillText(nice(p).split(" ").map((w) => w[0]).join("").slice(0, 3).toUpperCase(), S / 2, S / 2);
  }

  // ---------------------------------------------------------------- hover label
  const tip = h("div", { class: "ctip", role: "tooltip" });
  document.body.append(tip);
  function showTip(el, title, lines) {
    tip.replaceChildren(h("b", { text: title }), ...lines.filter(Boolean).map(([t, c]) => h("span", { class: c || "", text: t })));
    tip.style.display = "block";
    const r = el.getBoundingClientRect(), w = tip.offsetWidth, t = tip.offsetHeight;
    tip.style.left = `${Math.max(8, Math.min(innerWidth - w - 8, r.left + r.width / 2 - w / 2))}px`;
    tip.style.top = `${r.top - t - 8 > 8 ? r.top - t - 8 : r.bottom + 8}px`;
  }
  const hideTip = () => { tip.style.display = "none"; };

  // ---------------------------------------------------------------- the picker
  let grid = null;
  const view = {}; // per picker: { tab, mod, q, rule }
  function picker(sec) {
    const v = view[sec.id] || (view[sec.id] = { tab: sec.tab || "all", mod: "", q: "", rule: "" });
    const kind = sec.kind, isBlock = kind === "block";
    let R = null, H = null, shown = [];
    const list = () => get(sec.id) || [];
    const refresh = () => { R = rules(list()); H = sec.id === "whitelist" ? rules(get("resources")) : null; };

    // Switch blocks on or off. Something allowed by a group is switched off with a "!block" entry.
    function setMany(ids, on) {
      const all = new Set(ids), bang = new Set(ids.map((id) => "!" + id));
      let cur = list().map((e) => (typeof e === "object" ? { ...e, names: [...(e.names || [])] } : e));
      if (on) {
        cur = cur.filter((e) => typeof e !== "string" || !bang.has(e));
        const r = rules(cur);
        cur.push(...ids.filter((id) => !r.has(id)));
      } else {
        cur = cur.filter((e) => typeof e !== "string" || !all.has(e));
        for (const e of cur) if (typeof e === "object") e.names = e.names.filter((n) => !all.has(n));
        cur = cur.filter((e) => typeof e !== "object" || e.names.length);
        const r = rules(cur);
        cur.push(...ids.filter((id) => r.has(id)).map((id) => "!" + id));
      }
      set(sec.id, cur);
      update();
    }
    function dropRule(src) { set(sec.id, list().map((e) => (typeof e === "object" ? { ...e, names: (e.names || []).filter((n) => n !== src) } : e)).filter((e) => e !== src && (typeof e !== "object" || e.names.length))); if (v.rule === src) v.rule = ""; update(); }
    async function addGroup(id) {
      await loadGroups([id]);
      set(sec.id, [...list(), "#" + id]);
      update();
    }

    // ---- parts
    const search = h("input", { type: "search", class: "csearch", placeholder: isBlock ? "Search blocks" : "Search items", "aria-label": isBlock ? "Search blocks" : "Search items",
      autocomplete: "off", spellcheck: "false", value: v.q, title: "Start a word with @ to search by mod, for example @create" });
    search.addEventListener("input", () => {
      if (!v.q && search.value && v.tab !== "all" && v.tab !== "on") { v.back = v.tab; v.tab = "all"; } // searching looks everywhere
      else if (!search.value && v.back) { if (v.tab === "all") v.tab = v.back; v.back = ""; }
      v.q = search.value; v.rule = ""; filter(); box.scrollTop = 0;
    });
    search.addEventListener("keydown", (e) => { if (e.key === "ArrowDown") { e.preventDefault(); focusSlot(0); } });
    const mods = h("select", { class: "cselect", "aria-label": "Mod" }, h("option", { value: "", text: "All mods" }));
    if (cat) {
      const seen = new Map(); for (const e of cat[kind]) seen.set(modOf(e.id), e.mod);
      for (const [ns, n] of [...seen].sort((a, b) => (b[0] === "minecraft") - (a[0] === "minecraft") || a[1].localeCompare(b[1]))) mods.append(h("option", { value: ns, text: n }));
    }
    mods.value = v.mod;
    mods.addEventListener("change", () => { v.mod = mods.value; filter(); box.scrollTop = 0; });
    const allOn = h("button", { class: "btn small", onclick: () => bulk(true) }), allOff = h("button", { class: "btn small", onclick: () => bulk(false) });
    function bulk(on) {
      const ids = shown.map((e) => e.id).filter((id) => R.has(id) !== on);
      if (!ids.length || (ids.length > 60 && !confirm(`${on ? "Select" : "Clear"} ${num(ids.length)} ${kind}s?`))) return;
      setMany(ids, on);
    }
    const tabs = h("div", { class: "ctabs", role: "tablist" }), chips = h("div", { class: "cchips" }), found = h("div", { class: "cchips" });
    const inner = h("div", { class: "cinner" }), box = h("div", { class: "cgrid", role: "group", "aria-label": sec.title }, inner), empty = h("div", { class: "cempty" });
    const count = h("span", { class: "ccount", "aria-live": "polite" });

    function pool() { // everything that can be shown, plus picked or seen blocks the pack doesn't list
      const known = cat.by[kind], extra = new Set();
      for (const n of [...R.exact, ...R.except]) if (!known.has(n)) extra.add(n);
      if (isBlock) for (const p of palette()) if (p && !known.has(p.name)) extra.add(p.name);
      return extra.size ? [...cat[kind], ...[...extra].sort().map((id) => info(kind, id))] : cat[kind];
    }
    function filter() {
      if (!cat) return;
      hideTip();
      const words = v.q.toLowerCase().split(/\s+/).filter(Boolean);
      const seen = isBlock ? new Set(palette().filter(Boolean).map((p) => p.name)) : new Set();
      const all = pool(), rule = v.rule && v.rule !== "!" && R.wide.find((w) => w.src === v.rule);
      const inTab = (e) => (v.rule === "!" ? R.except.has(e.id) : rule ? rule.test(e.id) : v.tab === "all" || (v.tab === "on" ? R.has(e.id) : v.tab === "seen" ? seen.has(e.id) : e.k === v.tab));
      shown = all.filter((e) => (!v.mod || modOf(e.id) === v.mod) &&
        words.every((w) => (w[0] === "@" ? `${e.mod} ${modOf(e.id)}`.toLowerCase().replace(/ /g, "").includes(w.slice(1)) : e.find.includes(w))) && inTab(e));
      const first = words.find((w) => w[0] !== "@");
      if (first) {
        const rank = (e) => { const n = e.name.toLowerCase(); return n === v.q.toLowerCase().trim() ? 0 : n.startsWith(first) ? 1 : n.includes(" " + first) ? 2 : 3; };
        shown = shown.map((e) => [rank(e), e]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
      }
      // tabs
      const n = all.reduce((t, e) => t + R.has(e.id), 0);
      tabs.replaceChildren(...TABS[kind].map(([id, name]) => h("button", { class: `ctab${v.tab === id && !v.rule ? " on" : ""}`, role: "tab", "aria-selected": String(v.tab === id && !v.rule),
        onclick: () => { v.tab = id; v.rule = ""; filter(); box.scrollTop = 0; } }, name, id === "on" ? h("i", { text: num(n) }) : null)));
      const on = shown.reduce((t, e) => t + R.has(e.id), 0);
      count.textContent = `${num(shown.length)} shown`;
      const narrow = shown.length && shown.length <= 2000 && (words.length || v.mod || v.tab !== "all" || v.rule);
      allOn.hidden = !narrow || on === shown.length; allOn.textContent = `Select all ${num(shown.length)}`;
      allOff.hidden = !narrow || !on; allOff.textContent = `Clear ${num(on)}`;
      // block groups that fit the search
      const word = words.filter((w) => w[0] !== "@").join("_").replace(/^#/, "");
      const has = new Set(R.wide.map((w) => w.src));
      const hits = isBlock && word.length > 1 ? cat.tags.filter(([id]) => id.includes(word) && !has.has("#" + id))
        .sort((a, b) => score(a[0], word) - score(b[0], word) || b[1] - a[1]).slice(0, 6) : [];
      found.replaceChildren(...(hits.length ? [h("span", { class: "clabel", text: "Add a whole group" }), ...hits.map(([id, c]) =>
        h("button", { class: "cchip add", title: `#${id}`, onclick: () => addGroup(id) }, h("b", { text: "+" }), ruleName("#" + id), h("small", { text: `${modOf(id) === "c" ? "all mods" : info(kind, `${modOf(id)}:x`).mod}, ${num(c)}` })))] : []));
      empty.textContent = shown.length ? "" : v.q ? `Nothing matches "${v.q}".` : v.tab === "seen" ? "Your turtles haven't found any blocks yet." : "Nothing here yet.";
      inner.replaceChildren(); slots.clear(); layout();
    }
    const score = (id, w) => { const p = id.split(":")[1], ns = modOf(id); return (p === w || p === w + "s" ? 0 : p.startsWith(w) ? 2 : 4) + (ns === "c" || ns === "minecraft" ? 0 : 1); };

    // ---- the grid only holds the slots on screen
    const SIZE = 52, slots = new Map();
    let cols = 1;
    function paint(el, e) {
      const s = R.state(e.id), on = s !== "" && s !== "except", hunted = !on && H && H.has(e.id);
      el.className = `cslot${on ? " on" : ""}${s.src ? " grp" : ""}${s === "except" ? " no" : ""}${hunted ? " hunt" : ""}`;
      el.setAttribute("aria-pressed", String(on));
    }
    function tipFor(el, e) {
      const s = R.state(e.id), on = s !== "" && s !== "except";
      showTip(el, e.name, [[e.missing ? `${e.mod} (not in this modpack)` : e.mod, "m"], [e.id, "id"],
        [on ? sec.on : sec.off, on ? "y" : "n"],
        s.src && [`Part of "${ruleName(s.src)}"`, "m"], s === "except" && ["Switched off by you", "m"],
        !on && H && H.has(e.id) && ["Dug anyway, because it's under Ores to hunt", "w"]]);
    }
    function layout() {
      cols = Math.max(1, Math.floor((box.clientWidth - 2) / SIZE));
      inner.style.height = `${Math.ceil(shown.length / cols) * SIZE}px`;
      for (const [i, el] of slots) place(el, i);
      window_();
    }
    const place = (el, i) => { el.style.left = `${(i % cols) * SIZE}px`; el.style.top = `${Math.floor(i / cols) * SIZE}px`; };
    function window_() {
      const from = Math.max(0, Math.floor(box.scrollTop / SIZE) - 1) * cols, to = Math.min(shown.length, (Math.ceil((box.scrollTop + box.clientHeight) / SIZE) + 1) * cols);
      for (const [i, el] of slots) if ((i < from || i >= to) && el !== document.activeElement) { el.remove(); slots.delete(i); }
      for (let i = from; i < to; i++) {
        if (slots.has(i)) continue;
        const e = shown[i], el = h("button", { type: "button", "aria-label": `${e.name}, ${e.mod}`, tabindex: i ? "-1" : "0", onclick: () => { setMany([e.id], !R.has(e.id)); tipFor(el, e); },
          onpointerenter: () => tipFor(el, e), onpointerleave: hideTip, onfocus: () => { if (el.matches(":focus-visible")) tipFor(el, e); }, onblur: hideTip,
          onkeydown: (ev) => { const d = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: cols, ArrowUp: -cols }[ev.key]; if (d) { ev.preventDefault(); if (i + d < 0) search.focus(); else focusSlot(i + d); } } }, icon(e.id, 38));
        paint(el, e); place(el, i); slots.set(i, el); inner.append(el);
      }
    }
    function focusSlot(i) {
      if (i < 0 || i >= shown.length) return;
      const y = Math.floor(i / cols) * SIZE;
      if (y < box.scrollTop) box.scrollTop = y; else if (y + SIZE > box.scrollTop + box.clientHeight) box.scrollTop = y + SIZE - box.clientHeight;
      window_();
      slots.get(i).focus({ preventScroll: true });
    }
    box.addEventListener("scroll", () => { hideTip(); window_(); }, { passive: true });

    // ---- groups in use, and exceptions
    function renderChips() {
      const wide = R.wide, ex = [...R.except];
      const size = (w) => { // (counted once: that's every block in the pack)
        const k = `${kind} ${w.src}`;
        if (cat && !sizes.has(k)) sizes.set(k, cat[kind].reduce((t, e) => t + w.test(e.id), 0));
        return sizes.get(k) || 0;
      };
      const chip = (src, name, title, n, drop) => h("span", { class: `cchip${v.rule === src ? " on" : ""}` },
        h("button", { class: "cname", title, onclick: () => { v.rule = v.rule === src ? "" : src; renderChips(); filter(); box.scrollTop = 0; } }, name, h("small", { text: num(n) })),
        h("button", { class: "cx", "aria-label": `Remove ${name}`, title: `Remove ${name}`, text: "×", onclick: drop }));
      const c = wide.map((w) => chip(w.src, ruleName(w.src), w.src, size(w), () => dropRule(w.src)));
      if (ex.length) c.push(chip("!", "Exceptions", "Switched off by you, even though a group includes them", ex.length, () => { set(sec.id, list().filter((e) => typeof e !== "string" || e[0] !== "!")); v.rule = ""; update(); }));
      chips.replaceChildren(...(c.length ? [h("span", { class: "clabel", text: "Groups" }), ...c] : []));
    }

    function update() {
      refresh();
      renderOwn(); renderChips();
      const top = box.scrollTop, staying = v.tab !== "on" && !v.rule && slots.size;
      if (staying) { // same blocks, new colours: keep the slots so the click feels instant
        for (const [i, el] of slots) paint(el, shown[i]);
        const all = pool(), n = tabs.querySelector("i"); if (n) n.textContent = num(all.reduce((t, e) => t + R.has(e.id), 0));
        const on = shown.reduce((t, e) => t + R.has(e.id), 0);
        if (!allOn.hidden || !allOff.hidden) { allOn.hidden = on === shown.length; allOff.hidden = !on; allOff.textContent = `Clear ${num(on)}`; }
        layout();
      } else { filter(); box.scrollTop = top; }
      const need = names([...list(), ...(H ? get("resources") || [] : [])]).filter((n) => n[0] === "#").map((n) => n.slice(1));
      loadGroups(need).then((got) => { if (got && grid && grid.box === box) { refresh(); renderChips(); filter(); } }).catch(() => {});
    }
    const ownBox = h("span");
    const renderOwn = () => ownBox.replaceChildren(...ownBadge(sec.id, update));

    const el = h("div", { class: "cpick" },
      h("div", { class: "chead" }, h("div", {}, h("h4", {}, sec.title, ownBox), h("p", { text: sec.desc }))),
      chips,
      h("div", { class: "cbar" }, search, mods, count, allOn, allOff),
      tabs, found, h("div", { class: "cwrap" }, box, empty));
    const ro = new ResizeObserver(() => layout());
    ro.observe(box);
    grid = { box, stop: () => ro.disconnect() };
    if (cat) update();
    else { refresh(); renderOwn(); empty.textContent = "Loading blocks..."; loadCatalog().then(() => { if (grid && grid.box === box) renderMain(); }).catch(() => { empty.textContent = "Couldn't load the block list. Restart AutoMiner and try again."; }); }
    return el;
  }

  // ---------------------------------------------------------------- forms
  function ownBadge(key, after) { // "only this turtle" marker with a way back to the shared value
    if (mode !== "bot" || !own(key)) return [];
    return [h("span", { class: "cown" }, "Only this turtle", h("button", { text: "Use shared", title: "Go back to the setting all turtles share", onclick: () => { set(key, GONE); after(); } }))];
  }
  function field(f) {
    const row = h("div", { class: "cfield" }), id = `cf-${f.key}`;
    const fail = (msg, el) => { if (el) el.classList.toggle("bad", !!msg); if (msg) invalid.set(f.key, msg); else invalid.delete(f.key); renderBar(); };
    const badge = h("span"), mark = () => badge.replaceChildren(...ownBadge(f.key, () => { invalid.delete(f.key); build(); }));
    const put = (v) => { set(f.key, v); mark(); };
    function control() {
      const v = get(f.key);
      if (f.type === "bool") {
        const el = h("input", { id, type: "checkbox", class: "ctog", checked: !!v });
        const st = h("span", { class: "cstate", text: v ? "On" : "Off" });
        el.addEventListener("change", () => { st.textContent = el.checked ? "On" : "Off"; put(el.checked); });
        return h("label", { class: "cswitch" }, el, h("span", { class: "ctrack" }), st);
      }
      if (f.type === "num") {
        const el = h("input", { id, type: "number", class: "cnum", value: v ?? "", min: f.min, step: f.step || 1 });
        el.addEventListener("input", () => {
          const n = +el.value, bad = el.value === "" || !Number.isFinite(n) || (f.min !== undefined && n < f.min) || !Number.isInteger(n);
          fail(bad && `${f.label} needs a whole number${f.min !== undefined ? ` of at least ${f.min}` : ""}.`, el);
          if (!bad) put(n);
        });
        return h("div", { class: "cunit" }, el, f.unit ? h("span", { text: f.unit }) : null);
      }
      if (f.type === "range") {
        const mk = (n, name, hint) => h("input", { id: n ? null : id, type: "number", class: "cnum", value: v ? v[n] : "", placeholder: hint, "aria-label": `${f.label}, ${name}` });
        const lo = mk(0, "lowest", "lowest"), hi = mk(1, "highest", "highest");
        const read = () => {
          const none = lo.value === "" && hi.value === "" && !lo.validity.badInput && !hi.validity.badInput, ok = (e) => e.value !== "" && Number.isInteger(+e.value);
          const bad = none ? "" : !ok(lo) || !ok(hi) ? `${f.label} needs a lowest and a highest whole number.` : +lo.value > +hi.value ? "The lowest height is above the highest one." : "";
          fail(bad);
          for (const e of [lo, hi]) e.classList.toggle("bad", !!bad && (!ok(e) || (ok(lo) && ok(hi))));
          if (!bad) put(none ? null : [+lo.value, +hi.value]);
        };
        lo.addEventListener("input", read); hi.addEventListener("input", read);
        return h("div", { class: "cunit" }, "Y", lo, "to", hi);
      }
      if (f.type === "xyz") {
        if (!v && f.optional) return h("button", { class: "btn small", text: "Set a location", onclick: () => { const c = get("chest") || { x: 0, y: 0, z: 0 }; put({ x: c.x, y: c.y, z: c.z }); build(); } });
        const cur = { x: "", y: "", z: "", ...(v || {}) };
        const els = ["x", "y", "z"].map((k) => {
          const el = h("input", { type: "number", class: "cnum", value: cur[k], "aria-label": `${f.label} ${k.toUpperCase()}` });
          el.addEventListener("input", () => {
            cur[k] = el.value === "" ? "" : +el.value;
            const bad = ["x", "y", "z"].some((q) => !Number.isInteger(cur[q]));
            fail(bad && `${f.label} needs whole numbers for X, Y and Z.`);
            el.classList.toggle("bad", !Number.isInteger(cur[k]));
            if (!bad) put({ ...cur });
          });
          return h("label", { class: "cxyz" }, k.toUpperCase(), el);
        });
        return h("div", { class: "cunit" }, ...els, f.optional ? h("button", { class: "btn small", text: "Remove", onclick: () => { invalid.delete(f.key); put(null); build(); } }) : null);
      }
      const el = h("input", { id, type: "text", class: `ctext${f.type === "path" ? " wide" : ""}`, value: v ?? "", autocomplete: "off", spellcheck: "false" });
      el.addEventListener("input", () => put(f.type === "path" ? el.value.trim().replace(/^(["'])(.*)\1$/, "$2") : el.value));
      return el;
    }
    function build() {
      row.replaceChildren(h("div", { class: "cinfo" }, h("label", { for: id }, f.label), badge, f.help ? h("p", { text: f.help }) : null), h("div", { class: "cctl" }, control()));
      row.classList.toggle("wide", f.type === "path");
      mark();
    }
    build();
    return row;
  }
  const form = (sec) => h("div", { class: "cform" }, h("div", { class: "chead" }, h("h4", { text: sec.title })),
    ...sec.fields.filter((f) => (f.bot ? mode === "bot" : true)).map(field));

  // ---------------------------------------------------------------- edit as text
  let textEl = null;
  function textView() {
    textEl = h("textarea", { class: "ctextarea", spellcheck: "false", "aria-label": "Settings file" });
    textEl.addEventListener("input", () => { textDirty = true; renderBar(); });
    textEl.addEventListener("keydown", (e) => { if (e.key === "Tab" && !e.shiftKey) { e.preventDefault(); document.execCommand("insertText", false, "  "); } });
    if (mode === "global") fetch("/api/config/raw").then((r) => r.json()).then((r) => { if (!textDirty) textEl.value = r.text; }).catch(() => {});
    else textEl.value = JSON.stringify(saved.overrides, null, 2);
    return h("div", { class: "cpick" }, h("p", { class: "muted", text: mode === "global" ? "config/global.jsonc, shared by every turtle." : `config/bots/${botId}.json. Anything here replaces the shared setting for this turtle.` }), textEl);
  }

  // ---------------------------------------------------------------- putting it together
  let nav = null, body = null, bar = null, botBtn = null;
  const sections = () => [...PICKERS, ...FORMS.filter((f) => mode === "global" || !f.global)];
  const changed = (s) => (s.fields ? s.fields.map((f) => f.key) : [s.id]).some((k) => draft.has(k) || invalid.has(k));
  function renderNav() {
    if (!nav) return;
    const item = (s) => h("button", { class: `cnavi${s.id === section ? " on" : ""}`, "aria-current": s.id === section ? "page" : null,
      onclick: () => { section = s.id; renderNav(); renderMain(); } }, svg(s.icon), h("span", { text: s.title }), changed(s) ? h("i", { class: "cdot", title: "Not saved yet" }) : null);
    const all = sections();
    nav.replaceChildren(h("small", { text: "Blocks and items" }), ...all.filter((s) => !s.fields).map(item), h("small", { text: "Settings" }), ...all.filter((s) => s.fields).map(item));
  }
  function renderBar() {
    if (!bar) return;
    const n = draft.size, err = [...invalid.values()][0];
    bar.hidden = !isDirty();
    bar.replaceChildren(h("span", { class: err ? "cerr" : "", role: "status", text: err || (asText ? "You have unsaved changes" : `${n} unsaved ${n === 1 ? "change" : "changes"}`) }),
      h("button", { class: "btn", text: "Discard", onclick: () => load(true) }), h("button", { class: "btn primary", text: "Save", title: "Ctrl+S", disabled: !!err, onclick: save }));
  }
  function renderMain() {
    hideTip();
    if (grid) { grid.stop(); grid = null; }
    if (mode === "bot" && botId === null) return body.replaceChildren(h("div", { class: "cnote", text: "Pick a turtle in the Fleet list first." }));
    if (asText) return body.replaceChildren(textView());
    const s = sections().find((x) => x.id === section) || sections()[0];
    section = s.id;
    body.replaceChildren(s.fields ? form(s) : picker(s));
  }
  const leave = () => !isDirty() || confirm("Discard your unsaved changes?");
  function render() {
    const modeBtn = (m, t) => h("button", { class: mode === m ? "on" : "", text: t, onclick: () => { if (mode === m || !leave()) return; mode = m; load(true); } });
    nav = h("nav", { class: "cnav", "aria-label": "Settings" }); body = h("div", { class: "cmain" }); bar = h("div", { class: "csave" });
    pane.replaceChildren(
      h("div", { class: "ctop" }, h("div", { class: "segbtn" }, modeBtn("global", "All turtles"), botBtn = modeBtn("bot", botName ? `Only ${botName}` : "Only one turtle")),
        errors.global ? h("span", { class: "cerr", text: `The settings file has a problem: ${errors.global}` }) : h("span", { class: "sp" }),
        h("button", { class: "btn small", text: asText ? "Back to menus" : "Edit as text", onclick: () => { if (!leave()) return; asText = !asText; load(true); } })),
      h("div", { class: `cbody${asText ? " text" : ""}` }, asText ? null : nav, body), bar);
    renderNav(); renderBar(); renderMain();
  }
  pane.addEventListener("keydown", (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s") { e.preventDefault(); save(); }
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "f" && !asText && body.querySelector(".csearch")) { e.preventDefault(); body.querySelector(".csearch").select(); }
    e.stopPropagation(); // (the 3D view moves with W A S D)
  });
  addEventListener("beforeunload", (e) => { if (isDirty()) e.preventDefault(); });
  return { load, hide: hideTip, turtleChanged: () => {
    const s = turtle();
    if ((s ? s.id : null) === botId) return;
    if (mode === "bot" || !botBtn) return load();
    botId = s ? s.id : null; botName = s ? `#${s.id} ${s.name}` : ""; // shared settings stay as they are on screen
    botBtn.textContent = botName ? `Only ${botName}` : "Only one turtle";
  } };
}

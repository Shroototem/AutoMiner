// Find missing. A turtle without a modem can lose track of where it is. When the user clicks the button, those
// turtles go straight up to the top of the world. There they're in the open, so the player's own minimap shows
// exactly where each one is (see minimap.js), and it goes home. Nothing in here runs unless that was clicked:
// there's no timer, each turtle does its own steps, and one that's offline is left alone until it connects.
"use strict";
const { PASS, MINE, FORBID, RES } = require("./config");
const { DX, DY, DZ } = require("./planner");

const cs = (x, y, z) => `${x},${y},${z}`;
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
const nice = (n) => n.replace(/^.*:/, "").replace(/_/g, " ");
const AIR = "minecraft:air";
const UP = 4, DOWN = 5;
const topOf = (dim) => (dim === "overworld" ? 319 : 255); // the highest a turtle can be
const SIDE = 24; // how far it looks for a way round something
const LONG = 200000; // how long to wait for the map to show a turtle (it's saved once a minute)
const TURN = [[1, 0, 0, 1], [0, -1, 1, 0], [-1, 0, 0, -1], [0, 1, -1, 0]]; // x' = A x + B z, z' = C x + D z, per quarter turn to the right

class Finder {
  constructor(fleet, modpack, onChange) {
    this.fleet = fleet;
    this.modpack = modpack;
    this.onChange = onChange || (() => {});
    this.ids = new Set(); // the turtles that are being looked for
    this.finds = []; // found since the last click: { id, x, y, z }
    this.stuck = new Map(); // id -> why it can't get up
    this.map = null; // the minimap, only while a turtle waits for it
  }
  // Nobody knows where it is: no modem, no GPS signal, and its position wasn't put right since.
  static isLost(b) { return !b.known && !b.foundPos && !b.gps && !b.hasModem() && !b.inv.some((s) => s && /wireless_modem/.test(s.name)); }

  start() {
    const l = [...this.fleet.bots.values()].filter(Finder.isLost);
    if (!l.length) return { ok: false, output: "No turtle is missing: they all know where they are" };
    if (this.ids.size) return { ok: false, output: "Already looking for them" };
    if (!this.modpack) return { ok: false, output: "Set the modpack folder in the config first: its minimap shows where the turtles are" };
    this.finds = [];
    this.stuck.clear();
    l.forEach((b, i) => {
      b.command("halt");
      b.lost = true; // (it stays put, and doesn't put its wrong position on the map)
      b.hop = i + 2; // how far it comes down to be told apart
      this.ids.add(b.id);
    });
    for (const b of l) if (b.online) this.run(b);
    this.changed();
    this.fleet.saveSoon();
    const names = (f) => l.filter(f).map((b) => "#" + b.id).join(", "), up = names((b) => b.online), off = names((b) => !b.online);
    return { ok: true, output: [up && `${up} going up to the open sky`, off && `${off} offline: goes up as soon as it connects. Fly around so that its area loads`].filter(Boolean).join(". ") };
  }
  stop() {
    this.ids.clear();
    this.changed();
    return { ok: true, output: "Stopped looking for the missing turtles" };
  }
  drop(b) { if (this.ids.delete(b.id)) this.changed(); } // (the user halted it)
  // Its position is right now: by GPS, by hand, or found.
  settled(b) {
    if (!b.lost && !this.ids.has(b.id)) return;
    b.lost = false;
    b.trail = null;
    this.ids.delete(b.id);
    this.changed();
  }
  // For the page: null if there's nothing to show.
  state() {
    if (!this.ids.size && !this.finds.length && !this.stuck.size) return null;
    const l = [...this.ids].map((id) => this.fleet.bots.get(id)).filter(Boolean), ids = (f) => l.filter(f).map((b) => b.id);
    return { up: ids((b) => b.online && !(b.trail && b.trail.top)), top: ids((b) => b.online && b.trail && b.trail.top), away: ids((b) => !b.online),
      stuck: [...this.stuck].map(([id, why]) => ({ id, why })), finds: this.finds };
  }
  changed() {
    const s = JSON.stringify(this.state());
    if (s !== this.sent) { this.sent = s; this.onChange(); }
  }

  // One turtle, until it's found, stuck, offline or the user stops it. (It starts again when it connects.)
  async run(b) {
    if (b.climbing) return;
    b.climbing = true;
    this.changed();
    b.trail = b.trail || { obs: new Map(), walls: [], from: null, cross: null, top: false };
    const on = () => this.ids.has(b.id) && b.online && !!b.pos && !!b.trail;
    try {
      await wait(1500); // (let it come to a stop)
      while (on()) {
        try {
          await this.stepBack(b, on);
          const why = on() && await this.goUp(b, on);
          if (!on()) break;
          if (why) { this.giveUp(b, why); break; }
          b.trail.top = true;
          this.changed();
          if (await this.identify(b, on)) break;
        } catch (e) { if (b.online && on()) b.log(1, "find missing: " + (e && e.message)); await wait(3000); }
        if (b.trail) b.trail.top = false;
      }
    } finally {
      b.climbing = false;
      if (![...this.fleet.bots.values()].some((o) => o.climbing)) this.map = null; // (nobody needs it any more)
      if (b.online && b.lost && !this.ids.has(b.id) && !this.stuck.has(b.id)) b.setStatus("Missing: click Find missing");
      this.changed();
    }
  }
  giveUp(b, why) {
    this.stuck.set(b.id, why);
    this.ids.delete(b.id);
    b.setStatus(`Missing: can't get up: ${why}`);
    b.log(1, `find missing: can't get any higher: ${why}`);
  }
  // A step sideways may end in a part of the world the server doesn't run, and then it stops there. The harmless
  // look at the end is then what it does when it wakes up, not a real step.
  async sideStep(b, d, ops) {
    const T = b.trail;
    T.cross = d;
    const r = await b.exec([...ops, ["i", UP]]);
    T.cross = null;
    return r.slice(0, ops.length);
  }
  // It was switched off in the middle of a step sideways: back a little, and don't go that way again.
  async stepBack(b, on) {
    const T = b.trail, d = T.cross;
    if (d === null) return;
    T.cross = null;
    T.walls = T.walls.filter((w) => w.d !== d);
    T.walls.push({ d, at: b.pos.x * DX[d] + b.pos.z * DZ[d] });
    for (let i = 0; i < 2 && on(); i++) { const r = await b.exec([["m!", (d + 2) % 4]]); if (!r[0] || !r[0][0]) break; }
  }
  // Up to the top of the world. Digs only what's on the whitelist, goes round everything else. Returns why not, if not.
  async goUp(b, on) {
    const w = this.fleet.world, T = b.trail, been = new Set(), side = new Set(), state = new Map(), over = new Map();
    if (!T.from || Math.abs(T.from.x - b.pos.x) > SIDE || Math.abs(T.from.z - b.pos.z) > SIDE) T.from = { ...b.pos };
    const from = T.from, key = (p, d) => cs(p.x + DX[d], p.y + DY[d], p.z + DZ[d]);
    const walled = (x, z) => T.walls.some((e) => x * DX[e.d] + z * DZ[e.d] >= e.at);
    const note = (x, y, z, n) => T.obs.set(cs(x, y, z), { x, y, z, n });
    const here = () => { const p = b.pos, k = cs(p.x, p.y, p.z); been.add(k); state.set(k, true); note(p.x, p.y, p.z, AIR); };
    const blocked = () => (over.size ? `${nice([...over].sort((p, q) => q[1] - p[1])[0][0])} isn't on the whitelist` : "no way up");
    // What's in a direction: true = open, a name = it may dig that, false = go round it.
    const saw = (d, q) => {
      const p = b.pos, n = !q || !q[0] ? AIR : String(q[1] && q[1].n), turtle = /^computercraft:turtle/.test(n);
      if (q && q[0] && !turtle) w.pid(n, Array.isArray(q[1].t) ? q[1].t : undefined);
      const c = turtle ? FORBID : b.cfg.classify(w.pids.get(n) || 0, w.palette);
      // (sculk is on both lists: written on the whitelist, so it may go through it. Never through an ore.)
      const may = c === MINE || (c === RES && !/ore|debris/.test(n) && b.cfg.whitelist.includes(n)), v = c === PASS ? true : may ? n : false;
      if (!turtle) note(p.x + DX[d], p.y + DY[d], p.z + DZ[d], n);
      if (v === false && d === UP && !turtle) over.set(n, (over.get(n) || 0) + 1);
      state.set(key(p, d), v);
      return v;
    };
    const step = async (d) => { // one block, digging if that's allowed (the turtle checks the real block first)
      const to = key(b.pos, d);
      for (let i = 0; i < 12 && on(); i++) { // (gravel falls down again)
        const v = saw(d, (await b.exec([["i", d]]))[0]);
        if (v === false) return false;
        const ops = v === true ? [["m!", d]] : [["d!", d, v], ["m!", d]], r = d < 4 ? await this.sideStep(b, d, ops) : await b.exec(ops), m = r[r.length - 1];
        if (cs(b.pos.x, b.pos.y, b.pos.z) === to) { here(); return true; }
        if (/too high|cannot leave|fuel/i.test(String(m && m[1]))) return String(m[1]);
        if (v === true) await wait(400); // (something is in the way)
      }
      state.set(to, false);
      return false;
    };
    // The way to the nearest place beside where it has been that it can still try; straight on if possible.
    const round = (last) => {
      const p = b.pos, back = new Map([[cs(p.x, p.y, p.z), null]]), q = [{ x: p.x, y: p.y, z: p.z, n: 0 }];
      let best = null, bs = Infinity;
      const offer = (s, k, d) => { if (s < bs) { bs = s; best = { k, d }; } };
      for (const c of q) {
        if (c.n - 4 >= bs) break; // (nothing further away can be better)
        const k = cs(c.x, c.y, c.z);
        if (!side.has(k)) offer(c.n + 1, k, -1); // look around there
        for (let d = 0; d < 6; d++) {
          const t = key(c, d);
          if (been.has(t)) { if (!back.has(t)) { back.set(t, { k, d }); q.push({ x: c.x + DX[d], y: c.y + DY[d], z: c.z + DZ[d], n: c.n + 1 }); } continue; }
          const x = c.x + DX[d], z = c.z + DZ[d];
          if (!state.get(t) || Math.abs(x - from.x) > SIDE || Math.abs(z - from.z) > SIDE || (d < 4 && walled(x, z))) continue;
          offer(c.n + (d === UP ? -4 : d === DOWN ? 8 : d === last ? 0 : 2) + (state.get(t) === true ? 0 : 1), k, d);
        }
      }
      if (!best) return null;
      const dirs = [];
      for (let e = back.get(best.k); e; e = back.get(e.k)) dirs.unshift(e.d);
      return { dirs, d: best.d };
    };
    b.setStatus("Missing: going up");
    here();
    let last = -1, turns = 0;
    while (on()) {
      const y = b.pos.y, r = await b.exec(Array(16).fill(["m!", UP])); // in the open it goes 16 at a time
      for (let i = y + 1; i <= b.pos.y; i++) { const k = cs(b.pos.x, i, b.pos.z); been.add(k); state.set(k, true); note(b.pos.x, i, b.pos.z, AIR); }
      if (b.pos.y === y + 16 || !on()) continue;
      const m = r[r.length - 1];
      let s = m && /too high|fuel/i.test(String(m[1])) ? String(m[1]) : await step(UP);
      while (on() && s === false) { // go round it
        if (++turns > 1500) return blocked();
        if (turns === 25) b.setStatus(`Missing: looking for a way up, ${blocked()}`);
        const go = round(last);
        if (!go && T.walls.length) { T.walls = []; continue; } // (the player may have come closer since)
        if (!go) return blocked();
        let ok = true;
        for (const d of go.dirs) if (!on() || (ok = await step(d)) !== true) break;
        if (ok !== true) continue;
        if (go.d < 0) {
          const see = [0, 1, 2, 3].map((i) => (b.pos.f + i) % 4).filter((d) => !state.has(key(b.pos, d)));
          side.add(cs(b.pos.x, b.pos.y, b.pos.z));
          if (see.length) (await b.exec(see.map((d) => ["i", d]))).forEach((q, i) => saw(see[i], q));
          continue;
        }
        const t = await step(go.d);
        if (typeof t === "string" && !/high/i.test(t)) { if (/fuel/i.test(t)) s = t; else state.set(key(b.pos, go.d), false); continue; } // (the edge of the loaded area)
        if (t === true) { if (go.d < 4) last = go.d; s = go.d === UP ? true : await step(UP); }
      }
      if (typeof s === "string") return /high/i.test(s) ? null : "out of fuel";
    }
    return null;
  }
  // At the top: come down a few blocks, a different number for each turtle, so the one on the minimap at exactly
  // that height is this one. (Straight down, so it can't end up outside the area the server runs.) What it saw on
  // the way up may tell which way it faces; if not, one step sideways does. True when it's found.
  async identify(b, on) {
    b.setStatus("Missing: in the open sky, waiting for your minimap");
    let n = 0;
    while (n < b.hop && on()) { const r = await b.exec([["m!", DOWN]]); if (!r[0] || !r[0][0]) break; n++; }
    const y = topOf(b.dim) - n, at = on() && n === b.hop && await this.see(b, on, (l) => { const q = l.filter((t) => t.y === y); return q.length === 1 ? q[0] : null; });
    if (!on()) return false;
    if (at) {
      const l = [0, 1, 2, 3].map((r) => this.fits(b, at, r)).sort((p, q) => q.v - p.v);
      if (l[0].v >= 25 && l[0].bad <= 0.4 * l[0].good && l[1].v <= 0.5 * l[0].v) { await this.place(b, at.x, at.y, at.z, (b.pos.f + l[0].r) % 4); return true; }
      const p = b.pos, ways = [0, 1, 2, 3].filter((e) => !b.trail.walls.some((w) => w.d === e && (p.x + DX[e]) * DX[e] + (p.z + DZ[e]) * DZ[e] >= w.at));
      for (const d of ways) {
        const s = await this.sideStep(b, d, [["m!", d]]);
        if (!on()) return false;
        if (!s[0] || !s[0][0]) continue;
        const D = await this.see(b, on, (l) => {
          if (l.some((t) => t.x === at.x && t.z === at.z)) return null;
          const k = [0, 1, 2, 3].filter((e) => l.some((t) => t.y === y && t.x === at.x + DX[e] && t.z === at.z + DZ[e]));
          return k.length === 1 ? { d: k[0] } : null;
        });
        if (!on()) return false;
        if (D) { await this.place(b, at.x + DX[D.d], at.y, at.z + DZ[D.d], (D.d + b.pos.f - d + 4) % 4); return true; }
        break;
      }
    }
    b.setStatus("Missing: in the open sky, but not on your minimap. Fly closer");
    await wait(5000);
    return false; // (up again, and once more)
  }
  // Wait until a map that was saved from now on shows what `f` looks for.
  async see(b, on, f) {
    const since = Date.now();
    this.map = this.map || new (require("./minimap").Minimap)(this.modpack);
    while (on() && Date.now() - since < LONG) {
      const r = f(await this.map.turtles(b.dim, since));
      if (r) return r;
      await wait(3000);
    }
    return null;
  }
  // Where something it saw is, if it's at `to` now, turned by r.
  static mover(p, to, r) { const [A, B, C, D] = TURN[r]; return (o) => [to.x + A * (o.x - p.x) + B * (o.z - p.z), to.y + o.y - p.y, to.z + C * (o.x - p.x) + D * (o.z - p.z)]; }
  // How well what it saw agrees with the map if it's there, turned by r.
  fits(b, at, r) {
    const w = this.fleet.world, get = w.reader(b.dim), now = Finder.mover(b.pos, at, r);
    let good = 0, bad = 0, v = 0;
    for (const o of b.trail.obs.values()) {
      const pid = get(...now(o));
      if (!pid) continue;
      if (w.name(pid) === o.n) { good++; v += o.n === AIR ? 0.3 : 1; } else { bad++; v -= o.n === AIR ? 1 : 2; }
    }
    return { r, v, good, bad };
  }
  // It's here. Put it right, add the way it came to the map, and send it home.
  async place(b, x, y, z, f) {
    const p = { ...b.pos }, w = this.fleet.world, r = (f - p.f + 4) % 4, fit = this.fits(b, { x, y, z }, r);
    b.log(1, `found on your minimap: it's at ${x} ${y} ${z} (it thought ${p.x} ${p.y} ${p.z})`);
    if (fit.bad <= 0.6 * fit.good || fit.bad < 3) {
      const now = Finder.mover(p, { x, y, z }, r), get = w.reader(b.dim);
      for (const o of b.trail.obs.values()) { const c = now(o), pid = w.pids.get(o.n); if (pid && !get(...c)) w.set(b.dim, ...c, pid); }
    }
    b.foundPos = { x, y, z, f, at: p }; // (if it doesn't answer now, it's put right as soon as it connects)
    this.ids.delete(b.id);
    this.finds.push({ id: b.id, x, y, z });
    this.changed();
    this.fleet.saveSoon();
    await b.putRight();
  }
}

module.exports = { Finder };

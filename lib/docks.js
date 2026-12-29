// Who uses which side of the drop-off chest, the fuel chest or a tank of lava, and when.
// Every turtle that needs one says so (bot.dockWant). A side is given to one (bot.dockClaim) so that it gets there just as the one before it
// leaves: until then it stays out of the way. Like in work.js nothing is written down here: it's all read from the turtles themselves.
"use strict";
const { DX, DY, DZ, OPP } = require("./planner");
const { cs, dist3 } = require("./util");

const SIDES = { north: 0, east: 1, south: 2, west: 3, up: 4, down: 5 };
const SIDE_RECHECK = 10 * 60e3; // look again at a blocked side after this long
const STEP = 0.5, TURNS = 0.8, OP = 0.47; // seconds for one block of the way, for the turns on it, and for unloading a stack or taking a bucket of lava
const MAYBE = 10; // a side nobody knows to be open counts as this many seconds further
const LATE = 60e3; // one that has waited this long goes first
const PASS = 0;

class Docks {
  constructor(fleet) { this.fleet = fleet; this.count = 0; }
  // The sides of the block a turtle wants something from. `t`: the tank, if it's one.
  cells(bot, kind, t) {
    const cfg = bot.cfg, at = t || (kind === "fuel" ? cfg.fuelChest : cfg.chest);
    let sides = t ? null : kind === "fuel" ? cfg.fuelDocks : cfg.docks;
    if (!Array.isArray(sides) || !sides.length) sides = Object.keys(SIDES);
    return sides.filter((s) => s in SIDES).map((side, i) => {
      const d = SIDES[side], x = at.x + DX[d], y = at.y + DY[d], z = at.z + DZ[d];
      return { side, i, x, y, z, ad: OPP[d], cell: cs(x, y, z), kind, block: cs(at.x, at.y, at.z) };
    });
  }
  // Every side of every chest and tank turtles go to: nobody waits or parks there.
  all(bot) {
    const out = new Set(), cfg = bot.cfg, add = (c) => { for (let d = 0; d < 6; d++) out.add(cs(c.x + DX[d], c.y + DY[d], c.z + DZ[d])); };
    if (cfg.chest) add(cfg.chest);
    if (cfg.fuelChest) add(cfg.fuelChest);
    for (const t of this.fleet.tanks.values()) if (t.dim === bot.dim && t.lava) add(t);
    return out;
  }
  way(o, c) { const s = this.far(o, c); return s ? s * STEP + TURNS : 0; } // (seconds)
  far(o, c) { return dist3(o.pos.x, o.pos.y, o.pos.z, c.x, c.y, c.z); }
  // How long will it need that side for?
  work(o, kind, lava) {
    if (kind === "chest") return 1.2 + OP * o.inv.reduce((n, s) => n + (s && s.name !== "minecraft:bucket" ? 1 : 0), 0);
    if (kind === "fuel") return 4;
    return 1 + OP * Math.min(this.room(o), lava >= 1000 ? lava : 1000) / 1000;
  }
  room(o) { return Number.isFinite(o.fuelLimit) ? Math.max(0, o.fuelLimit - o.fuel) : 0; } // (one mB of lava gives one fuel)
  on(o) { return o.online && !o.paused && !!o.pos; }
  // The turtles that have this side, the first one first. (One that's paused or gone only counts if it's standing there.)
  holders(bot, cell) {
    const out = [];
    for (const o of this.fleet.bots.values()) if (o.dockClaim && o.dockClaim.cell === cell && o.dim === bot.dim && (this.on(o) || o.here() === cell)) out.push(o);
    return out.sort((a, b) => a.dockClaim.nr - b.dockClaim.nr);
  }
  // Is somebody else still busy at the side it was given? (One that's done there leaves, or makes way when it's asked to.)
  taken(bot, c) {
    return this.holders(bot, c.cell).some((o) => o !== bot && !o.releaseDockOnLeave && o.dockClaim.nr < c.nr);
  }
  // Seconds until everyone who has this side is done there.
  busy(bot, c, kind, lava) {
    let t = 0;
    for (const o of this.holders(bot, c.cell)) {
      if (!this.on(o)) return Infinity;
      const k = o.dockClaim, from = k.from ? (Date.now() - k.from) / 1000 : 0; // (since it got there)
      t = o.releaseDockOnLeave ? Math.max(t, 0.5) : k.from ? Math.max(t, k.takes - from, 0.5) + 0.5 : Math.max(t, this.way(o, c)) + this.work(o, k.kind, lava) + 0.5;
    }
    return t;
  }
  // It's at its side: from now on it needs it for this long.
  arrived(bot) {
    const c = bot.dockClaim, [x, y, z] = c.block.split(","), t = c.kind === "tank" ? this.fleet.tank(bot.dim, +x, +y, +z) : null;
    c.from = Date.now(); c.takes = this.work(bot, c.kind, t && t.lava);
    bot.releaseDockOnLeave = false;
  }
  // How close may the next one wait? Right beside it if there are enough other ways out.
  gap(bot, c) {
    let n = 0;
    for (let d = 0; d < 6; d++) if (d !== c.ad && bot.clsAt(c.x + DX[d], c.y + DY[d], c.z + DZ[d]) === PASS && !this.fleet.occupant(bot, c.x + DX[d], c.y + DY[d], c.z + DZ[d])) n++;
    return n >= 3 ? 1 : 2;
  }
  // Is it leaving the side it had? Then the others should hear of it right away.
  leaving(bot) { const c = bot.dockClaim; return !!c && bot.releaseDockOnLeave && bot.at(c.x, c.y, c.z); }
  usable(bot, c) {
    if (bot.isTemp(c.cell)) return false;
    // a side the map says is blocked is worth a look, but not over and over
    if (bot.clsAt(c.x, c.y, c.z) !== PASS && Date.now() - (this.fleet.base(bot).blockedSides.get(c.cell) || 0) < SIDE_RECHECK) return false;
    const o = this.fleet.occupant(bot, c.x, c.y, c.z);
    return !o || this.on(o); // (somebody who just stands there makes way)
  }
  // Hand out the sides of the block this turtle waits for. Returns the one it got itself, if any.
  turn(bot) {
    const w = bot.dockWant, f = this.fleet;
    if (!w || bot.dockClaim) return bot.dockClaim;
    const waiting = [];
    for (const o of f.bots.values()) if (o.dockWant && !o.dockClaim && o.dockWant.kind === w.kind && o.dockWant.block === w.block && o.dim === bot.dim && this.on(o)) waiting.push(o);
    const now = Date.now(), t = w.tank ? f.tank(bot.dim, w.tank.x, w.tank.y, w.tank.z) : null, known = !!t && t.lava >= 1000;
    const cells = this.cells(bot, w.kind, w.tank).map((c) => ({ ...c, n: this.holders(bot, c.cell).length, free: this.busy(bot, c, w.kind, t && t.lava), open: bot.clsAt(c.x, c.y, c.z) === PASS }));
    const at = w.tank || (w.kind === "fuel" ? bot.cfg.fuelChest : bot.cfg.chest);
    let left = Infinity; // lava that's not for anybody yet
    waiting.sort((a, b) => (now - b.dockWant.since > LATE) - (now - a.dockWant.since > LATE) || this.far(a, at) - this.far(b, at) || a.id - b.id);
    if (w.tank) {
      const has = [...f.bots.values()].filter((o) => o.dockClaim && o.dockClaim.block === w.block && o.dim === bot.dim && this.on(o) && !o.releaseDockOnLeave);
      if (!known) { if (has.length) return null; waiting.length = Math.min(1, waiting.length); } // (one is enough to see if there's any in it)
      else {
        left = t.lava - has.reduce((n, o) => n + this.room(o), 0);
        const low = (o) => (o.fuel < 5000 ? 0 : 1), all = waiting.reduce((n, o) => n + this.room(o), 0);
        // enough for everybody: the nearest first. Else the emptiest first.
        waiting.sort((a, b) => low(a) - low(b) || (all > left || !low(a) ? a.fuel - b.fuel : 0)); // (keeps the order from above if it's 0)
      }
    }
    for (const o of waiting) {
      if (left < 1000) break;
      left -= this.room(o);
      let best = null, bs = Infinity;
      for (const c of cells) {
        if (c.n >= 2 || !this.usable(o, c)) continue;
        const go = this.way(o, c);
        if (c.n && go > c.free + 2 && now - o.dockWant.since < 3000) continue; // (somebody closer may be about to ask for it)
        const s = Math.max(go, c.free) + (c.open ? 0 : MAYBE) + go / 100;
        if (s < bs) { bs = s; best = c; }
      }
      if (!best) continue;
      const go = this.way(o, best), early = best.n && go < best.free - 0.7;
      best.free = Math.max(go, best.free) + this.work(o, w.kind, t && t.lava);
      best.n = early ? 2 : best.n + 1; // (its turn comes when it can be there just in time: till then it's kept for it)
      if (early) continue;
      const { n, free, open, ...claim } = best;
      o.dockClaim = { ...claim, nr: ++this.count }; // (in this order they get to use it)
      o.releaseDockOnLeave = false;
      o.log(2, `claimed the ${best.side} side of the ${this.name(w.kind)}`);
      o.changed();
    }
    return bot.dockClaim;
  }
  name(kind) { return kind === "tank" ? "lava tank" : kind === "fuel" ? "fuel chest" : "chest"; }
  // How many wait for the same, and longer?
  ahead(bot) {
    const w = bot.dockWant; let n = 0;
    for (const o of this.fleet.bots.values()) if (o !== bot && o.dockWant && !o.dockClaim && o.dockWant.block === w.block && this.on(o) && this.far(o, w.at) < this.far(bot, w.at)) n++;
    return n;
  }
  release(bot) {
    if (!bot.dockClaim) return;
    bot.dockClaim = null;
    bot.releaseDockOnLeave = false;
    bot.changed();
  }
}

module.exports = { Docks, SIDES };

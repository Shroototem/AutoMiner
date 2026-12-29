// Who is doing what, for all the turtles together: which work is taken, and who should get what's left.
// Nothing is written down here that could be out of date: it's read from the turtles themselves. So work is free again the moment the turtle that
// had it is done, can't get there, is told to stop or go home, is paused, or loses its connection.
"use strict";
const { dist3 } = require("./util");

const ASKED = 3000; // a turtle that asked for work this long ago is still waiting for some
const HOLD = 3000, LOOKING = 10e3; // leave work to a turtle that's closer for this long (it may be looking around): if it still didn't take it then, it can't
const AGAIN = 60e3; // and it's left to a closer one again after this long
const CANT = 60e3; // a turtle that couldn't get somewhere doesn't get that work again for this long
const TRIED = 3; // if this many turtles couldn't get there, nobody can (for now)
const CLOSE = 12; // this close to the work it just goes

class Work {
  constructor(fleet) {
    this.fleet = fleet;
    this.held = new Map(); // "dim|x,y,z" -> since when it's left to a turtle that's closer
    this.cant = new Map(); // "dim|x,y,z" -> Map(turtle -> until when)
  }
  at(o) { return o.online && !o.paused && !o.recall; }
  // What the others are at, of this kind ("waterTarget", "checkTarget", "lavaTarget", "fillTarget").
  others(bot, kind) {
    const out = [], f = this.fleet;
    for (const o of f.bots.values()) if (o[kind] && this.at(o) && f.isPeer(o, bot)) out.push(o[kind]);
    return out;
  }
  has(bot, kind, x, y, z) {
    const f = this.fleet;
    for (const o of f.bots.values()) { const t = o[kind]; if (t && t.x === x && t.y === y && t.z === z && this.at(o) && f.isPeer(o, bot)) return true; }
    return false;
  }
  // Is another turtle on its way up this column of falling water, from here on?
  climbing(bot, x, y, z) { return this.others(bot, "waterTarget").some((t) => t.x === x && t.z === z && t.y > y && t.y <= y + 24 && (t.level >= 8 || t.level === 0)); }
  // Has it nothing to do, and is it waiting for something? (On a round to look at everything it still takes water first; `idle`: not even that.)
  free(o, idle) {
    return o.drying && this.at(o) && !o.waterTarget && !o.task && !o.tank && !o.lavaTarget && !o.returnFlag && o.fuel >= 5000 && (o.checkTarget ? !idle : Date.now() - o.asked < ASKED);
  }
  waiting(bot) { const f = this.fleet, out = []; for (const o of f.bots.values()) if (f.isPeer(o, bot) && this.free(o, true)) out.push(o); return out; }
  key(bot, x, y, z) { return `${bot.dim}|${x},${y},${z}`; }
  // This water is `s` away from this turtle. Is there one with nothing to do that's clearly closer? Then it's for that one.
  closer(bot, x, y, z, s, by = 4) {
    if (s < CLOSE) return false;
    const f = this.fleet, k = this.key(bot, x, y, z), now = Date.now(), since = this.held.get(k);
    let left = false;
    for (const o of f.bots.values()) {
      if (!this.free(o) || !f.isPeer(o, bot)) continue;
      const p = o.checkTarget || o.pos;
      if (dist3(p.x, p.y, p.z, x, y, z) * 1.25 + by >= s || this.cannot(o, x, y, z)) continue;
      if (since !== undefined && now - since >= (o.checkTarget ? LOOKING : HOLD) && now - since < AGAIN) { left = true; continue; }
      if (since === undefined || now - since >= AGAIN) {
        if (this.held.size > 5000) for (const [q, t] of this.held) if (now - t >= AGAIN) this.held.delete(q);
        this.held.set(k, now);
      }
      return true;
    }
    if (since !== undefined && !left) this.held.delete(k);
    return false;
  }
  // It couldn't get there: somebody else may. Returns how many turtles couldn't, so far.
  couldnt(bot, x, y, z) {
    const now = Date.now(), k = this.key(bot, x, y, z);
    if (this.cant.size > 2000) for (const [q, m] of this.cant) if (Math.max(...m.values()) < now) this.cant.delete(q);
    let m = this.cant.get(k);
    if (!m) this.cant.set(k, m = new Map());
    for (const [id, t] of m) if (t < now - CANT) m.delete(id);
    m.set(bot.id, now + CANT);
    return m.size;
  }
  cannot(bot, x, y, z) { const m = this.cant.size ? this.cant.get(this.key(bot, x, y, z)) : null; return !!m && m.get(bot.id) > Date.now(); }
}

module.exports = { Work, TRIED };

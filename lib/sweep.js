// The round the turtles make while they remove water: every position where the map has water, or had it since they started, and the open ones right
// beside those. A turtle has to look at each of them and see that it's dry: nothing is worked out from what's around it. It can't see water where
// it stands itself, so a position is looked at from the block beside it. The rest of the mining area is left alone.
// In survey mode it's another round: past every position a turtle can get to without digging, and every block beside those.
"use strict";
const { PASS } = require("./config");
const { DX, DY, DZ, OPP } = require("./planner");
const { secKey } = require("./world");

const TRIES = 4; // stand right beside a place this often without getting to see it: leave it
const STAY = 6; // finish its own patch if the rest of it is this close. (Else it may be in another tunnel, a long way round)
const AGAIN = 2000; // nothing for a turtle to look at? Then it doesn't search again for this long
const FRESH = 15e3; // water someone saw this short ago is really there
const NEAR = 12; // help another turtle with its patch if it's this close
const UP = 4, DOWN = 5, TURNS = [0, 1, 2, 1];
// NONE: not open, or not in the mining area. WET: there's water. LATER: it should be drying up. LEFT: nobody could get to see it. REST: open, but
// there's no water near it on the map, so nobody has to look. (Survey: nobody can get there.) WALL: a block to look at. DRY in a survey: seen.
const NONE = 0, TODO = 1, DRY = 2, WET = 3, LATER = 4, LEFT = 5, REST = 6, WALL = 7;
// From a place in a section (x | z << 4 | y << 8) to the one beside it, per direction: at the side `edge` it's in the next section.
const STEP = [[0xf0, 0, -16], [0x0f, 0x0f, 1], [0xf0, 0xf0, 16], [0x0f, 0, -1], [0xf00, 0xf00, 256], [0xf00, 0, -256]];

class Sweep {
  constructor(fleet, bot, survey = false) {
    this.at = Date.now();
    this.survey = survey;
    this.walls = 0; // blocks seen in this survey
    this.dim = bot.dim; this.bot = bot; this.world = fleet.world; this.settle = 2 * fleet.water.settle;
    this.box = fleet.areaBounds(bot);
    // The map in sections of 16x16x16, one after the other: a block is number section * 4096 + its place in there.
    this.secs = []; this.index = new Map();
    this.near = []; // section * 6 + direction -> the section beside it, or -1
    this.state = new Uint8Array(0); this.seen = new Uint32Array(0); this.queue = new Int32Array(0); this.came = new Uint8Array(0); this.other = new Uint8Array(0);
    this.count = [0, 0, 0, 0, 0, 0, 0, 0]; // how many there are of each
    this.soon = []; // places that should be drying up: { c, until }
    this.tries = new Map(); // block -> how often a turtle stood right beside it for nothing
    this.real = new Map(); // place -> when someone last saw water there
    this.rounds = 0; // how often it went past all the water that was left at the end
    this.idle = new Map(); // turtle -> don't search before
    this.search = 0;
    const b = this.box, water = fleet.water;
    if (!b) return;
    const all = [];
    for (let sy = b.y0 >> 4; sy <= b.y1 >> 4; sy++) for (let sz = b.z0 >> 4; sz <= b.z1 >> 4; sz++) for (let sx = b.x0 >> 4; sx <= b.x1 >> 4; sx++) if (survey || this.world.dim(this.dim).get(secKey(sx, sy, sz))) all.push([sx, sy, sz]);
    this.room(all.length);
    for (const s of all) this.section(...s);
    const cls = bot.clsTable(false), wet = [];
    this.secs.forEach((s, si) => {
      if (s.pids) for (let i = 0; i < 4096; i++) {
        if (cls[s.pids[i]] !== PASS) continue;
        const x = s.x + (i & 15), y = s.y + (i >> 8), z = s.z + (i >> 4 & 15);
        if (!this.inBox(x, y, z)) continue;
        const c = si * 4096 + i, to = survey ? REST : water.has(this.dim, x, y, z) ? WET : water.isExpectedDry(this.dim, x, y, z) ? TODO : REST;
        this.put(c, to);
        if (to !== REST) wet.push(c);
      }
    });
    for (const c of wet) this.around(c);
  }
  room(n) {
    if (n * 4096 <= this.state.length) return;
    const more = (a) => { const b = new a.constructor(n * 4096); b.set(a); return b; };
    this.state = more(this.state); this.seen = more(this.seen); this.queue = more(this.queue); this.came = more(this.came); this.other = more(this.other);
  }
  section(sx, sy, sz) {
    const k = secKey(sx, sy, sz), n = this.secs.length;
    if (n * 4096 >= this.state.length) this.room(n + 16);
    this.index.set(k, n);
    this.secs.push({ x: sx * 16, y: sy * 16, z: sz * 16, pids: this.world.dim(this.dim).get(k) });
    for (let d = 0; d < 6; d++) {
      const o = this.index.get(secKey(sx + DX[d], sy + DY[d], sz + DZ[d]));
      this.near.push(o === undefined ? -1 : o);
      if (o !== undefined) this.near[o * 6 + OPP[d]] = n;
    }
    return n;
  }
  inBox(x, y, z) { const b = this.box; return !!b && x >= b.x0 && x <= b.x1 && y >= b.y0 && y <= b.y1 && z >= b.z0 && z <= b.z1; }
  cell(x, y, z) { const s = this.index.get(secKey(x >> 4, y >> 4, z >> 4)); return s === undefined ? -1 : s * 4096 + ((x & 15) | ((z & 15) << 4) | ((y & 15) << 8)); }
  pos(c) { const s = this.secs[c >> 12], i = c & 4095; return { x: s.x + (i & 15), y: s.y + (i >> 8), z: s.z + (i >> 4 & 15) }; }
  beside(c, d) { // -1: not on the map
    const i = c & 4095, [mask, edge, add] = STEP[d];
    if ((i & mask) !== edge) return c + add;
    const s = this.near[(c >> 12) * 6 + d];
    return s < 0 ? -1 : s * 4096 + i - add * 15;
  }
  patchNo(c) { return (c >> 12) * 8 + ((c >> 3 & 1) | (c >> 7 & 1) << 1 | (c >> 11 & 1) << 2); } // (of 8x8x8, 8 to a section)
  put(c, to) {
    const was = this.state[c];
    if (was === to) return;
    if (was) this.count[was]--;
    if (to) this.count[to]++;
    this.state[c] = to;
  }
  // Places nobody has seen dry yet, as far as someone may still get to see them.
  get left() { return this.count[TODO] + this.count[LATER] + this.count[WET] + this.count[WALL]; }
  get all() { return this.left + this.count[DRY] + this.count[LEFT] + this.walls; }
  // How much of it is done, in %.
  get done() { return this.all ? Math.floor(100 - this.left / this.all * 100) : 100; }
  // There's water: it may be in the open places right beside it too.
  around(c) { for (let d = 0; d < 6; d++) { const o = this.beside(c, d); if (o >= 0 && (this.state[o] === REST || this.state[o] === DRY)) this.put(o, TODO); } }
  // Survey: a turtle is here, so all of this it can get to, and there are the blocks around it.
  enter(from) {
    if (this.state[from] !== REST) return;
    this.put(from, TODO);
    for (const todo = [from]; todo.length; ) {
      const c = todo.pop();
      for (let d = 0; d < 6; d++) {
        const o = this.beside(c, d), was = o < 0 ? -1 : this.state[o];
        if (was === REST) { this.put(o, TODO); todo.push(o); }
        else if (was === NONE) { const p = this.pos(o); if (this.inBox(p.x, p.y, p.z)) this.put(o, WALL); }
      }
    }
  }
  // Survey: a turtle just looked there, whatever it is.
  saw(x, y, z) {
    const c = this.survey ? this.cell(x, y, z) : -1, was = c < 0 ? NONE : this.state[c];
    if (was === WALL) { this.put(c, NONE); this.walls++; } else if (was && was !== REST) this.put(c, DRY);
    if (c >= 0 && this.tries.size) this.tries.delete(c);
  }
  // The map changed.
  changed(x, y, z, open, wet) {
    if (!this.inBox(x, y, z)) return;
    let c = this.cell(x, y, z);
    if (c < 0) c = this.section(x >> 4, y >> 4, z >> 4) * 4096 + ((x & 15) | ((z & 15) << 4) | ((y & 15) << 8));
    const was = this.state[c];
    if (this.survey) {
      const shut = was === NONE || was === WALL;
      if (open === !shut) return;
      this.put(c, open ? REST : WALL); // (someone has to look at it again, or is doing that now: see saw)
      if (open && [0, 1, 2, 3, 4, 5].some((d) => { const o = this.beside(c, d); return o >= 0 && [TODO, DRY, LEFT].includes(this.state[o]); })) this.enter(c);
      return;
    }
    if (!open) this.put(c, NONE);
    else if (wet) { this.put(c, WET); if (was !== WET) this.around(c); }
    else if (was === NONE) this.put(c, [0, 1, 2, 3, 4, 5].some((d) => { const o = this.beside(c, d); return o >= 0 && this.state[o] === WET; }) ? TODO : REST);
  }
  // It should be drying up there: worth a look in a moment. (`real`: a turtle did, and there's still water)
  told(x, y, z, real) {
    if (this.survey) return;
    const c = this.cell(x, y, z);
    if (c < 0 || !this.state[c]) return;
    if (real) { this.real.set(c, Date.now()); return this.put(c, WET); }
    this.put(c, LATER);
    this.soon.push({ c, until: Date.now() + this.settle });
  }
  // Done, but there's still water on the map: that has to be looked at once more, unless someone just did. (Not for ever: some of it nobody can close.)
  again() {
    const now = Date.now();
    if (this.rounds >= 2 || !this.count[WET]) return false;
    let n = 0;
    for (let c = 0; c < this.state.length; c++) if (this.state[c] === WET && !(now - this.real.get(c) < FRESH)) { this.put(c, TODO); n++; }
    if (n) this.rounds++;
    return n > 0;
  }
  // A turtle just looked there, and it's dry.
  dry(x, y, z) { const c = this.survey ? -1 : this.cell(x, y, z); if (c >= 0 && this.state[c] && this.state[c] !== REST) { this.put(c, DRY); if (this.tries.size) this.tries.delete(c); } }
  // Is there nothing to look at yet, but in a moment there will be?
  get waiting() { return this.count[LATER] > 0; }
  // A place nobody could get to see: { n, at: one of them }
  missed() {
    const n = this.count[TODO] + this.count[LEFT] + this.count[WALL];
    let at = null;
    if (n) for (let c = 0; c < this.state.length && !at; c++) if (this.state[c] === TODO || this.state[c] === LEFT || this.state[c] === WALL) at = this.pos(c);
    return { n, at };
  }
  // What a turtle does next, in one message: { ops: ["i", d] look or ["m", d] move, cells: where it goes, to: where that ends }, or null.
  // It takes a patch of 8x8x8 and goes through all of it, looking up, down and ahead on its way (that takes no turns), then on to the nearest one
  // that nobody has taken. It only goes through the open: nobody digs for this.
  // `busy`: where the other turtles are or go [x, y, z], `taken`: their patches, `max`: moves, `ok(how far)`: can it go there?
  // `free`: turtles with nothing to do (what's closer to one of them is left to that one: `kept`), `seeing`: what others are looking at right now.
  plan(bot, busy, taken, max, ok, free = [], seeing = []) {
    this.kept = false;
    bot.checking = null;
    const now = Date.now(), { state } = this, start = this.cell(bot.pos.x, bot.pos.y, bot.pos.z);
    while (this.soon.length && this.soon[0].until <= now) { const { c } = this.soon.shift(); if (state[c] === LATER) this.put(c, TODO); }
    if (start >= 0 && this.survey) this.enter(start);
    if (start < 0 || !(this.count[TODO] + this.count[WALL]) || now < this.idle.get(bot.id)) return null;
    const full = new Set(), done = new Set(seeing), mine = [], ops = [], cells = [];
    for (const [x, y, z] of busy) { const c = this.cell(x, y, z); if (c >= 0) full.add(c); }
    let c = start, f = bot.pos.f, own = bot.checkPatch ?? -1, searched = false;
    const todo = (o) => o >= 0 && (state[o] === TODO || state[o] === WALL) && !full.has(o) && !done.has(o);
    const open = (o) => o >= 0 && state[o] !== NONE && state[o] !== WALL && !full.has(o);
    const look = (d) => { const o = this.beside(c, d); ops.push(["i", d]); done.add(o); mine.push(o); if (d < 4) f = d; };
    const go = (d) => { // (it always looks before it moves: there may be water by now)
      const last = ops[ops.length - 1];
      if (!last || last[0] !== "i" || last[1] !== d) look(d);
      ops.push(["m", d]); c = this.beside(c, d);
      const p = this.pos(c);
      cells.push([p.x, p.y, p.z]);
    };
    // To the sides too, if it would leave (nearly) nothing else there: coming back for single places later takes much longer than turning now.
    const rest = (o) => { let n = 0; for (let e = 0; e < 6; e++) if (todo(this.beside(o, e))) n++; return n; };
    const glance = () => {
      for (const d of [UP, DOWN, f]) if (todo(this.beside(c, d))) look(d);
      for (const d of [(f + 1) % 4, (f + 3) % 4, (f + 2) % 4]) { const o = this.beside(c, d); if (todo(o) && (state[o] === WALL || rest(o) <= 1)) look(d); }
    };
    if (state[start] === TODO) { // only from beside it can that be seen: it steps aside and looks back
      const d = [UP, DOWN, f, (f + 1) % 4, (f + 3) % 4, (f + 2) % 4].find((e) => open(this.beside(c, e)));
      if (d !== undefined) { go(d); done.delete(start); look(OPP[d]); }
    }
    while (cells.length < max) {
      glance();
      let best = -1, most = 0;
      for (const d of [f, UP, DOWN, (f + 1) % 4, (f + 3) % 4, (f + 2) % 4]) {
        const o = this.beside(c, d);
        if (!open(o)) continue;
        let gain = 0, more = false;
        for (let e = 0; e < 6; e++) { // what would it get to see there?
          const q = this.beside(o, e);
          if (!todo(q)) continue;
          more = true;
          if (this.patchNo(q) === own) gain += e >= 4 || e === d ? 1 : 0.4;
        }
        if (!more && todo(o)) { look(d); continue; } // (nothing behind it: a look from here will do)
        if (!gain) continue;
        const v = gain / (1 + (d < 4 ? TURNS[(d - f + 4) % 4] : 0));
        if (v > most) { most = v; best = d; }
      }
      if (best >= 0) { go(best); continue; }
      if (searched) break;
      searched = true;
      const way = this.nearest(c, own, full, done, taken, (far) => ok(far + cells.length), free);
      if (!way) break;
      own = way.patch;
      if (!way.dirs.length) { // right beside it, but it didn't get to see it the times before
        const t = (this.tries.get(way.c) || 0) + 1;
        this.tries.set(way.c, t);
        if (t > TRIES) this.put(way.c, LEFT); else look(way.last);
        continue;
      }
      for (const d of way.dirs) { if (cells.length >= max) break; glance(); go(d); }
    }
    bot.checkPatch = own;
    if (!ops.length) { bot.checkPatch = -1; this.idle.set(bot.id, now + (this.kept ? AGAIN / 4 : AGAIN)); return null; }
    bot.checking = { of: this, cells: mine };
    return { ops, cells, to: this.pos(c) };
  }
  // The nearest place to look at: { c, patch, dirs: the way to the block before it, last: and from there }, or null.
  nearest(start, own, full, done, taken, ok, free = []) {
    const n = ++this.search, { seen, queue, state, came, other } = this;
    let head = 0, tail = 0, found = -1, close = -1; // (close: another turtle is at that patch)
    seen[start] = n; other[start] = 0; queue[tail++] = start;
    // The free turtles go out from where they are at the same time: every place belongs to the one that gets there first.
    for (const o of free) { const c = this.cell(o.pos.x, o.pos.y, o.pos.z); if (c >= 0 && state[c] && seen[c] !== n) { seen[c] = n; other[c] = 1; queue[tail++] = c; } }
    for (const c of full) if (seen[c] !== n) seen[c] = n;
    for (let far = 0, left = 1; head < tail && found < 0 && left; far++) {
      left = 0; // (places of its own on the next round)
      for (const end = tail; head < end; ) {
        const c = queue[head++], not = other[c];
        if (far && (state[c] === TODO || state[c] === WALL) && !done.has(c) && (not || ok(far))) {
          const p = this.patchNo(c);
          if (not) { if (!taken.has(p)) this.kept = true; }
          else if (p === own && far <= STAY) { found = c; break; }
          else if (!taken.has(p)) { found = c; break; }
          else if (close < 0 && far <= NEAR) close = c;
        }
        if (state[c] !== WALL) for (let d = 0; d < 6; d++) {
          const o = this.beside(c, d);
          if (o < 0 || seen[o] === n || !state[o]) continue;
          seen[o] = n; came[o] = d; other[o] = not; queue[tail++] = o;
          if (!not) left++;
        }
      }
    }
    const c = found >= 0 ? found : close;
    if (c < 0) return null;
    const dirs = [];
    for (let o = c; o !== start; o = this.beside(o, OPP[came[o]])) dirs.push(came[o]);
    dirs.reverse();
    return { c, patch: this.patchNo(c), last: dirs.pop(), dirs };
  }
}

module.exports = { Sweep };

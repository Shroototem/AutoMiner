// Small things several files need.
"use strict";
const AIR = "minecraft:air";
const UP = 4, DOWN = 5; // directions (0-3: north, east, south, west)
const cs = (x, y, z) => `${x},${y},${z}`; // a block's key in sets and maps
const dist3 = (ax, ay, az, bx, by, bz) => Math.abs(ax - bx) + Math.abs(ay - by) + Math.abs(az - bz);
// A fluid's level: 0 = a source, 1-7 = flowing (higher is further from its source), 8 = falling full, 9-15 = falling partial (8 + 1..7). Undefined for everything else.
const LAVA = "minecraft:lava", WATER = "minecraft:water", BUBBLE = "minecraft:bubble_column", FLUID = /:(water|lava|oil|fuel|cryo_fuel)$/;
const fluidLevel = (name, state) => (state && Number.isInteger(state.level) && state.level >= 0 && FLUID.test(name) ? Math.min(state.level, 15) : undefined);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

module.exports = { AIR, LAVA, WATER, BUBBLE, UP, DOWN, cs, dist3, fluidLevel, sleep };

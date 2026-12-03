/**
 * Backlash (docs/PSPACE-PLAN.md, "A tiny instance", join 3): where a queen can go once it has
 * strayed into the other side's corridors. A corridor is hostile only to its own side's queen: the
 * wall pieces that take a black queen on a lost square are White's, so a white queen there is safe.
 * `reach` walks a queen from a start square, stopping only on empty squares where the other side
 * cannot take it at once, and returns every square it reaches with its shortest route.
 *
 *   node scripts/gadgets/backlash.mjs     # C on the parted controller, and on the region stacked on it
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_PARTED_ROWS, CONTROLLER_PARTED_LAYOUT, CONTROLLER_PARTED_LEGS, legal, variant } from './controller.mjs';
import { buildEntry } from './entry.mjs';

const key = ([x, y]) => `${x},${y}`;
const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };

/**
 * Squares a queen of `side` ('w' or 'b') reaches from `start` by quiet moves, stopping only where
 * the other side cannot capture it at once. `over` changes the board first (the start square is
 * emptied); `deadly` lists squares to treat as lost anyway. Returns a Map from each square reached
 * to the square it was reached from (null for the start).
 */
export function reach(rows, side, start, { over = {}, deadly = [] } = {}) {
  const base = variant(rows, { ...over, [start]: '.' });
  const Q = side === 'w' ? 'Q' : 'q', other = side === 'w' ? 'b' : 'w';
  const dead = new Set(deadly);
  const from = new Map([[start, null]]), queue = [start];
  while (queue.length) {
    const s = queue.shift();
    for (const m of legal(variant(base, { [s]: Q }), side).map(parse)) {
      if (m.from !== s || m.cap || from.has(m.to) || dead.has(m.to)) continue;
      if (legal(variant(base, { [m.to]: Q }), other).map(parse).some(r => r.cap && r.to === m.to)) continue;
      from.set(m.to, s);
      queue.push(m.to);
    }
  }
  return from;
}

/** The route to `sq` in a map returned by `reach` (start first), or null. */
export function route(from, sq) {
  if (!from.has(sq)) return null;
  const out = [];
  for (let t = sq; t; t = from.get(t)) out.unshift(t);
  return out;
}

/**
 * White's queen C once Black's queen Q has left the parted controller (Q off the board): which of
 * Q's corridor squares it reaches, unset and set, on the controller alone and with the region on
 * top (`buildEntry`).
 */
export function cAfterQ() {
  const L = CONTROLLER_PARTED_LAYOUT;
  const gone = { [key(L.h)]: '.' }, set = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const qSquares = [key(L.eT), key(L.eF), '13,13', CONTROLLER_PARTED_LEGS.notV.stop, CONTROLLER_PARTED_LEGS.v.stop, ...CONTROLLER_PARTED_LEGS.notV.leg, ...CONTROLLER_PARTED_LEGS.v.leg];
  const out = {};
  for (const [name, st] of [['unset', gone], ['set', { ...gone, ...set }]]) {
    const r = reach(CONTROLLER_PARTED_ROWS, 'w', key(L.c), { over: st });
    out[name] = { reached: qSquares.filter(s => r.has(s)), of: qSquares.length };
  }
  const E = buildEntry();
  const r = reach(E.rows, 'w', key(L.c), { over: gone });
  out.region = {
    above: [...r.keys()].filter(s => +s.split(',')[1] >= CONTROLLER_PARTED_ROWS.length).length,
    island: route(r, E.isl.notV), clause: route(r, E.cisl.notV),
  };
  return out;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const o = cAfterQ();
  for (const st of ['unset', 'set']) console.log(`${st}: C reaches ${o[st].reached.length} of Q's ${o[st].of} corridor squares on the parted controller`);
  const moves = (p) => (p ? `${p.length - 1} moves (${p.join(' > ')})` : 'never');
  console.log(`with the region on top: ${o.region.above} squares above the controller, the not-v island in ${moves(o.region.island)}, its clause island in ${moves(o.region.clause)}`);
}

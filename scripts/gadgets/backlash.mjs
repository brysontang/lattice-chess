/**
 * Backlash (docs/PSPACE-PLAN.md, "A tiny instance", join 3): where a queen can go once it has
 * strayed into the other side's corridors. A corridor is hostile only to its own side's queen: the
 * wall pieces that take a black queen on a lost square are White's, so a white queen there is safe.
 * `reach` walks a queen from a start square, stopping only on empty squares where the other side
 * cannot take it at once, and returns every square it reaches with its shortest route.
 *
 *   node scripts/gadgets/backlash.mjs     # C on the parted controller, and on the region stacked on it;
 *                                         # C on the staircase layouts with their gates;
 *                                         # blocking on the controller with both turns
 *
 * `blocking` (docs/PSPACE-PLAN.md, "Blocking"): once set, a queen standing on its exit shuts the
 * other one in at home, and a queen that has stepped out first keeps the other off its route.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_PARTED_ROWS, CONTROLLER_PARTED_LAYOUT, CONTROLLER_PARTED_LEGS, CONTROLLER_V_ROWS, CONTROLLER_V_LEGS, legal, variant } from './controller.mjs';
import { buildEntry, PARTED_ENTRY, V_ENTRY, CONSTANT_ENTRY } from './entry.mjs';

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

/**
 * C (White's queen) once Q has gone, on a controller with the region on top (`E` from `buildEntry`),
 * unset and (unless the controller is a constant) set: how many squares of the region it reaches,
 * its shortest route to each route's island and clause island (null for never), and the captures it
 * could make from a square it reaches without being taken back at once (`safeCaptures`).
 */
export function cOnEntry(E) {
  const L = E.ctrl.L, out = {};
  const states = [['unset', {}], ...(E.ctrl.constant ? [] : [['set', { [key(L.p0)]: '.', [key(L.p1)]: 'P' }]])];
  for (const [name, st] of states) {
    const over = { [key(L.h)]: '.', ...st };
    const r = reach(E.rows, 'w', key(L.c), { over });
    const region = [...r.keys()].filter(s => +s.split(',')[1] >= E.bottom);
    const base = variant(E.rows, { ...over, [key(L.c)]: '.' });
    const safeCaptures = [];
    for (const s of region) {
      for (const m of moves(variant(base, { [s]: 'Q' }), 'w', s)) if (m.cap && !m.lost) safeCaptures.push(`${s}x${m.to}`);
    }
    const isl = Object.fromEntries(E.names.map(n => [n, { island: route(r, E.isl[n]), clause: route(r, E.cisl[n]) }]));
    out[name] = { region: region.length, highest: region.reduce((a, b) => (+b.split(',')[1] > +a.split(',')[1] ? b : a), region[0] ?? null), isl, safeCaptures };
  }
  return out;
}

/** A queen's moves from `from`, each with whether the other side can take it there at once. */
export function moves(rows, side, from) {
  const Q = side === 'w' ? 'Q' : 'q', other = side === 'w' ? 'b' : 'w';
  return legal(rows, side).map(parse).filter(m => m.from === from).map(m => {
    const r = variant(rows, { [from]: '.', [m.to]: Q });
    return { to: m.to, cap: m.cap, lost: legal(r, other).map(parse).some(x => x.cap && x.to === m.to) };
  });
}

/**
 * Blocking on CONTROLLER_V_ROWS, set: the squares a queen at home can still reach safely in one
 * move once the other queen stands on its exit (`shut`), and the squares a queen reaches from
 * home, stopping only where it is safe, while the other one waits on a square of its route
 * (`kept`: eT and the corner for Q, p0 and C's turn for C).
 */
export function blocking() {
  const L = CONTROLLER_PARTED_LAYOUT, rows = CONTROLLER_V_ROWS;
  const h = key(L.h), c = key(L.c), p0 = key(L.p0), eT = key(L.eT), corner = CONTROLLER_V_LEGS.v.corner;
  const SET = { [p0]: '.', [key(L.p1)]: 'P' };
  const safe = (b, side, from) => moves(b, side, from).filter(m => !m.lost).map(m => m.to).sort();
  const shut = {
    'C on p0': safe(variant(rows, { ...SET, [c]: '.', [p0]: 'Q' }), 'b', h),
    'Q on eT': safe(variant(rows, { ...SET, [h]: '.', [eT]: 'q' }), 'w', c),
  };
  const kept = {};
  for (const [name, at] of [['Q on eT', eT], ['Q on the corner', corner]]) kept[name] = [...reach(rows, 'w', c, { over: { ...SET, [h]: '.', [at]: 'q' } }).keys()];
  for (const [name, at] of [['C on p0', p0], ['C on its turn', '7,7']]) kept[name] = [...reach(rows, 'b', h, { over: { ...SET, [c]: '.', [at]: 'Q' } }).keys()];
  return { shut, kept };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const o = cAfterQ();
  for (const st of ['unset', 'set']) console.log(`${st}: C reaches ${o[st].reached.length} of Q's ${o[st].of} corridor squares on the parted controller`);
  const count = (p) => (p ? `${p.length - 1} moves (${p.join(' > ')})` : 'never');
  console.log(`with the region on top: ${o.region.above} squares above the controller, the not-v island in ${count(o.region.island)}, its clause island in ${count(o.region.clause)}`);
  for (const [label, ctrl] of [['parted', PARTED_ENTRY], ['both turns', V_ENTRY], ['constant', CONSTANT_ENTRY]]) {
    const c = cOnEntry(buildEntry(ctrl, { stair: true }));
    for (const [st, v] of Object.entries(c)) {
      const isl = Object.entries(v.isl).map(([n, w]) => `${n} island ${count(w.island)}, clause island ${count(w.clause)}`).join('; ');
      console.log(`staircase with gates, ${label}, ${st}: C reaches ${v.region} squares of the region (highest ${v.highest}); ${isl}; safe captures ${v.safeCaptures.join(' ') || 'none'}`);
    }
  }
  const b = blocking();
  for (const [k, v] of Object.entries(b.shut)) console.log(`${k}: the other queen at home can only go safely to ${v.join(' ')}`);
  for (const [k, v] of Object.entries(b.kept)) console.log(`${k}: the other queen reaches ${v.join(' ')}`);
}

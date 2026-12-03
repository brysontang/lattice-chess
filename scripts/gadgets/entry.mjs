/**
 * A controller's literal channels into the crossing region (docs/PSPACE-PLAN.md, "A tiny
 * instance", join 3). The region (`buildGrid` ending in White's wall, `bottom`) stands on top of
 * the controller's board, its files six apart, one of them the file a channel comes up. Each
 * channel's file runs on up into the region to an island on its own literal diagonal, and the
 * diagonal on to an island on a clause file.
 *
 *   node scripts/gadgets/entry.mjs [--v | --constant] [--show]   # build it and check it with the JS engine
 *
 * With --v, the controller with both turns and both routes (V_ENTRY); without, the parted
 * controller with its not-v route. --show prints the board instead.
 *
 * A route from the controller: the exit, one stop where the channel turns into its file, the
 * island on the literal diagonal, the island on the clause file, then up the clause file. That is
 * 2 moves from the exit to the literal's island and 3 to the clause island, for every channel.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_PARTED_ROWS, CONTROLLER_PARTED_LAYOUT, CONTROLLER_PARTED_LEGS, CONTROLLER_V_ROWS, CONTROLLER_V_LEGS, CONSTANT_ROWS, checkMerged, legal, variant } from './controller.mjs';
import { buildGrid, queenDistance, cleanCapture } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);
const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };

/** The squares where a gadget's board differs from its plain walls (kings left out). */
function diff(rows, background) {
  const N = rows.length, out = {};
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const c = rows[N - 1 - y][x];
      if ('Kk'.includes(c)) continue;
      if (c !== background(x, y)) out[key([x, y])] = c;
    }
  }
  return out;
}

/**
 * The parted controller with its not-v route. `routes` names, for each channel, the state that
 * opens it, its exit, the stop where it turns into its file, and the file. `channel` lists the
 * controller's own corridor squares (exits, first stops, legs), where a queen may also go back.
 */
export const PARTED_ENTRY = {
  rows: CONTROLLER_PARTED_ROWS,
  L: CONTROLLER_PARTED_LAYOUT,
  routes: { notV: { state: 'unset', exit: 'eF', stop: '13,14', x: 13 } },
  channel: ['12,12', '12,13', '13,13', '13,14', '14,14', '14,15', ...CONTROLLER_PARTED_LEGS.notV.leg, ...CONTROLLER_PARTED_LEGS.v.leg],
};

/**
 * The controller with both turns (`CONTROLLER_V_ROWS`, 30 x 30) and both routes: the not-v channel
 * as above, and the v channel from eT up its diagonal to the corner (19,19) and up the file x = 19.
 * `opts` are the layout's defaults for `buildEntry`: the region starts above the larger controller.
 */
export const V_ENTRY = {
  rows: CONTROLLER_V_ROWS,
  L: CONTROLLER_PARTED_LAYOUT,
  routes: {
    notV: { state: 'unset', exit: 'eF', stop: '13,14', x: 13 },
    v: { state: 'set', exit: 'eT', stop: CONTROLLER_V_LEGS.v.corner, x: 19 },
  },
  channel: ['12,12', '12,13', '13,13', '13,14', '14,14', '14,15', CONTROLLER_V_LEGS.v.corner, ...CONTROLLER_V_LEGS.notV.leg, ...CONTROLLER_V_LEGS.v.leg],
  opts: { N: 112, lo: 44, bottom: 32 },
};

/**
 * The controller in the bottom left corner of an N x N board, Black's wall up to its seam and
 * White's wall above, and the region on top: files every six columns from c0 (each route's file
 * among them) starting at row `bottom`, one literal diagonal per route D apart, the lowest y = x + lo
 * for the first route, and islands where each route's file meets its diagonal and where the
 * clause file x = clause meets each diagonal. Each route's file runs on down from the region to
 * its stop. Returns { rows, N, names, isl, cisl, corridors, clash, ctrl }: islands per route, and
 * the squares where the region would have run into the controller (none, for a usable layout).
 * `ctrl.opts` can give the layout other defaults.
 */
/** The unset constant with the region on top: only its not-v channel comes up (`checkConstant`). */
export const CONSTANT_ENTRY = { ...V_ENTRY, rows: CONSTANT_ROWS, constant: true, routes: { notV: V_ENTRY.routes.notV } };

export function buildEntry(ctrl = PARTED_ENTRY, opts = {}) {
  const { N = 96, lo = 40, D = 21, bottom = 24, c0 = 1, clause = 37 } = { ...ctrl.opts, ...opts };
  const seam = ctrl.L.p0[1] + 1;
  const names = Object.keys(ctrl.routes);
  const diags = names.map((_, k) => lo + D * (names.length - 1 - k));
  const o = Object.fromEntries(names.map((n, k) => [n, diags[names.length - 1 - k]]));
  const isl = Object.fromEntries(names.map(n => [n, [ctrl.routes[n].x, ctrl.routes[n].x + o[n]]]));
  const cisl = Object.fromEntries(names.map(n => [n, [clause, clause + o[n]]]));
  const files = [];
  for (let a = c0; a < N - 2; a += 6) files.push(a);
  for (const n of names) if (!files.includes(ctrl.routes[n].x)) throw new Error(`${n}: file ${ctrl.routes[n].x} is not a file of the region`);
  const grid = buildGrid({ N, files, diags, yb: seam - 1, islands: [...Object.values(isl), ...Object.values(cisl)], bottom });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  const plain = (x, y) => (y >= seam ? 'P' : 'p');
  const clash = [];
  for (const [k, v] of Object.entries(diff(ctrl.rows, plain))) {
    const [x, y] = sq(k);
    if (g[y][x] !== plain(x, y)) clash.push(k);
    g[y][x] = v;
  }
  const cut = [];
  for (const n of names) {
    const { stop, x } = ctrl.routes[n];
    for (let y = sq(stop)[1] + 1; y < bottom; y++) { cut.push(key([x, y])); g[y][x] = '.'; }
  }
  g[N - 1][0] = 'P';           // White's king: away from the file at x = 1
  g[N - 1][4] = 'K';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const keys = (m) => Object.fromEntries(Object.entries(m).map(([n, s]) => [n, key(s)]));
  return { rows, N, names, isl: keys(isl), cisl: keys(cisl), corridors: new Set([...grid.corridors, ...cut, ...(ctrl.channel ?? [])]), clash, ctrl };
}

/**
 * A black queen on each of `route`, in state `st` with Q gone from home and C on the clock square:
 * either lost at once (with `answerable`, also to a capture Black can answer, as where a file
 * passes a seam of the region), or a proper stop: safe, White can only move C or the flip pawn,
 * and Black only the queen, along the corridors or where it is lost at once.
 */
export function checkRoute(rows, L, st, route, corridors, { answerable = true } = {}) {
  const errs = [];
  const h = key(L.h), c = key(L.c), Ek = key(L.E), F = key(L.p0);
  const at = (s) => variant(rows, { ...st, [h]: '.', [c]: '.', [Ek]: 'Q', [s]: 'q' });
  const lostAt = (r, s) => cleanCapture(r, 'w', s) || (answerable && legal(r, 'w').map(parse).some(m => m.to === s));
  const stops = [], loose = [];
  for (const s of route) {
    const r1 = at(s);
    if (lostAt(r1, s)) { if (!cleanCapture(r1, 'w', s)) loose.push(s); continue; }
    stops.push(s);
    for (const m of legal(r1, 'w').map(parse)) if (m.from !== Ek && m.from !== F) errs.push(`queen on ${s}: White ${m.from}-${m.to}`);
    for (const m of legal(r1, 'b').map(parse)) {
      if (m.from !== s) { errs.push(`queen on ${s}: Black ${m.from}-${m.to}`); continue; }
      if (!m.cap && corridors.has(m.to)) continue;
      if (!lostAt(variant(r1, { [s]: '.', [m.to]: 'q' }), m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
    }
  }
  return { errs, stops, loose };
}

/**
 * Engine check of a controller with the region on top: the controller's scenarios hold in place
 * (which also keeps the region's walls still); for each route, every square from its stop up its
 * file to its island, along its diagonal to the clause island and up the clause file is lost or a
 * proper stop (`checkRoute`), the islands among the stops; from its exit a queen reaches its island
 * in 2 moves and its clause island in 3, and every other route's islands only later (in at least 3
 * and 4). Returns the failures, with `info` per route.
 */
export function checkEntry(E = buildEntry()) {
  const { rows, ctrl, names, N } = E;
  const L = ctrl.L;
  const errs = [];
  if (E.clash.length) errs.push(`the region runs into the controller at ${E.clash.join(' ')}`);
  errs.push(...checkMerged(rows, L, { relaxed: true, captures: true, clean: false, constant: !!ctrl.constant }).map(e => `controller: ${e}`));
  const SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  errs.info = {};
  for (const n of names) {
    const R = ctrl.routes[n], st = R.state === 'set' ? SET : {};
    const [ix, iy] = sq(E.isl[n]), [cx, cy] = sq(E.cisl[n]);
    const route = [];
    for (let y = sq(R.stop)[1] + 1; y <= iy; y++) route.push(key([R.x, y]));
    for (let t = 1; ix + t <= cx; t++) route.push(key([ix + t, iy + t]));
    for (let y = cy + 1; y <= N - 2; y++) route.push(key([cx, y]));
    const r = checkRoute(rows, L, st, route, E.corridors);
    errs.push(...r.errs.map(e => `${n}: ${e}`));
    for (const s of [E.isl[n], E.cisl[n]]) if (!r.stops.includes(s)) errs.push(`${n}: the island ${s} is no stop`);
    const away = variant(rows, { ...st, [key(L.h)]: '.', [key(L.c)]: '.', [key(L.E)]: 'Q' });
    const d = (from, to, max = 6) => queenDistance(away, from, [to], max);
    const ex = key(L[R.exit]);
    const info = { stops: r.stops, answerable: r.loose, island: d(ex, E.isl[n]), clause: d(ex, E.cisl[n]), others: names.filter(m => m !== n).map(m => [m, d(ex, E.isl[m]), d(ex, E.cisl[m])]) };
    errs.info[n] = info;
    if (info.island !== 2) errs.push(`${n}: from ${ex} to its island takes ${info.island} moves, not 2`);
    if (info.clause !== 3) errs.push(`${n}: from ${ex} to its clause island takes ${info.clause} moves, not 3`);
    for (const [m, a, b] of info.others) if (a < 3 || b < 4) errs.push(`${n}: from ${ex}, ${m}'s islands take only ${a} and ${b} moves`);
  }
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const E = buildEntry(process.argv.includes('--constant') ? CONSTANT_ENTRY : process.argv.includes('--v') ? V_ENTRY : PARTED_ENTRY);
  if (process.argv.includes('--show')) console.log(E.rows.join('\n'));
  else {
    const errs = checkEntry(E);
    for (const [n, i] of Object.entries(errs.info)) console.log(`${n}: stops ${i.stops.join(' ')}; answerable ${i.answerable.join(' ') || 'none'}; ${i.island} moves to its island, ${i.clause} to its clause island`);
    console.log(errs.length ? `FAIL entry (${E.N} x ${E.N})\n  ${errs.join('\n  ')}` : `OK   entry (${E.N} x ${E.N}): the controller holds with the region on top, and each route reaches its island in 2 moves from its exit and its clause island in 3`);
    if (errs.length) process.exitCode = 1;
  }
}

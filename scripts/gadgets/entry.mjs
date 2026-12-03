/**
 * A controller's literal channels into the crossing region (docs/PSPACE-PLAN.md, "A tiny
 * instance", join 3). The region (`buildGrid` ending in White's wall, `bottom`) stands on top of
 * the controller's board, its files six apart, one of them the file a channel comes up. Each
 * channel's file runs on up into the region to an island on its own literal diagonal, and the
 * diagonal on to an island on a clause file.
 *
 *   node scripts/gadgets/entry.mjs [--v | --constant] [--stair] [--show]   # build it and check it with the JS engine
 *
 * With --v, the controller with both turns and both routes (V_ENTRY); without, the parted
 * controller with its not-v route. --stair builds the staircase layout, with a gate at each
 * route's island (`ISLAND_GATE`), and also walks C once Q has gone. --show prints the board instead.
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
 * `ctrl.opts` can give the layout other defaults. `above` adds diagonals over the routes' (such as
 * the coup de grace's), `strict` crossings that get the strict patch and `islands` more islands.
 */
/** The unset constant with the region on top: only its not-v channel comes up (`checkConstant`). */
export const CONSTANT_ENTRY = { ...V_ENTRY, rows: CONSTANT_ROWS, constant: true, routes: { notV: V_ENTRY.routes.notV } };

/**
 * The island gate (docs/PSPACE-PLAN.md, "Backlash, measured"): the 7 x 7 window around a route's
 * island on the staircase layout, where the route's file ends and its diagonal starts, found by z3
 * (`grid_patch.py --gate --answerable`, margin 3), as [dx, dy, piece] from the island with its
 * corridor squares left out. The island is a stop for a black queen, the black pawn on (-1, 1)
 * takes a white queen there, and a white queen on the file below leaves it only where Black takes
 * it. Rows dy = 3 down to -3, dx = -3 to 3, with _ for the corridors:
 *   B P B P R P _
 *   P P p P P _ p
 *   P . p . _ p P
 *   P p P _ p p b
 *   . P p _ p b .
 *   B . P _ p . p
 *   R B P _ P b P
 */
export const ISLAND_GATE = [[-3, 3, 'B'], [-2, 3, 'P'], [-1, 3, 'B'], [0, 3, 'P'], [1, 3, 'R'], [2, 3, 'P'], [-3, 2, 'P'], [-2, 2, 'P'], [-1, 2, 'p'], [0, 2, 'P'], [1, 2, 'P'], [3, 2, 'p'], [-3, 1, 'P'], [-2, 1, '.'], [-1, 1, 'p'], [0, 1, '.'], [2, 1, 'p'], [3, 1, 'P'], [-3, 0, 'P'], [-2, 0, 'p'], [-1, 0, 'P'], [1, 0, 'p'], [2, 0, 'p'], [3, 0, 'b'], [-3, -1, '.'], [-2, -1, 'P'], [-1, -1, 'p'], [1, -1, 'p'], [2, -1, 'b'], [3, -1, '.'], [-3, -2, 'B'], [-2, -2, '.'], [-1, -2, 'P'], [1, -2, 'p'], [2, -2, '.'], [3, -2, 'p'], [-3, -3, 'R'], [-2, -3, 'B'], [-1, -3, 'P'], [1, -3, 'P'], [2, -3, 'b'], [3, -3, 'P']];

/**
 * With `stair`, the staircase layout (docs/PSPACE-PLAN.md, "Backlash, measured"): the leftmost
 * route's diagonal lies highest, and each route's diagonal starts at its island. Left of the
 * route's file, its diagonal and the band below it become White's wall, so no route's file crosses
 * another route's diagonal. The file ends at its island: White's wall above it, and where the file
 * runs on beside the walls of a band (as above a lower route), a white bishop caps the wall and the
 * file above stays a dead end of the region. Each island gets `ISLAND_GATE`.
 */
export function buildEntry(ctrl = PARTED_ENTRY, opts = {}) {
  const { N = 96, lo = 40, D = 21, bottom = 24, c0 = 1, clause = 37, stair = false, above = [], strict = [], islands = [] } = { ...ctrl.opts, ...opts };
  const seam = ctrl.L.p0[1] + 1;
  const names = Object.keys(ctrl.routes);
  const diags = names.map((_, k) => lo + D * (names.length - 1 - k));
  const order = stair ? [...names].sort((a, b) => ctrl.routes[a].x - ctrl.routes[b].x) : [...names].reverse();
  const o = Object.fromEntries(order.map((n, k) => [n, diags[k]]));
  const isl = Object.fromEntries(names.map(n => [n, [ctrl.routes[n].x, ctrl.routes[n].x + o[n]]]));
  const cisl = Object.fromEntries(names.map(n => [n, [clause, clause + o[n]]]));
  const files = [];
  for (let a = c0; a < N - 2; a += 6) files.push(a);
  for (const n of names) if (!files.includes(ctrl.routes[n].x)) throw new Error(`${n}: file ${ctrl.routes[n].x} is not a file of the region`);
  const grid = buildGrid({ N, files, diags: [...above, ...diags], yb: seam - 1, islands: [...Object.values(isl), ...Object.values(cisl), ...islands], strict, bottom });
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
  const gone = new Set();
  if (stair) {
    const fileSet = new Set(files), white = (x, y) => 'PBR'.includes(g[y][x]);
    for (const n of names) {
      const a = ctrl.routes[n].x, j = diags.indexOf(o[n]);
      for (let y = bottom; y <= N - 2; y++) {
        for (let x = 0; x < a; x++) {
          const t = y - x;
          if (fileSet.has(x) || t > o[n] || (j < diags.length - 1 && t <= diags[j + 1])) continue;
          if (t === o[n]) gone.add(key([x, y]));
          g[y][x] = 'P';
        }
      }
    }
    for (const n of names) {
      const a = ctrl.routes[n].x, h = isl[n][1];
      let top = h + 4;
      while (top <= N - 2 && white(a - 1, top) && white(a + 1, top)) top++;
      const cap = top > N - 2 ? N - 1 : top - 2;
      if (cap < h + 4) throw new Error(`${n}: no room for White's wall above the island ${key(isl[n])}`);
      for (let y = h + 1; y <= Math.min(cap, N - 2); y++) { gone.add(key([a, y])); g[y][a] = y === cap ? 'B' : 'P'; }
      for (const [dx, dy, c] of ISLAND_GATE) g[h + dy][a + dx] = c;
    }
  }
  g[N - 1][0] = 'P';           // White's king: away from the file at x = 1
  g[N - 1][4] = 'K';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const keys = (m) => Object.fromEntries(Object.entries(m).map(([n, s]) => [n, key(s)]));
  const corridors = new Set([...grid.corridors, ...cut, ...(ctrl.channel ?? [])].filter(s => !gone.has(s)));
  return { rows, N, bottom, names, isl: keys(isl), cisl: keys(cisl), corridors, clash, ctrl };
}

/**
 * A black queen on each of `route`, in state `st` with Q gone from home and C on the clock square:
 * either lost at once (with `answerable`, also to a capture Black can answer, as where a file
 * passes a seam of the region), or a proper stop: safe, White can only move C or the flip pawn,
 * and Black only the queen, along the corridors or where it is lost at once. `ignore(move)` leaves
 * out moves that do not concern the route (those other gadgets already have).
 */
export function checkRoute(rows, L, st, route, corridors, { answerable = true, ignore = () => false } = {}) {
  const errs = [];
  const h = key(L.h), c = key(L.c), Ek = key(L.E), F = key(L.p0);
  const at = (s) => variant(rows, { ...st, [h]: '.', [c]: '.', [Ek]: 'Q', [s]: 'q' });
  const lostAt = (r, s) => cleanCapture(r, 'w', s) || (answerable && legal(r, 'w').map(parse).some(m => m.to === s));
  const stops = [], loose = [];
  for (const s of route) {
    const r1 = at(s);
    if (lostAt(r1, s)) { if (!cleanCapture(r1, 'w', s)) loose.push(s); continue; }
    stops.push(s);
    for (const m of legal(r1, 'w').filter(m => !ignore(m)).map(parse)) if (m.from !== Ek && m.from !== F) errs.push(`queen on ${s}: White ${m.from}-${m.to}`);
    for (const m of legal(r1, 'b').filter(m => !ignore(m)).map(parse)) {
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
 * and 4). Returns the failures, with `info` per route. With `controller` false the controller's
 * scenarios are left to the caller (a controller with clock legs has its own check).
 */
export function checkEntry(E = buildEntry(), { controller = true } = {}) {
  const { rows, ctrl, names, N } = E;
  const L = ctrl.L;
  const errs = [];
  if (E.clash.length) errs.push(`the region runs into the controller at ${E.clash.join(' ')}`);
  if (controller) errs.push(...checkMerged(rows, L, { relaxed: true, captures: true, clean: false, constant: !!ctrl.constant }).map(e => `controller: ${e}`));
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
  const E = buildEntry(process.argv.includes('--constant') ? CONSTANT_ENTRY : process.argv.includes('--v') ? V_ENTRY : PARTED_ENTRY, { stair: process.argv.includes('--stair') });
  if (process.argv.includes('--show')) console.log(E.rows.join('\n'));
  else {
    const errs = checkEntry(E);
    for (const [n, i] of Object.entries(errs.info)) console.log(`${n}: stops ${i.stops.join(' ')}; answerable ${i.answerable.join(' ') || 'none'}; ${i.island} moves to its island, ${i.clause} to its clause island`);
    console.log(errs.length ? `FAIL entry (${E.N} x ${E.N})\n  ${errs.join('\n  ')}` : `OK   entry (${E.N} x ${E.N}): the controller holds with the region on top, and each route reaches its island in 2 moves from its exit and its clause island in 3`);
    if (errs.length) process.exitCode = 1;
  }
}

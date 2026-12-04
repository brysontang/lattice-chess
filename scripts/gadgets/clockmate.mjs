/**
 * A clock from its clock square E to mate (docs/PSPACE-PLAN.md, "Clocks"), on one board. Black's:
 * - the controller with both clock legs (`CONTROLLER_CLOCK_ROWS`) in the bottom left corner;
 * - Black's route on up x - y = 5 through its delay line to its corner Z and up the file x = Z.x
 *   (`blackRoute` in clockroute.mjs);
 * - the crossing region on top (`buildEntry`), with the controller's literal routes (`V_ENTRY`, on
 *   the staircase layout). The clock's file is one of the region's files and crosses both literal
 *   diagonals strictly (`STRICT` in crossing.mjs), so no literal queen can step onto it;
 * - over them one more diagonal, the coup de grace, which the clock's file crosses at an island,
 *   the junction, with White's king at its top end (`CDG_CORNER` in cdg.mjs). The region's other
 *   files cross it strictly, so that no queen of the region steps onto it from them: in the full
 *   layout they end at their altars below it, and only clock files and altar exits reach it.
 *
 * White's (`buildWhiteClockMate`): the controller on top, White's route down x + y = 20 to its
 * corner and down its file (`whiteRoute`), and under them White's region, Black's kind of region
 * turned half round with the colours swapped (as `mirror` turns a controller into Black's), with
 * the coup de grace and Black's king at the bottom. It holds no routes of this controller: its
 * literal diagonals are other controllers'.
 *
 *   node scripts/gadgets/clockmate.mjs [n] [--white] [--routes] [--show]   # build it and check it with the JS engine
 *
 * --routes also checks the literal routes on Black's board (`checkEntry`), which takes longer.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_CLOCK_ROWS, clockLeg, clockWatchers, exploreClock } from './clock.mjs';
import { blackRoute, whiteRoute, nextFile, controllerWindow } from './clockroute.mjs';
import { CDG_CORNER } from './cdg.mjs';
import { V_ENTRY, buildEntry, checkEntry } from './entry.mjs';
import { CONTROLLER_PARTED_LAYOUT, checkControllerV, legal, mirror, variant } from './controller.mjs';
import { buildGrid, cleanCapture, queenDistance, stepsAcross } from './crossing.mjs';
import { load } from './race.mjs';

const key = (x, y) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { piece: mm[1], from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];
const swap = (p) => (p === '.' ? '.' : p === p.toUpperCase() ? p.toLowerCase() : p.toUpperCase());
const M = CONTROLLER_CLOCK_ROWS.length;

/** White's king on (kx, kx + o), just past the coup de grace's top end, as in buildCdg: the diagonal is wall from the king on. */
function putKing(set, files, N, kx, o) {
  for (let x = kx; x + o <= N - 1; x++) if (!files.includes(x)) set(x, x + o, 'P');
  set(kx, kx + o, 'K');
  for (const [dx, dy, c] of CDG_CORNER) set(kx + dx, kx + o + dy, c);
}

/**
 * The board: nb delay pieces on Black's clock (any nb >= 4), the region's files starting at row
 * `bottom` (above the clock's corner; by default row 42, or higher where the corner needs it), the
 * literal diagonals lo and lo + D (by default lo = bottom + 12, as in `V_ENTRY`), the coup de
 * grace's diagonal lo + 2D, White's king on it 4 columns right of the clock's file. Returns { side,
 * n, rows, N, B (the controller's row: 0), E (buildEntry's result), spec (the clock's leg), L,
 * watchers and gaps (for `exploreClock`), entry (the clock file's first square in the region), Z
 * (the corner), file (the clock's file from Z up), strict (where the clock's file crosses the
 * literal diagonals), cdgStrict (where the other files cross the coup de grace's), diagonal (its
 * live squares), J (the junction), K (White's king), region (what `checkRegion` checks) }.
 */
export function buildClockMate({ nb = 4, bottom, lo, D = 21, N, stair = true } = {}) {
  const sb = 27 + (nb % 2), zx = nextFile(sb + nb + 7), zy = zx - 5;
  // by default the region starts on row 42, or higher by an even number of rows where the corner needs it
  bottom ??= 42 + 2 * Math.ceil(Math.max(0, zy + 4 - 42) / 2);
  lo ??= bottom + 12;
  const o = lo + 2 * D, kx = zx + 4;
  N ??= kx + o + 3;
  if (bottom < zy + 4) throw new Error(`the region must start above the clock's corner (row ${zy + 4} or higher)`);
  const route = blackRoute({ n: nb, sb, zx, top: bottom - 2 });
  // the controller's board grown to N x N, with Black's route on it
  const M = CONTROLLER_CLOCK_ROWS.length;
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, () => (y >= 12 ? 'P' : 'p')));
  for (let y = 0; y < M; y++) for (let x = 0; x < M; x++) g[y][x] = CONTROLLER_CLOCK_ROWS[M - 1 - y][x];
  for (const [k, p] of route.m) { const [x, y] = sqOf(k); if (x < N && y < N) g[y][x] = p; }
  const ctrlRows = g.map(r => r.join('')).reverse();
  const files = []; for (let a = 1; a < N - 2; a += 6) files.push(a);
  const strict = [lo + D, lo].map(t => [zx, zx + t]);
  // (the patch reaches 3 columns left: the file x = 1, which no queen reaches, keeps its plain crossing)
  const cdgStrict = files.filter(a => a >= 3 && a < zx).map(a => [a, a + o]);
  const J = [zx, zx + o];
  const E = buildEntry({ ...V_ENTRY, rows: ctrlRows }, { N, lo, D, bottom, stair, above: [o], strict: [...strict, ...cdgStrict], islands: [J] });
  const out = E.rows.map(r => [...r]);
  const set = (x, y, c) => { out[N - 1 - y][x] = c; };
  // the clock's file runs on up into the region, through the bishop under the region's file
  set(zx, bottom - 1, '.');
  // White's king at the coup de grace's top end (buildEntry's goes)
  set(4, N - 1, 'P');
  putKing(set, files, N, kx, o);
  const rows = out.map(r => r.join(''));
  const file = [], diagonal = [];
  for (let y = zy + 1; y <= N - 2; y++) file.push(key(zx, y));
  for (let x = 0; x < kx; x++) if (rows[N - 1 - x - o]?.[x] === '.') diagonal.push(key(x, x + o));
  const keys = (l) => l.map(([x, y]) => key(x, y));
  const Z = key(zx, zy), Jk = key(...J), K = key(kx, kx + o);
  return {
    side: 'b', n: nb, rows, N, B: 0, E: { ...E, rows }, spec: route.spec, L: CONTROLLER_PARTED_LAYOUT,
    watchers: clockWatchers().b, gaps: ['13,10'], entry: key(zx, bottom),
    Z, file, strict: keys(strict), cdgStrict: keys(cdgStrict), diagonal, J: Jk, K, bottom,
    // the region as the clock's side sees it, as Black's (here the board itself)
    region: { Z, file: file.filter(q => sqOf(q)[1] >= bottom), corr: [...E.corridors, Z, ...file], strict: keys([...strict, ...cdgStrict]), diagonal, J: Jk, K },
  };
}

/**
 * White's board: nw delay pieces on White's clock (any nw >= 4), the controller at (0, B) on top,
 * White's route down to its corner Z = (Z.x, 20 - Z.x) and down its file. The region under them is
 * built as Black's would be, in its own frame R (u, v): `buildGrid` with files six apart from
 * `at` - 6, rising from row `bottom`, the literal diagonals lo = bottom + 12 and lo + D, the coup de
 * grace's lo + 2D, the clock's file on u = at crossing the literal diagonals strictly and the coup
 * de grace's at its junction, the king 4 columns right of it. R lies on the board turned half round
 * with the colours swapped, R's (u, v) on (Z.x + at - u, Y0 - v) in the controller's coordinates,
 * with Y0 = bottom + 16 - Z.x: so its clock file is the route's, and its files rise from 4 rows
 * under the corner, as on Black's board. The board is square and wider than R's part of it: left
 * of its first file R is White's wall, which meets the board's plain wall (the empty file between
 * keeps the walls from touching the checkerboards). Returns what `buildClockMate` returns, with the
 * squares in the board's coordinates, and `region` in R's, turned back (as `mirror(rows)` has them).
 */
export function buildWhiteClockMate({ nw = 4, bottom = 24, D = 21, at = 13 } = {}) {
  const sb = 27 + (nw % 2), zx = nextFile(sb + nw + 7);
  const lo = bottom + 12, o = lo + 2 * D, kx = at + 4, NR = kx + o + 3;
  const files = []; for (let a = at - 6; a < NR - 2; a += 6) files.push(a);
  const strict = [lo + D, lo].map(t => [at, at + t]), J = [at, at + o];
  const grid = buildGrid({ N: NR, files, diags: [o, lo + D, lo], yb: 11, islands: [J], strict, bottom });
  const r = grid.rows.map(t => [...t]);
  const setR = (u, v, c) => { r[NR - 1 - v][u] = c; };
  const atR = (u, v) => r[NR - 1 - v][u];
  setR(0, NR - 1, 'P'); setR(NR - 1, 0, 'p');
  for (let v = 12; v < NR; v++) for (let u = 0; u < files[0]; u++) setR(u, v, 'P');
  putKing(setR, files, NR, kx, o);
  const X0 = at + zx, Y0 = bottom + 16 - zx, B = NR - 1 - Y0, N = B + M;
  if (N < X0 + 1) throw new Error('the board is too narrow for the region');
  // the board, in the controller's coordinates (y from -B up to the controller's top row)
  const g = Array.from({ length: N }, (_, j) => Array.from({ length: N }, () => (j - B >= 12 ? 'P' : 'p')));
  const set = (x, y, c) => { g[y + B][x] = c; };
  for (let y = 0; y < M; y++) for (let x = 0; x < M; x++) set(x, y, CONTROLLER_CLOCK_ROWS[M - 1 - y][x]);
  set(0, 0, 'p');                    // Black's king stands at the coup de grace
  // Black's leg runs on up to the board's top edge, its band under it (its line would lie beyond)
  for (const [k, p] of blackRoute({ n: 4, sb: 41, zx: 55, top: M }).m) { const [x, y] = sqOf(k); if (x < N && y < M) set(x, y, p); }
  const route = whiteRoute({ n: nw, sb, zx, top: 13 - (Y0 - bottom) });
  for (const [k, p] of route.m) { const [x, y] = sqOf(k); if (x >= 0 && x < N && y + B >= 0) set(x, y, p); }
  for (let v = bottom - 1; v < NR; v++) for (let x = 0; x < N; x++) {
    const u = X0 - x;
    set(x, Y0 - v, u >= 0 && u < NR ? swap(atR(u, v)) : 'p');
  }
  set(zx, Y0 - bottom + 1, '.');     // the clock's file runs on down into the region
  const rows = g.map(t => t.join('')).reverse();
  // R's squares on the board, and turned back
  const onBoard = ([u, v]) => key(X0 - u, Y0 - v + B);
  const back = ([u, v]) => key(u + N - 1 - X0, v + N - 1 - B - Y0);
  const fileR = [], diagonal = [];
  for (let v = bottom - 4; v <= NR - 2; v++) fileR.push([at, v]);
  for (let u = 0; u < kx; u++) if (atR(u, u + o) === '.') diagonal.push([u, u + o]);
  const corr = grid.corridors.map(sqOf).filter(([u, v]) => atR(u, v) === '.');
  const { L, watchers } = moved(B);
  return {
    side: 'w', n: nw, rows, N, B, spec: route.spec, L, watchers: watchers.w, gaps: [], entry: onBoard([at, bottom]),
    Z: onBoard(fileR[0]), file: fileR.slice(1).map(onBoard), strict: strict.map(onBoard), cdgStrict: [], diagonal: diagonal.map(onBoard), J: onBoard(J), K: onBoard([kx, kx + o]), bottom,
    region: { Z: back(fileR[0]), file: fileR.filter(([, v]) => v >= bottom).map(back), corr: [...corr, ...fileR].map(back), strict: strict.map(back), diagonal: diagonal.map(back), J: back(J), K: back([kx, kx + o]) },
  };
}

/** The layout and the clocks' watchers moved up by B rows. */
function moved(B) {
  const up = (s) => { const [x, y] = sqOf(s); return key(x, y + B); };
  const L = Object.fromEntries(Object.entries(CONTROLLER_PARTED_LAYOUT).map(([k, [x, y]]) => [k, [x, y + B]]));
  const W = clockWatchers(CONTROLLER_PARTED_LAYOUT);
  const watchers = Object.fromEntries(Object.entries(W).map(([side, o]) => [side, Object.fromEntries(Object.entries(o).map(([st, l]) => [st, l.map(up)]))]));
  return { L, watchers };
}

/**
 * Engine check of either board:
 * - the controller's scenarios hold on its own window of the board, clock legs and all;
 * - nothing outside the controller moves, and neither king is in check;
 * - the clock: every position of its progress from E through the delay line to the corner, with
 *   all of the other side's pushes (`exploreClock`), the file up to the region lost;
 * - in the region (`checkRegion`), with the clock's queen on any square of its file: the square is
 *   lost or a proper stop, as on any file of the region, and the junction is one; at each strict
 *   crossing no queen steps across; a queen on the junction mates, and on the coup de grace's
 *   diagonal a queen is lost or mates; from the corner the queen reaches the junction in one move.
 *   Black's clock so mates on its (n + 4)th move from home, White's on its (n + 5)th.
 * With `routes`, the literal routes on Black's board too (`checkEntry`, but for the controller).
 */
export function checkClockMate(C, { routes = false } = {}) {
  const { rows, N, side, L } = C;
  const errs = [];
  if (C.E?.clash.length) errs.push(`the region runs into the controller at ${C.E.clash.join(' ')}`);
  errs.push(...checkControllerV({ quiet: true, rows: controllerWindow({ rows, B: C.B }), legged: ['blackClock', 'whiteClock'] }).map(e => `controller: ${e}`));
  for (const s of ['w', 'b']) {
    for (const m of legal(rows, s)) {
      const [x, y] = sqOf(parse(m).from);
      if (x >= M || y < C.B || y >= C.B + M) errs.push(`${s === 'w' ? 'White' : 'Black'} moves ${m} outside the controller`);
    }
    if (load(rows, s).isInCheck(s)) errs.push(`${s === 'w' ? 'White' : 'Black'} is in check`);
  }
  // the clock up to the region (inside it, the file has the region's stops)
  const leg = clockLeg(L, N, C.spec);
  const upTo = leg.rest.indexOf(C.entry);
  if (upTo < 0) errs.push(`the clock's leg misses the region's first square ${C.entry}`);
  const ex = exploreClock(rows, L, side, leg, { watchers: C.watchers, gaps: C.gaps, upTo });
  errs.push(...ex.map(e => `clock: ${e}`));
  // the clock's queen in the region: both queens gone from home, the delay line eaten, the
  // controller set (Black's clock runs only then; White's flip, if any, came long before)
  const eaten = Object.fromEntries(leg.stations.filter(([, k]) => k === 'del').map(([q]) => [q, '.']));
  const after = variant(rows, { [key(...L.p0)]: '.', [key(...L.p1)]: 'P', [key(...L.h)]: '.', [key(...L.c)]: '.', ...eaten });
  // White's board turned half round with the colours swapped: its clock is then Black's
  const view = side === 'b' ? (r) => r : mirror;
  const unview = side === 'b' ? (q) => q : (q) => { const [x, y] = sqOf(q); return key(N - 1 - x, N - 1 - y); };
  const r = checkRegion(view(rows), view(after), C.region);
  errs.push(...r.map(e => (side === 'b' ? e : `region (turned round, as Black's): ${e}`)));
  errs.stops = r.stops.map(unview);
  // the clock's moves from home: onto E, onto each station but the optional stop, onto the junction
  errs.moves = 2 + leg.stations.filter(([, k]) => k !== 'stop').length;
  errs.answerable = ex.answerable;
  errs.positions = ex.positions;
  if (routes && C.E) {
    const e = checkEntry(C.E, { controller: false });
    errs.push(...e.map(t => `route ${t}`));
    errs.info = e.info;
  }
  return errs;
}

/**
 * The region as Black's clock meets it, on `rows` (no queen out) and `after` (the clock's queen
 * gone from home): a black queen on each square of its file there is lost or a proper stop (White
 * has no move but pushes into emptied squares, Black none but those and the queen's, which runs
 * along the corridors or is lost; taking the king is no move), the junction a stop; no step
 * across at the strict crossings; mate on the junction, and on the coup de grace's diagonal a
 * queen lost or mating; from the corner the junction in one move. `stops` lists the file's stops.
 * `ignore(move)` leaves out moves that do not concern the region (those other gadgets already have).
 */
export function checkRegion(rows, after, { Z, file, corr, strict, diagonal, J, K, ignore = () => false }) {
  const N = rows.length, errs = [];
  const all = new Set(corr);
  const at = (b, s) => { const [x, y] = sqOf(s); return b[N - 1 - y][x]; };
  const lostAt = (b, s) => cleanCapture(b, 'w', s) || legal(b, 'w').some(m => m.endsWith('x' + s));
  const emptied = (b, m) => !m.cap && 'Pp'.includes(m.piece) && at(rows, m.to) !== '.' && at(b, m.to) === '.';
  const stops = [];
  for (const s of file) {
    const b = variant(after, { [s]: 'q' });
    if (lostAt(b, s)) continue;
    stops.push(s);
    for (const m of legal(b, 'w').filter(m => !ignore(m)).map(parse)) if (!emptied(b, m)) errs.push(`queen on ${s}: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
    const reach = new Set();
    for (const [dx, dy] of DIRS) {
      let [x, y] = sqOf(s);
      for (;;) { x += dx; y += dy; if (!all.has(key(x, y))) break; reach.add(key(x, y)); }
    }
    for (const m of legal(b, 'b').filter(m => !ignore(m)).map(parse)) {
      if (m.from !== s) { if (!emptied(b, m)) errs.push(`queen on ${s}: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if ((m.cap || !reach.has(m.to)) && m.to !== K && !lostAt(variant(b, { [s]: '.', [m.to]: 'q' }), m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
    }
  }
  if (!stops.includes(J)) errs.push(`the junction ${J} is no stop`);
  for (const X of strict) for (const [s, t] of stepsAcross(rows, corr, sqOf(X), 3)) errs.push(`strict crossing at ${X}: a queen steps across from ${s} to ${t}`);
  const mates = (s) => load(variant(after, { [s]: 'q' }), 'w').getStatus().outcome === 'checkmate';
  if (!mates(J)) errs.push(`a queen on the junction ${J} does not mate`);
  for (const s of diagonal) if (!mates(s) && !lostAt(variant(after, { [s]: 'q' }), s)) errs.push(`a queen on ${s} of the coup de grace's diagonal neither mates nor is lost`);
  const d = queenDistance(variant(after, { [Z]: '.' }), Z, [J], 2);
  if (d !== 1) errs.push(`from the corner the junction takes ${d} moves, not 1`);
  errs.stops = stops;
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const n = Number(process.argv.find(a => /^\d+$/.test(a)) ?? 4);
  const white = process.argv.includes('--white');
  const C = white ? buildWhiteClockMate({ nw: n }) : buildClockMate({ nb: n });
  if (process.argv.includes('--show')) console.log(C.rows.join('\n'));
  else {
    const errs = checkClockMate(C, { routes: process.argv.includes('--routes') });
    const name = white ? "White's" : "Black's";
    console.log(`clock's file stops in the region: ${errs.stops.join(' ')}; strict crossings ${C.strict.join(' ')}${C.cdgStrict.length ? ` (and ${C.cdgStrict.join(' ')} on the coup de grace's diagonal)` : ''}; corner ${C.Z}, junction ${C.J}, king ${C.K}; ${errs.positions} clock positions`);
    for (const [k, i] of Object.entries(errs.info ?? {})) console.log(`literal route ${k}: stops ${i.stops.join(' ')}; answerable ${i.answerable.join(' ') || 'none'}; ${i.island} moves to its island, ${i.clause} to its clause island`);
    console.log(errs.length ? `FAIL ${name} clock to mate (${C.N} x ${C.N})\n  ${errs.join('\n  ')}` : `OK   ${name} clock to mate (${C.N} x ${C.N}): it runs from E through ${n} delay pieces and ${white ? 'down' : 'up'} its file across the region to the junction, and mates on its ${errs.moves}th move from home`);
    if (errs.length) process.exitCode = 1;
  }
}

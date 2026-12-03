/**
 * Black's clock from its clock square E to mate (docs/PSPACE-PLAN.md, "Clocks"), on one board:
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
 *   node scripts/gadgets/clockmate.mjs [nb] [--routes] [--show]   # build it and check it with the JS engine
 *
 * --routes also checks the literal routes (`checkEntry`), which takes longer.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_CLOCK_ROWS, clockLeg, clockWatchers, exploreClock } from './clock.mjs';
import { blackRoute, nextFile, controllerWindow } from './clockroute.mjs';
import { CDG_CORNER } from './cdg.mjs';
import { V_ENTRY, buildEntry, checkEntry } from './entry.mjs';
import { CONTROLLER_PARTED_LAYOUT, checkControllerV, legal, variant } from './controller.mjs';
import { cleanCapture, queenDistance, stepsAcross } from './crossing.mjs';
import { load } from './race.mjs';

const key = (x, y) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { piece: mm[1], from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];

/**
 * The board: nb delay pieces on Black's clock (any nb >= 4), the region's files starting at row
 * `bottom` (above the clock's corner; by default row 42, or higher where the corner needs it), the
 * literal diagonals lo and lo + D (by default lo = bottom + 12, as in `V_ENTRY`), the coup de
 * grace's diagonal lo + 2D, White's king on it 4 columns right of the clock's file. Returns { rows,
 * N, E (buildEntry's result), spec (Black's leg), Z (the corner), file (the clock's file from Z
 * up), strict (where the clock's file crosses the literal diagonals), cdgStrict (where the other
 * files cross the coup de grace's), diagonal (its live squares), J (the junction), K (White's king) }.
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
  // White's king at the coup de grace's top end, as in buildCdg: the diagonal is wall from the king on
  set(4, N - 1, 'P');
  for (let x = kx; x + o <= N - 1; x++) if (!files.includes(x)) set(x, x + o, 'P');
  set(kx, kx + o, 'K');
  for (const [dx, dy, c] of CDG_CORNER) set(kx + dx, kx + o + dy, c);
  const rows = out.map(r => r.join(''));
  const file = [], diagonal = [];
  for (let y = zy + 1; y <= N - 2; y++) file.push(key(zx, y));
  for (let x = 0; x < kx; x++) if (rows[N - 1 - x - o]?.[x] === '.') diagonal.push(key(x, x + o));
  const keys = (l) => l.map(([x, y]) => key(x, y));
  return { rows, N, E: { ...E, rows }, spec: route.spec, Z: key(zx, zy), file, strict: keys(strict), cdgStrict: keys(cdgStrict), diagonal, J: key(...J), K: key(kx, kx + o), nb, bottom };
}

/**
 * Engine check:
 * - the controller's scenarios hold on its own window of the board, clock legs and all;
 * - nothing outside the controller moves;
 * - Black's clock: every position of its progress from E through the delay line to the corner,
 *   with all of White's pushes (`exploreClock`), the file below the region lost;
 * - with the clock's queen on any square of its file in the region (C gone, the line eaten), the
 *   square is lost or a proper stop, as on any file of the region, and the junction is one;
 * - at each strict crossing (the clock's file with the literal diagonals, the other files with the
 *   coup de grace's) no queen steps across;
 * - White is not in check; a queen on the junction mates, and from the corner the queen reaches it
 *   in one move: nb + 4 moves from home in all. A queen anywhere on the coup de grace's diagonal is
 *   lost or mates.
 * With `routes`, the literal routes too (`checkEntry`, but for the controller).
 */
export function checkClockMate(B, { routes = false } = {}) {
  const { rows, N, E } = B;
  const L = CONTROLLER_PARTED_LAYOUT, M = CONTROLLER_CLOCK_ROWS.length;
  const errs = [];
  if (E.clash.length) errs.push(`the region runs into the controller at ${E.clash.join(' ')}`);
  errs.push(...checkControllerV({ quiet: true, rows: controllerWindow({ rows, B: 0 }), legged: ['blackClock', 'whiteClock'] }).map(e => `controller: ${e}`));
  for (const side of ['w', 'b']) {
    for (const m of legal(rows, side)) {
      const [x, y] = sqOf(parse(m).from);
      if (x >= M || y >= M) errs.push(`${side === 'w' ? 'White' : 'Black'} moves ${m} outside the controller`);
    }
  }
  // Black's clock up to the region (inside it, the file has the region's stops)
  const leg = clockLeg(L, N, B.spec);
  const upTo = leg.rest.indexOf(key(sqOf(B.Z)[0], B.bottom));
  const ex = exploreClock(rows, L, 'b', leg, { watchers: clockWatchers(L).b, gaps: ['13,10'], upTo });
  errs.push(...ex.map(e => `clock: ${e}`));
  // the clock's queen on its file: C gone, the flip pawn pushed, the delay line eaten
  const eaten = Object.fromEntries(leg.stations.filter(([, k]) => k === 'del').map(([q]) => [q, '.']));
  const after = variant(rows, { [key(...L.p0)]: '.', [key(...L.p1)]: 'P', [key(...L.h)]: '.', [key(...L.c)]: '.', ...eaten });
  // (back down the file to the corner is a waiting move: the queen has stood there)
  const corr = new Set([...E.corridors, B.Z, ...B.file]);
  const lostAt = (b, s) => cleanCapture(b, 'w', s) || legal(b, 'w').some(m => m.endsWith('x' + s));
  const emptied = (b, m) => !m.cap && 'Pp'.includes(m.piece) && rows[N - 1 - sqOf(m.to)[1]][sqOf(m.to)[0]] !== '.' && b[N - 1 - sqOf(m.to)[1]][sqOf(m.to)[0]] === '.';
  const stops = [];
  for (const s of B.file.filter(q => sqOf(q)[1] >= B.bottom)) {
    const b = variant(after, { [s]: 'q' });
    if (lostAt(b, s)) continue;
    stops.push(s);
    for (const m of legal(b, 'w').map(parse)) if (!emptied(b, m)) errs.push(`queen on ${s}: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
    const reach = new Set();
    for (const [dx, dy] of DIRS) {
      let [x, y] = sqOf(s);
      for (;;) { x += dx; y += dy; if (!corr.has(key(x, y))) break; reach.add(key(x, y)); }
    }
    for (const m of legal(b, 'b').map(parse)) {
      if (m.from !== s) { if (!emptied(b, m)) errs.push(`queen on ${s}: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if ((m.cap || !reach.has(m.to)) && m.to !== B.K && !lostAt(variant(b, { [s]: '.', [m.to]: 'q' }), m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
    }
  }
  if (!stops.includes(B.J)) errs.push(`the junction ${B.J} is no stop`);
  for (const X of [...B.strict, ...B.cdgStrict]) for (const [s, t] of stepsAcross(rows, [...corr], sqOf(X), 3)) errs.push(`strict crossing at ${X}: a queen steps across from ${s} to ${t}`);
  if (load(rows, 'w').isInCheck('w')) errs.push('White is in check with no queen out');
  const mates = (s) => load(variant(after, { [s]: 'q' }), 'w').getStatus().outcome === 'checkmate';
  if (!mates(B.J)) errs.push(`a queen on the junction ${B.J} does not mate`);
  for (const s of B.diagonal) if (!mates(s) && !lostAt(variant(after, { [s]: 'q' }), s)) errs.push(`a queen on ${s} of the coup de grace's diagonal neither mates nor is lost`);
  const d = queenDistance(variant(after, { [B.Z]: '.' }), B.Z, [B.J], 2);
  if (d !== 1) errs.push(`from the corner the junction takes ${d} moves, not 1`);
  errs.stops = stops;
  errs.answerable = ex.answerable;
  errs.positions = ex.positions;
  if (routes) {
    const r = checkEntry(E, { controller: false });
    errs.push(...r.map(e => `route ${e}`));
    errs.info = r.info;
  }
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const nb = Number(process.argv.find(a => /^\d+$/.test(a)) ?? 4);
  const B = buildClockMate({ nb });
  if (process.argv.includes('--show')) console.log(B.rows.join('\n'));
  else {
    const errs = checkClockMate(B, { routes: process.argv.includes('--routes') });
    console.log(`clock's file stops in the region: ${errs.stops.join(' ')}; strict crossings ${B.strict.join(' ')} (and ${B.cdgStrict.join(' ')} on the coup de grace's diagonal); junction ${B.J}; ${errs.positions} clock positions`);
    for (const [n, i] of Object.entries(errs.info ?? {})) console.log(`literal route ${n}: stops ${i.stops.join(' ')}; answerable ${i.answerable.join(' ') || 'none'}; ${i.island} moves to its island, ${i.clause} to its clause island`);
    console.log(errs.length ? `FAIL clock to mate (${B.N} x ${B.N})\n  ${errs.join('\n  ')}` : `OK   clock to mate (${B.N} x ${B.N}): Black's clock runs from E through ${nb} delay pieces and up its file across the region to the junction, and mates in ${nb + 4} moves`);
    if (errs.length) process.exitCode = 1;
  }
}

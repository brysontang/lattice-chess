/**
 * Each clause from its islands through its altar to mate (docs/PSPACE-PLAN.md, "A tiny instance"),
 * with the coup de grace that the clocks use: one more diagonal of the crossing region, above the
 * altars, with White's king at its top end (`clockmate.mjs`). A clock crosses the region as a file,
 * so the coup de grace must take files; so here each altar's exit turns up into a file too.
 *
 *   node scripts/gadgets/clausemate.mjs [--show] [--static] [--four]   # two clauses of three (or one of four)
 *
 * The board, bottom to top:
 * - Black's crossing region (`buildGrid`): literal diagonals D apart, a clause file every other
 *   file with an island where a literal is in its term, as in region.mjs;
 * - above the highest literal diagonal, White's wall, where every file is walled but the clause
 *   files, which run on up to their altars (`FILE_ALTAR_ROWS`, at A = (x, x + dA): the altars lie
 *   along a diagonal, as the wall does);
 * - each altar's exit leaves A up and to the left, through the altar's two delay pieces, to a
 *   corner six squares on, on the next file to the left, and turns up it (`HOSTILE_TURN`, mirrored
 *   left to right); the file runs on up to the coup de grace;
 * - the coup de grace's diagonal, crossed by each turn's file at an island, its junction, with
 *   White's king 4 columns right of the last junction (`CDG_CORNER`). Its seam keeps its usual
 *   place under it (`seamGap`), so the White's wall below holds the altars and the turns.
 * Where a walled file comes out of the wall again under the seam it stands on a bishop, so that
 * the files keep the walls of the coup de grace's strips apart, as everywhere in the region.
 */
import { pathToFileURL } from 'node:url';
import { buildGrid, checkGrid, checkCorridors, queenDistance } from './crossing.mjs';
import { FILE_ALTAR_ROWS, FILE_ALTAR4_ROWS, exitDelay } from './fileclause.mjs';
import { HOSTILE_TURN } from './segment.mjs';
import { CDG_CORNER } from './cdg.mjs';
import { patch } from './attack.mjs';
import { legal, variant } from './controller.mjs';
import { load } from './race.mjs';
import { forcesPasses, diffId, at } from './altar.mjs';
import { TWO_CLAUSES } from './region.mjs';
import { checkRegion } from './clockmate.mjs';

const key = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);

/** An altar's changes to the plain wall, relative to A (as fileclause.mjs pastes them). */
export function altarPatch(rows) {
  const zA = [9, 12], zcorr = [];
  for (let y = zA[1] - 1; y >= 4; y--) zcorr.push(key([9, y]));
  zcorr.push(key(zA));
  for (let t = 1; t <= 4; t++) zcorr.push(key([zA[0] - t, zA[1] + t]));
  return Object.entries(patch(rows, zcorr)).map(([k, v]) => { const [x, y] = sq(k); return [x - zA[0], y - zA[1], v]; });
}

/** The three-queen altar's patch and delay pieces, and the four-queen altar's. */
export const ALTAR_PATCH = altarPatch(FILE_ALTAR_ROWS), ALTAR4_PATCH = altarPatch(FILE_ALTAR4_ROWS);
export const ALTAR_DELAY = exitDelay(FILE_ALTAR_ROWS), ALTAR4_DELAY = exitDelay(FILE_ALTAR4_ROWS);

/**
 * The turn's changes, relative to its corner and mirrored left to right (its diagonal comes up
 * from the right), without its own board's king and the bishop z3 put above its file's last
 * square: here the file runs on.
 */
export const TURN_PATCH = (() => {
  const [cx, cy] = sq(HOSTILE_TURN.corner);
  return Object.entries(patch(HOSTILE_TURN.rows, HOSTILE_TURN.corridor))
    .map(([k, v]) => { const [x, y] = sq(k); return [cx - x, y - cy, v]; })
    .filter(([dx, dy, v]) => v !== 'K' && !(dx === 0 && dy > 0));
})();

/**
 * The board for `terms` (arrays of literal numbers 0 … nLiterals - 1). Literal i runs on the
 * diagonal y = x + diag[i], literal 0 highest; clause file j is x = c0 + 6 skip + 12j, its altar
 * at A_j = (x, x + dA) with dA `above` the highest literal diagonal, its corner Z_j = A_j + (-6, 6),
 * its junction on the coup de grace's diagonal y = x + o, o = dA + up. Returns { rows, N, diag, o,
 * file, A, exit, Z, turnFile, J, K, islands, corridors, crossings, cdg (its live squares) }, with
 * the per-clause squares as "x,y" strings.
 */
export function buildClauseMate({ nLiterals, terms, D = 21, yb = 3, c0 = 5, skip = 1, lowest = 9, above = 16, up = 36, seamGap = 21, altarRows = null }) {
  const four = terms.some(t => t.length === 4);
  if (terms.some(t => t.length !== terms[0].length)) throw new Error('every term needs the same altar');
  // the altar by its number of queens, or the one given (as fileclause.mjs lays it out)
  const altar = altarRows ? altarPatch(altarRows) : four ? ALTAR4_PATCH : ALTAR_PATCH;
  const delay = altarRows ? exitDelay(altarRows) : four ? ALTAR4_DELAY : ALTAR_DELAY;
  const diag = Array.from({ length: nLiterals }, (_, i) => lowest + D * (nLiterals - 1 - i));
  const dA = diag[0] + above, o = dA + up;
  const file = terms.map((_, j) => c0 + 6 * skip + 12 * j);
  if (file[0] - 8 < 1) throw new Error('the first turn runs off the board: raise skip');
  const turn = file.map(x => x - 6);
  const kx = turn[turn.length - 1] + 4, N = kx + o + 3;
  const files = []; for (let a = c0; a < N - 2; a += 6) files.push(a);
  const A = file.map(x => [x, x + dA]);
  const Z = A.map(([x, y]) => [x - 6, y + 6]);
  const J = turn.map(x => [x, x + o]);
  const islands = [];
  terms.forEach((t, j) => t.forEach(i => islands.push([file[j], file[j] + diag[i]])));
  const grid = buildGrid({ N, files, diags: [o, ...diag], yb, islands: [...islands, ...J], seamGap: [seamGap] });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  const set = (x, y, c) => { if (x >= 0 && y >= 0 && x < N && y < N - 1) g[y][x] = c; };
  // White's wall between the literal diagonals and the coup de grace: every file walled from just
  // above its highest crossing, but the clause files up to their altars and the turns' files from
  // their corners; a file that comes out of the wall again stands on a bishop
  for (const a of files) {
    const j = file.indexOf(a), k = turn.indexOf(a);
    const from = j >= 0 ? A[j][1] + 1 : a + diag[0] + 4;
    const to = k >= 0 ? Z[k][1] : Math.min(grid.seamRow(a - 1, 0), grid.seamRow(a + 1, 0));
    for (let y = from; y < to - 1; y++) set(a, y, 'P');
    set(a, to - 1, 'B');
  }
  // each exit up to its corner, a bishop under every square, then the altar and the turn
  const exit = [];
  A.forEach(([x, h], j) => {
    const ex = [];
    for (let t = 1; t <= 6; t++) ex.push([x - t, h + t]);
    for (const [ex_, ey] of ex) set(ex_, ey, '.');
    for (const [ex_, ey] of ex) if (g[ey - 1][ex_] === 'P') set(ex_, ey - 1, 'B');
    for (const [dx, dy, c] of altar) set(x + dx, h + dy, c);
    // the altar was found with its exit ending at the edge of its board, four squares on: the
    // bishop beside the fifth square would move into it, where a white pawn stays put (region.mjs)
    set(x - 6, h + 4, 'P');
    const [zx, zy] = Z[j];
    for (const [dx, dy, c] of TURN_PATCH) set(zx + dx, zy + dy, c);
    exit.push(ex.slice(0, 5).map(key));
  });
  // White's king at the coup de grace's top end (buildGrid's goes): the diagonal is wall from it on
  g[N - 1][0] = 'P';
  for (let x = kx; x + o <= N - 1; x++) if (!files.includes(x)) g[x + o][x] = 'P';
  g[kx + o][kx] = 'K';
  for (const [dx, dy, c] of CDG_CORNER) g[kx + o + dy][kx + dx] = c;
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const fileSet = new Set(files), diags = new Set([o, ...diag]);
  const exitSet = new Set(exit.flat());
  const corridors = [], cdg = [];
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
    if (g[y][x] !== '.') continue;
    if (fileSet.has(x) || diags.has(y - x) || exitSet.has(key([x, y]))) corridors.push(key([x, y]));
    if (y - x === o && x < kx) cdg.push(key([x, y]));
  }
  const crossings = grid.crossings.filter(c => g[c.X[1]][c.X[0]] === '.');
  return {
    rows, N, diag, o, dA, terms, delay, file, turnFile: turn, A: A.map(key), exit, Z: Z.map(key), J: J.map(key), K: key([kx, kx + o]),
    islands: islands.map(key), corridors, crossings, cdg,
  };
}

/**
 * Engine check: with no queen nobody moves and White is not in check; the crossings on the clause
 * files and the junctions behave (`checkGrid`); each clause file is lost from its highest crossing
 * up to A; past the altar (A, both pawns that take back and the delay pieces gone), every square of
 * the exit, the corner and the turn's file is lost or a proper stop, the corner and the junction
 * are stops, a queen on the junction mates, a queen on the coup de grace's diagonal is lost or
 * mates, and from the corner the junction takes one move (`checkRegion` in clockmate.mjs), from
 * the last delay piece's square two. With `fight`, for each term: queens on its islands force one
 * onto its junction against every White defence before White has had more than d + 2 moves
 * elsewhere (d delay pieces). That is the race's count (`forcesPasses` in altar.mjs): a move White
 * makes here costs both sides a move, so the captures on A that White answers drop out, and the
 * last capture on A, the delay pieces, the corner and the junction are left. Black is kept to the
 * attack's own moves (a capture on A, then on along the exit and up to the junction), so a win
 * found holds in the full game. Not with fewer: the altar leaves White d moves elsewhere before
 * the queen stands on its last delay piece (fileclause.mjs checks that on its own board), and from
 * there the junction takes two.
 */
export function checkClauseMate(R, { fight = true } = {}) {
  const { rows, N, terms, delay, file, A, exit, Z, J, K, diag } = R;
  const errs = [];
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.slice(0, 6).join(' ')}${ms.length > 6 ? ' …' : ''}`);
  }
  if (load(rows, 'w').isInCheck('w')) errs.push('White is in check with no queen');
  const at_ = (b, s) => { const [x, y] = sq(s); return b[N - 1 - y][x]; };
  const mine = R.crossings.filter(c => file.includes(c.X[0]) || J.includes(key(c.X))).map(c => c.X);
  // (a queen on the coup de grace's diagonal gives check: her "captures" of the king are no moves)
  const real = (e) => !e.endsWith(`capture on ${K} does not lose it`);
  for (const e of checkGrid({ rows, corridors: R.corridors, crossings: R.crossings }, { at: mine, arm: 2 })) if (real(e)) errs.push(e);
  const results = [];
  terms.forEach((t, j) => {
    const x = file[j], [, h] = sq(A[j]);
    const top = Math.max(...diag.map(o => x + o));
    const up = [];
    for (let y = top + 1; y < h; y++) up.push(key([x, y]));
    const { errs: cerrs } = checkCorridors(rows, R.corridors, { answerable: true, only: up });
    for (const e of cerrs) errs.push(`clause ${j}: ${e}`);
    // past the altar: A, both pawns that take back on it and the delay pieces gone
    const gone = [A[j], key([x - 1, h - 1]), key([x + 1, h - 1]), ...exit[j].slice(0, delay)];
    const after = variant(rows, Object.fromEntries(gone.map(s => [s, '.'])));
    const tf = [];
    const [zx, zy] = sq(Z[j]);
    for (let y = zy + 1; y <= N - 2 && at_(rows, key([zx, y])) === '.'; y++) tf.push(key([zx, y]));
    const corr = [...R.corridors, ...gone];
    const ride = checkRegion(rows, after, { Z: Z[j], file: [...exit[j].slice(delay), Z[j], ...tf], corr, strict: [], diagonal: R.cdg, J: J[j], K });
    for (const e of ride) errs.push(`clause ${j}: ${e}`);
    const two = queenDistance(after, exit[j][delay - 1], [J[j]], 3);
    if (two !== 2) errs.push(`clause ${j}: from the last delay piece's square the junction takes ${two} moves, not 2`);
    const res = { stops: ride.stops };
    results.push(res);
    if (!fight) return;
    const isl = t.map(i => key([x, x + diag[i]]));
    const start = variant(rows, Object.fromEntries(isl.map(s => [s, 'q'])));
    const path = new Set([A[j], ...exit[j], Z[j], J[j]]);
    const only = (r, mv) => { const [, from, to] = mv.match(/^[A-Z](\d+,\d+)[-x](\d+,\d+)$/); return to === A[j] || (path.has(from) && path.has(to)); };
    const done = (r) => at(r, sq(J[j])) === 'q';
    // no line is longer than every queen taking on A and the one that runs on eating every delay
    // piece (a refilled one included) on its way to the corner and the junction
    const passes = delay + 2, cap = t.length + delay + 2;
    res.forced = forcesPasses(start, done, passes, cap, { only, id: diffId(start) });
    if (!res.forced) errs.push(`clause ${j}: ${t.length} queens on its islands do not mate before White has had ${passes + 1} moves elsewhere`);
  });
  errs.results = results;
  return errs;
}

/** The two clauses of region.mjs, z ∧ b₀ ∧ d₀ and z ∧ b₀ ∧ c₀, with this coup de grace. */
export const TWO_CLAUSES_CDG = { ...TWO_CLAUSES };

/** One clause of four literals, for the four-queen altar. */
export const FOUR_CLAUSE_CDG = { nLiterals: 4, terms: [[0, 1, 2, 3]] };

export function check({ quiet = false, fight = true, spec = TWO_CLAUSES_CDG } = {}) {
  const R = buildClauseMate(spec);
  const errs = checkClauseMate(R, { fight });
  const l = R.terms[0].length;
  if (!quiet || errs.length) {
    console.log(`altars ${R.A.join(' ')}, corners ${R.Z.join(' ')}, junctions ${R.J.join(' ')}, king ${R.K}; stops past the altars: ${errs.results.map(r => r.stops.join(' ')).join(' | ')}`);
    console.log(errs.length ? `FAIL clauses to mate (${R.N} x ${R.N})\n  ${errs.join('\n  ')}` : `OK   clauses to mate (${R.N} x ${R.N}): ${R.terms.length} clause${R.terms.length > 1 ? 's' : ''}${fight ? `, ${l} queens on a clause's islands mate White while White has ${R.delay + 2} moves elsewhere` : ''}`);
  }
  return errs.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const spec = process.argv.includes('--four') ? FOUR_CLAUSE_CDG : TWO_CLAUSES_CDG;
  if (process.argv.includes('--show')) console.log(buildClauseMate(spec).rows.join('\n'));
  else if (!check({ fight: !process.argv.includes('--static'), spec })) process.exitCode = 1;
}

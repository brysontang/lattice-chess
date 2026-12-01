/**
 * Black's crossing region for a list of terms (docs/PSPACE-PLAN.md, "A tiny instance"): literal
 * channels on diagonals, clause channels on files, an island wherever a literal is in a term, and
 * each clause file running on up to its own file altar (FILE_ALTAR_ROWS) above the region.
 *
 *   node scripts/gadgets/region.mjs     # build it for two clauses of the tiny instance and check it
 *
 * `buildRegion` builds on `buildGrid` (crossing.mjs): files every six columns, diagonals far
 * apart. Clause file j is every other file from the left, so that neighbouring altars do not
 * overlap. The files in between only keep the walls frozen; they stop short of the altars, which
 * all stand at one height above the highest crossing.
 */
import { pathToFileURL } from 'node:url';
import { buildGrid, checkGrid, checkCorridors } from './crossing.mjs';
import { FILE_ALTAR_ROWS } from './fileclause.mjs';
import { patch } from './attack.mjs';
import { MATE2 } from './mate.mjs';
import { load } from './race.mjs';
import { cleanCapture } from './crossing.mjs';
import { legal, variant } from './controller.mjs';
import { forces, explore, solve, at } from './altar.mjs';

const key = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);
const OUT = [-1, 1]; // the altar's exit leaves A up and to the left

/**
 * The region for `terms` (arrays of literal numbers 0 … nLiterals - 1). Literal i runs on the
 * diagonal y = x + o_i, literal 0 highest, D apart; clause file j is x = c0 + 6 skip + 12j. The
 * altars stand at height h, `above` rows over the highest crossing. Returns { rows, N, h, diag,
 * file, A, exit, goal, islands, crossings, corridors }, with per-term lists where it makes sense.
 *
 * With `mate` (a coup de grace with one junction per term, far junction first, 6 apart along the
 * channel, such as MATE2), each exit runs on up and to the left, `reach` + 6j squares from its
 * altar, to its own junction on one channel up to White's king, and `goal` is the junction. The
 * files left of the last clause file then all stop below the altars, so that the exits can pass.
 */
export function buildRegion({ nLiterals, terms, D = 21, yb = 3, c0 = 5, skip = 0, lowest = 9, above = 10, altar = FILE_ALTAR_ROWS, mate = null, reach = 12 }) {
  const diag = Array.from({ length: nLiterals }, (_, i) => lowest + D * (nLiterals - 1 - i));
  const file = terms.map((_, j) => c0 + 6 * skip + 12 * j);
  const lastX = file[file.length - 1];
  const h = lastX + diag[0] + above;
  let N = h + 7;
  let top = null;
  if (mate) {
    if (mate.X.length !== terms.length) throw new Error('one junction per term');
    const Xf = sq(mate.X[0]);
    const d = [file[0] - reach - Xf[0], h + reach - Xf[1]];
    const mv = (k) => { const [x, y] = sq(k); return [x + d[0], y + d[1]]; };
    top = { d, K: mv(mate.K), J: mv(mate.J), X: mate.X.map(mv), channel: mate.channel.map(mv), exits: [...mate.exitIn, ...mate.exitOn].map(mv) };
    top.X.forEach(([x, y], j) => { if (x + y !== file[j] + h) throw new Error(`junction ${j} is not on exit ${j}`); });
    if (Math.min(...top.exits.map(([x]) => x), ...top.channel.map(([x]) => x)) < 1) throw new Error('the coup de grace runs off the board: raise skip');
    N = Math.max(N, top.K[1] + 4);
  }
  const files = [];
  for (let a = c0; a < N - 2; a += 6) files.push(a);
  const islands = [];
  terms.forEach((t, j) => t.forEach(i => islands.push([file[j], file[j] + diag[i]])));
  const grid = buildGrid({ N, files, diags: diag, yb, islands });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  // the file between two clause files would run into the right one's altar: it stops below them
  // (in White's wall, since every altar stands well above the highest crossing); with the coup de
  // grace, so does every file left of the last clause file, out of the exits' way
  const cut = top ? files.filter(a => a < lastX && !file.includes(a)) : file.slice(1).map(x => x - 6);
  for (const a of cut) for (let y = h - 6; y < N - 1; y++) g[y][a] = 'P';
  // each clause file ends at its altar A = (x, h), with the exit leaving A up and to the left
  const zA = [9, 12];
  const zcorr = [];
  for (let y = zA[1] - 1; y >= 4; y--) zcorr.push(key([9, y]));
  zcorr.push(key(zA));
  for (let t = 1; t <= 4; t++) zcorr.push(key([zA[0] + t * OUT[0], zA[1] + t * OUT[1]]));
  const p = patch(altar, zcorr);
  const A = [], exit = [];
  const cutIn = (cells) => {
    const set = new Set(cells.map(key));
    for (const [cx, cy] of cells) g[cy][cx] = '.';
    for (const [cx, cy] of cells) if (!set.has(key([cx, cy - 1])) && g[cy - 1][cx] === 'P') g[cy - 1][cx] = 'B';
  };
  file.forEach((x, j) => {
    for (let y = h; y < N - 1; y++) g[y][x] = 'P';
    const ex = [];
    const len = top ? reach + 6 * j : 4;
    for (let t = 1; t <= len; t++) ex.push([x + t * OUT[0], h + t * OUT[1]]);
    cutIn(ex);
    const d = [x - zA[0], h - zA[1]];
    for (const [kk, v] of Object.entries(p)) {
      const [px, py] = sq(kk);
      const X = px + d[0], Y = py + d[1];
      if (X >= 0 && Y >= 0 && X < N && Y < N - 1) g[Y][X] = v;
    }
    // the altar was found with its exit ending at the edge of its own board (4 squares). Where the
    // exit runs on, the bishop beside its fifth square would move into it; a white pawn there
    // stays put and takes a queen on that square instead
    if (len > 4 && g[h + 4][x - 6] === 'B') g[h + 4][x - 6] = 'P';
    A.push(key([x, h]));
    exit.push(ex.map(key));
  });
  if (top) {
    // the coup de grace: its channel and the exits past the junctions, then its own walls and king
    cutIn([top.J, ...top.channel, ...top.exits]);
    const mateCorr = [mate.J, ...mate.channel, ...mate.exitIn, ...mate.exitOn];
    for (const [kk, v] of Object.entries(patch(mate.rows, mateCorr))) {
      const [px, py] = sq(kk);
      const X = px + top.d[0], Y = py + top.d[1];
      if (X >= 0 && Y >= 0 && X < N && Y < N - 1) g[Y][X] = v;
    }
    g[N - 1][0] = 'P';                 // buildGrid's white king: the coup de grace has its own
  }
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  // the corridors: the files and diagonals (not the dead squares of the island patches, which
  // no queen can reach alive) and the altars' exits
  const onLine = new Set([...files.map(a => `f${a}`), ...diag.map(o => `d${o}`)]);
  const exitSet = new Set([...exit.flat(), ...(top ? [top.J, ...top.channel, ...top.exits].map(key) : [])]);
  const corridors = [];
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      if (g[y][x] !== '.') continue;
      if (onLine.has(`f${x}`) || onLine.has(`d${y - x}`) || exitSet.has(key([x, y]))) corridors.push(key([x, y]));
    }
  }
  return {
    rows, N, h, diag, file, A, exit, goal: top ? top.X.map(key) : exit.map(e => e[1]), islands: islands.map(key),
    crossings: grid.crossings, corridors, terms,
    mate: top && { K: key(top.K), J: key(top.J), X: top.X.map(key), channel: top.channel.map(key), exits: top.exits.map(key) },
  };
}

/**
 * Engine check of a region: with no queen nobody moves; every crossing below the altars behaves
 * (`checkGrid`: islands are stops where changing corridors takes 2 moves, through-crossings are
 * lost and take at least 3); each clause file above its highest crossing is lost up to A; and for
 * each term, queens waiting on its islands force one of them through the altar onto the exit's
 * second square in l + 2 moves (l queens: l captures on A, then two moves on), against every
 * White defence, each queen kept to the clause file. `fight: false` skips that search, and
 * `all: false` checks only the crossings on clause files (the others are buildGrid's own
 * through-crossings, which the grid test covers).
 */
export function checkRegion(R, { fight = true, all = true } = {}) {
  const { rows, h, diag, file, A, exit, goal, terms } = R;
  const errs = [];
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.slice(0, 6).join(' ')}${ms.length > 6 ? ' …' : ''}`);
  }
  const below = R.crossings.filter(c => c.X[1] < h - 8 && (all || file.includes(c.X[0]))).map(c => c.X);
  for (const e of checkGrid({ rows, corridors: R.corridors, crossings: R.crossings }, { at: below, arm: 2 })) errs.push(e);
  if (R.mate) {
    // the coup de grace in place: its channel and the exits lost but at the junctions, where a
    // queen mates, as on its own board
    const M = R.mate;
    const empty = (k) => { const [qx, qy] = sq(k); return rows[R.N - 1 - qy][qx] === '.'; };
    for (const k of [...M.channel, ...M.exits, ...exit.flat()]) {
      if (M.X.includes(k) || !empty(k)) continue;
      if (!cleanCapture(variant(rows, { [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
    }
    for (const k of [...M.X, M.J]) {
      const st = load(variant(rows, { [k]: 'q' }), 'w').getStatus();
      if (st.outcome !== 'checkmate') errs.push(`a queen on ${k} is not mate (${st.outcome ?? 'game goes on'})`);
    }
  }
  terms.forEach((t, j) => {
    const x = file[j];
    const top = Math.max(...t.map(i => x + diag[i]), ...diag.map(o => x + o).filter(y => y < h));
    const up = [];
    for (let y = top + 1; y < h; y++) up.push(key([x, y]));
    const { errs: cerrs } = checkCorridors(rows, R.corridors, { answerable: true, only: up });
    for (const e of cerrs) errs.push(`clause ${j}: ${e}`);
    if (!fight) return;
    const isl = t.map(i => key([x, x + diag[i]]));
    const start = variant(rows, Object.fromEntries(isl.map(s => [s, 'q'])));
    // from its island a queen goes up the clause file (the switch onto the file is checkGrid's)
    const lines = new Set([...R.corridors.filter(s => sq(s)[0] === x), A[j], ...exit[j], goal[j]]);
    const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];
    const only = (r, mv) => lines.has(target(mv));
    const G = sq(goal[j]);
    const done = (r) => at(r, G) === 'q';
    // l captures on A, two delay pieces, and with the coup de grace one more move to the junction
    const want = t.length + 2 + (R.mate ? 1 : 0);
    const memo = new Map();
    if (!forces(start, done, want, { only, memo })) errs.push(`clause ${j}: ${t.length} queens on its islands do not get ${R.mate ? 'to the junction' : 'through'} in ${want} moves`);
    // (that they need all of them, and that fewer queens never get through, is the altar's own
    // fight, which fileclause.mjs checks on a smaller board: the search is too slow here)
  });
  return errs;
}

/** Two clauses of the tiny instance: z ∧ b₀ ∧ d₀ and z ∧ b₀ ∧ c₀, literals z, b₀, c₀, d₀. */
export const TWO_CLAUSES = { nLiterals: 4, terms: [[0, 1, 3], [0, 1, 2]] };

/** The same with the coup de grace: each altar's exit runs on to its junction (MATE2). */
export const TWO_CLAUSES_MATE = { ...TWO_CLAUSES, mate: MATE2, skip: 3 };

export function check({ quiet = false, fight = true, all = true, mate = true } = {}) {
  const R = buildRegion(mate ? TWO_CLAUSES_MATE : TWO_CLAUSES);
  const errs = checkRegion(R, { fight, all });
  const what = mate ? 'three queens on a clause\'s islands mate White in 6 moves' : 'every crossing and altar behaves';
  if (!quiet || errs.length) console.log(errs.length ? `FAIL region (${R.N} x ${R.N})\n  ${errs.join('\n  ')}` : `OK   region (${R.N} x ${R.N}): ${R.terms.length} clauses, ${R.islands.length} islands; ${what}`);
  return errs.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const mate = !process.argv.includes('--nomate');
  if (process.argv[2] === '--show') console.log(buildRegion(mate ? TWO_CLAUSES_MATE : TWO_CLAUSES).rows.join('\n'));
  else if (!check({ fight: !process.argv.includes('--nofight'), mate })) process.exitCode = 1;
}

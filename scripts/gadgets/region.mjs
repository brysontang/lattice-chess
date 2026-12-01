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
import { legal, variant } from './controller.mjs';
import { forces, explore, solve, at } from './altar.mjs';

const key = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);
const OUT = [-1, 1]; // the altar's exit leaves A up and to the left

/**
 * The region for `terms` (arrays of literal numbers 0 … nLiterals - 1). Literal i runs on the
 * diagonal y = x + o_i, literal 0 highest, D apart; clause file j is x = c0 + 12j. The altars
 * stand at height h, `above` rows over the highest crossing. Returns { rows, N, h, diag, file,
 * A, exit, goal, islands, crossings, corridors }, with per-term lists where it makes sense.
 */
export function buildRegion({ nLiterals, terms, D = 21, yb = 3, c0 = 5, lowest = 9, above = 10, altar = FILE_ALTAR_ROWS }) {
  const diag = Array.from({ length: nLiterals }, (_, i) => lowest + D * (nLiterals - 1 - i));
  const file = terms.map((_, j) => c0 + 12 * j);
  const lastX = file[file.length - 1];
  const h = lastX + diag[0] + above;
  const N = h + 7;
  const files = [];
  for (let a = c0; a < N - 2; a += 6) files.push(a);
  const islands = [];
  terms.forEach((t, j) => t.forEach(i => islands.push([file[j], file[j] + diag[i]])));
  const grid = buildGrid({ N, files, diags: diag, yb, islands });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  // the file between two clause files would run into the right one's altar: it stops below them
  // (in White's wall, since every altar stands well above the highest crossing)
  for (const x of file.slice(1)) for (let y = h - 6; y < N - 1; y++) g[y][x - 6] = 'P';
  // each clause file ends at its altar A = (x, h), with the exit leaving A up and to the left
  const zA = [9, 12];
  const zcorr = [];
  for (let y = zA[1] - 1; y >= 4; y--) zcorr.push(key([9, y]));
  zcorr.push(key(zA));
  for (let t = 1; t <= 4; t++) zcorr.push(key([zA[0] + t * OUT[0], zA[1] + t * OUT[1]]));
  const p = patch(altar, zcorr);
  const A = [], exit = [];
  for (const x of file) {
    for (let y = h; y < N - 1; y++) g[y][x] = 'P';
    const ex = [];
    for (let t = 1; t <= 4; t++) ex.push([x + t * OUT[0], h + t * OUT[1]]);
    for (const [ex0, ey] of ex) {
      g[ey][ex0] = '.';
      if (g[ey - 1][ex0] === 'P') g[ey - 1][ex0] = 'B';
    }
    const d = [x - zA[0], h - zA[1]];
    for (const [kk, v] of Object.entries(p)) {
      const [px, py] = sq(kk);
      const X = px + d[0], Y = py + d[1];
      if (X >= 0 && Y >= 0 && X < N && Y < N - 1) g[Y][X] = v;
    }
    A.push(key([x, h]));
    exit.push(ex.map(key));
  }
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  // the corridors: the files and diagonals (not the dead squares of the island patches, which
  // no queen can reach alive) and the altars' exits
  const onLine = new Set([...files.map(a => `f${a}`), ...diag.map(o => `d${o}`)]);
  const exitSet = new Set(exit.flat());
  const corridors = [];
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      if (g[y][x] !== '.') continue;
      if (onLine.has(`f${x}`) || onLine.has(`d${y - x}`) || exitSet.has(key([x, y]))) corridors.push(key([x, y]));
    }
  }
  return {
    rows, N, h, diag, file, A, exit, goal: exit.map(e => e[1]), islands: islands.map(key),
    crossings: grid.crossings, corridors, terms,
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
    const lines = new Set([...R.corridors.filter(s => sq(s)[0] === x), A[j], ...exit[j]]);
    const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];
    const only = (r, mv) => lines.has(target(mv));
    const G = sq(goal[j]);
    const done = (r) => at(r, G) === 'q';
    const want = t.length + 2;
    const memo = new Map();
    if (!forces(start, done, want, { only, memo })) errs.push(`clause ${j}: ${t.length} queens on its islands do not get through in ${want} moves`);
    // (that they need all of them, and that fewer queens never get through, is the altar's own
    // fight, which fileclause.mjs checks on a smaller board: the search is too slow here)
  });
  return errs;
}

/** Two clauses of the tiny instance: z ∧ b₀ ∧ d₀ and z ∧ b₀ ∧ c₀, literals z, b₀, c₀, d₀. */
export const TWO_CLAUSES = { nLiterals: 4, terms: [[0, 1, 3], [0, 1, 2]] };

export function check({ quiet = false, fight = true, all = true } = {}) {
  const R = buildRegion(TWO_CLAUSES);
  const errs = checkRegion(R, { fight, all });
  if (!quiet || errs.length) console.log(errs.length ? `FAIL region (${R.N} x ${R.N})\n  ${errs.join('\n  ')}` : `OK   region (${R.N} x ${R.N}): ${R.terms.length} clauses, ${R.islands.length} islands, every crossing and altar behaves`);
  return errs.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === '--show') console.log(buildRegion(TWO_CLAUSES).rows.join('\n'));
  else if (!check({ fight: !process.argv.includes('--nofight') })) process.exitCode = 1;
}

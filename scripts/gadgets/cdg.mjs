/**
 * The coup de grace as a crossing region (docs/PSPACE-PLAN.md, "Clocks"). A clock crosses Black's
 * region as a file, and a file can neither meet a diagonal in solid White's wall nor turn into one,
 * so the coup de grace must take files. Here it is one diagonal of the region's kind (White's wall
 * above it, the checkerboard below), crossed by files at islands, the junctions, with White's king
 * just past the diagonal's top end. A queen that stops on a junction sees the king up the diagonal:
 * check, and mate, since a junction is a stop, nothing White has can move, and the king cannot
 * move either.
 *
 *   node scripts/gadgets/cdg.mjs     # build it and check it with the JS engine
 *
 * The king's corner was found with z3 (`scripts/design/cdg_corner.py`, 16 seconds) on a
 * `buildGrid` region with one diagonal, the king 4 columns right of a file.
 */
import { pathToFileURL } from 'node:url';
import { buildGrid, checkCorridors, checkGrid } from './crossing.mjs';
import { legal, variant } from './controller.mjs';
import { load } from './race.mjs';

/**
 * The king's corner, as changes relative to White's king K on the diagonal's extension past its
 * top end J = K - (1,1). A black pawn on K + (-2,0) guards J, so the king can never step onto the
 * diagonal; white pieces fill the king's other neighbours, and three squares left empty keep White's
 * pawns from moving.
 */
export const CDG_CORNER = [[-3, -2, '.'], [0, -2, '.'], [-3, -1, '.'], [0, -1, 'P'], [-2, 0, 'p'], [-1, 0, 'B'], [1, 0, 'P'], [-2, 1, 'B'], [0, 1, 'R'], [-2, 2, 'R']];

const key = ([x, y]) => `${x},${y}`;

/**
 * A coup-de-grace region: N x N, one diagonal y = x + o, files every 6 columns from x = c0 (they
 * start at row `bottom` in White's wall, as in `buildGrid`), the files in `junctions` crossing the
 * diagonal at islands, and White's king on (kx, kx + o), which must lie 4 columns right of a file.
 * The diagonal's squares from the king on are wall. Returns { rows, N, K, J, junctions, diagonal,
 * corridors, crossings }: the live corridors are the diagonal below J and the files that cross it.
 */
export function buildCdg({ N, o, kx, junctions, c0 = 7, yb = 3, bottom = 6 }) {
  const files = [];
  for (let a = c0; a <= N - 3; a += 6) files.push(a);
  if (!files.includes(kx - 4)) throw new Error(`the king must stand 4 columns right of a file (kx = ${kx})`);
  for (const a of junctions) if (!files.includes(a) || a >= kx) throw new Error(`no junction file ${a} left of the king`);
  const g = buildGrid({ N, files, diags: [o], yb, bottom, islands: junctions.map(a => [a, a + o]) });
  const grid = g.rows.map(r => [...r]);
  const set = (x, y, c) => { grid[N - 1 - y][x] = c; };
  set(0, N - 1, 'P');                    // buildGrid's white king: this region has its own
  const K = [kx, kx + o], J = [kx - 1, kx - 1 + o];
  for (let x = kx; x + o <= N - 1; x++) if (!files.includes(x)) set(x, x + o, 'P');
  set(...K, 'K');
  for (const [dx, dy, c] of CDG_CORNER) set(kx + dx, K[1] + dy, c);
  const rows = grid.map(r => r.join(''));
  const at = (x, y) => rows[N - 1 - y][x];
  const live = files.filter(a => a < kx);
  const diagonal = [], corridors = [];
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      if (at(x, y) !== '.') continue;
      const onDiag = y - x === o && x < kx;
      if (onDiag) diagonal.push(key([x, y]));
      if (onDiag || live.includes(x)) corridors.push(key([x, y]));
    }
  }
  const jset = new Set(junctions.map(a => key([a, a + o])));
  const crossings = live.filter(a => a + o > yb + 2).map(a => ({ X: [a, a + o], kind: jset.has(key([a, a + o])) ? 'island' : 'through' }));
  return { rows, N, K: key(K), J: key(J), junctions: [...jset], diagonal, corridors, crossings };
}

/**
 * Engine check: with no queen nobody moves and White is not in check; every live corridor square
 * is lost or a stop (a queen on a stop has only its corridor moves, or moves that lose it; Black
 * may take back where the seams meet the files, as in the region); every crossing behaves
 * (`checkGrid`); a queen on any junction, or on J, mates; and every square of the diagonal is
 * lost or mates, since a queen anywhere on it sees the king.
 */
export function checkCdg(C) {
  const errs = [];
  // a queen on a stop of the diagonal already gives check: her "captures" of the king are no moves
  const real = (e) => !e.endsWith(`capture on ${C.K} does not lose it`);
  errs.push(...checkCorridors(C.rows, C.corridors, { answerable: true }).errs.filter(real));
  if (load(C.rows, 'w').isInCheck('w')) errs.push('White is in check with no queen');
  errs.push(...checkGrid({ rows: C.rows, corridors: C.corridors, crossings: C.crossings }).filter(real));
  const mates = (s) => load(variant(C.rows, { [s]: 'q' }), 'w').getStatus().outcome === 'checkmate';
  for (const s of [...C.junctions, C.J]) if (!mates(s)) errs.push(`a queen on ${s} does not mate`);
  for (const s of C.diagonal) {
    if (!mates(s) && !legal(variant(C.rows, { [s]: 'q' }), 'w').some(m => m.endsWith('x' + s))) errs.push(`a queen on ${s} neither mates nor is taken`);
  }
  return errs;
}

/** Two coup-de-grace regions: the king near the top, and a larger one with more junctions. */
export const CDG_SMALL = { N: 40, o: 10, kx: 23, junctions: [7, 13] };
export const CDG_LARGE = { N: 64, o: 8, kx: 47, junctions: [7, 13, 19, 25, 31, 37] };

export function check({ quiet = false } = {}) {
  let ok = true;
  for (const [name, spec] of [['small', CDG_SMALL], ['large', CDG_LARGE]]) {
    const C = buildCdg(spec);
    const errs = checkCdg(C);
    ok &&= errs.length === 0;
    if (!quiet || errs.length) console.log(`${errs.length ? 'FAIL' : 'OK  '} coup-de-grace region, ${name} (${C.N} x ${C.N}, ${C.junctions.length} junctions)${errs.length ? '\n  ' + errs.join('\n  ') : ''}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

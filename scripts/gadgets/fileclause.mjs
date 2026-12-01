/**
 * A clause channel on a file, leaving the crossing region for its altar (docs/PSPACE-PLAN.md,
 * "Altars"). A clause diagonal cannot leave the region's checkerboard, but a file can, so here the
 * roles are swapped: literal channels on diagonals, the clause channel on a file. The file crosses
 * a literal diagonal and runs on up through White's wall to an altar at its end, where the two
 * pawns beside the file take back: three queens get one through.
 *
 *   node scripts/gadgets/fileclause.mjs     # build it and check it with the JS engine
 *
 * The altar was found with z3 (`scripts/design/altar.py --in 0,1 --out -1,1 --b 2 --delay 2
 * --size 19 --at 9,12 --pawnbat --delaypieces --loose`) in a patch of solid White's wall. `build`
 * pastes it onto a crossing region (`buildGrid`) at the end of the region's leftmost file.
 */
import { pathToFileURL } from 'node:url';
import { buildGrid, checkCorridors } from './crossing.mjs';
import { legal, variant } from './controller.mjs';
import { explore, solve, forces, at } from './altar.mjs';
import { patch } from './attack.mjs';

/**
 * The altar: A = (9,12) ends the file x = 9, whose pawns (8,11) and (10,11) take back. The exit
 * leaves A up and to the left, through two delay pieces on (8,13) and (7,14), to (5,16). Once a
 * pawn has taken back, only the pawn below it may step into its square (it sees nothing of the
 * exit); no other piece can reach the squares around A.
 */
export const FILE_ALTAR_ROWS = [
  'KPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'PPPBP.BRBBPPPPPPPPP',
  'PPPRPB.BPBBPPPPPPPP',
  'PPPRRPBRBPRRPPPPPPP',
  'PPPPBBRBPBPBBPPPPPP',
  'PPPPPRRRPPPPBPPPPPP',
  'PPPPPPBBP.PBBPPPPPP',
  'PPPPPPBPP.PPBPPPPPP',
  'PPPPPPBBP.PRRPPPPPP',
  'PPPPPPPRP.PBPPPPPPP',
  'PPPPPPPPP.PPPPPPPPP',
  'PPPPPPPPP.PPPPPPPPP',
  'PPPPPPPPP.PPPPPPPPP',
  'PPPPPPPPP.PPPPPPPPP',
  'PPPPPPPPPBPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'ppppppppppppppppppp',
  'kpppppppppppppppppp',
];

const k = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);
const OUT = [-1, 1];

/**
 * The region and the altar on one board: one literal diagonal y = x + o, files every six columns
 * from x = c (frozen with N = 40, o = 9, yb = 3), and the leftmost file ending at the altar
 * A = (c, h). Returns { rows, A, file, stops, exit, goal }: the clause file's squares, its stops
 * below the crossing (top first), the exit's squares and the last delay piece.
 */
export function build({ N = 40, o = 9, yb = 3, c = 7, h = 26 } = {}) {
  const files = [];
  for (let a = c; a < N - 2; a += 6) files.push(a);
  const grid = buildGrid({ N, files, diags: [o], yb, islands: [] });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  const A = [c, h];
  for (let y = h; y < N - 1; y++) g[y][c] = 'P';            // the clause file ends at A
  // the altar's own board: its file below A, and its exit as far as z3 laid it
  const zA = [9, 12];
  const zcorr = [];
  for (let y = zA[1] - 1; y >= 4; y--) zcorr.push(k([9, y]));
  zcorr.push(k(zA));
  for (let t = 1; t <= 4; t++) zcorr.push(k([zA[0] + t * OUT[0], zA[1] + t * OUT[1]]));
  const exit = [];
  for (let t = 1; t <= 4; t++) exit.push([A[0] + t * OUT[0], A[1] + t * OUT[1]]);
  for (const [x, y] of exit) {
    g[y][x] = '.';
    if (g[y - 1][x] === 'P') g[y - 1][x] = 'B';
  }
  const d = [A[0] - zA[0], A[1] - zA[1]];
  for (const [kk, v] of Object.entries(patch(FILE_ALTAR_ROWS, zcorr))) {
    const [x, y] = sq(kk);
    const X = x + d[0], Y = y + d[1];
    if (X >= 0 && Y >= 0 && X < N && Y < N - 1) g[Y][X] = v;
  }
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const file = [];
  for (let y = 0; y < h; y++) if (g[y][c] === '.') file.push(k([c, y]));
  const below = file.filter(s => sq(s)[1] < c + o);
  const { stops } = checkCorridors(rows, file, { only: below });
  return { rows, A: k(A), file, crossing: k([c, c + o]), stops: stops.sort((a, b) => sq(b)[1] - sq(a)[1]), exit: exit.map(k), goal: k(exit[1]) };
}

/**
 * Engine check: with no queen nobody moves; the clause file between its crossing and A is lost;
 * three queens at the top three stops below the crossing force a queen onto the last delay piece
 * in exactly 5 moves (three captures on A and two delay pieces) against every White defence; and,
 * with the queens kept to the clause file, two queens never get through and three not sooner
 * (White taking queens whenever it can). The region's other routes for several queens at once,
 * through trades and sidesteps, belong to the global timing argument (docs/PSPACE-PLAN.md).
 */
export function check({ quiet = false, slow = true } = {}) {
  const fc = build();
  const { rows, file, crossing, stops, exit, goal: G } = fc;
  const errs = [];
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.join(' ')}`);
  }
  const corr = new Set([...file, fc.A, ...exit]);
  const up = file.filter(s => sq(s)[1] > sq(crossing)[1]);
  const { errs: cerrs } = checkCorridors(rows, [...corr], { answerable: true, only: up });
  errs.push(...cerrs);
  const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];
  const goal = (r) => at(r, sq(G)) === 'q';
  const noQueen = (r) => !r.some(row => row.includes('q'));
  const onFile = (r, mv) => corr.has(target(mv));
  const three = stops.slice(0, 3);
  const start3 = variant(rows, Object.fromEntries(three.map(q => [q, 'q'])));
  const memo = new Map();
  if (!forces(start3, goal, 5, { only: onFile, memo })) errs.push('three queens do not get through in 5 moves');
  if (forces(start3, goal, 4, { only: onFile, memo })) errs.push('three queens get through in 4 moves');
  const restricted = (r, t, mv) => (t === 'b' ? onFile(r, mv) : at(r, sq(target(mv))) === 'q');
  for (const qs of [[three[0], three[1]], [three[1], three[2]], [three[0], three[2]], ...(slow ? [three] : [])]) {
    const start = variant(rows, Object.fromEntries(qs.map(q => [q, 'q'])));
    const gph = explore(start, 'b', { max: 200000, stop: r => goal(r) || noQueen(r), only: restricted, eager: 'w' });
    const dist = solve(gph, goal).get('b:' + start.join('/'));
    if (qs.length === 2 && dist !== Infinity) errs.push(`queens on ${qs.join(' ')} get through in ${dist}`);
    if (qs.length === 3 && dist !== 5) errs.push(`three queens get through in ${dist} moves against White taking queens, not 5`);
  }
  if (!quiet || errs.length) console.log(errs.length ? `FAIL clause file\n  ${errs.join('\n  ')}` : 'OK   clause file: three queens from the region get through its altar in 5 moves, two never do');
  return errs.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === '--show') console.log(build().rows.join('\n'));
  else if (!check()) process.exitCode = 1;
}

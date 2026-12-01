/**
 * Channel crossings for black queens inside White's wall (docs/PSPACE-PLAN.md, "Crossings"),
 * found with scripts/design/crossing.py --hostile:
 *
 *   node scripts/gadgets/crossing.mjs     # check every crossing with the JS engine
 *
 * As in Fraenkel and Lichtenstein's Figure 5, Black's corridors are hostile lines through White's
 * wall (segment.mjs): two straight corridors cross at X and run on to the edge of the board. Each
 * corridor square is either lost, where White captures a black queen at once and Black cannot
 * recapture, or a stop, where the queen is safe and can only move along the corridors (or make a
 * capture that loses it at once). A queen slides past lost squares from stop to stop.
 * - island: X is a stop, so a queen may stop there and turn onto the other corridor;
 * - through: X is lost, and no stop has a move onto the other corridor, so a queen can pass X but
 *   cannot change corridors. With `late`, a queen may step across from a stop on one corridor
 *   to the other: it has stopped beside the crossing first, so it reaches the other corridor one
 *   move late (switchDistances checks this). For a file and a diagonal one such step, between
 *   the squares just below X (`besideX`), is unavoidable (see the plan).
 * With the corridors empty, neither side has any move.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';
import { legal, variant } from './controller.mjs';

const key = ([x, y]) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const parse = (m) => {
  const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/);
  return { from: mm[2], cap: mm[3] === 'x', to: mm[4] };
};
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];

/** The side to move can capture on sq so that the other side cannot recapture there. */
export function cleanCapture(rows, turn, sq) {
  const N = rows.length;
  const g = load(rows, turn);
  const at = (i) => `${i % N},${Math.floor(i / N)}`;
  for (const m of g.generateLegalMoves()) {
    if (!m.captured || at(m.to) !== sq) continue;
    const u = g.makeMoveFast(m);
    const re = g.generateLegalMoves().some(r => r.captured && at(r.to) === sq);
    g.unmakeMoveFast(m, u);
    if (!re) return true;
  }
  return false;
}

/** The squares of the two corridors: the runs of empty squares on the lines through X. */
export function corridors(rows, { X, A, B, XB = X }) {
  const N = rows.length;
  const empty = (x, y) => x >= 0 && y >= 0 && x < N && y < N && rows[N - 1 - y][x] === '.';
  const lineOf = (d, c) => {
    const out = [key(c)];
    for (const s of [1, -1]) {
      let [x, y] = [c[0] + s * d[0], c[1] + s * d[1]];
      while (empty(x, y)) { out.push(key([x, y])); x += s * d[0]; y += s * d[1]; }
    }
    return out;
  };
  return { a: lineOf(A, X), b: lineOf(B, XB) };
}

/**
 * The pair of squares beside a crossing of a file and a diagonal where a queen can always step
 * across: the diagonal square just below X, and the file square just below X.
 */
export function besideX(X, A, B) {
  const D = A[0] ? A : B;
  const below = D[1] > 0 ? [X[0] - D[0], X[1] - D[1]] : [X[0] + D[0], X[1] + D[1]];
  return [key(below), key([X[0], X[1] - 1])];
}

/** The two end squares of the corridor through X in direction d. */
export function corridorEnds(rows, X, d) {
  const N = rows.length;
  const empty = (x, y) => x >= 0 && y >= 0 && x < N && y < N && rows[N - 1 - y][x] === '.';
  return [1, -1].map(s => {
    let [x, y] = X;
    while (empty(x + s * d[0], y + s * d[1])) { x += s * d[0]; y += s * d[1]; }
    return key([x, y]);
  });
}

/**
 * Fewest black queen moves from `from` to a square of `to` on the board `rows`, where nothing else
 * moves and the queen stops only where it is not lost (squares of `to` count as stops). Captures
 * are left out: from a stop they lose the queen (checkCrossing checks that).
 */
export function queenDistance(rows, from, to) {
  const target = new Set(to);
  const lostAt = new Map();
  const lost = (s) => {
    if (!lostAt.has(s)) lostAt.set(s, cleanCapture(variant(rows, { [s]: 'q' }), 'w', s));
    return lostAt.get(s);
  };
  const seen = new Set([from]);
  let frontier = [from];
  for (let d = 1; frontier.length; d++) {
    const next = [];
    for (const s of frontier) {
      for (const m of legal(variant(rows, { [s]: 'q' }), 'b').map(parse)) {
        if (m.from !== s || m.cap || seen.has(m.to)) continue;
        if (target.has(m.to)) return d;
        seen.add(m.to);
        if (!lost(m.to)) next.push(m.to);
      }
    }
    frontier = next;
  }
  return Infinity;
}

/**
 * Engine check of a crossing. Returns { errs, stops }: the failures (empty when every requirement
 * holds) and the stops found among the corridor squares within `arm` of X (the others are lost).
 */
export function checkCrossing(rows, { X, A, B, XB = X, arm, kind, late = false }) {
  const errs = [];
  const { a, b } = corridors(rows, { X, A, B, XB });
  const all = new Set([...a, ...b]);
  const near = [...all].filter(s => { const [x, y] = sqOf(s); return Math.abs(x - X[0]) <= arm && Math.abs(y - X[1]) <= arm; }).sort();
  const along = (s) => {
    const out = new Set();
    for (const [dx, dy] of DIRS) {
      let [x, y] = sqOf(s);
      for (;;) { x += dx; y += dy; if (!all.has(key([x, y]))) break; out.add(key([x, y])); }
    }
    return out;
  };
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parse);
  const attacked = (s) => {
    // White attacks s if it could capture a black piece there (a rook stands in for the queen)
    const ms = moves({ [s]: 'r' }, 'w');
    return ms.some(m => m.to === s);
  };
  for (const side of ['w', 'b']) {
    const ms = moves({}, side);
    if (ms.length) errs.push(`corridors empty: ${side === 'w' ? 'White' : 'Black'} moves ${ms.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
  }
  const stops = [];
  for (const s of near) {
    if (cleanCapture(variant(rows, { [s]: 'q' }), 'w', s)) continue; // lost
    stops.push(s);
    if (attacked(s)) errs.push(`queen on ${s}: neither lost nor safe`);
    const reach = along(s);
    const mine = a.includes(s) ? a : b;
    const got = moves({ [s]: 'q' }, 'b');
    for (const m of got) {
      if (m.from !== s) { errs.push(`queen on ${s}: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if (!reach.has(m.to) || m.cap) {
        // off the corridors: it must lose the queen at once
        if (!cleanCapture(variant(rows, { [s]: '.', [m.to]: 'q' }), 'w', m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
      } else if (kind === 'through' && !late && s !== key(X) && m.to !== key(X) && !mine.includes(m.to) && !cleanCapture(variant(rows, { [m.to]: 'q' }), 'w', m.to)) {
        // a step across from one corridor onto the other (with `late` allowed: with the centre
        // lost it makes the queen a move late, which check() confirms with switchDistances)
        errs.push(`queen on ${s}: turns onto the other corridor at ${m.to}`);
      }
    }
    for (const t of reach) if (!got.some(m => m.from === s && m.to === t)) errs.push(`queen on ${s}: cannot reach ${t}`);
    const theirs = moves({ [s]: 'q' }, 'w');
    if (theirs.length) errs.push(`queen on ${s}: White moves ${theirs.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
  }
  if (kind === 'through' && key(XB) === key(X) && stops.includes(key(X))) errs.push(`a queen stopping on X = ${key(X)} is not lost`);
  if (kind === 'island' && !stops.includes(key(X))) errs.push(`X = ${key(X)} is not a stop`);
  return { errs, stops };
}

/**
 * A through-crossing of a file and a diagonal, all pawns: the diagonal y - x = X[1] - X[0] is the
 * boundary of White's wall (above it) and the pawn checkerboard (below it, black on the squares
 * right under the diagonal), which sits on Black's wall below row `seam`. The file x = X[0] runs
 * from the seam to the row below the top. `flip` mirrors the board left to right, so the diagonal
 * runs the other way. Kings: White's in the top corner inside its wall, Black's in a bottom corner.
 */
export function buildBoundary(N, X, { seam = 4, flip = false } = {}) {
  const off = X[1] - X[0];
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, (_, x) => {
    const d = y - x;
    if (y < seam) return 'p';
    if (d > off) return 'P';
    if (d === off) return y <= N - 2 ? '.' : 'P';
    return (x + y) % 2 === (((X[0] + X[1] - 1) % 2) + 2) % 2 ? 'p' : 'P';
  }));
  for (let y = seam; y <= N - 2; y++) g[y][X[0]] = '.';
  g[N - 1][0] = 'K';
  g[0][N - 1] = 'k';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(flip ? [...g[y]].reverse().join('') : g[y].join(''));
  return { rows, X: flip ? [N - 1 - X[0], X[1]] : X, A: [0, 1], B: flip ? [1, -1] : [1, 1] };
}

/** Islands found by crossing.py --hostile --captures (15 x 15). */
export const CROSSINGS = [
  {
    // crossing.py 1,1 1,-1 island 2 --hostile --captures: inside White's wall (from row 2 up)
    name: 'island of two diagonals',
    X: [7, 8], A: [1, 1], B: [1, -1], arm: 2, kind: 'island',
    rows: [
      'PPPPPPPPPPPPPPK',
      'PP.PPPPPPPPP.PP',
      'PPB.BNPNPRB.BPP',
      'PPPB.BPRRP.BPPP',
      'PPPNB.BNP.BNPPP',
      'PPPPRB.P.BNBPPP',
      'PPPBBNB.BPB.PPP',
      'PPPBPP.B.BPBPPP',
      'PPPNP.BNB.BPPPP',
      'PPPP.BNRNB.PPPP',
      'PPP.BNRNBNB.PPP',
      'PPPBPPPPPPPBPPP',
      'PPPPPPPPPPPPPPP',
      'ppppppppppppppp',
      'kpppppppppppppp',
    ],
  },
  {
    // crossing.py 0,1 1,1 island 2 --hostile --captures --seam -2 --margin 4: White's wall from
    // row 6 up, Black's below (it fails inside a solid White's wall, as the through-crossing does)
    name: 'island of a file and a diagonal, two rows above the seam',
    X: [7, 8], A: [0, 1], B: [1, 1], arm: 2, kind: 'island',
    rows: [
      'PPPPPPPPPPPPPPK',
      'PPPPPPP.PPPP.PP',
      'PNNRBBP.PP...PP',
      'PNNPNBP.PP.p.PP',
      'PNNNBBP...pPpPP',
      'PPNRNBP..pPpP.P',
      'PNPNBpP.pP.P..P',
      'PBPBpP..pppPp.P',
      'PPPpP.p.pbrbPpP',
      'pPpP.pp.p.p.bPp',
      'p.P..pp.PpPbPbp',
      'p..pprp.pBp.brp',
      'p..prrp.P.Pbprp',
      'ppppppppppppppp',
      'kpppppppppppppp',
    ],
  },
];

/**
 * A through-crossing of two diagonals of opposite colours, which share no square: A is y = x and B
 * is y = N - 1 - x (N even), crossing between the four squares of a block. White's wall lies above
 * both, Black's wall below both, and the two side wedges are pawn checkerboards (black right under
 * B on the left, right under A on the right). Two white rooks above the block defend the white
 * pawns a queen could take by moving straight through it. A queen changes diagonals only by stopping
 * first and stepping across the block: three moves, one more than at an island.
 */
export function buildOpposite(N, { seam = 3 } = {}) {
  const S = N - 1, c = (S - 1) / 2;
  // (the corridors stop a row below the top, where the pawn that ends each is defended)
  const onA = (x, y) => y === x && y >= seam && y <= N - 3;
  const onB = (x, y) => y === S - x && y >= seam && y <= N - 3;
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, (_, x) => {
    if (onA(x, y) || onB(x, y)) return '.';
    if (y < seam) return 'p';
    if (y === N - 1) return 'P';
    const aboveA = y > x, aboveB = y > S - x;
    if (aboveA && aboveB) return 'P';
    if (!aboveA && !aboveB) return 'p';
    return (x + y) % 2 === (aboveA ? 0 : 1) ? 'p' : 'P';
  }));
  g[c + 3][c] = 'R';
  g[c + 3][c + 1] = 'R';
  g[N - 1][c] = 'K';
  g[0][c] = 'k';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  return { rows, X: [c, c], XB: [c, c + 1], A: [1, 1], B: [1, -1] };
}

/** The boundary through-crossings at several sizes, both ways round. */
export function boundaryFamily() {
  const out = [];
  for (const N of [16, 20, 24]) {
    for (const flip of [false, true]) {
      const X = [Math.floor(N / 2) - 1, Math.floor(N / 2) + 1];
      out.push({ name: `through-crossing on the boundary, ${N}x${N}${flip ? ', mirrored' : ''}`, arm: 3, kind: 'through', late: true, ...buildBoundary(N, X, { flip }) });
    }
    out.push({ name: `diagonals of opposite colours, ${N}x${N}`, arm: 3, kind: 'through', late: true, ...buildOpposite(N) });
  }
  return out;
}

/**
 * Timing: from an end of either corridor, the fewest queen moves to an end of the other corridor.
 * An island takes 2 (stop on X, slide on); a through-crossing must take at least 3, so a queen that
 * changes corridors there arrives a move late.
 */
export function switchDistances(c) {
  const [a1, a2] = corridorEnds(c.rows, c.X, c.A), [b1, b2] = corridorEnds(c.rows, c.XB ?? c.X, c.B);
  return [[a1, [b1, b2]], [a2, [b1, b2]], [b1, [a1, a2]], [b2, [a1, a2]]].map(([f, t]) => queenDistance(c.rows, f, t));
}

export function check({ quiet = false } = {}) {
  let ok = true;
  for (const c of [...CROSSINGS, ...boundaryFamily()]) {
    const { errs, stops } = checkCrossing(c.rows, c);
    const dist = switchDistances(c);
    if (c.kind === 'island' && dist.some(d => d !== 2)) errs.push(`changing corridors takes ${dist.join(' ')} moves, not 2`);
    if (c.kind === 'through' && dist.some(d => d < 3)) errs.push(`changing corridors takes only ${Math.min(...dist)} moves`);
    ok &&= errs.length === 0;
    if (!quiet || errs.length) console.log(`${errs.length ? 'FAIL' : 'OK  '} ${c.name} (stops ${stops.join(' ')})${errs.length ? '\n  ' + errs.join('\n  ') : ''}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

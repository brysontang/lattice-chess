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
 *
 * The boards: islands found by z3 (CROSSINGS), the all-pawn through-crossing of a file and a
 * diagonal on the boundary of White's wall and the checkerboard (buildBoundary), the crossing of two
 * diagonals of opposite colours (buildOpposite), and whole regions of files and diagonals with
 * islands as a local patch (buildGrid, checkGrid).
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
export function queenDistance(rows, from, to, max = Infinity) {
  const target = new Set(to);
  const lostAt = new Map();
  const lost = (s) => {
    if (!lostAt.has(s)) lostAt.set(s, cleanCapture(variant(rows, { [s]: 'q' }), 'w', s));
    return lostAt.get(s);
  };
  const seen = new Set([from]);
  let frontier = [from];
  for (let d = 1; frontier.length && d <= max; d++) {
    const next = [];
    for (const s of frontier) {
      for (const m of legal(variant(rows, { [s]: 'q' }), 'b').map(parse)) {
        if (m.from !== s || m.cap || seen.has(m.to)) continue;
        if (target.has(m.to)) return d;
        seen.add(m.to);
        if (d < max && !lost(m.to)) next.push(m.to);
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
export function checkCrossing(rows, { X, A, B, XB = X, arm, kind, late = false, answerable = false }) {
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
  // a queen is lost where White takes it at once; with `answerable`, even if Black can take back
  const lostAt = (r, sq) => cleanCapture(r, 'w', sq) || (answerable && legal(r, 'w').map(parse).some(m => m.to === sq));
  for (const s of near) {
    if (lostAt(variant(rows, { [s]: 'q' }), s)) continue; // lost
    stops.push(s);
    if (attacked(s)) errs.push(`queen on ${s}: neither lost nor safe`);
    const reach = along(s);
    const mine = a.includes(s) ? a : b;
    const got = moves({ [s]: 'q' }, 'b');
    for (const m of got) {
      if (m.from !== s) { errs.push(`queen on ${s}: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if (!reach.has(m.to) || m.cap) {
        // off the corridors: it must lose the queen at once
        if (!lostAt(variant(rows, { [s]: '.', [m.to]: 'q' }), m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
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
 * Engine check of a whole region of corridors (`squares`, the empty corridor squares): with the
 * corridors empty neither side moves, and every corridor square is lost (White takes a black queen
 * there at once; cleanly unless `answerable`) or a stop, where the queen moves only along straight
 * runs of corridor squares or loses itself, and White has no move. Returns { errs, stops }.
 * `ignore(move)` leaves out moves that do not concern the corridors (on a board with other
 * gadgets, the moves those already have: `legal`'s strings).
 */
export function checkCorridors(rows, squares, { answerable = false, only = null, ignore = () => false } = {}) {
  const errs = [];
  const all = new Set(squares);
  const moves = (over, turn) => legal(variant(rows, over), turn).filter(m => !ignore(m)).map(parse);
  const lostAt = (r, sq) => cleanCapture(r, 'w', sq) || (answerable && legal(r, 'w').map(parse).some(m => m.to === sq));
  for (const side of ['w', 'b']) {
    const ms = moves({}, side);
    if (ms.length) errs.push(`corridors empty: ${side === 'w' ? 'White' : 'Black'} moves ${ms.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
  }
  const stops = [];
  for (const s of only ?? squares) {
    if (lostAt(variant(rows, { [s]: 'q' }), s)) continue;
    stops.push(s);
    if (moves({ [s]: 'r' }, 'w').some(m => m.to === s)) errs.push(`queen on ${s}: neither lost nor safe`);
    const reach = new Set();
    for (const [dx, dy] of DIRS) {
      let [x, y] = sqOf(s);
      for (;;) { x += dx; y += dy; if (!all.has(key([x, y]))) break; reach.add(key([x, y])); }
    }
    const got = moves({ [s]: 'q' }, 'b');
    for (const m of got) {
      if (m.from !== s) { errs.push(`queen on ${s}: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if ((m.cap || !reach.has(m.to)) && !lostAt(variant(rows, { [s]: '.', [m.to]: 'q' }), m.to)) errs.push(`queen on ${s}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
    }
    const theirs = moves({ [s]: 'q' }, 'w');
    if (theirs.length) errs.push(`queen on ${s}: White moves ${theirs.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
  }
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

// The island patch for buildGrid, found by z3 inside the grid (scripts/design/grid_patch.py),
// as changes relative to the crossing X: a black pawn replaces the white pawn that attacks X, three
// white rooks guard the file squares a queen can reach from X, and three squares are left empty.
const ISLAND = [[-2, 2, 'R'], [1, 2, '.'], [-2, 1, 'R'], [-2, 0, 'R'], [1, -1, 'p'], [2, -1, '.'], [2, -2, '.']];

// The strict patch for buildGrid (docs/PSPACE-PLAN.md, "Clocks"), found by z3 inside the grid
// (`grid_patch.py --strict`, margin 3, 1 minute): a through-crossing where no queen changes
// corridors. At a plain through-crossing a queen steps across between X+(-1,-1) on the diagonal
// and X+(0,-1) on the file. Here a white pawn on X+(1,-2) takes a queen on X+(0,-1), and the black
// pawn on X+(1,0) can only take back, so neither queen can step across, and a clock's file can
// cross a literal diagonal without letting a literal queen onto it. Changes relative to X.
export const STRICT = [[2, -3, 'P'], [3, -3, 'B'], [-3, -2, '.'], [1, -2, 'P'], [2, -2, 'B'], [3, -2, '.'], [2, -1, '.'], [-3, 0, 'B'], [1, 2, '.']];

/**
 * A crossing region: files (literal channels) cross (1,1) diagonals (clause channels). Between two
 * files a strip is a stack of walls: White's wall above each diagonal, the checkerboard below it
 * (black right under the diagonal), and halfway down to the next diagonal a seam of bishops (empty
 * squares on the checkerboard's black squares, white bishops under them). Below the last diagonal
 * the checkerboard sits on Black's wall (rows up to `yb`). Every crossing is a through-crossing;
 * `islands` lists the crossings that get the island patch instead, and `strict` those that get the
 * strict patch (no step across).
 * Files are 6 apart and run from row yb + 3 up, on a black pawn; diagonals are y - x = o for o in
 * `diags` (decreasing), 21 apart in the grids tested (the seams then lie far from every crossing,
 * so every crossing has the same surroundings).
 * Where a seam meets a file, one file square is answerable: White takes a queen there and Black
 * takes back with a pawn (see the plan, "Beside a file").
 *
 * With `bottom` (a row), the grid ends in White's wall instead: below the last diagonal a seam of
 * bishops, as if another diagonal lay `gap` below it, and White's wall from there down to Black's
 * wall at `yb`. Files then start at row `bottom`, on a white bishop, so that corridors can come
 * up into the region from below through White's wall (docs/PSPACE-PLAN.md, "A tiny instance").
 *
 * `seamGap[j]`, where given, puts the seam under diagonal j where it would lie if the next
 * diagonal down were `seamGap[j]` below it: with 21, the seam keeps its usual place under that
 * diagonal however far below the next one lies, and the White's wall between grows. Returns
 * { rows, corridors, crossings, seamRow }, where seamRow(x, j) is the seam's row under diagonal j
 * in the strip of column x.
 */
export function buildGrid({ N, files, diags, yb, islands = [], strict = [], bottom = null, gap = 21, seamGap = [] }) {
  const pb = (((diags[diags.length - 1] - 1) % 2) + 2) % 2;
  if (bottom === null) for (const a of files) if ((a + yb) % 2 !== pb) throw new Error(`file ${a}: its cap would touch white pawns (choose yb of the other parity)`);
  const seams = bottom === null ? diags : [...diags, diags[diags.length - 1] - gap];
  const fileSet = new Set(files);
  const edges = [-1, ...files, N];
  const strip = (x) => files.filter(a => a < x).length;
  const at = (x, y) => {
    if (y <= yb) return 'p';
    if (y === N - 1) return 'P';
    // files end two rows above Black's wall, on a black pawn (white pawns next to Black's wall are
    // undefended, so no queen may reach them); or, with `bottom`, in White's wall on a bishop
    if (fileSet.has(x)) {
      if (bottom !== null) return y >= bottom && y <= N - 2 ? '.' : y === bottom - 1 ? 'B' : at0(x, y);
      return y >= yb + 3 && y <= N - 2 ? '.' : y === yb + 2 ? 'p' : at0(x, y);
    }
    return at0(x, y);
  };
  // the seam under diagonal j in the strip of column x: halfway between the two diagonals'
  // crossings of this strip, so that it is far from every crossing (all crossings then have the
  // same surroundings)
  const seamRow = (x, j) => {
    const black = (((diags[j] - 1) % 2) + 2) % 2;
    const i = strip(x), lo = edges[i] + 1, hi = edges[i + 1] - 1;
    const below = seamGap[j] !== undefined ? diags[j] - seamGap[j] : seams[j + 1];
    let r = Math.floor((hi + below + 4 + lo + diags[j] - 2) / 2);
    const edge = fileSet.has(lo - 1) ? lo : hi; // a column beside a file holds pawns in the seam row
    if ((edge + r) % 2 === black) r++;
    return r;
  };
  const at0 = (x, y) => {
    const t = y - x;
    if (diags.includes(t) && y >= yb + 3) return '.';
    if (t > diags[0]) return 'P';
    const j = diags.findIndex((o, k) => t < o && (k === diags.length - 1 || t > diags[k + 1]));
    const black = (((diags[j] - 1) % 2) + 2) % 2;
    const C = (x + y) % 2 === black ? 'p' : 'P';
    if (j === seams.length - 1) return C;
    const r = seamRow(x, j);
    if (r - 1 <= yb + 1) return C;
    if (y > r) return C;
    if (y === r) return (x + y) % 2 === black ? '.' : 'P';
    if (y === r - 1) return (x + r) % 2 === black ? 'B' : 'P';
    return 'P';
  };
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, (_, x) => at(x, y)));
  // above each file's top end: a white pawn defended from beside the file, or a black bishop
  for (const a of files) if (g[N - 2][a - 1] === 'p' && g[N - 2][a + 1] === 'p') g[N - 1][a] = 'b';
  // beyond each diagonal's top end (on the top row): a black pawn that cannot move, or else a
  // white pawn defended by a white pawn beside the end
  for (const o of diags) {
    const xt = N - 2 - o;
    if (xt < 0 || xt + 2 >= N) continue;
    if (g[N - 2][xt + 1] !== '.' && 'p.'.includes(g[N - 2][xt + 2])) g[N - 1][xt + 1] = 'p';
    else g[N - 2][xt + 2] = 'P';
  }
  for (const [x0, y0] of islands) for (const [dx, dy, c] of ISLAND) g[y0 + dy][x0 + dx] = c;
  for (const [x0, y0] of strict) for (const [dx, dy, c] of STRICT) g[y0 + dy][x0 + dx] = c;
  g[N - 1][0] = 'K';
  g[0][N - 1] = 'k';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const corridors = [];
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) if (g[y][x] === '.' && (fileSet.has(x) || diags.includes(y - x))) corridors.push(key([x, y]));
  const isle = new Set(islands.map(key)), strictSet = new Set(strict.map(key));
  const crossings = [];
  for (const a of files) for (const o of diags) {
    const k = key([a, a + o]);
    if (a + o >= yb + 2 && a + o <= N - 2) crossings.push({ X: [a, a + o], kind: isle.has(k) ? 'island' : strictSet.has(k) ? 'strict' : 'through' });
  }
  return { rows, corridors, crossings, seamRow };
}

/**
 * Engine check of a grid from buildGrid: with the corridors empty nobody moves; every corridor
 * square within `arm` of a crossing in `at` (default: all crossings) is lost (answerable captures
 * allowed) or a stop; an island's centre is a stop and changing corridors there takes 2 moves; a
 * through-crossing's centre is lost and changing corridors there takes at least 3; at a strict
 * crossing no stop of one corridor has a move onto a stop of the other (`stepsAcross`). `ignore`
 * as for `checkCorridors`. With `local`, the times to change corridors are measured within `arm`
 * of the crossing (`localSwitch`) rather than between the corridors' far ends, which on a huge
 * board lie far away.
 */
export function checkGrid(g, { arm = 2, at = null, ignore = () => false, local = false } = {}) {
  const errs = [];
  const which = at ? g.crossings.filter(c => at.some(x => key(x) === key(c.X))) : g.crossings;
  const near = g.corridors.filter(s => {
    const [x, y] = sqOf(s);
    return which.some(c => Math.abs(x - c.X[0]) <= arm && Math.abs(y - c.X[1]) <= arm);
  });
  errs.push(...checkCorridors(g.rows, g.corridors, { answerable: true, only: near, ignore }).errs);
  for (const c of which) {
    const k = key(c.X);
    const lost = legal(variant(g.rows, { [k]: 'q' }), 'w').some(m => m.endsWith('x' + k));
    // (searched to depth 2 only: an island needs exactly 2 moves, a through-crossing more)
    const d = local ? localSwitch(g.rows, c.X, arm) : switchDistances({ rows: g.rows, X: c.X, A: [0, 1], B: [1, 1] }, 2);
    if (c.kind === 'island' && (lost || d.some(v => v !== 2))) errs.push(`island at ${k}: centre ${lost ? 'lost' : 'a stop'}, changing corridors takes ${d.join(' ')}`);
    if (c.kind !== 'island' && (!lost || d.some(v => v <= 2))) errs.push(`${c.kind} crossing at ${k}: centre ${lost ? 'lost' : 'a stop'}, changing corridors takes ${d.join(' ')}`);
    if (c.kind === 'strict') for (const [s, t] of stepsAcross(g.rows, g.corridors, c.X, arm)) errs.push(`strict crossing at ${k}: a queen steps across from ${s} to ${t}`);
  }
  return errs;
}

/**
 * `switchDistances` measured near the crossing X of a file and a diagonal, for a board too large to
 * search from the corridors' far ends. Coming from far along one corridor, a queen stops in one
 * move on any square of it within `arm` of X where White cannot take her (an answerable capture
 * loses her too, as in `checkCorridors` and `stepsAcross`); she then needs L moves, within `arm`
 * of X and stopping only on such squares, to stand on such a square of the other corridor; and
 * one more move slides her on along it. Returns [file to diagonal, diagonal to file], each 2 + L,
 * as the far ends would give: 2 at an island (L = 0: X is a stop), at least 3 at a through-crossing,
 * Infinity at a strict one (searched to L = 2, as in `checkGrid`).
 */
export function localSwitch(rows, X, arm = 2) {
  const N = rows.length;
  const empty = (x, y) => x >= 0 && y >= 0 && x < N && y < N && rows[N - 1 - y][x] === '.';
  const box = (s) => { const [x, y] = sqOf(s); return Math.abs(x - X[0]) <= arm && Math.abs(y - X[1]) <= arm; };
  const lostAt = new Map();
  const stop = (s) => {
    if (!lostAt.has(s)) lostAt.set(s, legal(variant(rows, { [s]: 'q' }), 'w').some(m => m.endsWith('x' + s)));
    return !lostAt.get(s);
  };
  const stops = (dirs) => {
    const out = [key(X)];
    for (const [dx, dy] of dirs) for (let t = 1; t <= arm && empty(X[0] + t * dx, X[1] + t * dy); t++) out.push(key([X[0] + t * dx, X[1] + t * dy]));
    return out.filter(stop);
  };
  const file = stops([[0, 1], [0, -1]]), diag = stops([[1, 1], [-1, -1]]);
  const L = (from, to) => {
    const target = new Set(to);
    if (from.some(s => target.has(s))) return 0;
    const seen = new Set(from);
    let frontier = from;
    for (let d = 1; frontier.length && d <= 2; d++) {
      const next = [];
      for (const s of frontier) {
        for (const m of legal(variant(rows, { [s]: 'q' }), 'b').map(parse)) {
          if (m.from !== s || m.cap || seen.has(m.to) || !box(m.to)) continue;
          if (target.has(m.to)) return d;
          seen.add(m.to);
          if (stop(m.to)) next.push(m.to);
        }
      }
      frontier = next;
    }
    return Infinity;
  };
  return [2 + L(file, diag), 2 + L(diag, file)];
}

/**
 * The moves by which a black queen changes corridors at the crossing X of a file and a diagonal,
 * from a stop within `arm` of X on one corridor to a square of the other where it is not lost
 * (answerable captures count as lost): [from, to] pairs.
 */
export function stepsAcross(rows, corridors, X, arm = 3) {
  const all = new Set(corridors), out = [];
  const lostAt = (r, sq) => cleanCapture(r, 'w', sq) || legal(r, 'w').some(m => m.endsWith('x' + sq));
  const onFile = (s) => sqOf(s)[0] === X[0], onDiag = (s) => { const [x, y] = sqOf(s); return y - x === X[1] - X[0]; };
  for (const s of corridors) {
    const [x, y] = sqOf(s);
    if (Math.abs(x - X[0]) > arm || Math.abs(y - X[1]) > arm || lostAt(variant(rows, { [s]: 'q' }), s)) continue;
    const mine = onFile(s) ? onFile : onDiag;
    for (const m of legal(variant(rows, { [s]: 'q' }), 'b').map(parse)) {
      if (m.from !== s || m.cap || !all.has(m.to) || mine(m.to)) continue;
      if (!lostAt(variant(rows, { [s]: '.', [m.to]: 'q' }), m.to)) out.push([s, m.to]);
    }
  }
  return out;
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
export function switchDistances(c, max = Infinity) {
  const [a1, a2] = corridorEnds(c.rows, c.X, c.A), [b1, b2] = corridorEnds(c.rows, c.XB ?? c.X, c.B);
  return [[a1, [b1, b2]], [a2, [b1, b2]], [b1, [a1, a2]], [b2, [a1, a2]]].map(([f, t]) => queenDistance(c.rows, f, t, max));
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

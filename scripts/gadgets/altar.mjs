/**
 * Altars (docs/PSPACE-PLAN.md, "Altars"): where a clause's queens fight their way past a white
 * pawn backed by a battery of white pieces. It takes one queen more than the battery has pieces, so
 * only a clause whose literals have all sent their queens gets one through.
 *
 *   node scripts/gadgets/altar.mjs     # check the altar with the JS engine
 *
 * The engine checks the fight by solving the game it is part of, with both sides allowed to pass
 * at any time (in the machine each has other moves: its clock or its attack). Black wins this
 * game when a queen eats the last piece of the delay line. Two bounds pin the fight down:
 * - Black, moving its queens only along the corridor, forces the win in a given number of moves
 *   against every White defence (`forces`);
 * - White, taking a queen whenever it can and passing otherwise, holds Black to that number or
 *   stops it for ever, against every Black move, sacrifices included (`explore` and `solve`).
 */
import { pathToFileURL } from 'node:url';
import { legal, variant, track } from './controller.mjs';
import { cleanCapture } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
export const at = (rows, [x, y]) => rows[rows.length - 1 - y][x];

/** The position after the move "Pa,b-c,d" / "Pa,bxc,d" (no castling, promotion or en passant). */
export function apply(rows, mv) {
  const m = mv.match(/^([A-Z])(\d+),(\d+)([-x])(\d+),(\d+)$/);
  const from = [+m[2], +m[3]];
  const to = [+m[5], +m[6]];
  return variant(rows, { [key(from)]: '.', [key(to)]: at(rows, from) });
}

/**
 * Every position reachable from (rows, turn) when both sides may also pass. Returns a Map from a
 * position key to { rows, turn, succ }, where succ lists the keys of the positions after each
 * move, the pass last. Positions where `stop(rows)` holds are decided and not expanded. With
 * `only(rows, turn, move)`, a side's other moves are left out: that restricts the side to a
 * strategy, so a win found for it still holds in the full game. A side listed in `eager` passes
 * only when it has no allowed move.
 */
export function explore(rows, turn, { max = 100000, stop = () => false, only = () => true, eager = '' } = {}) {
  const id = (r, t) => `${t}:${r.join('/')}`;
  const graph = new Map();
  const todo = [[rows, turn]];
  graph.set(id(rows, turn), null);
  while (todo.length) {
    const [r, t] = todo.pop();
    if (stop(r)) {
      // decided: not expanded
      graph.set(id(r, t), { rows: r, turn: t, succ: [] });
      continue;
    }
    const other = t === 'w' ? 'b' : 'w';
    const next = legal(r, t).filter(mv => only(r, t, mv)).map(mv => apply(r, mv));
    if (!eager.includes(t) || !next.length) next.push(r);
    const succ = [];
    for (const n of next) {
      const k = id(n, other);
      succ.push(k);
      if (!graph.has(k)) {
        if (graph.size >= max) throw new Error(`more than ${max} positions`);
        graph.set(k, null);
        todo.push([n, other]);
      }
    }
    graph.set(id(r, t), { rows: r, turn: t, succ });
  }
  return graph;
}

/**
 * For each position, the number of Black moves within which Black can force `goal` (a predicate
 * on rows), or Infinity if it cannot: retrograde analysis over the whole graph.
 */
export function solve(graph, goal) {
  const dist = new Map();
  for (const [k, n] of graph) dist.set(k, goal(n.rows) ? 0 : Infinity);
  for (let changed = true; changed;) {
    changed = false;
    for (const [k, n] of graph) {
      if (dist.get(k) === 0) continue;
      if (!n.succ.length) continue;
      const ds = n.succ.map(s => dist.get(s));
      // Black picks its fastest move (each costs one); White its slowest reply
      const d = n.turn === 'b' ? 1 + Math.min(...ds) : Math.max(...ds);
      if (d < dist.get(k)) {
        dist.set(k, d);
        changed = true;
      }
    }
  }
  return dist;
}

/**
 * Whether Black, to move, can force `goal` within k of its own moves, against every White reply
 * (all legal moves and the pass). Black is limited to the moves `only(rows, move)` allows and
 * does not pass, so a win found here holds in the full game. Depth-first, memoized. On a board
 * with other gadgets, `ignore(move)` leaves out White's replies there (they act as passes here),
 * and `id(rows)` keys the memo (by default the whole board).
 */
export function forces(rows, goal, k, { only = () => true, memo = new Map(), ignore = () => false, id: idOf = (r) => r.join('/') } = {}) {
  if (goal(rows)) return true;
  if (k === 0) return false;
  const id = `${k}:${idOf(rows)}`;
  if (memo.has(id)) return memo.get(id);
  let win = false;
  // captures first: the winning line is usually made of them, and the search stops at a win
  const moves = legal(rows, 'b').filter(mv => only(rows, mv));
  moves.sort((a, b) => Number(b.includes('x')) - Number(a.includes('x')));
  for (const mv of moves) {
    const r1 = apply(rows, mv);
    if (goal(r1)) { win = true; break; }
    if (k === 1) continue;
    const replies = legal(r1, 'w').filter(w => !ignore(w)).map(w => apply(r1, w));
    replies.push(r1);
    if (replies.every(r2 => forces(r2, goal, k - 1, { only, memo, ignore, id: idOf }))) { win = true; break; }
  }
  memo.set(id, win);
  return win;
}

/**
 * A position's key for a search's memo: the squares where it differs from `ref`, read off its
 * differences when it is tracked from `ref` (`track` in controller.mjs).
 */
export const diffId = (ref) => (rows) => {
  const N = rows.length;
  if (rows.ref && rows.ref === (ref.ref ?? ref)) {
    const out = [];
    for (const [i, c] of rows.diff) { const x = i % N; out.push([N - 1 - (i - x) / N, x, c]); }
    return out.sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(([r, x, c]) => `${x},${r}${c}`).join(' ');
  }
  const out = [];
  for (let r = 0; r < N; r++) if (rows[r] !== ref[r]) for (let x = 0; x < N; x++) if (rows[r][x] !== ref[r][x]) out.push(`${x},${r}${rows[r][x]}`);
  return out.join(' ');
};

/**
 * `forces` counted as the race counts it (docs/PSPACE-PLAN.md, "The whole game as races"): a move
 * White makes here costs both sides a move, since Black answers it here too, and only White's
 * passes (its moves elsewhere: its clock, its own attack) count. Black to move reaches `goal`,
 * whatever White does, before White has passed more than `passes` times, within `cap` moves of
 * Black's. White's moves here are free, however many, so a refill that costs White a move and
 * Black a capture changes nothing.
 */
export function forcesPasses(rows, goal, passes, cap, { only = () => true, memo = new Map(), ignore = () => false, id: idOf = (r) => r.join('/') } = {}) {
  rows = track(rows);
  if (goal(rows)) return true;
  if (cap === 0) return false;
  // a win within some cap holds within any larger one, a loss within any smaller one: the memo
  // keeps the smallest cap known to win and the largest known to lose
  const id = `${passes}:${idOf(rows)}`;
  const known = memo.get(id) ?? { win: Infinity, lose: 0 };
  if (cap >= known.win) return true;
  if (cap <= known.lose) return false;
  const opts = { only, memo, ignore, id: idOf };
  let win = false;
  const moves = legal(rows, 'b', mv => only(rows, mv));
  moves.sort((a, b) => Number(b.includes('x')) - Number(a.includes('x')));
  for (const mv of moves) {
    const r1 = apply(rows, mv);
    if (goal(r1)) { win = true; break; }
    // White may always pass, which needs a pass to spare and a move of Black's after it
    if (cap === 1 || passes === 0 || !forcesPasses(r1, goal, passes - 1, cap - 1, opts)) continue;
    if (legal(r1, 'w', w => !ignore(w)).every(w => forcesPasses(apply(r1, w), goal, passes, cap - 1, opts))) { win = true; break; }
  }
  const k2 = memo.get(id) ?? { win: Infinity, lose: 0 };
  if (win) k2.win = Math.min(k2.win, cap); else k2.lose = Math.max(k2.lose, cap);
  memo.set(id, k2);
  return win;
}

/** A move for Black that wins as `forcesPasses` counts it, leaving White the fewest passes (at most `passes`); null if there is none. */
export function passesMove(rows, goal, passes, cap, opts = {}) {
  const { only = () => true, ignore = () => false } = opts;
  const o = { ...opts, memo: opts.memo ?? new Map() };
  rows = track(rows);
  const moves = legal(rows, 'b', mv => only(rows, mv));
  for (let p = 0; p <= passes; p++) {
    for (const mv of moves) {
      const r1 = apply(rows, mv);
      if (goal(r1)) return mv;
      if (p === 0 || cap === 1) continue;
      if (forcesPasses(r1, goal, p - 1, cap - 1, o) && legal(r1, 'w', w => !ignore(w)).every(w => forcesPasses(apply(r1, w), goal, p, cap - 1, o))) return mv;
    }
  }
  return null;
}

const sq = (s) => s.split(',').map(Number);
const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];

/**
 * Engine check of an altar. `spec`: { rows, A, bat, gap, del, below, beyond, queue }, squares as
 * "x,y" strings: the altar square; the battery, nearest A first; the exit's lost squares before
 * the delay line (optional); the delay line, from A; the corridor below A and past the delay
 * line; the queue's stops (some of the squares below A, nearest A first). With b battery pieces and d delay pieces, it checks:
 * - with no queen, neither side has a move;
 * - a queen alone at a stop is safe, White has no move, and the queen's moves off the corridor
 *   lose it at once; on any other corridor square below A or past the delay line, it is lost;
 * - the fight, for every placement of queens at the stops: with b + 1 queens, Black forces a queen
 *   onto the last delay square in b + 1 + d moves, moving queens only along the corridor, whatever
 *   White does; and not sooner, even with sacrifices, as White takes queens whenever it can. With
 *   b queens or fewer, White prevents it for ever that way;
 * - no backlash: however the fight ends, White's pieces can never reach the corridor below A,
 *   which leads back into Black's crossing region.
 * Returns a list of errors.
 */
export function checkAltar(spec, { fight = true } = {}) {
  const { rows, A, bat, del, below, beyond, queue, gap = [] } = spec;
  const errs = [];
  const corr = new Set([...below, A, ...gap, ...del, ...beyond]);
  const queenAt = (k) => variant(rows, { [k]: 'q' });
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.join(' ')}`);
  }
  for (const k of queue) {
    const r = queenAt(k);
    const w = legal(r, 'w');
    if (w.length) errs.push(`queen at stop ${k}: White moves ${w.join(' ')}`);
    for (const mv of legal(r, 'b')) {
      const t = target(mv);
      if (!mv.startsWith('Q' + k)) errs.push(`queen at stop ${k}: Black moves ${mv}`);
      else if (!corr.has(t) && !cleanCapture(variant(r, { [k]: '.', [t]: 'q' }), 'w', t)) errs.push(`queen at stop ${k}: ${mv} does not lose it`);
    }
  }
  // squares past the delay line are reached only once it is eaten and the battery spent
  const spent = Object.fromEntries([A, ...bat, ...del].map(k => [k, '.']));
  for (const k of below) if (!queue.includes(k) && !cleanCapture(queenAt(k), 'w', k)) errs.push(`a queen on ${k} is not lost`);
  for (const k of beyond) if (!cleanCapture(variant(rows, { ...spent, [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
  const open = Object.fromEntries([A, ...bat].map(k => [k, '.']));
  for (const k of gap) if (!cleanCapture(variant(rows, { ...open, [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
  if (!fight) return errs;
  const last = del[del.length - 1];
  const goal = (r) => at(r, sq(last)) === 'q';
  const noQueen = (r) => !r.some(row => row.includes('q'));
  const want = bat.length + 1 + del.length;
  // every way of placing up to b + 1 queens at the stops
  const subsets = (xs, m) => (m === 0 ? [[]] : xs.flatMap((x, i) => subsets(xs.slice(i + 1), m - 1).map(r => [x, ...r])));
  const placements = [];
  for (let m = 1; m <= Math.min(queue.length, bat.length + 1); m++) placements.push(...subsets(queue, m));
  for (const qs of placements) {
    const m = qs.length;
    const start = variant(rows, Object.fromEntries(qs.map(k => [k, 'q'])));
    // White's strategy: take a queen whenever it can (any such capture), otherwise pass. Against
    // it, Black (every move allowed, sacrifices included) needs at least this many moves, so it
    // cannot be faster against White's best play either
    const queenTaken = (r, t, mv) => t === 'b' || at(r, sq(target(mv))) === 'q';
    let g;
    try {
      g = explore(start, 'b', { max: 200000, stop: r => goal(r) || noQueen(r), only: queenTaken, eager: 'w' });
    } catch (e) {
      // a queen that White cannot take roams through the walls
      errs.push(`queens on ${qs.join(' ')}: ${e.message} (a queen gets loose)`);
      continue;
    }
    const d = solve(g, goal).get('b:' + start.join('/'));
    if (m <= bat.length) {
      if (d !== Infinity) errs.push(`queens on ${qs.join(' ')} get through in ${d} moves`);
      continue;
    }
    if (d < want) errs.push(`queens on ${qs.join(' ')} get through in ${d} < ${want} moves`);
    // and Black, moving queens only along the corridor, forces it in that many against any defence
    if (!forces(start, goal, want, { only: (r, mv) => corr.has(target(mv)) })) errs.push(`queens on ${qs.join(' ')} do not get through in ${want} moves`);
  }
  // backlash: where the fight ends, White's pieces stay out of the corridor below A
  const piece = at(rows, sq(bat[0]));
  const ends = [variant(rows, spent)];
  for (let m = 1; m <= bat.length; m++) ends.push(variant(rows, { [A]: piece, ...Object.fromEntries(bat.slice(0, m).map(k => [k, '.'])) }));
  for (const r of ends) {
    const reach = whiteReach(r.map(row => row.replace(/q/g, '.')));
    const bad = below.filter(k => reach.has(k));
    if (bad.length) errs.push(`White's pieces may reach ${bad.join(' ')} below A`);
  }
  return errs;
}

/**
 * The squares White's pieces could ever reach from `rows` while Black only passes, over-
 * approximated by a fixpoint: a square may become empty once its piece has a move, and a piece
 * type may reach a square if it has a move there from a square it may reach, through squares that
 * may be empty (timing ignored). Returns a Map from "x,y" to the set of piece letters that may
 * stand there. Pawns push and take black pieces; there must be no white knights or queens.
 */
export function whiteReach(rows) {
  const N = rows.length;
  const on = (x, y) => x >= 0 && y >= 0 && x < N && y < N;
  const k = (x, y) => `${x},${y}`;
  const empty = new Set();
  const black = new Set();
  const reach = new Map();
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const c = rows[N - 1 - y][x];
      if (c === '.') empty.add(k(x, y));
      else if (c === c.toUpperCase()) {
        if (c === 'N' || c === 'Q') throw new Error('whiteReach: no knights or queens');
        reach.set(k(x, y), new Set([c]));
      } else black.add(k(x, y));
    }
  }
  const free = (x, y) => empty.has(k(x, y));
  const DIRS = { R: [[1, 0], [-1, 0], [0, 1], [0, -1]], B: [[1, 1], [1, -1], [-1, 1], [-1, -1]] };
  DIRS.K = [...DIRS.R, ...DIRS.B];
  for (let changed = true; changed;) {
    changed = false;
    for (const [s, ps] of [...reach]) {
      const [x, y] = s.split(',').map(Number);
      for (const p of [...ps]) {
        const targets = [];
        if (p === 'P') {
          if (on(x, y + 1) && free(x, y + 1)) targets.push([x, y + 1]);
          for (const dx of [-1, 1]) if (black.has(k(x + dx, y + 1))) targets.push([x + dx, y + 1]);
        } else {
          for (const [dx, dy] of DIRS[p]) {
            for (let t = 1; on(x + t * dx, y + t * dy); t++) {
              const [tx, ty] = [x + t * dx, y + t * dy];
              if (free(tx, ty) || black.has(k(tx, ty))) targets.push([tx, ty]);
              if (!free(tx, ty) || p === 'K') break;
            }
          }
        }
        for (const [tx, ty] of targets) {
          const t = k(tx, ty);
          if (!empty.has(s)) { empty.add(s); changed = true; }
          if (black.has(t) && !empty.has(t)) { empty.add(t); changed = true; }
          if (!reach.has(t)) reach.set(t, new Set());
          if (!reach.get(t).has(p)) { reach.get(t).add(p); changed = true; }
        }
      }
    }
  }
  return reach;
}

/**
 * An altar with one rook, found with z3 (`scripts/design/altar.py --in 1,1 --out 1,-1 --bat 0,1
 * --b 1 --delay 2 --size 19 --at 10,11 --queue 2 --qstart 0 --delaypieces --final`), 19 x 19.
 * Black's clause corridor comes up the diagonal from (3,4) to the altar pawn on A = (10,11). The
 * rook above A on (10,12) takes back. The corridor turns at A: the queen that gets through leaves
 * down the other diagonal, eats the two rooks of the delay line on (11,10) and (12,9), and runs on
 * to (17,4). Queens wait their turn at the stops (9,10), right below A, and (7,8). In the whole
 * fight White has no move but the rook's.
 */
export const ALTAR_ROWS = [
  'KPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPRBPBBPPPPPP',
  'PPPPPPPPPRPPBPPPPPP',
  'PPPPPPPBRPRPRBPPPPP',
  'PPPPPPPBPPPPPBBPPPP',
  'PPPPPRBRB.BRBPBBPPP',
  'PPPPPBPB.BRBRBPRRPP',
  'PPPPPPB.BPBRB.PPBPP',
  'PPPPPB.BRRRRPB.PRPP',
  'PPPPP.BPRBPBBPB.PPP',
  'PPPP.BPPPPPPRRPB.PP',
  'PPP.BPPPPPPPPPPPB.P',
  'PPPBPPPPPPPPPPPPPBP',
  'PPPPPPPPPPPPPPPPPPP',
  'ppppppppppppppppppp',
  'kpppppppppppppppppp',
];

export const ALTAR = {
  rows: ALTAR_ROWS,
  A: '10,11',
  bat: ['10,12'],
  del: ['11,10', '12,9'],
  below: ['9,10', '8,9', '7,8', '6,7', '5,6', '4,5', '3,4'],
  beyond: ['13,8', '14,7', '15,6', '16,5', '17,4'],
  queue: ['9,10', '7,8'],
};

export function check({ quiet = false } = {}) {
  const errs = checkAltar(ALTAR);
  if (!quiet || errs.length) console.log(errs.length ? `FAIL altar\n  ${errs.join('\n  ')}` : 'OK   altar: two queens get through one rook in 4 moves, one queen never does');
  return errs.length === 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

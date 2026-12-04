/**
 * Knight-snake race: forced wins of length ~N²/12 (see lean/LatticeChess/KnightSnake.lean).
 *
 *   node scripts/gadgets/snake.mjs check     # check the snake boards with the JS engine
 *   node scripts/gadgets/snake.mjs show H    # print the starting 2H x 2H board
 *   node scripts/gadgets/snake.mjs lean H    # the same, as Lean rows for KnightSnake.lean
 *
 * Each half of a 2H x 2H board is a wall of one colour's pawns (back to back, as in race.mjs).
 * Through each wall runs a knight route that snakes back and forth: `m` horizontal segments
 * of `w` cells (a zigzag between two rows, one knight move per cell), joined by one extra
 * cell per turn. The route ends at a cell from which the knight checks the enemy king in its
 * pocket. A route of length ~H²/3 = N²/12 needs that many knight moves, one per cell.
 *
 * Column 0 of each half is a reservoir: a pawn at the bottom of an empty corridor. Pushing
 * it resets the fifty-move clock, so the long race can be played under the fifty-move rule.
 */
import { pathToFileURL } from 'node:url';
import { ChessGame } from '../../src/engine/board.js';
import { wins, loses } from './race.mjs';

export const X0 = 4; // first column of the segments
export const R0 = 2; // lower row of segment 0

/** Sizes for the 2H x 2H board: widest even segment, most (odd) segments, reservoir length. */
export function params(H) {
  let w = H - 3;
  if (w % 2) w -= 1;
  let m = Math.floor((H - 5) / 3);
  if (m % 2 === 0) m -= 1;
  return { w, m, l: m };
}

/** Local square of route cell (s, t): segment s, offset t (t = w is the turn cell). */
export function cellSq(w, s, t) {
  const xL = X0 + 2 * (w - 1);
  if (t < w) {
    return [s % 2 === 0 ? X0 + 2 * t : xL - 2 * t, R0 + 3 * s + (1 - (t % 2))];
  }
  return [s % 2 === 0 ? xL + 1 : X0 - 1, R0 + 3 * s + 2];
}

/** Route index of (s, t), and its inverse on a route of m segments of w cells. */
export const idxOf = (w, s, t) => s * (w + 1) + t;
export const stOf = (w, k) => [Math.floor(k / (w + 1)), k % (w + 1)];

// Euclidean mod/div as in Lean's Int.emod / Int.ediv (the divisors here are positive)
const emod = (a, b) => ((a % b) + b) % b;
const ediv = (a, b) => (a - emod(a, b)) / b;

/**
 * The closed-form classifier of KnightSnake.lean: what stands on local square (u, v) of a
 * half with segments of w cells, m segments. Returns 'cell' | 'bishop' | 'knight' | 'rook' |
 * 'king' | 'pawn'.
 */
export function tag(w, m, u, v) {
  const xL = X0 + 2 * (w - 1);
  const isCell = (u, v) => {
    if (v < R0 || ediv(v - R0, 3) >= m) return false;
    const s = ediv(v - R0, 3), e = emod(v - R0, 3);
    if (e === 2) return (emod(s, 2) === 0 && u === xL + 1) || (emod(s, 2) === 1 && u === X0 - 1);
    return emod(u - X0, 2) === 0 && X0 <= u && u <= xL && e === emod(1 + ediv(u - X0, 2) + s, 2);
  };
  // first cell of a segment s >= 1: (xL, .) after a right turn, (X0, .) after a left turn
  const isFirst = (u, v) => {
    if (v < R0 + 3 || ediv(v - R0, 3) >= m || emod(v - R0, 3) !== 1) return false;
    const s = ediv(v - R0, 3);
    return (emod(s, 2) === 1 && u === xL) || (emod(s, 2) === 0 && u === X0);
  };
  const R = R0 + 3 * (m - 1); // the last segment (m odd: it runs rightward)
  if (isCell(u, v)) return 'cell';
  if (isCell(u, v + 1)) {
    // under a turn cell or under the first cell of a segment: a knight; else a bishop
    return emod(u - X0, 2) !== 0 || isFirst(u, v + 1) ? 'knight' : 'bishop';
  }
  if (u === xL - 1 && v === R + 3) return 'rook';
  if (u === xL + 1 && v === R + 3) return 'knight';
  if (u === xL && v === R + 4) return 'king';
  return 'pawn';
}

/** The board by construction: walk the route, then put the blockers under it. */
export function buildHalf(w, m) {
  const H = new Map();
  const key = (u, v) => `${u},${v}`;
  const cells = [];
  for (let s = 0; s < m; s++) for (let t = 0; t <= w; t++) cells.push(cellSq(w, s, t));
  for (const [u, v] of cells) H.set(key(u, v), 'cell');
  cells.forEach(([u, v], k) => {
    const [s, t] = stOf(w, k);
    const below = key(u, v - 1);
    if (H.get(below) === 'cell') return;
    // knights under turn cells (and the mating cell) and under the first cell of a segment
    H.set(below, t === w || (t === 0 && s >= 1) ? 'knight' : 'bishop');
  });
  const xL = X0 + 2 * (w - 1);
  const R = R0 + 3 * (m - 1);
  H.set(key(xL - 1, R + 3), 'rook');
  H.set(key(xL + 1, R + 3), 'knight');
  H.set(key(xL, R + 4), 'king');
  return (u, v) => H.get(key(u, v)) ?? 'pawn';
}

/**
 * The full board: `pos` gives each side's knight (route index) and reservoir height.
 * White's half is the top, Black's the bottom turned by 180 degrees.
 */
export function board(H, { w, m, l }, pos) {
  const half = (c, u, v) => {
    const { k, h } = pos[c];
    const own = (ch) => (c === 'w' ? ch : ch.toLowerCase());
    if (u === 0 && v <= l) return v === h ? own('P') : '.';
    const tg = tag(w, m, u, v);
    if (tg === 'cell') {
      const [s, t] = stOf(w, k);
      const [qu, qv] = cellSq(w, s, t);
      return qu === u && qv === v ? own('N') : '.';
    }
    if (tg === 'king') return c === 'w' ? 'k' : 'K';
    return own({ bishop: 'B', knight: 'N', rook: 'R', pawn: 'P' }[tg]);
  };
  const rows = [];
  for (let y = 2 * H - 1; y >= 0; y--) {
    let row = '';
    for (let x = 0; x < 2 * H; x++) {
      row += y >= H ? half('w', x, y - H) : half('b', 2 * H - 1 - x, H - 1 - y);
    }
    rows.push(row);
  }
  return rows;
}

// ---------- loading into the engine ----------
export function load(rows, turn = 'w', { fiftyMoveRule = false } = {}) {
  const N = rows.length;
  const g = new ChessGame(N, { fiftyMoveRule });
  g.squares.fill(null);
  for (let r = 0; r < N; r++) {
    const y = N - 1 - r;
    for (let x = 0; x < N; x++) {
      const ch = rows[r][x];
      if (ch === '.') continue;
      const color = ch === ch.toUpperCase() ? 'w' : 'b';
      const code = ch.toUpperCase();
      g.squares[y * N + x] = g.getPieceObj(color, code);
      if (code === 'K') g.kingPos[color] = y * N + x;
    }
  }
  g.turn = turn;
  g.castling = { w: { left: false, right: false }, b: { left: false, right: false } };
  g.enPassant = null;
  g.halfmoveClock = 0;
  g.hash = g._computeHash();
  g.positionCounts = new Map([[g.hash, 1]]);
  return g;
}

const glob = (H, c, u, v) => (c === 'w' ? [u, H + v] : [2 * H - 1 - u, H - 1 - v]);

/** Legal moves of `color` as "from>to" strings in global coordinates. */
function moveSet(g, color) {
  const saved = g.turn;
  g.turn = color;
  const N = g.N;
  const out = new Set(g.generateLegalMoves().map(m => `${m.from % N},${Math.floor(m.from / N)}>${m.to % N},${Math.floor(m.to / N)}`));
  g.turn = saved;
  return out;
}

/**
 * Check one board size: the classifier matches the construction; at every point of either
 * side's route the side to move has exactly the moves the proof says (knight one cell on or
 * back, reservoir push while there is room); and the knight on the mating cell mates.
 */
export function checkSize(H, { quiet = false } = {}) {
  const P = params(H);
  const { w, m, l } = P;
  if (w < 2 || m < 1) return true;
  let ok = true;
  const fail = (msg) => { ok = false; if (!quiet) console.log(`H=${H}: ${msg}`); };
  const built = buildHalf(w, m);
  for (let u = 0; u < 2 * H; u++) for (let v = 0; v < H; v++) {
    if (u === 0 && v <= l) continue;
    if (built(u, v) !== tag(w, m, u, v)) fail(`classifier differs at (${u},${v}): ${built(u, v)} vs ${tag(w, m, u, v)}`);
  }
  const D = m * (w + 1) - 1; // index of the mating cell
  for (const c of ['w', 'b']) {
    const o = c === 'w' ? 'b' : 'w';
    for (let k = 0; k <= D; k++) {
      for (const h of [0, l]) {
        const pos = { [c]: { k, h }, [o]: { k: 0, h: 0 } };
        const g = load(board(H, P, pos), c);
        const ms = moveSet(g, c);
        const sq = (kk) => { const [s, t] = stOf(w, kk); return cellSq(w, s, t); };
        const at = glob(H, c, ...sq(k));
        const expect = new Set();
        if (k === D) {
          // the knight has arrived: the other side is mated (checked below); skip
        } else {
          for (const kk of [k + 1, k - 1]) {
            if (kk < 0) continue;
            const to = glob(H, c, ...sq(kk));
            expect.add(`${at[0]},${at[1]}>${to[0]},${to[1]}`);
          }
          if (h < l) {
            const fr = glob(H, c, 0, h), to = glob(H, c, 0, h + 1);
            expect.add(`${fr[0]},${fr[1]}>${to[0]},${to[1]}`);
          }
          const same = ms.size === expect.size && [...ms].every(x => expect.has(x));
          if (!same) fail(`${c} at k=${k} h=${h}: moves ${[...ms].sort()} expected ${[...expect].sort()}`);
          if (g.isInCheck(c) || g.isInCheck(o)) fail(`${c} at k=${k}: someone is in check`);
        }
        if (k === D) {
          const g2 = load(board(H, P, pos), o);
          if (!g2.isInCheck(o) || g2.generateLegalMoves().length !== 0) fail(`${c} at the mating cell does not mate`);
        }
      }
    }
  }
  if (!quiet) console.log(`H=${H} (N=${2 * H}): w=${w} m=${m} route ${D} moves ${ok ? 'OK' : 'FAIL'}`);
  return ok;
}

/**
 * Small races played out by search: with the knights `kW` and `kB` cells along their routes,
 * White to move forces mate in exactly its distance when it is not behind (ties go to the side
 * to move), never sooner, and is mated within Black's distance when behind. Both sides may
 * also push their reservoir pawns.
 */
export function checkSearch({ quiet = false } = {}) {
  let ok = true;
  for (const H of [8, 9]) {
    const P = params(H);
    const D = P.m * (P.w + 1) - 1;
    for (const [kW, kB] of [[0, 0], [0, 1], [1, 0], [2, 0]]) {
      const g = load(board(H, P, { w: { k: kW, h: 0 }, b: { k: kB, h: 0 } }), 'w');
      const dW = D - kW, dB = D - kB;
      const good = wins(g, dW) === (dW <= dB) && !wins(g, dW - 1) && loses(g, dB) === (dB < dW);
      ok &&= good;
      if (!quiet) console.log(`H=${H} kW=${kW} kB=${kB}: ${good ? 'OK' : 'FAIL'}`);
    }
  }
  return ok;
}

export function check({ quiet = false, maxH = 22 } = {}) {
  let ok = checkSearch({ quiet });
  for (let H = 8; H <= maxH; H++) ok = checkSize(H, { quiet }) && ok;
  return ok;
}

/** The starting position of `snakePos` in KnightSnake.lean: White's knight at the start of
    its second segment, Black's at the start of its route, reservoirs empty. */
export function startRows(H) {
  const P = params(H);
  return board(H, P, { w: { k: P.w + 1, h: 0 }, b: { k: 0, h: 0 } });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'show') {
    console.log(startRows(Number(process.argv[3] ?? 14)).join('\n'));
  } else if (process.argv[2] === 'lean') {
    const H = Number(process.argv[3] ?? 14);
    const rows = startRows(H);
    process.stdout.write(`def snake${H}Rows : List (List Char) := rows! [\n` +
      rows.map(r => `  "${r}"`).join(',\n') + ']\n');
  } else if (!check()) process.exitCode = 1;
}

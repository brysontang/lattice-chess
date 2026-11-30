/**
 * The check walk: a black king driven up a diagonal, every move of both sides forced.
 *
 *   node scripts/gadgets/walk.mjs check     # verify the walk with the JS engine at many sizes
 *   node scripts/gadgets/walk.mjs show N    # print the board for size N
 *
 * The board is split by the diagonal d = y - x = 0 (the king starts on (k0, k0), k0 >= 2, so
 * that the pawn checking it is itself defended). The king walks up it, capturing a white
 * pawn ("food") on each square. Below every path square stands a white "release" pawn, held
 * back by the food (later by the king). When the king steps off a square, that square's release
 * pawn pushes into it and attacks the king's new square diagonally: check, and the king's only
 * legal reply is to eat the next food. Everything else is frozen:
 *
 *   d >= 1      white pawns (solid wall, each defended by the one behind it)
 *   d =  0      the path: food ahead of the king, pushed release pawns behind it
 *   d = -1      release pawns (defended by the d = -3 pawns)
 *   d <= -2     pawn checkerboard: black where x + y is even, white where odd
 *
 * Every move is a capture or a pawn move, so the fifty-move counter never runs. The walk ends
 * at the square (e, e): there the next square holds a defended white pawn instead of food,
 * and the last release push is mate. See docs/PSPACE-PLAN.md.
 *
 * The pawn walk (`buildPawnWalk`) is the same idea with a black pawn as the walker: it walks down
 * the anti-diagonal s = x + y = N - 1 capturing white rooks, and the white pawn under each square
 * it leaves pushes into it. No checks are needed: Black has no other movable piece. Layers by s:
 * white pawns above (s >= N), the path, white release pawns (s = N - 2), black pawns below. It
 * ends in stalemate when the rooks run out.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';

/** The walk on an N x N board: king on (k0, k0) in check, Black to move, mate at (e, e). */
export function buildWalk(N, { k0 = 2, e = N - 3 } = {}) {
  const g = Array.from({ length: N }, () => Array(N).fill('.'));
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
    const d = y - x;
    if (d >= 0) g[y][x] = 'P';
    else if (d === -1) g[y][x] = x < k0 ? '.' : 'P';
    else g[y][x] = (x + y) % 2 === 1 ? 'P' : 'p';
  }
  g[k0][k0] = 'k';
  g[N - 1][0] = 'K';
  // the end: (e+1, e+1) is no longer food but a pawn defended from (e+2, e)
  g[e][e + 2] = 'P';
  return g.slice().reverse().map(r => r.join(''));
}

/** The pawn walk on an N x N board: black pawn on (x0, N-1-x0), Black to move; the last rook
 *  stands on (e, N-1-e). */
export function buildPawnWalk(N, { x0 = 1, e = N - 3 } = {}) {
  const c = N - 1;
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, (_, x) => {
    const s = x + y;
    if (s > c) return 'P';
    if (s === c) return x < x0 ? 'P' : x === x0 ? 'p' : x <= e ? 'R' : 'p';
    if (s === c - 1) return x < x0 ? '.' : 'P';
    return 'p';
  }));
  g[N - 1][N - 1] = 'K';
  g[0][0] = 'k';
  return g.slice().reverse().map(r => r.join(''));
}

const sq = (N, i) => [i % N, Math.floor(i / N)];

/** Play the walk out. Returns the forced line and how it ended. */
export function playWalk(rows) {
  const N = rows.length;
  const g = load(rows, 'b');
  const line = [];
  for (;;) {
    const ms = g.generateLegalMoves();
    if (ms.length !== 1) {
      return { line, moves: ms.length, mate: ms.length === 0 && g.isInCheck(g.turn), turn: g.turn };
    }
    const m = ms[0];
    const resets = m.piece.code === 'P' || m.captured !== null;
    g.makeMoveFast(m);
    line.push({ color: m.piece.color, code: m.piece.code, from: sq(N, m.from), to: sq(N, m.to),
      capture: m.captured !== null, check: g.isInCheck(g.turn), resets });
  }
}

/** Every half-move forced, every white move a checking pawn push, every black move a king
 *  capture on the diagonal, ending in mate after the expected number of moves. */
export function checkWalk(N, opts = {}) {
  const { k0 = 2, e = N - 3 } = opts;
  const { line, mate, turn } = playWalk(buildWalk(N, { k0, e }));
  const want = 2 * (e - k0);
  const shapeOk = line.every((m, i) => (i % 2 === 0
    ? m.color === 'b' && m.code === 'K' && m.capture && m.to[0] === m.to[1] && m.to[0] === k0 + i / 2 + 1
    : m.color === 'w' && m.code === 'P' && m.check && !m.capture && m.to[0] === m.to[1]));
  return line.length === want && mate && turn === 'b' && shapeOk && line.every(m => m.resets);
}

/** Every half-move forced: the black pawn captures a rook on the anti-diagonal, White pushes the
 *  pawn under the square it left; after the last rook Black is stalemated. */
export function checkPawnWalk(N, { x0 = 1, e = N - 3 } = {}) {
  const { line, moves, mate, turn } = playWalk(buildPawnWalk(N, { x0, e }));
  const shapeOk = line.every((m, i) => (i % 2 === 0
    ? m.color === 'b' && m.code === 'P' && m.capture && m.to[0] + m.to[1] === N - 1
    : m.color === 'w' && m.code === 'P' && !m.capture && m.to[0] + m.to[1] === N - 1));
  return line.length === 2 * (e - x0) && moves === 0 && !mate && turn === 'b' && shapeOk;
}

export function check({ quiet = false, sizes = [8, 9, 10, 12, 16, 17, 24, 32] } = {}) {
  let ok = true;
  for (const N of sizes) {
    for (const k0 of [2, 3, 4]) {
      const good = checkWalk(N, { k0 });
      ok &&= good;
      if (!quiet) console.log(`N=${N} start ${k0}: ${good ? `forced mate in ${N - 3 - k0}` : 'FAIL'}`);
    }
    const pawn = checkPawnWalk(N);
    ok &&= pawn;
    if (!quiet) console.log(`N=${N} pawn walk: ${pawn ? `forced stalemate after ${N - 4} captures` : 'FAIL'}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'show') console.log(buildWalk(+(process.argv[3] ?? 12)).join('\n'));
  else if (!check()) process.exitCode = 1;
}

/**
 * Exports positions from the JS engine, with perft counts, a root "divide" and the game
 * status, for the Lean port to recompute (`lean/Crosscheck.lean`).
 *
 * Usage:  node scripts/export-crosscheck.mjs [--quick] > positions.txt
 *
 * One position per line, space-separated fields:
 *   N adaptive(0|1) fiftyRule(0|1) backRank turn(w|b) castling(wl wr bl br as 0/1)
 *   ep(- | file:rank/rank/...:capX/capY) halfmove board(N*N tokens, '.' or color+code)
 *   depth perft status divide(move:count;...) label
 */

import { ChessGame } from '../src/engine/board.js';

const QUICK = process.argv.includes('--quick');

// mulberry32: small, seedable, good low bits
let seed = Number(process.env.SEED ?? 20261128) >>> 0;
function rand(n) {
  seed = (seed + 0x6d2b79f5) >>> 0;
  let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (((t ^ (t >>> 14)) >>> 0) / 4294967296) * n | 0;
}

function freshCopy(game, opts) {
  const g = new ChessGame(game.N, opts);
  g.squares = [...game.squares];
  g.kingPos = { ...game.kingPos };
  g.turn = game.turn;
  g.castling = { w: { ...game.castling.w }, b: { ...game.castling.b } };
  g.enPassant = game.enPassant
    ? { file: game.enPassant.file, targetRanks: [...game.enPassant.targetRanks], capturedIdx: game.enPassant.capturedIdx }
    : null;
  g.halfmoveClock = game.halfmoveClock;
  g.hash = g._computeHash();
  g.positionCounts = new Map([[g.hash, 1]]);
  return g;
}

function statusToken(st) {
  if (st.outcome === 'checkmate') return `checkmate-${st.winner}`;
  if (st.outcome === 'stalemate') return 'stalemate';
  if (st.outcome === 'ongoing') return 'ongoing';
  if (st.reason.includes('repetition')) return 'repetition';
  if (st.reason.includes('move rule')) return 'fifty';
  if (st.reason.includes('insufficient')) return 'insufficient';
  throw new Error(`unknown status ${st.reason}`);
}

function moveStr(N, m) {
  const fx = m.from % N;
  const fy = (m.from - fx) / N;
  const tx = m.to % N;
  const ty = (m.to - tx) / N;
  // Castling is labelled explicitly: on small boards it moves the king one file, which would
  // otherwise read exactly like an ordinary king step.
  const suffix = m.promotion ? `=${m.promotion}` : (m.isCastle ? '=castle' : '');
  return `${fx}.${fy}-${tx}.${ty}${suffix}`;
}

function serialize(game, depth, label) {
  const N = game.N;
  const cr = game.castling;
  const castle = [cr.w.left, cr.w.right, cr.b.left, cr.b.right].map(b => (b ? '1' : '0')).join('');
  const ep = game.enPassant
    ? `${game.enPassant.file}:${game.enPassant.targetRanks.join('/')}:${game.enPassant.capturedIdx % N}/${Math.floor(game.enPassant.capturedIdx / N)}`
    : '-';
  const board = game.squares.map(p => (p ? p.color + p.code : '.')).join(',');
  const status = statusToken(game.getStatus());
  const legal = game.generateLegalMoves();
  const divide = [];
  let total = 0;
  for (const m of legal) {
    const undo = game.makeMoveFast(m);
    const n = game.perft(depth - 1);
    game.unmakeMoveFast(m, undo);
    divide.push(`${moveStr(N, m)}:${n}`);
    total += n;
  }
  return [
    N, game.options.adaptiveScaling ? 1 : 0, game.options.fiftyMoveRule ? 1 : 0,
    game.config.backRank.join(','), game.turn, castle, ep, game.halfmoveClock, board,
    depth, total, status, divide.length ? divide.join(';') : '-', label,
  ].join(' ');
}

const lines = [];
const emit = (game, depth, label) => lines.push(serialize(game, depth, label));

// 1. Starting positions across board sizes (and classic, non-adaptive scaling)
const startSizes = QUICK ? [5, 8, 9, 12, 16] : [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 25, 32, 33, 40];
for (const N of startSizes) {
  const depth = N <= 12 ? 3 : 2;
  emit(new ChessGame(N), depth, `start-${N}`);
  if ([8, 16, 24, 32].includes(N)) {
    emit(new ChessGame(N, { adaptiveScaling: false }), depth, `start-${N}-classic`);
  }
}

// 2. The standard FIDE perft suite at N = 8
const fens = [
  ['kiwipete', 'r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1', 3],
  ['fide-pos3', '8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1', 4],
  ['fide-pos4', 'r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1', 3],
  ['fide-pos5', 'rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8', 3],
];
for (const [label, fen, depth] of fens) {
  const g = new ChessGame(8);
  g.loadFEN(fen);
  emit(freshCopy(g, {}), depth, label);
}

// 3. Positions from random games (castling rights, en-passant trails, promotions, mates)
const playoutSizes = QUICK ? [5, 8, 10] : [5, 6, 7, 8, 9, 10, 11, 12, 13, 16];
const gamesPerSize = QUICK ? 3 : 8;
for (const N of playoutSizes) {
  const opts = { fiftyMoveRule: rand(4) !== 0 };
  for (let gi = 0; gi < gamesPerSize; gi++) {
    const game = new ChessGame(N, opts);
    const maxPly = 20 + rand(N <= 8 ? 260 : 160);
    const samples = new Set([rand(maxPly), rand(maxPly), maxPly - 1]);
    for (let ply = 0; ply < maxPly; ply++) {
      if (game.getStatus().over) {
        emit(freshCopy(game, opts), 1, `playout-${N}-${gi}-end${ply}`);
        break;
      }
      const legal = game.generateLegalMoves();
      game.playMove(legal[rand(legal.length)]);
      if (samples.has(ply)) {
        emit(freshCopy(game, opts), N <= 9 ? 3 : 2, `playout-${N}-${gi}-ply${ply + 1}`);
      }
    }
  }
}

// 4. Random sparse positions: kings plus random roster pieces on random squares
const sparseSizes = QUICK ? [5, 8, 16] : [5, 7, 8, 11, 16, 24, 32, 40];
const perSize = QUICK ? 6 : 20;
for (const N of sparseSizes) {
  for (let k = 0; k < perSize; k++) {
    const opts = { fiftyMoveRule: rand(3) !== 0, adaptiveScaling: rand(5) !== 0 };
    const game = new ChessGame(N, opts);
    const roster = [...game.config.pieceCatalog.keys()].filter(c => c !== 'K');
    const minorsOnly = rand(3) === 0;
    let placed = false;
    for (let attempt = 0; attempt < 50 && !placed; attempt++) {
      game.squares.fill(null);
      const put = (color, code, allowRank = () => true) => {
        for (let tries = 0; tries < 200; tries++) {
          const idx = rand(N * N);
          const y = Math.floor(idx / N);
          if (game.squares[idx] === null && allowRank(y)) {
            game.squares[idx] = game.getPieceObj(color, code);
            return idx;
          }
        }
        return -1;
      };
      game.kingPos.w = put('w', 'K');
      game.kingPos.b = put('b', 'K');
      const count = minorsOnly ? rand(3) : 2 + rand(N <= 8 ? 6 : 10);
      for (let i = 0; i < count; i++) {
        const color = rand(2) ? 'w' : 'b';
        let code = roster[rand(roster.length)];
        if (minorsOnly) {
          const minors = roster.filter(c => game.config.pieceCatalog.get(c).category === 'minor');
          code = minors[rand(minors.length)];
        }
        put(color, code, code === 'P' ? (y) => y > 0 && y < N - 1 : () => true);
      }
      game.turn = rand(2) ? 'w' : 'b';
      game.castling = { w: { left: false, right: false }, b: { left: false, right: false } };
      game.enPassant = null;
      const limit = 2 * game.config.rules.fiftyMoveLimit;
      game.halfmoveClock = rand(4) === 0 ? limit - 2 + rand(5) : rand(limit);
      const notToMove = game.turn === 'w' ? 'b' : 'w';
      placed = !game.isInCheck(notToMove);
    }
    if (placed) emit(freshCopy(game, opts), N <= 8 ? 3 : 2, `sparse-${N}-${k}`);
  }
}

process.stdout.write(lines.join('\n') + '\n');
process.stderr.write(`exported ${lines.length} positions\n`);

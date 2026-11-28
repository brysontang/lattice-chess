/**
 * Adaptive NxN Chess AI Engine
 *
 * Works seamlessly on any NxN board and any generated lattice piece set:
 *   - Uses first-principles computed piece values V(P, N) from balance.js
 *   - Generates procedural Piece-Square Tables (PSTs) for any N and any piece geometry
 *   - Iterative-deepening Negamax with Alpha-Beta pruning, Zobrist transposition table,
 *     MVV-LVA capture ordering, and tactical quiescence search.
 */

import { computePieceValueTable } from '../analysis/balance.js';

const INF = 1_000_000;
const MATE_SCORE = 900_000;

/**
 * Build procedural Piece-Square Tables (in centipawns) for White on an NxN board.
 * For Black, simply mirror vertically: rank y -> (N - 1 - y).
 */
function buildProceduralPSTs(config, valueTable) {
  const N = config.N;
  const center = (N - 1) / 2;
  const maxDist = Math.hypot(center, center) || 1;
  const psts = new Map();

  for (const [code, def] of config.pieceCatalog.entries()) {
    const table = new Int16Array(N * N);

    if (code === 'P') {
      for (let y = 0; y < N; y++) {
        const progress = y / (N - 1); // 0 on rank 0 -> 1 on promo rank
        for (let x = 0; x < N; x++) {
          const fileCenter = 1 - Math.abs(x - center) / (center || 1);
          // Encourage center push and strong exponential bonus near promotion
          let score = Math.round(Math.pow(progress, 1.85) * 75 + fileCenter * (y >= 2 ? 14 : 6));
          if (y === 1 && fileCenter > 0.6) score -= 6; // nudge center pawns forward
          table[y * N + x] = score;
        }
      }
      psts.set(code, table);
      continue;
    }

    if (code === 'K') {
      const mgTable = new Int16Array(N * N);
      const egTable = new Int16Array(N * N);
      for (let y = 0; y < N; y++) {
        for (let x = 0; x < N; x++) {
          const dx = Math.abs(x - center) / (center || 1);
          const distNorm = Math.hypot(x - center, y - center) / maxDist;
          // Middlegame: prefer tucked safely on back rank near flank (around castle zone)
          const flankBonus = y === 0 ? (dx > 0.35 && dx < 0.88 ? 32 : dx <= 0.35 ? -10 : 12) : -y * 14;
          mgTable[y * N + x] = Math.round(flankBonus);
          // Endgame: active centralized King
          egTable[y * N + x] = Math.round((1 - distNorm) * 42 - 12);
        }
      }
      psts.set('K_mg', mgTable);
      psts.set('K_eg', egTable);
      continue;
    }

    // General geometric pieces
    const isLeaper = def.atoms.every(a => a.maxSteps === 1);
    const isOblique = def.atoms.some(a => a.b >= 2);
    const isRookLike = code === 'R' || code === 'C';
    const isSuper = def.category === 'super';

    for (let y = 0; y < N; y++) {
      for (let x = 0; x < N; x++) {
        const distNorm = Math.hypot(x - center, y - center) / maxDist;
        const fileCenter = 1 - Math.abs(x - center) / (center || 1);
        let score = 0;

        if (isLeaper) {
          // Strong centralization for leapers (avoid edge/corners)
          score = Math.round((1 - distNorm) * 38 - 14);
          if (y === 0) score -= 8; // encourage development off back rank
        } else if (isRookLike) {
          // Rooks love penultimate rank & central files
          score = Math.round(fileCenter * 10 + (y === N - 2 ? 22 : 0) + (y === 0 ? 4 : 0));
        } else if (isSuper) {
          // Mild centralization, slight discouragement of premature over-extension
          score = Math.round((1 - distNorm) * 16 - (y > N * 0.55 ? 6 : 0));
        } else if (isOblique) {
          // Oblique riders / hybrids thrive in central zones
          score = Math.round((1 - distNorm) * 30 - 8 + (y === 0 ? -6 : 0));
        } else {
          // Bishops & diagonal sliders: central + long diagonal bonus
          const diagDist = Math.abs(Math.abs(x - center) - Math.abs(y - center)) / (center || 1);
          score = Math.round((1 - distNorm) * 24 + (1 - diagDist) * 8 - (y === 0 ? 8 : 0));
        }

        table[y * N + x] = score;
      }
    }
    psts.set(code, table);
  }

  return psts;
}

export class AdaptiveAI {
  constructor(config, options = {}) {
    this.config = config;
    this.N = config.N;
    this.valueTable = computePieceValueTable(this.N, { adaptiveScaling: config.rules.adaptiveScaling });

    this.pieceCP = new Map();
    for (const [code, ev] of this.valueTable.entries()) {
      this.pieceCP.set(code, code === 'K' ? 20000 : Math.round(ev.value * 100));
    }

    this.psts = buildProceduralPSTs(config, this.valueTable);

    // Compute starting non-pawn material for smooth middlegame->endgame interpolation
    let startMat = 0;
    for (const code of config.backRank) {
      if (code !== 'K') startMat += this.pieceCP.get(code) || 300;
    }
    this.startingNonPawnCP = startMat * 2 || 6000;

    this.tt = new Map();
    this.nodes = 0;
    this.deadline = 0;
    this.aborted = false;
  }

  /**
   * Static evaluation from the perspective of `game.turn` (centipawns).
   */
  evaluate(game) {
    const N = this.N;
    const squares = game.squares;
    const pieceCP = this.pieceCP;
    const psts = this.psts;
    const N2 = N * N;

    let whiteScore = 0;
    let blackScore = 0;
    let totalNonPawn = 0;
    let wKingIdx = game.kingPos.w;
    let bKingIdx = game.kingPos.b;

    for (let idx = 0; idx < N2; idx++) {
      const p = squares[idx];
      if (!p) continue;
      if (p.code === 'K') continue;

      const val = pieceCP.get(p.code) || 300;
      if (p.code !== 'P') totalNonPawn += val;

      const pst = psts.get(p.code);
      if (p.color === 'w') {
        whiteScore += val + (pst ? pst[idx] : 0);
      } else {
        const x = idx % N;
        const y = (idx - x) / N;
        const mirrorIdx = (N - 1 - y) * N + x;
        blackScore += val + (pst ? pst[mirrorIdx] : 0);
      }
    }

    // Smooth King PST interpolation between middlegame and endgame
    const phase = Math.min(1, totalNonPawn / this.startingNonPawnCP); // 1 = opening/mg, 0 = endgame
    const kMg = psts.get('K_mg');
    const kEg = psts.get('K_eg');

    const wKx = wKingIdx % N;
    const wKy = (wKingIdx - wKx) / N;
    whiteScore += Math.round(phase * kMg[wKingIdx] + (1 - phase) * kEg[wKingIdx]);

    const bKx = bKingIdx % N;
    const bKy = (bKingIdx - bKx) / N;
    const bMirrorIdx = (N - 1 - bKy) * N + bKx;
    blackScore += Math.round(phase * kMg[bMirrorIdx] + (1 - phase) * kEg[bMirrorIdx]);

    const diff = whiteScore - blackScore;
    return game.turn === 'w' ? diff : -diff;
  }

  _scoreMove(move, ttBestMove) {
    if (ttBestMove && move.from === ttBestMove.from && move.to === ttBestMove.to && move.promotion === ttBestMove.promotion) {
      return 100_000;
    }
    let score = 0;
    if (move.captured) {
      const victim = this.pieceCP.get(move.captured.code) || 100;
      const attacker = this.pieceCP.get(move.piece.code) || 100;
      score += 10_000 + victim * 10 - attacker;
    }
    if (move.promotion) {
      score += 8_000 + (this.pieceCP.get(move.promotion) || 900);
    }
    if (move.isCastle) {
      score += 450;
    }
    return score;
  }

  _quiesce(game, alpha, beta, qDepth) {
    this.nodes++;
    if ((this.nodes & 1023) === 0 && Date.now() >= this.deadline) {
      this.aborted = true;
      return 0;
    }

    const standPat = this.evaluate(game);
    if (standPat >= beta) return beta;
    if (standPat > alpha) alpha = standPat;
    if (qDepth <= 0) return alpha;

    const legal = game.generateLegalMoves();
    const tactical = legal.filter(m => m.captured !== null || m.promotion !== null);
    if (tactical.length === 0) return alpha;

    tactical.sort((a, b) => this._scoreMove(b, null) - this._scoreMove(a, null));

    for (let i = 0; i < tactical.length; i++) {
      const move = tactical[i];
      const undo = game.makeMoveFast(move);
      const score = -this._quiesce(game, -beta, -alpha, qDepth - 1);
      game.unmakeMoveFast(move, undo);

      if (this.aborted) return 0;
      if (score >= beta) return beta;
      if (score > alpha) alpha = score;
    }
    return alpha;
  }

  _negamax(game, depth, alpha, beta, ply) {
    this.nodes++;
    if ((this.nodes & 1023) === 0 && Date.now() >= this.deadline) {
      this.aborted = true;
      return 0;
    }

    // Repetition draw check inside search
    if (ply > 0 && (game.positionCounts.get(game.hash) || 0) >= 2) {
      return 0;
    }

    const origAlpha = alpha;
    const ttEntry = this.tt.get(game.hash);
    if (ttEntry && ttEntry.depth >= depth) {
      if (ttEntry.flag === 'EXACT') return ttEntry.score;
      if (ttEntry.flag === 'LOWER' && ttEntry.score > alpha) alpha = ttEntry.score;
      else if (ttEntry.flag === 'UPPER' && ttEntry.score < beta) beta = ttEntry.score;
      if (alpha >= beta) return ttEntry.score;
    }

    if (depth <= 0) {
      return this._quiesce(game, alpha, beta, this.N <= 10 ? 4 : 2);
    }

    const moves = game.generateLegalMoves();
    if (moves.length === 0) {
      if (game.isInCheck(game.turn)) {
        return -(MATE_SCORE - ply);
      }
      return 0; // stalemate
    }

    const ttBest = ttEntry ? ttEntry.bestMove : null;
    moves.sort((a, b) => this._scoreMove(b, ttBest) - this._scoreMove(a, ttBest));

    let bestScore = -INF;
    let bestMove = moves[0];

    for (let i = 0; i < moves.length; i++) {
      const move = moves[i];
      const undo = game.makeMoveFast(move);
      const score = -this._negamax(game, depth - 1, -beta, -alpha, ply + 1);
      game.unmakeMoveFast(move, undo);

      if (this.aborted) return 0;

      if (score > bestScore) {
        bestScore = score;
        bestMove = move;
      }
      if (score > alpha) alpha = score;
      if (alpha >= beta) break;
    }

    if (this.tt.size > 60_000) this.tt.clear();
    let flag = 'EXACT';
    if (bestScore <= origAlpha) flag = 'UPPER';
    else if (bestScore >= beta) flag = 'LOWER';
    this.tt.set(game.hash, { depth, score: bestScore, flag, bestMove });

    return bestScore;
  }

  /**
   * Choose the best move for the current turn in `game`.
   * Strength presets: 'casual' | 'club' | 'strong'
   */
  chooseMove(game, strength = 'club') {
    const work = game.clone();
    const legal = work.generateLegalMoves();
    if (legal.length === 0) return null;
    if (legal.length === 1) return { move: legal[0], scoreCP: 0, depth: 1, nodes: 1 };

    const timeBudgets = {
      casual: 120,
      club: 350,
      strong: 850,
    };
    const maxDepths = {
      casual: 2,
      club: this.N <= 10 ? 4 : 3,
      strong: this.N <= 10 ? 5 : 4,
    };

    const maxTimeMs = timeBudgets[strength] ?? 350;
    const maxDepth = maxDepths[strength] ?? 3;
    const jitterCP = strength === 'casual' ? 45 : (strength === 'club' ? 10 : 0);

    this.nodes = 0;
    this.aborted = false;
    this.deadline = Date.now() + maxTimeMs;

    let bestMove = legal[0];
    let bestScore = -INF;
    let completedDepth = 0;
    let rootScored = legal.map(m => ({ move: m, score: 0 }));

    for (let depth = 1; depth <= maxDepth; depth++) {
      // Order root moves from previous iteration
      rootScored.sort((a, b) => b.score - a.score);

      let alpha = -INF;
      const beta = INF;
      let iterBestMove = rootScored[0].move;
      let iterBestScore = -INF;
      const nextScored = [];

      for (let i = 0; i < rootScored.length; i++) {
        const move = rootScored[i].move;
        const undo = work.makeMoveFast(move);
        const score = -this._negamax(work, depth - 1, -beta, -alpha, 1);
        work.unmakeMoveFast(move, undo);

        if (this.aborted) break;

        nextScored.push({ move, score });
        if (score > iterBestScore) {
          iterBestScore = score;
          iterBestMove = move;
        }
        if (score > alpha) alpha = score;
      }

      if (!this.aborted) {
        bestMove = iterBestMove;
        bestScore = iterBestScore;
        completedDepth = depth;
        rootScored = nextScored;
        if (Math.abs(bestScore) > MATE_SCORE - 100) break;
      } else {
        break;
      }
    }

    // Add subtle variety among nearly-tied best moves in casual/club modes
    if (jitterCP > 0 && rootScored.length > 1) {
      const top = rootScored.filter(r => r.score >= bestScore - jitterCP);
      if (top.length > 1) {
        const pick = top[Math.floor(Math.random() * top.length)];
        bestMove = pick.move;
        bestScore = pick.score;
      }
    }

    // Match back to the original game's legal move object
    const matching = game.generateLegalMoves().find(
      m => m.from === bestMove.from && m.to === bestMove.to && m.promotion === bestMove.promotion
    );

    return {
      move: matching || bestMove,
      scoreCP: bestScore,
      depth: completedDepth,
      nodes: this.nodes,
    };
  }
}

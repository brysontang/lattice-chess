/**
 * Generalized NxN Lattice Chess Engine
 *
 * Full legal move generation, fast reversible make/unmake, Zobrist hashing,
 * generalized castling, multi-square en passant, arbitrary promotion,
 * FEN loading (8x8 compatibility), SAN formatting, and terminal-state detection.
 */

import { createGameConfig, fileToLabel, squareToAlgebraic } from './setup.js';

/**
 * Deterministic 64-bit BigInt PRNG (SplitMix64) for Zobrist hashing.
 */
function createRng(seed) {
  let s = BigInt(seed) & 0xffffffffffffffffn;
  return () => {
    s = (s + 0x9e3779b97f4a7c15n) & 0xffffffffffffffffn;
    let z = s;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & 0xffffffffffffffffn;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & 0xffffffffffffffffn;
    return (z ^ (z >> 31n)) & 0xffffffffffffffffn;
  };
}

export class ChessGame {
  constructor(N = 8, options = {}) {
    this.config = createGameConfig(N, options);
    this.N = N;
    this.options = {
      adaptiveScaling: options.adaptiveScaling !== false,
      fiftyMoveRule: options.fiftyMoveRule !== false,
    };
    this._initPiecePool();
    this._initZobrist();
    this.reset();
  }

  _initPiecePool() {
    this._pool = new Map();
    for (const code of this.config.pieceCatalog.keys()) {
      this._pool.set(`w:${code}`, Object.freeze({ color: 'w', code }));
      this._pool.set(`b:${code}`, Object.freeze({ color: 'b', code }));
    }
  }

  getPieceObj(color, code) {
    const key = `${color}:${code}`;
    let obj = this._pool.get(key);
    if (!obj) {
      obj = Object.freeze({ color, code });
      this._pool.set(key, obj);
    }
    return obj;
  }

  _initZobrist() {
    const rng = createRng(0x4c415454494345n + BigInt(this.N) * 997n);
    const codes = [...this.config.pieceCatalog.keys()].sort();
    this._pieceCodeIndex = new Map(codes.map((c, i) => [c, i]));
    const numTypes = codes.length * 2; // w and b
    const numSquares = this.N * this.N;

    this._zPiece = new Array(numSquares * numTypes);
    for (let i = 0; i < this._zPiece.length; i++) {
      this._zPiece[i] = rng();
    }
    this._zSide = rng();
    this._zCastle = [rng(), rng(), rng(), rng()]; // wL, wR, bL, bR
    this._zEpFile = new Array(this.N);
    for (let f = 0; f < this.N; f++) this._zEpFile[f] = rng();
    this._numTypes = numTypes;
  }

  _zobristPieceKey(idx, piece) {
    const codeIdx = this._pieceCodeIndex.get(piece.code) ?? 0;
    const typeIdx = piece.color === 'w' ? codeIdx : codeIdx + (this._numTypes >> 1);
    return this._zPiece[idx * this._numTypes + typeIdx];
  }

  _computeHash() {
    let h = 0n;
    const N2 = this.N * this.N;
    for (let i = 0; i < N2; i++) {
      const p = this.squares[i];
      if (p) h ^= this._zobristPieceKey(i, p);
    }
    if (this.turn === 'b') h ^= this._zSide;
    if (this.castling.w.left) h ^= this._zCastle[0];
    if (this.castling.w.right) h ^= this._zCastle[1];
    if (this.castling.b.left) h ^= this._zCastle[2];
    if (this.castling.b.right) h ^= this._zCastle[3];
    if (this.enPassant) h ^= this._zEpFile[this.enPassant.file];
    return h;
  }

  reset() {
    const N = this.N;
    const { backRank, leftRookFile, rightRookFile } = this.config;
    this.squares = new Array(N * N).fill(null);

    for (let x = 0; x < N; x++) {
      this.squares[0 * N + x] = this.getPieceObj('w', backRank[x]);
      this.squares[1 * N + x] = this.getPieceObj('w', 'P');
      this.squares[(N - 2) * N + x] = this.getPieceObj('b', 'P');
      this.squares[(N - 1) * N + x] = this.getPieceObj('b', backRank[x]);
    }

    const kingFile = this.config.kingFile;
    this.kingPos = {
      w: 0 * N + kingFile,
      b: (N - 1) * N + kingFile,
    };

    this.turn = 'w';
    this.castling = {
      w: { left: leftRookFile !== -1, right: rightRookFile !== -1 },
      b: { left: leftRookFile !== -1, right: rightRookFile !== -1 },
    };
    this.enPassant = null; // { file, targetRanks: number[], capturedIdx: number }
    this.halfmoveClock = 0;
    this.fullmoveNumber = 1;
    this.history = []; // stack of { move, san, prevState }
    this.hash = this._computeHash();
    this.positionCounts = new Map([[this.hash, 1]]);
  }

  /**
   * Load standard 8x8 FEN (for exact FIDE Perft & tactical verification).
   */
  loadFEN(fen) {
    if (this.N !== 8) {
      throw new Error('Standard FEN loading requires N = 8');
    }
    const parts = fen.trim().split(/\s+/);
    const [placement, active, castleStr, epStr, halfStr, fullStr] = parts;
    this.squares.fill(null);

    const ranks = placement.split('/');
    if (ranks.length !== 8) throw new Error(`Invalid FEN placement: ${placement}`);
    for (let r = 0; r < 8; r++) {
      const y = 7 - r;
      let x = 0;
      for (const ch of ranks[r]) {
        if (ch >= '1' && ch <= '8') {
          x += Number(ch);
        } else {
          const color = ch === ch.toUpperCase() ? 'w' : 'b';
          const code = ch.toUpperCase();
          const idx = y * 8 + x;
          this.squares[idx] = this.getPieceObj(color, code);
          if (code === 'K') this.kingPos[color] = idx;
          x++;
        }
      }
    }

    this.turn = active === 'b' ? 'b' : 'w';
    this.castling = {
      w: { left: castleStr.includes('Q'), right: castleStr.includes('K') },
      b: { left: castleStr.includes('q'), right: castleStr.includes('k') },
    };

    if (epStr && epStr !== '-') {
      const file = epStr.charCodeAt(0) - 97;
      const rank = Number(epStr.slice(1)) - 1;
      // The pawn that just moved 2 squares stands 1 rank ahead of the ep target square
      const capturedRank = this.turn === 'w' ? rank - 1 : rank + 1;
      this.enPassant = {
        file,
        targetRanks: [rank],
        capturedIdx: capturedRank * 8 + file,
      };
    } else {
      this.enPassant = null;
    }

    this.halfmoveClock = Number(halfStr || 0);
    this.fullmoveNumber = Number(fullStr || 1);
    this.history = [];
    this.hash = this._computeHash();
    this.positionCounts = new Map([[this.hash, 1]]);
  }

  at(x, y) {
    if (x < 0 || x >= this.N || y < 0 || y >= this.N) return null;
    return this.squares[y * this.N + x];
  }

  /**
   * Fast generic attack detection using pre-indexed unique (a, b) atom groups.
   * Checks whether square (tx, ty) is attacked by any piece of `attackerColor`.
   */
  isSquareAttacked(tx, ty, attackerColor) {
    const N = this.N;
    const squares = this.squares;

    // 1. Check Pawn attacks
    const pawnRank = attackerColor === 'w' ? ty - 1 : ty + 1;
    if (pawnRank >= 0 && pawnRank < N) {
      const rowOffset = pawnRank * N;
      if (tx > 0) {
        const p = squares[rowOffset + tx - 1];
        if (p && p.color === attackerColor && p.code === 'P') return true;
      }
      if (tx + 1 < N) {
        const p = squares[rowOffset + tx + 1];
        if (p && p.color === attackerColor && p.code === 'P') return true;
      }
    }

    // 2. Check all lattice MoveAtom groups present in this game
    const groups = this.config.atomGroups;
    for (let g = 0; g < groups.length; g++) {
      const group = groups[g];
      const vectors = group.vectors;
      const maxAny = group.maxStepsAny;
      const pieceMaxSteps = group.pieceMaxSteps;

      for (let v = 0; v < vectors.length; v++) {
        const dx = vectors[v][0];
        const dy = vectors[v][1];
        let x = tx + dx;
        let y = ty + dy;
        let step = 1;

        while (step <= maxAny && x >= 0 && x < N && y >= 0 && y < N) {
          const occupant = squares[y * N + x];
          if (occupant !== null) {
            if (occupant.color === attackerColor) {
              const allowedSteps = pieceMaxSteps.get(occupant.code);
              if (allowedSteps !== undefined && allowedSteps >= step) {
                return true;
              }
            }
            break; // blocked along this ray
          }
          x += dx;
          y += dy;
          step++;
        }
      }
    }

    return false;
  }

  isInCheck(color = this.turn) {
    const kIdx = this.kingPos[color];
    const kx = kIdx % this.N;
    const ky = (kIdx - kx) / this.N;
    return this.isSquareAttacked(kx, ky, color === 'w' ? 'b' : 'w');
  }

  /**
   * Generate pseudo-legal moves for side `color` (defaults to `this.turn`).
   * If `onlyFromIdx >= 0`, generates only moves originating from that square.
   */
  generatePseudoLegalMoves(color = this.turn, onlyFromIdx = -1) {
    const N = this.N;
    const squares = this.squares;
    const moves = [];
    const opp = color === 'w' ? 'b' : 'w';
    const catalog = this.config.pieceCatalog;
    const promoChoices = this.config.promotionChoices;
    const pawnInitPush = this.config.rules.pawnInitialPush;

    const startIdx = onlyFromIdx >= 0 ? onlyFromIdx : 0;
    const endIdx = onlyFromIdx >= 0 ? onlyFromIdx : N * N - 1;

    for (let idx = startIdx; idx <= endIdx; idx++) {
      const piece = squares[idx];
      if (!piece || piece.color !== color) continue;

      const x = idx % N;
      const y = (idx - x) / N;

      if (piece.code === 'P') {
        const dir = color === 'w' ? 1 : -1;
        const startRank = color === 'w' ? 1 : N - 2;
        const promoRank = color === 'w' ? N - 1 : 0;

        // Forward pushes: 1 step, or 1..pawnInitPush from startRank
        const maxPush = y === startRank ? pawnInitPush : 1;
        for (let step = 1; step <= maxPush; step++) {
          const ny = y + dir * step;
          if (ny < 0 || ny >= N) break;
          const toIdx = ny * N + x;
          if (squares[toIdx] !== null) break; // blocked

          if (ny === promoRank) {
            for (let p = 0; p < promoChoices.length; p++) {
              moves.push({
                from: idx,
                to: toIdx,
                piece,
                captured: null,
                promotion: promoChoices[p],
                isEnPassant: false,
                epCapturedIdx: -1,
                isCastle: null,
                rookFrom: -1,
                rookTo: -1,
                epTrail: null,
              });
            }
          } else {
            let epTrail = null;
            if (step >= 2) {
              const targetRanks = [];
              for (let s = 1; s < step; s++) {
                targetRanks.push(y + dir * s);
              }
              epTrail = { file: x, targetRanks, capturedIdx: toIdx };
            }
            moves.push({
              from: idx,
              to: toIdx,
              piece,
              captured: null,
              promotion: null,
              isEnPassant: false,
              epCapturedIdx: -1,
              isCastle: null,
              rookFrom: -1,
              rookTo: -1,
              epTrail,
            });
          }
        }

        // Diagonal captures (normal & multi-square en passant)
        const ny = y + dir;
        if (ny >= 0 && ny < N) {
          for (const dx of [-1, 1]) {
            const nx = x + dx;
            if (nx < 0 || nx >= N) continue;
            const toIdx = ny * N + nx;
            const target = squares[toIdx];

            if (target && target.color === opp) {
              if (ny === promoRank) {
                for (let p = 0; p < promoChoices.length; p++) {
                  moves.push({
                    from: idx,
                    to: toIdx,
                    piece,
                    captured: target,
                    promotion: promoChoices[p],
                    isEnPassant: false,
                    epCapturedIdx: -1,
                    isCastle: null,
                    rookFrom: -1,
                    rookTo: -1,
                    epTrail: null,
                  });
                }
              } else {
                moves.push({
                  from: idx,
                  to: toIdx,
                  piece,
                  captured: target,
                  promotion: null,
                  isEnPassant: false,
                  epCapturedIdx: -1,
                  isCastle: null,
                  rookFrom: -1,
                  rookTo: -1,
                  epTrail: null,
                });
              }
            } else if (
              target === null &&
              this.enPassant !== null &&
              this.enPassant.file === nx &&
              this.enPassant.targetRanks.includes(ny)
            ) {
              const epCapIdx = this.enPassant.capturedIdx;
              const epCapPiece = squares[epCapIdx];
              if (epCapPiece && epCapPiece.color === opp && epCapPiece.code === 'P') {
                moves.push({
                  from: idx,
                  to: toIdx,
                  piece,
                  captured: epCapPiece,
                  promotion: null,
                  isEnPassant: true,
                  epCapturedIdx: epCapIdx,
                  isCastle: null,
                  rookFrom: -1,
                  rookTo: -1,
                  epTrail: null,
                });
              }
            }
          }
        }
        continue;
      }

      // Lattice atoms for non-pawn pieces
      const def = catalog.get(piece.code);
      const atoms = def.atoms;
      for (let a = 0; a < atoms.length; a++) {
        const atom = atoms[a];
        const vectors = atom.vectors;
        const maxSteps = atom.maxSteps;
        for (let v = 0; v < vectors.length; v++) {
          const dx = vectors[v][0];
          const dy = vectors[v][1];
          let nx = x + dx;
          let ny = y + dy;
          let step = 1;

          while (step <= maxSteps && nx >= 0 && nx < N && ny >= 0 && ny < N) {
            const toIdx = ny * N + nx;
            const target = squares[toIdx];
            if (target === null) {
              moves.push({
                from: idx,
                to: toIdx,
                piece,
                captured: null,
                promotion: null,
                isEnPassant: false,
                epCapturedIdx: -1,
                isCastle: null,
                rookFrom: -1,
                rookTo: -1,
                epTrail: null,
              });
            } else {
              if (target.color === opp) {
                moves.push({
                  from: idx,
                  to: toIdx,
                  piece,
                  captured: target,
                  promotion: null,
                  isEnPassant: false,
                  epCapturedIdx: -1,
                  isCastle: null,
                  rookFrom: -1,
                  rookTo: -1,
                  epTrail: null,
                });
              }
              break; // blocked by friendly or enemy piece
            }
            nx += dx;
            ny += dy;
            step++;
          }
        }
      }

      // Generalized Castling for King
      if (piece.code === 'K') {
        const homeRank = color === 'w' ? 0 : N - 1;
        if (y === homeRank && x === this.config.kingFile) {
          const rights = this.castling[color];
          const tryCastle = (side, rookFile) => {
            if (!rights[side] || rookFile < 0) return;
            const rookIdx = homeRank * N + rookFile;
            const rookPiece = squares[rookIdx];
            if (!rookPiece || rookPiece.color !== color || rookPiece.code !== 'R') return;

            const dir = rookFile > x ? 1 : -1;
            const span = Math.abs(rookFile - x);
            if (span < 2) return;

            // Every square strictly between King and Rook must be empty
            for (let f = x + dir; f !== rookFile; f += dir) {
              if (squares[homeRank * N + f] !== null) return;
            }

            const dist = Math.min(this.config.rules.castleDistance, span - 1);
            const kingDest = x + dir * dist;
            const rookDest = kingDest - dir;

            // King cannot start in check, pass through check, or land in check
            for (let f = x; ; f += dir) {
              if (this.isSquareAttacked(f, homeRank, opp)) return;
              if (f === kingDest) break;
            }

            moves.push({
              from: idx,
              to: homeRank * N + kingDest,
              piece,
              captured: null,
              promotion: null,
              isEnPassant: false,
              epCapturedIdx: -1,
              isCastle: side,
              rookFrom: rookIdx,
              rookTo: homeRank * N + rookDest,
              epTrail: null,
            });
          };

          tryCastle('right', this.config.rightRookFile);
          tryCastle('left', this.config.leftRookFile);
        }
      }
    }

    return moves;
  }

  /**
   * Generate all strictly legal moves for `this.turn` (optionally filtered to `onlyFromIdx`).
   */
  generateLegalMoves(onlyFromIdx = -1) {
    const color = this.turn;
    const pseudo = this.generatePseudoLegalMoves(color, onlyFromIdx);
    const legal = [];
    for (let i = 0; i < pseudo.length; i++) {
      const m = pseudo[i];
      const undo = this.makeMoveFast(m);
      const illegal = this.isInCheck(color);
      this.unmakeMoveFast(m, undo);
      if (!illegal) legal.push(m);
    }
    return legal;
  }

  /**
   * Fast reversible move application (used by legal-move filter, Perft, and AI search).
   * Does not compute SAN or push to UI history.
   */
  makeMoveFast(move) {
    const N = this.N;
    const squares = this.squares;
    const color = move.piece.color;

    const undo = {
      prevTurn: this.turn,
      prevCastleWL: this.castling.w.left,
      prevCastleWR: this.castling.w.right,
      prevCastleBL: this.castling.b.left,
      prevCastleBR: this.castling.b.right,
      prevEnPassant: this.enPassant,
      prevHalfmove: this.halfmoveClock,
      prevFullmove: this.fullmoveNumber,
      prevKingW: this.kingPos.w,
      prevKingB: this.kingPos.b,
      prevHash: this.hash,
    };

    // Update Zobrist: remove old castling/ep/side flags
    let h = this.hash;
    h ^= this._zSide;
    if (this.castling.w.left) h ^= this._zCastle[0];
    if (this.castling.w.right) h ^= this._zCastle[1];
    if (this.castling.b.left) h ^= this._zCastle[2];
    if (this.castling.b.right) h ^= this._zCastle[3];
    if (this.enPassant) h ^= this._zEpFile[this.enPassant.file];

    // Update squares & piece hashes
    h ^= this._zobristPieceKey(move.from, move.piece);
    squares[move.from] = null;

    if (move.isCastle) {
      const rookPiece = squares[move.rookFrom];
      h ^= this._zobristPieceKey(move.rookFrom, rookPiece);
      squares[move.rookFrom] = null;

      squares[move.to] = move.piece;
      h ^= this._zobristPieceKey(move.to, move.piece);

      squares[move.rookTo] = rookPiece;
      h ^= this._zobristPieceKey(move.rookTo, rookPiece);

      this.kingPos[color] = move.to;
    } else {
      if (move.isEnPassant) {
        h ^= this._zobristPieceKey(move.epCapturedIdx, move.captured);
        squares[move.epCapturedIdx] = null;
      } else if (move.captured) {
        h ^= this._zobristPieceKey(move.to, move.captured);
      }

      const placedPiece = move.promotion
        ? this.getPieceObj(color, move.promotion)
        : move.piece;
      squares[move.to] = placedPiece;
      h ^= this._zobristPieceKey(move.to, placedPiece);

      if (move.piece.code === 'K') {
        this.kingPos[color] = move.to;
      }
    }

    // Update castling rights
    const { leftRookFile, rightRookFile } = this.config;
    const wHome = 0;
    const bHome = (N - 1) * N;

    if (move.piece.code === 'K') {
      this.castling[color].left = false;
      this.castling[color].right = false;
    }
    if (leftRookFile >= 0) {
      if (move.from === wHome + leftRookFile || move.to === wHome + leftRookFile) {
        this.castling.w.left = false;
      }
      if (move.from === bHome + leftRookFile || move.to === bHome + leftRookFile) {
        this.castling.b.left = false;
      }
    }
    if (rightRookFile >= 0) {
      if (move.from === wHome + rightRookFile || move.to === wHome + rightRookFile) {
        this.castling.w.right = false;
      }
      if (move.from === bHome + rightRookFile || move.to === bHome + rightRookFile) {
        this.castling.b.right = false;
      }
    }

    // Update en passant, clocks, turn
    this.enPassant = move.epTrail;
    if (move.piece.code === 'P' || move.captured !== null) {
      this.halfmoveClock = 0;
    } else {
      this.halfmoveClock++;
    }
    if (color === 'b') this.fullmoveNumber++;
    this.turn = color === 'w' ? 'b' : 'w';

    // Re-XOR new flags into Zobrist hash
    if (this.castling.w.left) h ^= this._zCastle[0];
    if (this.castling.w.right) h ^= this._zCastle[1];
    if (this.castling.b.left) h ^= this._zCastle[2];
    if (this.castling.b.right) h ^= this._zCastle[3];
    if (this.enPassant) h ^= this._zEpFile[this.enPassant.file];

    this.hash = h;
    return undo;
  }

  unmakeMoveFast(move, undo) {
    const squares = this.squares;

    if (move.isCastle) {
      const rookPiece = squares[move.rookTo];
      squares[move.to] = null;
      squares[move.rookTo] = null;
      squares[move.from] = move.piece;
      squares[move.rookFrom] = rookPiece;
    } else {
      squares[move.to] = move.isEnPassant ? null : move.captured;
      if (move.isEnPassant) {
        squares[move.epCapturedIdx] = move.captured;
      }
      squares[move.from] = move.piece;
    }

    this.turn = undo.prevTurn;
    this.castling.w.left = undo.prevCastleWL;
    this.castling.w.right = undo.prevCastleWR;
    this.castling.b.left = undo.prevCastleBL;
    this.castling.b.right = undo.prevCastleBR;
    this.enPassant = undo.prevEnPassant;
    this.halfmoveClock = undo.prevHalfmove;
    this.fullmoveNumber = undo.prevFullmove;
    this.kingPos.w = undo.prevKingW;
    this.kingPos.b = undo.prevKingB;
    this.hash = undo.prevHash;
  }

  /**
   * Format a legal move into Standard Algebraic Notation (SAN) BEFORE executing it.
   */
  formatSAN(move, allLegalMoves = null) {
    const N = this.N;
    const fx = move.from % N;
    const fy = (move.from - fx) / N;
    const tx = move.to % N;
    const ty = (move.to - tx) / N;
    const destSq = squareToAlgebraic(tx, ty);

    let san = '';
    if (move.isCastle === 'right') {
      san = 'O-O';
    } else if (move.isCastle === 'left') {
      san = 'O-O-O';
    } else if (move.piece.code === 'P') {
      if (move.captured) {
        san = `${fileToLabel(fx)}x${destSq}`;
      } else {
        san = destSq;
      }
      if (move.promotion) {
        san += `=${move.promotion}`;
      }
    } else {
      const def = this.config.pieceCatalog.get(move.piece.code);
      san = def ? def.symbol : move.piece.code;

      const legal = allLegalMoves || this.generateLegalMoves();
      const ambiguous = legal.filter(
        m => m !== move && m.to === move.to && m.from !== move.from && m.piece.code === move.piece.code
      );
      if (ambiguous.length > 0) {
        const sameFile = ambiguous.some(m => (m.from % N) === fx);
        const sameRank = ambiguous.some(m => ((m.from - (m.from % N)) / N) === fy);
        if (!sameFile) san += fileToLabel(fx);
        else if (!sameRank) san += String(fy + 1);
        else san += squareToAlgebraic(fx, fy);
      }

      if (move.captured) san += 'x';
      san += destSq;
    }

    // Check / Checkmate suffix
    const undo = this.makeMoveFast(move);
    const inCheck = this.isInCheck(this.turn);
    if (inCheck) {
      const replies = this.generateLegalMoves();
      san += replies.length === 0 ? '#' : '+';
    }
    this.unmakeMoveFast(move, undo);
    return san;
  }

  /**
   * Commit a move to the game history (for UI / gameplay).
   */
  playMove(move) {
    const allLegal = this.generateLegalMoves();
    const san = this.formatSAN(move, allLegal);
    const undo = this.makeMoveFast(move);
    const count = (this.positionCounts.get(this.hash) || 0) + 1;
    this.positionCounts.set(this.hash, count);
    this.history.push({ move, san, undo, hash: this.hash });
    return san;
  }

  /**
   * Undo the most recent committed move from game history.
   */
  undoMove() {
    if (this.history.length === 0) return null;
    const entry = this.history.pop();
    const curCount = this.positionCounts.get(entry.hash) || 1;
    if (curCount <= 1) this.positionCounts.delete(entry.hash);
    else this.positionCounts.set(entry.hash, curCount - 1);
    this.unmakeMoveFast(entry.move, entry.undo);
    return entry;
  }

  /**
   * Check for insufficient mating material.
   */
  isInsufficientMaterial() {
    const minors = [];
    const N = this.N;
    for (let i = 0; i < N * N; i++) {
      const p = this.squares[i];
      if (!p || p.code === 'K') continue;
      // Any pawn, major, rider, or compound can mate
      if (p.code === 'P' || p.code === 'Q' || p.code === 'R' || p.code === 'A' || p.code === 'C' || p.code === 'AM') {
        return false;
      }
      const def = this.config.pieceCatalog.get(p.code);
      if (def.category !== 'minor') return false;
      const x = i % N;
      const y = (i - x) / N;
      minors.push({ color: p.color, code: p.code, colorBound: def.colorBound, sqColor: (x + y) % 2 });
    }
    if (minors.length === 0) return true; // K vs K
    if (minors.length === 1) return true; // K+minor vs K
    if (
      minors.length === 2 &&
      minors[0].color !== minors[1].color &&
      minors[0].colorBound &&
      minors[1].colorBound &&
      minors[0].sqColor === minors[1].sqColor
    ) {
      return true; // K+B vs K+B on same color
    }
    return false;
  }

  /**
   * Evaluate complete game status: ongoing, checkmate, stalemate, or draw reason.
   */
  getStatus() {
    const legal = this.generateLegalMoves();
    const inCheck = this.isInCheck(this.turn);

    if (legal.length === 0) {
      if (inCheck) {
        return {
          over: true,
          outcome: 'checkmate',
          winner: this.turn === 'w' ? 'b' : 'w',
          inCheck: true,
          reason: `Checkmate! ${this.turn === 'w' ? 'Black' : 'White'} wins.`,
        };
      }
      return {
        over: true,
        outcome: 'stalemate',
        winner: null,
        inCheck: false,
        reason: 'Draw by stalemate.',
      };
    }

    if ((this.positionCounts.get(this.hash) || 0) >= 3) {
      return {
        over: true,
        outcome: 'draw',
        winner: null,
        inCheck,
        reason: 'Draw by threefold repetition.',
      };
    }

    const limitHalfmoves = this.config.rules.fiftyMoveLimit * 2;
    if (this.config.rules.fiftyMoveRule && this.halfmoveClock >= limitHalfmoves) {
      return {
        over: true,
        outcome: 'draw',
        winner: null,
        inCheck,
        reason: `Draw by ${this.config.rules.fiftyMoveLimit}-move rule.`,
      };
    }

    if (this.isInsufficientMaterial()) {
      return {
        over: true,
        outcome: 'draw',
        winner: null,
        inCheck,
        reason: 'Draw by insufficient mating material.',
      };
    }

    return {
      over: false,
      outcome: 'ongoing',
      winner: null,
      inCheck,
      legalCount: legal.length,
      reason: inCheck ? `${this.turn === 'w' ? 'White' : 'Black'} is in check.` : '',
    };
  }

  /**
   * Exact Perft node counter for move-generation verification.
   */
  perft(depth) {
    if (depth === 0) return 1;
    const moves = this.generateLegalMoves();
    if (depth === 1) return moves.length;
    let nodes = 0;
    for (let i = 0; i < moves.length; i++) {
      const undo = this.makeMoveFast(moves[i]);
      nodes += this.perft(depth - 1);
      this.unmakeMoveFast(moves[i], undo);
    }
    return nodes;
  }

  /**
   * Clone current game state (useful for background AI or what-if analysis).
   */
  clone() {
    const copy = new ChessGame(this.N, this.options);
    copy.squares = [...this.squares];
    copy.kingPos = { ...this.kingPos };
    copy.turn = this.turn;
    copy.castling = {
      w: { ...this.castling.w },
      b: { ...this.castling.b },
    };
    copy.enPassant = this.enPassant
      ? { file: this.enPassant.file, targetRanks: [...this.enPassant.targetRanks], capturedIdx: this.enPassant.capturedIdx }
      : null;
    copy.halfmoveClock = this.halfmoveClock;
    copy.fullmoveNumber = this.fullmoveNumber;
    copy.hash = this.hash;
    copy.positionCounts = new Map(this.positionCounts);
    return copy;
  }
}

/**
 * A fast stand-in for the engine on the hardness gadgets' boards (docs/PSPACE-PLAN.md, "A tiny
 * instance"). The engine sets itself up for every board size with every piece of its roster (472
 * kinds at 1400 x 1400) and a hash key per square and kind, so it cannot load the boards the whole
 * construction needs. This one plays by the same rules: it takes each piece's moves from the
 * engine's own definitions (`getPieceDefinition`, so a knight is a bounded knightrider on big
 * boards), pawns push up to max(1, ⌊(N − 4)/2⌋) squares from their second rank and leave every
 * skipped square to en passant, a promotion offers the engine's promotion choices, and there is no
 * castling (`load` gives no rights). A move is legal when it leaves the mover's king unattacked, as
 * in the engine, down to its handling of a missing king (it looks from the square (−1, 0)) and of a
 * captured one (its square is kept).
 *
 * The gadgets' walls are frozen: hardly any piece has a move. So `fastLoad` keeps the boards it has
 * seen (bases), with the pieces that have a move there, and loads a board as one of them plus the
 * squares that differ. A piece's moves depend only on the squares it looks at: along each of its
 * lines up to the first piece, and the squares its pawn moves and leaps reach. So only pieces on a
 * changed square, the first piece on each line out of one, and the base's own movers can have moves
 * that differ from the base's; the others have none, as in the base.
 *
 * `useEngine('fast' | 'real' | 'check')` in race.mjs chooses what `load` returns; 'check' runs
 * both and throws where they differ, so that every gadget check doubles as a comparison.
 */
import { getPieceDefinition } from '../../src/engine/geometry.js';
import { createGameConfig } from '../../src/engine/setup.js';

// the options of race.mjs's games: adaptive scaling on, no fifty-move rule
const OPTIONS = { fiftyMoveRule: false };

// A square holds 0 (empty) or v = 2(c + 1) + b: c indexes the piece's code in CODES, b is 1 for black.
const CODES = ['P', 'K'];
const INDEX = new Map(CODES.map((c, i) => [c, i]));
const PAWN = 0, KING = 1;
const PIECE = [];

function codeIndex(c) {
  let i = INDEX.get(c);
  if (i === undefined) {
    i = CODES.length;
    CODES.push(c);
    INDEX.set(c, i);
  }
  return i;
}
const valueOf = (color, c) => ((codeIndex(c) + 1) << 1) | (color === 'b' ? 1 : 0);
const kind = (v) => (v >> 1) - 1;
function pieceOf(v) {
  return (PIECE[v] ??= Object.freeze({ color: v & 1 ? 'b' : 'w', code: CODES[kind(v)] }));
}
function charValue(ch) {
  if (ch === '.') return 0;
  const c = ch.toUpperCase();
  return valueOf(ch === c ? 'w' : 'b', c);
}

const ORTH = [[1, 0], [-1, 0], [0, 1], [0, -1]];
const DIAG = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
const LINES = [...ORTH, ...DIAG];

/** What the engine's configuration for N says about the pieces: their atoms, pushes, promotions. */
class Rules {
  constructor(N) {
    this.N = N;
    this.push = Math.max(1, Math.floor((N - 4) / 2));
    this.atomsOf = [];
    this.config = null;
  }

  atoms(k) {
    return (this.atomsOf[k] ??= getPieceDefinition(CODES[k], this.N, OPTIONS).atoms.map(a => ({ key: `${a.a},${a.b}`, vectors: a.vectors, maxSteps: a.maxSteps })));
  }

  /** The engine's promotion choices, in its order (its configuration is built only when needed). */
  promotions() {
    this.config ??= createGameConfig(this.N, OPTIONS);
    return this.config.promotionChoices;
  }
}

const rules = new Map();
const rulesFor = (N) => {
  if (!rules.has(N)) rules.set(N, new Rules(N));
  return rules.get(N);
};

/** Lets fastboard use a configuration the engine already built for N (race.mjs passes its own). */
export function shareConfig(N, config) {
  rulesFor(N).config ??= config;
}

/** A board the loader has parsed in full, with the squares of the pieces that have a move there. */
class Base {
  constructor(rows) {
    const N = rows.length;
    this.N = N;
    this.rows = rows;
    this.sq = new Uint16Array(N * N);
    this.count = [];
    for (let r = 0; r < N; r++) {
      const row = rows[r], y = N - 1 - r;
      if (row.length !== N) throw new Error('fastboard: the board is not square');
      for (let x = 0; x < N; x++) {
        if (row.charCodeAt(x) === 46) continue;
        const v = charValue(row[x]);
        this.sq[y * N + x] = v;
        this.count[v] = (this.count[v] ?? 0) + 1;
      }
    }
    const g = new FastGame(this, this.sq, this.count, new Set(), 'w');
    this.kings = g.kingPos;
    this.movers = [];
    for (let i = 0; i < N * N; i++) if (this.sq[i] && g.hasMove(i)) this.movers.push(i);
  }
}

const bases = new Map();

/**
 * The board `rows` (top row first, as everywhere in the gadgets) with `turn` to move, as a game
 * with the engine's interface: generateLegalMoves, makeMoveFast, unmakeMoveFast, isInCheck,
 * getStatus, turn, N, kingPos, squares, getPieceObj.
 * With `scratch`, the game borrows its base's one working board instead of a copy of the whole
 * board (14 MB at 2644 x 2644): the squares the game last lent it changed are put back. Such a game
 * is good only until the next scratch load from its base, so it is for answers taken at once
 * (`legal` in controller.mjs).
 */
export function fastLoad(rows, turn = 'w', { scratch = false } = {}) {
  const N = rows.length;
  const list = bases.get(N) ?? [];
  let best = null, same = -1;
  // a tracked board (`track` in controller.mjs) is its board's base plus its differences
  const tracked = rows.ref && rows.diff ? rows.ref : null;
  if (tracked) {
    best = list.find(b => b.rows === tracked) ?? null;
    if (best) same = N;
  } else {
    for (const b of list) {
      let s = 0;
      for (let r = 0; r < N; r++) if (rows[r] === b.rows[r]) s++;
      if (s > same) { best = b; same = s; }
    }
  }
  if (!best || same < N / 2) {
    best = new Base(tracked ?? rows);
    list.unshift(best);
    if (list.length > 4) list.pop();
    bases.set(N, list);
  } else if (list[0] !== best) {
    list.splice(list.indexOf(best), 1);
    list.unshift(best);
  }
  let sq;
  if (!scratch) sq = best.sq.slice();
  else {
    if (!best.work) best.work = best.sq.slice();
    else if (best.lent) for (const i of best.lent.changed) best.work[i] = best.sq[i];
    sq = best.work;
  }
  const count = best.count.slice();
  const changed = new Set();
  if (tracked) {
    for (const [i, ch] of rows.diff) {
      const v = charValue(ch);
      if (sq[i]) count[sq[i]]--;
      if (v) count[v] = (count[v] ?? 0) + 1;
      sq[i] = v;
      changed.add(i);
    }
  } else for (let r = 0; r < N; r++) {
    const row = rows[r], brow = best.rows[r];
    if (row === brow) continue;
    const y = N - 1 - r;
    for (let x = 0; x < N; x++) {
      if (row.charCodeAt(x) === brow.charCodeAt(x)) continue;
      const i = y * N + x, v = charValue(row[x]);
      if (sq[i]) count[sq[i]]--;
      if (v) count[v] = (count[v] ?? 0) + 1;
      sq[i] = v;
      changed.add(i);
    }
  }
  const g = new FastGame(best, sq, count, changed, turn);
  if (scratch) best.lent = g;
  return g;
}

export class FastGame {
  constructor(base, sq, count, changed, turn) {
    this.base = base;
    this.N = base.N;
    this.rules = rulesFor(this.N);
    this.sq = sq;
    this.count = count;
    this.changed = changed;
    this.turn = turn;
    this.enPassant = null;
    this.groupsOf = [null, null];
    // the base's kings, unless a changed square holds or held one
    let touched = !base.kings;
    if (!touched) for (const i of changed) if (kind(sq[i]) === KING || kind(base.sq[i]) === KING) { touched = true; break; }
    if (!touched) this.kingPos = { ...base.kings };
    else {
      // as the engine's loader: it reads the board from the top row down, each row from the left,
      // and keeps the last king of each colour it meets
      this.kingPos = { w: -1, b: -1 };
      const N = this.N;
      for (let y = N - 1; y >= 0; y--) for (let x = 0; x < N; x++) {
        const v = sq[y * N + x];
        if (v && kind(v) === KING) this.kingPos[v & 1 ? 'b' : 'w'] = y * N + x;
      }
    }
  }

  /** The engine's squares array (piece objects or null), for code that reads it. */
  get squares() {
    return Array.from(this.sq, v => (v ? pieceOf(v) : null));
  }

  getPieceObj(color, c) {
    return pieceOf(valueOf(color, c));
  }

  bump(v, d) {
    const n = (this.count[v] ?? 0) + d;
    this.count[v] = n;
    if (n === 0 || (n === 1 && d > 0)) this.groupsOf[v & 1] = null;
  }

  /**
   * The engine's attack groups for one colour (b = 1 for black), from the kinds of piece it has
   * on the board: each (a, b) atom with its vectors and each kind's reach along it. Pawns attack
   * on their own.
   */
  groups(b) {
    if (this.groupsOf[b]) return this.groupsOf[b];
    const map = new Map();
    for (let v = 2 + b; v < this.count.length; v += 2) {
      if (!this.count[v] || kind(v) === PAWN) continue;
      const k = kind(v);
      for (const atom of this.rules.atoms(k)) {
        let g = map.get(atom.key);
        if (!g) map.set(atom.key, (g = { key: atom.key, vectors: atom.vectors, reach: 0, steps: [] }));
        g.steps[k] = Math.max(g.steps[k] ?? 0, atom.maxSteps);
        g.reach = Math.max(g.reach, atom.maxSteps);
      }
    }
    return (this.groupsOf[b] = [...map.values()]);
  }

  /** Pseudo-legal moves of the piece on square i, pushed onto `out` (or: whether it has one). */
  pieceMoves(i, out, any = false) {
    const N = this.N, sq = this.sq, v = sq[i], black = v & 1, piece = pieceOf(v);
    const x = i % N, y = (i - x) / N;
    const add = (to, captured, extra) => {
      if (any) return true;
      out.push({ from: i, to, piece, captured, promotion: null, isEnPassant: false, epCapturedIdx: -1, isCastle: null, rookFrom: -1, rookTo: -1, epTrail: null, ...extra });
      return false;
    };
    const promote = (to, captured) => {
      if (any) return true;
      for (const p of this.rules.promotions()) add(to, captured, { promotion: p });
      return false;
    };
    if (kind(v) === PAWN) {
      const dir = black ? -1 : 1, start = black ? N - 2 : 1, last = black ? 0 : N - 1;
      const max = y === start ? this.rules.push : 1;
      for (let s = 1; s <= max; s++) {
        const ny = y + dir * s;
        if (ny < 0 || ny >= N) break;
        const t = ny * N + x;
        if (sq[t]) break;
        if (ny === last) { if (promote(t, null)) return true; continue; }
        let trail = null;
        if (s >= 2) {
          const targetRanks = [];
          for (let k = 1; k < s; k++) targetRanks.push(y + dir * k);
          trail = { file: x, targetRanks, capturedIdx: t };
        }
        if (add(t, null, { epTrail: trail })) return true;
      }
      const ny = y + dir;
      if (ny >= 0 && ny < N) {
        for (const dx of [-1, 1]) {
          const nx = x + dx;
          if (nx < 0 || nx >= N) continue;
          const t = ny * N + nx, w = sq[t];
          if (w && (w & 1) !== black) {
            if (ny === last ? promote(t, pieceOf(w)) : add(t, pieceOf(w))) return true;
          } else if (!w && this.enPassant && this.enPassant.file === nx && this.enPassant.targetRanks.includes(ny)) {
            const c = this.enPassant.capturedIdx, cv = sq[c];
            if (cv && (cv & 1) !== black && kind(cv) === PAWN && add(t, pieceOf(cv), { isEnPassant: true, epCapturedIdx: c })) return true;
          }
        }
      }
      return false;
    }
    for (const atom of this.rules.atoms(kind(v))) {
      for (const [dx, dy] of atom.vectors) {
        let nx = x + dx, ny = y + dy, step = 1;
        while (step <= atom.maxSteps && nx >= 0 && nx < N && ny >= 0 && ny < N) {
          const t = ny * N + nx, w = sq[t];
          if (!w) { if (add(t, null)) return true; }
          else { if ((w & 1) !== black && add(t, pieceOf(w))) return true; break; }
          nx += dx; ny += dy; step++;
        }
      }
    }
    return false;
  }

  hasMove(i) {
    return this.pieceMoves(i, null, true);
  }

  /** The squares whose pieces may have moves: the base's movers, and around the changed squares. */
  candidates() {
    const N = this.N, sq = this.sq, out = new Set();
    for (const i of this.base.movers) if (sq[i]) out.add(i);
    if (!this.changed.size) return [...out];
    // leapers and riders along other lines than the queen's, of either colour
    const other = [...this.groups(0), ...this.groups(1)].filter(g => g.key !== '0,1' && g.key !== '1,1');
    const first = (x0, y0, dx, dy, reach) => {
      let x = x0 + dx, y = y0 + dy;
      for (let s = 1; s <= reach && x >= 0 && x < N && y >= 0 && y < N; s++) {
        const t = y * N + x;
        if (sq[t]) { out.add(t); return; }
        x += dx; y += dy;
      }
    };
    for (const c of this.changed) {
      if (sq[c]) out.add(c);
      const x0 = c % N, y0 = (c - x0) / N;
      for (const [dx, dy] of LINES) first(x0, y0, dx, dy, Infinity);
      for (const g of other) for (const [dx, dy] of g.vectors) first(x0, y0, dx, dy, g.reach);
    }
    return [...out].sort((a, b) => a - b);
  }

  generatePseudoLegalMoves(color = this.turn, onlyFromIdx = -1) {
    const out = [], b = color === 'b' ? 1 : 0;
    const from = onlyFromIdx >= 0 ? [onlyFromIdx] : this.candidates();
    for (const i of from) if (this.sq[i] && (this.sq[i] & 1) === b) this.pieceMoves(i, out);
    return out;
  }

  generateLegalMoves(onlyFromIdx = -1) {
    return this.generatePseudoLegalMoves(this.turn, onlyFromIdx).filter(m => this.isLegal(m));
  }

  /** Whether the pseudo-legal move `m` of the side to move leaves its king unattacked. */
  isLegal(m) {
    const color = this.turn;
    const u = this.makeMoveFast(m);
    const bad = this.isInCheck(color);
    this.unmakeMoveFast(m, u);
    return !bad;
  }

  /** Whether (tx, ty) is attacked by `by`, as the engine's isSquareAttacked (also off the board). */
  isSquareAttacked(tx, ty, by) {
    const N = this.N, sq = this.sq, b = by === 'b' ? 1 : 0;
    const pr = b ? ty + 1 : ty - 1;
    if (pr >= 0 && pr < N) {
      const pawn = ((PAWN + 1) << 1) | b;
      if (tx > 0 && sq[pr * N + tx - 1] === pawn) return true;
      if (tx + 1 < N && sq[pr * N + tx + 1] === pawn) return true;
    }
    for (const g of this.groups(b)) {
      for (const [dx, dy] of g.vectors) {
        let x = tx + dx, y = ty + dy, step = 1;
        while (step <= g.reach && x >= 0 && x < N && y >= 0 && y < N) {
          const w = sq[y * N + x];
          if (w) {
            if ((w & 1) === b) {
              const s = g.steps[kind(w)];
              if (s !== undefined && s >= step) return true;
            }
            break;
          }
          x += dx; y += dy; step++;
        }
      }
    }
    return false;
  }

  isInCheck(color = this.turn) {
    const k = this.kingPos[color], kx = k % this.N, ky = (k - kx) / this.N;
    return this.isSquareAttacked(kx, ky, color === 'w' ? 'b' : 'w');
  }

  makeMoveFast(m) {
    const sq = this.sq, v = sq[m.from], black = v & 1;
    const undo = { turn: this.turn, ep: this.enPassant, kw: this.kingPos.w, kb: this.kingPos.b, v, to: sq[m.to], placed: v, epV: 0, added: [] };
    const touch = (i) => { if (!this.changed.has(i)) { this.changed.add(i); undo.added.push(i); } };
    touch(m.from); touch(m.to);
    sq[m.from] = 0;
    if (m.isEnPassant) {
      undo.epV = sq[m.epCapturedIdx];
      sq[m.epCapturedIdx] = 0;
      touch(m.epCapturedIdx);
      this.bump(undo.epV, -1);
    } else if (undo.to) this.bump(undo.to, -1);
    if (m.promotion) {
      undo.placed = valueOf(black ? 'b' : 'w', m.promotion);
      this.bump(v, -1);
      this.bump(undo.placed, 1);
    }
    sq[m.to] = undo.placed;
    if (kind(v) === KING) this.kingPos[black ? 'b' : 'w'] = m.to;
    this.enPassant = m.epTrail;
    // squares a pawn skipped can be taken en passant: pawns beside them may move now
    if (m.epTrail) for (const r of m.epTrail.targetRanks) touch(r * this.N + m.epTrail.file);
    this.turn = black ? 'w' : 'b';
    return undo;
  }

  unmakeMoveFast(m, undo) {
    const sq = this.sq;
    sq[m.from] = undo.v;
    sq[m.to] = undo.to;
    if (m.promotion) {
      this.bump(undo.placed, -1);
      this.bump(undo.v, 1);
    }
    if (m.isEnPassant) {
      sq[m.epCapturedIdx] = undo.epV;
      this.bump(undo.epV, 1);
    } else if (undo.to) this.bump(undo.to, 1);
    this.turn = undo.turn;
    this.enPassant = undo.ep;
    this.kingPos.w = undo.kw;
    this.kingPos.b = undo.kb;
    for (const i of undo.added) this.changed.delete(i);
  }

  /**
   * The engine's status as far as mate and stalemate go. Its draws by repetition, the fifty-move
   * rule and insufficient material are left out: the gadgets' checks never ask for them.
   */
  getStatus() {
    const legal = this.generateLegalMoves();
    const inCheck = this.isInCheck(this.turn);
    if (legal.length === 0) {
      return inCheck
        ? { over: true, outcome: 'checkmate', winner: this.turn === 'w' ? 'b' : 'w', inCheck: true }
        : { over: true, outcome: 'stalemate', winner: null, inCheck: false };
    }
    return { over: false, outcome: 'ongoing', winner: null, inCheck, legalCount: legal.length };
  }
}

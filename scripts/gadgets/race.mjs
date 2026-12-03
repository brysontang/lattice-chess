/**
 * Queen-race gadget for the hardness reduction (see lean/LatticeChess/Gadgets.lean).
 *
 *   node scripts/gadgets/race.mjs check   # check every race board with the JS engine
 *   node scripts/gadgets/race.mjs lean    # print the boards and theorems for Gadgets.lean
 *   node scripts/gadgets/race.mjs family  # the formula of RaceFamily.lean against the engine
 *
 * Each half of an N x N board is a solid wall of one colour (white pawns facing up on top,
 * black pawns facing down below, back to back). Each queen sits in a staircase channel
 * through its own colour's wall that leads to the enemy king's pocket. A queen needs one
 * move per stair, and its last move lands on the line to the enemy king and mates.
 */
import { pathToFileURL } from 'node:url';
import { ChessGame } from '../../src/engine/board.js';
import { fastLoad, shareConfig } from './fastboard.mjs';

// ---------- building boards ----------
// Top half (White's wall): white pawns everywhere, a zigzag channel of `a` diagonal segments
// (length L) for the white queen, ending in a line that points at the black king's pocket.
export function topHalf(N, H, a, { L = 1, T = 1, u0 = 4 } = {}) {
  const cells = new Map(); // key "x,y" (board coords) -> char
  const key = (x, y) => `${x},${y}`;
  const y0 = N - H; // first row of the top half
  for (let y = y0; y < N; y++) for (let x = 0; x < N; x++) cells.set(key(x, y), 'P');
  // zigzag corners
  const corners = [[u0, y0 + 2]];
  const dirs = [];
  for (let i = 0; i < a; i++) {
    const d = i % 2 === 0 ? [1, 1] : [-1, 1];
    dirs.push(d);
    const [cx, cy] = corners[corners.length - 1];
    corners.push([cx + L * d[0], cy + L * d[1]]);
  }
  const channel = [];
  for (let i = 0; i < a; i++) {
    const [cx, cy] = corners[i];
    for (let s = 0; s <= L; s++) channel.push([cx + s * dirs[i][0], cy + s * dirs[i][1]]);
  }
  // mating line from the last corner: direction opposite in x to the last segment, going up
  const last = corners[a];
  const md = a % 2 === 0 ? [1, 1] : [-1, 1];
  for (let t = 1; t <= T; t++) channel.push([last[0] + t * md[0], last[1] + t * md[1]]);
  const king = [last[0] + (T + 1) * md[0], last[1] + (T + 1) * md[1]];
  for (const [x, y] of channel) cells.set(key(x, y), '.');
  // bishops under every channel square (else the pawn below would push into it)
  for (const [x, y] of channel) {
    if (cells.get(key(x, y - 1)) === 'P') cells.set(key(x, y - 1), 'B');
  }
  cells.set(key(king[0], king[1]), 'k');
  // the other square diagonally below the king would hold a checking pawn: use a rook
  const other = [king[0] + md[0], king[1] - 1];
  cells.set(key(other[0], other[1]), 'R');
  cells.set(key(corners[0][0], corners[0][1]), 'Q');
  return { cells, corners, king, channel };
}

export function buildRace(N, a, b, opts = {}) {
  const H = N / 2;
  const top = topHalf(N, H, a, opts);
  const bot = topHalf(N, H, b, opts);
  const rows = [];
  for (let y = N - 1; y >= 0; y--) {
    let row = '';
    for (let x = 0; x < N; x++) {
      if (y >= N - H) row += top.cells.get(`${x},${y}`);
      else {
        // rotate the second top half by 180 degrees and swap colours
        const c = bot.cells.get(`${N - 1 - x},${N - 1 - y}`);
        row += c === '.' ? '.' : (c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase());
      }
    }
    rows.push(row);
  }
  return rows;
}

// ---------- the board formula of lean/LatticeChess/RaceFamily.lean ----------
// Each half in its own coordinates (u, v): row v = 0 meets the other half, the owner's
// pawns face +v. Stair k is (sx(k), k + 2); a bishop stands under every stair; the enemy
// king's pocket and the rook sit at the top of the staircase.
const sx = (i) => 4 + (((i % 2) + 2) % 2); // Lean's Int.emod
function tag(a, u, v) {
  if (2 <= v && v <= a + 3 && u === sx(v - 2)) return 'stair';
  if (1 <= v && v <= a + 2 && u === sx(v - 1)) return 'bishop';
  if (u === 2 * sx(a + 1) - sx(a) && v === a + 4) return 'king';
  if (u === 3 * sx(a + 1) - 2 * sx(a) && v === a + 3) return 'rook';
  return 'pawn';
}
function halfChar(white, a, q, u, v) {
  const own = (ch) => (white ? ch : ch.toLowerCase());
  switch (tag(a, u, v)) {
    case 'stair': return v === q + 2 ? own('Q') : '.';
    case 'bishop': return own('B');
    case 'king': return white ? 'k' : 'K';
    case 'rook': return own('R');
    default: return own('P');
  }
}
/** `board H L S` of RaceFamily.lean: routes a (White) and b (Black), queens on stairs i, j. */
export function formulaRace(H, a, b, i = 0, j = 0) {
  const rows = [];
  for (let y = 2 * H - 1; y >= 0; y--) {
    let row = '';
    for (let x = 0; x < 2 * H; x++) {
      row += y >= H ? halfChar(true, a, i, x, y - H) : halfChar(false, b, j, 2 * H - 1 - x, H - 1 - y);
    }
    rows.push(row);
  }
  return rows;
}

// ---------- loading into the engine ----------
// A ChessGame's constructor builds Zobrist tables of N^2 BigInts, which dominates loading on big
// boards; those tables never change, so each load starts from a shallow copy of one game per size.
const templates = new Map();
function freshGame(N) {
  if (!templates.has(N)) {
    templates.set(N, new ChessGame(N, { fiftyMoveRule: false }));
    shareConfig(N, templates.get(N).config);
  }
  const g = Object.assign(Object.create(ChessGame.prototype), templates.get(N));
  g.squares = new Array(N * N).fill(null);
  g.kingPos = { w: -1, b: -1 };
  g.fullmoveNumber = 1;
  g.history = [];
  return g;
}

let ENGINE = process.env.LATTICE_ENGINE ?? 'real';

/**
 * Which engine `load` uses: 'real' (the game's own), 'fast' (fastboard.mjs, for boards the engine
 * cannot load) or 'check' (both, throwing where their moves, checks or outcomes differ). The
 * environment variable LATTICE_ENGINE sets it too. Returns the previous choice.
 */
export function useEngine(mode) {
  if (!['real', 'fast', 'check'].includes(mode)) throw new Error(`no engine ${mode}`);
  const was = ENGINE;
  ENGINE = mode;
  return was;
}

/** The board as a game (see `useEngine`); `scratch`: see `fastLoad`. */
export function load(rows, turn = 'w', { scratch = false } = {}) {
  if (ENGINE === 'fast') return fastLoad(rows, turn, { scratch });
  const g = realLoad(rows, turn);
  return ENGINE === 'check' ? checked(g, fastLoad(rows, turn, { scratch }), rows) : g;
}

const moveKey = (m) => `${m.piece.color}${m.piece.code}${m.from}${m.captured ? 'x' : '-'}${m.to}${m.isEnPassant ? 'ep' : ''}${m.promotion ?? ''}`;

/** The engine's game, with every answer compared with fastboard's (see `useEngine`). */
function checked(g, f, rows) {
  const fail = (what, a, b) => { throw new Error(`fastboard differs from the engine (${what}): ${a} / ${b}\n${rows.join('\n')}`); };
  const over = {
    generateLegalMoves() {
      f.turn = g.turn;
      const a = g.generateLegalMoves(), b = f.generateLegalMoves();
      const ka = a.map(moveKey).sort().join(' '), kb = b.map(moveKey).sort().join(' ');
      if (ka !== kb) fail(`legal moves, ${g.turn} to move`, ka, kb);
      return a;
    },
    isInCheck(color = g.turn) {
      const a = g.isInCheck(color), b = f.isInCheck(color);
      if (a !== b) fail(`${color} in check`, a, b);
      return a;
    },
    getStatus() {
      f.turn = g.turn;
      const a = g.getStatus(), b = f.getStatus();
      const oa = ['checkmate', 'stalemate'].includes(a.outcome) ? a.outcome : 'on', ob = ['checkmate', 'stalemate'].includes(b.outcome) ? b.outcome : 'on';
      if (oa !== ob || a.inCheck !== b.inCheck) fail('status', `${a.outcome} ${a.inCheck}`, `${b.outcome} ${b.inCheck}`);
      return a;
    },
    makeMoveFast(m) { f.turn = g.turn; return { u: g.makeMoveFast(m), v: f.makeMoveFast(m) }; },
    unmakeMoveFast(m, u) { g.unmakeMoveFast(m, u.u); f.unmakeMoveFast(m, u.v); },
  };
  return new Proxy(g, {
    get(t, p) { return p in over ? over[p] : (typeof t[p] === 'function' ? t[p].bind(t) : t[p]); },
    set(t, p, v) { t[p] = v; if (p === 'turn') f.turn = v; return true; },
  });
}

function realLoad(rows, turn = 'w') {
  const N = rows.length;
  const g = freshGame(N);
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

/**
 * fastboard against the engine on random positions: both kings, a few pieces of each kind the
 * gadgets use and many pawns, some on their first rank (long pushes, en passant) and some a step
 * from promoting, played on at random with both engines compared at every move (the 'check'
 * engine). Every few moves the position is loaded afresh, which fastboard builds from a board it
 * has seen. Returns how often each kind of move came up.
 */
export function crossCheckFast({ sizes = [10, 12, 16, 24], games = 8, plies = 40, seed = 1 } = {}) {
  const was = useEngine('check');
  let s = seed >>> 0;
  const rnd = (n) => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return (s >>> 8) % n; };
  const seen = { moves: 0, captures: 0, ep: 0, promotions: 0, checks: 0, mates: 0, stalemates: 0, reloads: 0 };
  const rowsOf = (g) => {
    const rows = [], sq = g.squares;
    for (let y = g.N - 1; y >= 0; y--) {
      let row = '';
      for (let x = 0; x < g.N; x++) {
        const p = sq[y * g.N + x];
        if (p && p.code.length > 1) return null;   // a piece one letter cannot name
        row += p ? (p.color === 'w' ? p.code : p.code.toLowerCase()) : '.';
      }
      rows.push(row);
    }
    return rows;
  };
  try {
    for (const N of sizes) for (let k = 0; k < games; k++) {
      const cells = Array.from({ length: N }, () => Array(N).fill('.'));
      const put = (ch, lo, hi) => {
        for (let tries = 0; tries < 100; tries++) {
          const x = rnd(N), y = lo + rnd(hi - lo + 1);
          if (cells[N - 1 - y][x] === '.') { cells[N - 1 - y][x] = ch; return; }
        }
      };
      put('K', 0, N - 1); put('k', 0, N - 1);
      for (const ch of 'QRBNqrbn') for (let c = rnd(3); c > 0; c--) put(ch, 0, N - 1);
      for (let c = N + rnd(N); c > 0; c--) put('P', 1, N - 2);
      for (let c = N + rnd(N); c > 0; c--) put('p', 1, N - 2);
      for (let c = 2 + rnd(N >> 1); c > 0; c--) { put('P', 1, 1); put('p', N - 2, N - 2); }
      let g = load(cells.map(r => r.join('')), rnd(2) ? 'w' : 'b');
      for (let p = 0; p < plies; p++) {
        const ms = g.generateLegalMoves(), st = g.getStatus();
        if (g.isInCheck(g.turn)) seen.checks++;
        if (!ms.length) { seen[st.outcome === 'checkmate' ? 'mates' : 'stalemates']++; break; }
        // moves that matter most to the comparison, when there are any: en passant, promotions
        const rare = ms.filter(m => m.isEnPassant || m.promotion || (m.epTrail && rnd(2)));
        const m = rare.length && rnd(2) ? rare[rnd(rare.length)] : ms[rnd(ms.length)];
        seen.moves++;
        if (m.captured) seen.captures++;
        if (m.isEnPassant) seen.ep++;
        if (m.promotion) seen.promotions++;
        g.makeMoveFast(m);
        const rows = p % 6 === 5 ? rowsOf(g) : null;
        if (rows) { g = load(rows, g.turn); seen.reloads++; }
      }
    }
  } finally {
    useEngine(was);
  }
  return seen;
}

export function movers(g, color) {
  const set = new Set();
  const saved = g.turn;
  g.turn = color;
  for (const m of g.generateLegalMoves()) set.add(m.from);
  g.turn = saved;
  const sq = set.size ? g.squares : [];
  return [...set].map(i => `${sq[i].color}${sq[i].code}@${i % g.N},${Math.floor(i / g.N)}`);
}

let nodes = 0;
// side to move can force checkmate within k of its own moves
export function wins(g, k) {
  if (k === 0) return false;
  for (const m of g.generateLegalMoves()) {
    nodes++;
    const u = g.makeMoveFast(m);
    const replies = g.generateLegalMoves();
    let ok;
    if (replies.length === 0) ok = g.isInCheck(g.turn);
    else ok = k > 1 && replies.every(r => { const u2 = g.makeMoveFast(r); const w = wins(g, k - 1); g.unmakeMoveFast(r, u2); return w; });
    g.unmakeMoveFast(m, u);
    if (ok) return true;
  }
  return false;
}
// side to move gets mated within k opponent moves, whatever it plays
export function loses(g, k) {
  const ms = g.generateLegalMoves();
  if (ms.length === 0) return g.isInCheck(g.turn);
  return ms.every(m => { const u = g.makeMoveFast(m); const w = wins(g, k); g.unmakeMoveFast(m, u); return w; });
}

// ---------- run ----------
export const PAIRS = [[1, 1], [2, 1], [1, 2], [2, 2], [3, 2], [2, 3], [3, 3]];
const N = 16;

/** Check every race board; returns true iff all claims hold. */
export function check({ quiet = false } = {}) {
  let ok = true;
  for (const [a, b] of PAIRS) {
    const g = load(buildRace(N, a, b), 'w');
    const wm = movers(g, 'w'), bm = movers(g, 'b');
    const w = wins(g, a), early = a > 1 && wins(g, a - 1), l = loses(g, b);
    const expectWin = a <= b;
    const good = wm.length === 1 && bm.length === 1 && w === expectWin && !early &&
      l === !expectWin && !g.isInCheck('w') && !g.isInCheck('b');
    ok &&= good;
    if (!quiet) console.log(`a=${a} b=${b}: movers ${wm} | ${bm}; wins(${a})=${w} wins(${a - 1})=${early} loses(${b})=${l} ${good ? 'OK' : 'FAIL'}`);
  }
  if (!quiet) console.log(ok ? 'all race boards OK' : 'SOME RACE BOARDS FAILED');
  return ok;
}

/**
 * The Lean family against the JS side: the formula draws exactly `buildRace`'s boards at every
 * even size up to `maxN`, and on some boards larger than the kernel ever searched the engine
 * finds what `race_white_wins` / `race_white_loses` / `race_white_not_sooner` prove.
 */
export function checkFamily({ quiet = false, maxN = 32 } = {}) {
  let ok = true;
  let boards = 0;
  for (let N = 12; N <= maxN; N += 2) {
    const H = N / 2;
    for (let a = 1; a <= H - 5; a++) {
      for (let b = 1; b <= H - 5; b++) {
        boards++;
        if (JSON.stringify(formulaRace(H, a, b)) !== JSON.stringify(buildRace(N, a, b))) {
          ok = false;
          if (!quiet) console.log(`formula differs from buildRace at N=${N} a=${a} b=${b}`);
        }
      }
    }
  }
  if (!quiet) console.log(`formula = buildRace on ${boards} boards (N = 12..${maxN})`);
  for (const [H, a, b] of [[10, 5, 5], [10, 5, 4], [10, 4, 5], [11, 6, 5]]) {
    const g = load(formulaRace(H, a, b), 'w');
    const wm = movers(g, 'w'), bm = movers(g, 'b');
    const w = wins(g, a), early = wins(g, a - 1), l = loses(g, b);
    const good = wm.length === 1 && bm.length === 1 && w === (a <= b) && !early && l === (b < a);
    ok &&= good;
    if (!quiet) {
      console.log(`N=${2 * H} a=${a} b=${b}: wins(${a})=${w} wins(${a - 1})=${early} loses(${b})=${l} ${good ? 'OK' : 'FAIL'}`);
    }
  }
  return ok;
}

function lean() {
  let out = '';
  for (const [a, b] of PAIRS) {
    const rows = buildRace(N, a, b);
    out += `/-- Race board: White's route needs ${a} move${a > 1 ? 's' : ''}, Black's ${b}. -/\n`;
    out += `def race${a}${b} : Position := ofRows rows! [\n`;
    out += rows.map(r => `  "${r}"`).join(',\n') + '] .white\n\n';
  }
  process.stdout.write(out);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'lean') lean();
  else if (process.argv[2] === 'family') { if (!checkFamily()) process.exitCode = 1; }
  else if (!check()) process.exitCode = 1;
}

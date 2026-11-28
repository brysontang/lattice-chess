/**
 * Queen-race gadget for the hardness reduction (see lean/LatticeChess/Gadgets.lean).
 *
 *   node scripts/gadgets/race.mjs check   # check every race board with the JS engine
 *   node scripts/gadgets/race.mjs lean    # print the boards and theorems for Gadgets.lean
 *
 * Each half of an N x N board is a solid wall of one colour (white pawns facing up on top,
 * black pawns facing down below, back to back). Each queen sits in a staircase channel
 * through its own colour's wall that leads to the enemy king's pocket. A queen needs one
 * move per stair, and its last move lands on the line to the enemy king and mates.
 */
import { pathToFileURL } from 'node:url';
import { ChessGame } from '../../src/engine/board.js';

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

// ---------- loading into the engine ----------
export function load(rows, turn = 'w') {
  const N = rows.length;
  const g = new ChessGame(N, { fiftyMoveRule: false });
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

export function movers(g, color) {
  const set = new Set();
  const saved = g.turn;
  g.turn = color;
  for (const m of g.generateLegalMoves()) set.add(m.from);
  g.turn = saved;
  return [...set].map(i => `${g.squares[i].color}${g.squares[i].code}@${i % g.N},${Math.floor(i / g.N)}`);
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
  else if (!check()) process.exitCode = 1;
}

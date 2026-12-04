/**
 * Guarded segments: straight runs of empty squares for a queen inside solid pawn walls
 * (docs/PSPACE-PLAN.md, "Guarded segments"). They are the building blocks of channels and of the
 * larger controller.
 *
 *   node scripts/gadgets/segment.mjs     # check every segment with the JS engine
 *
 * Two kinds:
 * - channel: the line runs through the queen's own wall. The queen moves only along the line,
 *   and a pawn of the wall attacks every square of it, so an enemy queen that stops there is lost
 *   (Fraenkel and Lichtenstein's corners defended by the owner's pawns). Channels may turn between
 *   diagonals, or from a diagonal into a file (going in the wall's pawn direction), but a file
 *   cannot turn into a diagonal beyond it: the bishop over the diagonal's first square would touch
 *   the file, and no other piece fits there.
 * - hostile: the line runs from the queen's home into the enemy's wall. Every move the queen can
 *   make, along the line or capturing a wall piece, loses it to a capture its side cannot answer.
 *   This is how a long line guards its squares without the other queen.
 *
 * Pawns that would push into the line are replaced by bishops of the wall, as under race.mjs's
 * staircases. In a hostile wall the two squares diagonally behind the queen's home hold rooks: a
 * pawn or a bishop there would attack the queen at home.
 *
 * Boards are W above B (white pawns facing up on top, black pawns facing down below), with each
 * king boxed in its own wall. Lines for black queens are built directly; white ones are their
 * mirror images (rotate the board and swap colours).
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';
import { legal, variant, mirror } from './controller.mjs';
import { checkCorridors } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];

/** The squares of a polyline: start, then `len` steps along each `dir` in turn. */
export function polyline(start, legs) {
  const sq = [start];
  for (const [[dx, dy], len] of legs) {
    for (let i = 0; i < len; i++) {
      const [x, y] = sq[sq.length - 1];
      sq.push([x + dx, y + dy]);
    }
  }
  return sq;
}

/**
 * An N x N board (W above B) with one line for a black queen.
 *   kind 'channel': the line lies in the black half; `line` lists its squares, all empty.
 *   kind 'hostile': the line lies in the white half; line[0] is the queen's home.
 * Returns { rows, line, home }.
 */
export function buildLine(N, kind, line) {
  const H = N / 2;
  const grid = Array.from({ length: N }, (_, y) => Array.from({ length: N }, () => (y >= H ? 'P' : 'p')));
  const at = ([x, y]) => grid[y][x];
  const put = ([x, y], c) => { grid[y][x] = c; };
  put([N - 1, N - 1], 'K');
  put([0, 0], 'k');
  const onLine = new Set(line.map(key));
  for (const s of line) {
    if (kind === 'channel' ? s[1] >= H : s[1] < H) throw new Error(`${key(s)} is outside the ${kind} wall`);
    put(s, '.');
  }
  // pawns that would push into the line become bishops of the wall (a hostile line's home keeps
  // its pawn: it may step in only once the queen has left)
  for (const [x, y] of kind === 'hostile' ? line.slice(1) : line) {
    const behind = kind === 'channel' ? [x, y + 1] : [x, y - 1];
    const pawn = kind === 'channel' ? 'p' : 'P';
    if (!onLine.has(key(behind)) && at(behind) === pawn) put(behind, kind === 'channel' ? 'b' : 'B');
  }
  let home = null;
  if (kind === 'hostile') {
    home = line[0];
    put(home, 'q');
    // a pawn or bishop diagonally behind the home would attack the queen there
    for (const dx of [-1, 1]) {
      const s = [home[0] + dx, home[1] - 1];
      if (!onLine.has(key(s))) put(s, 'R');
    }
  }
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(grid[y].join(''));
  return { rows, line, home };
}

const parse = (m) => {
  const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/);
  return { from: mm[2], cap: mm[3] === 'x', to: mm[4] };
};
const moves = (rows, over, turn) => legal(variant(rows, over), turn).map(parse);

// The side to move can capture on sq so that the other side cannot recapture there.
function cleanCapture(rows, turn, sq) {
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

/** Squares of `line` a queen on s reaches along straight runs of line squares. */
function alongLine(line, s) {
  const on = new Set(line.map(key));
  const out = [];
  for (const [dx, dy] of DIRS) {
    let t = [s[0] + dx, s[1] + dy];
    while (on.has(key(t))) {
      out.push(key(t));
      t = [t[0] + dx, t[1] + dy];
    }
  }
  return out.sort();
}

/**
 * Engine check of a channel for the queen of colour `side` ('b' or 'w'): with the queen on any
 * square of the line, its side's only moves are along the line and the other side has no move at
 * all; an enemy queen on any square of the line is captured at once, cleanly.
 */
export function checkChannel(rows, line, side) {
  const errs = [];
  const other = side === 'b' ? 'w' : 'b';
  const q = side === 'b' ? 'q' : 'Q', enemyQ = side === 'b' ? 'Q' : 'q';
  for (const s of line) {
    const over = { [key(s)]: q };
    const got = moves(rows, over, side).map(m => `${m.from}${m.cap ? 'x' : '-'}${m.to}`).sort();
    const want = alongLine(line, s).map(t => `${key(s)}-${t}`).sort();
    if (JSON.stringify(got) !== JSON.stringify(want)) errs.push(`queen on ${key(s)}: ${got.join(' ')} (want ${want.join(' ')})`);
    const theirs = moves(rows, over, other);
    if (theirs.length) errs.push(`queen on ${key(s)}: the other side moves ${theirs.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
    if (!cleanCapture(variant(rows, { [key(s)]: enemyQ }), side, key(s))) errs.push(`an enemy queen on ${key(s)} survives`);
  }
  return errs;
}

/**
 * Engine check of a hostile line for the queen of colour `side` at home line[0]: the enemy has no
 * move; the queen reaches every square of the line; every move of its side is a queen move that
 * loses the queen to a capture its side cannot answer.
 */
export function checkHostile(rows, line, side) {
  const errs = [];
  const other = side === 'b' ? 'w' : 'b';
  const q = side === 'b' ? 'q' : 'Q';
  const home = key(line[0]);
  const theirs = moves(rows, {}, other);
  if (theirs.length) errs.push(`the enemy moves ${theirs.map(m => m.from + (m.cap ? 'x' : '-') + m.to).join(' ')}`);
  const mine = moves(rows, {}, side);
  for (const t of line.slice(1)) if (!mine.some(m => m.from === home && m.to === key(t))) errs.push(`the queen cannot reach ${key(t)}`);
  for (const m of mine) {
    if (m.from !== home) { errs.push(`${m.from}${m.cap ? 'x' : '-'}${m.to} is not a queen move`); continue; }
    if (!cleanCapture(variant(rows, { [home]: '.', [m.to]: q }), other, m.to)) errs.push(`the queen on ${m.to} is not lost at once`);
  }
  return errs;
}

/** The test families: straight lines of every direction and length, and turning channels. */
export function families(N = 20) {
  const H = N / 2;
  const out = [];
  const c0 = [N / 2 - 1, H - 3]; // channels start inside the black half, clear of its edge
  for (const d of [[0, -1], [1, -1], [-1, -1]]) {
    for (let len = 1; len <= 5; len++) out.push({ kind: 'channel', name: `channel ${d} x${len}`, line: polyline(c0, [[d, len]]) });
  }
  // (a file cannot turn into a diagonal below it: the bishop over the diagonal's first square
  // touches the file, and no other piece fits there; diagonal-to-file and diagonal turns work)
  const turns = [
    [[[1, -1], 2], [[-1, -1], 3]], [[[-1, -1], 2], [[1, -1], 3]], [[[-1, -1], 3], [[0, -1], 2]],
    [[[1, -1], 3], [[0, -1], 2]], [[[1, -1], 2], [[-1, -1], 2], [[1, -1], 1]],
  ];
  for (const legs of turns) out.push({ kind: 'channel', name: `channel ${legs.map(([d, n]) => `${d}x${n}`).join(' then ')}`, line: polyline(c0, legs) });
  const h0 = [N / 2 - 1, H + 3]; // hostile lines start inside the white half, clear of its edge
  for (const d of [[0, 1], [1, 1], [-1, 1]]) {
    for (let len = 1; len <= 5; len++) out.push({ kind: 'hostile', name: `hostile ${d} x${len}`, line: polyline(h0, [[d, len]]) });
  }
  return out;
}

/**
 * A turn in a hostile corridor: a black queen's corridor through White's wall runs up a diagonal
 * to the corner (13,12), where the queen stops, and on up the file x = 13
 * (`scripts/design/turn.py --local --open --legs 7,5 --size 21`). Below the corner the diagonal
 * runs through plain wall, so it can come from far away, and the file runs up to the top of the
 * board with no piece of z3's at its end, so it can go on as far as it needs to. A literal channel needs one: it leaves its
 * controller on a diagonal, but it can only come into the crossing region up a file
 * (docs/PSPACE-PLAN.md, "A tiny instance").
 */
export const HOSTILE_TURN_ROWS = [
  'PPPPPPPPPPPPPPPPPPPPK',
  'PPPPPPPPPPPRPBPBPPPPP',
  'PPPPPPPPPPPRP.PRPPPPP',
  'PPPPPPPPPPPBP.PPPPPPP',
  'PPPPPPPPPPPBP.P.PPPPP',
  'PPPPPPPPPPP.P.P.PPPPP',
  'PPPPPPPPPPPBP.PBPPPPP',
  'PPPPPPPPPPPPP.PPPPPPP',
  'PPPPPPPPPPP.P.PPPPPPP',
  'PPPPPPPPPPPB.BRBPPPPP',
  'PPPPPPPPPPB.BPBRPPPPP',
  'PPPPPPPPPP.BPRBPPPPPP',
  'PPPPPPPPP.BPPPPPPPPPP',
  'PPPPPPPP.BPPPPPPPPPPP',
  'PPPPPPP.BPPPPPPPPPPPP',
  'PPPPPP.BPPPPPPPPPPPPP',
  'PPPPPPBPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPP',
  'ppppppppppppppppppppp',
  'kpppppppppppppppppppp',
];

export const HOSTILE_TURN = {
  rows: HOSTILE_TURN_ROWS,
  corridor: '6,5 7,6 8,7 9,8 10,9 11,10 12,11 13,12 13,13 13,14 13,15 13,16 13,17 13,18'.split(' '),
  corner: '13,12',
};

/**
 * A zigzag corner: a black queen's corridor through White's wall runs up and to the right from a
 * stop E0 = (5,5) to the corner (9,9), where the queen stops, and on up and to the left
 * (`scripts/design/turn.py --first 1,1 --then -1,1 --legs 4,5 --size 17`, 32 seconds). A file
 * cannot turn into a diagonal, but a diagonal can turn into another, so a clock that leaves its
 * clock square on a diagonal can zigzag, with delay pieces on its legs, before it turns into a file
 * (docs/PSPACE-PLAN.md, "Clocks").
 */
export const ZIGZAG_TURN_ROWS = [
  'PPPPPPPPPPPPPPPPK',
  'PPP.BRRPPPPPPPPPP',
  'PPPB.BP.pPPPPPPPP',
  'PPRPB.P.P.PPPPPPP',
  'PPRPPB.BPBPPPPPPP',
  'PPPBPPB.BRRPPPPPP',
  'PPPPBRPB.BRRPPPPP',
  'PPPPPRRPB.BPPPPPP',
  'PPPPRBRP.BRRPPPPP',
  'PPPRP.B.BPBBPPPPP',
  'PPPRRB.BPRBPPPPPP',
  'PPPRB.BPRRPPPPPPP',
  'PPPPRBRRPPPPPPPPP',
  'PPPPBPPRPPPPPPPPP',
  'PPPPPPPPPPPPPPPPP',
  'ppppppppppppppppp',
  'kpppppppppppppppp',
];

export const ZIGZAG_TURN = {
  rows: ZIGZAG_TURN_ROWS,
  corridor: '5,5 6,6 7,7 8,8 9,9 8,10 7,11 6,12 5,13 4,14'.split(' '),
  corner: '9,9',
  stops: '5,5 9,9',
};

/** Engine check of a turn: nobody moves, and the corner (and E0, where given) are the corridor's only stops. */
export function checkTurn(T = HOSTILE_TURN) {
  const { errs, stops } = checkCorridors(T.rows, T.corridor);
  const want = T.stops ?? T.corner;
  if (stops.join(' ') !== want) errs.push(`stops ${stops.join(' ')}, not just ${want}`);
  return errs;
}

export function check({ quiet = false, N = 20 } = {}) {
  let ok = true;
  for (const f of families(N)) {
    const { rows } = buildLine(N, f.kind, f.line);
    const flip = ([x, y]) => [N - 1 - x, N - 1 - y];
    const run = (r, line, side) => (f.kind === 'channel' ? checkChannel(r, line, side) : checkHostile(r, line, side));
    const errs = [...run(rows, f.line, 'b'), ...run(mirror(rows), f.line.map(flip), 'w').map(e => `(white) ${e}`)];
    ok &&= errs.length === 0;
    if (!quiet || errs.length) console.log(`${errs.length ? 'FAIL' : 'OK  '} ${f.name}${errs.length ? '\n  ' + errs.join('\n  ') : ''}`);
  }
  for (const [name, T] of [['hostile turn, diagonal then file', HOSTILE_TURN], ['zigzag corner, diagonal then diagonal', ZIGZAG_TURN]]) {
    const terrs = checkTurn(T);
    ok &&= terrs.length === 0;
    if (!quiet || terrs.length) console.log(`${terrs.length ? 'FAIL' : 'OK  '} ${name}${terrs.length ? '\n  ' + terrs.join('\n  ') : ''}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

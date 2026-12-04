/**
 * One-way switch gadget for the hardness reduction (see lean/LatticeChess/Switch.lean).
 *
 *   node scripts/gadgets/switch.mjs check   # check the switch with the JS engine
 *   node scripts/gadgets/switch.mjs lean    # print the boards for Switch.lean
 *
 * A black queen may pass from the A end (9,2) to the B end (3,7) but not back. The gate
 * (5,5) holds a white pawn U with a white pawn L below it on (5,4); L is all that blocks a
 * battery of two white rooks aimed along row 4 (the A corridor). Going A -> B the queen
 * captures U and leaves off the battery line. Going B -> A it must step onto row 4 after
 * capturing U; then L steps into the gate, the battery opens, and row 4 is covered.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';

const N = 12;
export const A_END = [9, 2];
export const B_END = [3, 7];

export function buildSwitch() {
  const grid = Array.from({ length: N }, (_, y) => Array.from({ length: N }, () => (y >= 5 ? 'P' : 'p')));
  const set = (x, y, c) => { grid[y][x] = c; };
  for (const x of [0, 1, 2]) set(x, 4, 'P');             // white wall left of the battery
  set(3, 4, 'R'); set(4, 4, 'R'); set(5, 4, 'P');         // battery rooks and pawn L
  for (const x of [6, 7, 8, 9]) set(x, 4, '.');           // A corridor (the battery's line)
  set(9, 3, '.'); set(9, 2, '.');                         // A end, down in black territory
  set(3, 3, 'P'); set(4, 3, 'P');                         // white supports under the rooks
  set(4, 5, 'B');                                         // bishop under the B corridor
  for (const x of [6, 7, 8, 9]) set(x, 6, 'R');           // rooks guarding the corridor's roof
  set(2, 6, 'R'); set(3, 6, 'B'); set(4, 6, '.');         // B corridor (4,6) ...
  set(3, 7, '.');                                         // ... and its end (3,7)
  set(0, 8, 'K');                                         // white king, stuck
  set(11, 11, 'R'); set(10, 11, '.'); set(10, 10, 'N'); set(11, 10, 'N'); // white tempo rook
  set(11, 1, 'k');                                        // black king, stuck
  set(0, 0, 'r'); set(1, 0, '.'); set(0, 1, 'n'); set(1, 1, 'n');         // black tempo rook
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(grid[y].join(''));
  return rows;
}

export function withQueen(rows, [x, y]) {
  return rows.map((r, i) => (rows.length - 1 - i === y ? r.slice(0, x) + 'q' + r.slice(x + 1) : r));
}

const sq = (g, [x, y]) => y * g.N + x;
const queenSq = (g) => g.squares.findIndex(p => p && p.color === 'b' && p.code === 'Q');

function movers(g, color) {
  const saved = g.turn;
  g.turn = color;
  const from = new Set(g.generateLegalMoves().map(m => m.from));
  g.turn = saved;
  return [...from].map(i => [i % g.N, Math.floor(i / g.N)]);
}

/** Black to move forces its queen onto `goal` within k Black moves (full search). */
function reach(g, goal, k) {
  if (k === 0) return false;
  return g.generateLegalMoves().some(m => {
    const u = g.makeMoveFast(m);
    let ok = queenSq(g) === goal;
    if (!ok && k > 1) {
      const replies = g.generateLegalMoves();
      ok = replies.length > 0 && replies.every(r => {
        const u2 = g.makeMoveFast(r); const w = reach(g, goal, k - 1); g.unmakeMoveFast(r, u2); return w;
      });
    }
    g.unmakeMoveFast(m, u);
    return ok;
  });
}

/** White's strategy: capture the queen if possible, else push L into the gate, else tempo. */
function whiteMove(g) {
  const ms = g.generateLegalMoves();
  const q = queenSq(g);
  return ms.find(m => m.to === q)
    ?? ms.find(m => m.piece.code === 'P' && m.from === sq(g, [5, 4]))
    ?? ms.find(m => m.from === sq(g, [11, 11]) || m.from === sq(g, [10, 11]))
    ?? ms[0];
}

/** With White playing `whiteMove`, Black's queen never reaches `goal` within k Black moves. */
function blocks(g, goal, k) {
  if (k === 0 || queenSq(g) < 0) return true;
  return g.generateLegalMoves().every(m => {
    const u = g.makeMoveFast(m);
    let ok = queenSq(g) !== goal;
    if (ok && g.generateLegalMoves().length > 0) {
      const r = whiteMove(g);
      const u2 = g.makeMoveFast(r); ok = blocks(g, goal, k - 1); g.unmakeMoveFast(r, u2);
    }
    g.unmakeMoveFast(m, u);
    return ok;
  });
}

/** Check the switch; `deep` adds the slower searches (full 6-move and strategy 8-move). */
export function check({ quiet = false, deep = false } = {}) {
  const log = (...a) => { if (!quiet) console.log(...a); };
  const rows = buildSwitch();
  const gA = load(withQueen(rows, A_END), 'b');
  const gB = load(withQueen(rows, B_END), 'b');
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const results = {
    movers: same(movers(gA, 'b'), [[0, 0], A_END]) && same(movers(gB, 'b'), [[0, 0], B_END]) &&
      same(movers(gA, 'w'), [[11, 11]]),
    noCheck: !gA.isInCheck('w') && !gA.isInCheck('b') && !gB.isInCheck('w') && !gB.isInCheck('b'),
    forward: reach(gA, sq(gA, B_END), 4),
    backward4: !reach(gB, sq(gB, A_END), 4),
    strategy8: blocks(gB, sq(gB, A_END), 8),
  };
  if (deep) results.backward6 = !reach(gB, sq(gB, A_END), 6);
  for (const [k, v] of Object.entries(results)) log(`${k}: ${v ? 'OK' : 'FAIL'}`);
  return Object.values(results).every(Boolean);
}

function lean() {
  const rows = buildSwitch();
  for (const [name, end, what] of [['switchFromA', A_END, 'the A end (9,2)'], ['switchFromB', B_END, 'the B end (3,7)']]) {
    console.log(`/-- The switch with the black queen at ${what}, Black to move. -/`);
    console.log(`def ${name} : Position := ofRows rows! [`);
    console.log(withQueen(rows, end).map(r => `  "${r}"`).join(',\n') + '] .black\n');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'lean') lean();
  else if (!check({ deep: true })) process.exitCode = 1;
}

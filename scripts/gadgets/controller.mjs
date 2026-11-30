/**
 * The chooser's exit control (docs/PSPACE-PLAN.md, "The chooser"), first part of a variable gadget
 * in Fraenkel and Lichtenstein's style.
 *
 *   node scripts/gadgets/controller.mjs     # check every scenario with the JS engine
 *
 * A white "flip" pawn W stands on p0 = (5,5) and may push once to p1 = (5,6): that sets White's
 * variable. A black queen Q at home h = (6,8) carries the variable's literal to Black's attack. It
 * has two exits on the file below it:
 *   eT = (6,6), safe once W has pushed (W on p1 guards (4,7) and (6,7) instead),
 *   eF = (6,7), safe while W has not (W on p0 guards (4,6) and (6,6)).
 * Stopping on the guarded exit loses the queen to W. Every other piece is frozen. The walls were
 * found by scripts/design/exit_control.py (z3) and are checked here with the engine.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';

export const EXIT_ROWS = [
  'PPPPPPPPPPPK',
  'PP.PpPPpPPPP',
  'PP.prpprp.PP',
  'PP.pbpqpp.PP',
  'PP.p.n.pp.PP',
  'PPpp...prpPP',
  'ppprpPprprpp',
  'ppbrrbprnppp',
  'pp.nbbrrbnpp',
  'pppnrrrn.bpp',
  'pppppppppppp',
  'kppppppppppp',
];
export const P0 = [5, 5], P1 = [5, 6], ET = [6, 6], EF = [6, 7], HOME = [6, 8];

const key = ([x, y]) => `${x},${y}`;

/** The board with some squares changed: `over` maps "x,y" to a piece letter or '.'. */
export function variant(rows, over) {
  const N = rows.length;
  const g = rows.map(r => [...r]);
  for (const [k, v] of Object.entries(over)) {
    const [x, y] = k.split(',').map(Number);
    g[N - 1 - y][x] = v;
  }
  return g.map(r => r.join(''));
}

/** Sorted legal moves of the side to move, as "Pa,b-c,d" / "Pa,bxc,d". */
export function legal(rows, turn) {
  const N = rows.length;
  const g = load(rows, turn);
  const sq = (i) => `${i % N},${Math.floor(i / N)}`;
  return g.generateLegalMoves().map(m => `${m.piece.code}${sq(m.from)}${m.captured ? 'x' : '-'}${sq(m.to)}`).sort();
}

const S1 = { [key(P0)]: '.', [key(P1)]: 'P' };
const exitTo = (state, e) => ({ ...state, [key(HOME)]: '.', [key(e)]: 'q' });

/** Scenario -> [over, side to move, exact legal moves]. */
export const SCENARIOS = {
  'unset, Black to move': [{}, 'b', ['Q6,8-6,6', 'Q6,8-6,7']],
  'unset, White to move': [{}, 'w', ['P5,5-5,6']],
  'set, Black to move': [S1, 'b', ['Q6,8-6,6', 'Q6,8-6,7']],
  'set, White to move': [S1, 'w', []],
  'unset, queen on eT': [exitTo({}, ET), 'w', ['P5,5-5,6', 'P5,5x6,6']],
  'unset, queen on eF': [exitTo({}, EF), 'w', ['P5,5-5,6']],
  'set, queen on eT': [exitTo(S1, ET), 'w', []],
  'set, queen on eF': [exitTo(S1, EF), 'w', ['P5,6x6,7']],
};

export function check({ quiet = false } = {}) {
  let ok = true;
  for (const [name, [over, turn, want]] of Object.entries(SCENARIOS)) {
    const got = legal(variant(EXIT_ROWS, over), turn);
    const good = JSON.stringify(got) === JSON.stringify([...want].sort());
    ok &&= good;
    if (!quiet) console.log(`${good ? 'OK  ' : 'FAIL'} ${name}: ${got.join(' ') || '(none)'}`);
  }
  return ok;
}

// ---------- the merged controller ----------
// A full Boolean controller for a White variable (docs/PSPACE-PLAN.md, "The merged controller"),
// found by scripts/design/merged_controller.py. Squares are [x, y] with y up.

/** Rotate 180 degrees and swap colours: the same position seen from the other side. */
export function mirror(rows) {
  const swap = (ch) => (ch === ch.toUpperCase() ? ch.toLowerCase() : ch.toUpperCase());
  return rows.slice().reverse().map(r => [...r].reverse().map(swap).join(''));
}

const parseMove = (m) => {
  const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/);
  return { from: mm[2], cap: mm[3] === 'x', to: mm[4] };
};
const sqOf = (s) => s.split(',').map(Number);

// The move a-b lands on, or slides through, one of the squares in sqs ("x,y" strings).
function via(a, b, sqs) {
  if (sqs.includes(b)) return true;
  const [ax, ay] = sqOf(a), [bx, by] = sqOf(b);
  const dx = bx - ax, dy = by - ay;
  if (dx && dy && Math.abs(dx) !== Math.abs(dy)) return false;
  const n = Math.max(Math.abs(dx), Math.abs(dy));
  for (let i = 1; i < n; i++) if (sqs.includes(`${ax + i * Math.sign(dx)},${ay + i * Math.sign(dy)}`)) return true;
  return false;
}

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

/**
 * Check a merged controller with the engine. `L` holds the squares p0, p1, eT, eF, h (Q's home),
 * c (C's home) and E. Returns the list of failures (empty when every scenario holds). With
 * `relaxed`, once a queen has left, other pieces may make quiet moves into or through the squares
 * the queens vacated. Every capture of a queen that strays at home must be one the other side
 * cannot answer by recapturing.
 */
export function checkMerged(rows, L, { relaxed = false } = {}) {
  const { p0, p1, eT, eF, h, c, E } = L;
  const errs = [];
  const fail = (s) => errs.push(s);
  const U = {}, S = { [key(p0)]: '.', [key(p1)]: 'P' };
  const withQ = (st, q) => ({ ...st, [key(h)]: '.', ...(q ? { [key(q)]: 'q' } : {}) });
  const withC = (st, cc) => ({ ...st, [key(c)]: '.', ...(cc ? { [key(cc)]: 'Q' } : {}) });
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parseMove);
  const clean = (over, turn, sq) => cleanCapture(variant(rows, over), turn, sq);
  for (const [name, st, F, safe, guarded] of [['unset', U, p0, eF, eT], ['set', S, p1, eT, eF]]) {
    // home, Black to move: only Q moves; every square but the safe exit loses it at once
    const bm = moves(st, 'b');
    for (const m of bm) {
      if (m.from !== key(h) || m.cap) fail(`${name}, home: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
      else if (m.to !== key(safe) && !clean(withQ(st, sqOf(m.to)), 'w', m.to)) fail(`${name}, home: Q on ${m.to} is not lost at once`);
    }
    for (const t of [eT, eF, E]) if (!bm.some(m => m.from === key(h) && m.to === key(t))) fail(`${name}, home: Q cannot reach ${key(t)}`);
    // home, White to move: only C and the flip pawn move; every square but C's open exit loses C
    const wm = moves(st, 'w');
    for (const m of wm) {
      if (m.from === key(F)) { if (!(name === 'unset' && m.to === key(p1))) fail(`${name}, home: pawn ${m.from}-${m.to}`); continue; }
      if (m.from !== key(c) || m.cap) fail(`${name}, home: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
      else if (!(name === 'set' && m.to === key(p0)) && !clean(withC(st, sqOf(m.to)), 'b', m.to)) fail(`${name}, home: C on ${m.to} is not lost at once`);
    }
    if (!wm.some(m => m.from === key(c) && m.to === key(E))) fail(`${name}, home: C cannot reach E`);
    if (name === 'set' && !wm.some(m => m.from === key(c) && m.to === key(p0))) fail('set, home: C cannot leave by p0');
    if (name === 'unset' && !wm.some(m => m.from === key(p0) && m.to === key(p1))) fail('unset, home: no flip');
    // the exits
    if (!moves(withQ(st, guarded), 'w').some(m => m.cap && m.to === key(guarded))) fail(`${name}: Q on the guarded exit survives`);
    const o = withQ(st, safe);
    const wm2 = moves(o, 'w');
    for (const m of wm2) {
      if (m.cap) fail(`${name}, Q on the safe exit: White captures ${m.from}x${m.to}`);
      else if (m.from !== key(c) && m.from !== key(F) && !(relaxed && via(m.from, m.to, [key(h)]))) fail(`${name}, Q on the safe exit: White ${m.from}-${m.to}`);
    }
    if (!wm2.some(m => m.from === key(c) && m.to === key(E))) fail(`${name}, Q on the safe exit: C cannot take E`);
    for (const m of moves(withC(withQ(st, safe), E), 'b')) {
      if (m.cap) fail(`${name}, Q out, C on E: Black captures ${m.from}x${m.to}`);
      else if (m.from !== key(safe) && !(relaxed && via(m.from, m.to, [key(h), key(c)]))) fail(`${name}, Q out, C on E: Black ${m.from}-${m.to}`);
    }
    if (!clean(withC(st, E), 'b', key(E))) fail(`${name}: C on E early is not lost at once`);
  }
  // set: C leaves by p0; then Q takes E and nothing captures it there
  const bm = moves(withC(S, p0), 'b');
  for (const m of bm) {
    if (m.cap) fail(`set, C on p0: Black captures ${m.from}x${m.to}`);
    else if (m.from !== key(h) && !(relaxed && via(m.from, m.to, [key(c)]))) fail(`set, C on p0: Black ${m.from}-${m.to}`);
  }
  if (!bm.some(m => m.from === key(h) && m.to === key(E))) fail('set, C on p0: Q cannot take E');
  for (const m of moves(withQ(withC(S, null), E), 'w')) {
    if (m.cap || !(relaxed && via(m.from, m.to, [key(h), key(c)]))) fail(`set, C gone, Q on E: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
  }
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

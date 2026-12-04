// Checks too slow for `npm test` (the game's own suite): run them with `npm run test:slow`, or
// everything with `npm run test:all`. They check hardness gadgets on large composed boards
// (docs/PSPACE-PLAN.md, "A tiny instance").
import test from 'node:test';
import assert from 'node:assert/strict';

import { check as checkRegion } from '../scripts/gadgets/region.mjs';
import { buildEntry, checkEntry, V_ENTRY, CONSTANT_ENTRY } from '../scripts/gadgets/entry.mjs';
import { cOnEntry } from '../scripts/gadgets/backlash.mjs';
import { buildClockMate, buildWhiteClockMate, checkClockMate } from '../scripts/gadgets/clockmate.mjs';
import { buildClauseMate, checkClauseMate, TWO_CLAUSES_CDG } from '../scripts/gadgets/clausemate.mjs';
import { buildInstance, frames, checkLine, TINY, QBF, specOf } from '../scripts/gadgets/instance.mjs';
import { useEngine } from '../scripts/gadgets/race.mjs';
import { raceGame, qbfValue, smallQBFs } from '../scripts/gadgets/gamerace.mjs';

test('PSPACE plan: a crossing region for two clauses, their altars and one coup-de-grace channel: three queens on a clause\'s islands mate in 6 moves', () => {
  // the crossings on the other files are buildGrid's through-crossings (the grid test in engine.test.mjs);
  // `node scripts/gadgets/region.mjs` checks them all
  assert.ok(checkRegion({ quiet: true, all: false }));
});

test('PSPACE plan: the staircase layout with both routes and with the constant — every island gated, C stops below the not-v island', () => {
  // the leftmost route's diagonal lies highest: not-v's island (13,78), v's (19,63), whose file is
  // capped above its island by a bishop; the constant's not-v island (13,57)
  for (const [ctrl, names, highest, region] of [[V_ENTRY, ['notV', 'v'], '13,74', 41], [CONSTANT_ENTRY, ['notV'], '13,53', 20]]) {
    const E = buildEntry(ctrl, { stair: true });
    const errs = checkEntry(E);
    assert.deepEqual([...errs], []);
    for (const n of names) {
      assert.equal(errs.info[n].island, 2, n);
      assert.equal(errs.info[n].clause, 3, n);
    }
    for (const v of Object.values(cOnEntry(E))) {
      assert.equal(v.region, region);
      assert.equal(v.highest, highest);
      for (const n of names) assert.deepEqual([v.isl[n].island, v.isl[n].clause], [null, null], n);
      assert.deepEqual(v.safeCaptures, []);
    }
  }
});

test('PSPACE plan: the clocks to mate with 9 and 8 delay pieces, both on their 13th move, and the literal routes beside Black\'s', () => {
  // Black's corner (49,44) lies higher, so its region starts on row 48 (158 x 158); the routes keep
  // their lengths with the clock's file and the coup de grace beside them
  const black = buildClockMate({ nb: 9 });
  assert.equal(black.N, 158);
  const eb = checkClockMate(black, { routes: true });
  assert.deepEqual([...eb], []);
  assert.equal(eb.stops.at(-1), black.J);
  for (const n of ['notV', 'v']) assert.deepEqual([eb.info[n].island, eb.info[n].clause], [2, 3], n);
  const white = buildWhiteClockMate({ nw: 8 });
  const ew = checkClockMate(white);
  assert.deepEqual([...ew], []);
  assert.equal(ew.stops.at(-1), white.J);
  assert.deepEqual([eb.moves, ew.moves], [13, 13]);
});

test('PSPACE plan: two clauses whose altars\' exits turn up into files to the clocks\' coup de grace: three queens on a clause\'s islands mate while White has 4 moves elsewhere', () => {
  const R = buildClauseMate(TWO_CLAUSES_CDG);
  assert.equal(R.N, 148);
  assert.deepEqual([R.A, R.Z, R.J, R.K], [['11,99', '23,111'], ['5,105', '17,117'], ['5,129', '17,141'], '21,145']);
  const errs = checkClauseMate(R);
  assert.deepEqual([...errs], []);
  assert.deepEqual(errs.results.map(r => r.forced), [true, true]);
  // the stops past each altar: the corner, three in the checkerboard under the coup de grace, the junction
  assert.deepEqual(errs.results.map(r => r.stops), [['5,105', '5,124', '5,126', '5,128', '5,129'], ['17,117', '17,136', '17,138', '17,140', '17,141']]);
});

test('PSPACE plan: the tiny instance (1422 x 1422) plays both intended lines from the first move to mate, with the defender\'s clock one move short', () => {
  // the QBF is true: White sets x0 and wins whatever Black does (win); had White set x0 = 0,
  // Black would win (lose). Each with the defender taking back on the altar, and without
  const was = useEngine('fast');
  try {
    const errs = checkLine(frames(buildInstance()));
    assert.deepEqual([...errs], []);
    const tally = errs.info.map(l => l.replace(/ \(\d+ s\)$/, ''));
    assert.deepEqual(tally, [
      "win, taking back on the altar: c0 ∧ d0 ∧ ¬K'; White mates on move 21 (the attack 19 moves), the clock 16 of 17 moves, 2 captures on the altar",
      "win, only running the clock: c0 ∧ d0 ∧ ¬K'; White mates on move 19 (the attack 17 moves), the clock 16 of 17 moves, 0 captures on the altar",
      'lose, taking back on the altar: z ∧ ¬a0 ∧ d0; Black mates on move 20 (the attack 19 moves), the clock 16 of 17 moves, 2 captures on the altar',
      'lose, only running the clock: z ∧ ¬a0 ∧ d0; Black mates on move 18 (the attack 17 moves), the clock 16 of 17 moves, 0 captures on the altar',
    ]);
  } finally {
    useEngine(was);
  }
});

test('PSPACE plan: the whole game as races — the winner\'s explicit strategy, without the cut, and with terms of four literals', () => {
  // gamerace.mjs `strategy` against every move of the other side's (docs/PSPACE-PLAN.md, item 9),
  // and the argument's count at each of the other side's turns (`--audit`). Without the cut each
  // search is exhaustive: 1 to 1.6 M positions, 10 to 16 s each
  const beats = (spec, qbf, cut, opts = {}) => {
    const winner = qbfValue(qbf) ? 'w' : 'b', G = raceGame(spec, { t: 2, c: 1, winner, audit: true, ...opts });
    const won = G.beats(G.start(), winner === 'w' ? 0 : 1, cut), { checked, failed } = G.stats().audited;
    return won && checked > 0 && failed === 0;
  };
  assert.ok(beats(TINY, QBF.tiny, false));
  for (const { name, qbf } of smallQBFs()) assert.ok(beats(specOf(qbf), qbf, false), name);
  // a clause of three literals: terms of four, two constants a side (720 K positions with the cut)
  assert.ok(beats(specOf(QBF.four), QBF.four, true));
  assert.ok(beats(specOf(QBF.four), QBF.four, true, { t: 4, c: 5 }));
  // the false QBF on which a strategy that switched terms lost: White's push turned one of Black's
  // literals false, Black switched to a term just as fast with two queens at home that White could
  // shut in, and White shut one in with a queen of its own attack. Keeping to the target wins
  // (1 M positions with the cut)
  const lit = (y, i, pos) => ({ y, i, pos });
  const q83 = { n: 2, phi: [[lit(false, 1, false), lit(false, 0, true)], [lit(true, 1, true)], [lit(true, 1, false), lit(false, 1, true), lit(false, 0, false)], [lit(false, 0, false), lit(false, 1, false)]] };
  assert.equal(qbfValue(q83), false);
  assert.ok(beats(specOf(q83), q83, true));
});

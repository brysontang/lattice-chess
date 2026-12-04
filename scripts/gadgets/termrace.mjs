/**
 * The race of one attack (docs/PSPACE-PLAN.md, "Blocking"): an abstract model of an attacking
 * term against the defender's clock, searched exhaustively. It checks the timing rules the board
 * is built to, with the moves that only the board's geometry offers: blocking, clocks, and flips
 * answered by the detour.
 *
 *   node scripts/gadgets/termrace.mjs          # the tiny instance's terms, and the blocking cases
 *
 * Each literal of the term sits in its own controller, which holds one queen of each side. The
 * attacker's queen carries the literal. It leaves home by an exit and needs t moves to its
 * island, counting that first move, or t + 1 if the literal is false when it leaves (the detour,
 * `checkEntry`'s "others"). A literal of the attacker's own variable ('same') rides the queen of
 * the controller's own colour, whose only exit is the square its flip pawn uncovers, so that
 * queen cannot leave while the variable is unset. Once all have arrived the attack needs
 * (k − l)t + c more moves (delay line, altar, coup de grace), so a true term of l literals mates in
 * kt + c moves: c = 3 for Fraenkel and Lichtenstein, 5 on our board (the last capture on A, the
 * altar's two delay pieces, the turn's corner, the junction; clausemate.mjs).
 *
 * Both queens of a controller guard its clock square E. Once one has left home, the other may step
 * onto E and run its side's clock, which mates in kt + c moves counting that step. In a set
 * controller whichever queen first stands on its exit shuts the other in: a defender's queen
 * that gets there before the attacker's has left kills the literal, and releases the attacker's
 * queen onto E. Either side may push its own unset flip pawns (`pushable`), which sets the
 * variable: its literals change value, and its controller can now be blocked.
 *
 * The attacker moves first. Captures at the altar cost both sides one move each, so they are left
 * out (Fraenkel and Lichtenstein, §3).
 */
import { pathToFileURL } from 'node:url';

/**
 * Whether the attacker wins the race with best play on both sides. `lits` lists the term's
 * literals: { pos: positive literal?, set: is its variable set at the start?, kind: 'guarded'
 * (both exits) or 'same' (only the set exit), owner: 'att' or 'def' (who may push its pawn),
 * pushable }. Returns { win, first } with the attacker's first winning move, if any. With `first`,
 * the attacker must open with that move (such as 'launch 1'). `passes` = [a, d] lets the attacker
 * pass up to a times and the defender up to d times (waiting moves elsewhere on the board).
 * `waits` = [a, d] lets a side's clock queen, once on E, wait up to a (or d) times: it goes back
 * along its leg, or into the gap of a controller's clock (docs/PSPACE-PLAN.md, "Clocks"). With
 * `pushes`, its first wait also gives the other side one pass (its pawn push into the gap).
 */
export function attackWins({ t, k = 3, c = 3, lits, clock = k * t + c, first, passes = [0, 0], waits = [0, 0], pushes = true }) {
  const n = lits.length, tail = (k - n) * t + c;
  const memo = new Map();
  const truth = (i, set) => (set[i] === '1') === lits[i].pos;
  const put = (s, i, c) => s.slice(0, i) + c + s.slice(i + 1);
  // q[i]: the attacker's queen: H home, S shut in, L left by its exit, E on E running the clock
  // d[i]: the defender's queen: H home, E on E running the clock, X on its exit (blocking)
  // W: route moves still to make by queens that have left; T: moves after they have all arrived;
  // Ra, Rd: moves left on the attacker's and the defender's clock (-1 before it starts)
  // Pa, Pd: passes left; Wa, Wd: waits left for a clock queen on E
  function moves(att, q, d, set, W, T, Ra, Rd, Pa, Pd, Wa, Wd) {
    const out = [];
    if (att ? Pa > 0 : Pd > 0) out.push(['pass', att ? { Pa: Pa - 1 } : { Pd: Pd - 1 }]);
    if (att && Wa > 0 && q.includes('E')) out.push(['wait', { Wa: Wa - 1, ...(pushes && Wa === waits[0] ? { Pd: Pd + 1 } : {}) }]);
    if (!att && Wd > 0 && d.includes('E')) out.push(['wait', { Wd: Wd - 1, ...(pushes && Wd === waits[1] ? { Pa: Pa + 1 } : {}) }]);
    for (let i = 0; i < n; i++) {
      const L = lits[i];
      if (att) {
        if (q[i] === 'H' && (L.kind === 'guarded' || set[i] === '1'))
          out.push([`launch ${i}`, { q: put(q, i, 'L'), W: W + (truth(i, set) ? t : t + 1) - 1 }]);
        if ((q[i] === 'H' || q[i] === 'S') && d[i] !== 'H' && Ra < 0)
          out.push([`clock ${i}`, { q: put(q, i, 'E'), Ra: clock - 1 }]);
      } else {
        if (q[i] === 'L' && d[i] === 'H' && Rd < 0) out.push([`clock ${i}`, { d: put(d, i, 'E'), Rd: clock - 1 }]);
        if (set[i] === '1' && q[i] === 'H' && d[i] === 'H') out.push([`block ${i}`, { q: put(q, i, 'S'), d: put(d, i, 'X') }]);
      }
      if (L.owner === (att ? 'att' : 'def') && L.pushable && set[i] === '0') out.push([`push ${i}`, { set: put(set, i, '1') }]);
    }
    if (att) {
      if (W > 0) out.push(['route', { W: W - 1 }]);
      if (W === 0 && T > 0 && [...q].every(c => c === 'L')) out.push(['tail', { T: T - 1 }]);
      if (Ra > 0) out.push(['tick', { Ra: Ra - 1 }]);
    } else if (Rd > 0) out.push(['tick', { Rd: Rd - 1 }]);
    return out;
  }
  function solve(att, q, d, set, W, T, Ra, Rd, Pa, Pd, Wa, Wd, root = false) {
    const id = `${+att}${q}${d}${set},${W},${T},${Ra},${Rd},${Pa},${Pd},${Wa},${Wd}`;
    if (!root && memo.has(id)) return memo.get(id);
    let res = null;
    const ms = moves(att, q, d, set, W, T, Ra, Rd, Pa, Pd, Wa, Wd).filter(([name]) => !root || first === undefined || name === first);
    if (!ms.length) res = att ? { win: false } : solve(true, q, d, set, W, T, Ra, Rd, Pa, Pd, Wa, Wd); // the defender waits
    for (const [name, c] of ms) {
      const s = { q, d, set, W, T, Ra, Rd, Pa, Pd, Wa, Wd, ...c };
      let win;
      if (att && (s.Ra === 0 || (s.T === 0 && s.W === 0 && [...s.q].every(x => x === 'L')))) win = true;
      else if (!att && s.Rd === 0) win = false;
      else win = solve(!att, s.q, s.d, s.set, s.W, s.T, s.Ra, s.Rd, s.Pa, s.Pd, s.Wa, s.Wd).win;
      if (att && win) { res = { win: true, first: name }; break; }
      if (!att && !win) { res = { win: false, first: name }; break; }
    }
    if (!res) res = { win: !att };
    if (!root) memo.set(id, res);
    return res;
  }
  const set0 = lits.map(l => (l.set ? '1' : '0')).join('');
  return solve(true, 'H'.repeat(n), 'H'.repeat(n), set0, 0, tail, -1, -1, passes[0], passes[1], waits[0], waits[1], true);
}

/**
 * The literal of variable `v` in an attack by `attacker` ('w' or 'b'): White's are a_i, b_i, z and
 * its unset constants K, K2; Black's c_i, d_i, K′ and K2′. A constant's pawn never pushes.
 */
export function lit(v, pos, set, attacker) {
  const constant = v.startsWith('K'), white = /^[abz]/.test(v) || (constant && !v.endsWith("'"));
  const own = white === (attacker === 'w');
  return { v, pos, set, kind: own ? 'same' : 'guarded', owner: own ? 'att' : 'def', pushable: !constant };
}

/** Each case: an attacking term in a position that makes it true or false, and who should win. */
export function cases() {
  const W = (spec, vals) => spec.map(([v, pos]) => lit(v, pos, vals[v], 'b'));
  const B = (spec, vals) => spec.map(([v, pos]) => lit(v, pos, vals[v], 'w'));
  return [
    // W-LOSE, Black attacks after White's move made the term true
    ['W-LOSE a0 ∧ b0 ∧ ¬K', W([['a0', true], ['b0', true], ['K', false]], { a0: 1, b0: 1, K: 0 }), true],
    ['W-LOSE c0 ∧ ¬a0 ∧ ¬b0', W([['c0', true], ['a0', false], ['b0', false]], { c0: 1, a0: 0, b0: 0 }), true],
    ['W-LOSE d0 ∧ ¬a0 ∧ ¬b0', W([['d0', true], ['a0', false], ['b0', false]], { d0: 1, a0: 0, b0: 0 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ ¬b0', W([['z', true], ['a0', false], ['b0', false]], { z: 1, a0: 0, b0: 0 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ d0', W([['z', true], ['a0', false], ['d0', true]], { z: 1, a0: 0, d0: 1 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ c0', W([['z', true], ['a0', false], ['c0', true]], { z: 1, a0: 0, c0: 1 }), true],
    // B-LOSE, White attacks after Black's move made the term true
    ["B-LOSE c0 ∧ d0 ∧ ¬K'", B([['c0', true], ['d0', true], ["K'", false]], { c0: 1, d0: 1, "K'": 0 }), true],
    ['B-LOSE z ∧ ¬c0 ∧ ¬d0', B([['z', true], ['c0', false], ['d0', false]], { z: 1, c0: 0, d0: 0 }), true],
    // the same terms false: one literal fails
    ['W-LOSE z ∧ ¬a0 ∧ d0, d0 unset', W([['z', true], ['a0', false], ['d0', true]], { z: 1, a0: 0, d0: 0 }), false],
    ['W-LOSE z ∧ ¬a0 ∧ d0, a0 set', W([['z', true], ['a0', false], ['d0', true]], { z: 1, a0: 1, d0: 1 }), false],
    ['W-LOSE a0 ∧ b0 ∧ ¬K, b0 unset', W([['a0', true], ['b0', true], ['K', false]], { a0: 1, b0: 0, K: 0 }), false],
    ['B-LOSE z ∧ ¬c0 ∧ ¬d0, c0 set', B([['z', true], ['c0', false], ['d0', false]], { z: 1, c0: 1, d0: 0 }), false],
    // three set-state queens: the old clause term and the old constant
    ['W-LOSE z ∧ b0 ∧ d0 (old)', W([['z', true], ['b0', true], ['d0', true]], { z: 1, b0: 1, d0: 1 }), false],
    ['W-LOSE a0 ∧ b0 ∧ K (old)', W([['a0', true], ['b0', true], ['K', true]], { a0: 1, b0: 1, K: 1 }), false],
  ];
}

/**
 * Terms of four literals, for clauses of three (after the copy rewrite each clause has at most one
 * of Black's literals): every term padded to four with unset constants, a second one (K2, K2′)
 * for the terms of two. Each case as in `cases`.
 */
export function cases4() {
  const W = (spec, vals) => spec.map(([v, pos]) => lit(v, pos, vals[v], 'b'));
  const B = (spec, vals) => spec.map(([v, pos]) => lit(v, pos, vals[v], 'w'));
  return [
    ['W-LOSE a0 ∧ b0 ∧ ¬K ∧ ¬K2', W([['a0', true], ['b0', true], ['K', false], ['K2', false]], { a0: 1, b0: 1, K: 0, K2: 0 }), true],
    ['W-LOSE c0 ∧ ¬a0 ∧ ¬b0 ∧ ¬K', W([['c0', true], ['a0', false], ['b0', false], ['K', false]], { c0: 1, a0: 0, b0: 0, K: 0 }), true],
    ['W-LOSE a1 ∧ ¬a0 ∧ ¬b0 ∧ ¬K', W([['a1', true], ['a0', false], ['b0', false], ['K', false]], { a1: 1, a0: 0, b0: 0, K: 0 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ ¬b1 ∧ ¬a2', W([['z', true], ['a0', false], ['b1', false], ['a2', false]], { z: 1, a0: 0, b1: 0, a2: 0 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ ¬a1 ∧ d0', W([['z', true], ['a0', false], ['a1', false], ['d0', true]], { z: 1, a0: 0, a1: 0, d0: 1 }), true],
    ['W-LOSE z ∧ ¬a0 ∧ d0 ∧ ¬K', W([['z', true], ['a0', false], ['d0', true], ['K', false]], { z: 1, a0: 0, d0: 1, K: 0 }), true],
    ["B-LOSE c0 ∧ d0 ∧ ¬K' ∧ ¬K2'", B([['c0', true], ['d0', true], ["K'", false], ["K2'", false]], { c0: 1, d0: 1, "K'": 0, "K2'": 0 }), true],
    ["B-LOSE c1 ∧ ¬c0 ∧ ¬d0 ∧ ¬K'", B([['c1', true], ['c0', false], ['d0', false], ["K'", false]], { c1: 1, c0: 0, d0: 0, "K'": 0 }), true],
    ["B-LOSE a1 ∧ ¬c0 ∧ ¬d0 ∧ ¬K'", B([['a1', true], ['c0', false], ['d0', false], ["K'", false]], { a1: 1, c0: 0, d0: 0, "K'": 0 }), true],
    // the same terms false: one literal fails
    ['W-LOSE z ∧ ¬a0 ∧ ¬b1 ∧ ¬a2, b1 set', W([['z', true], ['a0', false], ['b1', false], ['a2', false]], { z: 1, a0: 0, b1: 1, a2: 0 }), false],
    ['W-LOSE z ∧ ¬a0 ∧ ¬a1 ∧ d0, d0 unset', W([['z', true], ['a0', false], ['a1', false], ['d0', true]], { z: 1, a0: 0, a1: 0, d0: 0 }), false],
    ['W-LOSE a0 ∧ b0 ∧ ¬K ∧ ¬K2, b0 unset', W([['a0', true], ['b0', true], ['K', false], ['K2', false]], { a0: 1, b0: 0, K: 0, K2: 0 }), false],
    ["B-LOSE a1 ∧ ¬c0 ∧ ¬d0 ∧ ¬K', c0 set", B([['a1', true], ['c0', false], ['d0', false], ["K'", false]], { a1: 1, c0: 1, d0: 0, "K'": 0 }), false],
    // three set-state queens: a clause with two of Black's literals, as before the copy rewrite
    ['W-LOSE z ∧ ¬a0 ∧ c0 ∧ d1 (no copy)', W([['z', true], ['a0', false], ['c0', true], ['d1', true]], { z: 1, a0: 0, c0: 1, d1: 1 }), false],
  ];
}

/** Runs every case (`cases`, or `cases4` with k = 4) for each t in `ts`; returns the failures. */
export function checkTermRace(ts = [2, 3, 4, 8], { k = 3, c = 3, passes = [0, 0], waits = [0, 0], pushes = true } = {}) {
  const errs = [], rows = [];
  for (const [name, lits, want] of k === 4 ? cases4() : cases()) {
    for (const t of ts) {
      const r = attackWins({ t, k, c, lits, passes, waits, pushes });
      if (r.win !== want) errs.push(`${name}, t = ${t}: the ${r.win ? 'attacker' : 'defender'} wins`);
      if (t === ts[ts.length - 1]) rows.push(`${name.padEnd(34)} ${r.win ? 'attacker' : 'defender'} wins${r.first ? ` (${r.win ? 'attacker' : 'defender'} starts: ${r.first})` : ''}`);
    }
  }
  errs.rows = rows;
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const errs = checkTermRace();
  console.log(errs.rows.join('\n'));
  console.log(errs.length ? `FAIL\n  ${errs.join('\n  ')}` : 'OK   every true term wins for the attacker, every false or three-set term for the defender');
  // clock queens that wait (back along the leg, or into a controller's gap) change nothing
  const waits = checkTermRace([2, 3, 4], { waits: [3, 3] });
  console.log(waits.length ? `FAIL (waits)\n  ${waits.join('\n  ')}` : 'OK   the same when each clock queen may wait three times, its first wait giving a pawn push');
  // our board's attack ends in 5 moves, not 3 (clausemate.mjs): clocks of kt + 5 moves
  const five = checkTermRace([2, 3, 4], { c: 5, waits: [3, 3] });
  console.log(five.length ? `FAIL (c = 5)\n  ${five.join('\n  ')}` : 'OK   the same with 5 moves after the queens arrive and clocks of kt + 5');
  // terms of four literals, for clauses of three, padded with unset constants
  const four = checkTermRace([2, 3, 4], { k: 4, c: 5, waits: [3, 3] });
  console.log(four.rows.join('\n'));
  console.log(four.length ? `FAIL (k = 4)\n  ${four.join('\n  ')}` : 'OK   terms of four literals the same, the short ones padded with unset constants');
  if (errs.length || waits.length || five.length || four.length) process.exitCode = 1;
}

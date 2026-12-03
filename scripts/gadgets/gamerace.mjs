/**
 * The whole game as races (docs/PSPACE-PLAN.md, "The whole game as races"): every controller's flip
 * pawn and both its queens, both sides' attacks and both sides' clocks, searched exhaustively for
 * small QBFs. `termrace.mjs` races one attacking term against one clock. Here either side may at
 * any time push one of its pawns, send out any of its queens by any exit, block, start a clock,
 * take a queen it can take, or wait, so the search covers every way to deviate that the gadgets
 * leave open. What the gadgets close (a queen off its corridor is lost at once, a chaser never
 * catches a runner, the altar's captures cost both sides a move) their own checks cover.
 *
 *   node scripts/gadgets/gamerace.mjs            # tiny, a false variant, and more small QBFs
 *
 * The moves, from the controllers' checks (controller.mjs, entry.mjs, backlash.mjs):
 * - push: a side sets one of its own unset variables (a constant's pawn never pushes);
 * - launch: a queen leaves home by an exit. The side's own variable's queen (C) leaves only by p0,
 *   once set, carrying the variable positively. The other side's variable's queen (Q) leaves by eF
 *   while unset (carrying ¬v) and by eT once set (carrying v), or once set by eT and the detour to
 *   ¬v, one move slower. It may also stop on the exit the flip pawn guards (eT while unset, eF once
 *   set), where the pawn can take it; if the pawn does not, it runs on at full speed;
 * - in a set controller the queen that first stands on its exit (eT, p0), or on the stop after it,
 *   shuts the other in: that one can then only step onto E (see "Blocking");
 * - a queen's route takes t moves to its clause island, counting the exit (t + 1 by the detour);
 *   its last move picks the clause. With every literal of a term on its clause's islands, c more
 *   moves mate (altar, delay pieces, corner, junction);
 * - a clock: once one queen of a controller has left home, the other may step onto E and run its
 *   side's clock there, which mates in kt + c moves counting that step. A queen that steps onto E
 *   while the other is still at home can be taken there by it, which then runs its own clock;
 * - waits: once any queen has left home, a side may pass (a clock queen into a gap, a pawn into
 *   an emptied home), and a queen on its route may step back a stop, each a limited number of times.
 */
import { pathToFileURL } from 'node:url';
import { specOf, QBF, TINY } from './instance.mjs';

const W = 0, B = 1;

/**
 * The race game of a spec (`specOf`'s, or TINY), with routes of t moves and c moves after the
 * queens arrive. With `winner` ('w' or 'b'), that side gets fewer moves than the board gives it
 * and the other side more, so that a win for it here is a win in the exact game too:
 * - the winner never waits or steps back, never stops on a guarded exit, never sends out a queen
 *   that carries nothing and blocks nothing, and picks its clause as its queen arrives;
 * - the loser may wait and step back as often as it likes once a queen has left home, and its
 *   queens on their clause islands count for every clause of their literal.
 * Without `winner`, each side has `back` steps back and `passes` passes ([White's, Black's]).
 */
export function raceGame(spec, { t = 2, c = 5, winner = null, back = [1, 1], passes = [1, 1], maxStates = 6e7 } = {}) {
  if (t < 2) throw new Error('routes take at least two moves (the exit and the island)');
  const k = spec.k ?? 3, L = k * t + c;
  const win0 = winner === 'w' ? W : winner === 'b' ? B : -1;
  if (win0 >= 0) { back = [0, 0]; passes = [0, 0]; back[1 - win0] = passes[1 - win0] = Infinity; }
  // the loser's queens on their clause islands count for every clause of their literal
  const lazy = (s) => s === 1 - win0;
  const C = spec.controllers, n = C.length;
  const owner = C.map(x => (x.white ? W : B));
  const pushable = C.map(x => !x.constant);
  const clockOK = C.map(x => [!!x.w.clock, !!x.b.clock]);
  const index = new Map(C.map((x, i) => [x.name, i]));
  const lit = (l) => (l[0] === '¬' ? [index.get(l.slice(1)), 0] : [index.get(l), 1]);
  // White attacks B-LOSE (the w-frame's terms), Black W-LOSE (the b-frame's)
  const terms = [spec.terms.w.map(t => t.map(lit)), spec.terms.b.map(t => t.map(lit))];
  const termsOf = [W, B].map(s => C.map((_, i) => [0, 1].map(sign => terms[s].flatMap((tm, j) => (tm.some(([v, g]) => v === i && g === sign) ? [j] : [])))));

  // a queen: 'H' home, 'D' taken, 'E' running its side's clock, or on its route:
  // { x: exit 'T' | 'F' | 'P' (p0), g: sign carried, p: moves made, n: moves needed, j: clause or -1 }
  const route = (x, g, p, need, j = -1) => ({ x, g, p, n: need, j });
  const tok = (q) => (typeof q === 'string' ? q : `${q.x}${q.g}${q.p}${q.n}${q.j === -1 ? '' : `@${q.j}`}`);
  const keyOf = (S) => `${S.turn}${S.f.join('')}|${S.q.map(([a, b]) => `${tok(a)},${tok(b)}`).join(';')}|${S.R}|${S.tl}|${S.bk}|${S.ps}`;
  const clone = (S) => ({ turn: S.turn, f: [...S.f], q: S.q.map(([a, b]) => [a, b]), R: [...S.R], tl: [...S.tl], bk: [...S.bk], ps: [...S.ps] });

  // the queen of side s in controller i is shut in when the other stands on its set exit or the
  // stop after it (by the detour, on the exit only), in a set controller
  const shut = (S, i, s) => {
    const o = S.q[i][1 - s];
    if (S.f[i] === 0 || typeof o === 'string') return false;
    return (o.x === 'P' || (o.x === 'T' && o.g === 1)) ? o.p <= 2 : o.x === 'T' && o.p === 1;
  };
  // a Q on an exit the flip pawn guards: eT while unset, eF once set (the pawn on p1)
  const exposed = (S, i) => {
    const q = S.q[i][1 - owner[i]];
    return typeof q !== 'string' && q.p === 1 && ((q.x === 'T' && S.f[i] === 0) || (q.x === 'F' && S.f[i] === 1));
  };
  const out = (S) => S.q.some(([a, b]) => a !== 'H' || b !== 'H');
  const complete = (S, s) => terms[s].some((tm, j) => tm.every(([v, g]) => { const q = S.q[v][s]; return typeof q !== 'string' && q.p === q.n && (q.j === j || q.j === -2) && q.g === g; }));

  // a literal is true while its variable stands so (a pawn that has taken a queen counts as set)
  const truth = (S, v, g) => (g === 1) === (S.f[v] >= 1);
  // a term is live for s while each literal is carried by s's queen out on its route with that
  // sign, or is true with s's queen still at home and free to leave
  const carried = (S, v, g, s) => { const q = S.q[v][s]; return typeof q !== 'string' && q.g === g; };
  const live = (S, s) => terms[s].map(tm => tm.every(([v, g]) => carried(S, v, g, s) || (S.q[v][s] === 'H' && truth(S, v, g) && !shut(S, v, s))));

  // every move of the side to move, best first by the strategies the board is built for: a side
  // with a live term attacks it (its set-state queens first, "Blocking"), a side without one
  // starts its clock, takes what it can and sets its variables
  function moves(S) {
    const s = S.turn, o = 1 - s, res = [];
    const add = (pri, name, f) => { const N = clone(S); N.turn = o; f(N); res.push([name, N, pri]); };
    const lv = live(S, s), attacking = lv.some(Boolean);
    const inLive = (v, g) => terms[s].some((tm, j) => lv[j] && tm.some(([u, h]) => u === v && h === g));
    if (S.R[s] > 0) add(0, 'tick', N => { N.R[s]--; });
    if (S.tl[s] > 0 && complete(S, s)) add(0, 'altar', N => { N.tl[s]--; });
    for (let i = 0; i < n; i++) {
      const q = S.q[i][s], nm = C[i].name;
      if (typeof q !== 'string' && q.p < q.n) {
        const pri = inLive(i, q.g) ? 1 : 7;
        if (q.p + 1 < q.n) add(pri, `${nm} on`, N => { N.q[i][s] = { ...q, p: q.p + 1 }; });
        else if (lazy(s)) { if (termsOf[s][i][q.g].length) add(pri, `${nm} in`, N => { N.q[i][s] = { ...q, p: q.n, j: -2 }; }); }
        else for (const j of termsOf[s][i][q.g]) add(lv[j] ? 1 : 7, `${nm} to ${terms[s][j].map(([v, g]) => `${g ? '' : '¬'}${C[v].name}`).join(' ')}`, N => { N.q[i][s] = { ...q, p: q.n, j }; });
      }
      // the flip pawn takes a Q on the exit it guards
      if (owner[i] === s && exposed(S, i)) add(2, `p×Q ${nm}`, N => { N.q[i][o] = 'D'; if (S.f[i] === 0) N.f[i] = 2; });
      // a queen on E before it has moved on, with the other at home: that one takes it
      if (S.q[i][o] === 'E' && S.R[o] === L - 1 && q === 'H') add(2, `Q×E ${nm}`, N => { N.q[i][o] = 'D'; N.R[o] = -1; N.q[i][s] = 'E'; if (N.R[s] < 0) N.R[s] = L - 1; });
      // a clock: at once for a side without a live term, early (the other queen at home) last
      if (q === 'H' && S.R[s] < 0 && clockOK[i][s] && S.q[i][o] !== 'E') add(S.q[i][o] === 'H' ? 8 : attacking ? 5 : 1, `clock ${nm}`, N => { N.q[i][s] = 'E'; N.R[s] = L - 1; });
      if (q === 'H' && !shut(S, i, s)) {
        // a queen that carries nothing and shuts nothing in only opens E to the other side: the
        // winner never sends it, and the loser does better to wait while it may
        const blocks = (x) => S.f[i] >= 1 && (x === 'P' || x === 'T') && S.q[i][o] === 'H';
        const useless = (x, g) => !termsOf[s][i][g].length && !blocks(x);
        const skip = (x, g, guarded) => (s === win0 && (guarded || useless(x, g))) || (s === 1 - win0 && useless(x, g) && out(S));
        const f = S.f[i], go = (x, g, need, name, pri) => { if (!skip(x, g, name.endsWith('(guarded)'))) add(pri, name, N => { N.q[i][s] = route(x, g, 1, need); }); };
        if (owner[i] === s) { if (f >= 1) go('P', 1, t, `${nm} out`, inLive(i, 1) ? 3 : 8); }
        else if (f === 0) {
          go('F', 0, t, `¬${nm} out`, inLive(i, 0) ? 4 : 8);
          go('T', 1, t, `${nm} out (guarded)`, 8);
        } else if (f === 1) {
          go('T', 1, t, `${nm} out`, inLive(i, 1) ? 3 : 8);
          go('T', 0, t + 1, `¬${nm} out (detour)`, 7);
          go('F', 0, t, `¬${nm} out (guarded)`, 8);
        }
      }
      if (owner[i] === s && pushable[i] && S.f[i] === 0) add(6, `set ${nm}`, N => { N.f[i] = 1; });
      if (S.bk[s] > 0 && typeof q !== 'string' && q.p < q.n) add(9, `${nm} back`, N => { N.bk[s]--; N.q[i][s] = q.p === 1 ? 'H' : { ...q, p: q.p - 1 }; });
    }
    if (S.ps[s] > 0 && out(S)) add(9, 'wait', N => { N.ps[s]--; });
    return res.sort((a, b) => a[2] - b[2]);
  }

  // positions searched, in shards (a Map holds at most 2^24 entries)
  const shards = Array.from({ length: 64 }, () => new Map());
  const shard = (id) => { let h = 0; for (let i = 0; i < id.length; i++) h = (h * 31 + id.charCodeAt(i)) | 0; return shards[h & 63]; };
  const memo = { get: (id) => shard(id).get(id), set: (id, v) => shard(id).set(id, v), get size() { return shards.reduce((a, m) => a + m.size, 0); } };
  // a side left without a move here is scored as losing: for the winner that only makes its win
  // harder, and the loser always has one (a wait once anything has left home, and with everything
  // at home a queen to send out), so `stuck` counts the winner's alone
  let states = 0;
  const stuck = [0, 0];
  // whether the side to move wins
  function wins(S) {
    const id = keyOf(S);
    const m = memo.get(id);
    if (m !== undefined) return m;
    if (++states > maxStates) throw new Error(`more than ${maxStates} positions`);
    const s = S.turn;
    let w = false;
    const ms = moves(S);
    if (!ms.length) stuck[s]++;
    for (const [, N] of ms) {
      if (N.R[s] === 0 || N.tl[s] === 0 || !wins(N)) { w = true; break; }
    }
    memo.set(id, w);
    return w;
  }
  // the position after `sets` (the variables set in turn, White first), with that side to move
  const start = (sets = []) => {
    const S = { turn: W, f: C.map(() => 0), q: C.map(() => ['H', 'H']), R: [-1, -1], tl: [c, c], bk: [...back], ps: [...passes] };
    for (const v of sets) {
      const i = index.get(v);
      if (i === undefined || owner[i] !== S.turn || !pushable[i] || S.f[i]) throw new Error(`${S.turn === W ? 'White' : 'Black'} cannot set ${v}`);
      S.f[i] = 1;
      S.turn = 1 - S.turn;
    }
    return S;
  };
  // the principal line from S: the winner's first winning move, any move of the loser's
  const line = (S) => {
    const out = [];
    while (out.length < 200) {
      const mine = wins(S), s = S.turn, ms = moves(S);
      const pick = mine ? ms.find(([, N]) => N.R[s] === 0 || N.tl[s] === 0 || !wins(N)) : ms[0];
      if (!pick) break;
      out.push(`${s === W ? 'W' : 'B'} ${pick[0]}`);
      if (pick[1].R[s] === 0 || pick[1].tl[s] === 0) { out.push('mate'); break; }
      S = pick[1];
    }
    return out;
  };
  return { wins, start, line, moves, L, stats: () => ({ states, stuck: [...stuck], size: memo.size }) };
}

/** The value of ∃x₀ ∀y₀ ∃x₁ … φ by brute force: { n, phi } as in instance.mjs's QBF. */
export function qbfValue({ n, phi }) {
  const val = (xs, ys) => phi.every(cl => cl.some(l => (l.y ? ys : xs)[l.i] === l.pos));
  const go = (i, xs, ys) => (i === n ? val(xs, ys) : [false, true].some(x => [false, true].every(y => go(i + 1, [...xs, x], [...ys, y]))));
  return go(0, [], []);
}

/** Every QBF ∃x₀ ∀y₀ φ whose clauses are among those of one literal of each (15 of them). */
export function smallQBFs() {
  const cl = [[true, true], [true, false], [false, true], [false, false]].map(([a, b]) => [{ y: false, i: 0, pos: a }, { y: true, i: 0, pos: b }]);
  const show = (c) => `(${c.map(l => `${l.pos ? '' : '¬'}${l.y ? 'y' : 'x'}`).join(' ∨ ')})`;
  const out = [];
  for (let m = 1; m < 16; m++) {
    const phi = cl.filter((_, i) => m & (1 << i));
    out.push({ name: phi.map(show).join(' ∧ '), qbf: { n: 1, phi } });
  }
  return out;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const args = Object.fromEntries(process.argv.slice(2).map(a => { const [k, v] = a.replace(/^--/, '').split('='); return [k, v ?? true]; }));
  const t = +(args.t ?? 2), c = +(args.c ?? 1), pair = (v) => (v ?? '1,1').split(',').map(Number);
  const back = pair(args.back), passes = pair(args.passes);
  const run = (name, spec, winner, from) => {
    const t0 = Date.now();
    const G = raceGame(spec, { t, c, back, passes, winner, maxStates: +(args.max ?? 6e7) });
    const S = G.start(from ? from.split(',') : []);
    const w = G.wins(S), { states, stuck } = G.stats();
    const who = (S.turn === 0) === w ? 'w' : 'b';
    const st = stuck[0] + stuck[1] ? `, ${stuck[0] ? `White ${stuck[0]}` : ''}${stuck[0] && stuck[1] ? ' and ' : ''}${stuck[1] ? `Black ${stuck[1]}` : ''} left without a move` : '';
    console.log(`${name}${from ? ` after ${from}` : ''}: ${who === 'w' ? 'White' : 'Black'} wins${winner ? ` (${winner === 'w' ? 'White' : 'Black'} held to its strategy)` : ''}, ${states} positions${st}, ${((Date.now() - t0) / 1000).toFixed(1)} s`);
    if (winner && stuck[winner === 'w' ? 1 : 0]) throw new Error('the loser was left without a move');
    if (args.line) console.log(`  ${G.line(S).join(', ')}`);
    return who;
  };
  if (args.all) {
    // each small QBF, its expected winner held to its strategy against everything the other may do
    let bad = 0;
    for (const { name, qbf } of smallQBFs().slice(+(args.skip ?? 0))) {
      const want = qbfValue(qbf) ? 'w' : 'b';
      if (run(`∃x₀ ∀y₀ ${name}`, specOf(qbf), want) !== want) bad++;
    }
    console.log(bad ? `FAIL  ${bad} QBFs` : 'OK   every small QBF: its winner wins the race game');
    if (bad) process.exitCode = 1;
  } else {
    const spec = args.qbf && args.qbf !== 'tiny' ? specOf(QBF[args.qbf]) : TINY;
    run(args.qbf ?? 'tiny', spec, args.winner ?? null, args.from);
  }
}

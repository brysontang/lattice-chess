/**
 * The whole game as races (docs/PSPACE-PLAN.md, "The whole game as races"): every controller's flip
 * pawn and both its queens, both sides' attacks and both sides' clocks, searched exhaustively for
 * small QBFs. `termrace.mjs` races one attacking term against one clock. Here either side may at
 * any time push one of its pawns, send out any of its queens by any exit, block, start a clock,
 * take a queen it can take, or wait, so the search covers every way to deviate that the gadgets
 * leave open. What the gadgets close (a queen off its corridor is lost at once, a chaser never
 * catches a runner, the altar's captures cost both sides a move) their own checks cover.
 *
 *   node scripts/gadgets/gamerace.mjs                    # the tiny instance (--qbf=two, four)
 *   node scripts/gadgets/gamerace.mjs --all              # every QBF with one variable a side
 *   node scripts/gadgets/gamerace.mjs --all --strategy   # the winner held to `strategy` alone
 *   node scripts/gadgets/gamerace.mjs --random=100 --strategy [--rounds=2 --seed=1 --nocut]
 *   (--audit also checks item 9's invariant at each of the other side's turns)
 *   (--foreign lets the loser's queens change corridors on their clause islands, as below)
 *   (--t=, --c= set the route's and the altar's moves; --from=a0,c0 starts after those pushes)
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
 *   an emptied home), and a queen on its route may step back a stop, each a limited number of times;
 * - with --foreign, crossing over: a queen of the loser's on her clause island may change corridors,
 *   one move, and then fill any one literal of any term. On the board she steps across beside a
 *   through-crossing (one move more than arriving at an island), or goes on up the clause file to
 *   another island and along that literal's diagonal (two). The race ties each literal to its own
 *   queen, so without this move it would give the loser less than the board does.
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
 *   queens on their clause islands count for every clause of their literal (and with `foreign`
 *   may cross over, as above).
 * Without `winner`, each side has `back` steps back and `passes` passes ([White's, Black's]).
 */
export function raceGame(spec, { t = 2, c = 5, winner = null, back = [1, 1], passes = [1, 1], maxStates = 6e7, audit = false, foreign = false } = {}) {
  if (t < 2) throw new Error('routes take at least two moves (the exit and the island)');
  const k = spec.k ?? 3, L = k * t + c;
  const win0 = winner === 'w' ? W : winner === 'b' ? B : -1;
  if (win0 >= 0) { back = [0, 0]; passes = [0, 0]; back[1 - win0] = passes[1 - win0] = Infinity; }
  // the loser's queens on their clause islands count for every clause of their literal
  const lazy = (s) => s === 1 - win0;
  // with `foreign`, a queen of the loser's that has arrived at her clause island may also change
  // corridors there, one move more (on the board: the step across beside a through-crossing, or
  // two moves by way of another island), and then fills any one literal of any term (`j` = -3,
  // wild). Far from her controller, she shuts nothing in and carries nothing there
  const wildOK = (s) => foreign && lazy(s);
  const wild = (q) => typeof q !== 'string' && q.j === -3;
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
  const keyOf = (S) => `${S.turn}${S.f.join('')}|${S.q.map(([a, b]) => `${tok(a)},${tok(b)}`).join(';')}|${S.R}|${S.tl}|${S.bk}|${S.ps}${S.tg === undefined ? '' : `|${S.tg}`}`;
  const clone = (S) => ({ turn: S.turn, f: [...S.f], q: S.q.map(([a, b]) => [a, b]), R: [...S.R], tl: [...S.tl], bk: [...S.bk], ps: [...S.ps], tg: S.tg });

  // the queen of side s in controller i is shut in when the other stands on its set exit or the
  // stop after it (by the detour, on the exit only), in a set controller
  const shut = (S, i, s) => {
    const o = S.q[i][1 - s];
    if (S.f[i] === 0 || typeof o === 'string' || wild(o)) return false;
    return (o.x === 'P' || (o.x === 'T' && o.g === 1)) ? o.p <= 2 : o.x === 'T' && o.p === 1;
  };
  // a Q on an exit the flip pawn guards: eT while unset, eF once set (the pawn on p1)
  const exposed = (S, i) => {
    const q = S.q[i][1 - owner[i]];
    return typeof q !== 'string' && q.p === 1 && ((q.x === 'T' && S.f[i] === 0) || (q.x === 'F' && S.f[i] === 1));
  };
  const out = (S) => S.q.some(([a, b]) => a !== 'H' || b !== 'H');
  const own = (S, s, j, v, g) => { const q = S.q[v][s]; return typeof q !== 'string' && q.p === q.n && (q.j === j || q.j === -2) && q.g === g; };
  const wilds = (S, s) => S.q.filter(p => typeof p[s] !== 'string' && p[s].j === -3).length;
  const complete = (S, s) => terms[s].some((tm, j) => tm.filter(([v, g]) => !own(S, s, j, v, g)).length <= (wildOK(s) ? wilds(S, s) : 0));

  // a literal is true while its variable stands so (a pawn that has taken a queen counts as set)
  const truth = (S, v, g) => (g === 1) === (S.f[v] >= 1);
  // a term is live for s while each literal is carried by s's queen out on its route with that
  // sign, or is true with s's queen still at home and free to leave
  const carried = (S, v, g, s) => { const q = S.q[v][s]; return typeof q !== 'string' && !wild(q) && q.g === g; };
  const live = (S, s) => terms[s].map(tm => tm.every(([v, g]) => carried(S, v, g, s) || (S.q[v][s] === 'H' && truth(S, v, g) && !shut(S, v, s))));

  // every move of the side to move, best first by the strategies the board is built for: a side
  // with a live term attacks it (its set-state queens first, "Blocking"), a side without one
  // starts its clock, takes what it can and sets its variables
  function moves(S) {
    const s = S.turn, o = 1 - s, res = [];
    const add = (pri, name, f, d) => { const N = clone(S); N.turn = o; f(N); res.push([name, N, pri, d]); };
    const lv = live(S, s), attacking = lv.some(Boolean);
    const inLive = (v, g) => terms[s].some((tm, j) => lv[j] && tm.some(([u, h]) => u === v && h === g));
    if (S.R[s] > 0) add(0, 'tick', N => { N.R[s]--; }, { kind: 'tick' });
    if (S.tl[s] > 0 && complete(S, s)) add(0, 'altar', N => { N.tl[s]--; }, { kind: 'altar' });
    for (let i = 0; i < n; i++) {
      const q = S.q[i][s], nm = C[i].name;
      if (typeof q !== 'string' && q.p < q.n) {
        const pri = inLive(i, q.g) ? 1 : 7;
        if (q.p + 1 < q.n) add(pri, `${nm} on`, N => { N.q[i][s] = { ...q, p: q.p + 1 }; }, { kind: 'on', i });
        else if (lazy(s)) { if (termsOf[s][i][q.g].length) add(pri, `${nm} in`, N => { N.q[i][s] = { ...q, p: q.n, j: -2 }; }, { kind: 'in', i }); }
        else for (const j of termsOf[s][i][q.g]) add(lv[j] ? 1 : 7, `${nm} to ${terms[s][j].map(([v, g]) => `${g ? '' : '¬'}${C[v].name}`).join(' ')}`, N => { N.q[i][s] = { ...q, p: q.n, j }; }, { kind: 'to', i, j });
      }
      if (wildOK(s) && typeof q !== 'string' && q.p === q.n && q.j === -2) add(9, `${nm} across`, N => { N.q[i][s] = { ...q, j: -3 }; }, { kind: 'hop', i });
      // the flip pawn takes a Q on the exit it guards
      if (owner[i] === s && exposed(S, i)) add(2, `p×Q ${nm}`, N => { N.q[i][o] = 'D'; if (S.f[i] === 0) N.f[i] = 2; }, { kind: 'pxQ', i });
      // a queen on E before it has moved on, with the other at home: that one takes it
      if (S.q[i][o] === 'E' && S.R[o] === L - 1 && q === 'H') add(2, `Q×E ${nm}`, N => { N.q[i][o] = 'D'; N.R[o] = -1; N.q[i][s] = 'E'; if (N.R[s] < 0) N.R[s] = L - 1; }, { kind: 'QxE', i });
      // a clock: at once for a side without a live term, early (the other queen at home) last
      if (q === 'H' && S.R[s] < 0 && clockOK[i][s] && S.q[i][o] !== 'E') add(S.q[i][o] === 'H' ? 8 : attacking ? 5 : 1, `clock ${nm}`, N => { N.q[i][s] = 'E'; N.R[s] = L - 1; }, { kind: 'clock', i });
      if (q === 'H' && !shut(S, i, s)) {
        // a queen that carries nothing and shuts nothing in only opens E to the other side: the
        // winner never sends it, and the loser does better to wait while it may
        const blocks = (x) => S.f[i] >= 1 && (x === 'P' || x === 'T') && S.q[i][o] === 'H';
        const useless = (x, g) => !termsOf[s][i][g].length && !blocks(x);
        const skip = (x, g, guarded) => (s === win0 && (guarded || useless(x, g))) || (s === 1 - win0 && useless(x, g) && out(S));
        const f = S.f[i], go = (x, g, need, name, pri) => {
          const guarded = name.endsWith('(guarded)');
          if (!skip(x, g, guarded)) add(pri, name, N => { N.q[i][s] = route(x, g, 1, need); }, { kind: 'launch', i, x: x === 'T' && g === 0 ? 'D' : x, g, guarded });
        };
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
      if (owner[i] === s && pushable[i] && S.f[i] === 0) add(6, `set ${nm}`, N => { N.f[i] = 1; }, { kind: 'set', i });
      if (S.bk[s] > 0 && typeof q !== 'string' && q.p < q.n) add(9, `${nm} back`, N => { N.bk[s]--; N.q[i][s] = q.p === 1 ? 'H' : { ...q, p: q.p - 1 }; }, { kind: 'back', i });
    }
    if (S.ps[s] > 0 && out(S)) add(9, 'wait', N => { N.ps[s]--; }, { kind: 'wait' });
    return res.sort((a, b) => a[2] - b[2]);
  }

  // positions searched, in shards (a Map holds at most 2^24 entries)
  const shards = Array.from({ length: 64 }, () => new Map());
  const shard = (id, sh = shards) => { let h = 0; for (let i = 0; i < id.length; i++) h = (h * 31 + id.charCodeAt(i)) | 0; return sh[h & 63]; };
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
  // ---- the winner's strategy, explicitly (docs/PSPACE-PLAN.md, "A tiny instance", item 9) ----
  // the set-only G3 game on the flip pawns: side s, to push at f, wins when some push leaves the
  // other side's targets (s's LOSE formula) false, and every reply either makes s's own targets
  // hold or leaves s winning again. A side with nothing to push must leave the pawns alone
  const holdsAt = (f, s) => terms[s].some(tm => tm.every(([v, g]) => (g === 1) === (f[v] >= 1)));
  const pushes = (f, s) => C.flatMap((_, i) => (owner[i] === s && pushable[i] && f[i] === 0 ? [i] : []));
  const g3memo = new Map();
  const goodPush = (f, s, v) => {
    const f1 = [...f];
    f1[v] = 1;
    return !holdsAt(f1, 1 - s) && pushes(f1, 1 - s).every(u => { const f2 = [...f1]; f2[u] = 1; return holdsAt(f2, s) || g3wins(f2, s); });
  };
  function g3wins(f, s) {
    const id = `${s}${f.join('')}`;
    if (!g3memo.has(id)) g3memo.set(id, pushes(f, s).some(v => goodPush(f, s, v)));
    return g3memo.get(id);
  }
  // a queen of s's at home can be shut in when its controller is set and the other side's queen
  // there is still at home
  const blockable = (S, s, l) => S.f[l.v] >= 1 && S.q[l.v][1 - s] === 'H';
  // term j of s's as an attack: null if some literal can no longer be carried (its queen out with
  // the other sign, arrived at another clause, taken, on E, or shut in). Else its count r of moves
  // to mate (the altar's moves left, what each queen on its way still needs, and t for each queen
  // at home, t + 1 by the detour), its literals at home with the exit each leaves by, and its
  // queens on their way
  const termPlan = (S, s, j) => {
    let r = S.tl[s];
    const home = [], away = [];
    for (const [v, g] of terms[s][j]) {
      const q = S.q[v][s];
      if (typeof q !== 'string') {
        if (q.g !== g || (q.p === q.n && q.j !== j)) return null;
        r += q.n - q.p;
        if (q.p < q.n) away.push(v);
      } else if (q === 'H' && !shut(S, v, s)) {
        const f = S.f[v];
        let x = null;
        if (owner[v] === s) { if (g === 1 && f >= 1) x = 'P'; }
        else if (g === 0 && f === 0) x = 'F';
        else if (g === 1 && f === 1) x = 'T';
        else if (g === 0 && f === 1) x = 'D';
        if (!x) return null;
        r += x === 'D' ? t + 1 : t;
        home.push({ v, g, x });
      } else return null;
    }
    return { j, r, home, away };
  };
  // the next move of an attack: a queen that a push has left on a guarded exit moves on first;
  // then the queens at home leave, those that can be shut in before the others, and of those
  // first the one whose other queen would carry a literal of a live term of the other side's
  // (leaving onto its exit shuts that queen in); then the queens on their way move on
  const nextOf = (S, s, plan) => {
    const o = 1 - s, liveO = live(S, o);
    const danger = (l) => blockable(S, s, l) && terms[o].some((tm, jj) => liveO[jj] && tm.some(([u, h]) => u === l.v && h === 1));
    const rank = (l) => (danger(l) ? 0 : blockable(S, s, l) ? 1 : 2);
    const first = [...plan.home].sort((a, b) => rank(a) - rank(b) || a.v - b.v)[0];
    return first && !plan.away.some(v => owner[v] !== s && exposed(S, v))
      ? (d) => d.kind === 'launch' && d.i === first.v && d.x === first.x && d.g === first.g
      : onward(S, s, plan);
  };
  // the next move of an attack with every queen out: a queen that a push has left on a guarded exit
  // moves on before anything else, then the first that has not arrived
  const onward = (S, s, { j, away }) => {
    const v = away.find(u => owner[u] !== s && exposed(S, u)) ?? away[0], q = S.q[v][s];
    return q.p + 1 < q.n ? (d) => d.kind === 'on' && d.i === v : (d) => d.kind === 'to' && d.i === v && d.j === j;
  };
  // the winner's move (docs/PSPACE-PLAN.md, item 9), in order:
  // 1. mate if it can: the clock's last tick, or the altar's last move;
  // 2. take a queen of the other side's on an exit its flip pawn guards. That costs a move, and the
  //    other side the move that put her there, and her literal for good;
  // 3. run its clock once it runs, and go through the altar once its term is complete;
  // 4. go on with its target (the position's `tg`: the term it attacked first) while that is
  //    faster than a clock, or while no clock can be had, however slow detours make it. It never
  //    switches to another term. Once the target is no faster than a clock, or is shut in, it
  //    starts the clock: a shut-in queen's controller has one that nothing can take there, since
  //    the queen that shut it in has left;
  // 5. with everything at home, attack the first term that holds, which becomes the target. Only a
  //    term that holds (r = L): a slower attack opens a clock for the other side and loses to it;
  // 6. take a clock queen that has just stepped onto E with its own queen at home (Q×E), or start
  //    its clock where the other side's queen has left home: nothing can take it there;
  // 7. with everything at home, push as the G3 game's winning strategy does (`goodPush`).
  // null where none of these applies
  function strategy(S) {
    const s = S.turn, o = 1 - s, ms = moves(S);
    const pick = (pred) => ms.find(m => pred(m[3])) ?? null;
    if (S.R[s] === 1) return pick(d => d.kind === 'tick');
    if (S.tl[s] === 1 && complete(S, s)) return pick(d => d.kind === 'altar');
    const pxq = pick(d => d.kind === 'pxQ');
    if (pxq) return pxq;
    if (S.R[s] > 0) return pick(d => d.kind === 'tick');
    if (S.tl[s] > 0 && complete(S, s)) return pick(d => d.kind === 'altar');
    const safe = S.R[s] < 0 ? C.map((_, i) => i).filter(i => S.q[i][s] === 'H' && clockOK[i][s] && S.q[i][o] !== 'H' && S.q[i][o] !== 'E') : [];
    const clock = S.R[s] < 0 ? (pick(d => d.kind === 'QxE') ?? (safe.length ? pick(d => d.kind === 'clock' && d.i === safe[0]) : null)) : null;
    if (S.tg >= 0) {
      const plan = termPlan(S, s, S.tg);
      if (plan && (plan.r < L || !clock)) { const m = pick(nextOf(S, s, plan)); if (m) return m; }
      return clock;
    }
    if (out(S)) return clock;
    const j = terms[s].findIndex((_, jj) => termPlan(S, s, jj)?.r === L);
    if (j >= 0) {
      const m = pick(nextOf(S, s, termPlan(S, s, j)));
      if (m) { m[1].tg = j; return m; }
    }
    const v = pushes(S.f, s).find(u => goodPush(S.f, s, u));
    return v === undefined ? null : pick(d => d.kind === 'set' && d.i === v);
  }
  // the fewest moves side s needs to bring its queen of v from home to the island with sign g,
  // while the other side never pushes: t if the literal can leave at full speed; t + 1 by the
  // detour, or for its own variable that it must push first; never for a literal only a guarded
  // exit carries (taken there) or for its own variable negated (C has no unset exit)
  const fromHome = (S, s, v, g, free) => {
    const f = S.f[v];
    if (owner[v] === s) return g === 0 ? Infinity : f >= 1 ? t : pushable[v] && f === 0 ? (free?.(v) ? t : t + 1) : Infinity;
    return g === 1 ? (f >= 1 ? t : Infinity) : f === 0 ? t : t + 1;
  };
  // the fewest moves side s can still need to mate while the other side never pushes: its clock
  // (L moves if it has none running), or a term with each literal's queen arrived at its clause,
  // on its way with the literal's sign (n - p moves more), at home, or on its way with the other
  // sign (p moves back home first)
  const ownLeast = (S, s, j, v, g, free) => {
    const q = S.q[v][s];
    if (q === 'H') return fromHome(S, s, v, g, free);
    if (typeof q === 'string') return Infinity;
    if (q.p === q.n) return (q.j === j || q.j === -2) && q.g === g ? 0 : Infinity;
    return q.g === g ? q.n - q.p : q.p + fromHome(S, s, v, g, free);
  };
  // with `foreign`: the fewest moves that bring s's queen of controller i to fill a literal of any
  // term (wild): arrived and one move across, or from home by any exit it can leave by
  // (only a literal some term has reaches a clause island: no other has a route into the region)
  const wildLeast = (S, s, i, free) => {
    const q = S.q[i][s];
    const out = (g) => (termsOf[s][i][g].length ? fromHome(S, s, i, g, free) + 1 : Infinity);
    if (q === 'H') return Math.min(out(0), out(1));
    if (typeof q === 'string') return Infinity;
    if (q.j === -3) return 0;
    return termsOf[s][i][q.g].length ? q.n - q.p + 1 : q.p + Math.min(out(0), out(1));
  };
  const termLeast = (S, s, j, free = null) => {
    const tm = terms[s][j], own = tm.map(([v, g]) => ownLeast(S, s, j, v, g, free));
    if (!wildOK(s)) return S.tl[s] + own.reduce((a, b) => a + b, 0);
    // each literal filled by its own queen, or by another queen across (each queen once)
    const pool = C.map((_, i) => [wildLeast(S, s, i, free), i]).filter(([w]) => w < Infinity).sort((a, b) => a[0] - b[0]);
    let best = Infinity;
    for (let m = 0; m < 1 << tm.length; m++) {
      let r = S.tl[s], need = 0;
      const used = [];
      for (let a = 0; a < tm.length; a++) if (m & (1 << a)) need++; else { r += own[a]; used.push(tm[a][0]); }
      for (let b = 0; need > 0 && b < pool.length; b++) if (!used.includes(pool[b][1])) { r += pool[b][0]; need--; }
      if (need === 0) best = Math.min(best, r);
    }
    return best;
  };
  const termsLeast = (S, s, free = null) => Math.min(...terms[s].map((_, j) => termLeast(S, s, j, free)));
  const least = (S, s, free = null) => Math.min(S.R[s] > 0 ? S.R[s] : L, termsLeast(S, s, free));
  // the moves X still needs for certain: its clock once it runs where nothing can take it (a clock
  // queen can be taken only on the move after it stepped onto E, by the other queen of its
  // controller from home), or its target once its queens carry all of it, faster than a clock,
  // while none of them stands on a guarded exit
  const sure = (S, X) => {
    const Y = 1 - X;
    if (S.R[X] > 0) return S.R[X] === L - 1 && S.q.some(p => p[X] === 'E' && p[Y] === 'H') ? Infinity : S.R[X];
    const T = S.tg >= 0 ? termPlan(S, X, S.tg) : null;
    return T && !T.home.length && T.r < L && !T.away.some(v => owner[v] !== X && exposed(S, v)) ? T.r : Infinity;
  };
  // whether side X, playing `strategy`, wins from S against every move of the other side's.
  // With `cut`, a position where Y is to move and X is sure to need fewer moves than Y can need
  // counts as won without search, provided no queen of Y's stands on a guarded exit. From there
  // `strategy` only ticks, moves its target on, goes through the altar, or takes a queen that Y has
  // just stopped on a guarded exit (its priorities), and never pushes, so `least` holds for Y. A push of Y's can leave one
  // of X's queens on a guarded exit, and that queen moves on at once, which the term needed anyway.
  // Each of Y's moves but a stop on a guarded exit gains Y at most one move of `least`. The take
  // that answers such a stop leaves Y no better off than before it: the queen dies, and every term
  // that needs her with her. So at each of Y's turns X still needs fewer moves than Y, and X mates
  // first
  const bshards = Array.from({ length: 64 }, () => new Map());
  const bmemo = { get: (id) => shard(id, bshards).get(id), set: (id, v) => shard(id, bshards).set(id, v) };
  let bstates = 0, cuts = 0;
  // item 9's argument as an invariant of the position at each of Y's turns, phase by phase (the
  // outline of the proof in Lean). Each move of Y's and X's answer keep it, and it leaves Y no mate:
  // - push (everything at home): no term of Y's holds, and each push of Y's leaves X's formula
  //   holding or X winning the G3 game;
  // - stopped (everything at home but queens of Y's that X took on guarded exits): each term of Y's
  //   needs L + 1 moves or more, and X has a clock nothing can take, where a queen was taken;
  // - attack (X's target): it can still be carried, in r < L moves, and Y needs more (`least`, where a
  //   push of Y's that would cost X a detour is free, as it costs both sides a move); none of its
  //   queens stands on a guarded exit; at most one of its queens at home can be shut in, and then Y
  //   has gained nothing (it needs L moves or more) and still needs L after shutting it in;
  // - clock (X's runs): nothing can take it, and Y needs more moves than it does
  const phases = { push: 0, stopped: 0, attack: 0, blockable: 0, blocks: 0, a: 0, b: 0, clock: 0 };
  const audited = { checked: 0, failed: 0, tight: 0, first: null, phases };
  const auditAt = (S, X) => {
    const Y = 1 - X;
    audited.checked++;
    const fail = (why) => { audited.failed++; audited.first ??= { S: clone(S), why }; };
    if (S.R[X] > 0) {
      phases.clock++;
      const lY = least(S, Y);
      if (lY === S.R[X] + 1) audited.tight++;
      if (S.R[X] === L - 1 && S.q.some(p => p[X] === 'E' && p[Y] === 'H')) return fail('X\'s clock can be taken');
      if (!(S.R[X] < lY)) return fail(`X's clock needs ${S.R[X]}, Y ${lY}`);
      return;
    }
    if (S.tg >= 0) {
      phases.attack++;
      const T = termPlan(S, X, S.tg);
      if (!T) return fail('X\'s target is lost');
      const free = (v) => terms[X][S.tg].some(([u, g]) => u === v && g === 0) && S.q[v][X] === 'H';
      const lY = least(S, Y, free);
      if (lY === T.r + 1) audited.tight++;
      if (!(T.r < L && T.r < lY)) return fail(`X's target needs ${T.r}, Y ${lY}`);
      if (T.away.some(v => owner[v] !== X && exposed(S, v))) return fail('a queen of X\'s target stands on a guarded exit');
      const bl = T.home.filter(l => blockable(S, X, l));
      if (bl.length > 1) return fail('two queens of X\'s target can be shut in');
      if (bl.length) {
        phases.blockable++;
        if (lY < L) return fail(`a queen of X's target can be shut in, and Y needs ${lY}`);
        for (const [, N, , d] of moves(S)) {
          if (d.kind !== 'launch' || d.i !== bl[0].v || !shut(N, d.i, X)) continue;
          phases.blocks++;
          if (least(N, Y) < L) return fail(`shutting in ${C[d.i].name} leaves Y ${least(N, Y)}`);
        }
        // why, in one of two ways: (a) no push of Y's is free, Y has gained nothing, and each term of
        // Y's with the queen's variable positively needs L + 1 or more; (b) each term of Y's needs
        // L + 1 or more even with every push of Y's free
        const i = bl[0].v, Ys = terms[Y].map((_, j) => j);
        const freeAny = terms[X][S.tg].some(([v, g]) => g === 0 && owner[v] === Y && pushable[v] && S.f[v] === 0 && S.q[v][X] === 'H');
        const a = !freeAny && Ys.every(j => termLeast(S, Y, j) >= (terms[Y][j].some(([v, g]) => v === i && g === 1) ? L + 1 : L));
        const b = Ys.every(j => termLeast(S, Y, j, () => true) >= L + 1);
        if (a) phases.a++;
        if (b) phases.b++;
        if (!a && !b) return fail(`${C[i].name} can be shut in, for no reason the argument gives`);
        // as the Lean proof states it (RaceAttack.lean): (a) with each term of Y's that names the
        // queen's variable at all needing L + 1; X has a clock there, no queen out by eF, Y no clock
        const a2 = !freeAny && Ys.every(j => termLeast(S, Y, j) >= (terms[Y][j].some(([v]) => v === i) ? L + 1 : L));
        if (!a2 && !b) return fail(`${C[i].name} can be shut in, and neither (a) as stated in Lean nor (b) holds`);
        if (!clockOK[i][X]) return fail(`${C[i].name} can be shut in, and X has no clock there`);
        if (S.q.some(p => typeof p[X] !== 'string' && p[X].x === 'F')) return fail('X has a queen out by eF while one can be shut in');
        if (S.R[Y] >= 0) return fail('Y has a clock while a queen of X\'s can be shut in');
      }
      // the rest of the Lean proof's invariant: no queen of Y's is out where X's target has a queen
      // at home, X has no queen on E or taken, and no queen stands on a guarded exit
      if (T.home.some(l => typeof S.q[l.v][Y] !== 'string')) return fail('a queen of Y\'s is out where X\'s target has one at home');
      if (S.q.some(p => p[X] === 'E' || p[X] === 'D')) return fail('X has a queen on E or taken');
      if (C.some((_, v) => exposed(S, v))) return fail('a queen stands on a guarded exit');
      return;
    }
    if (S.q.every(([a, b]) => a === 'H' && b === 'H')) {
      phases.push++;
      if (holdsAt(S.f, Y) || termsLeast(S, Y) <= L) return fail('a term of Y\'s holds');
      for (const u of pushes(S.f, Y)) {
        const f = [...S.f];
        f[u] = 1;
        if (!holdsAt(f, X) && !g3wins(f, X)) return fail(`Y's push of ${C[u].name} wins the G3 game`);
      }
      return;
    }
    phases.stopped++;
    if (S.R[Y] > 0 || !S.q.every(p => p[X] === 'H' && (p[Y] === 'H' || p[Y] === 'D'))) return fail('out of every phase');
    if (termsLeast(S, Y) <= L) return fail(`stopped, and Y needs ${termsLeast(S, Y)}`);
    if (!C.some((_, i) => S.q[i][Y] === 'D' && clockOK[i][X])) return fail('stopped, and X has no clock');
  };
  function beats(S, X, cut = true) {
    const id = keyOf(S);
    const m = bmemo.get(id);
    if (m !== undefined) return m;
    if (++bstates > maxStates) throw new Error(`more than ${maxStates} positions`);
    let w;
    if (audit && S.turn !== X) auditAt(S, X);
    if (S.turn === X) {
      const mv = strategy(S);
      w = !!mv && (mv[1].R[X] === 0 || mv[1].tl[X] === 0 || beats(mv[1], X, cut));
    } else if (cut && sure(S, X) < least(S, 1 - X) && !C.some((_, i) => owner[i] === X && exposed(S, i))) {
      cuts++;
      w = true;
    } else {
      w = true;
      for (const [, N] of moves(S)) if (N.R[S.turn] === 0 || N.tl[S.turn] === 0 || !beats(N, X, cut)) { w = false; break; }
    }
    bmemo.set(id, w);
    return w;
  }
  // a line where the strategy fails: the other side's move that beats it, the strategy's answer
  const refute = (S, X) => {
    const out = [];
    while (out.length < 200) {
      const s = S.turn;
      if (s === X) {
        const mv = strategy(S);
        if (!mv) { out.push(`${s === W ? 'W' : 'B'} (the strategy has no move)`); break; }
        out.push(`${s === W ? 'W' : 'B'} ${mv[0]}`);
        S = mv[1];
      } else {
        const bad = moves(S).find(([, N]) => N.R[s] === 0 || N.tl[s] === 0 || !beats(N, X));
        if (!bad) break;
        out.push(`${s === W ? 'W' : 'B'} ${bad[0]}`);
        if (bad[1].R[s] === 0 || bad[1].tl[s] === 0) { out.push('mate'); break; }
        S = bad[1];
      }
    }
    return out;
  };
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
  // a position in words: whose turn, clocks, altars, target, and each controller that has moved
  const describe = (S) => {
    const q = (x) => (typeof x === 'string' ? x : `${x.x}${x.g ? '' : '¬'}${x.p}/${x.n}${x.j >= 0 ? `@${x.j}` : x.j === -3 ? ' across' : ''}`);
    return `${S.turn === W ? 'White' : 'Black'} to move, clocks ${S.R}, altars ${S.tl}, target ${S.tg ?? '-'}: ` +
      C.map((x, i) => `${x.name} f${S.f[i]} W ${q(S.q[i][0])} B ${q(S.q[i][1])}`).filter(d => !/f0 W H B H$/.test(d)).join('; ');
  };
  // the spec, a position and a move as `lake exe racecheck` reads them (lean/RaceCheck.lean)
  const leanTok = (q) => (typeof q === 'string' ? q : q.j === -3 ? 'C' : `${q.x}${q.g}.${q.p}.${q.n}${q.p < q.n ? '' : q.j >= 0 ? `@${q.j}` : '@*'}`);
  const lean = {
    spec: () => [n, t, c, k, win0 === B ? 'B' : 'W', owner.map(o => (o === W ? 'W' : 'B')).join(''), pushable.map(Number).join(''),
      clockOK.map(([w]) => +w).join(''), clockOK.map(([, b]) => +b).join(''),
      ...terms.map(ts => ts.map(tm => tm.map(([v, g]) => `${v}:${g}`).join(',')).join(';') || '-')].join(' '),
    key: (S) => [S.turn === W ? 'W' : 'B', S.f.join(''), S.q.map(([a, b]) => `${leanTok(a)},${leanTok(b)}`).join(';'),
      S.R.map(r => (r < 0 ? '-' : r)).join(','), S.tl.join(','), S.tg === undefined || S.tg < 0 ? '-' : S.tg].join('|'),
    kind: (d) => (d.kind === 'in' ? `arrive.${d.i}.*` : d.kind === 'to' ? `arrive.${d.i}.${d.j}` : d.kind === 'hop' ? `across.${d.i}`
      : d.kind === 'launch' ? `launch.${d.i}.${d.x === 'D' ? 'T' : d.x}.${d.g}` : d.i === undefined ? d.kind : `${d.kind}.${d.i}`),
  };
  return { wins, start, line, moves, strategy, beats, refute, describe, g3wins, L, lean, stats: () => ({ states, bstates, cuts, stuck: [...stuck], size: memo.size, audited: { ...audited } }) };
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
    const G = raceGame(spec, { t, c, back, passes, winner, maxStates: +(args.max ?? 6e7), audit: !!args.audit, foreign: !!args.foreign });
    const S = G.start(from ? from.split(',') : []);
    if (args.strategy) {
      // the winner plays `strategy` and nothing else, against every move of the other side's
      const X = winner === 'w' ? 0 : 1, ok = G.beats(S, X, !args.nocut), { bstates, cuts, audited } = G.stats();
      const ph = audited.phases;
      const count = args.audit ? `; the invariant holds at ${audited.checked - audited.failed} of ${audited.checked} (push ${ph.push}, stopped ${ph.stopped}, attack ${ph.attack}, ${ph.blockable} with a queen Y can shut in by ${ph.blocks} moves (a ${ph.a}, b ${ph.b}), clock ${ph.clock}; tight at ${audited.tight})` : '';
      console.log(`${name}${from ? ` after ${from}` : ''}: ${X === 0 ? 'White' : 'Black'}'s strategy ${ok ? 'wins against every deviation' : 'FAILS'}, ${bstates} positions${cuts ? ` (${cuts} cut)` : ''}${count}, ${((Date.now() - t0) / 1000).toFixed(1)} s`);
      if (args.audit && audited.failed) { console.log(`  INVARIANT FAILS first (${audited.first.why}): ${G.describe(audited.first.S)}`); return 'x'; }
      if (!ok) console.log(`  ${G.refute(S, X).join(', ')}`);
      return ok === (X === 0) ? 'w' : 'b';
    }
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
  } else if (args.random) {
    // random QBFs of one to `rounds` rounds, each clause of one to three literals over distinct
    // variables, at most one of them Black's (`copyQBF` makes every QBF so); every one's winner
    // held to `strategy` against everything the other side may do
    let seed = +(args.seed ?? 1), bad = 0, wins = 0;
    const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % k; };
    const show = (l) => `${l.pos ? '' : '¬'}${l.y ? 'y' : 'x'}${l.i}`;
    for (let m = 0; m < +args.random; m++) {
      const n = 1 + rnd(+(args.rounds ?? 2));
      const phi = Array.from({ length: 1 + rnd(4) }, () => {
        const cl = [];
        if (rnd(2)) cl.push({ y: true, i: rnd(n), pos: !!rnd(2) });
        const xs = [...Array(n).keys()].sort(() => rnd(2) - 0.5).slice(0, rnd(Math.min(n, 3 - cl.length) + 1));
        for (const i of xs) cl.push({ y: false, i, pos: !!rnd(2) });
        return cl.length ? cl : [{ y: false, i: rnd(n), pos: !!rnd(2) }];
      });
      const want = qbfValue({ n, phi }) ? 'w' : 'b';
      wins += want === 'w';
      const name = `#${m} n = ${n}: ${phi.map(cl => `(${cl.map(show).join(' ∨ ')})`).join(' ∧ ')}`;
      if (run(name, specOf({ n, phi }), want) !== want) bad++;
    }
    console.log(bad ? `FAIL  ${bad} QBFs` : `OK   ${args.random} random QBFs (${wins} true): each one's winner wins the race game`);
    if (bad) process.exitCode = 1;
  } else {
    const q = args.qbf ?? 'tiny', spec = q !== 'tiny' ? specOf(QBF[q]) : TINY;
    run(q, spec, args.winner ?? (args.strategy ? (qbfValue(QBF[q]) ? 'w' : 'b') : null), args.from);
  }
}

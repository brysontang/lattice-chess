/**
 * The clocks (docs/PSPACE-PLAN.md, "Clocks"). Once one queen of a merged controller has left,
 * the other steps onto the clock square E and runs its side's clock from there: a diagonal leg
 * out of the controller, with the first pieces of its delay line on it, that runs on into plain
 * wall. Black's clock leaves E up and to the right, White's down and to the right.
 *
 *   node scripts/gadgets/clock.mjs     # check the clock legs with the JS engine
 *
 * The legs were found with z3 (`scripts/design/merged_controller.py --bclock / --wclock`).
 */
import { pathToFileURL } from 'node:url';
import { legal, variant } from './controller.mjs';
import { cleanCapture } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const parseMove = (m) => {
  const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/);
  return { from: mm[2], cap: mm[3] === 'x', to: mm[4] };
};

// The move a-b lands on, or slides through, one of the squares in sqs.
function via(a, b, sqs) {
  if (sqs.includes(b)) return true;
  const [ax, ay] = sqOf(a), [bx, by] = sqOf(b);
  const dx = bx - ax, dy = by - ay;
  if (dx && dy && Math.abs(dx) !== Math.abs(dy)) return false;
  const n = Math.max(Math.abs(dx), Math.abs(dy));
  for (let i = 1; i < n; i++) if (sqs.includes(`${ax + i * Math.sign(dx)},${ay + i * Math.sign(dy)}`)) return true;
  return false;
}

/**
 * A clock's leg as `merged_controller.py` lays it out on an N x N board, from a spec 'd:K:D' or
 * several separated by '/' (or an array of [d, K, D]). Each segment runs on from the end of the
 * one before in direction d: K squares the queen slides past, then D delay pieces. A segment that
 * is followed by another ends on the square where the leg turns: its last delay piece, or (D = 0)
 * an empty corner. The last segment runs on to the board's edge (`rest`). Stations are the
 * squares where the queen stops, in order: [square, 'del' | 'corner'].
 */
export function clockLeg(L, N, spec) {
  const segs = typeof spec === 'string'
    ? spec.split('/').map(t => { const [d, k, n] = t.split(':'); return [sqOf(d), +k, +n]; })
    : spec;
  const pass = [], stations = [];
  let rest = [], pos = L.E;
  segs.forEach(([d, K, D], j) => {
    const line = [];
    for (let [x, y] = [pos[0] + d[0], pos[1] + d[1]]; x >= 0 && y >= 0 && x < N && y < N; x += d[0], y += d[1]) line.push(key([x, y]));
    if (j === segs.length - 1) {
      pass.push(...line.slice(0, K));
      stations.push(...line.slice(K, K + D).map(q => [q, 'del']));
      rest = line.slice(K + D);
    } else {
      if (K + D < 1) throw new Error('a segment that turns needs a square to turn on');
      if (D) {
        pass.push(...line.slice(0, K));
        stations.push(...line.slice(K, K + D).map(q => [q, 'del']));
      } else {
        pass.push(...line.slice(0, K - 1));
        stations.push([line[K - 1], 'corner']);
      }
      pos = sqOf(line[K + D - 1]);
    }
  });
  return {
    pass, stations, rest,
    dels: stations.filter(([, k]) => k === 'del').map(([q]) => q),
    corners: stations.filter(([, k]) => k === 'corner').map(([q]) => q),
  };
}

/**
 * Engine check of a clock leg, for Black's clock (side 'b') or White's ('w'). Once the other
 * queen has gone, unset or set:
 * - the clock queen on E, and on each station of the leg (a delay piece it has eaten, or a
 *   corner), is safe, also from the other queen standing on one of the squares in
 *   `watchers[state]` (its exit and the stops of its routes);
 * - the other side's pieces stay still, but for quiet moves into squares the queens have left
 *   (and, unset, White's flip pawn);
 * - the clock side moves only its queen (and, unset, White's flip pawn), which goes on to the
 *   next station (taking it, if it is a delay piece), goes back to a station it has passed, to E
 *   or home, goes to the other queen's home or to a square the other queen guards from home (a
 *   released queen's extra moves, inside the controller), or moves where it is lost at once.
 *   Squares it slides past must be lost too. Where the other side's capture can be answered, the
 *   square is listed in `answerable`. Squares of the rest of the leg from index `upTo` on are not
 *   checked (on a gadget's own board the leg runs into its edge there).
 */
export function checkClockLeg(rows, L, side, leg, { watchers = {}, upTo = Infinity } = {}) {
  const errs = [];
  errs.answerable = [];
  const me = side, other = side === 'b' ? 'w' : 'b';
  const qch = side === 'b' ? 'q' : 'Q', och = side === 'b' ? 'Q' : 'q';
  const E = key(L.E), h = key(L.h), c = key(L.c), p0 = key(L.p0), p1 = key(L.p1);
  const home = side === 'b' ? h : c, otherHome = side === 'b' ? c : h;
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parseMove);
  const lostAt = (over, sq, what) => {
    const b = variant(rows, over);
    if (cleanCapture(b, other, sq)) return;
    if (moves(over, other).some(m => m.cap && m.to === sq)) { if (!errs.answerable.includes(sq)) errs.answerable.push(sq); return; }
    errs.push(`${what} does not lose the queen`);
  };
  const far = new Set(leg.rest.slice(upTo));
  for (const [stn, st] of [['unset', {}], ['set', { [p0]: '.', [p1]: 'P' }]]) {
    // squares the other queen guards from home: only its leaving has made them safe
    const freed = new Set([otherHome, ...moves(st, other).filter(m => m.from === otherHome && !m.cap).map(m => m.to)]);
    const place = (qsq, eaten, wsq = null) => ({
      ...st, [home]: '.', [otherHome]: '.', ...(wsq ? { [wsq]: och } : {}),
      ...Object.fromEntries(eaten.map(s => [s, '.'])), [qsq]: qch,
    });
    for (let i = -1; i < leg.stations.length; i++) {
      const qsq = i < 0 ? E : leg.stations[i][0];
      const passed = leg.stations.slice(0, Math.max(i, 0));
      const eaten = passed.filter(([, k]) => k === 'del').map(([q]) => q);
      const o = place(qsq, eaten);
      const tag = `${side === 'b' ? "Black's" : "White's"} clock, ${stn}, the queen on ${qsq}`;
      const vacated = [h, c, ...eaten, ...(i >= 0 ? [E] : [])];
      const [nxt, nkind] = leg.stations[i + 1] ?? [];
      const ok = new Set([...passed.map(([q]) => q), E, home]);
      if (moves(o, other).some(m => m.cap && m.to === qsq)) errs.push(`${tag}: not safe`);
      for (const w of watchers[stn] ?? []) {
        if (moves(place(qsq, eaten, w), other).some(m => m.cap && m.to === qsq)) errs.push(`${tag}: not safe from the other queen on ${w}`);
      }
      for (const m of moves(o, other)) {
        if (other === 'w' && stn === 'unset' && m.from === p0 && m.to === p1 && !m.cap) continue;
        if (m.cap || !via(m.from, m.to, vacated)) errs.push(`${tag}: ${other === 'w' ? 'White' : 'Black'} ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
      }
      const mine = moves(o, me);
      if (nxt && !mine.some(m => m.from === qsq && m.to === nxt && m.cap === (nkind === 'del'))) errs.push(`${tag}: cannot go on to ${nxt}`);
      for (const m of mine) {
        if (m.from !== qsq) {
          if (me === 'w' && stn === 'unset' && m.from === p0 && m.to === p1 && !m.cap) continue;
          if (m.cap || !via(m.from, m.to, vacated)) errs.push(`${tag}: ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
          continue;
        }
        if (m.to === nxt || (!m.cap && (ok.has(m.to) || freed.has(m.to) || far.has(m.to)))) continue;
        lostAt({ ...o, [qsq]: '.', [m.to]: qch }, m.to, `${tag}: ${m.cap ? 'x' : '-'}${m.to}`);
      }
    }
  }
  return errs;
}

/**
 * Every position a clock can reach, explored. From the clock queen on E with the other queen
 * gone (set only for Black's clock: C only leaves a set controller), either side may make, in any
 * order (the other may be passing elsewhere on the board):
 * - a move of the clock queen on to the next station of the leg, back to a square it has stood on
 *   (E, a station it has passed, a square of the gap), or a capture on a square of `gaps`, the
 *   pieces it can take for free (docs/PSPACE-PLAN.md, "Clocks");
 * - a capture by the clock queen of a pawn that has pushed onto a square it has stood on;
 * - a pawn's quiet move into or through a square that has been emptied (a square that is not
 *   empty with both queens at home), such as a push into the gap: a waiting move, which the clock
 *   queen can answer with its own. A piece could wait again and again, so no other piece may move.
 * In every position reached, the clock queen is safe, also from the other queen standing on one of
 * `watchers[state]`, and cannot take it there but where it is lost; neither side can capture but
 * as above; the clock queen can go on along the leg from the last station it has passed; and every
 * other move of the clock queen loses it at once, goes home or to a square the other queen guards
 * from home (a released queen's extra moves, inside the controller, `checkControllerV`'s), or runs
 * on into the leg's rest from index `upTo` on. The one exception: a push may attack the clock
 * queen. Its side must answer at once, and must have an answer that leads to a position as above
 * (usually it takes the pawn back); answers that leave the queen attacked are its own loss.
 * Returns the errors, with `answerable` (squares where the other side's capture can be answered)
 * and `positions` (how many were explored).
 */
export function exploreClock(rows, L, side, leg, { watchers = {}, gaps = [], upTo = Infinity, states = side === 'b' ? ['set'] : ['unset', 'set'], maxPositions = 20000 } = {}) {
  const errs = [];
  errs.answerable = [];
  errs.positions = 0;
  let path = [];
  const note = (msg) => {
    if (errs.includes(msg)) return;
    errs.push(msg);
    if (!errs.path) errs.path = path;
  };
  const N = rows.length;
  const me = side, other = side === 'b' ? 'w' : 'b';
  const qch = side === 'b' ? 'q' : 'Q', och = side === 'b' ? 'Q' : 'q';
  const E = key(L.E), h = key(L.h), c = key(L.c), p0 = key(L.p0), p1 = key(L.p1);
  const home = side === 'b' ? h : c, otherHome = side === 'b' ? c : h;
  const at = (b, s) => { const [x, y] = sqOf(s); return b[N - 1 - y][x]; };
  const apply = (b, m) => variant(b, { [m.from]: '.', [m.to]: at(b, m.from) });
  const far = new Set(leg.rest.slice(upTo));
  const name = side === 'b' ? "Black's clock" : "White's clock", oname = other === 'w' ? 'White' : 'Black';
  for (const stn of states) {
    const base = variant(rows, stn === 'set' ? { [p0]: '.', [p1]: 'P' } : {});
    const freed = new Set([otherHome, ...legal(base, other).map(parseMove).filter(m => m.from === otherHome && !m.cap).map(m => m.to)]);
    const flip = (who, m) => who === 'w' && stn === 'unset' && m.from === p0 && m.to === p1 && !m.cap;
    const vacatedOf = (b) => {
      const out = [];
      for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) if (base[N - 1 - y][x] !== '.' && b[N - 1 - y][x] === '.') out.push(`${x},${y}`);
      return out;
    };
    const seen = new Set(), queue = [];
    let cur = [];
    // (answer: the clock queen is attacked after the other side's move, and its side moves next)
    const visit = (b, qsq, i, mv = null, answer = false) => {
      const id = `${b.join('')}|${qsq}|${i}|${answer}`;
      if (!seen.has(id)) { seen.add(id); queue.push([b, qsq, i, mv ? [...cur, mv] : [], answer]); }
    };
    const attacked = (b, qsq) => legal(b, other).some(r => r.endsWith(`x${qsq}`));
    visit(variant(base, { [home]: '.', [otherHome]: '.', [E]: qch }), E, 0);
    while (queue.length) {
      if (seen.size > maxPositions) { note(`${name}, ${stn}: more than ${maxPositions} positions`); break; }
      const [b, qsq, i, pth, answer] = queue.shift();
      cur = pth; path = pth;
      errs.positions++;
      const tag = `${name}, ${stn}, the queen on ${qsq}${i ? ` (${leg.stations[i - 1][0]} passed)` : ''}${answer ? ', attacked' : ''}`;
      const vac = vacatedOf(b);
      const theirs = answer ? [] : legal(b, other).map(parseMove);
      if (theirs.some(m => m.cap && m.to === qsq)) note(`${tag}: not safe`);
      for (const w of answer ? [] : watchers[stn] ?? []) {
        if (at(b, w) !== '.') continue;
        const bw = variant(b, { [w]: och });
        if (legal(bw, other).some(m => m.cap && m.to === qsq)) note(`${tag}: not safe from the other queen on ${w}`);
        if (legal(bw, me).some(m => m.from === qsq && m.cap && m.to === w) && !cleanCapture(variant(bw, { [qsq]: '.', [w]: qch }), other, w))
          note(`${tag}: takes the other queen on ${w}`);
      }
      // a quiet move of a piece other than the clock queen: only a pawn's, into or through a
      // square that has been emptied, and then explored
      const waiting = (who, m) => {
        if (m.cap || !via(m.from, m.to, vac)) return `${m.from}${m.cap ? 'x' : '-'}${m.to}`;
        if (!'Pp'.includes(at(b, m.from))) return `${m.from}-${m.to}, a waiting move that can be repeated`;
        return null;
      };
      for (const m of theirs) {
        if (m.cap && m.to === qsq) continue;
        if (flip(other, m)) continue;
        const bad = waiting(other, m);
        if (bad) { note(`${tag}: ${oname} ${bad}`); continue; }
        const after = apply(b, m);
        visit(after, qsq, i, `${oname[0]}:${m.from}-${m.to}`, attacked(after, qsq));
      }
      const mine = legal(b, me).map(parseMove);
      const [nxt, nkind] = leg.stations[i] ?? [];
      const last = i === 0 ? E : leg.stations[i - 1][0];
      if (!answer && nxt && qsq === last && !mine.some(m => m.from === qsq && m.to === nxt && m.cap === (nkind === 'del'))) note(`${tag}: cannot go on to ${nxt}`);
      const stood = new Set([E, ...leg.stations.slice(0, i).map(([q]) => q), ...gaps]);
      let answered = false;
      for (const m of mine) {
        const after = apply(b, m);
        if (answer && attacked(after, m.from === qsq ? m.to : qsq)) continue;   // the queen is lost
        if (m.from !== qsq) {
          if (flip(me, m)) { answered = true; continue; }
          const bad = waiting(me, m);
          if (bad) { note(`${tag}: ${bad}`); continue; }
          visit(after, qsq, i, `${me}:${m.from}-${m.to}`);
          answered = true;
          continue;
        }
        if (m.to === nxt && m.cap === (nkind === 'del')) { visit(after, m.to, i + 1, `Q${m.cap ? 'x' : '-'}${m.to}`); answered = true; continue; }
        if (!m.cap && (m.to === home || freed.has(m.to) || far.has(m.to))) { answered = true; continue; }
        if (cleanCapture(after, other, m.to)) continue;
        if (legal(after, other).some(r => r.endsWith(`x${m.to}`))) { if (!errs.answerable.includes(m.to)) errs.answerable.push(m.to); continue; }
        // (a piece on a square the queen has stood on has pushed in there)
        if (stood.has(m.to)) { visit(after, m.to, i, `Q${m.cap ? 'x' : '-'}${m.to}`); answered = true; continue; }
        note(`${tag}: ${m.cap ? 'x' : '-'}${m.to} does not lose the queen`);
      }
      if (answer && !answered) note(`${tag}: no answer`);
    }
  }
  return errs;
}

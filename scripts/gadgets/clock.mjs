/**
 * The clocks (docs/PSPACE-PLAN.md, "Clocks"). Once one queen of a merged controller has left,
 * the other steps onto the clock square E and runs its side's clock from there: a leg out of the
 * controller, with the first pieces of its delay line on it, that runs on into plain wall. Black's
 * clock leaves E upwards, through White's wall; White's leaves it downwards, through Black's.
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
 * The clock's progress, explored. From the clock queen on E with the other queen gone (set only
 * for Black's clock: C only leaves a set controller), the queen goes on station by station, then
 * on down the rest of its line (off the board here: gone on). Meanwhile the other side may push
 * pawns into squares that have been emptied (a square that is not empty with both queens at
 * home), in any order and as often as it can; those positions are followed too. In every position:
 * - the clock queen is safe, also from the other queen standing on one of `watchers[state]` (and
 *   so cannot take it there: two queens see each other alike); but where a push attacks it, its
 *   side moves next;
 * - it can go on: take the next delay piece, stop on the next corner, or slide on into the rest;
 * - the other side has no capture and no other move;
 * - the clock side moves only its queen and pawns that push into emptied squares (and, unset,
 *   White's flip pawn). The queen's other moves lose it at once, unless they go back to a square
 *   it has stood on or home, take a piece of `gaps`, go to a square the other queen guarded from
 *   home (a released queen's extra moves, inside the controller, `checkControllerV`'s), or run on
 *   into the leg's rest from index `upTo` on. Those only cost the clock side tempo, so they are not
 *   followed (docs/PSPACE-PLAN.md, "Clocks").
 * Returns the errors, with `answerable` (squares where the other side's capture of the queen can
 * be answered), `positions` (how many were explored) and `path` (the moves to the first error).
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
  const n = leg.stations.length;
  const name = side === 'b' ? "Black's clock" : "White's clock", oname = other === 'w' ? 'White' : 'Black';
  for (const stn of states) {
    const base = variant(rows, stn === 'set' ? { [p0]: '.', [p1]: 'P' } : {});
    // squares the other queen guards from home: only its leaving has made them safe
    const freed = new Set([otherHome, ...legal(base, other).map(parseMove).filter(m => m.from === otherHome && !m.cap).map(m => m.to)]);
    const flip = (who, m) => who === 'w' && stn === 'unset' && m.from === p0 && m.to === p1 && !m.cap;
    const vacatedOf = (b) => {
      const out = [];
      for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) if (base[N - 1 - y][x] !== '.' && b[N - 1 - y][x] === '.') out.push(`${x},${y}`);
      return out;
    };
    const attacked = (b, qsq) => qsq !== null && legal(b, other).some(r => r.endsWith(`x${qsq}`));
    // i: 0 the queen on E, k on the k-th station, n + 1 gone on; answer: a push has just attacked
    // the queen, and its side moves next
    const seen = new Set(), queue = [];
    let cur = [];
    const visit = (b, i, mv, answer = false) => {
      const id = `${b.join('')}|${i}|${answer}`;
      if (!seen.has(id)) { seen.add(id); queue.push([b, i, mv ? [...cur, mv] : [], answer]); }
    };
    visit(variant(base, { [home]: '.', [otherHome]: '.', [E]: qch }), 0, null);
    while (queue.length) {
      if (seen.size > maxPositions) { note(`${name}, ${stn}: more than ${maxPositions} positions`); break; }
      const [b, i, pth, answer] = queue.shift();
      cur = pth; path = pth;
      errs.positions++;
      const qsq = i === 0 ? E : i <= n ? leg.stations[i - 1][0] : null;
      const tag = `${name}, ${stn}, ${qsq ? `the queen on ${qsq}` : 'the queen gone on'}${answer ? ', attacked' : ''}`;
      const vac = vacatedOf(b);
      // any move but the clock queen's: only a pawn's, into a square that has been emptied
      const waiting = (who, m) => {
        if (flip(who, m)) return null;
        if (m.cap || !via(m.from, m.to, vac)) return `${m.from}${m.cap ? 'x' : '-'}${m.to}`;
        if (!'Pp'.includes(at(b, m.from))) return `${m.from}-${m.to}, a waiting move that can be repeated`;
        return null;
      };
      if (!answer) {
        if (qsq) {
          if (attacked(b, qsq)) note(`${tag}: not safe`);
          for (const w of watchers[stn] ?? []) {
            if (at(b, w) === '.' && attacked(variant(b, { [w]: och }), qsq)) note(`${tag}: not safe from the other queen on ${w}`);
          }
        }
        for (const m of legal(b, other).map(parseMove)) {
          if (qsq && m.cap && m.to === qsq) continue;
          const bad = waiting(other, m);
          if (bad) { note(`${tag}: ${oname} ${bad}`); continue; }
          if (flip(other, m)) continue;
          const after = apply(b, m);
          visit(after, i, `${oname[0]}:${m.from}-${m.to}`, attacked(after, qsq));
        }
      }
      const mine = legal(b, me).map(parseMove);
      for (const m of mine) {
        if (m.from === qsq) continue;
        const bad = waiting(me, m);
        if (bad) note(`${tag}: ${bad}`);
      }
      if (!qsq) continue;
      // on: to the next station, or (from the last) on down the rest of its line
      const [onto, kind] = i < n ? leg.stations[i] : [leg.rest[0], 'run'];
      const forward = (m) => m.from === qsq && m.to === onto && m.cap === (kind === 'del');
      const fm = mine.find(forward);
      if (fm) visit(i < n ? apply(b, fm) : variant(b, { [qsq]: '.' }), i + 1, i < n ? `${qch.toUpperCase()}${fm.cap ? 'x' : '-'}${fm.to}` : 'on');
      else if (onto) note(`${tag}: cannot go on to ${onto}`);
      const stood = new Set([E, ...leg.stations.slice(0, Math.max(0, i - 1)).map(([q]) => q)]);
      for (const m of mine) {
        if (m.from !== qsq || (i < n && forward(m))) continue;
        // (stopping on the rest of its line is lost but far out, where the line meets plain wall)
        if (m.cap ? gaps.includes(m.to) : (m.to === home || stood.has(m.to) || freed.has(m.to) || far.has(m.to))) continue;
        const after = apply(b, m);
        if (cleanCapture(after, other, m.to)) continue;
        if (legal(after, other).some(r => r.endsWith(`x${m.to}`))) { if (!errs.answerable.includes(m.to)) errs.answerable.push(m.to); continue; }
        note(`${tag}: ${m.cap ? 'x' : '-'}${m.to} does not lose the queen`);
      }
    }
  }
  return errs;
}

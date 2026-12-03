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
import { CONTROLLER_CFILE_LEG, CONTROLLER_PARTED_LAYOUT, CONTROLLER_V_LEGS, checkControllerV, legal, variant } from './controller.mjs';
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
 * squares where the queen stops, in order: [square, 'del' | 'corner' | 'stop']. A fourth field
 * 's' ('d:K:D:s') makes the last square slid past an optional stop: the queen may wait there, or
 * slide past it onto the first delay piece; with D = 0 the segment then ends on that stop and the
 * leg goes on in the same direction instead of turning.
 */
export function clockLeg(L, N, spec) {
  const segs = typeof spec === 'string'
    ? spec.split('/').map(t => { const [d, k, n, f] = t.split(':'); return [sqOf(d), +k, +n, f === 's']; })
    : spec;
  const pass = [], stations = [];
  let rest = [], pos = L.E;
  segs.forEach(([d, K, D, stop], j) => {
    const line = [];
    for (let [x, y] = [pos[0] + d[0], pos[1] + d[1]]; x >= 0 && y >= 0 && x < N && y < N; x += d[0], y += d[1]) line.push(key([x, y]));
    // the squares slid past, the last of them an optional stop with 's'
    const slide = (sqs) => {
      if (stop && sqs.length) { pass.push(...sqs.slice(0, -1)); stations.push([sqs[sqs.length - 1], 'stop']); } else pass.push(...sqs);
    };
    if (j === segs.length - 1) {
      slide(line.slice(0, K));
      stations.push(...line.slice(K, K + D).map(q => [q, 'del']));
      rest = line.slice(K + D);
    } else {
      if (K + D < 1) throw new Error('a segment that turns needs a square to turn on');
      if (D) {
        slide(line.slice(0, K));
        stations.push(...line.slice(K, K + D).map(q => [q, 'del']));
      } else {
        pass.push(...line.slice(0, K - 1));
        stations.push([line[K - 1], stop ? 'stop' : 'corner']);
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
 *   it has stood on (also taking a pawn the other side has pushed there) or home, take a piece of
 *   `gaps`, go to a square the other queen guarded from home (a released queen's extra moves,
 *   inside the controller, `checkControllerV`'s), or run on into the leg's rest from index `upTo`
 *   on. Those only cost the clock side tempo, so they are not followed (docs/PSPACE-PLAN.md,
 *   "Clocks").
 * Returns the errors, with `answerable` (squares where the other side's capture of the queen can
 * be answered), `positions` (how many were explored) and `path` (the moves to the first error).
 * On a board with other gadgets, `ignore(move)` leaves out the moves those already have (`legal`'s
 * strings), and positions are told apart by the squares where they differ from the start.
 */
export function exploreClock(rows, L, side, leg, { watchers = {}, gaps = [], upTo = Infinity, states = side === 'b' ? ['set'] : ['unset', 'set'], maxPositions = 20000, ignore = () => false } = {}) {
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
    // (only the rows that differ from the start are compared: a row the moves left alone is the same string)
    const diff = (b, f) => {
      for (let r = 0; r < N; r++) if (b[r] !== base[r]) for (let x = 0; x < N; x++) if (b[r][x] !== base[r][x]) f(x, N - 1 - r, b[r][x]);
    };
    const vacatedOf = (b) => {
      const out = [];
      diff(b, (x, y, p) => { if (p === '.') out.push(`${x},${y}`); });
      return out;
    };
    const attacked = (b, qsq) => qsq !== null && legal(b, other).some(r => r.endsWith(`x${qsq}`));
    // i: 0 the queen on E, k on the k-th station, n + 1 gone on; answer: a push has just attacked
    // the queen, and its side moves next
    const seen = new Set(), queue = [];
    let cur = [];
    const visit = (b, i, mv, answer = false) => {
      const d = [];
      diff(b, (x, y, p) => d.push(`${x},${y}${p}`));
      const id = `${d.join(' ')}|${i}|${answer}`;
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
        for (const m of legal(b, other).filter(m => !ignore(m)).map(parseMove)) {
          if (qsq && m.cap && m.to === qsq) continue;
          const bad = waiting(other, m);
          if (bad) { note(`${tag}: ${oname} ${bad}`); continue; }
          if (flip(other, m)) continue;
          const after = apply(b, m);
          visit(after, i, `${oname[0]}:${m.from}-${m.to}`, attacked(after, qsq));
        }
      }
      const mine = legal(b, me).filter(m => !ignore(m)).map(parseMove);
      for (const m of mine) {
        if (m.from === qsq) continue;
        const bad = waiting(me, m);
        if (bad) note(`${tag}: ${bad}`);
      }
      if (!qsq) continue;
      // on: to the next station, or (from the last) on down the rest of its line; an optional
      // stop may be slid past, onto the station after it
      let j = i;
      while (j < n && leg.stations[j][1] === 'stop') j++;
      const [onto, kind] = j < n ? leg.stations[j] : [leg.rest[0], 'run'];
      const forward = (m) => m.from === qsq && m.to === onto && m.cap === (kind === 'del');
      const fm = mine.find(forward);
      if (fm) visit(j < n ? apply(b, fm) : variant(b, { [qsq]: '.' }), j + 1, j < n ? `${qch.toUpperCase()}${fm.cap ? 'x' : '-'}${fm.to}` : 'on');
      else if (onto) note(`${tag}: cannot go on to ${onto}`);
      // the optional stops on the way: lost there, or followed as a station
      const stops = new Map(leg.stations.slice(i, j).map(([q], t) => [q, i + t]));
      const stood = new Set([E, ...leg.stations.slice(0, Math.max(0, i - 1)).map(([q]) => q)]);
      for (const m of mine) {
        if (m.from !== qsq || (j < n && forward(m))) continue;
        if (stops.has(m.to) && !m.cap) {
          const after = apply(b, m);
          if (cleanCapture(after, other, m.to)) continue;
          if (attacked(after, m.to)) { if (!errs.answerable.includes(m.to)) errs.answerable.push(m.to); continue; }
          visit(after, stops.get(m.to) + 1, `${qch.toUpperCase()}-${m.to}`);
          continue;
        }
        // (stopping on the rest of its line is lost but far out, where the line meets plain wall)
        if (m.cap ? (gaps.includes(m.to) || stood.has(m.to)) : (m.to === home || stood.has(m.to) || freed.has(m.to) || far.has(m.to))) continue;
        const after = apply(b, m);
        if (cleanCapture(after, other, m.to)) continue;
        if (legal(after, other).some(r => r.endsWith(`x${m.to}`))) { if (!errs.answerable.includes(m.to)) errs.answerable.push(m.to); continue; }
        note(`${tag}: ${m.cap ? 'x' : '-'}${m.to} does not lose the queen`);
      }
    }
  }
  return errs;
}

/**
 * Where the other queen may stand once it has left, by clock and state: its exit and the stops of
 * its routes. Black's clock runs once C has gone, from p0 down to its turn; White's once Q has
 * gone, by eF and the not-v stop (unset) or by eT, the v stop and the v corner (set).
 */
export function clockWatchers(L = CONTROLLER_PARTED_LAYOUT) {
  const { notV, v } = CONTROLLER_V_LEGS;
  return {
    b: { set: [key(L.p0), CONTROLLER_CFILE_LEG.stop] },
    w: { unset: [key(L.eF), notV.stop], set: [key(L.eT), v.stop, v.corner] },
  };
}

/** The first index of a leg's rest within `m` squares of the edge of an N x N board: past it the queen runs on. */
export function runsOff(leg, N, m = 2) {
  const i = leg.rest.findIndex(q => { const [x, y] = sqOf(q); return x < m - 1 || y < m || x > N - m || y > N - 1 - m; });
  return i < 0 ? Infinity : i;
}

/**
 * Engine check of a controller with both clock legs (`legs`: side -> { spec, gaps }): every
 * position of each clock's progress (`exploreClock`), and everything `checkControllerV` checks,
 * with the clocks' first stops replaced by their legs. Returns the errors, with `answerable` (by
 * side) and `positions` (by side).
 */
export function checkClocks({ rows, legs, quiet = false }) {
  const L = CONTROLLER_PARTED_LAYOUT, N = rows.length, W = clockWatchers(L);
  const r = [];
  r.answerable = {};
  r.positions = {};
  for (const [side, { spec, gaps = [] }] of Object.entries(legs)) {
    const leg = clockLeg(L, N, spec);
    const errs = exploreClock(rows, L, side, leg, { watchers: W[side], gaps, upTo: runsOff(leg, N) });
    r.push(...errs);
    r.answerable[side] = errs.answerable;
    r.positions[side] = errs.positions;
  }
  const legged = Object.keys(legs).map(s => (s === 'b' ? 'blackClock' : 'whiteClock'));
  r.push(...checkControllerV({ quiet: true, rows, legged }));
  if (!quiet) {
    console.log(r.length ? r.join('\n') : `the clocks: every position of each clock's progress holds (${Object.entries(r.positions).map(([s, n]) => `${s === 'b' ? 'Black' : 'White'} ${n}`).join(', ')} positions; answerable ${Object.entries(r.answerable).map(([s, a]) => `${s === 'b' ? 'Black' : 'White'} ${a.join(' ') || '-'}`).join(', ')}), and the controller's scenarios hold`);
  }
  return r;
}

/**
 * `CONTROLLER_V_ROWS` with both clocks' legs, 30 x 30 (`merged_controller.py --bclock 1,1:0:1
 * --bgap 13,10 --wclock 0,-1:0:1/1,-1:0:1 --pushes 1`). Black's queen takes the gap's pawn on
 * (14,9) and runs on up x - y = 5; White's takes (13,7) and (14,6) and runs on down x + y = 20.
 * Both legs are diagonals of the checkerboard's kind, like the v channel: under Black's leg black
 * pawns, beside them White's pawns that take on it, then a seam of bishops (z3 was given the v
 * channel's band to start from), and the mirror image over White's. A leg of the solid kind, white
 * bishops under it as in `DELAY_UP`, cannot leave E (docs/PSPACE-PLAN.md, "Clocks").
 */
export const CONTROLLER_CLOCK_ROWS = [
  'KPPPPPPPPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.P.BPP.PRRRRPPPPP',
  'PPPPPPPPPPPPP.PBPRP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPP.',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPP.p',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPP.pP',
  'PPPPPPPPPPPPP.P.PPP.PRRBP..pP.',
  'PPPPPPPPPPPPP.PBPPp.PRRPP.pPpB',
  'PPPPPPPPPPPPP.PRPpP.PPPP.pP.P.',
  'PPPBP.PRPPBPP.PBpP.p.PP.pPpBPB',
  'PPPRPBpPRBRBP.P.P.pPpP.pP.P.PP',
  'PPPBP.B.BRRRP.P..pP.P.pPpBPBPP',
  'PPPBRBPBRRPPP...pPp..pP.P.PPPP',
  'PPPPPRPRRRRPP...PpP.pPpBPBPPPP',
  'PPPRBBRPBRRP..p.pP.pP.P.PPPPPP',
  'PPPPBRBPPRP..pPpP.pPpBPBRPPPPP',
  'pppPPPRBPPPP.p.P.pPbPpBpPppppp',
  'ppp.PRBPRP.Q.Pp.pPbPpPbPpppppp',
  'ppp.PPBPP.p...P.PpBbPbrprppppp',
  'ppp.PRPP.prpq.Pp.PbBp.pppppppp',
  'ppp.PRP.pprp.p.P.pBpPbpppppppp',
  'ppp.PRP.pbpppPpPpPpPprpppppppp',
  'ppppPRP.p.prp.p.PpPbpbpppppppp',
  'ppprpPP.pppppbPp.Pp.p.pppppppp',
  'ppppppp.prbbrrbpp.PpPbpbpppppp',
  'ppprpbp.ppbbbrprpp.Pp.p.pppppp',
  'pppppppppppppppppppppppppppppp',
  'kppppppppppppppppppppppppppppp',
];

/** The legs of `CONTROLLER_CLOCK_ROWS`, for `checkClocks`: Black's queen may also take the pawn on (13,10) for free. */
export const CONTROLLER_CLOCK_LEGS = { b: { spec: '1,1:0:1', gaps: ['13,10'] }, w: { spec: '0,-1:0:1/1,-1:0:1' } };

export function check({ quiet = false } = {}) {
  return checkClocks({ rows: CONTROLLER_CLOCK_ROWS, legs: CONTROLLER_CLOCK_LEGS, quiet });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (check().length) process.exitCode = 1;
}

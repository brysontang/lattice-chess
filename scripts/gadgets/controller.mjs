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

/**
 * The board with some squares changed: `over` maps "x,y" to a piece letter or '.'. A board from
 * `track` stays tracked: the result carries its differences from the same board.
 */
export function variant(rows, over) {
  const N = rows.length;
  // only the rows that change are rebuilt: the others stay the same strings, which keeps big boards
  // cheap to copy and lets fastboard.mjs see at once which rows differ from a board it knows
  const out = rows.slice(), ref = rows.ref, diff = ref ? new Map(rows.diff) : null;
  for (const [k, v] of Object.entries(over)) {
    const [x, y] = k.split(',').map(Number);
    const r = N - 1 - y;
    out[r] = out[r].slice(0, x) + v + out[r].slice(x + 1);
    if (diff) {
      if (ref[r][x] === v) diff.delete(y * N + x);
      else diff.set(y * N + x, v);
    }
  }
  if (ref) Object.assign(out, { ref, diff });
  return out;
}

/**
 * A copy of `rows` that keeps, through `variant`, its differences from `rows`: on a big board a
 * search can then key its positions by those alone (`diffId` in altar.mjs) and the fast engine
 * loads them without comparing rows.
 */
export function track(rows) {
  if (rows.ref) return rows;
  return Object.assign(rows.slice(), { ref: rows, diff: new Map() });
}

/**
 * Sorted legal moves of the side to move, as "Pa,b-c,d" / "Pa,bxc,d"; with `keep`, only those it
 * accepts (the fast engine then tests only those for leaving the king in check).
 */
export function legal(rows, turn, keep = null) {
  const N = rows.length;
  const g = load(rows, turn, { scratch: true });
  const sq = (i) => `${i % N},${Math.floor(i / N)}`;
  const name = (m) => `${m.piece.code}${sq(m.from)}${m.captured ? 'x' : '-'}${sq(m.to)}`;
  if (!keep) return g.generateLegalMoves().map(name).sort();
  if (typeof g.isLegal !== 'function') return g.generateLegalMoves().map(name).filter(keep).sort();
  const out = [];
  for (const m of g.generatePseudoLegalMoves()) {
    const s = name(m);
    if (keep(s) && g.isLegal(m)) out.push(s);
  }
  return out.sort();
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

/**
 * The best controller so far (15x15), found by
 *   merged_controller.py 1,-3 0,-1 2,-3 --captures --relaxed --channels --margin 4
 * White's flip pawn on (7,7); Black's queen Q at (8,4) climbs its file to the exits eT = (8,8) and
 * eF = (8,9); White's queen C at (7,6), under the pawn, leaves by (7,7) once the pawn has pushed;
 * both attack the clock square E = (9,4). It meets every requirement of checkMerged with
 * `relaxed`, `captures` and `channels`. Two stray squares, (9,5) for Q and (9,6) for C, are
 * punished by a pawn the other side can take back (a queen for a pawn), and the first channel
 * squares are not yet safe from the queen released onto E: channel isolation is still open.
 */
export const CONTROLLER_ROWS = [
  'PPPPPPPPPPPPPPK',
  'PPPPPPPPPPPPPPP',
  'PPPRRRRRRBBRBBP',
  'PPPBPPNPPPPPBPP',
  'PPP.PRRPP.pP.PP',
  'PPP.PPPP..pppPP',
  'PPPp.p....pbrpP',
  'pppPbP.P..pbrpp',
  'pppbpppQ..p.pbp',
  'pppbrrpp..P.p.p',
  'ppp.bnrpq.PpPbp',
  'pppnrrnpp.pBp.p',
  'pppnrrrrrbPbP.p',
  'ppppppppppppppp',
  'kpppppppppppppp',
];
export const CONTROLLER_LAYOUT = { p0: [7, 7], p1: [7, 8], eT: [8, 8], eF: [8, 9], h: [8, 4], c: [7, 6], E: [9, 4] };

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
 * the queens vacated. With `captures`, a queen at home may also capture a wall piece. Either way,
 * a queen that strays at home must be lost at once, to a capture the other side cannot answer by
 * recapturing; with `clean: false`, a capture that can be answered is only listed in
 * `result.notes`. With `channels`, the literal channels, the detour and both clocks must have room
 * to leave the controller (the squares found are in `result.exits`); with `isolated` (the
 * default), those squares must also be safe from the other queen once it is released.
 */
export function checkMerged(rows, L, { relaxed = false, captures = false, clean: needClean = true, channels = false, isolated = true, constant = false } = {}) {
  const { p0, p1, eT, eF, h, c, E } = L;
  const errs = [];
  errs.notes = [];
  const fail = (s) => errs.push(s);
  const capOn = (over, turn, sq) => moves(over, turn).some(m => m.cap && m.to === sq);
  // a stray queen must be lost at once; with clean: false an answerable capture is only noted
  const lost = (over, turn, sq, what) => {
    if (clean(over, turn, sq)) return;
    if (!needClean && capOn(over, turn, sq)) errs.notes.push(`${what}: captured, but the capture can be answered`);
    else fail(`${what} is not lost at once`);
  };
  const U = {}, S = { [key(p0)]: '.', [key(p1)]: 'P' };
  const withQ = (st, q) => ({ ...st, [key(h)]: '.', ...(q ? { [key(q)]: 'q' } : {}) });
  const withC = (st, cc) => ({ ...st, [key(c)]: '.', ...(cc ? { [key(cc)]: 'Q' } : {}) });
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parseMove);
  const clean = (over, turn, sq) => cleanCapture(variant(rows, over), turn, sq);
  // constant: the flip pawn can never push (docs/PSPACE-PLAN.md, "The constant must be unset"), so
  // only the unset state is checked, and no pawn may move at all
  for (const [name, st, F, safe, guarded] of [['unset', U, p0, eF, eT], ['set', S, p1, eT, eF]].slice(0, constant ? 1 : 2)) {
    // home, Black to move: only Q moves; every square but the safe exit loses it at once
    const bm = moves(st, 'b');
    for (const m of bm) {
      if (m.from !== key(h) || (m.cap && !captures)) fail(`${name}, home: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
      else if (m.to !== key(safe)) lost(withQ(st, sqOf(m.to)), 'w', m.to, `${name}, home: Q on ${m.to}`);
    }
    for (const t of [eT, eF, E]) if (!bm.some(m => m.from === key(h) && m.to === key(t))) fail(`${name}, home: Q cannot reach ${key(t)}`);
    // home, White to move: only C and the flip pawn move; every square but C's open exit loses C
    const wm = moves(st, 'w');
    for (const m of wm) {
      if (m.from === key(F)) { if (constant || !(name === 'unset' && m.to === key(p1))) fail(`${name}, home: pawn ${m.from}-${m.to}`); continue; }
      if (m.from !== key(c) || (m.cap && !captures)) fail(`${name}, home: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
      else if (!(name === 'set' && m.to === key(p0))) lost(withC(st, sqOf(m.to)), 'b', m.to, `${name}, home: C on ${m.to}`);
    }
    if (!wm.some(m => m.from === key(c) && m.to === key(E))) fail(`${name}, home: C cannot reach E`);
    if (name === 'set' && !wm.some(m => m.from === key(c) && m.to === key(p0))) fail('set, home: C cannot leave by p0');
    if (name === 'unset' && !constant && !wm.some(m => m.from === key(p0) && m.to === key(p1))) fail('unset, home: no flip');
    // the exits
    lost(withQ(st, guarded), 'w', key(guarded), `${name}: Q on the guarded exit`);
    const o = withQ(st, safe);
    const wm2 = moves(o, 'w');
    // once a queen has left, a queen may still capture, but only where it is lost at once
    // (with clean: false, a capture the other side can answer is only noted)
    const losing = (over, m, piece, turn) => {
      const after = { ...over, [m.from]: '.', [m.to]: piece };
      if (clean(after, turn, m.to)) return true;
      if (!needClean && capOn(after, turn, m.to)) { errs.notes.push(`${name}: the departed queen's capture ${m.from}x${m.to} can be answered`); return true; }
      return false;
    };
    for (const m of wm2) {
      if (m.cap && !(m.from === key(c) && losing(o, m, 'Q', 'b'))) fail(`${name}, Q on the safe exit: White captures ${m.from}x${m.to}`);
      else if (m.cap) continue;
      else if (m.from !== key(c) && m.from !== key(F) && !(relaxed && via(m.from, m.to, [key(h)]))) fail(`${name}, Q on the safe exit: White ${m.from}-${m.to}`);
    }
    if (!wm2.some(m => m.from === key(c) && m.to === key(E))) fail(`${name}, Q on the safe exit: C cannot take E`);
    const o2 = withC(withQ(st, safe), E);
    for (const m of moves(o2, 'b')) {
      // set: Q on eT stands next to the pushed pawn and may take it, which only costs Black a tempo
      if (m.cap && !(name === 'set' && m.to === key(p1)) && !(m.from === key(safe) && losing(o2, m, 'q', 'w')))
        fail(`${name}, Q out, C on E: Black captures ${m.from}x${m.to}`);
      else if (m.cap) continue;
      else if (m.from !== key(safe) && !(relaxed && via(m.from, m.to, [key(h), key(c)]))) fail(`${name}, Q out, C on E: Black ${m.from}-${m.to}`);
    }
    lost(withC(st, E), 'b', key(E), `${name}: C on E early`);
  }
  if (constant) return errs;
  // set: C leaves by p0; then Q takes E and nothing captures it there
  const o3 = withC(S, p0);
  const bm = moves(o3, 'b');
  for (const m of bm) {
    if (m.cap) {
      const after = { ...o3, [key(h)]: '.', [m.to]: 'q' };
      if (m.from === key(h) && clean(after, 'w', m.to)) continue;
      if (m.from === key(h) && !needClean && capOn(after, 'w', m.to)) { errs.notes.push(`set, C on p0: Q's capture ${m.from}x${m.to} can be answered`); continue; }
      fail(`set, C on p0: Black captures ${m.from}x${m.to}`);
      continue;
    }
    else if (m.from !== key(h) && !(relaxed && via(m.from, m.to, [key(c)]))) fail(`set, C on p0: Black ${m.from}-${m.to}`);
  }
  if (!bm.some(m => m.from === key(h) && m.to === key(E))) fail('set, C on p0: Q cannot take E');
  for (const m of moves(withQ(withC(S, null), E), 'w')) {
    if (m.cap || !(relaxed && via(m.from, m.to, [key(h), key(c)]))) fail(`set, C gone, Q on E: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`);
  }
  if (channels) errs.exits = channelExits(rows, L, moves, withQ, withC, U, S, fail, isolated);
  return errs;
}

// Room for the channels and clocks to leave the controller: quiet moves to empty squares that
// the other side cannot capture at once (scripts/design/merged_controller.py, --channels).
function channelExits(rows, L, moves, withQ, withC, U, S, fail, isolated) {
  const { eT, eF, h, c, E, p0 } = L;
  const quiet = (over, turn, from) => moves(over, turn).filter(m => m.from === from && !m.cap).map(m => m.to);
  const safe = (over, turn, sq) => !moves(over, turn).some(m => m.cap && m.to === sq);
  const qOn = (st, sq) => withQ(st, sqOf(sq)), cOn = (st, sq) => withC(st, sqOf(sq));
  const home = new Set([...quiet(U, 'b', key(h)), ...quiet(S, 'b', key(h))]);
  const fromEF = quiet(withQ(U, eF), 'b', key(eF)), fromET = quiet(withQ(S, eT), 'b', key(eT));
  const out = {};
  // Q's not-v channel leaves eF, and Q cannot get there from home or from eT in one move
  // with `isolated`, every channel square must also be safe once the other queen is on E
  const qOnCE = (st, sq) => (isolated ? withC(qOn(st, sq), E) : qOn(st, sq));
  out.notV = fromEF.filter(t => safe(qOn(U, t), 'w', t) && safe(qOnCE(U, t), 'w', t) && !home.has(t) && !fromET.includes(t));
  // the detour (set): eT, then x, then a first square of the not-v channel
  out.detour = [];
  for (const x of fromET) {
    if (!safe(qOn(S, x), 'w', x) || !safe(qOnCE(S, x), 'w', x)) continue;
    for (const t of quiet(qOn(S, x), 'b', x)) if (out.notV.includes(t) && safe(qOn(S, t), 'w', t) && safe(qOnCE(S, t), 'w', t)) out.detour.push([x, t]);
  }
  // Q's v channel leaves eT, and cannot be reached from home or from eF in one move
  out.v = fromET.filter(t => safe(qOn(S, t), 'w', t) && safe(qOnCE(S, t), 'w', t) && !home.has(t) && !fromEF.includes(t));
  // C's channel leaves p0 once the pawn has pushed, and cannot be reached from home
  const cHome = new Set([...quiet(U, 'w', key(c)), ...quiet(S, 'w', key(c)), key(c)]);
  out.C = quiet(withC(S, p0), 'w', key(p0)).filter(t => safe(cOn(S, t), 'b', t) && (!isolated || safe(withQ(cOn(S, t), E), 'b', t)) && !cHome.has(t));
  // the clocks leave E: White's once Q has gone, Black's once C has gone
  for (const [name, st] of [['unset', U], ['set', S]]) {
    const sf = name === 'unset' ? eF : eT;
    out[`whiteClock ${name}`] = quiet(withC(withQ(st, null), E), 'w', key(E)).filter(t => safe(cOn(withQ(st, null), t), 'b', t) && (!isolated || safe(cOn(withQ(st, sf), t), 'b', t)));
    out[`blackClock ${name}`] = quiet(withQ(withC(st, null), E), 'b', key(E)).filter(t => safe(qOn(withC(st, null), t), 'w', t));
  }
  // the controller's own squares do not count as room to leave it
  const core = new Set([p0, L.p1, eT, eF, h, c, E].map(key));
  for (const [k2, v] of Object.entries(out)) {
    out[k2] = v.filter(t => !(Array.isArray(t) ? t.some(u => core.has(u)) : core.has(t)));
    if (!out[k2].length) fail(`no room for ${k2}`);
  }
  return out;
}

/** Engine check of CONTROLLER_ROWS; prints the notes and the exits found. */
export function checkController({ quiet = false } = {}) {
  const r = checkMerged(CONTROLLER_ROWS, CONTROLLER_LAYOUT, { relaxed: true, captures: true, clean: false, channels: true, isolated: false });
  if (!quiet) {
    console.log(r.length ? r.join('\n') : 'controller: every scenario holds');
    for (const n of r.notes) console.log('note: ' + n);
    for (const [k, v] of Object.entries(r.exits || {})) console.log(`exit ${k}: ${v.map(t => [].concat(t).join(' -> ')).join(', ')}`);
  }
  return r;
}

/**
 * The same layout with its channels isolated (docs/PSPACE-PLAN.md, "Next steps", 1): found by
 * scripts/design/merged_controller.py 1,-3 0,-1 2,-3 --relaxed --captures --runs 5 --global.
 * Each channel leaves its exit in a straight run, through squares where a queen would be lost, to a
 * first stop that is safe also from the queen released onto the clock square, in the directions of
 * the plan's global layout: Q's two channels and Black's clock go up, C's channel and White's clock
 * go down.
 */
export const CONTROLLER_GLOBAL_ROWS = [
  'PPPPPPPPPPPPPPK',
  'PPPPPPPPPPPPPPP',
  'P.BRNRRBRP...PP',
  'PNNRNRPPPP....P',
  'PPPBRPPPP..p..P',
  'PPNRBPPP..pPp.P',
  'PRPRBPP...p.P.P',
  'pPRPPPPP.pPpP.p',
  'p.PPPP.Q.PpPp.p',
  'ppPp..p...P.P.p',
  'ppbPpprpq.Pp.pp',
  'pbrbrbrb.p.Pppp',
  'p.brbrb.bPpppbp',
  'ppppppppppppppp',
  'kpppppppppppppp',
];

/**
 * First stops of the channels and clocks as straight runs of at most K squares (see above): for each
 * channel, the squares where its queen can stop first. Q's not-v channel leaves eF and its v channel
 * eT (upward); C's leaves p0 (downward); the clocks leave E, White's downward and Black's upward.
 * A stop must be empty, safe for its queen also once the other queen is on E, and out of reach of
 * the queen's home (and of the other exit) in one move.
 */
export function runStops(rows, L, K = 5) {
  const N = rows.length;
  const parseM = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parseM);
  const U = {}, S = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const withQ = (st, q) => ({ ...st, [key(L.h)]: '.', ...(q ? { [q]: 'q' } : {}) });
  const withC = (st, cc) => ({ ...st, [key(L.c)]: '.', ...(cc ? { [cc]: 'Q' } : {}) });
  const attacked = (over, by, sq) => moves(over, by).some(m => m.cap && m.to === sq);
  const reach = (over, side, f, t) => moves(over, side).some(m => m.from === f && m.to === t && !m.cap);
  const empty = (sq) => { const [x, y] = sqOf(sq); return rows[N - 1 - y][x] === '.'; };
  const runs = (start, up) => {
    const out = [];
    for (const [dx, dy] of [[1, 1], [0, 1], [-1, 1], [1, -1], [0, -1], [-1, -1]]) {
      if ((dy > 0) !== up) continue;
      let [x, y] = sqOf(start);
      for (let k = 1; k <= K; k++) { x += dx; y += dy; const t = `${x},${y}`; if (x < 0 || y < 0 || x >= N || y >= N || !empty(t)) break; out.push(t); }
    }
    return out;
  };
  const E = key(L.E), h = key(L.h), c = key(L.c), eT = key(L.eT), eF = key(L.eF), p0 = key(L.p0);
  const safeQ = (st, t) => !attacked(withQ(st, t), 'w', t) && !attacked(withC(withQ(st, t), E), 'w', t);
  const out = {
    notV: runs(eF, true).filter(t => reach(withQ(U, eF), 'b', eF, t) && safeQ(U, t) && !reach(U, 'b', h, t) && !reach(S, 'b', h, t) && !reach(withQ(S, eT), 'b', eT, t)),
    v: runs(eT, true).filter(t => reach(withQ(S, eT), 'b', eT, t) && safeQ(S, t) && !reach(U, 'b', h, t) && !reach(S, 'b', h, t) && !reach(withQ(U, eF), 'b', eF, t)),
    C: runs(p0, false).filter(t => reach(withC(S, p0), 'w', p0, t) && !attacked(withC(S, t), 'b', t) && !attacked(withQ(withC(S, t), E), 'b', t) && !reach(U, 'w', c, t) && !reach(S, 'w', c, t)),
  };
  for (const [name, st, sf] of [['unset', U, eF], ['set', S, eT]]) {
    out[`whiteClock ${name}`] = runs(E, false).filter(t => reach(withC(withQ(st, null), E), 'w', E, t) && !attacked(withC(withQ(st, null), t), 'b', t) && !attacked(withC(withQ(st, sf), t), 'b', t));
    out[`blackClock ${name}`] = runs(E, true).filter(t => reach(withQ(withC(st, null), E), 'b', E, t) && !attacked(withQ(withC(st, null), t), 'w', t));
  }
  // the detour (set): from Q's v stops one more move to a not-v stop
  out.detour = out.v.flatMap(x => out.notV.filter(t => reach(withQ(S, x), 'b', x, t)).map(t => [x, t]));
  return out;
}

/** Engine check of CONTROLLER_GLOBAL_ROWS: the controller scenarios, and a first stop for every channel. */
export function checkControllerGlobal({ quiet = false } = {}) {
  const r = checkMerged(CONTROLLER_GLOBAL_ROWS, CONTROLLER_LAYOUT, { relaxed: true, captures: true, clean: false, channels: false });
  const stops = runStops(CONTROLLER_GLOBAL_ROWS, CONTROLLER_LAYOUT);
  for (const [k, v] of Object.entries(stops)) if (!v.length) r.push(`no first stop for ${k}`);
  r.stops = stops;
  if (!quiet) {
    console.log(r.length ? r.join('\n') : 'controller (global layout): every scenario holds');
    for (const [k, v] of Object.entries(stops)) console.log(`first stops ${k}: ${v.map(t => [].concat(t).join(' -> ')).join(', ')}`);
  }
  return r;
}

/**
 * The same controller with its two literal channels parting (docs/PSPACE-PLAN.md, "A tiny
 * instance"), 23 x 23. In plain wall Q's two channels cannot run side by side on neighbouring
 * diagonals, as they leave CONTROLLER_GLOBAL_ROWS. Here the not-v channel stops first on (13,14)
 * and goes on up the file x = 13, and the v channel stops on (14,14) and goes on up its diagonal.
 * z3 found it in two steps: `merged_controller.py 1,-3 0,-1 2,-3 --relaxed --captures --runs 5
 * --global --part 0,1:3 --size 19` (22 minutes), then, moved two squares up and right onto
 * 23 x 23, a repair of the window 15,14,21,20 with both legs open to the edge of the board
 * (`--partopen "2,3:0,1;3,3" --base ... --window 15,14,21,20`, 21 minutes). The not-v file runs
 * on through plain wall. The v leg cannot: z3 keeps black pawns under every one of its squares, so
 * it is a diagonal of the kind the crossing region has (White's wall above, the checkerboard
 * below), and like those it cannot run on into solid White's wall.
 */
export const CONTROLLER_PARTED_ROWS = [
  'KPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPPP.PP',
  'PPPPPPPPPPPPP.PPRPP.pPP',
  'PPPBP.PRPPBPP.PPPP.pP.P',
  'PPPRPBpPRBRBP.PRP.pPp.P',
  'PPPBP.B.BRRRP.PP.pP.p.P',
  'PPPBRBPBRRPPP...pPp.P.P',
  'PPPPPRPRRRRPP...P.P.PBP',
  'PPPRBBRPBRRP..p.PBRBPPP',
  'PPPPBRBPPRP..pP.PRRPPPP',
  'pppPPPRBPPPP.p.pPPRPppp',
  'ppp.pBPPPP.Q.PpPpBP.ppp',
  'ppp.PpPpp.p...P.P.Ppppp',
  'ppp.ppprrbppq.PpPp.pppp',
  'pppbrprppprpp.pBpPppppp',
  'ppp.bbprppbpppPpP.ppppp',
  'pppbrprprb.ppppPppppppp',
  'ppprpprrp.bprpp.ppbpppp',
  'ppppppppppppppppppppppp',
  'ppppppppppppppppppppppp',
  'ppppppppppppppppppppppp',
  'kpppppppppppppppppppppp',
];

export const CONTROLLER_PARTED_LAYOUT = { p0: [11, 11], p1: [11, 12], eT: [12, 12], eF: [12, 13], h: [12, 8], c: [11, 10], E: [13, 8] };

/** The legs past the first stops: the not-v file and the v diagonal, to the top of the board. */
export const CONTROLLER_PARTED_LEGS = {
  notV: { stop: '13,14', leg: ['13,15', '13,16', '13,17', '13,18', '13,19', '13,20'] },
  v: { stop: '14,14', leg: ['15,15', '16,16', '17,17', '18,18', '19,19', '20,20'] },
};

/**
 * Engine check of CONTROLLER_PARTED_ROWS (or `rows`, with its `legs`): every scenario of the
 * merged controller, a first stop for every channel and clock (`runStops`), the two first stops
 * of `legs` among them, and a black queen lost at once on every square of the two legs, in its
 * channel's state, with C at home or on the clock square. Where Black can take back, the square is
 * listed in `answerable` (the queen is lost all the same).
 */
export function checkControllerParted({ quiet = false, rows = CONTROLLER_PARTED_ROWS, legs = CONTROLLER_PARTED_LEGS, legged = [] } = {}) {
  const L = CONTROLLER_PARTED_LAYOUT;
  const r = checkMerged(rows, L, { relaxed: true, captures: true, clean: false, channels: false });
  r.answerable = [];
  const stops = runStops(rows, L);
  // (a clock in `legged` has a leg of its own, which `exploreClock` in clock.mjs checks instead)
  for (const [k, v] of Object.entries(stops)) if (!v.length && !legged.some(n => k.startsWith(n))) r.push(`no first stop for ${k}`);
  for (const [name, { stop }] of Object.entries(legs)) if (!stops[name].includes(stop)) r.push(`${stop} is not a first stop of ${name}`);
  const SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  for (const [name, { leg }] of Object.entries(legs)) {
    for (const s of leg) {
      for (const cE of [false, true]) {
        const over = { ...(name === 'v' ? SET : {}), [key(L.h)]: '.', [s]: 'q', ...(cE ? { [key(L.c)]: '.', [key(L.E)]: 'Q' } : {}) };
        const b = variant(rows, over);
        if (cleanCapture(b, 'w', s)) continue;
        if (legal(b, 'w').map(parseMove).some(m => m.cap && m.to === s)) { if (!r.answerable.includes(s)) r.answerable.push(s); }
        else r.push(`${name} leg: a queen on ${s} is not lost${cE ? ' with C on E' : ''}`);
      }
    }
  }
  if (!quiet) console.log(r.length ? r.join('\n') : 'controller with parting channels: every scenario holds, and both legs are lost');
  return r;
}

/**
 * The parted controller with C's channel turned down a file (docs/PSPACE-PLAN.md, "A tiny
 * instance"), so that it can come into White's region below as the literal channels come into
 * Black's above. C stops first on (7,7), four squares down its diagonal from p0, and turns there
 * down the file x = 7, which runs on to the bottom of the board. The file lies six columns left of
 * White's clock file x = 13 below E, so both can be files of one region. z3 repaired the window
 * 3..12 x 2..10 of CONTROLLER_PARTED_ROWS in 17 minutes (`merged_controller.py 1,-3 0,-1 2,-3
 * --relaxed --captures --runs 5 --global --partopen "2,3:0,1;3,3" --cfile -4,-4 --cguard --size 23
 * --p0 11,11 --base ... --window 3,2,12,10`). It lined the file with white pawns on its left and
 * black pawns on its right, so a queen of either colour is lost on it, and a white pawn on (6,6)
 * keeps a black queen that follows C off the turn. (Turning on (9,9) instead is unsat: the file
 * would cross C's own diagonal from home at (9,8), and nothing can stand on (10,9).)
 */
export const CONTROLLER_CFILE_ROWS = [
  'KPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPPP.PP',
  'PPPPPPPPPPPPP.PPRPP.pPP',
  'PPPBP.PRPPBPP.PPPP.pP.P',
  'PPPRPBpPRBRBP.PRP.pPp.P',
  'PPPBP.B.BRRRP.PP.pP.p.P',
  'PPPBRBPBRRPPP...pPp.P.P',
  'PPPPPRPRRRRPP...P.P.PBP',
  'PPPRBBRPBRRP..p.PBRBPPP',
  'PPPPBRBPPRP..pP.PRRPPPP',
  'pppPPPRBPPPP.p.pPPRPppp',
  'ppp.PRBPPP.Q.PpPpBP.ppp',
  'ppp.PPBP..p...P.P.Ppppp',
  'ppp.PRPP.prpq.PpPp.pppp',
  'ppp.PRP.prbpp.pBpPppppp',
  'ppp.PRP.prpbppPpP.ppppp',
  'ppppPRP.prpbrppPppppppp',
  'ppprpPP.prbbrpp.ppbpppp',
  'ppppppp.pppbrpppppppppp',
  'ppprpbp.ppb.ppppppppppp',
  'ppppppppppppppppppppppp',
  'kpppppppppppppppppppppp',
];

/** C's channel on CONTROLLER_CFILE_ROWS: the first stop, where it turns, and the file below it. */
export const CONTROLLER_CFILE_LEG = { stop: '7,7', leg: ['7,6', '7,5', '7,4', '7,3', '7,2'] };

/**
 * Engine check of CONTROLLER_CFILE_ROWS (or `rows`, with Q's `legs`): everything
 * `checkControllerParted` checks, and once set: the turn is among C's first stops; C is lost at
 * once on every square of its file, with Q at home or on E (where Black's capture can be answered,
 * the square is listed in `answerable`, with Q's); on the turn C is safe, Black can move only Q
 * and White only C, and C only down its file, back up its diagonal or where it is lost; and once C
 * has gone, a black queen on the turn is lost at once and the diagonal ends there.
 */
export function checkControllerCFile({ quiet = false, rows = CONTROLLER_CFILE_ROWS, legs = CONTROLLER_PARTED_LEGS, legged = [] } = {}) {
  const L = CONTROLLER_PARTED_LAYOUT, { stop, leg } = CONTROLLER_CFILE_LEG;
  const r = checkControllerParted({ quiet: true, rows, legs, legged });
  if (!runStops(rows, L).C.includes(stop)) r.push(`${stop} is not a first stop of C`);
  const SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const cAt = (s, qE) => variant(rows, { ...SET, [key(L.c)]: '.', [s]: 'Q', ...(qE ? { [key(L.h)]: '.', [key(L.E)]: 'q' } : {}) });
  for (const s of leg) {
    for (const qE of [false, true]) {
      const b = cAt(s, qE);
      if (cleanCapture(b, 'b', s)) continue;
      if (legal(b, 'b').map(parseMove).some(m => m.cap && m.to === s)) { if (!r.answerable.includes(s)) r.answerable.push(s); }
      else r.push(`C on ${s} is not lost${qE ? ' with Q on E' : ''}`);
    }
  }
  const [sx, sy] = sqOf(stop), [px, py] = L.p0, d = [Math.sign(sx - px), Math.sign(sy - py)];
  const back = [];
  for (let t = [sx - d[0], sy - d[1]]; t[0] >= 0 && t[1] >= 0 && t[0] < rows.length && t[1] < rows.length; t = [t[0] - d[0], t[1] - d[1]]) back.push(key(t));
  const route = new Set([...leg, ...back]);
  for (const qE of [false, true]) {
    const b = cAt(stop, qE), q = qE ? key(L.E) : key(L.h), tag = qE ? ' (Q on E)' : '';
    const bm = legal(b, 'b').map(parseMove);
    if (bm.some(m => m.cap && m.to === stop)) r.push(`C on its turn is not safe${tag}`);
    for (const m of bm) if (m.from !== q) r.push(`C on its turn${tag}: Black ${m.from}-${m.to}`);
    for (const m of legal(b, 'w').map(parseMove)) {
      if (m.from !== stop) { r.push(`C on its turn${tag}: White ${m.from}-${m.to}`); continue; }
      if (!m.cap && route.has(m.to)) continue;
      if (!legal(variant(b, { [stop]: '.', [m.to]: 'Q' }), 'b').map(parseMove).some(x => x.cap && x.to === m.to)) r.push(`C on its turn${tag}: ${m.from}-${m.to} does not lose it`);
    }
  }
  const g = variant(rows, { ...SET, [key(L.c)]: '.', [key(L.h)]: '.', [stop]: 'q' });
  if (!cleanCapture(g, 'w', stop)) r.push(`once C has gone, a black queen on ${stop} is not lost`);
  const past = key([sx + d[0], sy + d[1]]);
  if (rows[rows.length - 1 - (sy + d[1])][sx + d[0]] === '.') r.push(`the diagonal runs on past the turn to ${past}`);
  if (!quiet) console.log(r.length ? r.join('\n') : `controller with C's file: every scenario holds; C's file is lost (answerable on ${r.answerable.join(' ')}) and its turn ${stop} is a stop that a black queen cannot take`);
  return r;
}

/**
 * The controller with both turns (docs/PSPACE-PLAN.md, "A tiny instance", join 3): C's file
 * (`CONTROLLER_CFILE_ROWS`) and the v channel's corner. The v channel runs up its diagonal from
 * eT to a corner stop on (19,19), five squares past its first stop, and turns there up the file
 * x = 19, which runs on to the top of the board; the not-v file x = 13 does too. Both are files of
 * a region whose files lie six apart, and a queen reaches either file's top from its exit in 2
 * moves. z3 repaired the window 15..24 x 14..26 of the 23 x 23 parted controller moved onto
 * 30 x 30 in 47 minutes (`merged_controller.py 1,-3 0,-1 2,-3 --relaxed --captures --runs 5
 * --global --partopen "2,3:0,1;3,3" --vturn 5 --p0 11,11 --base ... --window 15,14,24,26`), and C's
 * window 3..12 x 2..10 was copied in from `CONTROLLER_CFILE_ROWS`. z3 put white pawns under the
 * leg, as before, and black pawns above its last two squares and above the corner. White's pawns
 * take a black queen on the leg (Black's pawns take back on (17,17) and (18,18)), and Black's take a
 * white queen on (17,17), (18,18) and the corner: the corner is a gate that C cannot pass.
 */
export const CONTROLLER_V_ROWS = [
  'KPPPPPPPPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.P.BPP.PRRRRPPPPP',
  'PPPPPPPPPPPPP.PBPRP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.P.PPP.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PBPPp.PPPPPPPPPP',
  'PPPPPPPPPPPPP.PRPpP.PPPPPPPPPP',
  'PPPBP.PRPPBPP.PBpP.p.PPPPPPPPP',
  'PPPRPBpPRBRBP.P.P.pPpPPPPPPPPP',
  'PPPBP.B.BRRRP.P..pP.P.PPPPPPPP',
  'PPPBRBPBRRPPP...pPpBPBRPPPPPPP',
  'PPPPPRPRRRRPP...P.P.PPPPPPPPPP',
  'PPPRBBRPBRRP..p.PBRBPPPPPPPPPP',
  'PPPPBRBPPRP..pP.PRRPPPPPPPPPPP',
  'pppPPPRBPPPP.p.pPPRPpppppppppp',
  'ppp.PRBPPP.Q.PpPpBP.pppppppppp',
  'ppp.PPBP..p...P.P.Pppppppppppp',
  'ppp.PRPP.prpq.PpPp.ppppppppppp',
  'ppp.PRP.prbpp.pBpPpppppppppppp',
  'ppp.PRP.prpbppPpP.pppppppppppp',
  'ppppPRP.prpbrppPpppppppppppppp',
  'ppprpPP.prbbrpp.ppbppppppppppp',
  'ppppppp.pppbrppppppppppppppppp',
  'ppprpbp.ppb.pppppppppppppppppp',
  'pppppppppppppppppppppppppppppp',
  'kppppppppppppppppppppppppppppp',
];

const range = (a, b, f) => Array.from({ length: b - a + 1 }, (_, i) => f(a + i));

/** Q's channels on CONTROLLER_V_ROWS: the not-v file, and the v leg up to the corner and its file. */
export const CONTROLLER_V_LEGS = {
  notV: { stop: '13,14', leg: range(15, 27, y => `13,${y}`) },
  v: { stop: '14,14', corner: '19,19', leg: [...range(15, 18, t => `${t},${t}`), ...range(20, 27, y => `19,${y}`)] },
};

/**
 * Engine check of CONTROLLER_V_ROWS: everything `checkControllerCFile` checks, with Q's legs
 * running up both files; and once set, with C at home or on E: the corner is a proper stop for Q
 * (safe, Black can move only Q and White only C), from which Q moves only along its channel, back
 * down the diagonal past eT into C's channel (which its first stop sees as well, listed in `back`),
 * or where it is lost at once. And the gate: once Q has gone, a white queen on the corner is lost
 * at once, and C from home reaches neither the corner nor the file above it (`reached`: the v
 * squares it does reach).
 */
export function checkControllerV({ quiet = false, rows = CONTROLLER_V_ROWS, legged = [] } = {}) {
  const L = CONTROLLER_PARTED_LAYOUT, { corner, leg } = CONTROLLER_V_LEGS.v;
  const r = checkControllerCFile({ quiet: true, rows, legs: CONTROLLER_V_LEGS, legged });
  const SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const [ex] = L.eT;
  const route = new Set([...leg, '13,13', '14,14', key(L.eT)]);
  // what the first stop sees down the diagonal past eT
  const firstSees = new Set(legal(variant(rows, { ...SET, [key(L.h)]: '.', '14,14': 'q' }), 'b').map(parseMove).filter(m => m.from === '14,14' && !m.cap).map(m => m.to));
  r.back = [];
  for (const cE of [false, true]) {
    const b = variant(rows, { ...SET, [key(L.h)]: '.', [corner]: 'q', ...(cE ? { [key(L.c)]: '.', [key(L.E)]: 'Q' } : {}) });
    const cpos = cE ? key(L.E) : key(L.c), tag = cE ? ' (C on E)' : '';
    const wm = legal(b, 'w').map(parseMove);
    if (wm.some(m => m.cap && m.to === corner)) r.push(`the corner is not safe${tag}`);
    for (const m of wm) if (m.from !== cpos) r.push(`Q on the corner${tag}: White ${m.from}-${m.to}`);
    for (const m of legal(b, 'b').map(parseMove)) {
      if (m.from !== corner) { r.push(`Q on the corner${tag}: Black ${m.from}-${m.to}`); continue; }
      if (!m.cap && route.has(m.to)) continue;
      if (cleanCapture(variant(b, { [corner]: '.', [m.to]: 'q' }), 'w', m.to)) continue;
      const [mx, my] = sqOf(m.to);
      if (!m.cap && mx === my && mx < ex && firstSees.has(m.to)) { if (!r.back.includes(m.to)) r.back.push(m.to); continue; }
      r.push(`Q on the corner${tag}: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
    }
  }
  const gone = { ...SET, [key(L.h)]: '.' };
  if (!legal(variant(rows, { ...gone, [key(L.c)]: '.', [corner]: 'Q' }), 'b').map(parseMove).some(m => m.cap && m.to === corner)) r.push('once Q has gone, a white queen on the corner is not lost');
  // C walks from home, stopping only where Black cannot take it at once
  const base = variant(rows, { ...gone, [key(L.c)]: '.' });
  const seen = new Set([key(L.c)]), queue = [key(L.c)];
  while (queue.length) {
    const s0 = queue.shift();
    for (const m of legal(variant(base, { [s0]: 'Q' }), 'w').map(parseMove)) {
      if (m.from !== s0 || m.cap || seen.has(m.to)) continue;
      if (legal(variant(base, { [m.to]: 'Q' }), 'b').map(parseMove).some(x => x.cap && x.to === m.to)) continue;
      seen.add(m.to);
      queue.push(m.to);
    }
  }
  r.reached = [...leg.filter(s => seen.has(s))];
  for (const s of [corner, ...leg.filter(s => sqOf(s)[0] === sqOf(corner)[0])]) if (seen.has(s)) r.push(`C reaches ${s}`);
  if (!quiet) console.log(r.length ? r.join('\n') : `controller with both turns: every scenario holds; the corner ${corner} is a stop for Q and a gate for C, which gets no further than ${r.reached.join(' ')}`);
  return r;
}

/**
 * An unset constant (docs/PSPACE-PLAN.md, "The constant must be unset"): CONTROLLER_V_ROWS with a
 * black pawn in front of the flip pawn, so that it can never push, and (10,11) emptied, where that
 * black pawn would take a white one. Its Q leaves by eF and carries ¬K, which is always true; C has
 * no exit and only guards the clock square. It is the only choice of those two squares the engine
 * passes. On (10,11) C can be taken by the black pawn, which White can answer.
 */
export const CONSTANT_ROWS = variant(CONTROLLER_V_ROWS, { '11,12': 'p', '10,11': '.' });

/**
 * Engine check of CONSTANT_ROWS: every scenario of the unset state with no pawn move at all
 * (`checkMerged` with `constant`), the first stops of the not-v channel and of White's clock
 * (`runStops`), and a black queen lost at once on every square of the not-v leg, with C at home or
 * on E (where Black can take back, the square is listed in `answerable`).
 */
export function checkConstant({ quiet = false } = {}) {
  const rows = CONSTANT_ROWS, L = CONTROLLER_PARTED_LAYOUT, { notV } = CONTROLLER_V_LEGS;
  const r = checkMerged(rows, L, { relaxed: true, captures: true, clean: false, constant: true });
  r.answerable = [];
  const stops = runStops(rows, L);
  if (!stops.notV.includes(notV.stop)) r.push(`${notV.stop} is not a first stop of the not-v channel`);
  if (!stops['whiteClock unset'].length) r.push("no first stop for White's clock");
  for (const s of notV.leg) {
    for (const cE of [false, true]) {
      const b = variant(rows, { [key(L.h)]: '.', [s]: 'q', ...(cE ? { [key(L.c)]: '.', [key(L.E)]: 'Q' } : {}) });
      if (cleanCapture(b, 'w', s)) continue;
      if (legal(b, 'w').map(parseMove).some(m => m.cap && m.to === s)) { if (!r.answerable.includes(s)) r.answerable.push(s); }
      else r.push(`not-v leg: a queen on ${s} is not lost${cE ? ' with C on E' : ''}`);
    }
  }
  if (!quiet) console.log(r.length ? r.join('\n') : `unset constant: its flip pawn never pushes, every scenario of the unset state holds, and the not-v leg is lost (answerable captures: ${r.notes.length})`);
  return r;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const ok = check();
  const r = checkController();
  const g = checkControllerGlobal();
  const pr = checkControllerParted();
  const cf = checkControllerCFile();
  const cv = checkControllerV();
  const k = checkConstant();
  if (!ok || r.length || g.length || pr.length || cf.length || cv.length || k.length) process.exitCode = 1;
}

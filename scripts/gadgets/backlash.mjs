/**
 * Backlash (docs/PSPACE-PLAN.md, "A tiny instance", join 3): where a queen can go once it has
 * strayed into the other side's corridors. A corridor is hostile only to its own side's queen: the
 * wall pieces that take a black queen on a lost square are White's, so a white queen there is safe.
 * `reach` walks a queen from a start square, stopping only on empty squares where the other side
 * cannot take it at once, and returns every square it reaches with its shortest route.
 *
 *   node scripts/gadgets/backlash.mjs     # C on the parted controller, and on the region stacked on it;
 *                                         # C on the staircase layouts with their gates;
 *                                         # each route's race against the chasing queen;
 *                                         # blocking on the controller with both turns
 *
 * `blocking` (docs/PSPACE-PLAN.md, "Blocking"): once set, a queen standing on its exit shuts the
 * other one in at home, and a queen that has stepped out first keeps the other off its route.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_PARTED_ROWS, CONTROLLER_PARTED_LAYOUT, CONTROLLER_PARTED_LEGS, CONTROLLER_V_ROWS, CONTROLLER_V_LEGS, CONTROLLER_CFILE_LEG, legal, variant } from './controller.mjs';
import { buildEntry, PARTED_ENTRY, V_ENTRY, CONSTANT_ENTRY } from './entry.mjs';

const key = ([x, y]) => `${x},${y}`;
const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };

/**
 * Squares a queen of `side` ('w' or 'b') reaches from `start` by quiet moves, stopping only where
 * the other side cannot capture it at once. `over` changes the board first (the start square is
 * emptied); `deadly` lists squares to treat as lost anyway. Returns a Map from each square reached
 * to the square it was reached from (null for the start).
 */
export function reach(rows, side, start, { over = {}, deadly = [] } = {}) {
  const base = variant(rows, { ...over, [start]: '.' });
  const Q = side === 'w' ? 'Q' : 'q', other = side === 'w' ? 'b' : 'w';
  const dead = new Set(deadly);
  const from = new Map([[start, null]]), queue = [start];
  while (queue.length) {
    const s = queue.shift();
    for (const m of legal(variant(base, { [s]: Q }), side).map(parse)) {
      if (m.from !== s || m.cap || from.has(m.to) || dead.has(m.to)) continue;
      if (legal(variant(base, { [m.to]: Q }), other).map(parse).some(r => r.cap && r.to === m.to)) continue;
      from.set(m.to, s);
      queue.push(m.to);
    }
  }
  return from;
}

/** The route to `sq` in a map returned by `reach` (start first), or null. */
export function route(from, sq) {
  if (!from.has(sq)) return null;
  const out = [];
  for (let t = sq; t; t = from.get(t)) out.unshift(t);
  return out;
}

/**
 * White's queen C once Black's queen Q has left the parted controller (Q off the board): which of
 * Q's corridor squares it reaches, unset and set, on the controller alone and with the region on
 * top (`buildEntry`).
 */
export function cAfterQ() {
  const L = CONTROLLER_PARTED_LAYOUT;
  const gone = { [key(L.h)]: '.' }, set = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const qSquares = [key(L.eT), key(L.eF), '13,13', CONTROLLER_PARTED_LEGS.notV.stop, CONTROLLER_PARTED_LEGS.v.stop, ...CONTROLLER_PARTED_LEGS.notV.leg, ...CONTROLLER_PARTED_LEGS.v.leg];
  const out = {};
  for (const [name, st] of [['unset', gone], ['set', { ...gone, ...set }]]) {
    const r = reach(CONTROLLER_PARTED_ROWS, 'w', key(L.c), { over: st });
    out[name] = { reached: qSquares.filter(s => r.has(s)), of: qSquares.length };
  }
  const E = buildEntry();
  const r = reach(E.rows, 'w', key(L.c), { over: gone });
  out.region = {
    above: [...r.keys()].filter(s => +s.split(',')[1] >= CONTROLLER_PARTED_ROWS.length).length,
    island: route(r, E.isl.notV), clause: route(r, E.cisl.notV),
  };
  return out;
}

/**
 * C (White's queen) once Q has gone, on a controller with the region on top (`E` from `buildEntry`),
 * unset and (unless the controller is a constant) set: how many squares of the region it reaches,
 * its shortest route to each route's island and clause island (null for never), and the captures it
 * could make from a square it reaches without being taken back at once (`safeCaptures`).
 */
export function cOnEntry(E) {
  const L = E.ctrl.L, out = {};
  const states = [['unset', {}], ...(E.ctrl.constant ? [] : [['set', { [key(L.p0)]: '.', [key(L.p1)]: 'P' }]])];
  for (const [name, st] of states) {
    const over = { [key(L.h)]: '.', ...st };
    const r = reach(E.rows, 'w', key(L.c), { over });
    const region = [...r.keys()].filter(s => +s.split(',')[1] >= E.bottom);
    const base = variant(E.rows, { ...over, [key(L.c)]: '.' });
    const safeCaptures = [];
    for (const s of region) {
      for (const m of moves(variant(base, { [s]: 'Q' }), 'w', s)) if (m.cap && !m.lost) safeCaptures.push(`${s}x${m.to}`);
    }
    const isl = Object.fromEntries(E.names.map(n => [n, { island: route(r, E.isl[n]), clause: route(r, E.cisl[n]) }]));
    out[name] = { region: region.length, highest: region.reduce((a, b) => (+b.split(',')[1] > +a.split(',')[1] ? b : a), region[0] ?? null), isl, safeCaptures };
  }
  return out;
}

// Fast geometry on a board of rows (top row first) for `chase`: the engine's move generator is
// too slow for the thousands of positions a chase visits on the large boards.
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];
const KNIGHT = [[1, 2], [2, 1], [-1, 2], [-2, 1], [1, -2], [2, -1], [-1, -2], [-2, -1]];
const sqOf = (s) => s.split(',').map(Number);
const view = (rows) => { const N = rows.length; return (x, y) => (x < 0 || y < 0 || x >= N || y >= N ? '#' : rows[N - 1 - y][x]); };
/** Whether `side` attacks (x, y) on the board `at`, not counting the piece on `skip` (which still blocks). */
function attacks(at, side, x, y, skip = null) {
  const is = (xx, yy, kinds) => {
    const c = at(xx, yy);
    return (side === 'w' ? /[A-Z]/ : /[a-z]/).test(c) && kinds.includes(c.toLowerCase()) && key([xx, yy]) !== skip;
  };
  const dy = side === 'w' ? -1 : 1;
  if (is(x - 1, y + dy, 'p') || is(x + 1, y + dy, 'p')) return true;
  if (KNIGHT.some(([a, b]) => is(x + a, y + b, 'n')) || DIRS.some(([a, b]) => is(x + a, y + b, 'k'))) return true;
  return DIRS.some(([a, b]) => {
    let xx = x + a, yy = y + b;
    while (at(xx, yy) === '.') { xx += a; yy += b; }
    return is(xx, yy, a && b ? 'bq' : 'rq');
  });
}
/** The empty squares a queen on s slides to. */
function slides(at, s) {
  const [x, y] = sqOf(s), out = [];
  for (const [a, b] of DIRS) for (let xx = x + a, yy = y + b; at(xx, yy) === '.'; xx += a, yy += b) out.push(key([xx, yy]));
  return out;
}
/** Whether a queen on a sees b down a clear line. */
function sees(at, a, b) {
  const [x0, y0] = sqOf(a), [x1, y1] = sqOf(b), dx = x1 - x0, dy = y1 - y0;
  if ((dx || dy) === 0 || !(dx === 0 || dy === 0 || Math.abs(dx) === Math.abs(dy))) return false;
  const sx = Math.sign(dx), sy = Math.sign(dy);
  for (let x = x0 + sx, y = y0 + sy; x !== x1 || y !== y1; x += sx, y += sy) if (at(x, y) !== '.') return false;
  return true;
}

/**
 * The race between a queen on its route and the other queen of its controller (docs/PSPACE-PLAN.md,
 * "Backlash, measured"). With `wait`, the runner waits on `path[0]` (its exit) while the chaser makes
 * as many moves as it likes; once threatened it moves on, so the chaser's first chance to take it
 * comes after its first move along the path. Without, the runner has just arrived on `path[0]`. It
 * then makes one move along `path` each turn; the chaser moves between, and may also
 * spend a move on `flip` (its side pushing the flip pawn, which changes the board). The chaser stops
 * only where no wall piece of the runner's side takes it, and where the runner takes it only if the
 * chaser's side takes back (a trade of queens suits the chaser: it kills the runner's literal). It
 * must never take the runner (trades included) nor stand in the runner's way. Once the runner has
 * reached the end of `path`, the chaser may take all the moves it likes, and must never see the
 * runner's square nor any of `later`, the squares where the runner may wait further on.
 * `over` sets up the board (both queens off it); `runner`/`chaser` are 'q' (Black's) or 'Q' (White's).
 * Returns the failures, with `log` (how many squares the chaser may be on at each step).
 */
export function chase(rows, { runner, chaser, chaserHome, path, wait = false, flip = null, over = {}, later = [] }) {
  const rSide = runner === 'q' ? 'b' : 'w', cSide = rSide === 'b' ? 'w' : 'b';
  const boards = { 0: variant(rows, over), 1: flip ? variant(rows, { ...over, ...flip }) : null };
  const at = (st, q, c) => { const b = view(boards[st]); return (x, y) => { const k = key([x, y]); return k === q ? runner : k === c ? chaser : b(x, y); }; };
  const stops = new Map();
  const canStop = (st, q, t) => {
    const id = `${st}|${q}|${t}`;
    if (!stops.has(id)) {
      const a = at(st, q, t), [x, y] = sqOf(t);
      let ok = !attacks(a, rSide, x, y, q);
      if (ok && sees(a, q, t)) ok = attacks(at(st, t, null), cSide, x, y);  // the runner takes: answered?
      stops.set(id, ok);
    }
    return stops.get(id);
  };
  const step = (S, q) => {
    const out = new Set(S);
    for (const sc of S) {
      const [st, c] = sc.split('|');
      for (const t of slides(at(st, q, c), c)) if (canStop(st, q, t)) out.add(`${st}|${t}`);
      if (st === '0' && flip) out.add(`1|${c}`);
    }
    return out;
  };
  const closure = (S, q) => { for (;;) { const T = step(S, q); if (T.size === S.size) return T; S = T; } };
  const errs = [], log = [];
  let S = new Set([`0|${chaserHome}`]);
  // a runner that waits moves on as soon as the chaser threatens it, so the chaser's first chance
  // to take it comes after its first move along the path
  if (wait) { S = closure(S, path[0]); log.push(`${path[0]}: ${S.size}`); }
  for (let i = wait ? 1 : 0; i < path.length; i++) {
    const q = path[i];
    if (i > 0) {
      const [x0, y0] = sqOf(path[i - 1]), [x1, y1] = sqOf(q), sx = Math.sign(x1 - x0), sy = Math.sign(y1 - y0);
      const seg = [];
      for (let x = x0 + sx, y = y0 + sy; ; x += sx, y += sy) { seg.push(key([x, y])); if (x === x1 && y === y1) break; }
      const inWay = [...S].filter(sc => seg.includes(sc.split('|')[1]));
      if (inWay.length) errs.push(`the chaser stands in the way from ${path[i - 1]} to ${q} (${inWay.join(' ')})`);
      const b = view(boards[0]), shut = seg.filter(t => b(...sqOf(t)) !== '.');
      if (shut.length || (sx && sy && Math.abs(x1 - x0) !== Math.abs(y1 - y0)) || (!sx && !sy)) errs.push(`no line from ${path[i - 1]} to ${q}${shut.length ? ` (${shut.join(' ')})` : ''}`);
    }
    const takes = [...S].filter(sc => { const [st, c] = sc.split('|'); return sees(at(st, q, c), c, q); });
    if (takes.length) errs.push(`the chaser takes the runner on ${q} (${takes.join(' ')})`);
    S = i === path.length - 1 ? closure(S, q) : step(S, q);
    log.push(`${q}: ${S.size}`);
  }
  const q = path[path.length - 1];
  for (const sc of S) {
    const [st, c] = sc.split('|');
    if (later.includes(c)) errs.push(`the chaser reaches ${c}`);
    const seen = [q, ...later].filter(t => t !== c && sees(at(st, q, c), c, t));
    if (seen.length) errs.push(`the chaser on ${c}${st === '1' ? ' (after the flip)' : ''} sees ${seen.join(' ')}`);
  }
  errs.log = log;
  return errs;
}

/**
 * `chase` for each route of a controller with the region on top (`E` from `buildEntry`): Q runs from
 * her exit by its first stop, the island and the clause island, then waits anywhere up the clause
 * file. Set-state routes wait on their exit first (the attacker moves them out before the others);
 * on unset routes White may push the flip pawn at any time, unless the controller is a constant.
 * With `cFile` (a leg like CONTROLLER_CFILE_LEG), also C's route once set: from p0, where it waits,
 * to its turn and down its file, with Q chasing.
 */
export function chaseEntry(E, { cFile = null } = {}) {
  const L = E.ctrl.L, SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const out = {};
  for (const n of E.names) {
    const R = E.ctrl.routes[n], set = R.state === 'set';
    const [cx, cy] = sqOf(E.cisl[n]), later = [];
    for (let y = cy + 1; y <= E.N - 2; y++) later.push(key([cx, y]));
    out[n] = chase(E.rows, {
      runner: 'q', chaser: 'Q', chaserHome: key(L.c), path: [key(L[R.exit]), R.stop, E.isl[n], E.cisl[n]], later,
      wait: set, flip: set || E.ctrl.constant ? null : SET, over: { ...(set ? SET : {}), [key(L.h)]: '.', [key(L.c)]: '.' },
    });
  }
  if (cFile) {
    out.C = chase(E.rows, {
      runner: 'Q', chaser: 'q', chaserHome: key(L.h), path: [key(L.p0), cFile.stop, cFile.leg[cFile.leg.length - 1]], wait: true,
      over: { ...SET, [key(L.h)]: '.', [key(L.c)]: '.' },
    });
  }
  return out;
}

/** A queen's moves from `from`, each with whether the other side can take it there at once. */
export function moves(rows, side, from) {
  const Q = side === 'w' ? 'Q' : 'q', other = side === 'w' ? 'b' : 'w';
  return legal(rows, side).map(parse).filter(m => m.from === from).map(m => {
    const r = variant(rows, { [from]: '.', [m.to]: Q });
    return { to: m.to, cap: m.cap, lost: legal(r, other).map(parse).some(x => x.cap && x.to === m.to) };
  });
}

/**
 * Blocking on CONTROLLER_V_ROWS, set: the squares a queen at home can still reach safely in one
 * move once the other queen stands on its exit (`shut`), and the squares a queen reaches from
 * home, stopping only where it is safe, while the other one waits on a square of its route
 * (`kept`: eT and the corner for Q, p0 and C's turn for C).
 */
export function blocking() {
  const L = CONTROLLER_PARTED_LAYOUT, rows = CONTROLLER_V_ROWS;
  const h = key(L.h), c = key(L.c), p0 = key(L.p0), eT = key(L.eT), corner = CONTROLLER_V_LEGS.v.corner;
  const SET = { [p0]: '.', [key(L.p1)]: 'P' };
  const safe = (b, side, from) => moves(b, side, from).filter(m => !m.lost).map(m => m.to).sort();
  const shut = {
    'C on p0': safe(variant(rows, { ...SET, [c]: '.', [p0]: 'Q' }), 'b', h),
    'Q on eT': safe(variant(rows, { ...SET, [h]: '.', [eT]: 'q' }), 'w', c),
  };
  const kept = {};
  for (const [name, at] of [['Q on eT', eT], ['Q on the corner', corner]]) kept[name] = [...reach(rows, 'w', c, { over: { ...SET, [h]: '.', [at]: 'q' } }).keys()];
  for (const [name, at] of [['C on p0', p0], ['C on its turn', '7,7']]) kept[name] = [...reach(rows, 'b', h, { over: { ...SET, [c]: '.', [at]: 'Q' } }).keys()];
  return { shut, kept };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const o = cAfterQ();
  for (const st of ['unset', 'set']) console.log(`${st}: C reaches ${o[st].reached.length} of Q's ${o[st].of} corridor squares on the parted controller`);
  const count = (p) => (p ? `${p.length - 1} moves (${p.join(' > ')})` : 'never');
  console.log(`with the region on top: ${o.region.above} squares above the controller, the not-v island in ${count(o.region.island)}, its clause island in ${count(o.region.clause)}`);
  for (const [label, ctrl] of [['parted', PARTED_ENTRY], ['both turns', V_ENTRY], ['constant', CONSTANT_ENTRY]]) {
    const c = cOnEntry(buildEntry(ctrl, { stair: true }));
    for (const [st, v] of Object.entries(c)) {
      const isl = Object.entries(v.isl).map(([n, w]) => `${n} island ${count(w.island)}, clause island ${count(w.clause)}`).join('; ');
      console.log(`staircase with gates, ${label}, ${st}: C reaches ${v.region} squares of the region (highest ${v.highest}); ${isl}; safe captures ${v.safeCaptures.join(' ') || 'none'}`);
    }
  }
  const chases = [['parted', PARTED_ENTRY, null], ['both turns', V_ENTRY, CONTROLLER_CFILE_LEG], ['constant', CONSTANT_ENTRY, null]];
  for (const [label, ctrl, cFile] of chases) {
    for (const [n, e] of Object.entries(chaseEntry(buildEntry(ctrl, { stair: true }), { cFile }))) {
      console.log(`chase, ${label}, ${n === 'C' ? "C's route" : `Q's ${n} route`}: the chaser may stand on ${e.log.join(', ')} squares as the runner reaches each stop; ${e.length ? e.join('; ') : 'it never takes the runner, stands in its way, or sees where it waits'}`);
    }
  }
  const b = blocking();
  for (const [k, v] of Object.entries(b.shut)) console.log(`${k}: the other queen at home can only go safely to ${v.join(' ')}`);
  for (const [k, v] of Object.entries(b.kept)) console.log(`${k}: the other queen reaches ${v.join(' ')}`);
}

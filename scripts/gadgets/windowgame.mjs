/**
 * The window's game (docs/PSPACE-PLAN.md, item 11, "The controller's local tactics"): how much of
 * a controller's window the race model accounts for.
 *
 * A pair (b, r) is a position b of the reference window (`checkWindows`'s, with its route squares
 * open and `fix`'s changes) and a position r of the race restricted to that controller: the flip
 * pawn, both queens (home, taken, on the clock's stations, or on a route: its exit, its first
 * stop, and beyond the window), and whether either side's clock runs elsewhere. `simulate`
 * computes the largest set R of pairs, among those reachable from the start, with the
 * realization's properties on the window:
 * - lose: each move of the loser's on b is a race move from r to some r' with (b', r') in R (a
 *   wait if the race allows one), or the winner answers it at once, by a capture, to a pair in R;
 * - win: each move of the winner's in the race from r is a legal move on b (`image`) to a pair
 *   in R. The strategy may play any of them, so all must be;
 * - elsewhere: either side may start or lose a clock elsewhere, and R holds the pair with the
 *   flags changed too. Either side may also move elsewhere, which leaves the pair as it is.
 *
 * The winner's moves are its race moves only, so its queens stand where the race says, or are
 * taken in the race (`dead`), which the strategy never moves. The options bring the model nearer
 * the board:
 * - area: the loser's queen is her square in the window, her sign open until she leaves it along
 *   a line, and her clock her square on its line. She shuts the other queen in where she sees its
 *   exit on the board as it stands, and C also anywhere in Black's region above the exits, which
 *   she reaches once set by p0 and the shared diagonal (the race counts her as on p0);
 * - settled: once the loser's queen has left the window or been taken, the pair is in R, but for a
 *   winner's queen that a capture has displaced (`displaced`): it must still play the strategy's
 *   moves from where it stands, with `loose` by any move that leaves it as near the race's next
 *   square as the race has it (`anySquare`: any queen of the winner's, displaced or not). A piece
 *   of the loser's that can then take the winner's queen fails the pair: a trade of queens, which
 *   the race does not have (the flip pawn's `pxQ` aside);
 * - answer: where the loser threatens the winner's queen, the strategy answers at once, by one of
 *   its race moves or by taking her;
 * - turns: while the winner's clock ticks in the window, the strategy ticks at every move of its
 *   own, and while its clock runs elsewhere it plays here only pxQ (Race.lean `sigma`);
 * - walls: the loser's moves by pieces other than her queen and the flip pawn are counted, not
 *   followed (they are the walls' own analysis);
 * - escape (a row): a queen of the loser's that takes a wall piece on that row or below plays on;
 *   above it, or without the option, the move is counted and the pair taken as is;
 * - lurk (squares): the strategy starts no clock here while the loser's queen stands on one;
 * - ext (changes to the race): `nodetour`, the winner never leaves by eT with not-v; `branch` and
 *   `sidestep`, the loser's queen keeps her sign open where routes part, or crosses to the other
 *   exit;
 * - local: the same fixed point from the start outwards, expanding only the pairs that show it.
 *
 * Where the start falls out of R, the race lacks a move of the loser's, and `simulate` gives the
 * line that shows it (`explain`) and the pairs where it fails first.
 *
 *   node scripts/gadgets/windowgame.mjs [--winner=w|b] [--fix="11,9p"] [--all] [--area]
 *     [--settled] [--displaced] [--loose] [--anySquare] [--answer] [--turns] [--walls]
 *     [--escape=13] [--lurk="13,11 13,12"] [--ext="nodetour"] [--local] [--detour] [--wait]
 *
 * `--all` is all of area, settled, loose, answer, turns and local.
 */
import { pathToFileURL } from 'node:url';
import { legal, variant, track } from './controller.mjs';
import { apply, diffId } from './altar.mjs';
import { window as refWindow } from './tactics.mjs';
import { useEngine } from './race.mjs';

const N = 30;
const OPEN = ['13,28', '13,29', '19,28', '19,29', '7,0', '7,1'];
const sq = (s) => s.split(',').map(Number);
const key = (x, y) => `${x},${y}`;

// the routes' squares in the window, in order; past the last one a queen is beyond the window
export const ROUTES = {
  P1: ['11,11', '7,7'],
  F0: ['12,13', '13,14'],
  T1: ['12,12', '19,19'],
  T0: ['12,12', '14,14', '13,14'],
  F1: ['12,13', '13,14', '14,14', '19,19'],
  T2: ['12,12', '14,14', '19,19'],
};
// the clocks' stations in the window: White's (C's) and Black's (Q's); Black's clock may stop on
// (28,23) on its way from (14,9) to (29,24) (`clockLeg`'s optional stop), which gains it nothing
export const LEGS = { w: ['13,8', '13,7', '14,6'], b: ['13,8', '14,9', '29,24'] };
export const HOME = { w: '11,10', b: '12,8' };
// the lines along which a queen leaves the window: Q's not-v and v files up, C's file down, the
// clocks' diagonals (Black's up, White's down); a queen anywhere on one with the way out clear
// leaves along it in one move
const RAYS = [
  { on: (x, y) => x === 13, d: [0, 1] },
  { on: (x, y) => x === 19, d: [0, 1] },
  { on: (x, y) => x === 7, d: [0, -1] },
  { on: (x, y) => x - y === 5, d: [1, 1] },
  { on: (x, y) => x + y === 20, d: [1, -1] },
];

const pieceAt = (rows, s) => { const [x, y] = sq(s); return rows[N - 1 - y][x]; };
const colour = (ch) => (ch === '.' ? null : ch === ch.toUpperCase() ? 'w' : 'b');
const opp = (s) => (s === 'w' ? 'b' : 'w');

/** The window to play on: the reference window with its route squares open, and `fix`'s changes. */
export function startWindow({ constant = false, fix = {} } = {}) {
  return track(variant(refWindow({ constant }), { ...Object.fromEntries(OPEN.map(s => [s, '.'])), ...fix }));
}

/** The leave moves of side `s`'s queens: along a route or a clock out of the window. */
function leaves(rows, s) {
  const out = [];
  const Q = s === 'w' ? 'Q' : 'q';
  for (let r = 0; r < N; r++) for (let x = 0; x < N; x++) {
    if (rows[r][x] !== Q) continue;
    const y = N - 1 - r;
    RAYS.forEach((ray, li) => {
      if (!ray.on(x, y)) return;
      let [a, b] = [x + ray.d[0], y + ray.d[1]], clear = true;
      while (a >= 0 && a < N && b >= 0 && b < N) {
        if (rows[N - 1 - b][a] !== '.') { clear = false; break; }
        a += ray.d[0]; b += ray.d[1];
      }
      if (clear) out.push(`L${x},${y}:${li}`);
    });
  }
  return out;
}

/** A queen on `from` sees `to` on `rows`: in line with it, nothing between. */
function sees(rows, from, to) {
  const [x, y] = sq(from), [tx, ty] = sq(to), dx = Math.sign(tx - x), dy = Math.sign(ty - y);
  if (from === to || !(tx === x || ty === y || Math.abs(tx - x) === Math.abs(ty - y))) return false;
  for (let a = x + dx, b = y + dy; a !== tx || b !== ty; a += dx, b += dy) if (rows[N - 1 - b][a] !== '.') return false;
  return true;
}

/** The squares from which a queen sees `target` on `rows` (the empty squares in line with it). */
function seen(rows, target) {
  const [tx, ty] = sq(target), out = new Set();
  for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
    let a = tx + dx, b = ty + dy;
    while (a >= 0 && a < N && b >= 0 && b < N && rows[N - 1 - b][a] === '.') { out.add(key(a, b)); a += dx; b += dy; }
  }
  return out;
}

// the area model: the loser's queen out of home is wherever she stands in the window ('A<sq>'),
// her clock included, and her sign open until she leaves along a line ('B<line>'). She shuts the
// other queen in where she sees its exit: Q sees p0 once it is empty (pushed, or the pawn took on
// eT), C sees eT. The flip pawn: 0 on p0, 1 pushed (on p1, or on eF once it took there), 2 on eT
// (it took a queen there while unset); 3, 4 and 5 once the loser's queen has taken it from there.
const isSet = (f) => f === 1 || f === 2 || f === 4 || f === 5;
// the squares a queen reaches from `from` on `rows`, stopping only on empty squares and never on
// or through `avoid`
function reach(rows, from, avoid) {
  const seenSq = new Set([from]), todo = [from];
  while (todo.length) {
    const [x, y] = sq(todo.pop());
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
      for (let a = x + dx, b = y + dy; a >= 0 && a < N && b >= 0 && b < N; a += dx, b += dy) {
        const k = key(a, b);
        if (rows[N - 1 - b][a] !== '.' || avoid.has(k)) break;
        if (!seenSq.has(k)) { seenSq.add(k); todo.push(k); }
      }
    }
  }
  return seenSq;
}
// Black's region: the squares above the exits, which C reaches once set by p0 and the shared
// diagonal past eT. C there is in the way of Q's routes, and the race counts her as on her exit
// (P1.1), which shuts Q in
const EXITS = new Set(['12,12', '12,13']);
function blackRegion(W) {
  const rows = variant(W, { '11,11': '.', '11,12': 'P', '11,10': '.' });
  return reach(rows, '13,13', EXITS);
}
// the same on the board as it stands (`rows`), with the loser's queen on `at`: Q shuts C in where
// she sees p0, and C shuts Q in where she sees eT or stands in Black's region
function shutOnBoard(rows, s, at) {
  if (s === 'w') return sees(rows, at, '11,11');
  return sees(rows, at, '12,12') || reach(variant(rows, { [at]: '.' }), '13,13', EXITS).has(at);
}
function areaShut(W) {
  const region = blackRegion(W);
  return {
    w: {
      1: seen(variant(W, { '11,11': '.', '11,12': 'P', '12,8': '.' }), '11,11'),
      2: seen(variant(W, { '11,11': '.', '12,12': 'P', '12,8': '.' }), '11,11'),
      4: seen(variant(W, { '11,11': '.', '12,8': '.' }), '11,11'),
      5: seen(variant(W, { '11,11': '.', '12,8': '.' }), '11,11'),
    },
    b: { 1: new Set([...seen(variant(W, { '11,11': '.', '11,12': 'P', '11,10': '.' }), '12,12'), ...region]), 2: new Set() },
  };
}
/** The flip pawn's state on the board, or null once it has been taken. */
function pawnState(rows) {
  const P = (s) => pieceAt(rows, s) === 'P';
  return P('11,11') ? 0 : P('12,12') ? 2 : P('11,12') || P('12,13') ? 1 : null;
}

/** A board position: the rows, and the line along which each side's queen left the window. */
const bkey = (b) => `${diffId(b.ref)(b.rows)}|${b.gone.w ?? ''}|${b.gone.b ?? ''}`;

function play(b, m) {
  if (m.startsWith('L')) {
    const [s, li] = m.slice(1).split(':'), side = colour(pieceAt(b.rows, s));
    return { rows: variant(b.rows, { [s]: '.' }), ref: b.ref, gone: { ...b.gone, [side]: li } };
  }
  return { rows: apply(b.rows, m), ref: b.ref, gone: b.gone };
}

/* ---------- the race, restricted to one controller ---------- */

// a queen: 'h' home, 'x' taken, 'E<k>' on her clock's k-th station ('EB' beyond), 'EZ' on E with
// no clock of her own (she took a queen there while her side's clock ran elsewhere), or a route
// '<x><g>.<p>' (p = 1, 2, …, or 'B' beyond)
const isRoute = (q) => /^[PFT][01]\./.test(q);
const isE = (q) => q.startsWith('E');
const running = (q) => /^E[0-9B]$/.test(q);
const routeParts = (q) => { const [xg, p] = q.split('.'); return { xg, p }; };

function nextRoute(q) {
  const { xg, p } = routeParts(q);
  if (p === 'B') return null;
  return +p < ROUTES[xg].length ? `${xg}.${+p + 1}` : `${xg}.B`;
}
function prevRoute(q) {
  const { xg, p } = routeParts(q);
  if (p === 'B') return `${xg}.${ROUTES[xg].length}`;
  return +p === 1 ? 'h' : `${xg}.${+p - 1}`;
}
function nextStation(s, q) {
  if (q === 'EB' || q === 'EZ') return null;
  const k = +q.slice(1);
  return k + 1 < LEGS[s].length ? `E${k + 1}` : 'EB';
}

/** Side s's queen is shut in (Race.lean `shut`). */
function shut(r, s, ctx, rows) {
  if (!isSet(r.f)) return false;
  const o = r[opp(s)];
  if (o[0] === 'A') return rows && ctx.onBoard ? ctx.onBoard(rows, s, o.slice(1)) : ctx.shut[s][r.f].has(o.slice(1));
  if (!isRoute(o)) return false;
  const { xg, p } = routeParts(o);
  if (p === 'B') return false;
  if (xg === 'P1' || xg === 'T1') return +p <= 2;
  return xg === 'T0' && +p === 1;
}

/** The non-owner's queen stands on the exit the flip pawn guards. */
function exposed(r) {
  if (r.b[0] === 'A') return (r.b === 'A12,12' && r.f === 0) || (r.b === 'A12,13' && r.f === 1);
  if (!isRoute(r.b)) return false;
  const { xg, p } = routeParts(r.b);
  return p === '1' && ((xg[0] === 'T' && r.f === 0) || (xg[0] === 'F' && r.f === 1));
}

const rkey = (r) => `${r.f}${r.w}/${r.b}/${r.lc ? 1 : 0}${r.wc ? 1 : 0}${r.t ? 't' : ''}`;

/**
 * Side s's moves in the race at r that change this controller, as [kind, r'] (Race.lean `per`).
 * ctx: { winner, detour } (detour: the late v while unset, `F1`).
 */
export function raceMoves(r, s, ctx, rows) {
  const out = [], q = r[s], o = r[opp(s)];
  const loser = s !== ctx.winner;
  // in the area model the loser's queen moves as the board has it (see `simulate`): here she only
  // takes the winner's queen on E from home (`qxE`), and the owner pushes, and takes the other
  // queen on the exit its pawn guards (`pxQ`, the loser's too)
  const areaQ = loser && ctx.area;
  const clockElsewhere = loser ? r.lc : r.wc;
  const mine = (x) => ({ ...r, [s]: x });
  const onE = ctx.area && !loser ? 'A13,8' : 'E0';
  if (areaQ) {
    if (q === 'h' && o === 'E0') out.push(['qxE', { ...r, [opp(s)]: 'x', [s]: 'A13,8' }]);
    if (s === 'w' && r.f === 0) out.push(['set', { ...r, f: 1 }]);
    if (s === 'w' && exposed(r)) out.push(['pxQ', { ...r, b: 'x', f: r.f === 0 ? 2 : r.f }]);
    return out;
  }
  if (running(q)) { const n = nextStation(s, q); if (n) out.push(['tick', mine(n)]); }
  if (isRoute(q)) { const n = nextRoute(q); if (n) out.push(['on', mine(n)]); }
  if (s === 'w' && exposed(r)) out.push(['pxQ', { ...r, b: 'x', f: r.f === 0 ? 2 : r.f }]);
  // the strategy takes a queen on E, and runs a clock, only while it has no clock (Race.lean
  // `sigma`); it runs one only where the loser's queen is neither at home nor on E (`safe`)
  const noClock = !clockElsewhere && !running(q);
  if (q === 'h' && o === onE && (loser || noClock)) {
    const r2 = { ...r, [opp(s)]: 'x', [s]: clockElsewhere ? 'EZ' : 'E0' };
    out.push(['qxE', r2]);
  }
  // (`lurk`: squares of the loser's queen from which she kills a clock started now)
  const lurks = !loser && o[0] === 'A' && ctx.lurk?.has(o.slice(1));
  if (q === 'h' && !clockElsewhere && !isE(o) && o !== 'A13,8' && (loser || o !== 'h') && !lurks) out.push(['clock', mine('E0')]);
  if (q === 'h' && !shut(r, s, ctx, rows)) {
    if (s === 'w') { if (isSet(r.f)) out.push(['launch', mine('P1.1')]); }
    else if (r.f === 0) {
      out.push(['launch', mine('F0.1')]);
      if (loser) out.push(['launch', mine('T1.1')]);
      if (ctx.detour) out.push(['launch', mine('F1.1')]);
    } else if (r.f === 1) {
      out.push(['launch', mine('T1.1')]);
      if (loser || !ctx.ext?.has('nodetour')) out.push(['launch', mine('T0.1')]);
      if (loser) out.push(['launch', mine('F0.1')]);
    }
  }
  // the strategy pushes only while nothing is out (here: both queens at home, no clock)
  if (s === 'w' && r.f === 0 && (loser || (r.w === 'h' && r.b === 'h' && !r.lc && !r.wc))) out.push(['set', { ...r, f: 1 }]);
  if (loser && isRoute(q)) out.push(['back', mine(prevRoute(q))]);
  // extension: the sign still open where routes part (branch): on eT, at the first stop of the
  // not-v route, and on (14,14), the queen may go on along the other sign's route
  if (loser && ctx.ext?.has('branch') && s === 'b') {
    if (q === 'T1.1') out.push(['branch', mine('T0.2')]);
    if (q === 'T0.1') out.push(['branch', mine('T1.2')]);
    if (q === 'T0.2') out.push(['branch', mine('T2.3')]);
    if (q === 'F0.2') out.push(['branch', mine('F1.3')]);
  }
  // extension: from an exit, across to the other exit (sidestep), where the pawn guards it
  if (loser && ctx.ext?.has('sidestep') && s === 'b') {
    if (q === 'F0.1' && r.f === 0) out.push(['sidestep', mine('T1.1')]);
    if ((q === 'T1.1' || q === 'T0.1') && r.f === 1) out.push(['sidestep', mine('F0.1')]);
  }
  // the strategy with its clock running elsewhere ticks it at every move, but to take a queen on a
  // guarded exit (Race.lean `sigma`)
  if (!loser && clockElsewhere && ctx.turns) return out.filter(([k]) => k === 'pxQ');
  return out;
}

/**
 * The board move that plays the winner's race move from r to r2: a move name, 'L<sq>', or null.
 * The winner's queen moves from wherever she stands (`consistent`, displaced) to where the race
 * puts her, or out of the window along her line.
 */
export function image(r, r2, s, b) {
  if (r2.f !== r.f && r2[s] === r[s] && r2[opp(s)] === r[opp(s)]) return 'P11,11-11,12';
  const q = r[s], q2 = r2[s];
  if (s === 'w' && r2.b === 'x' && r.b !== 'x' && q2 === q) return r.f === 0 ? 'P11,11x12,12' : 'P11,12x12,13';
  const from = queenAt(b, s);
  if (!from || from.startsWith('gone:')) return null;
  const to = squareOf(q2, s);
  if (!to) return null;
  if (to.startsWith('gone:')) return `L${from}:${to.slice(5)}`;
  return `Q${from}${pieceAt(b.rows, to) === '.' ? '-' : 'x'}${to}`;
}

/* ---------- the search ---------- */

/** The square of side s's queen on the board, 'gone:<line>' once it has left the window, or null. */
function queenAt(b, s) {
  if (b.gone[s]) return `gone:${b.gone[s]}`;
  const Q = s === 'w' ? 'Q' : 'q';
  for (let r = 0; r < N; r++) { const x = b.rows[r].indexOf(Q); if (x >= 0) return key(x, N - 1 - r); }
  return null;
}

const ROUTE_LINE = { F0: 0, T0: 0, T1: 1, F1: 1, T2: 1, P1: 2 };
const LEG_LINE = { b: 3, w: 4 };

/** Where the race puts side s's queen q on the board: a square, 'gone:<line>', or null (taken). */
function squareOf(q, s) {
  if (q === 'x') return null;
  if (q === 'h') return HOME[s];
  if (q[0] === 'A') return q.slice(1);
  if (q[0] === 'B') return `gone:${q.slice(1)}`;
  if (q === 'EZ') return '13,8';
  if (q === 'EB') return `gone:${LEG_LINE[s]}`;
  if (isE(q)) return LEGS[s][+q.slice(1)];
  const { xg, p } = routeParts(q);
  return p === 'B' ? `gone:${ROUTE_LINE[xg]}` : ROUTES[xg][+p - 1];
}
const sameSpot = (board, race) => board === race;

/**
 * Whether a pair can be in R at all: the winner's queen where the race puts it (or taken in the
 * race), the flip pawn as the race has it, the loser's queen on the exit or on E where the
 * strategy would take it there, and a loser's queen that has left the window beyond it in the
 * race along the same line.
 */
function consistent(b, r, winner, displaced = false, area = false) {
  const loser = opp(winner);
  const wq = queenAt(b, winner);
  // displaced: the winner's queen the race has at home may stand elsewhere in the window, as long
  // as every move the race gives her can be played from there (the search checks that)
  const race = squareOf(r[winner], winner);
  const anywhere = displaced && wq && !wq.startsWith('gone:') && race && !race.startsWith('gone:');
  if (r[winner] !== 'x' && !anywhere && !sameSpot(wq, race)) return false;
  const f = pawnState(b.rows);
  if (f === null ? r.f < 3 : f !== r.f) return false;
  const lq = queenAt(b, loser);
  // the area model keeps the loser's queen exactly, unless the board has taken her
  if (area) return lq === null || lq === squareOf(r[loser], loser);
  if (winner === 'w' && exposed(r) && lq !== squareOf(r.b, 'b')) return false;
  if (r[loser] === 'E0' && r[winner] === 'h' && !r.wc && lq !== '13,8') return false;
  if (lq?.startsWith('gone:') && !sameSpot(lq, squareOf(r[loser], loser))) return false;
  return true;
}

/**
 * The largest set of pairs reachable from the start with lose, win and elsewhere (see the module's
 * comment). Returns { inR, pairs, size, expanded, start, ok, first, explain, escapes,
 * seenFromBeyond }: `ok` whether the start is in R, `first` the pairs that fell out, nearest the
 * start first, and why, `explain(id)` a line of play from pair `id` to where it fails.
 */
export function simulate({ winner = 'w', detour = false, wait = false, constant = false, fix = {}, max = 2000000, settled = false, displaced = false, loose = false, answer = false, area = false, local = false, turns = false, walls = false, anySquare = false, escape = 0, lurk = [], ext = [], log = () => {} } = {}) {
  displaced ||= loose;
  const loser = opp(winner);
  const W0 = startWindow({ constant, fix });
  const ctx = { winner, detour, area, turns, ext: new Set(ext), shut: areaShut(W0), lurk: new Set(lurk) };
  // in the area model the loser's queen shuts the other in by where she stands on the board as it
  // stands (`shutOnBoard`), which is the start window's (`areaShut`) until a wall piece is taken
  if (area) {
    const memo = new WeakMap();
    ctx.onBoard = (rows, s, at) => {
      let m = memo.get(rows);
      if (!m) memo.set(rows, (m = new Map()));
      if (!m.has(s + at)) m.set(s + at, shutOnBoard(rows, s, at));
      return m.get(s + at);
    };
  }
  // turns: the strategy moves its queen here at every move of its own while that queen runs: a
  // clock in the window, which it ticks (Race.lean `sigma`), or a route past its exit, or an exit
  // the loser's push has left guarded (`nextKind`: a queen pauses only on her exit, and then runs
  // to her target). So between two of those moves the loser makes one, here or elsewhere: `t`
  // marks the winner to move
  const runsOn = (q) => {
    if (!isRoute(q)) return false;
    const { p } = routeParts(q);
    return p !== 'B' && +p >= 2;
  };
  const ticking = (r) => turns && ((running(r[winner]) && r[winner] !== 'EB') || runsOn(r[winner]) || (winner === 'b' && exposed(r)));
  const loserMoved = (r1) => (ticking(r1) ? { ...r1, t: 1 } : r1);
  const winnerMoved = (r2) => (r2.t ? { ...r2, t: 0 } : r2);
  const b0 = { rows: W0, ref: W0, gone: { w: null, b: null } };
  const boards = new Map(), moveMemo = new Map();
  const boardOf = (b) => { const k = bkey(b); if (!boards.has(k)) boards.set(k, b); return k; };
  const movesOf = (bk, side) => {
    const mk = `${side}:${bk}`;
    if (!moveMemo.has(mk)) { const b = boards.get(bk); moveMemo.set(mk, [...legal(b.rows, side), ...leaves(b.rows, side)]); }
    return moveMemo.get(mk);
  };
  const succ = (bk, m) => boardOf(play(boards.get(bk), m));

  // pairs by number: board key, race position, depth, and (once expanded) the three conditions
  const ids = new Map(), pairs = [];
  const add = (bk, r, depth) => {
    if (!consistent(boards.get(bk), r, winner, displaced, area)) return -1;
    const id = `${bk}#${rkey(r)}`;
    if (!ids.has(id)) { ids.set(id, pairs.length); pairs.push({ bk, r, depth }); }
    return ids.get(id);
  };
  // the loser may wait once something is out: a queen here, or a clock elsewhere
  const waits = (r) => wait || r.lc || r.wc || r.w !== 'h' || r.b !== 'h';
  const flagVariants = (r) => {
    const out = [];
    const lcHere = running(r[loser]), wcHere = running(r[winner]);
    // in the area model the loser's clocks are where her queens stand: nothing to flag
    if (!r.lc && !lcHere && !area) out.push({ ...r, lc: true });
    if (r.lc) out.push({ ...r, lc: false });
    if (!r.wc && !wcHere) out.push({ ...r, wc: true });
    if (r.wc) out.push({ ...r, wc: false });
    return out;
  };

  // the squares that matter: the window's empty squares, the controller's, the clocks' pieces
  const KEY = new Set(['11,11', '11,12', '12,12', '12,13', '12,8', '11,10', '13,8', ...LEGS.w, ...LEGS.b]);
  for (let r = 0; r < N; r++) for (let x = 0; x < N; x++) if (W0[r][x] === '.') KEY.add(key(x, N - 1 - r));
  const escapes = new Map(), seenFromBeyond = new Map(), wallMoves = new Map();
  // walls: a move of the loser's by a piece other than her queen and the flip pawn, that takes no
  // queen, is left to the walls' own analysis (noted, and taken as answered)
  const FLIP = new Set(['11,11', '11,12', '12,12', '12,13']);
  const isWall = (bk, m) => {
    if (m[0] === 'Q' || m[0] === 'L') return false;
    const i = m.search(/[-x]/), from = m.slice(1, i), to = m.slice(i + 1).match(/^\d+,\d+/)[0];
    if (m[0] === 'P' && FLIP.has(from)) return false;
    return !'Qq'.includes(pieceAt(boards.get(bk).rows, to));
  };
  // the winner's clock queen beyond the window still sees back along its line: the loser's queen
  // that stands on it with the way out clear is taken
  const beyondSees = (b) => {
    const li = b.gone[winner], lq = queenAt(b, loser);
    if (li === null || li === undefined || +li !== LEG_LINE[winner] || !lq || lq.startsWith('gone:')) return false;
    const ray = RAYS[li], [x, y] = sq(lq);
    if (!ray.on(x, y)) return false;
    for (let [a, c] = [x + ray.d[0], y + ray.d[1]]; a >= 0 && a < N && c >= 0 && c < N; a += ray.d[0], c += ray.d[1]) if (b.rows[N - 1 - c][a] !== '.') return false;
    return true;
  };
  // side s guards square `at` of board `bk`: a piece of side s would take an enemy piece there
  const guarded = (bk, at, s) => {
    const rows = variant(boards.get(bk).rows, { [at]: s === 'w' ? 'q' : 'Q' });
    return legal(rows, s).some(x => x.endsWith(`x${at}`));
  };
  // the area model's moves of the loser's queen, to where the board has put her (`to`): within the
  // window, home, or out of it along a line
  const areaMoves = (r, to) => {
    const q = r[loser], out = [];
    if (!to || !(q === 'h' || q[0] === 'A')) return out;
    if (to.startsWith('gone:')) { if (q[0] === 'A') out.push({ ...r, [loser]: `B${to.slice(5)}` }); }
    else if (to === HOME[loser]) { if (q !== 'h') out.push({ ...r, [loser]: 'h' }); }
    else out.push({ ...r, [loser]: `A${to}` });
    return out;
  };
  // `loose`: the winner's queen may play a race move from wherever it stands, by any move that
  // leaves it as far from the race's next step as the race's square is: one move from the next
  // station or route square, or on the line with the way out clear before it leaves
  const onLine = (rows, d, li) => {
    const ray = RAYS[li], [x, y] = sq(d);
    if (!ray.on(x, y)) return false;
    for (let [a, c] = [x + ray.d[0], y + ray.d[1]]; a >= 0 && a < N && c >= 0 && c < N; a += ray.d[0], c += ray.d[1]) if (rows[N - 1 - c][a] !== '.') return false;
    return true;
  };
  const equiv = (rows, d, q) => {
    if (running(q) && q !== 'EB') {
      const k = +q.slice(1), legs = LEGS[winner];
      return k + 1 < legs.length ? sees(rows, d, legs[k + 1]) : onLine(rows, d, LEG_LINE[winner]);
    }
    if (isRoute(q)) {
      const { xg, p } = routeParts(q);
      if (p === 'B') return false;
      return +p < ROUTES[xg].length ? sees(rows, d, ROUTES[xg][+p]) : onLine(rows, d, ROUTE_LINE[xg]);
    }
    return false;
  };
  const realize = (r, r2, kind, bk) => {
    const b = boards.get(bk), moves = movesOf(bk, winner), img = image(r, r2, winner, b);
    const out = img && moves.includes(img) ? [img] : [];
    const from = queenAt(b, winner);
    // a queen that a capture has displaced plays loose, and with `anySquare` every queen: the race
    // keeps her by how far she is from her next station
    if (!loose || kind === 'set' || kind === 'pxQ' || kind === 'qxE' || !from || from.startsWith('gone:') || (!anySquare && from === squareOf(r[winner], winner))) return out;
    const target = squareOf(r2[winner], winner);
    for (const m of moves) {
      if (m === img) continue;
      if (m.startsWith('L')) { if (m.slice(1).split(':')[0] === from && `gone:${m.split(':')[1]}` === target) out.push(m); continue; }
      // (quiet moves only: taking a wall piece is no way of keeping to the route)
      if (!m.startsWith(`Q${from}-`)) continue;
      const d = m.slice(m.search(/[-x]/) + 1), b2 = boards.get(succ(bk, m));
      if (equiv(b2.rows, d, r2[winner])) out.push(m);
    }
    return out;
  };
  const winOpts = (r, bk, depth) => raceMoves(r, winner, ctx, boards.get(bk).rows).map(([kind, r2]) => {
    const ms = realize(r, r2, kind, bk);
    return [`${kind} ${ms[0] ?? image(r, r2, winner, boards.get(bk)) ?? '?'}`, Int32Array.from(ms.map(m => add(succ(bk, m), winnerMoved(r2), depth + 1)).filter(o => o >= 0))];
  });
  const r0 = { f: 0, w: 'h', b: 'h', lc: false, wc: false };
  const start = add(boardOf(b0), r0, 0);
  // the three conditions of a pair: lose, for each of the loser's moves the pairs that answer it;
  // win, for each of the winner's race moves the pairs that play it on the board; flag, the pairs
  // with a clock elsewhere started or lost. A pair is in R when each has an option in R
  const expand = (id) => {
    const P = pairs[id], { bk, r, depth } = P;
    // settled: once the loser's queen has left the window or been taken, the pair is taken as is,
    // but for a winner's queen that a capture has displaced: the strategy's moves must still be
    // played from where it stands, until it is back where the race has it
    if (settled) {
      const b = boards.get(bk), lq = queenAt(b, loser);
      if (!lq || lq.startsWith('gone:')) {
        const wq = queenAt(b, winner);
        const home = sameSpot(wq, squareOf(r[winner], winner)) || r[winner] === 'x';
        // (but the loser's other pieces may still take the winner's queen, as a pawn takes back
        // a queen that has taken hers: a trade, which the race does not have)
        // (the flip pawn's capture on the exit it guards is the race's own `pxQ`)
        const hits = wq && !wq.startsWith('gone:') && r[winner] !== 'x' ? movesOf(bk, loser).filter(x => x.endsWith(`x${wq}`)) : [];
        const pxQ = (x) => loser === 'w' && exposed(r) && x[0] === 'P' && FLIP.has(x.slice(1, x.search(/[-x]/)));
        const lose = hits.map(x => [x, Int32Array.from(pxQ(x) ? [add(succ(bk, x), { ...r, b: 'x', f: r.f === 0 ? 2 : r.f }, depth + 1)].filter(o => o >= 0) : [])]);
        Object.assign(P, { lose, win: home ? [] : winOpts(r, bk, depth), flag: [] });
        return;
      }
    }
    // a queen of the loser's on a guarded exit is taken at once (the strategy's second rule)
    if (winner === 'w' && exposed(r)) {
      const r2 = { ...r, b: 'x', f: r.f === 0 ? 2 : r.f, t: 0 }, img = image(r, r2, winner, boards.get(bk));
      const ok = img && movesOf(bk, winner).includes(img);
      Object.assign(P, { lose: [], win: [[`pxQ ${img}`, Int32Array.from(ok ? [add(succ(bk, img), r2, depth + 1)].filter(o => o >= 0) : [])]], flag: [] });
      return;
    }
    if (ticking(r) && r.t) { Object.assign(P, { lose: [], win: winOpts(r, bk, depth), flag: [] }); return; }
    // the winner's clock elsewhere: the loser kills it at once (qxE there), which leaves this
    // window as it was, or it ticks to mate, and the strategy never moves here again but for pxQ
    // (with the loser's queens tracked by their squares, a queen of the winner's she takes here
    // is one the race never moves again)
    if (turns && settled && r.wc) { Object.assign(P, { lose: [], win: [], flag: [] }); return; }
    const lose = [];
    for (const m of movesOf(bk, loser)) {
      if (walls && isWall(bk, m)) { wallMoves.set(m, (wallMoves.get(m) ?? 0) + 1); continue; }
      const b1 = succ(bk, m), opts = [];
      // the winner takes the piece that has just moved (a queen that left the window is not taken)
      const to = m.startsWith('L') ? null : m.slice(m.search(/[-x]/) + 1);
      // the flip pawn taken (by the loser's queen)
      const took = (r2) => (r2.f < 3 && pawnState(boards.get(b1).rows) === null ? { ...r2, f: r2.f + 3 } : r2);
      // a capture may also be the strategy's own race move after the loser's (qxE, pxQ): then the
      // pair goes on from those two race moves
      if (to) {
        const after = area ? [...raceMoves(r, loser, ctx).map(([, r1]) => r1), ...areaMoves(r, queenAt(boards.get(b1), loser))] : [];
        for (const a of movesOf(b1, winner)) {
          if (!a.endsWith(`x${to}`)) continue;
          const b2 = succ(b1, a);
          opts.push(add(b2, took(r), depth + 1));
          for (const r1 of after) for (const [, r2] of raceMoves(took(r1), winner, ctx, boards.get(b1).rows)) if (image(took(r1), r2, winner, boards.get(b1)) === a) opts.push(add(b2, winnerMoved(r2), depth + 1));
        }
      }
      // the winner's clock queen beyond the window takes her where she steps onto its line with the
      // way clear: with settled pairs, answer enough (counted)
      // (unless a piece of the loser's takes back there: a trade, which the race does not have, and
      // she in turn sees the clock queen down the line)
      // (where a piece of the loser's takes back there, only another piece of the winner's taking
      // her at once answers it)
      if (settled && beyondSees(boards.get(b1))) {
        if (!guarded(b1, queenAt(boards.get(b1), loser), loser)) { seenFromBeyond.set(m, (seenFromBeyond.get(m) ?? 0) + 1); continue; }
        lose.push([m, Int32Array.from(opts.filter(o => o >= 0 && !queenAt(boards.get(pairs[o].bk), loser)))]);
        continue;
      }
      // with settled pairs, taking the loser's queen at once is answer enough
      const done = settled && opts.some(o => o >= 0 && !queenAt(boards.get(pairs[o].bk), loser));
      // settled: a queen of the loser's that takes a wall piece and stays has escaped; noted, and
      // taken as is
      if (!done && settled && m[0] === 'Q' && m.includes('x') && !KEY.has(to) && !(escape && sq(to)[1] <= escape)) {
        escapes.set(m, (escapes.get(m) ?? 0) + 1);
        continue;
      }
      const after = [...raceMoves(r, loser, ctx).map(([, r1]) => took(r1)), ...(waits(r) ? [took(r)] : []), ...(area ? areaMoves(r, queenAt(boards.get(b1), loser)).map(took) : [])];
      // `answer`: where the loser now threatens the winner's queen, the strategy answers at once: by
      // one of its race moves, or the capture above. Where the race itself has the capture (qxE, or
      // the flip pawn's pxQ), the strategy may also leave it to the race
      const wq = queenAt(boards.get(b1), winner);
      const raceCapture = (x) => (x.startsWith(`Q${HOME[loser]}`) && wq === '13,8' && r[winner] === 'E0') || (x[0] === 'P' && FLIP.has(x.slice(1, x.search(/[-x]/))));
      const threats = answer && wq && !wq.startsWith('gone:') ? movesOf(b1, loser).filter(x => x.endsWith(`x${wq}`)) : [];
      if (threats.length) for (const r1 of after) for (const [kind, r2] of raceMoves(r1, winner, ctx, boards.get(b1).rows)) for (const a of realize(r1, r2, kind, b1)) opts.push(add(succ(b1, a), winnerMoved(r2), depth + 1));
      // (the local search tries the capture first and these only if it fails)
      if (threats.every(raceCapture) && (!done || local)) for (const r1 of after) opts.push(add(b1, loserMoved(r1), depth + 1));
      lose.push([m, Int32Array.from(opts.filter(o => o >= 0))]);
    }
    // while the winner's clock ticks here, the winner has just moved, and the loser may move
    // elsewhere instead (her clock elsewhere is the board's, so only the turn changes)
    const win = ticking(r) ? [] : winOpts(r, bk, depth);
    const flag = ticking(r) ? [add(bk, { ...r, t: 1 }, depth)] : flagVariants(r).map(r2 => add(bk, r2, depth));
    Object.assign(P, { lose, win, flag });
  };
  const tooMany = () => { const e = new Error(`more than ${max} pairs`); e.boards = boards; e.pairs = pairs; return e; };
  const conditions = (P) => [
    ...P.lose.map(([m, opts]) => [`the loser's ${m}`, opts]),
    ...P.win.map(([k, opts]) => [`the winner's ${k}`, opts]),
    ...P.flag.map(o => ['a clock elsewhere', o < 0 ? new Int32Array(0) : Int32Array.of(o)]),
  ];
  let nextLog = 100000, expanded = 0;
  // inR: in R; gone: when a pair was found to fail (0: it never was), so each failing pair fails
  // on pairs found earlier (its reason)
  let inR, gone;
  const why = new Map();
  if (!local) {
    // every pair reachable from the start, then the greatest fixed point in rounds: a round drops
    // every pair that fails within what the rounds before left
    for (let id = 0; id < pairs.length; id++) {
      if (pairs.length > max) throw tooMany();
      expand(id);
      expanded++;
      if (pairs.length >= nextLog) { nextLog += 100000; log(`${pairs.length} pairs, ${boards.size} boards, ${pairs.length - id} to go`); }
    }
    inR = new Uint8Array(pairs.length).fill(1);
    gone = new Int32Array(pairs.length);
    let round = 0;
    for (;;) {
      round++;
      const drop = [];
      for (let id = 0; id < pairs.length; id++) {
        if (!inR[id]) continue;
        const bad = conditions(pairs[id]).find(([, opts]) => !opts.some(o => inR[o]));
        if (bad) drop.push([id, bad[0]]);
      }
      if (!drop.length) break;
      for (const [id, bad] of drop) { inR[id] = 0; gone[id] = round; why.set(id, { bad, round }); }
    }
  } else {
    // local: the same fixed point, from the start outwards. Each condition of a pair keeps one
    // option, its witness, which is expanded in turn; a pair fails when a condition runs out of
    // options, and each pair that kept it as a witness moves on to its next option. The pairs
    // expanded and not failed form a simulation, so the start's answer is the same as the
    // global search's, but only the witnesses' pairs are expanded
    const visit = [start], failed = [];
    let t = 0;
    const pick = (id, c) => {
      const P = pairs[id], opts = P.conds[c][1];
      let i = P.wit[c];
      while (i < opts.length && pairs[opts[i]].gone) i++;
      P.wit[c] = i;
      if (i === opts.length) {
        if (!P.gone) { P.gone = ++t; why.set(id, { bad: P.conds[c][0], round: P.gone }); failed.push(id); }
        return;
      }
      const o = opts[i];
      (pairs[o].deps ??= []).push(id, c);
      if (!pairs[o].conds) visit.push(o);
    };
    while (visit.length || failed.length) {
      if (failed.length) {
        const d = failed.pop(), deps = pairs[d].deps ?? [];
        for (let j = 0; j < deps.length; j += 2) {
          const id = deps[j], c = deps[j + 1], P = pairs[id];
          if (!P.gone && P.conds[c][1][P.wit[c]] === d) pick(id, c);
        }
        continue;
      }
      const id = visit.pop(), P = pairs[id];
      if (P.conds || P.gone) continue;
      if (pairs.length > max) throw tooMany();
      expand(id);
      expanded++;
      P.conds = conditions(P);
      P.wit = new Int32Array(P.conds.length);
      for (let c = 0; c < P.conds.length && !P.gone; c++) pick(id, c);
      if (expanded >= nextLog) { nextLog += 100000; log(`${expanded} expanded, ${pairs.length} pairs, ${boards.size} boards, ${visit.length} to go`); }
    }
    gone = Int32Array.from(pairs, P => P.gone ?? 0);
    inR = Uint8Array.from(pairs, P => (P.gone ? 0 : 1));
  }
  // the roots: pairs with a loser's move that nothing answers, a winner's move the board cannot
  // play, or a clock elsewhere that leaves no pair at all
  const rootOf = (P) => {
    for (const [m, opts] of P.lose ?? []) if (opts.length === 0) return `the loser's ${m}`;
    for (const [k, opts] of P.win ?? []) if (opts.length === 0) return `the winner's ${k}`;
    for (const o of P.flag ?? []) if (o < 0) return 'a clock elsewhere';
    return null;
  };
  const first = [...why].map(([id, w]) => ({ id, depth: pairs[id].depth, r: rkey(pairs[id].r), board: pairs[id].bk, why: w.bad, round: w.round, root: rootOf(pairs[id]) }))
    .sort((a, b) => a.depth - b.depth);
  // the pairs in R: all those left (global), or those expanded and not failed (local)
  const size = pairs.reduce((a, P, id) => a + (inR[id] && P.lose ? 1 : 0), 0);
  // why a pair fell out, as lines of play: at each loser's move that nothing answers, the option
  // that keeps the loser's queen where the race says (or a wait), followed down to a root
  const explain = (id, depth = 8, seen = new Set()) => {
    const P = pairs[id], out = [];
    if (inR[id] || depth === 0 || seen.has(id)) return out;
    seen.add(id);
    const lq = queenAt(boards.get(P.bk), loser);
    for (const [m, opts] of P.lose) {
      if (opts.some(o => inR[o])) continue;
      if (!opts.length) { out.push(`${m}: nothing answers it`); continue; }
      if (Math.max(...opts.map(o => gone[o])) >= gone[id]) continue;
      const exact = (o) => sameSpot(queenAt(boards.get(pairs[o].bk), loser), squareOf(pairs[o].r[loser], loser));
      const natural = [...opts].sort((a, b) => (exact(b) - exact(a)) || (gone[b] - gone[a]))[0];
      const others = [...opts].filter(o => o !== natural).map(o => `${rkey(pairs[o].r)}`).join(' ');
      out.push(`${m} [${rkey(pairs[natural].r)}]${others ? ` (also ${others})` : ''}`, ...explain(natural, depth - 1, seen).map(t => `  ${t}`));
      return out;
    }
    for (const [k, opts] of P.win) {
      if (opts.some(o => inR[o])) continue;
      if (!opts.length) { out.push(`winner: ${k} (not on the board)`); return out; }
      const o = [...opts].sort((a, b) => gone[b] - gone[a])[0];
      if (gone[o] >= gone[id]) continue;
      out.push(`winner: ${k} [${rkey(pairs[o].r)}]`, ...explain(o, depth - 1, seen).map(t => `  ${t}`));
      return out;
    }
    for (const o of P.flag) if (o < 0 || (!inR[o] && gone[o] < gone[id])) {
      out.push(`elsewhere: a clock [${o >= 0 ? rkey(pairs[o].r) : '-'}]`, ...(o >= 0 ? explain(o, depth - 1, seen).map(t => `  ${t}`) : []));
      return out;
    }
    return out.length ? out : [`(loser's queen ${lq})`];
  };
  const board = (id) => boards.get(pairs[id].bk);
  return { inR, pairs, size, expanded, start, ok: !!inR[start], first, boards: boards.size, board, escapes, seenFromBeyond, wallMoves, explain };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  useEngine(process.env.LATTICE_ENGINE ?? 'fast');
  const arg = (k, d) => { const a = process.argv.find(x => x.startsWith(`--${k}=`)); return a ? a.slice(k.length + 3) : d; };
  const all = process.argv.includes('--all');
  const flag = (k) => all && ['area', 'settled', 'loose', 'answer', 'turns', 'local'].includes(k) || process.argv.includes(`--${k}`);
  // --fix="11,9p 12,10." : squares changed from the reference window, each with its new piece
  const fix = Object.fromEntries(arg('fix', '').split(' ').filter(Boolean).map(t => [t.slice(0, -1), t.slice(-1)]));
  const opts = Object.fromEntries(['area', 'settled', 'displaced', 'loose', 'answer', 'turns', 'local', 'walls', 'anySquare', 'detour', 'wait'].map(k => [k, flag(k)]));
  // --escape=13 : explore the escapes onto rows 13 and below (the controller's), not cut them
  opts.escape = +arg('escape', 0);
  // --lurk="13,11 13,12" : squares of the loser's queen where the strategy starts no clock here
  opts.lurk = arg('lurk', '').split(' ').filter(Boolean);
  // --ext="nodetour branch" : changes to the race (see `raceMoves`)
  opts.ext = arg('ext', '').split(' ').filter(Boolean);
  for (const winner of arg('winner', 'w,b').split(',')) {
    const t = Date.now();
    let res;
    try {
      res = simulate({ winner, fix, ...opts, max: +arg('max', 2000000), log: (s) => console.log(`  ${s}`) });
    } catch (e) {
      if (!e.pairs) throw e;
      console.log(`winner ${winner}: ${e.message} (${((Date.now() - t) / 1000).toFixed(1)} s)`);
      continue;
    }
    console.log(`winner ${winner}: ${res.pairs.length} pairs (${res.expanded} expanded) on ${res.boards} boards, ${res.size} in R; the start ${res.ok ? 'is' : 'is not'} in R (${((Date.now() - t) / 1000).toFixed(1)} s)`);
    const counts = (m) => [...m].map(([k, n]) => `${k}×${n}`).join(' ');
    if (res.escapes.size) console.log(`  escapes (a queen of the loser's takes a wall piece and stays): ${counts(res.escapes)}`);
    if (res.seenFromBeyond.size) console.log(`  taken from beyond the window: ${counts(res.seenFromBeyond)}`);
    if (res.wallMoves.size) console.log(`  the walls' moves, left to their own analysis: ${counts(res.wallMoves)}`);
    if (res.ok) continue;
    for (const l of res.explain(res.start, +arg('depth', 14))) console.log(`  ${l}`);
    for (const f of res.first.filter(f => f.root).slice(0, +arg('show', 15))) console.log(`  depth ${f.depth} [${f.r}]: ${f.root}`);
  }
}

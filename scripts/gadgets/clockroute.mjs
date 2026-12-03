/**
 * The clocks' routes (docs/PSPACE-PLAN.md, "Clocks"): from the clock square E of
 * `CONTROLLER_CLOCK_ROWS` each clock's leg runs on through its wall, past a delay line of any
 * length, to a corner where it turns into a file of the region. Black's leg runs up x - y = 5
 * through White's wall, White's down x + y = 20 through Black's: White's route is Black's,
 * mirrored about y = 7.5 with the colours swapped.
 *
 *   node scripts/gadgets/clockroute.mjs [nb nw]   # check both routes with the JS engine
 *
 * The delay line's two ends were found with z3 (`scripts/design/delay.py --clock`); its middle
 * repeats, so the line can be cut there and stretched.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_CLOCK_ROWS, clockLeg, clockWatchers, exploreClock, runsOff } from './clock.mjs';
import { CONTROLLER_PARTED_LAYOUT } from './controller.mjs';

/**
 * The band under a corridor of the checkerboard's kind up and to the right, as under the v channel
 * of `CONTROLLER_V_ROWS`: by k = x - y - c (1 to 6) and the parity of x (odd, even). Black pawns
 * under the corridor, White's pawns that take on it, black pawns on even squares, then bishops
 * and pawns down to White's wall.
 */
export const V_BAND = { 1: 'pp', 2: 'PP', 3: '.p', 4: 'BP', 5: '.P', 6: 'BP' };

/**
 * The band under a delay line's pieces, k = 1 to 6: nothing under the pieces, so nothing pushes
 * into an eaten square behind the queen; black pawns beside them, so no pawn of White's takes on a
 * delay square; White's pawns that take a queen that leaves the line; empty squares; bishops; pawns.
 */
export const DELAY_ZONE = '.pP.BP';

/**
 * A delay line's two ends: the squares that differ from the plain construction (the plain band, the
 * corridor, the pieces with `DELAY_ZONE` in their rows), relative to the stop SB just before the
 * line (`entry`) and to the line's last piece (`exit`). SB is a stop: a queen may wait there, or
 * slide past it onto the first piece. The band's phase depends on the parity of x, and so do the
 * ends. The exit holds where the last piece's x is odd: z3 finds none where it is even
 * (`--ends exit --base`). There is an entry for each parity of SB's x, indexed by it. So a line of
 * any n >= 4 pieces works, with its last piece on an odd x. Found with `delay.py --vband --rev
 * --revband .pP.BP --ends --clock --loose --stops --pushes 1 --near 3` (8 pieces on 27 x 27, SB
 * odd; 13 on 33 x 33, SB even), then pared down with the engine.
 */
export const CLOCK_LINE = {
  entry: [
    { '1,-1': '.', '2,-1': 'P', '3,-1': '.', '1,0': '.', '2,0': 'p', '5,0': 'B', '2,1': 'p', '3,1': '.', '-1,2': 'R' },
    {
      '1,-3': 'B', '2,-3': 'P', '3,-3': 'B', '1,-2': '.', '2,-2': 'P', '3,-2': '.', '4,-2': 'P',
      '1,-1': '.', '2,-1': 'P', '3,-1': '.', '4,-1': 'P', '1,0': '.', '2,0': 'p', '3,0': '.', '4,0': 'P',
      '5,0': 'B', '6,0': 'P', '2,1': 'p', '3,1': '.', '0,3': 'R',
    },
  ],
  exit: {
    '2,-3': 'P', '1,-2': '.', '2,-2': 'P', '-4,-1': 'R', '0,-1': 'p', '1,-1': '.', '3,-1': 'B',
    '4,-1': 'R', '2,0': 'P', '3,0': '.', '4,0': 'B', '5,0': 'R', '6,0': 'B',
  },
  stop: 'before',
  min: 4,
};

/**
 * The corner where the leg turns up into a file, relative to the corner Z: the v channel's corner
 * in `CONTROLLER_V_ROWS`. The band under the leg ends on Z's anti-diagonal, and Z's x is odd.
 */
export const CLOCK_CORNER = {
  '1,-1': '.', '-3,-1': 'p', '-2,0': 'p', '-1,1': 'p', '2,-2': 'P',
  '-4,-3': '.', '-4,-2': '.', '-4,-1': 'B', '-4,0': 'R', '-4,1': 'B', '-4,2': '.',
};

const key = (x, y) => `${x},${y}`;
const swap = (p) => (p === '.' ? '.' : p === p.toUpperCase() ? p.toLowerCase() : p.toUpperCase());

/**
 * Black's route in the controller's coordinates: the squares it sets above the seam (y >= 12),
 * from x0 on (left of it the controller's own board holds the leg and its band), and the leg's spec
 * for `clockLeg`. The queen takes (14,9), slides on up x - y = 5 to SB = (sb, sb - 5), takes the n
 * pieces of the line, slides on to the corner Z = (zx, zx - 5) and up the file x = zx to y = top.
 * SB stands where the line's last piece, sb + n, has an odd x: by default on x = 27 or 28.
 */
export function blackRoute({ n, sb = firstStop(n), zx, top, line = CLOCK_LINE, x0 = 24 }) {
  if (n < line.min) throw new Error(`this line takes at least ${line.min} pieces`);
  if ((sb + n) % 2 !== 1) throw new Error("the line's last piece must stand on an odd x");
  if (zx % 2 !== 1 || zx < sb + n + 7) throw new Error('the corner must be odd and clear of the line');
  const m = new Map();
  const zy = zx - 5;
  // from x0 on, White's wall above the leg and the plain band under it, up to Z's anti-diagonal
  for (let y = x0 - 5; y <= top + 2; y++) for (let x = x0; x <= zx + 12; x++) {
    const k = x - y - 5;
    if (k >= 1 && k <= 6 && x + y <= 2 * zx - 5) m.set(key(x, y), V_BAND[k][x % 2 ? 0 : 1]);
    else if (k !== 0) m.set(key(x, y), 'P');
  }
  for (let x = x0; x <= zx; x++) m.set(key(x, x - 5), '.');
  for (let i = 1; i <= n; i++) {
    const x = sb + i, y = x - 5;
    m.set(key(x, y), 'P');
    for (let k = 1; k <= 6; k++) m.set(key(x + k, y), DELAY_ZONE[k - 1]);
  }
  const put = (o, patch) => { for (const [d, p] of Object.entries(patch)) { const [dx, dy] = d.split(',').map(Number); m.set(key(o[0] + dx, o[1] + dy), p); } };
  put([sb, sb - 5], line.entry[sb % 2]);
  put([sb + n, sb + n - 5], line.exit);
  for (let y = zy + 1; y <= top; y++) m.set(key(zx, y), '.');
  put([zx, zy], CLOCK_CORNER);
  const spec = line.stop === 'before'
    ? `1,1:0:1/1,1:${sb - 14}:${n}:s/1,1:${zx - sb - n}:0/0,1:0:0`
    : `1,1:0:1/1,1:${sb - 14}:${n}/1,1:1:0:s/1,1:${zx - sb - n - 1}:0/0,1:0:0`;
  return { m, spec, sb, zx };
}

/**
 * White's route: Black's for its own n and corner, mirrored (y -> 15 - y, colours swapped), with
 * the leg and its band below the controller's board (rows 1 to x0 - 20) laid as the mirror of the
 * plain band. White's queen takes (13,7) and (14,6) first, so the spec starts with those.
 */
export function whiteRoute({ x0 = 24, ...opts }) {
  const { m, spec, sb, zx } = blackRoute({ x0, ...opts });
  const w = new Map();
  for (const [k, p] of m) { const [x, y] = k.split(',').map(Number); w.set(key(x, 15 - y), swap(p)); }
  for (let y = 1; y > 20 - x0; y--) for (let x = 19 - y; x <= x0 + 16; x++) {
    const k = x + y - 20;
    w.set(key(x, y), k === 0 ? '.' : k >= 1 && k <= 6 ? swap(V_BAND[k][x % 2 ? 0 : 1]) : 'p');
  }
  const segs = spec.split('/').slice(1).map(t => { const [d, ...r] = t.split(':'); const [dx, dy] = d.split(',').map(Number); return [`${dx},${-dy}`, ...r].join(':'); });
  return { m: w, spec: ['0,-1:0:1', '1,-1:0:1', ...segs].join('/'), sb, zx };
}

/**
 * The board with both routes: `CONTROLLER_CLOCK_ROWS` at (0, B) on an N x N board, plain walls
 * around it, the kings in the corners. nb and nw are the clocks' delay pieces, any n >= 4 each; by
 * default each corner lies on the first of the region's files clear of its line. Returns the rows,
 * the layout and the clocks' watchers and gaps moved by B, and both legs' specs.
 */
export function clockRouteBoard({ nb = 8, nw = 8, sbb = firstStop(nb), sbw = firstStop(nw), zb, zw, B, N, line = CLOCK_LINE } = {}) {
  zb ??= nextFile(sbb + nb + 7); zw ??= nextFile(sbw + nw + 7);
  B ??= zw - 20 + 12; N ??= Math.max(zb + 8, B + zb - 5 + 14);
  const black = blackRoute({ n: nb, sb: sbb, zx: zb, top: N - B - 4, line });
  const white = whiteRoute({ n: nw, sb: sbw, zx: zw, top: B + 15 - 3, line });
  const base = CONTROLLER_CLOCK_ROWS, M = base.length;
  const at = new Map();
  for (let y = -B; y < N - B; y++) for (let x = 0; x < N; x++) at.set(key(x, y), y >= 12 ? 'P' : 'p');
  for (let y = 0; y < M; y++) for (let x = 0; x < M; x++) at.set(key(x, y), base[M - 1 - y][x]);
  at.set(key(0, M - 1), 'P'); at.set(key(0, 0), 'p');
  at.set(key(0, N - B - 1), 'K'); at.set(key(0, -B), 'k');
  for (const r of [black, white]) for (const [k, p] of r.m) if (at.has(k)) at.set(k, p);
  const rows = [];
  for (let y = N - B - 1; y >= -B; y--) { let s = ''; for (let x = 0; x < N; x++) s += at.get(key(x, y)); rows.push(s); }
  const L = Object.fromEntries(Object.entries(CONTROLLER_PARTED_LAYOUT).map(([k, [x, y]]) => [k, [x, y + B]]));
  const up = (s) => { const [x, y] = s.split(',').map(Number); return key(x, y + B); };
  const W0 = clockWatchers(CONTROLLER_PARTED_LAYOUT);
  const watchers = Object.fromEntries(Object.entries(W0).map(([side, o]) => [side, Object.fromEntries(Object.entries(o).map(([st, l]) => [st, l.map(up)]))]));
  return { rows, B, L, watchers, gaps: { b: [up('13,10')], w: [] }, specs: { b: black.spec, w: white.spec }, corners: { b: [zb, zb - 5 + B], w: [zw, 20 - zw + B] } };
}

/** The default SB: on x = 27 or 28, so that the line's last piece stands on an odd x. */
function firstStop(n) { return 27 + (n % 2); }

/** The region's files lie six apart, on x = 1 (mod 6) in the controller's coordinates, like the v and not-v files (x = 19, 13). */
export function nextFile(x) { return x + ((((1 - x) % 6) + 6) % 6); }

/**
 * The controller's own 30 x 30 window of a route board, kings in its corners, for the controller's
 * checks (`checkControllerV`): what the routes changed there must leave its scenarios intact.
 */
export function controllerWindow({ rows, B }) {
  const N = rows.length, M = CONTROLLER_CLOCK_ROWS.length;
  const w = [];
  for (let y = M - 1; y >= 0; y--) w.push(rows[N - 1 - (y + B)].slice(0, M));
  w[0] = 'K' + w[0].slice(1);
  w[M - 1] = 'k' + w[M - 1].slice(1);
  return w;
}

/**
 * Engine check of both routes (`exploreClock` on the whole board): every position of each clock's
 * progress from E to the file, with all of the other side's pushes into emptied squares. Returns
 * the errors by side, with `answerable` and `positions`.
 */
export function checkClockRoutes(board) {
  const { rows, L, watchers, gaps, specs } = board;
  const N = rows.length, out = {};
  for (const side of ['b', 'w']) {
    const leg = clockLeg(L, N, specs[side]);
    out[side] = exploreClock(rows, L, side, leg, { watchers: watchers[side], gaps: gaps[side], upTo: runsOff(leg, N) });
  }
  return out;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [nb = 8, nw = 8] = process.argv.slice(2).map(Number);
  const board = clockRouteBoard({ nb, nw });
  const res = checkClockRoutes(board);
  let bad = false;
  for (const side of ['b', 'w']) {
    const e = res[side];
    const name = side === 'b' ? "Black's clock" : "White's clock";
    if (e.length) { bad = true; console.log(`${name}:\n  ${e.join('\n  ')}`); } else console.log(`${name} (${side === 'b' ? nb : nw} delay pieces, ${board.specs[side]}): every position holds (${e.positions}); answerable ${e.answerable.join(' ')}`);
  }
  console.log(`board ${board.rows.length} x ${board.rows.length}, the controller at (0, ${board.B})`);
  if (bad) process.exitCode = 1;
}

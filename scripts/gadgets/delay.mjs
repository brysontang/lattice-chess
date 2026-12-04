/**
 * Delay lines (docs/PSPACE-PLAN.md, "Altars"): k white pieces on consecutive squares of a hostile
 * corridor through White's wall, which a black queen eats one by one. They hold a queen back by
 * exactly k moves, to even out the timing of Black's attacks.
 *
 *   node scripts/gadgets/delay.mjs     # check delay lines of 3 to 9 pieces, both ways
 *
 * The walls were found with z3 (`scripts/design/delay.py --dir d --k 5 --size 21 --period`), with
 * the walls around the middle pieces repeating along the corridor. `stretch` repeats that period
 * to make a delay line of any length, and the engine checks each one.
 */
import { pathToFileURL } from 'node:url';
import { legal, variant } from './controller.mjs';
import { cleanCapture } from './crossing.mjs';

/** Up and to the right: the pieces are pawns, which attack away from the queen behind them. */
export const DELAY_UP = {
  dir: [1, 1],
  del: ['9,9', '10,10', '11,11', '12,12', '13,13'],
  rows: [
    'KPPPPPPPPPPPPPPPPPPPP',
    'PPPPPPPPPPPPPPPPPPPPP',
    'PPPPPPPPPPPPPPPPPP.PP',
    'PPPPPPPPPPPPPBBRP.BPP',
    'PPPPPPPPPPPPPBRB.BPPP',
    'PPPPPPPPPPPBRRB.BPPPP',
    'PPPPPPPPPPBRPB.BPPPPP',
    'PPPPPPPPPBRPBPBPPRPPP',
    'PPPPPPPPBRPBPBRPBPPPP',
    'PPPPPPPBRPBPBRBBPPPPP',
    'PPPPPPBBPBPBRBBPPPPPP',
    'PPPPPPBRBPBRBBPPPPPPP',
    'PPPPPBPB.BRBBPPPPPPPP',
    'PPPPP.P.BPBRPPPPPPPPP',
    'PPPPPB.BPBRPPPPPPPPPP',
    'PPPPP.BPRRPPPPPPPPPPP',
    'PPPP.BPPPPPPPPPPPPPPP',
    'PPPPBPPPPPPPPPPPPPPPP',
    'PPPPPPPPPPPPPPPPPPPPP',
    'ppppppppppppppppppppp',
    'kpppppppppppppppppppp',
  ],
};

/** Down and to the right: a pawn would attack the queen behind it, so the pieces are rooks. */
export const DELAY_DOWN = {
  dir: [1, -1],
  del: ['7,13', '8,12', '9,11', '10,10', '11,9'],
  rows: [
    'KPPPPPPPPPPPPPPPPPPPP',
    'PPPPPPPPPPPPPPPPPPPPP',
    'PP.PPPPPPPPPPPPPPPPPP',
    'PPB.P.BRPPPPPPPPPPPPP',
    'PPPB.BRBPPPPPPPPPPPPP',
    'PPPPB.BPBBPPPPPPPPPPP',
    'PPPBPB.BPBBPPPPPPPPPP',
    'PPPRBPBRBPBBPPPPPPPPP',
    'PPPPPBRBRBPBBPPPPPPPP',
    'PPPPPPBRBRBPBBPPPPPPP',
    'PPPPPPBBRBRBPRPPPPPPP',
    'PPPPPPPBBRBRBPRRPPPPP',
    'PPPPPPPPBBRB.BRRPPPPP',
    'PPPPPPPPPRBPB.BRPPPPP',
    'PPPPPPPPPPPRPB.BPPPPP',
    'PPPPPPPPPPPRBPB.PPPPP',
    'PPPPPPPPPPPPPPPB.PPPP',
    'PPPPPPPPPPPPPPPPBPPPP',
    'PPPPPPPPPPPPPPPPPPPPP',
    'ppppppppppppppppppppp',
    'kpppppppppppppppppppp',
  ],
};

const sq = (k) => k.split(',').map(Number);
const key = ([x, y]) => `${x},${y}`;
const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];

/**
 * The delay line with k >= 3 pieces instead of 5: the walls around the first two pieces and the
 * last two are kept, and the walls around the middle piece are repeated in between. The board
 * grows by one square each way per extra piece. Returns { rows, del, line }, line being every
 * corridor square in order.
 */
export function stretch(spec, k) {
  const { rows, dir, del } = spec;
  // with one or two pieces the walls of the first piece would meet those of the last, which z3
  // never put side by side
  if (k < 3) throw new Error('stretch: a delay line needs at least 3 pieces');
  const N = rows.length;
  const K0 = del.length;          // 5 in the boards above
  const grow = Math.max(0, k - K0);
  const N2 = N + grow;
  const D1 = sq(del[0]);
  const lift = dir[1] < 0 ? grow : 0;
  const T1 = [D1[0], D1[1] + lift];
  const along = (s, o) => ((s[0] - o[0]) * dir[0] + (s[1] - o[1]) * dir[1]) / 2;
  const src = (x, y) => (x >= 0 && y >= 0 && x < N && y < N ? rows[N - 1 - y][x] : null);
  const out = Array.from({ length: N2 }, (_, y) => Array.from({ length: N2 }, () => (y >= 2 ? 'P' : 'p')));
  out[N2 - 1][0] = 'K';
  out[0][0] = 'k';
  for (let y = 0; y < N2; y++) {
    for (let x = 0; x < N2; x++) {
      const a = along([x, y], T1);
      let from;
      if (a <= 2) from = [x - T1[0] + D1[0], y - T1[1] + D1[1]];
      else if (a >= k - 3) {
        const m = k - K0;
        from = [x - m * dir[0] - T1[0] + D1[0], y - m * dir[1] - T1[1] + D1[1]];
      } else {
        const m = Math.floor(a) - 2;
        from = [x - m * dir[0] - T1[0] + D1[0], y - m * dir[1] - T1[1] + D1[1]];
      }
      // copy the walls next to the corridor; elsewhere the board is plain wall
      const off = Math.abs((from[0] - D1[0]) * dir[1] - (from[1] - D1[1]) * dir[0]) / 2;
      const c = src(from[0], from[1]);
      if (c && off <= 4 && from[1] >= 2 && from[1] <= N - 2) out[y][x] = c;
    }
  }
  const outRows = [];
  for (let y = N2 - 1; y >= 0; y--) outRows.push(out[y].join(''));
  const newDel = Array.from({ length: k }, (_, i) => key([T1[0] + i * dir[0], T1[1] + i * dir[1]]));
  const line = [];
  for (let t = -N2; t <= N2; t++) {
    const s = [T1[0] + t * dir[0], T1[1] + t * dir[1]];
    if (s[0] < 0 || s[1] < 0 || s[0] >= N2 || s[1] >= N2) continue;
    const c = outRows[N2 - 1 - s[1]][s[0]];
    if (c === '.' || newDel.includes(key(s))) line.push(key(s));
  }
  return { rows: outRows, del: newDel, line };
}

/**
 * Engine check of a delay line: with no queen nobody moves; on every corridor square before and
 * after the line a queen is lost; a queen that has eaten D_i (and every piece before it) is safe,
 * White has no move, and the queen's moves off the corridor lose it; once it has passed, White
 * still has no move. Returns a list of errors.
 */
export function checkDelay({ rows, del, line }) {
  const errs = [];
  const corr = new Set(line);
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.join(' ')}`);
  }
  const first = line.indexOf(del[0]);
  const last = line.indexOf(del[del.length - 1]);
  const eatenAll = Object.fromEntries(del.map(k => [k, '.']));
  line.forEach((k, i) => {
    if (i < first && !cleanCapture(variant(rows, { [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
    if (i > last && !cleanCapture(variant(rows, { ...eatenAll, [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
  });
  const eaten = {};
  for (const k of del) {
    const r = variant(rows, { ...eaten, [k]: 'q' });
    const w = legal(r, 'w');
    if (w.length) errs.push(`queen on ${k}: White moves ${w.join(' ')}`);
    for (const mv of legal(r, 'b')) {
      const t = target(mv);
      if (!mv.startsWith('Q' + k)) errs.push(`queen on ${k}: Black moves ${mv}`);
      else if (!corr.has(t) && !cleanCapture(variant(r, { [k]: '.', [t]: 'q' }), 'w', t)) errs.push(`queen on ${k}: ${mv} does not lose it`);
    }
    eaten[k] = '.';
  }
  const w = legal(variant(rows, eaten), 'w');
  if (w.length) errs.push(`after the queen has passed, White moves ${w.join(' ')}`);
  return errs;
}

export function check({ quiet = false, upTo = 9 } = {}) {
  let ok = true;
  for (const [name, spec] of [['up', DELAY_UP], ['down', DELAY_DOWN]]) {
    for (let k = 3; k <= upTo; k++) {
      const errs = checkDelay(stretch(spec, k));
      ok &&= errs.length === 0;
      if (!quiet || errs.length) console.log(`${errs.length ? 'FAIL' : 'OK  '} delay line ${name}, ${k} pieces${errs.length ? '\n  ' + errs.join('\n  ') : ''}`);
    }
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}

/**
 * Black's attack on one clause, end to end (docs/PSPACE-PLAN.md, "Altars"): an altar, a delay
 * line and the coup-de-grace channel, put together on one board along the altar's exit.
 *
 *   node scripts/gadgets/attack.mjs     # build the attack and check it with the JS engine
 *
 * Each gadget was found with z3 in its own patch of White's wall. `compose` lays out the
 * corridors on a plain wall (a pawn under a corridor square becomes a bishop, as everywhere), then
 * pastes onto it what each gadget changed in its own board, moved into place. The engine then
 * plays the whole attack: two queens waiting below the altar mate White, one never does.
 */
import { pathToFileURL } from 'node:url';
import { legal, variant } from './controller.mjs';
import { load } from './race.mjs';
import { ALTAR } from './altar.mjs';
import { DELAY_DOWN, stretch } from './delay.mjs';
import { MATE } from './mate.mjs';
import { explore, solve, forces, at } from './altar.mjs';

const sq = (k) => k.split(',').map(Number);
const key = ([x, y]) => `${x},${y}`;

/** A plain wall (White's from row 2 up, Black's below) with the corridors cut into it. */
export function background(N, corridor, { kings = true } = {}) {
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, () => (y >= 2 ? 'P' : 'p')));
  if (kings) g[N - 1][0] = 'K';
  g[0][0] = 'k';
  const corr = new Set(corridor);
  for (const k of corridor) {
    const [x, y] = sq(k);
    g[y][x] = '.';
  }
  for (const k of corridor) {
    const [x, y] = sq(k);
    if (y > 0 && !corr.has(key([x, y - 1])) && g[y - 1][x] === 'P') g[y - 1][x] = 'B';
  }
  return g;
}

/** The squares where a gadget's board differs from the plain wall with its corridors. */
export function patch(rows, corridor) {
  const N = rows.length;
  const bg = background(N, corridor, { kings: false });
  const out = {};
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const c = rows[N - 1 - y][x];
      if (c !== bg[y][x] && !(c === 'K' && x === 0 && y === N - 1)) out[key([x, y])] = c;
    }
  }
  return out;
}

const moveBy = (k, [dx, dy]) => { const [x, y] = sq(k); return key([x + dx, y + dy]); };
const shift = (obj, d) => Object.fromEntries(Object.entries(obj).map(([k, v]) => [moveBy(k, d), v]));

/**
 * The attack: the altar with its corridor and stops, its exit running down to the right through
 * a delay line of k pieces (k >= 3), and the coup-de-grace channel crossing the exit at its
 * junction. Returns { rows, queue, X, K }.
 */
export function compose({ k = 3, N = 52, at: A0 = [12, 34], gap = 6 } = {}) {
  // the altar, moved so that its square A lands on A0
  const A = sq(ALTAR.A);
  const dA = [A0[0] - A[0], A0[1] - A[1]];
  const altarCorr = [...ALTAR.below, ALTAR.A, ...ALTAR.del, ...ALTAR.beyond];
  const altarPatch = shift(patch(ALTAR.rows, altarCorr), dA);
  // the exit runs down and to the right from A0
  const exitSq = (t) => key([A0[0] + t, A0[1] - t]);
  // the delay line starts `gap` squares past the altar's own delay pieces
  const d = stretch(DELAY_DOWN, k);
  const t1 = ALTAR.del.length + 1 + gap;                 // where its first piece goes
  const dD = (() => { const [x, y] = sq(d.del[0]); const [tx, ty] = sq(exitSq(t1)); return [tx - x, ty - y]; })();
  const delayPatch = shift(patch(d.rows, d.line), dD);
  // the junction, `gap` squares past the delay line
  const tX = t1 + k + gap;
  const X = sq(exitSq(tX));
  const dM = [X[0] - sq(MATE.X)[0], X[1] - sq(MATE.X)[1]];
  const mateCorr = [MATE.J, ...MATE.channel, ...MATE.exitIn, ...MATE.exitOn];
  const matePatch = shift(patch(MATE.rows, mateCorr), dM);
  const K = moveBy(MATE.K, dM);
  // the corridors of the whole attack
  const inside = ([x, y]) => x >= 1 && x <= N - 2 && y >= 4 && y <= N - 3;
  const corridor = [];
  for (let t = 1; inside([A0[0] - t, A0[1] - t]); t++) corridor.push(key([A0[0] - t, A0[1] - t]));
  for (let t = 0; t <= tX + 3; t++) corridor.push(exitSq(t));
  for (const c of MATE.channel.slice(0, 6)) corridor.push(moveBy(c, dM));
  corridor.push(moveBy(MATE.J, dM));
  const g = background(N, corridor, { kings: false });
  const put = (p) => { for (const [k2, v] of Object.entries(p)) { const [x, y] = sq(k2); if (x >= 0 && y >= 0 && x < N && y < N) g[y][x] = v; } };
  put(delayPatch);
  put(matePatch);
  put(altarPatch);
  // the delay line's own pieces and the altar's pieces sit on the exit
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  return { rows, queue: ALTAR.queue.map(q => moveBy(q, dA)), X: key(X), K, corridor };
}

/**
 * Engine check: with no queen nobody moves; two queens at the altar's stops mate in exactly
 * `want` moves against every defence (queens moving only along the corridors), and not sooner
 * against White taking queens whenever it can; one queen, at either stop, never mates.
 */
export function checkAttack(att, want) {
  const { rows, queue, X, corridor } = att;
  const errs = [];
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.join(' ')}`);
  }
  const corr = new Set(corridor);
  const target = (mv) => mv.match(/[-x](\d+,\d+)$/)[1];
  const goal = (r) => at(r, sq(X)) === 'q';
  const noQueen = (r) => !r.some(row => row.includes('q'));
  const queenTaken = (r, t, mv) => t === 'b' || at(r, sq(target(mv))) === 'q';
  for (const qs of [[queue[0]], [queue[1]], queue]) {
    const start = variant(rows, Object.fromEntries(qs.map(q => [q, 'q'])));
    let g;
    try {
      g = explore(start, 'b', { max: 200000, stop: r => goal(r) || noQueen(r), only: queenTaken, eager: 'w' });
    } catch (e) {
      errs.push(`queens on ${qs.join(' ')}: ${e.message} (a queen gets loose)`);
      continue;
    }
    const dist = solve(g, goal).get('b:' + start.join('/'));
    if (qs.length === 1) {
      if (dist !== Infinity) errs.push(`one queen on ${qs[0]} mates in ${dist}`);
      continue;
    }
    if (dist < want) errs.push(`two queens mate in ${dist} < ${want}`);
    if (!forces(start, goal, want, { only: (r, mv) => corr.has(target(mv)) })) errs.push(`two queens do not mate in ${want}`);
  }
  // reaching the junction is mate
  const st = load(variant(rows, { [X]: 'q' }), 'w').getStatus();
  if (st.outcome !== 'checkmate') errs.push(`a queen at the junction is not mate (${st.outcome ?? 'game goes on'})`);
  return errs;
}

export function check({ quiet = false, ks = [3, 4] } = {}) {
  let ok = true;
  for (const k of ks) {
    const att = compose({ k });
    // two captures on A, the altar's two delay pieces, k more, and the slide to the junction
    const want = 2 + ALTAR.del.length + k + 1;
    const errs = checkAttack(att, want);
    ok &&= errs.length === 0;
    if (!quiet || errs.length) console.log(`${errs.length ? 'FAIL' : 'OK  '} attack with a delay line of ${k}: two queens mate in ${want} moves${errs.length ? '\n  ' + errs.join('\n  ') : ''}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === '--show') console.log(compose({ k: +(process.argv[3] ?? 3) }).rows.join('\n'));
  else if (!check()) process.exitCode = 1;
}

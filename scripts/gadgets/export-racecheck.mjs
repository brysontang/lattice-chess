/**
 * Positions of the race game for `lake exe racecheck` (lean/RaceCheck.lean), which recomputes
 * every move and the winner's strategy with the Lean definitions (lean/LatticeChess/Race.lean) and
 * reports every disagreement.
 *
 *   node scripts/gadgets/export-racecheck.mjs [--plays=200 --seed=1] | (cd lean && lake exe racecheck)
 *
 * For each instance built from a QBF it first writes the QBF, from which Lean rebuilds the spec
 * (`specOf` in lean/LatticeChess/RaceSpec.lean) and compares it with the script's.
 *
 * The game is played with crossing over (gamerace.mjs --foreign), as Lean's always is: the loser's
 * queens arrived at their clause islands may change corridors.
 *
 * For the tiny instance, every QBF with one variable a side, the two-round and four-literal QBFs,
 * and a few random ones, it plays the winner's strategy against random moves of the other side's
 * from the start to mate, and writes each position on the way once: its moves, each with the
 * position it leads to, and (the winner to move) the strategy's move. Some plays start from random
 * pushes, so that the other side's deviations from every stage of the G3 game are covered.
 */
import { raceGame, qbfValue, smallQBFs } from './gamerace.mjs';
import { specOf, QBF, TINY } from './instance.mjs';

const args = Object.fromEntries(process.argv.slice(2).map(a => { const [k, v] = a.replace(/^--/, '').split('='); return [k, v ?? true]; }));
const plays = +(args.plays ?? 200);
let seed = +(args.seed ?? 1);
const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % k; };

const instances = [
  { name: 'tiny', spec: TINY, winner: qbfValue(QBF.tiny) ? 'w' : 'b' },
  ...smallQBFs().map(({ name, qbf }) => ({ name, qbf, spec: specOf(qbf), winner: qbfValue(qbf) ? 'w' : 'b' })),
  { name: 'two', qbf: QBF.two, spec: specOf(QBF.two), winner: qbfValue(QBF.two) ? 'w' : 'b' },
  { name: 'four', qbf: QBF.four, spec: specOf(QBF.four), winner: qbfValue(QBF.four) ? 'w' : 'b', t: 4, c: 5 },
];
// a few random QBFs of two rounds, as gamerace.mjs --random draws them
for (let m = 0; m < 4; m++) {
  const n = 1 + rnd(2);
  const phi = Array.from({ length: 1 + rnd(4) }, () => {
    const cl = [];
    if (rnd(2)) cl.push({ y: true, i: rnd(n), pos: !!rnd(2) });
    const xs = [...Array(n).keys()].sort(() => rnd(2) - 0.5).slice(0, rnd(Math.min(n, 3 - cl.length) + 1));
    for (const i of xs) cl.push({ y: false, i, pos: !!rnd(2) });
    return cl.length ? cl : [{ y: false, i: rnd(n), pos: !!rnd(2) }];
  });
  instances.push({ name: `random ${m}`, qbf: { n, phi }, spec: specOf({ n, phi }), winner: qbfValue({ n, phi }) ? 'w' : 'b', t: 3 });
}

// a QBF as RaceCheck.lean reads it: `qbf n x0,-y1;…`
const qbfLine = ({ n, phi }) =>
  `qbf ${n} ${phi.map(cl => cl.map(l => `${l.pos ? '' : '-'}${l.y ? 'y' : 'x'}${l.i}`).join(',')).join(';') || '-'}`;

let total = 0;
for (const { qbf, spec, winner, t = 2, c = 1 } of instances) {
  const G = raceGame(spec, { t, c, winner, foreign: true });
  const X = winner === 'w' ? 0 : 1;
  const L = G.lean;
  if (qbf) console.log(qbfLine(qbf));
  console.log(`spec ${L.spec()}`);
  const seen = new Set();
  const show = (d, N) => `${L.kind(d)}=${L.key(N)}`;
  for (let k = 0; k < plays; k++) {
    let S = G.start();
    for (let step = 0; step < 300; step++) {
      const ms = G.moves(S), id = L.key(S);
      const mine = S.turn === X ? G.strategy(S) : null;
      if (!seen.has(id)) {
        seen.add(id);
        total++;
        const all = ms.map(([, N, , d]) => show(d, N)).sort().join(' ');
        console.log(`pos ${id}\t${all}\t${S.turn === X ? (mine ? show(mine[3], mine[1]) : '-') : '.'}`);
      }
      // the winner plays its strategy; the other side moves at random, early on mostly pushing
      // (a third of the plays), so that positions after deviations at every stage come up
      const sets = ms.filter(([, , , d]) => d.kind === 'set');
      const m = S.turn === X ? mine : k % 3 === 0 && sets.length && rnd(4) ? sets[rnd(sets.length)] : ms[rnd(ms.length)];
      if (!m) break;
      const [, N] = m;
      if (N.R[S.turn] === 0 || N.tl[S.turn] === 0) break;
      S = N;
    }
  }
}
console.error(`${total} positions`);

/**
 * The boards of `buildInstance` (instance.mjs), for `lake exe boardcheck` (lean/BoardCheck.lean),
 * which builds each again from its QBF with the Lean definitions (lean/LatticeChess/Instance.lean)
 * and compares the two square by square.
 *
 *   node scripts/gadgets/export-boardcheck.mjs [--small --random=3 --seed=1] | (cd lean && lake exe boardcheck)
 *
 * For each QBF it writes a `qbf` line (as for racecheck), a `board N Y0` line and the board's N
 * rows, top first: the tiny, two-round and four-literal QBFs, with `--small` every QBF with one
 * variable a side, and `--random` random ones of up to two rounds (as export-racecheck.mjs draws
 * them).
 */
import { buildInstance, specOf, QBF } from './instance.mjs';
import { smallQBFs } from './gamerace.mjs';

const args = Object.fromEntries(process.argv.slice(2).map(a => { const [k, v] = a.replace(/^--/, '').split('='); return [k, v ?? true]; }));
let seed = +(args.seed ?? 1);
const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % k; };

const qbfs = [QBF.tiny, QBF.two, QBF.four].map(({ n, phi }) => ({ n, phi }));
if (args.small) qbfs.push(...smallQBFs().map(s => s.qbf));
for (let m = 0; m < +(args.random ?? 3); m++) {
  const n = 1 + rnd(2);
  const phi = Array.from({ length: 1 + rnd(4) }, () => {
    const cl = [];
    if (rnd(2)) cl.push({ y: true, i: rnd(n), pos: !!rnd(2) });
    const xs = [...Array(n).keys()].sort(() => rnd(2) - 0.5).slice(0, rnd(Math.min(n, 3 - cl.length) + 1));
    for (const i of xs) cl.push({ y: false, i, pos: !!rnd(2) });
    return cl.length ? cl : [{ y: false, i: rnd(n), pos: !!rnd(2) }];
  });
  qbfs.push({ n, phi });
}

// a QBF as RaceCheck.lean and BoardCheck.lean read it: `qbf n x0,-y1;…`
const qbfLine = ({ n, phi }) =>
  `qbf ${n} ${phi.map(cl => cl.map(l => `${l.pos ? '' : '-'}${l.y ? 'y' : 'x'}${l.i}`).join(',')).join(';') || '-'}`;

for (const q of qbfs) {
  const I = buildInstance(specOf(q));
  process.stdout.write(`${qbfLine(q)}\nboard ${I.N} ${I.Y0}\n${I.rows.join('\n')}\n`);
}
console.error(`${qbfs.length} boards`);

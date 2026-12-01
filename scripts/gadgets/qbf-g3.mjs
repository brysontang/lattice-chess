/**
 * Checks Step 1 of Theorem D (docs/COMPLEXITY.md §5): the encoding of a QBF
 *   ∃x0 ∀y0 … ∃x(n-1) ∀y(n-1) φ   (φ in CNF)
 * as a Stockmeyer–Chandra G3 game in which every play ends within 2n + 2 moves.
 *
 *   node scripts/gadgets/qbf-g3.mjs [instances]
 *
 * For random QBFs it checks that
 *   1. White wins the G3 game iff the QBF is true (brute force on both sides);
 *   2. when the QBF is false, Black forces White's loss within n + 1 White turns;
 *   3. along every intended line, the only flips that do not lose at once are the intended
 *      ones (a_j / b_j for White, c_j / d_j for Black, then z iff φ holds).
 */
import { pathToFileURL } from 'node:url';

// Variable numbering: a_i = 4i, b_i = 4i+1, c_i = 4i+2, d_i = 4i+3, z = 4n.
const A = i => 4 * i, B = i => 4 * i + 1, C = i => 4 * i + 2, D = i => 4 * i + 3;

/** literal = { y: bool, i, pos: bool }; clause = literal[]; φ = clause[] */
export function encode(n, phi) {
  const Z = 4 * n;
  const T = (...lits) => lits; // a term: [variable, required value] pairs
  const falsifier = l => (l.y ? (l.pos ? [D(l.i), true] : [C(l.i), true])
    : (l.pos ? [B(l.i), true] : [A(l.i), true]));
  const wLose = [], bLose = [];
  for (let i = 0; i < n; i++) {
    wLose.push(T([A(i), true], [B(i), true]));
    wLose.push(T([C(i), true], [A(i), false], [B(i), false]), T([D(i), true], [A(i), false], [B(i), false]));
    bLose.push(T([C(i), true], [D(i), true]));
    if (i + 1 < n) {
      wLose.push(T([A(i + 1), true], [A(i), false], [B(i), false]), T([B(i + 1), true], [A(i), false], [B(i), false]));
      bLose.push(T([C(i + 1), true], [C(i), false], [D(i), false]), T([D(i + 1), true], [C(i), false], [D(i), false]));
      bLose.push(T([A(i + 1), true], [C(i), false], [D(i), false]), T([B(i + 1), true], [C(i), false], [D(i), false]));
    }
  }
  // White ended before choosing x_{n-1} (G3.lean's wFixed); Black's attack in chess carries
  // literals of White's variables either way, but its own only positively
  wLose.push(T([Z, true], [A(n - 1), false], [B(n - 1), false]));
  bLose.push(T([Z, true], [C(n - 1), false], [D(n - 1), false]));
  for (const clause of phi) wLose.push(T([Z, true], ...clause.map(falsifier)));
  const wVars = [], bVars = [];
  for (let i = 0; i < n; i++) { wVars.push(A(i), B(i)); bVars.push(C(i), D(i)); }
  wVars.push(Z);
  return { wVars, bVars, wLose, bLose, nVars: 4 * n + 1 };
}

const holds = (f, a) => f.some(t => t.every(([v, val]) => a[v] === val));
const flip = (a, v) => { const b = a.slice(); b[v] = !b[v]; return b; };

/** White to move forces a win within k of its turns. */
export function wWins(G, a, k) {
  if (k === 0) return false;
  return G.wVars.some(v => {
    const a1 = flip(a, v);
    if (holds(G.wLose, a1)) return false;
    return G.bVars.every(u => { const a2 = flip(a1, u); return holds(G.bLose, a2) || wWins(G, a2, k - 1); });
  });
}
/** Black forces White's loss within k White turns (White to move). */
export function wLoses(G, a, k) {
  return G.wVars.every(v => {
    const a1 = flip(a, v);
    if (holds(G.wLose, a1)) return true;
    if (k === 0) return false;
    return G.bVars.some(u => { const a2 = flip(a1, u); return !holds(G.bLose, a2) && wLoses(G, a2, k - 1); });
  });
}

export function qbfValue(n, phi) {
  const go = (i, xs, ys) => {
    if (i === n) return phi.every(cl => cl.some(l => (l.y ? ys[l.i] : xs[l.i]) === l.pos));
    return [true, false].some(x => [true, false].every(y => go(i + 1, [...xs, x], [...ys, y])));
  };
  return go(0, [], []);
}

/** Along every intended line, only the intended flips survive. */
function forcedLines(G, n, phi) {
  const survivors = (a, vars, lose) => vars.filter(v => !holds(lose, flip(a, v)));
  const walk = (a, j, xs, ys) => {
    if (j === n) {
      const phiTrue = phi.every(cl => cl.some(l => (l.y ? ys[l.i] : xs[l.i]) === l.pos));
      const ws = survivors(a, G.wVars, G.wLose);
      if (JSON.stringify(ws) !== JSON.stringify(phiTrue ? [4 * n] : [])) return false;
      if (phiTrue && survivors(flip(a, 4 * n), G.bVars, G.bLose).length !== 0) return false;
      return true;
    }
    const ws = survivors(a, G.wVars, G.wLose);
    if (JSON.stringify(ws) !== JSON.stringify([A(j), B(j)])) return false;
    return [true, false].every(x => {
      const a1 = flip(a, x ? A(j) : B(j));
      const bs = survivors(a1, G.bVars, G.bLose);
      if (JSON.stringify(bs) !== JSON.stringify([C(j), D(j)])) return false;
      return [true, false].every(y => walk(flip(a1, y ? C(j) : D(j)), j + 1, [...xs, x], [...ys, y]));
    });
  };
  return walk(new Array(G.nVars).fill(false), 0, [], []);
}

let seed = 7;
function rand(k) { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % k; }

export function check(instances = 20000) {
  let ok = true, trues = 0;
  seed = 7;
  for (let t = 0; t < instances; t++) {
    const n = 1 + rand(3);
    // half the instances get many clauses, so false QBFs are well represented
    const clauses = rand(2) === 0 ? rand(5) : 3 + rand(8);
    const phi = Array.from({ length: clauses }, () =>
      Array.from({ length: 1 + rand(3) }, () => ({ y: rand(2) === 1, i: rand(n), pos: rand(2) === 1 })));
    const G = encode(n, phi);
    const a0 = new Array(G.nVars).fill(false);
    const truth = qbfValue(n, phi);
    trues += truth;
    const win = wWins(G, a0, n + 1);
    const winDeeper = wWins(G, a0, n + 3);
    const lose = wLoses(G, a0, n + 1);
    if (win !== truth || winDeeper !== truth || lose === truth || !forcedLines(G, n, phi)) {
      ok = false;
      console.log('FAIL', n, JSON.stringify(phi), { truth, win, winDeeper, lose });
      break;
    }
  }
  return { ok, trues, instances };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const r = check(Number(process.argv[2] ?? 20000));
  console.log(r.ok ? `QBF -> G3 encoding OK on ${r.instances} random QBFs (${r.trues} true)` : 'FAILED');
  if (!r.ok) process.exitCode = 1;
}

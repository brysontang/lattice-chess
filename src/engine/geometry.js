/**
 * Generalized NxN Lattice Geometry & Piece Definition System
 *
 * Every non-pawn chess piece is generated from primitive integer lattice vectors
 * (a, b) with 0 <= a <= b, gcd(a, b) = 1, closed under the dihedral symmetry group D4,
 * paired with a step-count bound `maxSteps`:
 *   - maxSteps = 1         -> Leaper L(a, b)
 *   - 1 < maxSteps < Inf   -> Bounded Rider R_k(a, b)
 *   - maxSteps = Infinity  -> Full-board Rider R_inf(a, b)
 */

export function gcd(a, b) {
  let x = Math.abs(a);
  let y = Math.abs(b);
  while (y !== 0) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

/**
 * Compute the exact D4 dihedral symmetry orbit of vector (a, b) on Z^2.
 * Returns unique [dx, dy] pairs in deterministic clockwise/quadrant order.
 */
export function generateD4Vectors(a, b) {
  const seen = new Set();
  const vectors = [];
  const candidates = [
    [a, b], [a, -b], [-a, b], [-a, -b],
    [b, a], [b, -a], [-b, a], [-b, -a],
  ];
  for (const [dx, dy] of candidates) {
    if (dx === 0 && dy === 0) continue;
    const key = `${dx},${dy}`;
    if (!seen.has(key)) {
      seen.add(key);
      vectors.push([dx, dy]);
    }
  }
  return vectors;
}

/**
 * A lattice vector (a, b) is color-bound iff (a + b) is even, because every step
 * preserves (x + y) mod 2.
 */
export function isAtomColorBound(a, b) {
  return (a + b) % 2 === 0;
}

/**
 * Scale-invariant hop cap for leaper-tier oblique atoms.
 * Keeps Knight/Rook mobility ratio invariant (~0.55) and transit time O(1) as N grows:
 *   - For Knight (1,2): k = max(1, floor(N / 8)) -> 1 for N=5..15, 2 for N=16..23, 3 for N=24..31...
 *   - In classic mode (adaptiveScaling = false), always returns 1.
 */
export function leaperStepCap(a, b, N, adaptiveScaling = true) {
  if (!adaptiveScaling) return 1;
  return Math.max(1, Math.floor(N / (4 * b)));
}

/**
 * Chebyshev reach-bounded step cap for oblique riders (b >= 2).
 * Capping max Chebyshev displacement at (N - 3) guarantees that NO oblique rider on rank 0
 * can leap over the rank-1 pawn wall to attack enemy pawns (rank N-2) or the enemy back rank
 * (rank N-1) on Move 0, while behaving identically to an unbounded rider from the board center
 * (where distance to any edge is <= floor(N/2) <= N - 3 for all N >= 6).
 */
export function obliqueRiderStepCap(a, b, N) {
  if (b <= 1) return Infinity;
  return Math.max(1, Math.floor((N - 3) / b));
}

/**
 * Named coprime oblique lattice families ordered by Euclidean norm sqrt(a^2 + b^2).
 */
export const NAMED_OBLIQUE_FAMILIES = [
  { a: 1, b: 2, leaperCode: 'N',  riderCode: 'NR', leaperName: 'Knight',   riderName: 'Nightrider' },
  { a: 1, b: 3, leaperCode: 'CM', riderCode: 'CR', leaperName: 'Camel',    riderName: 'Camelrider' },
  { a: 2, b: 3, leaperCode: 'Z',  riderCode: 'ZR', leaperName: 'Zebra',    riderName: 'Zebrarider' },
  { a: 1, b: 4, leaperCode: 'G',  riderCode: 'GR', leaperName: 'Giraffe',  riderName: 'Girafferider' },
  { a: 3, b: 4, leaperCode: 'AN', riderCode: 'AR', leaperName: 'Antelope', riderName: 'Anteloperider' },
  { a: 1, b: 5, leaperCode: 'IB', riderCode: 'IR', leaperName: 'Ibis',     riderName: 'Ibisrider' },
  { a: 2, b: 5, leaperCode: 'FL', riderCode: 'FR', leaperName: 'Flamingo', riderName: 'Flamingorider' },
  { a: 3, b: 5, leaperCode: 'ST', riderCode: 'SR', leaperName: 'Stag',     riderName: 'Stagrider' },
  { a: 1, b: 6, leaperCode: 'CN', riderCode: 'XR', leaperName: 'Crane',    riderName: 'Cranerider' },
  { a: 4, b: 5, leaperCode: 'LX', riderCode: 'LR', leaperName: 'Lynx',     riderName: 'Lynxrider' },
];

const OBLIQUE_BY_LEAPER_CODE = new Map(NAMED_OBLIQUE_FAMILIES.map(f => [f.leaperCode, f]));
const OBLIQUE_BY_RIDER_CODE = new Map(NAMED_OBLIQUE_FAMILIES.map(f => [f.riderCode, f]));

/**
 * Enumerate primitive coprime oblique vectors (0 < a < b, gcd(a,b) = 1) sorted by radius.
 */
export function generateCoprimeObliqueVectors(count) {
  const results = [];
  let maxB = 2;
  while (results.length < count * 2 && maxB < 60) {
    for (let a = 1; a < maxB; a++) {
      if (gcd(a, maxB) === 1) {
        results.push({ a, b: maxB, r2: a * a + maxB * maxB });
      }
    }
    maxB++;
  }
  results.sort((u, v) => (u.r2 - v.r2) || (u.a - v.a));
  return results.slice(0, count);
}

function makeAtom(a, b, maxSteps) {
  const vectors = generateD4Vectors(a, b);
  const kind = maxSteps === 1 ? 'leaper' : (Number.isFinite(maxSteps) ? 'bounded-rider' : 'rider');
  return { a, b, maxSteps, kind, vectors, colorBound: isAtomColorBound(a, b) };
}

function formatAtomNotation(atom) {
  const { a, b, maxSteps } = atom;
  if (maxSteps === 1) return `L(${a},${b})`;
  if (!Number.isFinite(maxSteps)) return `R∞(${a},${b})`;
  return `R${subscript(maxSteps)}(${a},${b})`;
}

function subscript(n) {
  const map = { '0': '₀', '1': '₁', '2': '₂', '3': '₃', '4': '₄', '5': '₅', '6': '₆', '7': '₇', '8': '₈', '9': '₉' };
  return String(n).split('').map(ch => map[ch] ?? ch).join('');
}

/**
 * Compute which file offsets dx a piece on (f, 0) defends on rank 1 (f + dx, 1).
 * On Move 0, rank 1 is occupied by friendly pawns, so any atom with a vector (dx, 1)
 * defends (f + dx, 1) on its very first step.
 */
export function computeRank1DefenseOffsets(atoms) {
  const offsets = new Set();
  for (const atom of atoms) {
    for (const [dx, dy] of atom.vectors) {
      if (dy === 1) offsets.add(dx);
    }
  }
  return [...offsets].sort((a, b) => a - b);
}

/**
 * Resolve any piece code into its complete geometric definition for board size N.
 * Supports:
 *   - Orthodox: K, Q, R, B, N, P
 *   - Compounds: A (Archbishop = B+N), C (Chancellor = R+N), AM (Amazon = Q+N)
 *   - Named oblique leapers & riders: NR, CM, CR, Z, ZR, G, GR, AN, AR, IB, IR, FL, FR, ...
 *   - Procedural arbitrary lattice pieces: L_a_b (leaper) and R_a_b (rider)
 */
export function getPieceDefinition(code, N = 8, options = {}) {
  const adaptiveScaling = options.adaptiveScaling !== false;
  const kN = leaperStepCap(1, 2, N, adaptiveScaling);

  let def = null;

  switch (code) {
    case 'K':
      def = {
        code: 'K',
        symbol: 'K',
        name: 'King',
        category: 'royal',
        royal: true,
        atoms: [makeAtom(0, 1, 1), makeAtom(1, 1, 1)],
        description: `Royal 1-step radial piece. Castles ${Math.max(1, Math.floor((N + 2) / 4))} files toward an unmoved corner Rook.`,
      };
      break;

    case 'P': {
      const initialPush = Math.max(1, Math.floor((N - 4) / 2));
      def = {
        code: 'P',
        symbol: 'P',
        name: 'Pawn',
        category: 'pawn',
        royal: false,
        atoms: [],
        initialPush,
        geometryLabel: `F(1..${initialPush}) / Diag(1)`,
        description: `Advances 1 square forward (or up to ${initialPush} on its first move, exposing all skipped squares to en passant) and captures 1 square diagonally forward.`,
      };
      break;
    }

    case 'Q':
      def = {
        code: 'Q',
        symbol: 'Q',
        name: 'Queen',
        category: 'super',
        royal: false,
        atoms: [makeAtom(0, 1, Infinity), makeAtom(1, 1, Infinity)],
        description: 'Full-board orthogonal and diagonal rider (Rook ⊕ Bishop). Dominates open lines across all 8 cardinal and diagonal rays.',
      };
      break;

    case 'R':
      def = {
        code: 'R',
        symbol: 'R',
        name: 'Rook',
        category: 'major',
        royal: false,
        atoms: [makeAtom(0, 1, Infinity)],
        description: 'Full-board orthogonal rider along files and ranks. Anchors the corners for castling and scales cleanly as 2(N−1).',
      };
      break;

    case 'B':
      def = {
        code: 'B',
        symbol: 'B',
        name: 'Bishop',
        category: 'minor',
        royal: false,
        atoms: [makeAtom(1, 1, Infinity)],
        description: 'Full-board color-bound diagonal rider. Always deployed in opposite-color Light/Dark pairs.',
      };
      break;

    case 'N':
      def = {
        code: 'N',
        symbol: 'N',
        name: kN > 1 ? `Knight (×${kN})` : 'Knight',
        category: 'minor',
        royal: false,
        atoms: [makeAtom(1, 2, kN)],
        description: kN > 1
          ? `Scale-invariant (1,2) oblique bounded rider (up to ${kN} collinear knight-hops). Preserves exact 8×8 Knight/Rook power ratio and transit time on ${N}×${N}.`
          : 'Classic (1,2) oblique leaper. Jumps over blocking pieces and alternates square color every move.',
      };
      break;

    case 'A':
      def = {
        code: 'A',
        symbol: 'A',
        name: 'Archbishop',
        category: 'hybrid',
        royal: false,
        atoms: [makeAtom(1, 1, Infinity), makeAtom(1, 2, kN)],
        description: `Diagonal + oblique compound (Bishop ⊕ ${kN > 1 ? `${kN}-hop ` : ''}Knight). Bridges minor pieces and majors while escaping diagonal color-binding.`,
      };
      break;

    case 'C':
      def = {
        code: 'C',
        symbol: 'C',
        name: 'Chancellor',
        category: 'hybrid',
        royal: false,
        atoms: [makeAtom(0, 1, Infinity), makeAtom(1, 2, kN)],
        description: `Orthogonal + oblique compound (Rook ⊕ ${kN > 1 ? `${kN}-hop ` : ''}Knight). Major-class counterpart to the Queen without overshadowing her.`,
      };
      break;

    case 'AM':
      def = {
        code: 'AM',
        symbol: 'AM',
        name: 'Amazon',
        category: 'super',
        royal: false,
        atoms: [makeAtom(0, 1, Infinity), makeAtom(1, 1, Infinity), makeAtom(1, 2, kN)],
        description: `Royal consort on giant odd boards (Queen ⊕ ${kN > 1 ? `${kN}-hop ` : ''}Knight). Only introduced at N ≥ 17 where board area balances its reach.`,
      };
      break;

    default: {
      if (OBLIQUE_BY_LEAPER_CODE.has(code)) {
        const fam = OBLIQUE_BY_LEAPER_CODE.get(code);
        const k = leaperStepCap(fam.a, fam.b, N, adaptiveScaling);
        const cb = isAtomColorBound(fam.a, fam.b);
        def = {
          code,
          symbol: code,
          name: k > 1 ? `${fam.leaperName} (×${k})` : fam.leaperName,
          category: 'minor',
          royal: false,
          atoms: [makeAtom(fam.a, fam.b, k)],
          description: `${cb ? 'Color-bound' : 'Color-changing'} (${fam.a},${fam.b}) oblique ${k > 1 ? `${k}-hop bounded rider` : 'leaper'} (step √${fam.a * fam.a + fam.b * fam.b}). Extends the Knight's lattice geometry to slope ${fam.a}/${fam.b}.`,
        };
      } else if (OBLIQUE_BY_RIDER_CODE.has(code)) {
        const fam = OBLIQUE_BY_RIDER_CODE.get(code);
        const cap = obliqueRiderStepCap(fam.a, fam.b, N);
        const cb = isAtomColorBound(fam.a, fam.b);
        def = {
          code,
          symbol: code,
          name: fam.riderName,
          category: 'oblique-rider',
          royal: false,
          atoms: [makeAtom(fam.a, fam.b, cap)],
          description: `${cb ? 'Color-bound' : 'Color-changing'} (${fam.a},${fam.b}) oblique rider (up to ${cap} hops, Chebyshev reach ≤ N−3). Scales O(N) alongside Rooks & Bishops while mathematically preventing Move-0 opening snipes.`,
        };
      } else if (/^L_(\d+)_(\d+)$/.test(code)) {
        const [, aStr, bStr] = code.match(/^L_(\d+)_(\d+)$/);
        const a = Number(aStr);
        const b = Number(bStr);
        const k = leaperStepCap(a, b, N, adaptiveScaling);
        const cb = isAtomColorBound(a, b);
        def = {
          code,
          symbol: `${a}${b}`,
          name: `(${a},${b})-Leaper${k > 1 ? ` ×${k}` : ''}`,
          category: 'minor',
          royal: false,
          atoms: [makeAtom(a, b, k)],
          description: `Procedural coprime lattice ${k > 1 ? `${k}-hop ` : ''}leaper on (${a},${b}) (${cb ? 'color-bound' : 'color-changing'}).`,
        };
      } else if (/^R_(\d+)_(\d+)$/.test(code)) {
        const [, aStr, bStr] = code.match(/^R_(\d+)_(\d+)$/);
        const a = Number(aStr);
        const b = Number(bStr);
        const cap = obliqueRiderStepCap(a, b, N);
        const cb = isAtomColorBound(a, b);
        def = {
          code,
          symbol: `${a}${b}R`,
          name: `(${a},${b})-Rider`,
          category: 'oblique-rider',
          royal: false,
          atoms: [makeAtom(a, b, cap)],
          description: `Procedural coprime oblique rider along (${a},${b}) (up to ${cap} hops, ${cb ? 'color-bound' : 'color-changing'}).`,
        };
      } else {
        throw new Error(`Unknown piece code: ${code}`);
      }
    }
  }

  def.colorBound = def.atoms.length > 0 && def.atoms.every(a => a.colorBound);
  if (!def.geometryLabel) {
    def.geometryLabel = def.atoms.map(formatAtomNotation).join(' ⊕ ');
  }
  def.rank1DefenseOffsets = computeRank1DefenseOffsets(def.atoms);
  return def;
}

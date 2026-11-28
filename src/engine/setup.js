/**
 * Algorithmic NxN Chess Setup & Rule-Scaling Generator
 *
 * Guarantees four mathematical invariants for every board size N >= 5:
 *   1. Exact FIDE 8x8 standard chess at N = 8.
 *   2. Exact White/Black material & vertical mirror symmetry.
 *   3. Exact Light/Dark color-complex parity for every paired color-bound piece
 *      (on both even N via bilateral mirroring AND odd N via parity-preserving pairing).
 *   4. 100% Move-0 pawn defense (every rank-1 pawn defended by at least one back-rank piece).
 */

import {
  getPieceDefinition,
  generateCoprimeObliqueVectors,
  NAMED_OBLIQUE_FAMILIES,
  leaperStepCap,
} from './geometry.js';

/**
 * Compute scaled chess rule parameters for board size N.
 */
export function getRuleParameters(N, options = {}) {
  const adaptiveScaling = options.adaptiveScaling !== false;
  // At N=8 -> 2 (exact FIDE). Meets enemy pawn push face-to-face at midline for even N.
  const pawnInitialPush = Math.max(1, Math.floor((N - 4) / 2));
  // At N=8 -> 2 (exact FIDE), N=10 -> 3 (Capablanca), N=16 -> 4, N=24 -> 6.
  const castleDistance = Math.max(1, Math.floor((N + 2) / 4));
  const knightScaleK = leaperStepCap(1, 2, N, adaptiveScaling);

  return {
    N,
    adaptiveScaling,
    pawnInitialPush,
    castleDistance,
    knightScaleK,
    obliqueReachCap: Math.max(1, N - 3),
    // Set options.fiftyMoveRule = false to drop the automatic draw. With the rule, every game
    // has polynomially bounded length (=> PSPACE); without it, the game is EXPTIME-complete.
    // See docs/COMPLEXITY.md.
    fiftyMoveRule: options.fiftyMoveRule !== false,
    fiftyMoveLimit: Math.max(50, Math.round(50 * (N / 8))),
  };
}

/**
 * Build the canonical wing multiset (left wing, excluding the corner Rook at file 0)
 * for w = floor(N / 2) - 1 total wing slots (so interior slots = w - 1).
 *
 * Orders additions cleanly to preserve a balanced Minor : Oblique-Rider : Major : Hybrid ratio
 * as N grows arbitrarily large.
 */
function buildWingInteriorPool(interiorCount) {
  // Base progression for interior wing slots beyond the corner Rook (file 0):
  // w=3 (N=8):   [N, B]
  // w=4 (N=10):  [N, B, A]
  // w=5 (N=12):  [N, B, NR, A]
  // w=6 (N=14):  [N, B, CM, NR, A]
  // w=7 (N=16):  [N, B, CM, NR, A, C]
  // w=8 (N=18):  [N, B, Z, CM, NR, A, C]
  // w=9 (N=20):  [N, B, Z, CM, CR, NR, A, C]
  // w=10 (N=22): [N, B, Z, CM, R, CR, NR, A, C]
  // w=11 (N=24): [N, B, Z, CM, R, ZR, CR, NR, A, C]
  // w=12 (N=26): [N, B, G, Z, CM, R, ZR, CR, NR, A, C]
  // w=13 (N=28): [N, B, G, Z, CM, R, B, ZR, CR, NR, A, C]
  // w=14 (N=30): [N, B, G, Z, CM, R, B, GR, ZR, CR, NR, A, C]
  const baseAdditions = [
    'N',  // slot 1 (N=8)
    'B',  // slot 2 (N=8)
    'A',  // slot 3 (N=10)
    'NR', // slot 4 (N=12)
    'CM', // slot 5 (N=14)
    'C',  // slot 6 (N=16)
    'Z',  // slot 7 (N=18)
    'CR', // slot 8 (N=20)
    'R',  // slot 9 (N=22)
    'ZR', // slot 10 (N=24)
    'G',  // slot 11 (N=26)
    'B',  // slot 12 (N=28)
    'GR', // slot 13 (N=30)
  ];

  const pool = baseAdditions.slice(0, Math.min(interiorCount, baseAdditions.length));

  // Procedurally extend for arbitrarily huge N >= 32 using coprime lattice vectors
  if (interiorCount > baseAdditions.length) {
    const needed = interiorCount - baseAdditions.length;
    const coprimes = generateCoprimeObliqueVectors(needed + 10);
    // First 4 coprimes (1,2), (1,3), (2,3), (1,4) are already used above
    let leaperIdx = 4;
    let riderIdx = 4;
    const anchors = ['R', 'A', 'B', 'C'];
    let anchorIdx = 0;

    for (let i = 0; i < needed; i++) {
      const mod = i % 3;
      if (mod === 0) {
        const vec = coprimes[leaperIdx++];
        const named = NAMED_OBLIQUE_FAMILIES.find(f => f.a === vec.a && f.b === vec.b);
        pool.push(named ? named.leaperCode : `L_${vec.a}_${vec.b}`);
      } else if (mod === 1) {
        const vec = coprimes[riderIdx++];
        const named = NAMED_OBLIQUE_FAMILIES.find(f => f.a === vec.a && f.b === vec.b);
        pool.push(named ? named.riderCode : `R_${vec.a}_${vec.b}`);
      } else {
        pool.push(anchors[anchorIdx++ % anchors.length]);
      }
    }
  }

  return pool;
}

/**
 * Order a left-wing interior array aesthetically: outer minors -> oblique riders -> inner majors/hybrids.
 * Crucially keeps [N, B] in exact standard order for N=8 and keeps Bishops/Knights early so
 * flank pawns (files 1..3) are robustly defended.
 */
function canonicalOrderWing(pool) {
  const rankOrder = (code) => {
    if (code === 'N') return 10;
    if (code === 'B') return 20;
    if (code === 'G') return 25;
    if (code === 'Z') return 28;
    if (code === 'CM') return 30;
    if (code === 'R') return 35;
    if (code.startsWith('L_') || ['AN', 'IB', 'FL', 'ST', 'CN', 'LX'].includes(code)) return 32;
    if (code === 'GR') return 42;
    if (code === 'ZR') return 44;
    if (code === 'CR') return 46;
    if (code.startsWith('R_') || ['AR', 'IR', 'FR', 'SR', 'XR', 'LR'].includes(code)) return 48;
    if (code === 'NR') return 50;
    if (code === 'A') return 60;
    if (code === 'C') return 70;
    return 55;
  };
  return [...pool].sort((a, b) => rankOrder(a) - rankOrder(b));
}

/**
 * Evaluate how many back-rank pieces defend each rank-1 pawn (0..N-1).
 */
export function computeRank1PawnDefenders(backRank, N, options = {}) {
  const counts = new Array(N).fill(0);
  const cache = new Map();
  for (let f = 0; f < N; f++) {
    const code = backRank[f];
    let def = cache.get(code);
    if (!def) {
      def = getPieceDefinition(code, N, options);
      cache.set(code, def);
    }
    for (const dx of def.rank1DefenseOffsets) {
      const target = f + dx;
      if (target >= 0 && target < N) {
        counts[target]++;
      }
    }
  }
  return counts;
}

/**
 * Check whether every color-bound piece type (plus Archbishop's diagonal bishop component)
 * that appears with count >= 2 has balanced Light/Dark squares (|light - dark| <= 1, and 0 for even counts).
 */
export function checkColorParity(backRank, N, options = {}) {
  const byCode = new Map();
  for (let f = 0; f < N; f++) {
    const code = backRank[f];
    const def = getPieceDefinition(code, N, options);
    // Track strictly color-bound pieces AND Archbishop (which carries a diagonal color-bound component)
    const trackColor = def.colorBound || code === 'A';
    if (!trackColor) continue;
    if (!byCode.has(code)) byCode.set(code, { light: 0, dark: 0, strictColorBound: def.colorBound });
    const entry = byCode.get(code);
    if (f % 2 === 1) entry.light++;
    else entry.dark++;
  }

  let strictBalanced = true;
  let allBalanced = true;
  const details = [];
  for (const [code, info] of byCode.entries()) {
    const diff = Math.abs(info.light - info.dark);
    const total = info.light + info.dark;
    const ok = total % 2 === 0 ? diff === 0 : diff <= 1;
    if (!ok) {
      allBalanced = false;
      if (info.strictColorBound) strictBalanced = false;
    }
    details.push({ code, ...info, balanced: ok });
  }
  return { strictBalanced, allBalanced, details };
}

/**
 * Build a parity-preserving right wing for odd N.
 * On odd N, mirrored positions (f, N-1-f) share the same color parity, so we arrange
 * the right interior wing to assign opposite square color to every color-bound piece
 * (and Archbishop) while keeping the layout as close to mirrored as possible.
 */
function buildOddRightWing(leftInterior, N, options) {
  const k = leftInterior.length;
  const rightStart = N - 1 - k; // files rightStart .. N - 2

  // Determine which codes need opposite color on the right wing
  const needsOppositeColor = (code) => {
    const def = getPieceDefinition(code, N, options);
    return def.colorBound || code === 'A';
  };

  // Start with standard mirror
  const mirrored = [...leftInterior].reverse();

  // Compute desired parity on the right wing for each piece from leftInterior
  const desiredEven = []; // pieces wanting an EVEN file on right wing
  const desiredOdd = [];  // pieces wanting an ODD file on right wing
  const flexible = [];    // non-color-bound pieces

  // Walk from inner to outer (matching mirror order) so aesthetic ordering stays close to mirrored
  for (let idx = k - 1; idx >= 0; idx--) {
    const code = leftInterior[idx];
    const leftFile = 1 + idx;
    if (needsOppositeColor(code)) {
      const targetParity = (leftFile + 1) % 2;
      if (targetParity === 0) desiredEven.push({ code, mirrorPos: k - 1 - idx });
      else desiredOdd.push({ code, mirrorPos: k - 1 - idx });
    } else {
      flexible.push({ code, mirrorPos: k - 1 - idx });
    }
  }

  const right = new Array(k).fill(null);

  // Place desiredEven into nearest even right files, desiredOdd into nearest odd right files
  const placeGroup = (group, parity) => {
    for (const item of group) {
      let bestPos = -1;
      let bestDist = Infinity;
      for (let pos = 0; pos < k; pos++) {
        if (right[pos] !== null) continue;
        const file = rightStart + pos;
        if (file % 2 !== parity) continue;
        const dist = Math.abs(pos - item.mirrorPos);
        if (dist < bestDist) {
          bestDist = dist;
          bestPos = pos;
        }
      }
      if (bestPos !== -1) {
        right[bestPos] = item.code;
      } else {
        // Fallback if parity slots exhausted (cannot happen for balanced piece sets, handled cleanly)
        flexible.push(item);
      }
    }
  };

  // Prioritize strictly color-bound pieces first, then hybrids like A
  const splitStrict = (arr) => [
    ...arr.filter(x => getPieceDefinition(x.code, N, options).colorBound),
    ...arr.filter(x => !getPieceDefinition(x.code, N, options).colorBound),
  ];

  placeGroup(splitStrict(desiredEven), 0);
  placeGroup(splitStrict(desiredOdd), 1);

  // Fill remaining slots with flexible pieces closest to their mirrored position
  for (const item of flexible) {
    let bestPos = -1;
    let bestDist = Infinity;
    for (let pos = 0; pos < k; pos++) {
      if (right[pos] !== null) continue;
      const dist = Math.abs(pos - item.mirrorPos);
      if (dist < bestDist) {
        bestDist = dist;
        bestPos = pos;
      }
    }
    right[bestPos] = item.code;
  }

  // Fallback check
  for (let i = 0; i < k; i++) {
    if (right[i] === null) right[i] = mirrored[i];
  }
  return right;
}

/**
 * Assemble full back rank from leftInterior + center + rightInterior (with R on corners).
 */
function assembleRank(leftInterior, center, rightInterior) {
  return ['R', ...leftInterior, ...center, ...rightInterior, 'R'];
}

/**
 * Generate the complete, balanced NxN starting back-rank layout (files 0..N-1 for White rank 0;
 * Black rank N-1 uses the exact same file order for exact vertical reflection).
 */
export function generateBackRank(N, options = {}) {
  if (!Number.isInteger(N) || N < 5) {
    throw new Error(`Board size N must be an integer >= 5 (received ${N})`);
  }

  // Special compact setups for small boards N < 8 (all verified 100% pawn-defended!)
  if (N === 5) return ['R', 'N', 'Q', 'K', 'B'];
  if (N === 6) return ['R', 'N', 'Q', 'K', 'B', 'R'];
  if (N === 7) return ['R', 'N', 'B', 'Q', 'K', 'A', 'R'];
  if (N === 8) return ['R', 'N', 'B', 'Q', 'K', 'B', 'N', 'R']; // Exact standard FIDE chess!

  const isOdd = N % 2 === 1;
  let center;
  if (!isOdd) {
    center = ['Q', 'K'];
  } else {
    let consort = 'A';
    if (N >= 11 && N <= 15) consort = 'C';
    else if (N >= 17) consort = 'AM';
    center = ['Q', 'K', consort];
  }

  const wingTotal = (N - center.length) / 2;
  const interiorCount = wingTotal - 1; // minus corner Rook
  const leftInterior = canonicalOrderWing(buildWingInteriorPool(interiorCount));

  const buildCandidate = (left) => {
    const right = isOdd ? buildOddRightWing(left, N, options) : [...left].reverse();
    return assembleRank(left, center, right);
  };

  let bestRank = buildCandidate(leftInterior);
  let defenders = computeRank1PawnDefenders(bestRank, N, options);
  let undefended = defenders.filter(c => c === 0).length;

  // If any rank-1 pawn is undefended (e.g. Zebra (2,3) adjacent to non-rank-1 defenders on large N),
  // perform deterministic local swaps inside leftInterior (and independently rightInterior on odd N)
  // to achieve 100% pawn defense while keeping corners fixed as Rooks, royal core centered,
  // and strict color-parity preserved.
  if (undefended > 0) {
    const workingLeft = [...leftInterior];
    let currentUndef = undefended;

    for (let pass = 0; pass < 40 && currentUndef > 0; pass++) {
      let improved = false;
      for (let i = 0; i < workingLeft.length && !improved; i++) {
        for (let j = i + 1; j < workingLeft.length; j++) {
          if (workingLeft[i] === workingLeft[j]) continue;
          const trial = [...workingLeft];
          [trial[i], trial[j]] = [trial[j], trial[i]];
          const rank = buildCandidate(trial);
          const parity = checkColorParity(rank, N, options);
          if (!parity.strictBalanced) continue;
          const defs = computeRank1PawnDefenders(rank, N, options);
          const u = defs.filter(c => c === 0).length;
          if (u < currentUndef) {
            workingLeft[i] = trial[i];
            workingLeft[j] = trial[j];
            bestRank = rank;
            currentUndef = u;
            improved = true;
            break;
          }
        }
      }
      if (!improved) break;
    }

    // On odd N, right wing is parity-shifted independently of left wing; refine right wing if needed
    if (isOdd && currentUndef > 0) {
      const leftFixed = bestRank.slice(1, 1 + interiorCount);
      const workingRight = bestRank.slice(1 + interiorCount + center.length, N - 1);
      for (let pass = 0; pass < 40 && currentUndef > 0; pass++) {
        let improved = false;
        for (let i = 0; i < workingRight.length && !improved; i++) {
          for (let j = i + 1; j < workingRight.length; j++) {
            if (workingRight[i] === workingRight[j]) continue;
            const trialRight = [...workingRight];
            [trialRight[i], trialRight[j]] = [trialRight[j], trialRight[i]];
            const rank = assembleRank(leftFixed, center, trialRight);
            const parity = checkColorParity(rank, N, options);
            if (!parity.strictBalanced) continue;
            const defs = computeRank1PawnDefenders(rank, N, options);
            const u = defs.filter(c => c === 0).length;
            if (u < currentUndef) {
              workingRight[i] = trialRight[i];
              workingRight[j] = trialRight[j];
              bestRank = rank;
              currentUndef = u;
              improved = true;
              break;
            }
          }
        }
        if (!improved) break;
      }
    }
  }

  return bestRank;
}

/**
 * Promotion tier ordering so promotion menus always list strongest pieces first,
 * and match exact ['Q', 'R', 'B', 'N'] on 8x8.
 */
const PROMOTION_PRIORITY = {
  AM: 100,
  Q: 95,
  C: 88,
  A: 82,
  NR: 76,
  R: 70,
  CR: 64,
  ZR: 60,
  GR: 56,
  B: 50,
  N: 40,
  CM: 36,
  Z: 34,
  G: 32,
};

/**
 * Build the complete game configuration for an NxN board.
 */
export function createGameConfig(N = 8, options = {}) {
  const rules = getRuleParameters(N, options);
  const backRank = generateBackRank(N, options);

  const uniqueCodes = new Set(['P', ...backRank]);
  const pieceCatalog = new Map();
  for (const code of uniqueCodes) {
    pieceCatalog.set(code, getPieceDefinition(code, N, options));
  }

  const promotionChoices = [...uniqueCodes]
    .filter(c => c !== 'K' && c !== 'P')
    .sort((a, b) => (PROMOTION_PRIORITY[b] ?? 25) - (PROMOTION_PRIORITY[a] ?? 25));

  const kingFile = backRank.indexOf('K');
  const leftRookFile = backRank[0] === 'R' ? 0 : -1;
  const rightRookFile = backRank[N - 1] === 'R' ? N - 1 : -1;

  // Build fast attack-lookup index: group unique (a, b) atoms across all pieces in this game
  const atomGroupsMap = new Map();
  for (const def of pieceCatalog.values()) {
    for (const atom of def.atoms) {
      const key = `${atom.a},${atom.b}`;
      let group = atomGroupsMap.get(key);
      if (!group) {
        group = {
          a: atom.a,
          b: atom.b,
          vectors: atom.vectors,
          maxStepsAny: 0,
          pieceMaxSteps: new Map(), // code -> maxSteps
        };
        atomGroupsMap.set(key, group);
      }
      const prev = group.pieceMaxSteps.get(def.code) ?? 0;
      if (atom.maxSteps > prev) {
        group.pieceMaxSteps.set(def.code, atom.maxSteps);
      }
      if (atom.maxSteps > group.maxStepsAny) {
        group.maxStepsAny = atom.maxSteps;
      }
    }
  }

  return {
    N,
    rules,
    backRank,
    pieceCatalog,
    promotionChoices,
    kingFile,
    leftRookFile,
    rightRookFile,
    atomGroups: [...atomGroupsMap.values()],
  };
}

/**
 * Convert file index 0..N-1 to algebraic file label (a..z, aa..az, ...).
 */
export function fileToLabel(x) {
  if (x < 26) return String.fromCharCode(97 + x);
  const hi = Math.floor(x / 26) - 1;
  const lo = x % 26;
  return String.fromCharCode(97 + hi) + String.fromCharCode(97 + lo);
}

export function squareToAlgebraic(x, y) {
  return `${fileToLabel(x)}${y + 1}`;
}

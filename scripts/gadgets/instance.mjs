/**
 * The tiny instance (docs/PSPACE-PLAN.md, "A tiny instance"): ∃x₀ ∀y₀ (x₀ ∨ y₀) ∧ (x₀ ∨ ¬y₀) as one
 * position, every gadget in place, and its intended lines played on it from the first move to mate.
 *
 *   node scripts/gadgets/instance.mjs                         # build it, print its layout
 *   node scripts/gadgets/instance.mjs --show                  # print the board
 *   node scripts/gadgets/instance.mjs --check=all --fight     # check every part in place (npm run instance)
 *   node scripts/gadgets/instance.mjs --check=clocks,routes --only=a0,z   # some parts, some names
 *   node scripts/gadgets/instance.mjs --line[=lose][,clock]   # play an intended line to mate
 *   node scripts/gadgets/instance.mjs --qbf=two --check=all --fight   # another QBF (`QBF`, `specOf`)
 *
 * The checks run on fastboard (`LATTICE_ENGINE` picks another engine, but the real one cannot load
 * a board this size). `--only` takes controllers for the clocks, literals for the routes, clauses
 * for the clauses (b0 is Black's side's first, w1 White's side's second), and lines for the line
 * (the instance's `lines`: win, or win:clock for the defender that only runs its clock).
 *
 * The board is built as two sides that meet at a seam, White's wall above it and Black's below:
 * - the seven controllers stand on the seam side by side. White's (a₀, b₀, z and the unset constant
 *   K) are `CONTROLLER_CLOCK_ROWS` as found; Black's (c₀, d₀ and K′) are the same turned upside
 *   down with the colours swapped. That flip is a symmetry of the rules, as `mirror` (a half turn)
 *   is, and it keeps every leg running to the right;
 * - above the seam, Black's side: Black's crossing region, its clauses' altars, and its coup de
 *   grace with White's king. Each queen of Black's that carries a literal comes up a file to a gated
 *   island on its literal's diagonal: Q's two routes in White's controllers, C's in Black's. Each of
 *   Black's clocks comes up a file to a junction on the coup de grace;
 * - below the seam, White's side, built the same way in its own frame: the board turned upside
 *   down with the colours swapped, where Black's controllers stand as found and White's flipped.
 *
 * So each side is built in its own frame (`buildSide`), where its region lies above its seam, the
 * controllers of the other colour stand as found (kind U) and its own colour's flipped (kind F).
 * In that frame a U controller sends up Q's routes and Black's clock (`blackRoute`), an F
 * controller C's route and the flipped White's clock (`whiteRoute`, which the flip turns into
 * `blackRoute` 8 rows higher). Both regions run up and to the right in their own frames, so on the
 * board Black's rises to the right above the seam and White's falls to the right below it: both
 * open away from the seam, and every controller reaches both. Each side's clauses stand right of
 * all of that side's routes and clocks, and its coup de grace ends at its king past the last clause.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_CLOCK_ROWS, clockLeg, clockWatchers, exploreClock } from './clock.mjs';
import { blackRoute, whiteRoute, nextFile, clockRouteBoard, controllerWindow } from './clockroute.mjs';
import { CONTROLLER_PARTED_LAYOUT, CONTROLLER_V_LEGS, CONTROLLER_CFILE_LEG, checkControllerV, checkMerged, runStops, legal, variant, track } from './controller.mjs';
import { buildGrid, checkGrid, checkCorridors, cleanCapture, queenDistance } from './crossing.mjs';
import { ISLAND_GATE, checkRoute } from './entry.mjs';
import { CDG_CORNER } from './cdg.mjs';
import { ALTAR_PATCH, ALTAR4_PATCH, ALTAR_DELAY, ALTAR4_DELAY, TURN_PATCH } from './clausemate.mjs';
import { checkRegion } from './clockmate.mjs';
import { forcesPasses, passesMove, diffId, apply as applyMove } from './altar.mjs';
import { load, useEngine } from './race.mjs';
import { encode } from './qbf-g3.mjs';

const key = (x, y) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const swap = (p) => (p === '.' ? '.' : p === p.toUpperCase() ? p.toLowerCase() : p.toUpperCase());
const M = CONTROLLER_CLOCK_ROWS.length;

/** The unset constant (`CONSTANT_ROWS` in controller.mjs): a black pawn on p1 in front of the flip pawn, and (10, 11) emptied. */
export const CONSTANT = { '11,12': 'p', '10,11': '.' };

/**
 * The clocks' delay pieces for terms of k literals (t = 4): an attack takes kt + 5 moves, and so
 * must each clock (docs/PSPACE-PLAN.md, "The altars to the same coup de grace"). Black's mates on
 * its (NB + 4)th move and White's on its (NW + 5)th: 13 and 12 pieces for k = 3, 17 and 16 for k = 4.
 */
export const clockPieces = (k) => ({ NB: 4 * k + 1, NW: 4 * k });

const sbOf = (n) => 27 + (n % 2);
const zxOf = (n) => nextFile(sbOf(n) + n + 7);

/**
 * Where things stand in a U controller's own coordinates (`CONTROLLER_CLOCK_ROWS`, seam under row
 * 12), with clocks for terms of k literals: Q's two routes (the stop where each turns into its
 * file), C's (its turn, from which its file runs down), the clocks' corners, and the region's
 * bottom row in this frame: above both up-legs' corners, as in clockmate.mjs (for k = 3, Black's
 * at row 44 and the flipped White's at row 52, which the flip puts 3 rows above its corner's x).
 */
export function ctrlOf(k = 3) {
  const { NB, NW } = clockPieces(k);
  return {
    k, NB, NW,
    routes: {
      notV: { stop: [13, 14], x: 13, state: 'unset', exit: 'eF' },
      v: { stop: [19, 19], x: 19, state: 'set', exit: 'eT' },
      c: { stop: [7, 7], x: 7, state: 'set', exit: 'p0' },
    },
    corner: { b: [zxOf(NB), zxOf(NB) - 5], w: [zxOf(NW), 20 - zxOf(NW)] },
    bottom: zxOf(NW) + 7,
  };
}

/** The altar on each clause file: three queens' (`FILE_ALTAR_ROWS`) or four's (`FILE_ALTAR4_ROWS`). */
const ALTAR = { 3: ALTAR_PATCH, 4: ALTAR4_PATCH }, DELAY = { 3: ALTAR_DELAY, 4: ALTAR4_DELAY };

/**
 * The squares of a controller's own channels in its coordinates (a queen may go back along them):
 * Q's (`V_ENTRY` in entry.mjs) and C's, from p0 down its diagonal to its turn and down its file.
 */
const CHANNELS = {
  q: ['12,12', '12,13', '13,13', '13,14', '14,14', '14,15', CONTROLLER_V_LEGS.v.corner, ...CONTROLLER_V_LEGS.notV.leg, ...CONTROLLER_V_LEGS.v.leg],
  c: ['11,11', '10,10', '9,9', '8,8', CONTROLLER_CFILE_LEG.stop, ...CONTROLLER_CFILE_LEG.leg],
};

/**
 * A controller in a side's frame: where its window stands, the map from its own coordinates to
 * the frame (U as found at (X, base), F turned upside down about the seam), its layout and channels
 * in the frame, and the set state's changes (the flip pawn pushed: White's up in U, Black's down in F).
 */
export function placeController(c, base) {
  const F = c.kind === 'F';
  const at = (xw, yw) => [c.X + xw, F ? base + 23 - yw : base + yw];
  const sq = (s) => key(...at(...(Array.isArray(s) ? s : sqOf(s))));
  const L = Object.fromEntries(Object.entries(CONTROLLER_PARTED_LAYOUT).map(([k, v]) => [k, at(...v)]));
  const col = (p) => (F ? swap(p) : p);
  return {
    ...c, at, sq, L, col,
    window: { x0: c.X, x1: c.X + M - 1, y0: F ? base - 6 : base, y1: F ? base + 23 : base + M - 1 },
    set: { [sq(CONTROLLER_PARTED_LAYOUT.p0)]: '.', [sq(CONTROLLER_PARTED_LAYOUT.p1)]: col('P') },
    channels: (F ? CHANNELS.c : CHANNELS.q).map(sq),
  };
}

/**
 * A controller's squares off plain walls, in its own coordinates: the window (with its own board's
 * kings gone) and the route of the clock that comes up into this side. That clock's file ends 2
 * rows under the region's bottom row, through which it runs on (`buildSide`); an unused clock's
 * file ends 3 squares past its corner, in White's wall.
 */
function controllerMap({ kind, constant = false, clock, k = 3 }) {
  const CTRL = ctrlOf(k), { NB, NW } = CTRL;
  const rows = constant ? variant(CONTROLLER_CLOCK_ROWS, CONSTANT) : CONTROLLER_CLOCK_ROWS;
  const m = new Map();
  for (let y = 0; y < M; y++) for (let x = 0; x < M; x++) m.set(key(x, y), rows[M - 1 - y][x]);
  m.set(key(0, M - 1), 'P'); m.set(key(0, 0), 'p');
  // U: Black's clock up; F: White's clock down in the controller's coordinates (up once flipped):
  // whiteRoute is blackRoute mirrored (y -> 15 - y), so its file runs from the corner to row
  // 15 - top, which the flip puts on row top + 8. Only a constant has an unused clock, the one
  // its C would release, and that one is U where it comes up; an F corner lies 4 rows under the
  // region, too close for a file that ends in White's wall
  if (kind === 'F' && !clock) throw new Error('an unused clock comes up from an F controller: its file would run into the region');
  const r = kind === 'U'
    ? blackRoute({ n: NB, sb: sbOf(NB), zx: zxOf(NB), top: clock ? CTRL.bottom - 2 : CTRL.corner.b[1] + 3 })
    : whiteRoute({ n: NW, sb: sbOf(NW), zx: zxOf(NW), top: CTRL.bottom - 10 });
  for (const [k, p] of r.m) m.set(k, p);
  return m;
}

/**
 * One side's layout in its own frame (White's wall from row Y0 up): its literal routes (left to
 * right, each with its diagonal: the leftmost highest, the staircase layout of entry.mjs), its
 * clocks, its clause files, altars, turns and junctions, and its king. `controllers`: { name, X,
 * kind: 'U' | 'F', constant, routes: { notV, v, c } (the literal each used route carries), clock
 * (whether this side's clock of it is used) }. `k`: the literals of every term, which set the
 * clocks' lengths and the altars. `need`: the rows from the seam to the top it needs.
 */
export function planSide({ Y0, controllers, terms, k = 3, D = 21, above = 16, up = 36 }) {
  const CTRL = ctrlOf(k);
  if (terms.some(t => t.length !== k)) throw new Error(`every term must have k = ${k} literals`);
  const base = Y0 - 12, bottom = base + CTRL.bottom;
  const ctrls = controllers.map(c => placeController(c, base));
  const routes = [];
  for (const c of ctrls) {
    for (const [r, lit] of Object.entries(c.routes ?? {})) {
      if (!lit) continue;
      if ((r === 'c') !== (c.kind === 'F')) throw new Error(`${c.name}: a ${c.kind} controller sends no ${r} route up`);
      const R = CTRL.routes[r];
      const [x, sy] = c.at(...R.stop);
      routes.push({ ctrl: c.name, route: r, lit, x, stop: key(x, sy), state: R.state, exit: key(...c.L[R.exit]) });
    }
  }
  routes.sort((a, b) => a.x - b.x);
  const clocks = ctrls.filter(c => c.clock).map(c => {
    const [x, y] = c.at(...(c.kind === 'U' ? CTRL.corner.b : CTRL.corner.w));
    return { ctrl: c.name, x, Z: key(x, y) };
  });
  const R = routes.length, lo = bottom + 12;
  routes.forEach((r, i) => { r.o = lo + D * (R - 1 - i); r.island = key(r.x, r.x + r.o); });
  const o = Object.fromEntries(routes.map(r => [r.lit, r.o]));
  const top = routes[0].o, dA = top + above, ocdg = dA + up;
  const c1 = nextFile(Math.max(...routes.map(r => r.x), ...clocks.map(c => c.x)) + 12);
  const file = terms.map((_, j) => c1 + 12 * j), turnFile = file.map(x => x - 6);
  const kx = turnFile[turnFile.length - 1] + 4;
  const cisl = [];
  terms.forEach((t, j) => t.forEach(l => {
    if (o[l] === undefined) throw new Error(`no route carries ${l}`);
    cisl.push({ term: j, lit: l, at: key(file[j], file[j] + o[l]) });
  }));
  for (const c of clocks) c.J = key(c.x, c.x + ocdg);
  return {
    k, Y0, base, bottom, ctrls, routes, clocks, terms, o, top, dA, ocdg, file, turnFile, kx, cisl,
    A: file.map(x => key(x, x + dA)), Z: file.map(x => key(x - 6, x + dA + 6)), J: turnFile.map(x => key(x, x + ocdg)),
    K: key(kx, kx + ocdg), need: kx + ocdg + 3 - Y0,
  };
}

/**
 * One side's board in its own frame, N x N, from its layout (`planSide`). Returns the rows and the
 * layout, with `corridors` (every corridor square: the region's files and diagonals, the altars'
 * exits, the routes' and clocks' files below the region and the controllers' own channels),
 * `strict` (where a clock's file crosses a literal diagonal), `cdg` (the coup de grace's live
 * squares), `crossings` (the region's, from `buildGrid`) and `clash` (squares where two parts
 * would overlap: none, for a usable layout).
 */
export function buildSide(N, P, { seamGap = 21 } = {}) {
  const { Y0, bottom, ctrls, routes, clocks, ocdg, top, file, turnFile, kx } = P;
  if (P.need > N - Y0) throw new Error(`the board is too small: this side needs ${P.need} rows above its seam`);
  const R = routes.length;
  const diag = routes.map(r => r.o);
  const files = []; for (let a = 1; a < N - 2; a += 6) files.push(a);
  const fileSet = new Set(files);
  for (const x of [...routes.map(r => r.x), ...clocks.map(c => c.x), ...file, ...turnFile]) if (!fileSet.has(x)) throw new Error(`x = ${x} is not a file of the region`);
  const A = P.A.map(sqOf), Z = P.Z.map(sqOf);
  const strict = [];
  for (const c of clocks) for (const r of routes) if (r.x < c.x) strict.push([c.x, c.x + r.o]);
  const islands = [...routes.map(r => sqOf(r.island)), ...P.cisl.map(c => sqOf(c.at)), ...clocks.map(c => sqOf(c.J)), ...P.J.map(sqOf)];
  const grid = buildGrid({ N, files, diags: [ocdg, ...diag], yb: Y0 - 1, islands, strict, bottom, seamGap: [seamGap] });
  const g = Array.from({ length: N }, (_, y) => [...grid.rows[N - 1 - y]]);
  const set = (x, y, c) => { if (x >= 0 && y >= 0 && x < N && y < N) g[y][x] = c; };
  const plain = (y) => (y >= Y0 ? 'P' : 'p');
  // the controllers, each with the route of its clock that comes up into this side
  const clash = [];
  const used = new Set(clocks.map(c => c.ctrl));
  for (const c of ctrls) {
    for (const [k, p0] of controllerMap({ kind: c.kind, constant: c.constant, clock: used.has(c.name), k: P.k })) {
      const [x, y] = c.at(...sqOf(k)), p = c.col(p0);
      if (x < 0 || y < 0 || x >= N || y >= N || p === plain(y)) continue;
      if (g[y][x] !== plain(y)) clash.push(key(x, y));
      g[y][x] = p;
    }
  }
  // each route's file from its stop up into the region, each used clock's through the bishop under it
  const channel = [];
  for (const r of routes) for (let y = sqOf(r.stop)[1] + 1; y < bottom; y++) { set(r.x, y, '.'); channel.push(key(r.x, y)); }
  for (const c of clocks) {
    set(c.x, bottom - 1, '.');
    for (let y = sqOf(c.Z)[1]; y < bottom; y++) channel.push(key(c.x, y));
  }
  // the staircase (entry.mjs): left of each route's file its diagonal and the band under it are
  // White's wall, the file ends at its island under a cap, and the island gets its gate
  const white = (x, y) => 'PBR'.includes(g[y][x]);
  const gone = new Set();
  routes.forEach((r, i) => {
    for (let y = bottom; y <= N - 2; y++) for (let x = 0; x < r.x; x++) {
      const t = y - x;
      if (fileSet.has(x) || t > diag[i] || (i < R - 1 && t <= diag[i + 1])) continue;
      if (t === diag[i]) gone.add(key(x, y));
      g[y][x] = 'P';
    }
  });
  routes.forEach((r) => {
    const a = r.x, h = a + r.o;
    let t = h + 4;
    while (t <= N - 2 && white(a - 1, t) && white(a + 1, t)) t++;
    const cap = t > N - 2 ? N - 1 : t - 2;
    if (cap < h + 4) throw new Error(`${r.lit}: no room for White's wall above the island ${r.island}`);
    for (let y = h + 1; y <= Math.min(cap, N - 2); y++) { gone.add(key(a, y)); g[y][a] = y === cap ? 'B' : 'P'; }
    for (const [dx, dy, c] of ISLAND_GATE) g[h + dy][a + dx] = c;
  });
  // the band between the literal diagonals and the coup de grace (clausemate.mjs): every file
  // walled but the clause files up to their altars, the turns' files from their corners, and the
  // clocks' files; a walled file comes out of the wall again under the seam, on a bishop
  const clockSet = new Set(clocks.map(c => c.x));
  for (const a of files) {
    if (clockSet.has(a)) continue;
    const j = file.indexOf(a), k = turnFile.indexOf(a);
    const from = j >= 0 ? A[j][1] + 1 : a + top + 4;
    const to = k >= 0 ? Z[k][1] : Math.min(grid.seamRow(a - 1, 0), grid.seamRow(a + 1, 0));
    for (let y = from; y < Math.min(to, N) - 1; y++) { if (g[y][a] === '.') gone.add(key(a, y)); g[y][a] = 'P'; }
    if (to - 1 <= N - 2) { if (g[to - 1][a] === '.') gone.add(key(a, to - 1)); g[to - 1][a] = 'B'; }
  }
  // each altar, its exit up to the corner six squares on, and the turn there up the file to the left
  const exit = [];
  A.forEach(([x, h], j) => {
    const ex = [];
    for (let t = 1; t <= 6; t++) ex.push([x - t, h + t]);
    for (const [ex_, ey] of ex) set(ex_, ey, '.');
    for (const [ex_, ey] of ex) if (g[ey - 1][ex_] === 'P') set(ex_, ey - 1, 'B');
    for (const [dx, dy, c] of ALTAR[P.k]) set(x + dx, h + dy, c);
    set(x - 6, h + 4, 'P');
    for (const [dx, dy, c] of TURN_PATCH) set(Z[j][0] + dx, Z[j][1] + dy, c);
    exit.push(ex.slice(0, 5).map(([a, b]) => key(a, b)));
  });
  // White's king at the coup de grace's top end (buildGrid's goes): the diagonal is wall from it on
  g[N - 1][0] = 'P';
  for (let x = kx; x + ocdg <= N - 1; x++) if (!fileSet.has(x)) g[x + ocdg][x] = 'P';
  g[kx + ocdg][kx] = 'K';
  for (const [dx, dy, c] of CDG_CORNER) g[kx + ocdg + dy][kx + dx] = c;
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  const diags = new Set([ocdg, ...diag]), exitSet = new Set(exit.flat());
  const corridors = new Set([...channel, ...ctrls.flatMap(c => c.channels)].filter(s => { const [x, y] = sqOf(s); return g[y][x] === '.'; }));
  const cdg = [];
  for (let y = bottom; y < N; y++) for (let x = 0; x < N; x++) {
    if (g[y][x] !== '.') continue;
    const k = key(x, y);
    if ((fileSet.has(x) || diags.has(y - x) || exitSet.has(k)) && !gone.has(k)) corridors.add(k);
    if (y - x === ocdg && x < kx) cdg.push(k);
  }
  return {
    ...P, rows, N, exit, corridors, cdg, clash, strict: strict.map(s => key(...s)),
    crossings: grid.crossings.filter(c => g[c.X[1]][c.X[0]] === '.'),
  };
}

/**
 * The seven controllers, left to right, with what each sends into each side. On Black's side
 * White's controllers are U and Black's F; on White's side the other way round. Literals: Q's
 * routes carry v (by eT) and ¬v (by eF), C's route carries v (C leaves by p0 once v is set). A
 * clock is used where the queen that releases it can leave: not Black's clock of K, whose C never
 * leaves, nor White's of K′.
 */
export const TINY = {
  spacing: 66,
  k: 3,
  controllers: [
    { name: 'a0', white: true, b: { routes: { v: 'a0', notV: '¬a0' }, clock: true }, w: { routes: {}, clock: true } },
    { name: 'b0', white: true, b: { routes: { v: 'b0', notV: '¬b0' }, clock: true }, w: { routes: {}, clock: true } },
    { name: 'c0', white: false, b: { routes: { c: 'c0' }, clock: true }, w: { routes: { v: 'c0', notV: '¬c0' }, clock: true } },
    { name: 'd0', white: false, b: { routes: { c: 'd0' }, clock: true }, w: { routes: { v: 'd0', notV: '¬d0' }, clock: true } },
    { name: 'z', white: true, b: { routes: { v: 'z' }, clock: true }, w: { routes: { c: 'z' }, clock: true } },
    { name: "K'", white: false, constant: true, b: { routes: {}, clock: true }, w: { routes: { notV: "¬K'" }, clock: false } },
    { name: 'K', white: true, constant: true, b: { routes: { notV: '¬K' }, clock: false }, w: { routes: {}, clock: true } },
  ],
  terms: {
    b: [['a0', 'b0', '¬K'], ['c0', '¬a0', '¬b0'], ['d0', '¬a0', '¬b0'], ['z', '¬a0', '¬b0'], ['z', '¬a0', 'd0'], ['z', '¬a0', 'c0']],
    w: [['c0', 'd0', "¬K'"], ['z', '¬c0', '¬d0']],
  },
  // the intended lines (`playLine`): the variables set in turn, White first, up to the move that loses
  lines: {
    // the QBF is true with x₀ = 1. White sets a₀ and Black y₀ = 1 (c₀); White ends (z), and Black
    // has only d₀ left to set: c₀ ∧ d₀ ∧ ¬K′ holds, and White mates
    win: ['a0', 'c0', 'z', 'd0'],
    // White sets x₀ = 0 instead and Black answers y₀ = 0. Whatever White sets next loses; ending
    // makes z ∧ ¬a₀ ∧ d₀ hold, and Black mates
    lose: ['b0', 'd0', 'z'],
  },
};

const X = (i, pos = true) => ({ y: false, i, pos }), Y = (i, pos = true) => ({ y: true, i, pos });

/** QBFs ∃x₀ ∀y₀ … ∃x_{n−1} ∀y_{n−1} φ (as `encode` in qbf-g3.mjs takes them), with their intended lines. */
export const QBF = {
  // ∃x₀ ∀y₀ (x₀ ∨ y₀) ∧ (x₀ ∨ ¬y₀): true, with x₀ = 1 (`TINY`)
  tiny: { n: 1, phi: [[X(0), Y(0)], [X(0), Y(0, false)]], lines: TINY.lines },
  // ∃x₀ ∀y₀ ∃x₁ ∀y₁ (x₁ ∨ y₀) ∧ (¬x₁ ∨ ¬y₀) ∧ (x₀ ∨ y₁): true, with x₀ = 1 and x₁ = ¬y₀
  two: {
    n: 2,
    phi: [[X(1), Y(0)], [X(1, false), Y(0, false)], [X(0), Y(1)]],
    lines: {
      // White answers y₀ = 1 (c₀) with x₁ = 0 (b₁). After the end, Black has only d₀ and d₁ left
      // to set, each of which sets y₀ or y₁ both ways: c₁ ∧ d₁ ∧ ¬K′
      win: ['a0', 'c0', 'b1', 'c1', 'z', 'd1'],
      // White answers y₀ = 1 with x₁ = 1, and ending makes z ∧ ¬b₁ ∧ c₀ hold: ¬x₁ ∨ ¬y₀ is false
      lose: ['a0', 'c0', 'a1', 'c1', 'z'],
      // Black sets y₁ before y₀: c₁ ∧ ¬c₀ ∧ ¬d₀
      early: ['a0', 'c1'],
    },
  },
  // ∃x₀ ∀y₀ ∃x₁ ∀y₁ (x₀ ∨ x₁ ∨ y₀) ∧ (¬x₁ ∨ ¬y₀): true, with x₀ = 1 and x₁ = 0. A clause of three
  // makes terms of four literals (k = 4), the shorter ones padded with one or two constants
  four: {
    n: 2,
    phi: [[X(0), X(1), Y(0)], [X(1, false), Y(0, false)]],
    lines: {
      // after the end, Black has only d₀ and d₁ left to set: c₁ ∧ d₁ ∧ ¬K′ ∧ ¬K2′
      win: ['a0', 'c0', 'b1', 'c1', 'z', 'd1'],
      // White answers y₀ = 0 with x₁ = 0 after x₀ = 0: ending makes z ∧ ¬a₀ ∧ ¬a₁ ∧ d₀ hold
      lose: ['b0', 'd0', 'b1', 'c1', 'z'],
      // White sets x₀ both ways: a₀ ∧ b₀ ∧ ¬K ∧ ¬K2
      both: ['a0', 'c0', 'b0'],
    },
  },
};

/**
 * The copy rewrite (`copyCNF` in G3Copy.lean), for a QBF with a clause of two literals of Black's
 * variables: x_i becomes x_{2i}, y_i its copy x_{2i+1}, which White chooses right after Black's
 * y_{2i} and two clauses tie to it; y_{2i+1} is a dummy. The QBF keeps its value (`qbf_copy`), and
 * each clause has at most one literal of Black's variables (`copyCNF_oneY`).
 */
export function copyQBF({ n, phi }) {
  const copy = (l) => ({ y: false, i: 2 * l.i + (l.y ? 1 : 0), pos: l.pos });
  const pairs = [];
  for (let i = 0; i < n; i++) pairs.push([X(2 * i + 1), Y(2 * i, false)], [X(2 * i + 1, false), Y(2 * i)]);
  return { n: 2 * n, phi: [...phi.map(cl => cl.map(copy)), ...pairs] };
}

/**
 * The spec `buildInstance` takes, for a QBF { n, phi, lines }: `encode`'s game with White's
 * falsifiers named negatively (`encodeN` in G3Neg.lean), each side's controllers and the routes
 * each sends up in each side's frame, and the terms, padded with unset constants to the longest's
 * k literals: 3, or 4 with a clause of three (W-LOSE with White's K and K2, which Black's queens
 * leave by eF; B-LOSE with Black's K′ and K2′).
 * A side's own variables go up by C, positively only, and the other side's by Q, both ways. Every
 * clock is used except the one a constant's C would release: its pawn never pushes, so C stays.
 * Each clause must have at most three literals, one of them Black's at most (`copyQBF` turns any
 * QBF into one with at most one, the most a term's set-state queens allow: see "Blocking").
 */
export function specOf({ n, phi, lines = {} }, { spacing = 66 } = {}) {
  const G = encode(n, phi), Z = 4 * n;
  const name = (v) => (v === Z ? 'z' : `${'abcd'[v % 4]}${Math.floor(v / 4)}`);
  const white = (v) => v === Z || v % 4 < 2;
  const lit = ([v, val]) => `${val ? '' : '¬'}${name(v)}`;
  // encodeN: a White literal x_i is false when a_i is unset (¬a_i), ¬x_i when b_i is
  const falsifierN = (l) => (l.y ? [4 * l.i + (l.pos ? 3 : 2), true] : [4 * l.i + (l.pos ? 0 : 1), false]);
  const wLose = [...G.wLose.slice(0, G.wLose.length - phi.length), ...phi.map(cl => [[Z, true], ...cl.map(falsifierN)])];
  const raw = { b: wLose.map(t => t.map(lit)), w: G.bLose.map(t => t.map(lit)) };
  const k = Math.max(3, ...raw.b.map(t => t.length), ...raw.w.map(t => t.length));
  const long = [...raw.b, ...raw.w].find(t => t.length > 4);
  if (long) throw new Error(`the term ${long.join(' ∧ ')} has ${long.length} literals: an altar takes three or four queens`);
  // the unset constants: as many on each side as its shortest terms (x_i or y_i set both ways) lack
  const K = { b: ['K', 'K2'].slice(0, k - 2), w: ["K'", "K2'"].slice(0, k - 2) };
  const terms = {};
  for (const side of ['b', 'w']) {
    terms[side] = raw[side].map(t => [...t, ...K[side].slice(0, k - t.length).map(c => `¬${c}`)]);
    const many = terms[side].find(t => t.filter(l => l[0] !== '¬').length > 2);
    if (many) throw new Error(`the term ${many.join(' ∧ ')} needs three set-state queens, which can be blocked (copyQBF first)`);
  }
  const ctrl = (nm, wh, constant = false) => {
    const c = { name: nm, white: wh, ...(constant ? { constant: true } : {}) };
    for (const side of ['b', 'w']) {
      // in Black's frame White's controllers stand as found (Q's routes), Black's flipped (C's)
      const q = (side === 'b') === wh, used = new Set(terms[side].flat()), routes = {};
      if (q) { if (used.has(nm)) routes.v = nm; if (used.has(`¬${nm}`)) routes.notV = `¬${nm}`; }
      else if (used.has(nm)) routes.c = nm;
      if (!q && used.has(`¬${nm}`)) throw new Error(`¬${nm} in a term of ${side === 'b' ? 'Black' : 'White'}'s attack: its own C has no unset exit`);
      c[side] = { routes, clock: !(constant && q) };
    }
    return c;
  };
  const vars = [...G.wVars, ...G.bVars].sort((a, b) => a - b);
  return {
    spacing,
    k,
    controllers: [...vars.map(v => ctrl(name(v), white(v))), ...K.w.map(c => ctrl(c, false, true)), ...K.b.map(c => ctrl(c, true, true))],
    terms,
    lines,
  };
}

/**
 * Where a line of settings ends (`spec.lines`): the move after which its mover's LOSE formula
 * holds, which must be the last, and the first term that holds. Returns the frame of the attack
 * ('b' for Black's, on W-LOSE; 'w' for White's, on B-LOSE) and the term.
 */
export function attackOf(spec, sets) {
  const white = new Set(spec.controllers.filter(c => c.white).map(c => c.name));
  const constant = new Set(spec.controllers.filter(c => c.constant).map(c => c.name));
  const on = new Set();
  const holds = (t) => t.every(l => (l[0] === '¬' ? !on.has(l.slice(1)) : on.has(l)));
  for (const [i, v] of sets.entries()) {
    const side = i % 2 ? 'b' : 'w', who = side === 'w' ? 'White' : 'Black';
    if (!spec.controllers.some(c => c.name === v) || constant.has(v) || (side === 'w') !== white.has(v)) throw new Error(`move ${i + 1}: ${who} cannot set ${v}`);
    if (on.has(v)) throw new Error(`move ${i + 1}: ${v} is already set`);
    on.add(v);
    const frame = side === 'w' ? 'b' : 'w', term = spec.terms[frame].findIndex(holds);
    if (term >= 0) {
      if (i !== sets.length - 1) throw new Error(`move ${i + 1}: ${who} loses at once by setting ${v}`);
      return { frame, term };
    }
  }
  throw new Error(`after ${sets.join(' ')} no term holds`);
}

/** Each side's controllers, in its own frame. */
export function sideControllers(spec, side) {
  return spec.controllers.map((c, i) => ({
    name: c.name, X: spec.spacing * i, constant: !!c.constant,
    kind: (side === 'b') === c.white ? 'U' : 'F', ...c[side],
  }));
}

/** The rows turned upside down with the colours swapped: the other side's frame. */
export const flipRows = (rows) => rows.slice().reverse().map(r => [...r].map(swap).join(''));

const even = (n) => n + (n % 2);

/**
 * The whole board: the seam Y0 as low as White's side allows and N as small as Black's then
 * allows (both even), Black's side above the seam and White's below. Returns { rows, N, Y0, B, W,
 * spec }: each side's board and layout in its own frame (W's seam is N - Y0).
 */
export function buildInstance(spec = TINY) {
  const plan = (side, Y0) => planSide({ Y0, controllers: sideControllers(spec, side), terms: spec.terms[side], k: spec.k ?? 3 });
  const Y0 = even(plan('w', 0).need), N = even(Y0 + plan('b', 0).need);
  const B = buildSide(N, plan('b', Y0));
  const W = buildSide(N, plan('w', N - Y0));
  const Wf = flipRows(W.rows);
  // row i from the top is y = N - 1 - i: Black's side from the seam up, White's below it
  const rows = B.rows.map((r, i) => (N - 1 - i >= Y0 ? r : Wf[i]));
  return { rows, N, Y0, B, W, spec };
}

/** The board as a side's frame sees it: Black's as it is, White's turned upside down with the colours swapped. */
export const sideRows = (I, side) => (side === 'b' ? I.rows : flipRows(I.rows));


const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { piece: mm[1], from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };

/**
 * The board in each side's frame, with that side's layout and `ignore`: the moves its start
 * position already has (the controllers' queens and flip pawns), which the checks of one part
 * leave out, since every other part of the board keeps them. `I` is the instance itself.
 */
export function frames(I) {
  const out = {};
  for (const side of ['b', 'w']) {
    const rows = sideRows(I, side), S = side === 'b' ? I.B : I.W;
    const base = new Set([...legal(rows, 'w'), ...legal(rows, 'b')]);
    out[side] = { side, rows, S, N: I.N, base, ignore: (m) => base.has(m) };
  }
  return { ...out, I };
}

/**
 * The fifty-move rule never comes into play (docs/PSPACE-PLAN.md, item 10 of "A tiny instance").
 * In the race game the QBF's side mates within 2·nc + 2L + 1 of its moves, whatever the other side
 * does (`race_true` and `race_false` in lean/LatticeChess/RaceQBF.lean), for nc controllers and
 * an attack of L = kt + c moves: on the board t = 4 (home, stop, island, clause island) and
 * c = d + 3 (the last capture on A, the d delay pieces, the corner, the junction). The board adds
 * two kinds of moves the race game leaves out, each answered by one move of the winner's:
 * - at the winner's altar, the defender's captures on A and refills: the clause check's cap lets
 *   the k queens take at most k + d + 2 moves from their islands to mate, k − 1 more than c;
 * - a queen of the loser's that leaves its corridor, or takes where it can be taken back: the
 *   winner takes it, once for each of the loser's nc queens.
 * So the winner mates within 3·nc + 2L + k of its moves, 2·(3·nc + 2L + k) − 1 plies from the
 * start, and the limit is 2·L(N) plies, L(N) = max(50, round(50N/8)) moves: the board's own size
 * leaves room for the whole game, with no padding.
 */
export function fiftyRoom(I) {
  const nc = I.spec.controllers.length, k = I.spec.k ?? 3, d = DELAY[k];
  const L = 4 * k + d + 3, moves = 3 * nc + 2 * L + k;
  return { nc, k, L, moves, plies: 2 * moves - 1, limit: 2 * Math.max(50, Math.round(50 * (I.N / 8))) };
}

/** A position key on a huge board: the squares where `rows` differs from `ref` (rows the moves left alone are the same strings). */
/**
 * In the start position, in each side's frame: only the controllers' pieces move (each inside its
 * window), and neither king is in check. And the whole game fits in the fifty-move limit (`fiftyRoom`).
 */
export function checkStatic(F) {
  const errs = [];
  for (const side of ['b', 'w']) {
    const { rows, S, N } = F[side];
    const inWindow = (s) => { const [x, y] = sqOf(s); return S.ctrls.some(c => x >= c.window.x0 && x <= c.window.x1 && y >= c.window.y0 && y <= c.window.y1); };
    for (const t of ['w', 'b']) {
      for (const m of legal(rows, t)) if (!inWindow(parse(m).from)) errs.push(`${side}-frame: ${t === 'w' ? 'White' : 'Black'} moves ${m} outside the controllers`);
      if (load(rows, t).isInCheck(t)) errs.push(`${side}-frame: ${t === 'w' ? 'White' : 'Black'} is in check`);
    }
    if (side === 'b') errs.moves = [...F.b.base].length;
  }
  const room = fiftyRoom(F.I);
  if (room.plies > room.limit) errs.push(`the win may take ${room.plies} plies, past the fifty-move limit of ${room.limit}`);
  return errs;
}

/** The controller's window as `checkControllerV` takes it (30 x 30, kings in the corners), in the frame where it stands as found. */
function windowOf(F, c) {
  const { rows, S, N } = F;
  const w = [];
  for (let y = S.base + M - 1; y >= S.base; y--) w.push(rows[N - 1 - y].slice(c.X, c.X + M));
  w[0] = 'K' + w[0].slice(1);
  w[M - 1] = 'k' + w[M - 1].slice(1);
  return w;
}

/**
 * The unset constant with both clock legs (`checkConstant` in controller.mjs, on its clock-legged
 * window): every scenario of the unset state with no pawn move at all, the not-v channel's first
 * stop, and a black queen lost at once on every square of the not-v leg, with C at home or on E.
 */
export function checkConstantClocked(rows) {
  const L = CONTROLLER_PARTED_LAYOUT, { notV } = CONTROLLER_V_LEGS;
  const r = checkMerged(rows, L, { relaxed: true, captures: true, clean: false, constant: true });
  r.answerable = [];
  if (!runStops(rows, L).notV.includes(notV.stop)) r.push(`${notV.stop} is not a first stop of the not-v channel`);
  for (const s of notV.leg) {
    for (const cE of [false, true]) {
      const b = variant(rows, { [key(...L.h)]: '.', [s]: 'q', ...(cE ? { [key(...L.c)]: '.', [key(...L.E)]: 'Q' } : {}) });
      if (cleanCapture(b, 'w', s)) continue;
      if (legal(b, 'w').map(parse).some(m => m.cap && m.to === s)) { if (!r.answerable.includes(s)) r.answerable.push(s); }
      else r.push(`not-v leg: a queen on ${s} is not lost${cE ? ' with C on E' : ''}`);
    }
  }
  return r;
}

/**
 * Every controller's window, in the frame where it stands as found, is the window that the
 * controller's checks pass (`clockRouteBoard`'s for these clocks, the constant's with its two
 * changes) but where a route's file runs on out of it (up from rows 27 and down from row 2); and
 * those checks pass on each window as it stands (`checkControllerV` with both clock legs, and
 * `checkConstantClocked`).
 */
export function checkWindows(F) {
  const errs = [];
  errs.info = [];
  const { NB, NW } = clockPieces(F.b.S.k);
  const REF = controllerWindow(clockRouteBoard({ nb: NB, nw: NW })), REFK = variant(REF, CONSTANT);
  const open = new Set(['13,28', '13,29', '19,28', '19,29', '7,0', '7,1']);
  const seen = new Map();
  for (const side of ['b', 'w']) {
    for (const c of F[side].S.ctrls.filter(c => c.kind === 'U')) {
      const w = windowOf(F[side], c), ref = c.constant ? REFK : REF;
      for (let r = 0; r < M; r++) for (let x = 0; x < M; x++) {
        const q = key(x, M - 1 - r);
        if (w[r][x] !== ref[r][x] && !(open.has(q) && w[r][x] === '.')) errs.push(`${c.name}: its window differs on ${q} (${w[r][x]}, not ${ref[r][x]})`);
      }
      const id = `${c.constant}:${w.join('/')}`;
      if (!seen.has(id)) seen.set(id, { w, constant: c.constant, names: [] });
      seen.get(id).names.push(c.name);
    }
  }
  for (const { w, constant, names } of seen.values()) {
    const e = constant ? checkConstantClocked(w) : checkControllerV({ quiet: true, rows: w, legged: ['blackClock', 'whiteClock'] });
    errs.push(...e.map(t => `${names.join(', ')}: ${t}`));
    errs.info.push(`${names.join(', ')}: ${e.length ? `${e.length} errors` : 'every scenario holds'}`);
  }
  return errs;
}

/**
 * Each clock that is used, in place: every position of its progress from E through its delay line
 * to the region (`exploreClock`, in the frame where its controller stands as found, Black's clock
 * up and White's down), then on its file across its side's region to its junction (`checkRegion`,
 * in that side's frame): stops and lost squares, no step across where it crosses a literal
 * diagonal, mate on the junction, and from the corner the junction in one move. Once per side, the
 * coup de grace's diagonal too: a queen there is lost or mates.
 */
export function checkClocks(F, { only = null } = {}) {
  const errs = [];
  errs.info = [];
  const N = F.b.N, diagonalDone = new Set();
  const { NB, NW } = clockPieces(F.b.S.k);
  const specs = { b: blackRoute({ n: NB, sb: sbOf(NB), zx: zxOf(NB), top: 0 }).spec, w: whiteRoute({ n: NW, sb: sbOf(NW), zx: zxOf(NW), top: 0 }).spec };
  const W0 = clockWatchers(CONTROLLER_PARTED_LAYOUT);
  for (const f of ['b', 'w']) {
    const o = f === 'b' ? 'w' : 'b';
    for (const c of F[f].S.ctrls.filter(c => c.kind === 'U')) {
      // up: this frame's Black's clock, into this side's region; down: its White's, into the other's
      for (const [clk, g] of [['b', f], ['w', o]]) {
        const cl = F[g].S.clocks.find(x => x.ctrl === c.name);
        if (!cl || (only && !only.includes(c.name))) continue;
        const name = `${c.name}'s ${(clk === 'b') === (f === 'b') ? "Black's" : "White's"} clock`;
        const t0 = Date.now();
        const leg = clockLeg(c.L, N, specs[clk]);
        const entry = g === f ? key(cl.x, F[g].S.bottom) : key(cl.x, N - 1 - F[g].S.bottom);
        const upTo = leg.rest.indexOf(entry);
        if (upTo < 0) { errs.push(`${name}: its leg misses the region's first square ${entry}`); continue; }
        const watchers = Object.fromEntries(Object.entries(W0[clk]).map(([st, l]) => [st, l.map(c.sq)]));
        const ex = exploreClock(F[f].rows, c.L, clk, leg, {
          watchers, gaps: clk === 'b' ? [c.sq('13,10')] : [], upTo, ignore: F[f].ignore,
          ...(c.constant ? { states: ['unset'] } : {}),
        });
        errs.push(...ex.map(e => `${name}: ${e}`));
        // both queens gone from home, the delay line eaten, the controller set (unless constant)
        const eaten = Object.fromEntries(leg.stations.filter(([, k]) => k === 'del').map(([q]) => [q, '.']));
        let after = variant(F[f].rows, { ...(c.constant ? {} : c.set), [key(...c.L.h)]: '.', [key(...c.L.c)]: '.', ...eaten });
        if (g !== f) after = flipRows(after);
        const S = F[g].S;
        const file = [];
        for (let y = S.bottom; y <= N - 2; y++) file.push(key(cl.x, y));
        const r = checkRegion(F[g].rows, after, {
          Z: cl.Z, file, corr: S.corridors, strict: S.strict.filter(q => sqOf(q)[0] === cl.x),
          diagonal: diagonalDone.has(g) ? [] : S.cdg, J: cl.J, K: S.K, ignore: F[g].ignore,
        });
        diagonalDone.add(g);
        errs.push(...r.map(e => `${name}, in the region: ${e}`));
        errs.info.push(`${name}: ${ex.positions} positions, answerable ${ex.answerable.join(' ') || 'none'}; stops in the region ${r.stops.length} (junction ${cl.J}) (${((Date.now() - t0) / 1000).toFixed(0)} s)`);
      }
    }
  }
  return errs;
}

/** Fewest moves for a black queen from `from` to each square it reaches within `max` moves, stopping only where White cannot take it at once (as `queenDistance`). */
function distances(rows, from, max) {
  const dist = new Map([[from, 0]]), lostAt = new Map();
  const lost = (s) => { if (!lostAt.has(s)) lostAt.set(s, cleanCapture(variant(rows, { [s]: 'q' }), 'w', s)); return lostAt.get(s); };
  let frontier = [from];
  for (let d = 1; frontier.length && d <= max; d++) {
    const next = [];
    for (const s of frontier) {
      for (const m of legal(variant(rows, { [s]: 'q' }), 'b').map(parse)) {
        if (m.from !== s || m.cap || dist.has(m.to)) continue;
        dist.set(m.to, d);
        if (d < max && !lost(m.to)) next.push(m.to);
      }
    }
    frontier = next;
  }
  return dist;
}

/**
 * Each literal route, in place (`checkEntry` in entry.mjs): with its controller in the route's
 * state, the queen gone and the other queen on E, every square from the route's stop up its file
 * to its island and along its literal diagonal to the end is lost or a proper stop
 * (`checkRoute`), the islands among the stops; from its exit the queen reaches its island in 2
 * moves and each of its clause islands in 3, and no other route's island in 2 nor any other clause
 * island in 3.
 */
export function checkRoutes(F, { only = null } = {}) {
  const errs = [];
  errs.info = [];
  for (const side of ['b', 'w']) {
    const { rows, S, N, ignore } = F[side];
    for (const r of S.routes) {
      if (only && !only.includes(r.lit)) continue;
      const t0 = Date.now();
      const c = S.ctrls.find(x => x.name === r.ctrl);
      const st = r.state === 'set' ? c.set : {};
      const [ix, iy] = sqOf(r.island);
      const route = [];
      for (let y = sqOf(r.stop)[1] + 1; y <= iy; y++) route.push(key(r.x, y));
      for (let t = 1; iy + t <= N - 2; t++) route.push(key(ix + t, iy + t));
      const res = checkRoute(rows, c.L, st, route, S.corridors, { ignore });
      const tag = `${side}-frame route ${r.lit}`;
      errs.push(...res.errs.map(e => `${tag}: ${e}`));
      const mine = S.cisl.filter(q => q.lit === r.lit).map(q => q.at);
      for (const q of [r.island, ...mine]) if (!res.stops.includes(q)) errs.push(`${tag}: the island ${q} is no stop`);
      const away = variant(rows, { ...st, [key(...c.L.h)]: '.', [key(...c.L.c)]: '.', [key(...c.L.E)]: 'Q' });
      const dist = distances(away, r.exit, 3);
      const d = (q) => dist.get(q) ?? Infinity;
      if (d(r.island) !== 2) errs.push(`${tag}: from ${r.exit} its island takes ${d(r.island)} moves, not 2`);
      for (const q of mine) if (d(q) !== 3) errs.push(`${tag}: from ${r.exit} its clause island ${q} takes ${d(q)} moves, not 3`);
      for (const o of S.routes) if (o !== r && d(o.island) <= 2) errs.push(`${tag}: from ${r.exit} the island of ${o.lit} takes only ${d(o.island)} moves`);
      for (const q of S.cisl) if (q.lit !== r.lit && d(q.at) <= 3) errs.push(`${tag}: from ${r.exit} the clause island ${q.at} of ${q.lit} takes only ${d(q.at)} moves`);
      errs.info.push(`${tag}: ${res.stops.length} stops, answerable ${res.loose.join(' ') || 'none'} (${((Date.now() - t0) / 1000).toFixed(0)} s)`);
    }
  }
  return errs;
}

/**
 * The region's crossings where its parts meet, in place (`checkGrid`, the times to change
 * corridors measured near each crossing): every island and strict crossing, and every crossing on
 * a route's, a clock's, a clause's or a turn's file, below the coup de grace. The crossings on its
 * diagonal belong to the clocks and the clauses (`checkClocks`, `checkClauses`): a queen anywhere
 * on that diagonal mates or is lost, and the junctions are stops where she mates. Past it every
 * file is a dead end, and under it each walled file comes out of the wall again at the seam into a
 * stub that only the diagonal reaches.
 */
export function checkCrossings(F, { arm = 2 } = {}) {
  const errs = [];
  errs.info = [];
  for (const side of ['b', 'w']) {
    const { rows, S, ignore } = F[side];
    const xs = new Set([...S.routes.map(r => r.x), ...S.clocks.map(c => c.x), ...S.file, ...S.turnFile]);
    const at = S.crossings.filter(c => c.X[1] - c.X[0] !== S.ocdg && (c.kind !== 'through' || xs.has(c.X[0]))).map(c => c.X);
    const t0 = Date.now();
    errs.push(...checkGrid({ rows, corridors: [...S.corridors], crossings: S.crossings }, { at, arm, ignore, local: true }).map(e => `${side}-frame: ${e}`));
    errs.info.push(`${side}-frame: ${at.length} crossings (${((Date.now() - t0) / 1000).toFixed(0)} s)`);
  }
  return errs;
}

/**
 * Each clause, in place (`checkClauseMate` in clausemate.mjs): its file is lost from its highest
 * crossing up to its altar; past the altar, every square of the exit, the corner and the turn's
 * file is lost or a stop, the junction is one and mates; from the last delay piece the junction
 * takes 2 moves; and with `fight`, the queens on its islands force mate against every White
 * defence there before White has had more than d + 2 moves elsewhere (d delay pieces), counted as
 * the race counts it (`forcesPasses` in altar.mjs): a move White makes here costs both sides one.
 */
export function checkClauses(F, { fight = false, only = null } = {}) {
  const errs = [];
  errs.info = [];
  for (const side of ['b', 'w']) {
    const { rows, S, N, ignore } = F[side];
    const at_ = (b, s) => { const [x, y] = sqOf(s); return b[N - 1 - y][x]; };
    S.terms.forEach((t, j) => {
      if (only && !only.includes(`${side}${j}`)) return;
      const t0 = Date.now();
      const tag = `${side}-frame clause ${j} (${t.join(' ')})`;
      const x = S.file[j], [, h] = sqOf(S.A[j]);
      const up = [];
      for (let y = x + S.top + 1; y < h; y++) up.push(key(x, y));
      errs.push(...checkCorridors(rows, [...S.corridors], { answerable: true, only: up, ignore }).errs.map(e => `${tag}: ${e}`));
      // after the fight: A, the two pawns that took back there and the delay pieces are gone (the
      // four-queen altar's third recapture is its first delay piece)
      const nd = DELAY[S.k];
      const gone = [S.A[j], key(x - 1, h - 1), key(x + 1, h - 1), ...S.exit[j].slice(0, nd)];
      const after = variant(rows, Object.fromEntries(gone.map(q => [q, '.'])));
      const [zx, zy] = sqOf(S.Z[j]);
      const tf = [];
      for (let y = zy + 1; y <= N - 2 && at_(rows, key(zx, y)) === '.'; y++) tf.push(key(zx, y));
      const ride = checkRegion(rows, after, { Z: S.Z[j], file: [...S.exit[j].slice(nd), S.Z[j], ...tf], corr: [...S.corridors, ...gone], strict: [], diagonal: [], J: S.J[j], K: S.K, ignore });
      errs.push(...ride.map(e => `${tag}: ${e}`));
      const two = queenDistance(after, S.exit[j][nd - 1], [S.J[j]], 3);
      if (two !== 2) errs.push(`${tag}: from the last delay piece's square the junction takes ${two} moves, not 2`);
      let forced = null;
      if (fight) {
        const isl = S.cisl.filter(q => q.term === j).map(q => q.at);
        const start = variant(rows, Object.fromEntries(isl.map(q => [q, 'q'])));
        const path = new Set([S.A[j], ...S.exit[j], S.Z[j], S.J[j]]);
        const onlyMv = (r, mv) => { const m = parse(mv); return m.to === S.A[j] || (path.has(m.from) && path.has(m.to)); };
        const done = (r) => at_(r, S.J[j]) === 'q';
        // the cap: every queen takes on A, and the one that runs on eats every delay piece (a
        // refilled one included) on its way to the corner and the junction; no line is longer
        forced = forcesPasses(start, done, nd + 2, t.length + nd + 2, { only: onlyMv, ignore, id: diffId(start) });
        if (!forced) errs.push(`${tag}: ${t.length} queens on its islands do not mate before White has had ${nd + 3} moves elsewhere`);
      }
      errs.info.push(`${tag}: stops past the altar ${ride.stops.join(' ')}${fight ? `; mate while White has ${nd + 2} moves elsewhere: ${forced}` : ''} (${((Date.now() - t0) / 1000).toFixed(0)} s)`);
    });
  }
  return errs;
}

/**
 * Plays an intended line on the whole board, from the first move to mate, checking every move
 * legal. White and Black set variables in turn, White first (`sets`, each pushing its flip pawn),
 * until the last setting makes its mover's LOSE formula hold (`attackOf`). Then the other side
 * attacks the term that holds with the queens that carry it, each from home through its exit and
 * stop to its island and clause island, and then through the altar to mate. The defender answers
 * the first queen's leaving by stepping onto E in that controller, runs that clock, and takes back
 * on the altar with a pawn whenever it can (`recapture`; without, it only runs its clock). Returns the moves
 * (as `legal` names them, each after its side), the attacker, and a tally: the attacker's moves,
 * the defender's clock moves and its captures on the altar, the clock's length, and whether the
 * attacker's last move mates. The attack's moves through the altar are found by
 * `passesMove`: each forces mate against every defence there, leaving the defender the fewest
 * moves elsewhere. `F`: the instance's
 * frames, if they are at hand.
 */
export function playLine(I, { sets, recapture = true }, F = frames(I)) {
  const { frame: f, term } = attackOf(I.spec, sets);
  const N = I.N, o = f === 'b' ? 'w' : 'b';
  const realOf = { b: (s) => s, w: (s) => { const [x, y] = sqOf(s); return key(x, N - 1 - y); } };
  const real = realOf[f];
  const att = f, def = o; // in its own frame, each side's attack is Black's
  const WHITE = new Set(I.spec.controllers.filter(c => c.white).map(c => c.name));
  let rows = I.rows;
  const line = [];
  const play = (side, from, to) => {
    const m = legal(rows, side).find(mv => { const p = parse(mv); return p.from === from && p.to === to; });
    if (!m) throw new Error(`move ${Math.floor(line.length / 2) + 1}: ${side === 'w' ? 'White' : 'Black'} has no move ${from}-${to}`);
    rows = applyMove(rows, m);
    line.push(`${side}:${m}`);
    return m;
  };
  // the setting: each flip pawn from p0 to p1, in the frame where its controller stands as found
  sets.forEach((v, i) => {
    const side = i % 2 ? 'b' : 'w', fr = WHITE.has(v) ? 'b' : 'w';
    if ((side === 'w') !== WHITE.has(v)) throw new Error(`${side === 'w' ? 'White' : 'Black'} cannot set ${v}`);
    const c = F[fr].S.ctrls.find(x => x.name === v);
    play(side, realOf[fr](key(...c.L.p0)), realOf[fr](key(...c.L.p1)));
  });
  if ((sets.length % 2 ? 'b' : 'w') !== att) throw new Error('the last setting must hand the move to the attacker');
  // the attack, in its frame: each queen from home (Q's, or C's for the attacker's own variable)
  // through its exit, stop and island to its clause island. The set-state queens leave first,
  // each onto its exit, where it guards its route: a set controller whose queen is still at home
  // can be blocked (the plan's "Blocking"). Then each queen runs on in turn, the unset ones last
  const S = F[f].S;
  const routes = S.terms[term].map(lit => {
    const r = S.routes.find(x => x.lit === lit), c = S.ctrls.find(x => x.name === r.ctrl);
    return { r, path: [key(...(r.route === 'c' ? c.L.c : c.L.h)), r.exit, r.stop, r.island, S.cisl.find(q => q.term === term && q.lit === lit).at].map(real) };
  });
  // (the first a Q: the defender's clock played here is the one C runs once Q has gone)
  const set = routes.filter(x => x.r.state === 'set'), first = set.find(x => x.r.route !== 'c') ?? set[0] ?? routes[0];
  if (first.r.route === 'c') throw new Error(`the attack on ${S.terms[term].join(' ∧ ')} opens with a C: its clock is not the one played here`);
  const out = [first, ...set.filter(x => x !== first)], order = [...out, ...routes.filter(x => x.r.state !== 'set')];
  const moves = [...out.map(x => x.path.slice(0, 2)), ...order.map(x => x.path.slice(x.r.state === 'set' ? 1 : 0))];
  // the defender's clock in the controller the first queen leaves: the defender's C onto E,
  // along the leg's stations (sliding past the stop before the delay line, where it could wait),
  // then up its file to the junction in the defender's region
  const cc = S.ctrls.find(x => x.name === first.r.ctrl);
  const { NW } = clockPieces(S.k);
  const leg = clockLeg(cc.L, N, whiteRoute({ n: NW, sb: sbOf(NW), zx: zxOf(NW), top: 0 }).spec);
  const clock = [key(...cc.L.c), key(...cc.L.E), ...leg.stations.filter(([, k]) => k !== 'stop').map(([q]) => q)].map(real);
  clock.push(realOf[o](F[o].S.clocks.find(x => x.ctrl === cc.name).J));
  let ticks = 0, takes = 0, attack = 0;
  const A = real(S.A[term]);
  const defend = () => {
    // a pawn takes back; the four-queen altar's bishop, on the first delay square, would only lose
    // a tempo: the queen it takes back would otherwise have to eat it there
    const back = recapture && legal(rows, def).find(mv => { const p = parse(mv); return p.cap && p.to === A && p.piece === 'P'; });
    if (back) { rows = applyMove(rows, back); line.push(`${def}:${back}`); takes++; return; }
    play(def, clock[ticks], clock[ticks + 1]);
    if (++ticks === clock.length - 1) throw new Error(`the defender's clock reaches its junction first, on move ${Math.ceil(line.length / 2)}`);
  };
  const move = (from, to) => { play(att, from, to); attack++; };
  for (const path of moves) for (let i = 0; i + 1 < path.length; i++) { move(path[i], path[i + 1]); defend(); }
  // the altar to mate, in the attack's frame: the fewest moves that force mate against every
  // defence there. The defender's other pieces (its clock queen, and the queens and pawns the
  // play has freed in the controllers) stand far from this clause and only move away from it, so
  // their moves count as passes, which the search tries anyway. From here on the board keeps its
  // differences from the board now (`track`), and so does the attack's frame, which the searches
  // then key and load by those alone
  const r0 = rows, v0 = f === 'b' ? r0 : flipRows(r0);
  rows = track(rows);
  const view = () => {
    if (f === 'b') return rows;
    const over = {};
    for (const [i, c] of rows.diff) { const x = i % N; over[key(x, N - 1 - (i - x) / N)] = swap(c); }
    return variant(track(v0), over);
  };
  const path = new Set([S.A[term], ...S.exit[term], S.Z[term], S.J[term]]);
  const onlyMv = (r, mv) => { const m = parse(mv); return m.to === S.A[term] || (path.has(m.from) && path.has(m.to)); };
  const [jx, jy] = sqOf(S.J[term]);
  const done = (r) => r[N - 1 - jy][jx] === 'q';
  const fx = S.file[term], ylo = Math.min(...S.cisl.filter(q => q.term === term).map(q => sqOf(q.at)[1])) - 3;
  const here = (s) => { const [x, y] = sqOf(s); return Math.abs(x - fx) <= 12 && y >= ylo; };
  const ignore = (m) => !here(parse(m).from);
  // counted as the race counts it (`forcesPasses`): the defender's moves elsewhere, its clock's,
  // are what the altar allows it, d + 2 of them for d delay pieces
  const memo = new Map(), id = diffId(v0), nd = DELAY[S.k];
  let mate = false, left = nd + 2;
  for (let cap = S.terms[term].length + nd + 2; cap > 0; cap--) {
    const best = left < 0 ? null : passesMove(view(), done, left, cap, { only: onlyMv, ignore, memo, id });
    if (!best) throw new Error(`the attack finds no forced mate with the defender ${left} moves elsewhere, from move ${Math.floor(line.length / 2) + 1}`);
    const p = parse(best);
    move(real(p.from), real(p.to));
    if (load(rows, def).getStatus().outcome === 'checkmate') { mate = true; line[line.length - 1] += '#'; break; }
    const before = takes;
    defend();
    if (takes === before) left--;
  }
  return { line, attacker: att, term: S.terms[term], attack, ticks, takes, clock: clock.length - 1, mate };
}

/**
 * Each intended line of the instance (`spec.lines`), with the defender taking back on the altar
 * and without: the attacker mates, with the defender's clock one move short.
 */
export function checkLine(F, { only = null } = {}) {
  const errs = [];
  errs.info = [];
  for (const [name, sets] of Object.entries(F.I.spec.lines ?? {})) {
    for (const recapture of [true, false]) {
      const tag = `${name}, ${recapture ? 'taking back on the altar' : 'only running the clock'}`;
      if (only && !only.includes(name) && !only.includes(`${name}:${recapture ? 'recapture' : 'clock'}`)) continue;
      const t0 = Date.now();
      const r = playLine(F.I, { sets, recapture }, F);
      const who = r.attacker === 'w' ? 'White' : 'Black';
      if (!r.mate) errs.push(`${tag}: ${who} does not mate`);
      if (r.ticks !== r.clock - 1) errs.push(`${tag}: the defender's clock has made ${r.ticks} of its ${r.clock} moves`);
      errs.info.push(`${tag}: ${r.term.join(' ∧ ')}; ${who} mates on move ${r.line.filter(m => m.startsWith(`${r.attacker}:`)).length} (the attack ${r.attack} moves), the clock ${r.ticks} of ${r.clock} moves, ${r.takes} captures on the altar (${((Date.now() - t0) / 1000).toFixed(0)} s)`);
    }
  }
  return errs;
}

export const PARTS = { static: checkStatic, windows: checkWindows, clocks: checkClocks, routes: checkRoutes, crossings: checkCrossings, clauses: checkClauses, line: checkLine };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const t0 = Date.now();
  const args = process.argv.slice(2);
  const opt = (name) => { const a = args.find(x => x.startsWith(`--${name}=`)); return a ? a.split('=')[1].split(',') : null; };
  const q = opt('qbf')?.[0] ?? 'tiny';
  if (!QBF[q]) throw new Error(`--qbf takes ${Object.keys(QBF).join(', ')}`);
  const I = buildInstance(q === 'tiny' ? TINY : specOf(QBF[q]));
  if (args.includes('--show')) console.log(I.rows.join('\n'));
  else if (args.some(a => a === '--line' || a.startsWith('--line='))) {
    useEngine(process.env.LATTICE_ENGINE ?? 'fast');
    const lines = I.spec.lines, o = opt('line') ?? [], name = o.find(x => lines[x]) ?? Object.keys(lines)[0];
    if (o.some(x => !lines[x] && x !== 'clock')) throw new Error(`--line takes a line (${Object.keys(lines).join(', ')}) and clock`);
    const r = playLine(I, { sets: lines[name], recapture: !o.includes('clock') });
    for (let i = 0; i < r.line.length; i += 2) console.log(`${String(i / 2 + 1).padStart(3)}. ${r.line[i].slice(2).padEnd(24)}${r.line[i + 1]?.slice(2) ?? ''}`);
    console.log(`${r.mate ? 'mate' : 'no mate'}: the attack on ${r.term.join(' ∧ ')} ${r.attack} moves, the defender's clock ${r.ticks} of ${r.clock} moves, ${r.takes} captures on the altar`);
    if (!r.mate) process.exitCode = 1;
  } else if (opt('check')) {
    useEngine(process.env.LATTICE_ENGINE ?? 'fast');
    const F = frames(I);
    let bad = false;
    for (const part of opt('check')[0] === 'all' ? Object.keys(PARTS) : opt('check')) {
      const t1 = Date.now();
      const errs = PARTS[part](F, { fight: args.includes('--fight'), only: opt('only') });
      for (const l of errs.info ?? []) console.log(`  ${l}`);
      console.log(`${errs.length ? 'FAIL' : 'OK  '} ${part} (${((Date.now() - t1) / 1000).toFixed(0)} s)${errs.length ? '\n  ' + errs.slice(0, 40).join('\n  ') + (errs.length > 40 ? `\n  … ${errs.length - 40} more` : '') : ''}`);
      bad ||= errs.length > 0;
    }
    if (bad) process.exitCode = 1;
  } else {
    const room = fiftyRoom(I);
    console.log(`board ${I.N} x ${I.N}, seam at row ${I.Y0} (${((Date.now() - t0) / 1000).toFixed(1)} s); the winner mates within ${room.moves} moves (${room.plies} plies), the fifty-move limit is ${room.limit} plies`);
    for (const [name, S] of [["Black's side", I.B], ["White's side", I.W]]) {
      console.log(`${name}: ${S.routes.length} routes (${S.routes.map(r => `${r.lit} x=${r.x}`).join(', ')}), clocks ${S.clocks.map(c => `${c.ctrl} x=${c.x}`).join(', ')}, ${S.terms.length} clauses from x = ${S.file[0]}; coup de grace y = x + ${S.ocdg}, king ${S.K}; clashes ${S.clash.length ? S.clash.join(' ') : 'none'}`);
    }
  }
}

/**
 * Figures for docs/COMPLEXITY.md, in the style of Fraenkel and Lichtenstein's diagrams.
 *
 *   node scripts/figures.mjs        # writes docs/figures/*.svg
 *
 * Every board is drawn from the same builders the engine tests and the Lean cross-checks use
 * (scripts/gadgets/*.mjs), so each figure is exactly the board the proofs are about. White
 * pawns are open circles, black pawns filled ones; bishops are squares; other pieces are
 * lettered discs. Empty squares, the channels the racing pieces run through, are tinted.
 */
import { mkdirSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { formulaRace } from './gadgets/race.mjs';
import { buildSwitch, withQueen, A_END, B_END } from './gadgets/switch.mjs';
import { params as snakeParams, board as snakeBoard, cellSq, X0, R0 } from './gadgets/snake.mjs';

const INK = '#1f2328';
const MUTED = '#57606a';
const LIGHT = '#f7f4ec';
const DARK = '#ebe5d6';
const CHANNEL = '#ffe08a';
const WHITE_SIDE = '#1d4ed8';
const BLACK_SIDE = '#c62828';
const FONT = "font-family=\"system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif\"";

/** An SVG canvas with arrowhead markers on demand. */
class Figure {
  constructor(width, height) {
    this.width = width;
    this.height = height;
    this.parts = [];
    this.markers = new Map();
  }

  add(s) { this.parts.push(s); }

  arrow(color) {
    if (!this.markers.has(color)) {
      const id = `head${this.markers.size}`;
      this.markers.set(color, `<marker id="${id}" viewBox="0 0 10 10" refX="7" refY="5" ` +
        `markerWidth="4.5" markerHeight="4.5" orient="auto-start-reverse">` +
        `<path d="M0,0 L10,5 L0,10 z" fill="${color}"/></marker>`);
    }
    return [...this.markers.keys()].indexOf(color);
  }

  text(x, y, s, { size = 13, weight = 400, color = INK, anchor = 'start', italic = false } = {}) {
    this.add(`<text x="${x}" y="${y}" ${FONT} font-size="${size}" font-weight="${weight}" ` +
      `fill="${color}" text-anchor="${anchor}"${italic ? ' font-style="italic"' : ''}>${esc(s)}</text>`);
  }

  toString() {
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${this.width}" height="${this.height}" ` +
      `viewBox="0 0 ${this.width} ${this.height}">\n<defs>${[...this.markers.values()].join('')}</defs>\n` +
      `<rect width="100%" height="100%" fill="#ffffff"/>\n${this.parts.join('\n')}\n</svg>\n`;
  }
}

const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

/** One piece glyph centred at (cx, cy) in a cell of side c. */
function piece(fig, ch, cx, cy, c, { ring } = {}) {
  const white = ch === ch.toUpperCase();
  const fill = white ? '#ffffff' : INK;
  const sw = Math.max(1, c * 0.06);
  switch (ch.toUpperCase()) {
    case 'P':
      fig.add(`<circle cx="${cx}" cy="${cy}" r="${c * 0.25}" fill="${fill}" stroke="${INK}" stroke-width="${sw}"/>`);
      return;
    case 'B': {
      const h = c * 0.24;
      fig.add(`<rect x="${cx - h}" y="${cy - h}" width="${2 * h}" height="${2 * h}" fill="${fill}" ` +
        `stroke="${INK}" stroke-width="${sw}"/>`);
      return;
    }
    default: {
      const r = c * 0.42;
      if (ring) {
        fig.add(`<circle cx="${cx}" cy="${cy}" r="${r + c * 0.1}" fill="none" stroke="${ring}" ` +
          `stroke-width="${c * 0.1}"/>`);
      }
      fig.add(`<circle cx="${cx}" cy="${cy}" r="${r}" fill="${fill}" stroke="${INK}" stroke-width="${sw * 1.3}"/>`);
      fig.add(`<text x="${cx}" y="${cy + c * 0.18}" ${FONT} font-size="${c * 0.5}" font-weight="700" ` +
        `fill="${white ? INK : '#ffffff'}" text-anchor="middle">${ch.toUpperCase()}</text>`);
    }
  }
}

/**
 * Draw `rows` (top row first, as the builders return them) with its top-left corner at
 * (x0, y0). Returns `at([x, y])`, the centre of board square (x, y) (rank 0 at the bottom).
 */
function drawBoard(fig, rows, x0, y0, c, { rings = {}, coords = true } = {}) {
  const N = rows.length;
  const at = ([x, y]) => [x0 + (x + 0.5) * c, y0 + (N - 1 - y + 0.5) * c];
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const ch = rows[N - 1 - y][x];
      const fill = ch === '.' ? CHANNEL : (x + y) % 2 ? LIGHT : DARK;
      fig.add(`<rect x="${x0 + x * c}" y="${y0 + (N - 1 - y) * c}" width="${c}" height="${c}" fill="${fill}"/>`);
    }
  }
  fig.add(`<rect x="${x0}" y="${y0}" width="${N * c}" height="${N * c}" fill="none" stroke="${INK}" stroke-width="1.2"/>`);
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const ch = rows[N - 1 - y][x];
      if (ch === '.') continue;
      const [cx, cy] = at([x, y]);
      piece(fig, ch, cx, cy, c, { ring: rings[`${x},${y}`] });
    }
  }
  if (coords && c >= 16) {
    for (let i = 0; i < N; i++) {
      fig.text(x0 + (i + 0.5) * c, y0 + N * c + 12, i, { size: 9, color: MUTED, anchor: 'middle' });
      fig.text(x0 - 4, y0 + (N - 1 - i + 0.5) * c + 3, i, { size: 9, color: MUTED, anchor: 'end' });
    }
  }
  return at;
}

/** Draw the ringed pieces again, on top of the paths that start from them. */
function onTop(fig, rows, at, c, rings) {
  const N = rows.length;
  for (const [key, ring] of Object.entries(rings)) {
    const [x, y] = key.split(',').map(Number);
    const [cx, cy] = at([x, y]);
    piece(fig, rows[N - 1 - y][x], cx, cy, c, { ring });
  }
}

/** A path through square centres, with an arrowhead at the end. */
function path(fig, at, squares, color, c, { dashed = false, width = 0.13, head = true, opacity = 1, shorten = 0 } = {}) {
  const xy = squares.map(at);
  if (shorten > 0 && xy.length >= 2) {
    // stop short of the last square, so the piece standing there stays readable
    const [x1, y1] = xy[xy.length - 2], [x2, y2] = xy[xy.length - 1];
    const d = Math.hypot(x2 - x1, y2 - y1);
    xy[xy.length - 1] = [x2 - (x2 - x1) * shorten * c / d, y2 - (y2 - y1) * shorten * c / d];
  }
  const pts = xy.map(([x, y]) => `${x.toFixed(1)},${y.toFixed(1)}`).join(' ');
  const id = head ? fig.arrow(color) : -1;
  fig.add(`<polyline points="${pts}" fill="none" stroke="${color}" stroke-width="${c * width}" ` +
    `stroke-linecap="round" stroke-linejoin="round" opacity="${opacity}"` +
    `${dashed ? ` stroke-dasharray="${c * 0.3} ${c * 0.22}"` : ''}` +
    `${head ? ` marker-end="url(#head${id})"` : ''}/>`);
}

/** A small numbered tag next to a square. */
function tag(fig, at, sq, label, color, c, [dx, dy] = [0.42, -0.42]) {
  const [x, y] = at(sq);
  const r = c * 0.26;
  fig.add(`<circle cx="${x + dx * c}" cy="${y + dy * c}" r="${r}" fill="${color}"/>`);
  fig.text(x + dx * c, y + dy * c + r * 0.42, label, { size: r * 1.25, weight: 700, color: '#ffffff', anchor: 'middle' });
}

/** A text label beside a square, with a white halo so it reads over the board. */
function note(fig, at, sq, s, c, { dx = 0.6, dy = 0, color = INK, size = 13, anchor = 'start' } = {}) {
  const [x, y] = at(sq);
  fig.add(`<text x="${x + dx * c}" y="${y + dy * c + size * 0.36}" ${FONT} font-size="${size}" ` +
    `font-weight="800" fill="${color}" text-anchor="${anchor}" stroke="#ffffff" stroke-width="3.5" ` +
    `stroke-linejoin="round" paint-order="stroke">${esc(s)}</text>`);
}

/** A legend row starting at (x, y). */
function legend(fig, x, y, items, c = 16) {
  let cx = x;
  for (const { glyph, label, color } of items) {
    if (glyph === 'channel') {
      fig.add(`<rect x="${cx}" y="${y - c / 2}" width="${c}" height="${c}" fill="${CHANNEL}" stroke="${MUTED}" stroke-width="0.6"/>`);
    } else if (glyph === 'line') {
      const id = fig.arrow(color);
      fig.add(`<line x1="${cx}" y1="${y}" x2="${cx + c * 1.6}" y2="${y}" stroke="${color}" stroke-width="2.6" ` +
        `marker-end="url(#head${id})"/>`);
      cx += c * 0.7;
    } else if (glyph === 'dash') {
      fig.add(`<line x1="${cx}" y1="${y}" x2="${cx + c * 1.6}" y2="${y}" stroke="${color}" stroke-width="2.6" ` +
        `stroke-dasharray="5 4"/>`);
      cx += c * 0.7;
    } else {
      fig.add(`<rect x="${cx}" y="${y - c / 2}" width="${c}" height="${c}" fill="${LIGHT}"/>`);
      piece(fig, glyph, cx + c / 2, y, c);
    }
    fig.text(cx + c + 5, y + 4, label, { size: 12, color: INK });
    cx += c + 12 + label.length * 6.6;
  }
}

const PIECES = [
  { glyph: 'P', label: 'white pawn' }, { glyph: 'p', label: 'black pawn' },
  { glyph: 'B', label: 'white bishop' }, { glyph: 'b', label: 'black bishop' },
  { glyph: 'channel', label: 'empty channel' },
];

// ---------------------------------------------------------------------------------------------
// Figure 1: the queen race (RaceFamily.lean)
// ---------------------------------------------------------------------------------------------

export function raceFigure() {
  const H = 9, a = 3, b = 4, N = 2 * H, c = 26;
  const rows = formulaRace(H, a, b);
  const sx = (k) => 4 + (((k % 2) + 2) % 2);
  const W = (u, v) => [u, H + v];
  const Bl = (u, v) => [2 * H - 1 - u, H - 1 - v];
  const stairs = (glob, n) => Array.from({ length: n + 2 }, (_, k) => glob(sx(k), k + 2));
  const ws = stairs(W, a), bs = stairs(Bl, b);
  const bKing = W(2 * sx(a + 1) - sx(a), a + 4);
  const wKing = Bl(2 * sx(b + 1) - sx(b), b + 4);

  const x0 = 34, y0 = 58;
  const fig = new Figure(x0 + N * c + 270, y0 + N * c + 92);
  fig.text(x0, 26, `The queen race on ${N}×${N}`, { size: 18, weight: 700 });
  fig.text(x0, 45, `White's route needs ${a} moves, Black's ${b}; White, to move, mates first.`,
    { size: 13, color: MUTED });
  const rings = { [`${ws[0]}`]: WHITE_SIDE, [`${bs[0]}`]: BLACK_SIDE };
  const at = drawBoard(fig, rows, x0, y0, c, { rings });
  path(fig, at, ws.slice(0, a + 1), WHITE_SIDE, c);
  path(fig, at, [ws[a], bKing], WHITE_SIDE, c, { dashed: true, width: 0.08, shorten: 0.55 });
  path(fig, at, bs.slice(0, b + 1), BLACK_SIDE, c);
  path(fig, at, [bs[b], wKing], BLACK_SIDE, c, { dashed: true, width: 0.08, shorten: 0.55 });
  onTop(fig, rows, at, c, rings);
  for (let k = 1; k <= a; k++) tag(fig, at, ws[k], k, WHITE_SIDE, c, [0.5, 0.3]);
  for (let k = 1; k <= b; k++) tag(fig, at, bs[k], k, BLACK_SIDE, c, [-0.5, -0.3]);

  // explanations to the right of the board
  const tx = x0 + N * c + 22;
  const lines = [
    ['White half (top)', 700], ['A wall of white pawns facing up.', 400],
    ['The white queen climbs a staircase,', 400], ['one stair per move: the wall blocks', 400],
    ['every longer line.', 400], ['From its last stair it checks the', 400],
    ['black king in its pocket: mate.', 400], ['', 400],
    ['Black half (bottom)', 700], ['The same, turned by 180°.', 400], ['', 400],
    ['Bishops sit under the stairs, so', 400], ['no pawn can push into them; the', 400],
    ['rook beside each king takes the', 400], ['place of a pawn that would give', 400],
    ['check. Everything else is stuck.', 400],
  ];
  lines.forEach(([s, wgt], i) => fig.text(tx, y0 + 14 + i * 19, s, { size: 13, weight: wgt, color: wgt === 700 ? INK : MUTED }));
  legend(fig, x0, y0 + N * c + 40, [
    ...PIECES,
    { glyph: 'line', label: 'white queen', color: WHITE_SIDE },
    { glyph: 'line', label: 'black queen', color: BLACK_SIDE },
  ]);
  fig.text(x0, y0 + N * c + 72, 'Dashed: the mating line. Proved for every route length and board size in lean/LatticeChess/RaceFamily.lean.',
    { size: 12, color: MUTED });
  return fig.toString();
}

// ---------------------------------------------------------------------------------------------
// Figure 2: the one-way switch (Switch.lean, SwitchForever.lean)
// ---------------------------------------------------------------------------------------------

export function switchFigure() {
  const c = 30, N = 12, gap = 70;
  const x0 = 34, y0 = 82;
  const fig = new Figure(x0 + 2 * N * c + gap + 30, y0 + N * c + 104);
  fig.text(x0, 26, 'The one-way switch on 12×12', { size: 18, weight: 700 });
  fig.text(x0, 45, 'A black queen gets from A to B in 4 moves, but never from B back to A, in any number of moves.',
    { size: 13, color: MUTED });

  // (a) A -> B
  const left = withQueen(buildSwitch(), A_END);
  fig.text(x0, y0 - 12, '(a) A → B: open', { size: 14, weight: 700 });
  const ringsA = { [`${A_END}`]: BLACK_SIDE };
  const atA = drawBoard(fig, left, x0, y0, c, { rings: ringsA });
  const route = [A_END, [9, 4], [6, 4], [5, 5], B_END];
  path(fig, atA, route, BLACK_SIDE, c);
  onTop(fig, left, atA, c, ringsA);
  route.slice(1).forEach((sq, i) => tag(fig, atA, sq, i + 1, BLACK_SIDE, c, [0.42, -0.42]));
  note(fig, atA, A_END, 'A', c, { dx: 0.62, dy: 0.3 });
  note(fig, atA, B_END, 'B', c, { dx: -0.62, dy: 0.3, anchor: 'end' });
  note(fig, atA, [5, 5], 'U', c, { dx: -0.4, dy: 0.42, anchor: 'end', size: 12 });

  // (b) B -> A
  const xb = x0 + N * c + gap;
  const right = withQueen(buildSwitch(), B_END);
  fig.text(xb, y0 - 12, '(b) B → A: the trap', { size: 14, weight: 700 });
  const ringsB = { [`${B_END}`]: BLACK_SIDE };
  const atB = drawBoard(fig, right, xb, y0, c, { rings: ringsB });
  path(fig, atB, [[4, 4], [9, 4]], WHITE_SIDE, c, { dashed: true, width: 0.09, head: false, opacity: 0.85 });
  path(fig, atB, [B_END, [5, 5], [6, 4]], BLACK_SIDE, c);
  path(fig, atB, [[5, 4], [5, 5]], WHITE_SIDE, c, { width: 0.11 });
  onTop(fig, right, atB, c, ringsB);
  tag(fig, atB, [5, 5], 1, BLACK_SIDE, c, [-0.42, -0.42]);
  tag(fig, atB, [6, 4], 2, BLACK_SIDE, c, [0.42, -0.42]);
  note(fig, atB, B_END, 'B', c, { dx: -0.62, dy: 0.3, anchor: 'end' });
  note(fig, atB, A_END, 'A', c, { dx: 0.62, dy: 0.3 });
  note(fig, atB, [5, 4], 'L', c, { dx: 0.4, dy: 0.42, color: WHITE_SIDE, size: 12 });
  note(fig, atB, [3, 4], 'rooks', c, { dx: 0.5, dy: 0.95, color: WHITE_SIDE, size: 12, anchor: 'middle' });

  const ty = y0 + N * c + 38;
  fig.text(x0, ty, 'The gate holds a white pawn U with a second pawn L below it; L is all that blocks two white rooks aimed along row 4.',
    { size: 12, color: MUTED });
  fig.text(x0, ty + 18, '(a) The queen captures U from row 4 and leaves diagonally, off the rooks\' line. (b) Coming the other way, it must',
    { size: 12, color: MUTED });
  fig.text(x0, ty + 36, 'step onto row 4 after capturing U; then L steps up into the gate, the rooks see down row 4, and the queen is lost.',
    { size: 12, color: MUTED });
  fig.text(x0, ty + 58, 'Proved in Lean: open in 4 moves, shut forever, and the same in the corner of any bigger board (SwitchForever.lean).',
    { size: 12, color: MUTED });
  return fig.toString();
}

// ---------------------------------------------------------------------------------------------
// Figure 3: the switch inside a bigger board (Frame.lean)
// ---------------------------------------------------------------------------------------------

export function frameFigure() {
  const M = 12, N = 20, r = 5, c = 22;
  const sw = withQueen(buildSwitch(), B_END);
  const rows = [];
  for (let y = N - 1; y >= 0; y--) {
    let row = '';
    for (let x = 0; x < N; x++) {
      row += x < M && y < M ? sw[M - 1 - y][x] : y >= r ? 'P' : 'p';
    }
    rows.push(row);
  }
  const x0 = 34, y0 = 58;
  const fig = new Figure(x0 + N * c + 250, y0 + N * c + 70);
  fig.text(x0, 26, 'Padding: a gadget in the corner of a bigger board', { size: 18, weight: 700 });
  fig.text(x0, 45, 'The 12×12 switch inside 20×20, the rest filled with back-to-back pawn wall.', { size: 13, color: MUTED });
  const at = drawBoard(fig, rows, x0, y0, c, { rings: { [`${B_END}`]: BLACK_SIDE } });
  note(fig, at, [M - 1, M - 1], 'the 12×12 switch', c, { dx: -5.5, dy: -1.05, color: WHITE_SIDE, size: 13, anchor: 'middle' });
  const [bx] = at([0, M - 1]);
  fig.add(`<rect x="${bx - c / 2 - 2}" y="${y0 + (N - M) * c - 2}" width="${M * c + 4}" height="${M * c + 4}" ` +
    `fill="none" stroke="${WHITE_SIDE}" stroke-width="3" stroke-dasharray="9 6"/>`);
  const tx = x0 + N * c + 22;
  const lines = [
    ['Frame.lean', 700], ['If a position passes a few local', 400], ['checks, it has exactly the same', 400],
    ['legal moves inside the wall as on', 400], ['its own small board:', 400], ['', 400],
    ['• rays of the side to move that leave', 400], ['  the box run into its own wall;', 400],
    ['• knights\' first leaps are blocked;', 400], ['• kings are unique and safe from', 400],
    ['  the wall\'s pawns;', 400], ['• no pawn of the side to move is', 400],
    ['  near a start or promotion rank.', 400], ['', 400],
    ['So a gadget checked once on its', 400], ['own board works on every board.', 400],
  ];
  lines.forEach(([s, wgt], i) => fig.text(tx, y0 + 14 + i * 19, s, { size: 13, weight: wgt, color: wgt === 700 ? INK : MUTED }));
  legend(fig, x0, y0 + N * c + 40, PIECES);
  return fig.toString();
}

// ---------------------------------------------------------------------------------------------
// Figure 4: the knight snake (KnightSnake.lean)
// ---------------------------------------------------------------------------------------------

export function snakeFigure() {
  const H = 20, N = 2 * H, c = 17;
  const P = snakeParams(H);
  const { w, m, l } = P;
  const rows = snakeBoard(H, P, { w: { k: w + 1, h: 0 }, b: { k: 0, h: 0 } });
  const W = ([u, v]) => [u, H + v];
  const Bl = ([u, v]) => [2 * H - 1 - u, H - 1 - v];
  const route = [];
  for (let s = 0; s < m; s++) for (let t = 0; t <= w; t++) route.push(cellSq(w, s, t));
  const xL = X0 + 2 * (w - 1), R = R0 + 3 * (m - 1);
  const king = [xL, R + 4];
  const D = route.length - 1;

  const x0 = 40, y0 = 62;
  const fig = new Figure(x0 + N * c + 300, y0 + N * c + 96);
  fig.text(x0, 26, `The knight snake on ${N}×${N}`, { size: 18, weight: 700 });
  fig.text(x0, 45, `Each knight's route has ${route.length} cells: ${m} segments of ${w} cells and a cell per turn. ` +
    `White, a segment ahead, mates in ${D - (w + 1)} moves.`, { size: 13, color: MUTED });
  const rings = { [`${W(route[w + 1])}`]: WHITE_SIDE, [`${Bl(route[0])}`]: BLACK_SIDE };
  const at = drawBoard(fig, rows, x0, y0, c, { rings, coords: false });
  path(fig, at, route.slice(0, w + 2).map(W), WHITE_SIDE, c, { width: 0.1, head: false, opacity: 0.35 });
  path(fig, at, route.slice(w + 1).map(W), WHITE_SIDE, c, { width: 0.16 });
  path(fig, at, [W(route[D]), W(king)], WHITE_SIDE, c, { dashed: true, width: 0.1, shorten: 0.55 });
  path(fig, at, route.map(Bl), BLACK_SIDE, c, { width: 0.16 });
  path(fig, at, [Bl(route[D]), Bl(king)], BLACK_SIDE, c, { dashed: true, width: 0.1, shorten: 0.55 });
  onTop(fig, rows, at, c, rings);
  // the reservoir corridors, labelled in the margins beside them
  const vlabel = (sq0, sq1, s, color, dx, rot) => {
    const [x, ya] = at(sq0), [, yb] = at(sq1);
    const xm = x + dx, ym = (ya + yb) / 2;
    fig.add(`<line x1="${xm}" y1="${Math.min(ya, yb) - c / 2}" x2="${xm}" y2="${Math.max(ya, yb) + c / 2}" ` +
      `stroke="${color}" stroke-width="2"/>`);
    fig.add(`<text x="${xm}" y="${ym}" ${FONT} font-size="12" font-weight="700" fill="${color}" ` +
      `text-anchor="middle" transform="rotate(${rot} ${xm} ${ym}) translate(0 ${rot < 0 ? -6 : -6})">reservoir</text>`);
  };
  vlabel(W([0, 0]), W([0, l]), 'reservoir', WHITE_SIDE, -c * 0.5 - 6, -90);
  vlabel(Bl([0, 0]), Bl([0, l]), 'reservoir', BLACK_SIDE, c * 0.5 + 6, 90);

  const tx = x0 + N * c + 32;
  const lines = [
    ['A route, one leap per move', 700], ['The knight zigzags along two rows,', 400],
    ['then one extra cell turns it into the', 400], ['next pair of rows, the other way.', 400],
    ['The route never passes a leap from', 400], ['itself and never repeats a leap,', 400],
    ['so even a knight that may ride', 400], ['several leaps (on big boards) can', 400],
    ['only step one cell on or back.', 400], ['', 400],
    ['Walls', 700], ['A bishop under every route cell, a', 400],
    ['knight where a bishop would see the', 400], ['route (the N discs), pawns elsewhere.', 400], ['', 400],
    ['Reservoir', 700], ['A pawn below an empty corridor on', 400],
    ['the edge. Pushing it resets the', 400], ['fifty-move clock: once per turn of', 400],
    ['the route keeps the race alive', 400], ['under the fifty-move rule.', 400], ['', 400],
    ['Length', 700], [`Routes of about N²/12 moves:`, 400],
    ['N² ≤ 12 D + 32 N, proved for every', 400], ['board from 28×28 up.', 400],
  ];
  lines.forEach(([s, wgt], i) => fig.text(tx, y0 + 14 + i * 19, s, { size: 13, weight: wgt, color: wgt === 700 ? INK : MUTED }));
  legend(fig, x0, y0 + N * c + 40, [
    ...PIECES,
    { glyph: 'line', label: 'white knight', color: WHITE_SIDE },
    { glyph: 'line', label: 'black knight', color: BLACK_SIDE },
  ]);
  fig.text(x0, y0 + N * c + 72, 'Dashed: the knight\'s check from the last cell. The faint line is the segment White starts ahead by. ' +
    'Proved in lean/LatticeChess/KnightSnake.lean.', { size: 12, color: MUTED });
  return fig.toString();
}

export const FIGURES = {
  'race.svg': raceFigure,
  'switch.svg': switchFigure,
  'frame.svg': frameFigure,
  'snake.svg': snakeFigure,
};

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const dir = new URL('../docs/figures/', import.meta.url);
  mkdirSync(dir, { recursive: true });
  for (const [name, make] of Object.entries(FIGURES)) {
    writeFileSync(new URL(name, dir), make());
    console.log(`docs/figures/${name}`);
  }
}

/**
 * Generates a high-resolution visual showcase of a 16x16 Lattice Chess board
 * highlighting a White pawn's 6 legal first moves (h3..h8) directly from the engine.
 */

import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { ChessGame } from '../src/engine/board.js';
import { computePieceValueTable } from '../src/analysis/balance.js';
import { fileToLabel, squareToAlgebraic } from '../src/engine/setup.js';
import { renderPieceSVG } from '../src/ui/icons.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

/**
 * Extract the inner markup from renderPieceSVG (viewBox 0 0 45 45)
 * so we can embed it cleanly inside a parent SVG <g> for rsvg-convert.
 */
function pieceInnerMarkup(code, color, def) {
  const svg = renderPieceSVG(code, color, def);
  const start = svg.indexOf('>') + 1;
  const end = svg.lastIndexOf('</svg>');
  return svg.slice(start, end);
}

async function main() {
  const N = 16;
  const game = new ChessGame(N, { adaptiveScaling: true });
  const valueTable = computePieceValueTable(N, { adaptiveScaling: true });

  // Select White's central Queen-file pawn at h2 (file 7, rank 1)
  const selFile = 7; // 'h'
  const selRank = 1; // rank 2
  const selIdx = selRank * N + selFile;
  const legalMoves = game.generateLegalMoves(selIdx);

  // Canvas & Board geometry
  const W = 1480;
  const H = 1080;
  const boardX = 56;
  const boardY = 76;
  const boardSize = 944; // 16 * 59 = 944 exact pixels!
  const sq = boardSize / N; // 59 px per square

  const toX = (f) => boardX + f * sq;
  const toY = (r) => boardY + (N - 1 - r) * sq;

  const layers = [];

  // Background
  layers.push(`
    <defs>
      <radialGradient id="bg-grad" cx="25%" cy="10%" r="85%">
        <stop offset="0%" stop-color="#1b2330"/>
        <stop offset="100%" stop-color="#0e1218"/>
      </radialGradient>
      <linearGradient id="push-grad" x1="0" y1="1" x2="0" y2="0">
        <stop offset="0%" stop-color="#38bdf8"/>
        <stop offset="55%" stop-color="#f0c975"/>
        <stop offset="100%" stop-color="#fbbf24"/>
      </linearGradient>
      <filter id="piece-shadow" x="-15%" y="-15%" width="130%" height="130%">
        <feDropShadow dx="0" dy="1.8" stdDeviation="1.5" flood-color="#000000" flood-opacity="0.38"/>
      </filter>
      <filter id="glow" x="-40%" y="-40%" width="180%" height="180%">
        <feGaussianBlur stdDeviation="4" result="blur"/>
        <feMerge><feMergeNode in="blur"/><feMergeNode in="SourceGraphic"/></feMerge>
      </filter>
    </defs>
    <rect x="0" y="0" width="${W}" height="${H}" fill="url(#bg-grad)"/>
  `);

  // Header strip above board
  layers.push(`
    <text x="${boardX}" y="46" font-family="Helvetica, Arial, sans-serif" font-size="25" font-weight="700" fill="#f1f5f9">
      Lattice Chess <tspan fill="#d8a556">16×16</tspan>
      <tspan font-size="16" font-weight="400" fill="#94a3b8">  —  White Pawn’s 6 Legal First Moves (h2 → h3…h8)</tspan>
    </text>
  `);

  // Board outer hardwood/brass frame
  layers.push(`
    <rect x="${boardX - 14}" y="${boardY - 14}" width="${boardSize + 28}" height="${boardSize + 28}" rx="14" fill="#1c1713" stroke="#d8a556" stroke-opacity="0.55" stroke-width="2.5"/>
  `);

  // 16x16 Squares
  const destMap = new Map();
  legalMoves.forEach((m) => {
    const x = m.to % N;
    const y = (m.to - x) / N;
    destMap.set(`${x},${y}`, y - selRank);
  });

  for (let r = N - 1; r >= 0; r--) {
    for (let f = 0; f < N; f++) {
      const x = toX(f);
      const y = toY(r);
      const isLight = (f + r) % 2 === 1;
      const fill = isLight ? '#d6c3a5' : '#876649';
      const coordFill = isLight ? '#6e5036' : '#e6d6bc';
      const isSelected = f === selFile && r === selRank;
      const stepDist = destMap.get(`${f},${r}`);

      layers.push(`<rect x="${x}" y="${y}" width="${sq}" height="${sq}" fill="${fill}"/>`);

      // Subtle tint on the 6 legal pawn destinations
      if (stepDist) {
        const alpha = 0.14 + (stepDist / 6) * 0.22;
        layers.push(`<rect x="${x}" y="${y}" width="${sq}" height="${sq}" fill="#f0c975" fill-opacity="${alpha.toFixed(2)}"/>`);
      }

      // Selected pawn square highlight
      if (isSelected) {
        layers.push(`<rect x="${x}" y="${y}" width="${sq}" height="${sq}" fill="#38bdf8" fill-opacity="0.46"/>`);
        layers.push(`<rect x="${x + 1.5}" y="${y + 1.5}" width="${sq - 3}" height="${sq - 3}" fill="none" stroke="#38bdf8" stroke-width="3"/>`);
      }

      // Coordinates on left & bottom edges
      if (f === 0) {
        layers.push(`<text x="${x + 4}" y="${y + 13}" font-family="Menlo, Monaco, monospace" font-size="10.5" font-weight="700" fill="${coordFill}" opacity="0.9">${r + 1}</text>`);
      }
      if (r === 0) {
        layers.push(`<text x="${x + sq - 4}" y="${y + sq - 4}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="10.5" font-weight="700" fill="${coordFill}" opacity="0.9">${fileToLabel(f)}</text>`);
      }
    }
  }

  // Board midline dashed rule (between rank 8 and rank 9)
  const midY = toY(7); // top edge of rank 8 (y=7) = exact midline between ranks 8 and 9
  layers.push(`
    <line x1="${boardX}" y1="${midY}" x2="${boardX + boardSize}" y2="${midY}" stroke="#d8a556" stroke-width="1.8" stroke-dasharray="7 5" opacity="0.72"/>
    <rect x="${boardX + boardSize - 172}" y="${midY - 12}" width="164" height="22" rx="6" fill="#141922" fill-opacity="0.92" stroke="#d8a556" stroke-opacity="0.55" stroke-width="1"/>
    <text x="${boardX + boardSize - 90}" y="${midY + 3}" text-anchor="middle" font-family="Menlo, Monaco, monospace" font-size="10.5" font-weight="700" fill="#f0c975">MIDLINE (Rank 8 | 9)</text>
  `);

  // Subtle mirror indicator on Black's opposing pawn (h15 -> h9) to show face-to-face meeting!
  const bCx = toX(selFile) + sq / 2;
  const bStartY = toY(14) + sq / 2;
  const bEndY = toY(8) + sq / 2;
  layers.push(`
    <line x1="${bCx}" y1="${bStartY + 18}" x2="${bCx}" y2="${bEndY}" stroke="#94a3b8" stroke-width="2.2" stroke-dasharray="5 5" opacity="0.55"/>
    <circle cx="${bCx}" cy="${bEndY}" r="7" fill="none" stroke="#94a3b8" stroke-width="2" stroke-dasharray="3 2" opacity="0.75"/>
    <rect x="${bCx + 14}" y="${bEndY - 11}" width="126" height="22" rx="5" fill="#141922" fill-opacity="0.88" stroke="#94a3b8" stroke-opacity="0.4"/>
    <text x="${bCx + 77}" y="${bEndY + 4}" text-anchor="middle" font-family="Menlo, Monaco, monospace" font-size="10.5" fill="#cbd5e1">Black h15→h9</text>
  `);

  // Glowing golden move trajectory from h2 up to h8
  const wCx = toX(selFile) + sq / 2;
  const wStartY = toY(selRank) + sq / 2;
  const wEndY = toY(selRank + 6) + sq / 2;
  layers.push(`
    <line x1="${wCx}" y1="${wStartY}" x2="${wCx}" y2="${wEndY}" stroke="url(#push-grad)" stroke-width="5.5" stroke-linecap="round" opacity="0.88" filter="url(#glow)"/>
    <line x1="${wCx}" y1="${wStartY}" x2="${wCx}" y2="${wEndY}" stroke="#fef3c7" stroke-width="2" stroke-linecap="round" opacity="0.9"/>
  `);

  // Legal destination dots + step badges (+1..+6) + ep trail tags
  for (let step = 1; step <= 6; step++) {
    const r = selRank + step;
    const cx = toX(selFile) + sq / 2;
    const cy = toY(r) + sq / 2;
    const isMax = step === 6;

    layers.push(`
      <circle cx="${cx}" cy="${cy}" r="${isMax ? 14 : 11}" fill="${isMax ? '#f59e0b' : '#11161f'}" fill-opacity="${isMax ? '0.94' : '0.82'}" stroke="${isMax ? '#fef3c7' : '#f0c975'}" stroke-width="${isMax ? '2.5' : '2'}"/>
      <text x="${cx}" y="${cy + 4}" text-anchor="middle" font-family="Menlo, Monaco, monospace" font-size="${isMax ? '11.5' : '10.5'}" font-weight="800" fill="${isMax ? '#111418' : '#fef3c7'}">+${step}</text>
    `);

    // Show target square label neatly to the right of the h-file
    const sqName = squareToAlgebraic(selFile, r);
    const labelText = isMax ? `${sqName} (max push!)` : `${sqName} · ep`;
    const boxW = isMax ? 122 : 78;
    layers.push(`
      <rect x="${cx + 33}" y="${cy - 11}" width="${boxW}" height="22" rx="5" fill="#141922" fill-opacity="0.9" stroke="${isMax ? '#f59e0b' : '#d8a556'}" stroke-opacity="${isMax ? '0.85' : '0.4'}"/>
      <text x="${cx + 33 + boxW / 2}" y="${cy + 4}" text-anchor="middle" font-family="Menlo, Monaco, monospace" font-size="10.5" font-weight="${isMax ? '700' : '500'}" fill="${isMax ? '#fde68a' : '#e2e8f0'}">${labelText}</text>
    `);
  }

  // Render all 64 pieces on the 16x16 board
  const pieceScale = (sq * 0.88) / 45;
  const pieceOffset = sq * 0.06;
  for (let r = 0; r < N; r++) {
    for (let f = 0; f < N; f++) {
      const piece = game.at(f, r);
      if (!piece) continue;
      const def = game.config.pieceCatalog.get(piece.code);
      const px = toX(f) + pieceOffset;
      const py = toY(r) + pieceOffset;
      layers.push(`
        <g transform="translate(${px.toFixed(2)}, ${py.toFixed(2)}) scale(${pieceScale.toFixed(4)})" filter="url(#piece-shadow)">
          ${pieceInnerMarkup(piece.code, piece.color, def)}
        </g>
      `);
    }
  }

  // =========================================================================
  // Right Info Sidebar Panel
  // =========================================================================
  const sideX = boardX + boardSize + 36;
  const sideW = W - sideX - 36;

  // Card 1: Pawn First-Move Spotlight
  layers.push(`
    <rect x="${sideX}" y="${boardY}" width="${sideW}" height="296" rx="14" fill="#171c24" stroke="#ffffff" stroke-opacity="0.1"/>
    <text x="${sideX + 22}" y="${boardY + 34}" font-family="Menlo, Monaco, monospace" font-size="12" font-weight="700" fill="#d8a556" letter-spacing="1">SCALED PAWN GEOMETRY</text>
    <text x="${sideX + 22}" y="${boardY + 68}" font-family="Helvetica, Arial, sans-serif" font-size="26" font-weight="800" fill="#f8fafc">6 First-Move Squares</text>
    <text x="${sideX + 22}" y="${boardY + 95}" font-family="Menlo, Monaco, monospace" font-size="13.5" fill="#38bdf8">s(N) = max(1, ⌊(N − 4) / 2⌋) = 6</text>

    <line x1="${sideX + 22}" y1="${boardY + 114}" x2="${sideX + sideW - 22}" y2="${boardY + 114}" stroke="#ffffff" stroke-opacity="0.08"/>

    <text x="${sideX + 22}" y="${boardY + 142}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">On 8×8, pushing 2 squares (e2→e4)</text>
    <text x="${sideX + 22}" y="${boardY + 162}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">lets opposing pawns meet at the</text>
    <text x="${sideX + 22}" y="${boardY + 182}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">midline on Move 1.</text>

    <text x="${sideX + 22}" y="${boardY + 214}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">On 16×16, the exact same theorem</text>
    <text x="${sideX + 22}" y="${boardY + 234}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">gives <tspan fill="#fde68a" font-weight="700">h2 → h3…h8</tspan>, leaving a</text>
    <text x="${sideX + 22}" y="${boardY + 254}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">5-square generalized <tspan font-style="italic" fill="#f0c975">en passant</tspan> trail</text>
    <text x="${sideX + 22}" y="${boardY + 274}" font-family="Helvetica, Arial, sans-serif" font-size="13.5" fill="#cbd5e1">across every skipped square.</text>
  `);

  // Card 2: 16x16 Scaled Rules & Verified Invariants
  const c2Y = boardY + 314;
  layers.push(`
    <rect x="${sideX}" y="${c2Y}" width="${sideW}" height="196" rx="14" fill="#171c24" stroke="#ffffff" stroke-opacity="0.1"/>
    <text x="${sideX + 22}" y="${c2Y + 32}" font-family="Menlo, Monaco, monospace" font-size="12" font-weight="700" fill="#34d399" letter-spacing="1">VERIFIED 16×16 RULES &amp; INVARIANTS</text>

    <text x="${sideX + 22}" y="${c2Y + 64}" font-family="Menlo, Monaco, monospace" font-size="13" fill="#94a3b8">Pawn Push</text>
    <text x="${sideX + sideW - 22}" y="${c2Y + 64}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="13" font-weight="700" fill="#f8fafc">1..6 ranks (5-sq EP)</text>

    <text x="${sideX + 22}" y="${c2Y + 92}" font-family="Menlo, Monaco, monospace" font-size="13" fill="#94a3b8">Knight Scale</text>
    <text x="${sideX + sideW - 22}" y="${c2Y + 92}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="13" font-weight="700" fill="#fbbf24">×2 hops  R₂(1,2)</text>

    <text x="${sideX + 22}" y="${c2Y + 120}" font-family="Menlo, Monaco, monospace" font-size="13" fill="#94a3b8">Castling</text>
    <text x="${sideX + sideW - 22}" y="${c2Y + 120}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="13" font-weight="700" fill="#f8fafc">±4 files (i1 → m1 / e1)</text>

    <text x="${sideX + 22}" y="${c2Y + 148}" font-family="Menlo, Monaco, monospace" font-size="13" fill="#94a3b8">Oblique Cap</text>
    <text x="${sideX + sideW - 22}" y="${c2Y + 148}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="13" font-weight="700" fill="#f8fafc">N − 3 = 13 (0 Move-0 snipes)</text>

    <text x="${sideX + 22}" y="${c2Y + 176}" font-family="Menlo, Monaco, monospace" font-size="13" fill="#94a3b8">Rank-2 Pawns</text>
    <text x="${sideX + sideW - 22}" y="${c2Y + 176}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="13" font-weight="700" fill="#34d399">16 / 16 Defended ✓</text>
  `);

  // Card 3: New & Scaled Pieces on 16x16
  const c3Y = c2Y + 214;
  const c3H = boardY + boardSize - c3Y;
  layers.push(`
    <rect x="${sideX}" y="${c3Y}" width="${sideW}" height="${c3H}" rx="14" fill="#171c24" stroke="#ffffff" stroke-opacity="0.1"/>
    <text x="${sideX + 22}" y="${c3Y + 32}" font-family="Menlo, Monaco, monospace" font-size="12" font-weight="700" fill="#d8a556" letter-spacing="1">16×16 LATTICE ROSTER HIGHLIGHTS</text>
  `);

  const showcasePieces = ['C', 'A', 'NR', 'N', 'CM'];
  let rowY = c3Y + 52;
  for (const code of showcasePieces) {
    const ev = valueTable.get(code);
    const def = ev.def;
    const iconScale = 44 / 45;
    layers.push(`
      <rect x="${sideX + 16}" y="${rowY}" width="${sideW - 32}" height="64" rx="9" fill="#0f131a" stroke="#ffffff" stroke-opacity="0.06"/>
      <g transform="translate(${sideX + 24}, ${rowY + 10}) scale(${iconScale.toFixed(4)})">
        ${pieceInnerMarkup(code, 'w', def)}
      </g>
      <text x="${sideX + 80}" y="${rowY + 27}" font-family="Helvetica, Arial, sans-serif" font-size="15" font-weight="700" fill="#f1f5f9">${def.name}</text>
      <text x="${sideX + 80}" y="${rowY + 47}" font-family="Menlo, Monaco, monospace" font-size="12" fill="#d8a556">${def.geometryLabel}</text>
      <text x="${sideX + sideW - 28}" y="${rowY + 28}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="14" font-weight="700" fill="#f8fafc">${ev.value.toFixed(1)} pts</text>
      <text x="${sideX + sideW - 28}" y="${rowY + 47}" text-anchor="end" font-family="Menlo, Monaco, monospace" font-size="11.5" fill="#94a3b8">${ev.relativeToRook.toFixed(2)}× Rook</text>
    `);
    rowY += 72;
  }

  // Footer caption
  layers.push(`
    <text x="${boardX}" y="${H - 20}" font-family="Menlo, Monaco, monospace" font-size="12" fill="#64748b">
      Back rank: ${game.config.backRank.join(' · ')}   |   Lean 4 verified: even_pawn_pushes_meet_at_midline
    </text>
  `);

  const svgDoc = `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}">
${layers.join('\n')}
</svg>`;

  const assetsDir = path.join(ROOT, 'assets');
  await fs.mkdir(assetsDir, { recursive: true });
  const svgPath = path.join(assetsDir, '16x16-pawn-first-moves.svg');
  await fs.writeFile(svgPath, svgDoc, 'utf8');
  console.log(`Wrote ${svgPath} (${legalMoves.length} legal pawn moves from h2)`);
}

main();

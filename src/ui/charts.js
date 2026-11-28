/**
 * Crisp Zero-Dependency SVG Data Visualizations & Geometry Renderers
 * for the Balance Lab and Piece Geometry Studio.
 */

import { fileToLabel } from '../engine/setup.js';
import { renderPieceSVG } from './icons.js';

const SERIES_META = {
  Q:  { name: 'Queen',       color: '#e6b85c', dash: '' },
  C:  { name: 'Chancellor',  color: '#e07a5f', dash: '' },
  A:  { name: 'Archbishop',  color: '#a78bfa', dash: '' },
  R:  { name: 'Rook',        color: '#60a5fa', dash: '' },
  NR: { name: 'Nightrider',  color: '#34d399', dash: '' },
  B:  { name: 'Bishop',      color: '#38bdf8', dash: '' },
  N:  { name: 'Knight (Adaptive)', color: '#fbbf24', dash: '' },
};

/**
 * Multi-line SVG chart comparing piece scaling across N = 5..24,
 * including the dashed "Classic Unscaled Knight" decay benchmark.
 */
export function renderScalingChartSVG(adaptSweep, classicSweep, metric = 'relativeToRook', activeN = 8) {
  const W = 760;
  const H = 310;
  const pad = { top: 22, right: 155, bottom: 38, left: 54 };
  const plotW = W - pad.left - pad.right;
  const plotH = H - pad.top - pad.bottom;

  const sizes = adaptSweep.sizes;
  const minN = sizes[0];
  const maxN = sizes[sizes.length - 1];

  const getVal = (pt) => {
    if (metric === 'relativeToRook') return pt.relativeToRook;
    if (metric === 'value') return pt.value;
    return pt.meanTransit;
  };

  let maxY = 0;
  for (const pts of adaptSweep.series.values()) {
    for (const pt of pts) maxY = Math.max(maxY, getVal(pt));
  }
  for (const pt of classicSweep.series.get('N')) {
    maxY = Math.max(maxY, getVal(pt));
  }
  maxY = Math.ceil((maxY * 1.12) * 2) / 2;
  if (maxY < 2) maxY = 2;

  const xPos = (N) => pad.left + ((N - minN) / (maxN - minN)) * plotW;
  const yPos = (v) => pad.top + plotH - (v / maxY) * plotH;

  // Grid lines
  const yTicks = 5;
  let gridHtml = '';
  for (let i = 0; i <= yTicks; i++) {
    const val = (maxY / yTicks) * i;
    const y = yPos(val);
    gridHtml += `<line x1="${pad.left}" y1="${y}" x2="${pad.left + plotW}" y2="${y}" stroke="rgba(255,255,255,0.08)" stroke-width="1"/>`;
    gridHtml += `<text x="${pad.left - 8}" y="${y + 4}" text-anchor="end" fill="#94a3b8" font-size="11" font-family="ui-monospace, monospace">${val.toFixed(1)}</text>`;
  }

  for (const N of sizes) {
    const x = xPos(N);
    gridHtml += `<line x1="${x}" y1="${pad.top}" x2="${x}" y2="${pad.top + plotH}" stroke="rgba(255,255,255,0.04)" stroke-width="1"/>`;
    if (N === 5 || N % 2 === 0) {
      gridHtml += `<text x="${x}" y="${pad.top + plotH + 18}" text-anchor="middle" fill="${N === activeN ? '#f0c975' : '#94a3b8'}" font-size="11" font-weight="${N === activeN ? '700' : '400'}" font-family="ui-monospace, monospace">${N}</text>`;
    }
  }

  // Active N vertical indicator
  let activeLine = '';
  if (activeN >= minN && activeN <= maxN) {
    const ax = xPos(activeN);
    activeLine = `
      <line x1="${ax}" y1="${pad.top}" x2="${ax}" y2="${pad.top + plotH}" stroke="#d4a259" stroke-width="1.5" stroke-dasharray="4 3" opacity="0.85"/>
      <rect x="${ax - 22}" y="${pad.top - 18}" width="44" height="16" rx="4" fill="#d4a259"/>
      <text x="${ax}" y="${pad.top - 7}" text-anchor="middle" fill="#111418" font-size="10" font-weight="700" font-family="ui-monospace, monospace">${activeN}×${activeN}</text>`;
  }

  // Build paths
  const order = ['Q', 'C', 'A', 'R', 'NR', 'B', 'N'];
  let pathsHtml = '';
  let legendHtml = '';
  let legendY = pad.top + 8;

  for (const code of order) {
    const meta = SERIES_META[code];
    const pts = adaptSweep.series.get(code);
    const d = pts.map((pt, idx) => `${idx === 0 ? 'M' : 'L'}${xPos(pt.N).toFixed(1)},${yPos(getVal(pt)).toFixed(1)}`).join(' ');
    const strokeW = code === 'N' || code === 'R' ? 2.5 : 1.9;
    pathsHtml += `<path d="${d}" fill="none" stroke="${meta.color}" stroke-width="${strokeW}" stroke-linejoin="round" stroke-linecap="round"/>`;
    for (const pt of pts) {
      if (pt.N === activeN || pt.N === 8 || pt.N === 16 || pt.N === 24) {
        pathsHtml += `<circle cx="${xPos(pt.N).toFixed(1)}" cy="${yPos(getVal(pt)).toFixed(1)}" r="${pt.N === activeN ? 4 : 2.6}" fill="${meta.color}" stroke="#111418" stroke-width="1"/>`;
      }
    }

    legendHtml += `
      <g transform="translate(${pad.left + plotW + 14}, ${legendY})">
        <line x1="0" y1="0" x2="18" y2="0" stroke="${meta.color}" stroke-width="2.5"/>
        <text x="24" y="4" fill="#e2e8f0" font-size="11">${meta.name}</text>
      </g>`;
    legendY += 22;
  }

  // Overlay dashed Classic Unscaled Knight (k=1) to demonstrate the decay problem solved by Adaptive Scaling!
  const classicN = classicSweep.series.get('N');
  const dClassic = classicN.map((pt, idx) => `${idx === 0 ? 'M' : 'L'}${xPos(pt.N).toFixed(1)},${yPos(getVal(pt)).toFixed(1)}`).join(' ');
  pathsHtml += `<path d="${dClassic}" fill="none" stroke="#f87171" stroke-width="2.2" stroke-dasharray="5 4" stroke-linejoin="round"/>`;
  for (const pt of classicN) {
    if (pt.N === activeN || pt.N === 16 || pt.N === 24) {
      pathsHtml += `<circle cx="${xPos(pt.N).toFixed(1)}" cy="${yPos(getVal(pt)).toFixed(1)}" r="3" fill="#f87171" stroke="#111418" stroke-width="1"/>`;
    }
  }
  legendHtml += `
    <g transform="translate(${pad.left + plotW + 14}, ${legendY + 6})">
      <line x1="0" y1="0" x2="18" y2="0" stroke="#f87171" stroke-width="2.2" stroke-dasharray="4 3"/>
      <text x="24" y="4" fill="#fca5a5" font-size="11">Knight (Unscaled k=1)</text>
    </g>`;

  const yAxisTitle =
    metric === 'relativeToRook'
      ? 'Value Ratio (V / V_Rook)'
      : metric === 'value'
        ? 'Computed Value (Pawns)'
        : 'Mean Transit (Moves)';

  return `
    <svg viewBox="0 0 ${W} ${H}" class="scaling-chart-svg" role="img" aria-label="Piece scaling curves across board sizes">
      ${gridHtml}
      ${activeLine}
      ${pathsHtml}
      ${legendHtml}
      <text x="${pad.left + plotW / 2}" y="${H - 6}" text-anchor="middle" fill="#94a3b8" font-size="11">Board Dimension (N × N)</text>
      <text x="15" y="${pad.top + plotH / 2}" text-anchor="middle" fill="#94a3b8" font-size="11" transform="rotate(-90 15 ${pad.top + plotH / 2})">${yAxisTitle}</text>
    </svg>`;
}

/**
 * Render the Move-0 Rank-1 Pawn Defense Heatmap strip for the current NxN layout.
 */
export function renderPawnDefenseStrip(audit) {
  const { N, backRank } = audit;
  const defenders = audit.invariants.pawnDefenders;
  const cells = [];

  for (let f = 0; f < N; f++) {
    const count = defenders[f];
    const statusClass = count === 0 ? 'def-zero' : count === 1 ? 'def-one' : count === 2 ? 'def-two' : 'def-high';
    cells.push(`
      <div class="pawn-def-cell ${statusClass}" title="File ${fileToLabel(f)}: ${backRank[f]} behind pawn, ${count} defender${count === 1 ? '' : 's'}">
        <div class="pawn-def-count">${count}</div>
        <div class="pawn-def-file">${fileToLabel(f)}2</div>
        <div class="pawn-def-piece">${backRank[f]}</div>
      </div>`);
  }
  return `<div class="pawn-def-strip" style="grid-template-columns: repeat(${N}, minmax(0, 1fr))">${cells.join('')}</div>`;
}

/**
 * Render the interactive Piece Geometry Studio mini-board showing either:
 *   - 'vectors': D4 rays & jump trajectories from (ox, oy)
 *   - 'heatmap': exact BFS shortest-path moves from (ox, oy) to every square on the board
 */
export function renderGeometryBoardHTML(def, N, originX, originY, mode = 'vectors') {
  const displayN = Math.min(N, 16);
  const ox = Math.min(originX, displayN - 1);
  const oy = Math.min(originY, displayN - 1);

  // Compute moves from (ox, oy) on displayN x displayN
  const moveTargets = new Map(); // "x,y" -> { atomIdx, step, isLeap }
  const rayLines = []; // { x1, y1, x2, y2, atomIdx, isOblique }

  if (def.code === 'P') {
    const push = Math.min(def.initialPush || 2, displayN - 1 - oy);
    for (let s = 1; s <= push; s++) {
      if (oy + s < displayN) {
        moveTargets.set(`${ox},${oy + s}`, { atomIdx: 0, step: s, isLeap: false });
      }
    }
    if (oy + 1 < displayN) {
      if (ox - 1 >= 0) moveTargets.set(`${ox - 1},${oy + 1}`, { atomIdx: 1, step: 1, isLeap: true });
      if (ox + 1 < displayN) moveTargets.set(`${ox + 1},${oy + 1}`, { atomIdx: 1, step: 1, isLeap: true });
    }
  } else {
    def.atoms.forEach((atom, atomIdx) => {
      for (const [dx, dy] of atom.vectors) {
        let nx = ox + dx;
        let ny = oy + dy;
        let step = 1;
        let lastX = ox;
        let lastY = oy;

        while (step <= atom.maxSteps && nx >= 0 && nx < displayN && ny >= 0 && ny < displayN) {
          const key = `${nx},${ny}`;
          if (!moveTargets.has(key)) {
            moveTargets.set(key, { atomIdx, step, isLeap: atom.b >= 2 });
          }
          lastX = nx;
          lastY = ny;
          nx += dx;
          ny += dy;
          step++;
        }

        if (lastX !== ox || lastY !== oy) {
          rayLines.push({
            x1: ox,
            y1: oy,
            x2: lastX,
            y2: lastY,
            atomIdx,
            isOblique: atom.b >= 2,
          });
        }
      }
    });
  }

  // BFS transit heatmap from (ox, oy)
  let bfsDist = null;
  let maxDist = 1;
  if (mode === 'heatmap' && def.atoms && def.atoms.length > 0) {
    bfsDist = new Int16Array(displayN * displayN).fill(-1);
    const q = [oy * displayN + ox];
    bfsDist[oy * displayN + ox] = 0;
    let head = 0;
    while (head < q.length) {
      const idx = q[head++];
      const d = bfsDist[idx];
      if (d > maxDist) maxDist = d;
      const x = idx % displayN;
      const y = (idx - x) / displayN;
      for (const atom of def.atoms) {
        for (const [dx, dy] of atom.vectors) {
          let nx = x + dx;
          let ny = y + dy;
          let step = 1;
          while (step <= atom.maxSteps && nx >= 0 && nx < displayN && ny >= 0 && ny < displayN) {
            const nIdx = ny * displayN + nx;
            if (bfsDist[nIdx] === -1) {
              bfsDist[nIdx] = d + 1;
              q.push(nIdx);
            }
            nx += dx;
            ny += dy;
            step++;
          }
        }
      }
    }
  }

  const atomColors = ['#f0c975', '#38bdf8', '#34d399'];
  let cellsHtml = '';

  for (let y = displayN - 1; y >= 0; y--) {
    for (let x = 0; x < displayN; x++) {
      const isLight = (x + y) % 2 === 1;
      const isOrigin = x === ox && y === oy;
      const key = `${x},${y}`;
      const hit = moveTargets.get(key);

      let extraStyle = '';
      let inner = '';

      if (isOrigin) {
        inner = `<div class="geo-origin-piece">${renderPieceSVG(def.code, 'w', def)}</div>`;
      } else if (mode === 'heatmap' && bfsDist) {
        const d = bfsDist[y * displayN + x];
        if (d === -1) {
          extraStyle = 'background: repeating-linear-gradient(45deg, rgba(239,68,68,0.16), rgba(239,68,68,0.16) 4px, rgba(15,23,42,0.45) 4px, rgba(15,23,42,0.45) 8px);';
          inner = `<span class="geo-dist-unreach">∞</span>`;
        } else {
          const t = Math.min(1, (d - 1) / Math.max(1, maxDist - 1));
          const hue = Math.round(150 - t * 135); // emerald (1 move) -> amber -> coral (far)
          extraStyle = `background: hsla(${hue}, 68%, 42%, 0.58);`;
          inner = `<span class="geo-dist-num">${d}</span>`;
        }
      } else if (hit) {
        const col = atomColors[hit.atomIdx % atomColors.length];
        inner = `<span class="geo-target-dot" style="background:${col}; box-shadow: 0 0 8px ${col}"></span>`;
      }

      cellsHtml += `
        <button class="geo-cell ${isLight ? 'sq-light' : 'sq-dark'} ${isOrigin ? 'geo-origin' : ''}"
          data-gx="${x}" data-gy="${y}" style="${extraStyle}" title="${fileToLabel(x)}${y + 1}">
          ${inner}
        </button>`;
    }
  }

  // Build SVG vector lines overlay for 'vectors' mode
  let svgOverlay = '';
  if (mode === 'vectors') {
    const unit = 100 / displayN;
    const toSvgX = (x) => (x + 0.5) * unit;
    const toSvgY = (y) => (displayN - 1 - y + 0.5) * unit;

    const lines = rayLines
      .map((r) => {
        const col = atomColors[r.atomIdx % atomColors.length];
        const dash = r.isOblique ? 'stroke-dasharray="1.8 1.2"' : '';
        return `<line x1="${toSvgX(r.x1)}" y1="${toSvgY(r.y1)}" x2="${toSvgX(r.x2)}" y2="${toSvgY(r.y2)}" stroke="${col}" stroke-width="${Math.max(0.45, 0.9 - displayN * 0.025)}" ${dash} stroke-linecap="round" opacity="0.82"/>`;
      })
      .join('');

    svgOverlay = `<svg class="geo-vector-overlay" viewBox="0 0 100 100" preserveAspectRatio="none">${lines}</svg>`;
  }

  return `
    <div class="geo-board-wrap">
      <div class="geo-board" style="grid-template-columns: repeat(${displayN}, 1fr)">
        ${cellsHtml}
      </div>
      ${svgOverlay}
    </div>`;
}

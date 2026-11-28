import { ChessGame } from '../engine/board.js';
import { AdaptiveAI } from '../engine/ai.js';
import { getPieceDefinition, NAMED_OBLIQUE_FAMILIES } from '../engine/geometry.js';
import { fileToLabel } from '../engine/setup.js';
import {
  auditBoardBalance,
  computePieceValueTable,
  computeScalingSweep,
  evaluatePieceValue,
} from '../analysis/balance.js';
import { renderPieceSVG } from './icons.js';
import {
  renderGeometryBoardHTML,
  renderPawnDefenseStrip,
  renderScalingChartSVG,
} from './charts.js';

// Global application state
const state = {
  N: 8,
  adaptiveScaling: true,
  activeTab: 'play',
  flipped: false,
  theme: 'walnut',
  showVectors: true,
  mode: 'ai-b', // 'ai-b' | 'ai-w' | 'pvp' | 'aivai'
  strength: 'club',
  aivaiRunning: true,

  game: null,
  ai: null,
  valueTable: null,
  audit: null,
  selectedIdx: -1,
  legalMovesForSelected: [],
  inspectedCode: 'N',
  pendingPromotionMoves: null,
  aiTimer: null,
  aiThinking: false,
  lastAiInfo: '',

  // Balance Lab state
  chartMetric: 'relativeToRook',
  sweepCache: null,

  // Piece Atlas state
  atlasShowAll: false,
  atlasCode: 'A',
  atlasMode: 'vectors',
  atlasOrigin: { x: 4, y: 4 },
};

const SWEEP_SIZES = [5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24];

function getSweeps() {
  if (!state.sweepCache) {
    state.sweepCache = {
      adapt: computeScalingSweep(SWEEP_SIZES, true),
      classic: computeScalingSweep(SWEEP_SIZES, false),
    };
  }
  return state.sweepCache;
}

// DOM refs
const $ = (id) => document.getElementById(id);

function initGame(N = state.N, adaptiveScaling = state.adaptiveScaling) {
  stopAiLoop();
  state.N = N;
  state.adaptiveScaling = adaptiveScaling;
  state.game = new ChessGame(N, { adaptiveScaling });
  state.ai = new AdaptiveAI(state.game.config);
  state.valueTable = computePieceValueTable(N, { adaptiveScaling });
  state.audit = auditBoardBalance(N, { adaptiveScaling });
  state.selectedIdx = -1;
  state.legalMovesForSelected = [];
  state.pendingPromotionMoves = null;
  state.lastAiInfo = '';

  // Keep inspected & atlas codes valid for current roster
  if (!state.game.config.pieceCatalog.has(state.inspectedCode)) {
    state.inspectedCode = state.game.config.pieceCatalog.has('A') ? 'A' : 'N';
  }
  if (!state.atlasShowAll && !state.game.config.pieceCatalog.has(state.atlasCode)) {
    state.atlasCode = state.game.config.pieceCatalog.has('NR')
      ? 'NR'
      : state.game.config.pieceCatalog.has('A')
        ? 'A'
        : 'N';
  }
  const displayN = Math.min(N, 16);
  state.atlasOrigin = { x: Math.floor(displayN / 2), y: Math.floor(displayN / 2) };

  syncHeaderControls();
  renderAll();
  maybeScheduleAI();
}

function stopAiLoop() {
  if (state.aiTimer) {
    clearTimeout(state.aiTimer);
    state.aiTimer = null;
  }
  state.aiThinking = false;
}

function isAiTurn() {
  const status = state.game.getStatus();
  if (status.over) return false;
  if (state.mode === 'pvp') return false;
  if (state.mode === 'aivai') return state.aivaiRunning;
  if (state.mode === 'ai-b') return state.game.turn === 'b';
  if (state.mode === 'ai-w') return state.game.turn === 'w';
  return false;
}

function maybeScheduleAI() {
  stopAiLoop();
  if (!isAiTurn()) return;
  if (state.activeTab !== 'play' && state.mode === 'aivai') return;

  state.aiThinking = true;
  renderStatusBar();

  const delay = state.mode === 'aivai' ? 280 : 120;
  state.aiTimer = setTimeout(() => {
    state.aiTimer = null;
    if (!isAiTurn()) {
      state.aiThinking = false;
      renderStatusBar();
      return;
    }

    const t0 = performance.now();
    const result = state.ai.chooseMove(state.game, state.strength);
    const dt = Math.round(performance.now() - t0);
    state.aiThinking = false;

    if (result && result.move) {
      state.game.playMove(result.move);
      const evalPawns = (result.scoreCP / 100).toFixed(2);
      state.lastAiInfo = `d${result.depth} · ${result.nodes.toLocaleString()} nodes · ${dt}ms · eval ${evalPawns > 0 ? '+' : ''}${evalPawns}`;
      const tel = $('ai-telemetry');
      if (tel) tel.textContent = state.lastAiInfo;
      state.selectedIdx = -1;
      state.legalMovesForSelected = [];
      renderPlayView();
      maybeScheduleAI();
    } else {
      renderStatusBar();
    }
  }, delay);
}

function syncHeaderControls() {
  $('size-slider').value = String(state.N);
  $('size-readout').textContent = `${state.N}×${state.N}`;
  $('adaptive-toggle').checked = state.adaptiveScaling;

  document.querySelectorAll('.preset-btn').forEach((btn) => {
    btn.classList.toggle('active', Number(btn.dataset.n) === state.N);
  });

  const r = state.game.config.rules;
  $('rules-pills').innerHTML = `
    <span class="rule-pill">Pawn push <strong>1..${r.pawnInitialPush}</strong></span>
    <span class="rule-pill">Castle <strong>±${r.castleDistance}</strong></span>
    <span class="rule-pill">Knight hops <strong>×${r.knightScaleK}</strong></span>
    <span class="rule-pill">Oblique cap <strong>${r.obliqueReachCap}</strong></span>
    <span class="rule-pill">Types <strong>${state.game.config.pieceCatalog.size}</strong></span>`;
}

function renderAll() {
  renderPlayView();
  if (state.activeTab === 'balance') renderBalanceLab();
  if (state.activeTab === 'atlas') renderPieceAtlas();
}

// =========================================================================
// TAB 1: PLAY BOARD
// =========================================================================

function renderPlayView() {
  renderStatusBar();
  renderBoard();
  renderInspector();
  renderMoveHistory();

  const aivaiBar = $('aivai-bar');
  if (state.mode === 'aivai') {
    aivaiBar.classList.remove('hidden');
    $('btn-aivai-toggle').textContent = state.aivaiRunning ? 'Pause Match' : 'Resume Match';
  } else {
    aivaiBar.classList.add('hidden');
  }
}

function renderStatusBar() {
  const game = state.game;
  const status = game.getStatus();
  const swatch = document.querySelector('#turn-indicator .turn-swatch');
  swatch.className = `turn-swatch ${game.turn === 'w' ? 'white' : 'black'}`;

  let text = `${game.turn === 'w' ? 'White' : 'Black'} to move`;
  if (status.over) {
    text = status.reason;
  } else if (state.aiThinking) {
    text = `AI thinking (${game.turn === 'w' ? 'White' : 'Black'})…`;
  } else if (status.inCheck) {
    text = `${game.turn === 'w' ? 'White' : 'Black'} to move — CHECK!`;
  }
  $('status-text').textContent = text;

  // Material readout using computed NxN piece values
  let wMat = 0;
  let bMat = 0;
  for (let i = 0; i < game.squares.length; i++) {
    const p = game.squares[i];
    if (!p || p.code === 'K') continue;
    const val = state.valueTable.get(p.code)?.value ?? 1;
    if (p.color === 'w') wMat += val;
    else bMat += val;
  }
  const diff = wMat - bMat;
  const matEl = $('material-readout');
  if (Math.abs(diff) < 0.05) {
    matEl.textContent = 'Material: Even';
  } else {
    matEl.textContent = `Material: ${diff > 0 ? 'White' : 'Black'} +${Math.abs(diff).toFixed(1)}`;
  }
}

function renderBoard() {
  const game = state.game;
  const N = game.N;
  const boardEl = $('chess-board');
  boardEl.className = `chess-board theme-${state.theme}`;
  boardEl.style.gridTemplateColumns = `repeat(${N}, 1fr)`;
  boardEl.style.gridTemplateRows = `repeat(${N}, 1fr)`;

  const lastEntry = game.history[game.history.length - 1];
  const lastFrom = lastEntry ? lastEntry.move.from : -1;
  const lastTo = lastEntry ? lastEntry.move.to : -1;

  const inCheck = game.isInCheck(game.turn);
  const checkKingIdx = inCheck ? game.kingPos[game.turn] : -1;

  const legalByDest = new Map();
  for (const m of state.legalMovesForSelected) {
    if (!legalByDest.has(m.to)) legalByDest.set(m.to, m);
  }

  const coordFontSize = N <= 10 ? 10 : N <= 16 ? 8 : 6.5;
  const showCoords = N <= 22;

  const parts = [];
  for (let row = 0; row < N; row++) {
    const y = state.flipped ? row : N - 1 - row;
    for (let col = 0; col < N; col++) {
      const x = state.flipped ? N - 1 - col : col;
      const idx = y * N + x;
      const isLight = (x + y) % 2 === 1;
      const piece = game.squares[idx];
      const legalMove = legalByDest.get(idx);

      let classes = `square ${isLight ? 'sq-light' : 'sq-dark'}`;
      if (idx === state.selectedIdx) classes += ' selected';
      else if (idx === lastFrom || idx === lastTo) classes += ' last-move';
      if (idx === checkKingIdx) classes += ' in-check';

      let inner = '';
      if (showCoords && col === 0) {
        inner += `<span class="coord-rank" style="font-size:${coordFontSize}px">${y + 1}</span>`;
      }
      if (showCoords && row === N - 1) {
        inner += `<span class="coord-file" style="font-size:${coordFontSize}px">${fileToLabel(x)}</span>`;
      }

      if (piece) {
        const def = game.config.pieceCatalog.get(piece.code);
        inner += renderPieceSVG(piece.code, piece.color, def);
      }

      if (legalMove) {
        if (legalMove.captured || legalMove.isEnPassant) {
          inner += `<span class="capture-ring"></span>`;
        } else {
          inner += `<span class="legal-dot"></span>`;
        }
        if (legalMove.isCastle) {
          inner += `<span class="special-tag">O-O</span>`;
        } else if (legalMove.isEnPassant) {
          inner += `<span class="special-tag">EP</span>`;
        } else if (legalMove.promotion) {
          inner += `<span class="special-tag">★</span>`;
        }
      }

      parts.push(`<button class="${classes}" data-idx="${idx}" aria-label="${fileToLabel(x)}${y + 1}">${inner}</button>`);
    }
  }

  boardEl.innerHTML = parts.join('');
  renderBoardVectorOverlay();
}

/**
 * Draw crisp geometric movement vectors over the active board when a piece is selected.
 */
function renderBoardVectorOverlay() {
  const svg = $('board-vector-svg');
  if (!state.showVectors || state.selectedIdx < 0 || state.legalMovesForSelected.length === 0) {
    svg.innerHTML = '';
    return;
  }

  const N = state.N;
  const unit = 100 / N;
  const toSvg = (idx) => {
    const x = idx % N;
    const y = (idx - x) / N;
    const col = state.flipped ? N - 1 - x : x;
    const row = state.flipped ? y : N - 1 - y;
    return [(col + 0.5) * unit, (row + 0.5) * unit];
  };

  const [fx, fy] = toSvg(state.selectedIdx);
  const piece = state.game.squares[state.selectedIdx];
  const def = piece ? state.game.config.pieceCatalog.get(piece.code) : null;
  const strokeW = Math.max(0.32, 0.72 - N * 0.018);

  const uniqueDests = new Map();
  for (const m of state.legalMovesForSelected) {
    if (!uniqueDests.has(m.to)) uniqueDests.set(m.to, m);
  }

  const lines = [];
  for (const move of uniqueDests.values()) {
    const [tx, ty] = toSvg(move.to);
    const sx = state.selectedIdx % N;
    const sy = (state.selectedIdx - sx) / N;
    const dx = Math.abs((move.to % N) - sx);
    const dy = Math.abs(((move.to - (move.to % N)) / N) - sy);
    const isOblique = dx > 0 && dy > 0 && dx !== dy;
    const color = move.captured
      ? 'rgba(248, 113, 113, 0.72)'
      : move.isCastle
        ? 'rgba(52, 211, 153, 0.8)'
        : isOblique
          ? 'rgba(56, 189, 248, 0.72)'
          : 'rgba(240, 201, 117, 0.65)';

    if (isOblique && def?.code !== 'P') {
      // Subtle dashed trajectory for oblique leaps & oblique riders
      lines.push(
        `<line x1="${fx.toFixed(2)}" y1="${fy.toFixed(2)}" x2="${tx.toFixed(2)}" y2="${ty.toFixed(2)}" stroke="${color}" stroke-width="${strokeW}" stroke-dasharray="1.3 0.9" stroke-linecap="round"/>`
      );
    } else {
      lines.push(
        `<line x1="${fx.toFixed(2)}" y1="${fy.toFixed(2)}" x2="${tx.toFixed(2)}" y2="${ty.toFixed(2)}" stroke="${color}" stroke-width="${strokeW}" stroke-linecap="round"/>`
      );
    }
  }

  svg.innerHTML = lines.join('');
}

function renderInspector() {
  const code = state.inspectedCode;
  const ev = state.valueTable.get(code) || evaluatePieceValue(code, state.N, { adaptiveScaling: state.adaptiveScaling });
  const def = ev.def;

  const valLabel = code === 'K' ? 'Royal' : `${ev.value.toFixed(2)} pawns`;
  const ratioLabel = ev.relativeToRook ? `${ev.relativeToRook.toFixed(2)}× Rook` : (code === 'K' ? 'Objective' : 'Base unit');

  $('inspector-body').innerHTML = `
    <div class="inspector-top">
      <div class="inspector-icon-box">${renderPieceSVG(code, 'w', def)}</div>
      <div>
        <div class="inspector-title">${def.name} <span class="muted-mono">(${def.symbol})</span></div>
        <div class="inspector-formula">${def.geometryLabel}</div>
      </div>
    </div>
    <div class="inspector-tags">
      <span class="tag tag-gold">${valLabel}</span>
      <span class="tag tag-sky">${ratioLabel}</span>
      <span class="tag ${def.colorBound ? '' : 'tag-green'}">${def.colorBound ? 'Color-Bound (50%)' : 'Full Board (100%)'}</span>
      <span class="tag">Mob: ${ev.metrics.emptyMobility.toFixed(1)}</span>
    </div>
    <p class="inspector-desc">${def.description}</p>`;
}

function renderMoveHistory() {
  const history = state.game.history;
  $('move-count-label').textContent = `${history.length} ${history.length === 1 ? 'ply' : 'plies'}`;

  // Captured pieces summary
  const wCaps = [];
  const bCaps = [];
  for (const h of history) {
    if (h.move.captured) {
      if (h.move.piece.color === 'w') wCaps.push(h.move.captured.code);
      else bCaps.push(h.move.captured.code);
    }
  }
  const sortVal = (a, b) => (state.valueTable.get(b)?.value ?? 0) - (state.valueTable.get(a)?.value ?? 0);
  wCaps.sort(sortVal);
  bCaps.sort(sortVal);

  $('captured-row').innerHTML = `
    <div class="cap-group" title="Captured by White">${wCaps.length ? 'W took: ' + wCaps.map(c => `<span class="cap-chip">${c}</span>`).join('') : ''}</div>
    <div class="cap-group" title="Captured by Black">${bCaps.length ? 'B took: ' + bCaps.map(c => `<span class="cap-chip">${c}</span>`).join('') : ''}</div>`;

  const listEl = $('move-list');
  if (history.length === 0) {
    listEl.innerHTML = `<div class="move-empty">Click any White piece to inspect its lattice vectors and play.</div>`;
    return;
  }

  const rows = [];
  for (let i = 0; i < history.length; i += 2) {
    const moveNum = Math.floor(i / 2) + 1;
    const wSan = history[i]?.san || '';
    const bSan = history[i + 1]?.san || '';
    rows.push(`<div class="move-row"><span class="move-num">${moveNum}.</span><span>${wSan}</span><span>${bSan}</span></div>`);
  }
  listEl.innerHTML = rows.join('');
  listEl.scrollTop = listEl.scrollHeight;
}

function handleSquareClick(idx) {
  if (state.aiThinking || isAiTurn()) return;
  const game = state.game;
  const status = game.getStatus();
  if (status.over) return;

  const clickedPiece = game.squares[idx];
  if (clickedPiece) {
    state.inspectedCode = clickedPiece.code;
    renderInspector();
  }

  // Check if clicking a legal destination for the currently selected piece
  if (state.selectedIdx >= 0) {
    const matching = state.legalMovesForSelected.filter((m) => m.to === idx);
    if (matching.length > 0) {
      if (matching.length > 1 && matching[0].promotion) {
        openPromotionModal(matching);
      } else {
        executePlayerMove(matching[0]);
      }
      return;
    }
  }

  // Otherwise select a friendly piece if it has legal moves
  if (clickedPiece && clickedPiece.color === game.turn) {
    if (state.selectedIdx === idx) {
      state.selectedIdx = -1;
      state.legalMovesForSelected = [];
    } else {
      state.selectedIdx = idx;
      state.legalMovesForSelected = game.generateLegalMoves(idx);
    }
    renderBoard();
  } else {
    state.selectedIdx = -1;
    state.legalMovesForSelected = [];
    renderBoard();
  }
}

function executePlayerMove(move) {
  state.game.playMove(move);
  state.selectedIdx = -1;
  state.legalMovesForSelected = [];
  renderPlayView();
  maybeScheduleAI();
}

function openPromotionModal(promoMoves) {
  state.pendingPromotionMoves = promoMoves;
  const color = promoMoves[0].piece.color;
  const container = $('promo-options');
  container.innerHTML = promoMoves
    .map((m, idx) => {
      const ev = state.valueTable.get(m.promotion);
      return `
        <button class="promo-btn" data-pidx="${idx}">
          ${renderPieceSVG(m.promotion, color, ev?.def)}
          <span>${ev?.def.name || m.promotion}</span>
          <small>${ev ? ev.value.toFixed(1) + ' pts' : ''}</small>
        </button>`;
    })
    .join('');

  $('promo-modal').classList.remove('hidden');
}

function closePromotionModal() {
  state.pendingPromotionMoves = null;
  $('promo-modal').classList.add('hidden');
}

// =========================================================================
// TAB 2: BALANCE LAB
// =========================================================================

function renderBalanceLab() {
  const audit = state.audit;
  const inv = audit.invariants;
  const stats = audit.armyStats;

  // 1. Invariants Grid
  $('invariants-grid').innerHTML = `
    <div class="inv-card ${inv.zeroMove0Threats ? 'pass' : 'fail'}">
      <div class="inv-label">Move-0 Tactical Safety</div>
      <div class="inv-value">${inv.zeroMove0Threats ? '0 Threats' : inv.move0Threats.length + ' Threats'} <span class="badge-pass">${inv.zeroMove0Threats ? 'PASS' : 'FAIL'}</span></div>
      <div class="inv-detail">Oblique riders capped at Chebyshev reach ≤ N−3 (${audit.rules.obliqueReachCap}) prevent opening snipes.</div>
    </div>
    <div class="inv-card ${inv.allPawnsDefended ? 'pass' : 'fail'}">
      <div class="inv-label">Move-0 Pawn Defense</div>
      <div class="inv-value">${audit.N - inv.undefendedPawns.length}/${audit.N} Defended <span class="badge-pass">${inv.allPawnsDefended ? 'PASS' : 'FAIL'}</span></div>
      <div class="inv-detail">Every friendly rank-1 pawn starts guarded by ≥ 1 back-rank piece (min: ${Math.min(...inv.pawnDefenders)}).</div>
    </div>
    <div class="inv-card ${inv.strictColorParity ? 'pass' : 'fail'}">
      <div class="inv-label">Color-Complex Parity</div>
      <div class="inv-value">${inv.strictColorParity ? 'Balanced L/D' : 'Imbalanced'} <span class="badge-pass">${inv.strictColorParity ? 'PASS' : 'FAIL'}</span></div>
      <div class="inv-detail">${audit.N % 2 === 0 ? 'Even N: bilateral mirroring automatically pairs opposite colors.' : 'Odd N: parity-preserving wing pairing balances Light & Dark squares.'}</div>
    </div>
    <div class="inv-card pass">
      <div class="inv-label">Army Power Density</div>
      <div class="inv-value">${stats.avgPieceRookRatio.toFixed(2)}× Rook <span class="badge-pass">${stats.openingLegalMoves} moves</span></div>
      <div class="inv-detail">Mean non-pawn piece: ${stats.avgPieceValue.toFixed(2)} pts · Total army: ${stats.totalArmyMaterial.toFixed(1)} pts (symmetric).</div>
    </div>`;

  // 2. Scaling Curves SVG
  const { adapt, classic } = getSweeps();
  $('scaling-chart-container').innerHTML = renderScalingChartSVG(adapt, classic, state.chartMetric, state.N);

  // 3. Piece Values Table
  $('table-n-badge').textContent = `${state.N}×${state.N}${state.adaptiveScaling ? ' (Adaptive)' : ' (Classic k=1)'}`;
  const rows = [...state.valueTable.values()].sort((a, b) => {
    if (a.code === 'K') return 1;
    if (b.code === 'K') return -1;
    return b.value - a.value;
  });

  $('piece-values-table').innerHTML = `
    <table class="val-table">
      <thead>
        <tr>
          <th>Piece</th>
          <th>Lattice Geometry</th>
          <th>Empty Mob</th>
          <th>Mid Mob</th>
          <th>Transit</th>
          <th>Value</th>
          <th>/ Rook</th>
        </tr>
      </thead>
      <tbody>
        ${rows
          .map(
            (ev) => `
          <tr class="clickable-row" data-atlas-code="${ev.code}" title="Click to inspect ${ev.name} in Piece Atlas">
            <td><div class="piece-cell">${renderPieceSVG(ev.code, 'w', ev.def)}<span>${ev.name}</span></div></td>
            <td class="mono">${ev.def.geometryLabel}</td>
            <td class="mono">${ev.metrics.emptyMobility.toFixed(2)}</td>
            <td class="mono">${ev.metrics.middlegameMobility.toFixed(2)}</td>
            <td class="mono">${ev.metrics.meanTransitMoves.toFixed(2)}</td>
            <td class="mono"><strong>${ev.code === 'K' ? 'Royal' : ev.value.toFixed(2)}</strong></td>
            <td class="mono">${ev.relativeToRook ? ev.relativeToRook.toFixed(2) + '×' : '—'}</td>
          </tr>`
          )
          .join('')}
      </tbody>
    </table>`;

  // 4. Move-0 Pawn Defense Heatmap Strip
  $('pawn-defense-container').innerHTML = renderPawnDefenseStrip(audit);

  // 5. Army Power-Tier Distribution Bar
  const tiers = [
    { key: 'minor', label: 'Minors', color: '#38bdf8' },
    { key: 'oblique-rider', label: 'Oblique Riders', color: '#34d399' },
    { key: 'major', label: 'Majors (R)', color: '#60a5fa' },
    { key: 'hybrid', label: 'Hybrids (A/C)', color: '#a78bfa' },
    { key: 'super', label: 'Super (Q/AM)', color: '#e6b85c' },
  ];
  const totalTierPieces = Object.values(stats.tierCounts).reduce((a, b) => a + b, 0) || 1;
  $('tier-bar-container').innerHTML = `
    <div class="tier-stacked-bar">
      ${tiers
        .filter((t) => stats.tierCounts[t.key] > 0)
        .map(
          (t) =>
            `<div style="width:${((stats.tierCounts[t.key] / totalTierPieces) * 100).toFixed(1)}%; background:${t.color}" title="${t.label}: ${stats.tierCounts[t.key]}"></div>`
        )
        .join('')}
    </div>
    <div class="tier-legend">
      ${tiers
        .map(
          (t) =>
            `<span><i class="tier-dot" style="background:${t.color}"></i>${t.label}: <strong>${stats.tierCounts[t.key]}</strong></span>`
        )
        .join('')}
    </div>`;

  // 6. Color Parity Details
  const parityDetails = inv.colorParityDetails;
  $('parity-details-container').innerHTML =
    parityDetails.length === 0
      ? `<span class="hint-text">No color-bound pieces on this board.</span>`
      : `<div class="parity-chips">${parityDetails
          .map(
            (d) =>
              `<span class="parity-chip">${d.code}: <strong>${d.light}L / ${d.dark}D</strong> ${d.balanced ? '✓' : '✗'}</span>`
          )
          .join('')}</div>`;
}

// =========================================================================
// TAB 3: PIECE ATLAS (GEOMETRY STUDIO)
// =========================================================================

function getAtlasCodes() {
  if (!state.atlasShowAll) {
    return [...state.game.config.pieceCatalog.keys()];
  }
  const all = ['K', 'Q', 'AM', 'C', 'A', 'R', 'B', 'P'];
  for (const fam of NAMED_OBLIQUE_FAMILIES.slice(0, 5)) {
    all.push(fam.leaperCode, fam.riderCode);
  }
  return all;
}

function renderPieceAtlas() {
  const codes = getAtlasCodes();
  if (!codes.includes(state.atlasCode)) state.atlasCode = codes[0];

  const opts = { adaptiveScaling: state.adaptiveScaling };
  const listEl = $('atlas-piece-list');
  listEl.innerHTML = codes
    .map((code) => {
      const def = getPieceDefinition(code, state.N, opts);
      const inGame = state.game.config.pieceCatalog.has(code);
      return `
        <button class="atlas-item ${code === state.atlasCode ? 'active' : ''}" data-code="${code}">
          ${renderPieceSVG(code, 'w', def)}
          <div class="atlas-item-meta">
            <div class="atlas-item-name">${def.name} ${inGame ? '' : '<span class="muted-mono">(Atlas)</span>'}</div>
            <div class="atlas-item-sub">${def.geometryLabel}</div>
          </div>
        </button>`;
    })
    .join('');

  const ev = evaluatePieceValue(state.atlasCode, state.N, opts);
  const def = ev.def;
  const rookVal = evaluatePieceValue('R', state.N, opts).value;
  const ratio = state.atlasCode === 'K' ? 'Royal' : `${(ev.value / rookVal).toFixed(2)}× Rook`;

  $('atlas-header-info').innerHTML = `
    <h2>${def.name} <span class="muted-mono">${def.geometryLabel}</span></h2>
    <p class="card-sub">${def.description}</p>`;

  const displayN = Math.min(state.N, 16);
  $('atlas-board-container').innerHTML = renderGeometryBoardHTML(
    def,
    displayN,
    state.atlasOrigin.x,
    state.atlasOrigin.y,
    state.atlasMode
  );

  // Metrics & Atom cards
  const atomsHtml =
    def.atoms.length === 0
      ? `<div class="atom-card"><div class="atom-card-head"><span>Forward March &amp; Diagonal Capture</span><span>1..${def.initialPush}</span></div><div class="hint-text">Generalizes the 8×8 double-step so opposing pawns meet face-to-face at the board midline on Move 1.</div></div>`
      : def.atoms
          .map((a) => {
            const norm = Math.hypot(a.a, a.b).toFixed(2);
            const stepsLabel = Number.isFinite(a.maxSteps) ? `max ${a.maxSteps} step${a.maxSteps === 1 ? '' : 's'}` : 'full-board ray';
            return `
              <div class="atom-card">
                <div class="atom-card-head">
                  <span>D₄(${a.a}, ${a.b}) · ${a.vectors.length} rays</span>
                  <span>${stepsLabel}</span>
                </div>
                <div class="hint-text">
                  Step norm √(${a.a}²+${a.b}²) = ${norm} · Parity (${a.a}+${a.b}=${a.a + a.b}): <strong>${a.colorBound ? 'Even (Color-Bound)' : 'Odd (Color-Alternating)'}</strong>
                </div>
              </div>`;
          })
          .join('');

  $('atlas-metrics-panel').innerHTML = `
    <div class="atlas-metric-grid">
      <div class="metric-box">
        <div class="metric-box-label">Computed Value (${state.N}×${state.N})</div>
        <div class="metric-box-val">${state.atlasCode === 'K' ? 'Royal' : ev.value.toFixed(2) + ' pts'}</div>
      </div>
      <div class="metric-box">
        <div class="metric-box-label">Power vs Rook</div>
        <div class="metric-box-val">${ratio}</div>
      </div>
      <div class="metric-box">
        <div class="metric-box-label">Empty / Mid Mobility</div>
        <div class="metric-box-val">${ev.metrics.emptyMobility.toFixed(1)} / ${ev.metrics.middlegameMobility.toFixed(1)}</div>
      </div>
      <div class="metric-box">
        <div class="metric-box-label">Reachability / Transit</div>
        <div class="metric-box-val">${Math.round(ev.metrics.reachableFraction * 100)}% · ${ev.metrics.meanTransitMoves.toFixed(2)} mv</div>
      </div>
    </div>
    <h3 class="audit-subsection" style="font-size:12px; color:var(--text-muted); text-transform:uppercase; margin-bottom:8px;">D₄ Movement Generators</h3>
    ${atomsHtml}`;
}

// =========================================================================
// EVENT BINDINGS
// =========================================================================

function bindEvents() {
  // Tabs
  document.querySelectorAll('.tab-btn').forEach((btn) => {
    btn.addEventListener('click', () => {
      state.activeTab = btn.dataset.tab;
      document.querySelectorAll('.tab-btn').forEach((b) => {
        const active = b === btn;
        b.classList.toggle('active', active);
        b.setAttribute('aria-selected', String(active));
      });
      document.querySelectorAll('.tab-view').forEach((v) => {
        v.classList.toggle('active', v.id === `view-${state.activeTab}`);
      });
      if (state.activeTab === 'balance') renderBalanceLab();
      if (state.activeTab === 'atlas') renderPieceAtlas();
      if (state.activeTab === 'play') maybeScheduleAI();
    });
  });

  // Board size slider & presets
  $('size-slider').addEventListener('input', (e) => {
    initGame(Number(e.target.value), state.adaptiveScaling);
  });

  $('preset-buttons').addEventListener('click', (e) => {
    const btn = e.target.closest('.preset-btn');
    if (!btn) return;
    initGame(Number(btn.dataset.n), state.adaptiveScaling);
  });

  $('adaptive-toggle').addEventListener('change', (e) => {
    initGame(state.N, e.target.checked);
  });

  // Chessboard clicks & hover inspect
  $('chess-board').addEventListener('click', (e) => {
    const sq = e.target.closest('.square');
    if (!sq) return;
    handleSquareClick(Number(sq.dataset.idx));
  });

  // Board toolbar options
  $('vector-overlay-toggle').addEventListener('change', (e) => {
    state.showVectors = e.target.checked;
    renderBoardVectorOverlay();
  });

  $('theme-select').addEventListener('change', (e) => {
    state.theme = e.target.value;
    renderBoard();
  });

  // Sidebar controls
  $('btn-new').addEventListener('click', () => {
    initGame(state.N, state.adaptiveScaling);
  });

  $('btn-undo').addEventListener('click', () => {
    stopAiLoop();
    state.game.undoMove();
    // In Human vs AI mode, undo AI reply too if it's currently AI's turn
    if ((state.mode === 'ai-b' && state.game.turn === 'b') || (state.mode === 'ai-w' && state.game.turn === 'w')) {
      state.game.undoMove();
    }
    state.selectedIdx = -1;
    state.legalMovesForSelected = [];
    renderPlayView();
  });

  $('btn-flip').addEventListener('click', () => {
    state.flipped = !state.flipped;
    renderBoard();
  });

  $('mode-select').addEventListener('change', (e) => {
    state.mode = e.target.value;
    if (state.mode === 'aivai') state.aivaiRunning = true;
    renderPlayView();
    maybeScheduleAI();
  });

  $('strength-select').addEventListener('change', (e) => {
    state.strength = e.target.value;
  });

  $('btn-aivai-toggle').addEventListener('click', () => {
    state.aivaiRunning = !state.aivaiRunning;
    renderPlayView();
    maybeScheduleAI();
  });

  $('btn-open-atlas').addEventListener('click', () => {
    state.atlasCode = state.inspectedCode;
    document.querySelector('.tab-btn[data-tab="atlas"]').click();
  });

  // Promotion modal
  $('promo-options').addEventListener('click', (e) => {
    const btn = e.target.closest('.promo-btn');
    if (!btn || !state.pendingPromotionMoves) return;
    const move = state.pendingPromotionMoves[Number(btn.dataset.pidx)];
    closePromotionModal();
    executePlayerMove(move);
  });

  $('promo-modal').addEventListener('click', (e) => {
    if (e.target === $('promo-modal')) closePromotionModal();
  });

  // Balance Lab interactions
  $('chart-metric-group').addEventListener('click', (e) => {
    const btn = e.target.closest('.seg-btn');
    if (!btn) return;
    state.chartMetric = btn.dataset.metric;
    document.querySelectorAll('#chart-metric-group .seg-btn').forEach((b) => b.classList.toggle('active', b === btn));
    renderBalanceLab();
  });

  $('piece-values-table').addEventListener('click', (e) => {
    const row = e.target.closest('tr[data-atlas-code]');
    if (!row) return;
    state.atlasCode = row.dataset.atlasCode;
    document.querySelector('.tab-btn[data-tab="atlas"]').click();
  });

  // Piece Atlas interactions
  $('atlas-show-all').addEventListener('change', (e) => {
    state.atlasShowAll = e.target.checked;
    renderPieceAtlas();
  });

  $('atlas-piece-list').addEventListener('click', (e) => {
    const item = e.target.closest('.atlas-item');
    if (!item) return;
    state.atlasCode = item.dataset.code;
    renderPieceAtlas();
  });

  $('atlas-mode-group').addEventListener('click', (e) => {
    const btn = e.target.closest('.seg-btn');
    if (!btn) return;
    state.atlasMode = btn.dataset.geomode;
    document.querySelectorAll('#atlas-mode-group .seg-btn').forEach((b) => b.classList.toggle('active', b === btn));
    renderPieceAtlas();
  });

  $('atlas-board-container').addEventListener('click', (e) => {
    const cell = e.target.closest('.geo-cell');
    if (!cell) return;
    state.atlasOrigin = { x: Number(cell.dataset.gx), y: Number(cell.dataset.gy) };
    renderPieceAtlas();
  });
}

// Bootstrap
bindEvents();
initGame(8, true);

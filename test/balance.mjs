import { auditBoardBalance, evaluatePieceValue, computeScalingSweep } from '../src/analysis/balance.js';

console.log('=== 8x8 PIECE VALUE CALIBRATION ===');
for (const code of ['P', 'N', 'B', 'NR', 'R', 'A', 'C', 'Q']) {
  const ev = evaluatePieceValue(code, 8, { adaptiveScaling: true });
  console.log(
    `${code.padEnd(3)} ${ev.name.padEnd(14)} val=${ev.value.toFixed(2).padStart(5)}  empty=${ev.metrics.emptyMobility.toFixed(2).padStart(5)}  mid=${ev.metrics.middlegameMobility.toFixed(2).padStart(5)}  transit=${ev.metrics.meanTransitMoves.toFixed(2).padStart(4)}  reach=${(ev.metrics.reachableFraction * 100).toFixed(0)}%`
  );
}

console.log('\n=== NxN BOARD LAYOUTS & BALANCE INVARIANTS (N = 5..24) ===');
for (let N = 5; N <= 24; N++) {
  const a = auditBoardBalance(N, { adaptiveScaling: true });
  const ok = a.invariants.zeroMove0Threats && a.invariants.allPawnsDefended && a.invariants.strictColorParity;
  console.log(
    `N=${String(N).padStart(2)} [${ok ? 'PASS' : 'FAIL'}] push=${a.rules.pawnInitialPush} castle=${a.rules.castleDistance} kN=${a.rules.knightScaleK} avg/R=${a.armyStats.avgPieceRookRatio.toFixed(2)} | ${a.backRank.join(' ')}`
  );
}

console.log('\n=== SCALE-INVARIANCE CHECK: KNIGHT / ROOK RATIO (ADAPTIVE vs CLASSIC) ===');
const sizes = [8, 10, 12, 14, 16, 20, 24];
const adapt = computeScalingSweep(sizes, true);
const classic = computeScalingSweep(sizes, false);
console.log('  N | Adapt N/R | Classic N/R | B/R   | NR/R  | A/R   | C/R   | Q/R');
for (let i = 0; i < sizes.length; i++) {
  const N = sizes[i];
  const nA = adapt.series.get('N')[i].relativeToRook.toFixed(3);
  const nC = classic.series.get('N')[i].relativeToRook.toFixed(3);
  const b = adapt.series.get('B')[i].relativeToRook.toFixed(3);
  const nr = adapt.series.get('NR')[i].relativeToRook.toFixed(3);
  const a = adapt.series.get('A')[i].relativeToRook.toFixed(3);
  const c = adapt.series.get('C')[i].relativeToRook.toFixed(3);
  const q = adapt.series.get('Q')[i].relativeToRook.toFixed(3);
  console.log(` ${String(N).padStart(2)} |   ${nA}   |    ${nC}    | ${b} | ${nr} | ${a} | ${c} | ${q}`);
}

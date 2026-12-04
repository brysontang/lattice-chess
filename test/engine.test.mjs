import test from 'node:test';
import assert from 'node:assert/strict';

import { ChessGame } from '../src/engine/board.js';
import { auditBoardBalance, evaluatePieceValue, computeScalingSweep } from '../src/analysis/balance.js';
import { AdaptiveAI } from '../src/engine/ai.js';
import { renderPieceSVG } from '../src/ui/icons.js';
import { renderScalingChartSVG, renderPawnDefenseStrip, renderGeometryBoardHTML } from '../src/ui/charts.js';
import { check as checkRaceGadgets, checkFamily as checkRaceFamily, crossCheckFast, useEngine } from '../scripts/gadgets/race.mjs';
import { check as checkQbfEncoding } from '../scripts/gadgets/qbf-g3.mjs';
import { check as checkSwitch } from '../scripts/gadgets/switch.mjs';
import { checkSize as checkSnakeSize, checkSearch as checkSnakeSearch, startRows as snakeStartRows }
  from '../scripts/gadgets/snake.mjs';
import { check as checkWalk } from '../scripts/gadgets/walk.mjs';
import { check as checkController, checkController as checkMergedController, checkControllerGlobal, checkControllerParted, checkControllerCFile, checkControllerV, checkConstant, CONSTANT_ROWS, CONTROLLER_CFILE_ROWS, CONTROLLER_CFILE_LEG, CONTROLLER_PARTED_LAYOUT, CONTROLLER_ROWS, mirror, legal }
  from '../scripts/gadgets/controller.mjs';
import { check as checkClockBoard } from '../scripts/gadgets/clock.mjs';
import { clockRouteBoard, checkClockRoutes, controllerWindow } from '../scripts/gadgets/clockroute.mjs';
import { buildClockMate, buildWhiteClockMate, checkClockMate } from '../scripts/gadgets/clockmate.mjs';
import { reach, blocking, cOnEntry, chaseEntry } from '../scripts/gadgets/backlash.mjs';
import { attackWins, checkTermRace, cases as termRaceCases } from '../scripts/gadgets/termrace.mjs';
import { raceGame, qbfValue, smallQBFs } from '../scripts/gadgets/gamerace.mjs';
import { check as checkSegments } from '../scripts/gadgets/segment.mjs';
import { check as checkCrossings, checkCrossing, buildBoundary, switchDistances, CROSSINGS, buildGrid, checkGrid, checkCorridors, stepsAcross } from '../scripts/gadgets/crossing.mjs';
import { ALTAR, checkAltar } from '../scripts/gadgets/altar.mjs';
import { MATE, MATE2, checkMate } from '../scripts/gadgets/mate.mjs';
import { buildCdg, checkCdg, CDG_SMALL, CDG_LARGE } from '../scripts/gadgets/cdg.mjs';
import { check as checkDelays, stretch, checkDelay, DELAY_DOWN } from '../scripts/gadgets/delay.mjs';
import { compose as composeAttack, checkAttack } from '../scripts/gadgets/attack.mjs';
import { check as checkFileClause } from '../scripts/gadgets/fileclause.mjs';
import { buildEntry, checkEntry, V_ENTRY, CONSTANT_ENTRY, ISLAND_GATE } from '../scripts/gadgets/entry.mjs';
import { buildInstance, frames, checkStatic, checkWindows, fiftyRoom, TINY, QBF, specOf, attackOf, copyQBF } from '../scripts/gadgets/instance.mjs';
import { readFileSync } from 'node:fs';
import { FIGURES } from '../scripts/figures.mjs';

test('8x8 Exact FIDE Standard Chess Perft (Starting Position, depth 1..4)', () => {
  const game = new ChessGame(8);
  assert.deepEqual(game.config.backRank, ['R', 'N', 'B', 'Q', 'K', 'B', 'N', 'R']);
  assert.equal(game.config.rules.pawnInitialPush, 2);
  assert.equal(game.config.rules.castleDistance, 2);
  assert.deepEqual(game.config.promotionChoices, ['Q', 'R', 'B', 'N']);

  assert.equal(game.perft(1), 20);
  assert.equal(game.perft(2), 400);
  assert.equal(game.perft(3), 8902);
  assert.equal(game.perft(4), 197281);
});

test('8x8 Exact FIDE Perft: Kiwipete (complex castling, en passant, promotions, pins)', () => {
  const game = new ChessGame(8);
  game.loadFEN('r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1');
  assert.equal(game.perft(1), 48);
  assert.equal(game.perft(2), 2039);
  assert.equal(game.perft(3), 97862);
});

test('8x8 Exact FIDE Perft: Position 3 (horizontal en-passant pin & endgame)', () => {
  const game = new ChessGame(8);
  game.loadFEN('8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1');
  assert.equal(game.perft(1), 14);
  assert.equal(game.perft(2), 191);
  assert.equal(game.perft(3), 2812);
  assert.equal(game.perft(4), 43238);
});

test('8x8 Exact FIDE Perft: Position 4 (promotions & castling rights removal)', () => {
  const game = new ChessGame(8);
  game.loadFEN('r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq - 0 1');
  assert.equal(game.perft(1), 6);
  assert.equal(game.perft(2), 264);
  assert.equal(game.perft(3), 9467);
});

test('All Balance Invariants Hold Across EVERY Board Size N = 5..32 (Adaptive & Classic)', () => {
  for (const adaptiveScaling of [true, false]) {
    for (let N = 5; N <= 32; N++) {
      const audit = auditBoardBalance(N, { adaptiveScaling });
      assert.equal(
        audit.invariants.zeroMove0Threats,
        true,
        `N=${N} (adaptive=${adaptiveScaling}) had Move-0 threats: ${JSON.stringify(audit.invariants.move0Threats)}`
      );
      assert.equal(
        audit.invariants.allPawnsDefended,
        true,
        `N=${N} (adaptive=${adaptiveScaling}) had undefended pawns: ${JSON.stringify(audit.invariants.undefendedPawns)} on ${audit.backRank.join(' ')}`
      );
      assert.equal(
        audit.invariants.strictColorParity,
        true,
        `N=${N} (adaptive=${adaptiveScaling}) failed strict color parity: ${JSON.stringify(audit.invariants.colorParityDetails)}`
      );
      assert.equal(audit.invariants.initialChecks, false, `N=${N} started in check`);
      assert.ok(audit.armyStats.openingLegalMoves >= N, `N=${N} should have plentiful opening legal moves`);
    }
  }
});

test('Multi-square Pawn Push & Generalized En Passant on 12x12', () => {
  const game = new ChessGame(12);
  assert.equal(game.config.rules.pawnInitialPush, 4); // (12 - 4) / 2 = 4

  // Place a Black pawn on file 5, rank 4 (adjacent to White file 4 push from rank 1 -> rank 5)
  const N = 12;
  game.squares[4 * N + 5] = game.getPieceObj('b', 'P');
  game.hash = game._computeHash();

  // White pushes pawn at (4, 1) four squares to (4, 5)
  const whiteMoves = game.generateLegalMoves(1 * N + 4);
  const quadPush = whiteMoves.find(m => m.to === 5 * N + 4);
  assert.ok(quadPush, 'White pawn should be able to push 4 squares on 12x12');
  assert.deepEqual(quadPush.epTrail.targetRanks, [2, 3, 4]);

  game.playMove(quadPush);

  // Black pawn at (5, 4) should be able to capture en passant onto (4, 3)!
  const blackMoves = game.generateLegalMoves(4 * N + 5);
  const epCap = blackMoves.find(m => m.isEnPassant && m.to === 3 * N + 4);
  assert.ok(epCap, 'Black pawn should capture en passant onto skipped rank 3');
  assert.equal(epCap.epCapturedIdx, 5 * N + 4);

  const hashBefore = game.hash;
  game.playMove(epCap);
  assert.equal(game.squares[5 * N + 4], null, 'White pawn captured en passant must be removed');
  assert.equal(game.squares[3 * N + 4].code, 'P');
  assert.equal(game.squares[3 * N + 4].color, 'b');

  // Verify exact undo restoration
  game.undoMove();
  assert.equal(game.hash, hashBefore, 'Zobrist hash must match exactly after undo');
  assert.equal(game.squares[5 * N + 4].color, 'w');
  assert.equal(game.squares[3 * N + 4], null);
});

test('Generalized Castling works symmetrically on 10x10 and 16x16', () => {
  for (const N of [10, 16]) {
    const game = new ChessGame(N);
    const kf = game.config.kingFile;
    const d = game.config.rules.castleDistance;

    // Clear all pieces between King and both corner Rooks on White rank 0
    for (let x = 1; x < N - 1; x++) {
      if (x !== kf) game.squares[x] = null;
    }
    game.hash = game._computeHash();

    const kingMoves = game.generateLegalMoves(kf);
    const castleRight = kingMoves.find(m => m.isCastle === 'right');
    const castleLeft = kingMoves.find(m => m.isCastle === 'left');
    assert.ok(castleRight, `N=${N} should allow kingside castling`);
    assert.ok(castleLeft, `N=${N} should allow queenside castling`);
    assert.equal(castleRight.to, kf + d);
    assert.equal(castleRight.rookTo, kf + d - 1);
    assert.equal(castleLeft.to, kf - d);
    assert.equal(castleLeft.rookTo, kf - d + 1);

    // Execute and verify undo
    const h0 = game.hash;
    game.playMove(castleRight);
    assert.equal(game.squares[kf + d].code, 'K');
    assert.equal(game.squares[kf + d - 1].code, 'R');
    assert.equal(game.castling.w.right, false);
    assert.equal(game.castling.w.left, false);
    game.undoMove();
    assert.equal(game.hash, h0);
    assert.equal(game.squares[kf].code, 'K');
    assert.equal(game.squares[N - 1].code, 'R');
  }
});

test('Scale-Invariant Knight/Rook Ratio under Adaptive Scaling vs Decay under Classic', () => {
  const n8 = evaluatePieceValue('N', 8, { adaptiveScaling: true }).value;
  const r8 = evaluatePieceValue('R', 8, { adaptiveScaling: true }).value;
  const ratio8 = n8 / r8;

  const n16Adapt = evaluatePieceValue('N', 16, { adaptiveScaling: true }).value;
  const r16 = evaluatePieceValue('R', 16, { adaptiveScaling: true }).value;
  const ratio16Adapt = n16Adapt / r16;

  const n16Classic = evaluatePieceValue('N', 16, { adaptiveScaling: false }).value;
  const ratio16Classic = n16Classic / r16;

  // Adaptive scaling keeps Knight/Rook ratio much closer to 8x8 than unscaled Knight
  assert.ok(
    Math.abs(ratio16Adapt - ratio8) < Math.abs(ratio16Classic - ratio8),
    `Adaptive ratio (${ratio16Adapt.toFixed(3)}) should preserve 8x8 ratio (${ratio8.toFixed(3)}) far better than classic (${ratio16Classic.toFixed(3)})`
  );
});

test('Adaptive AI produces legal moves cleanly on 5x5, 8x8, 10x10, 13x13, and 16x16', () => {
  for (const N of [5, 8, 10, 13, 16]) {
    const game = new ChessGame(N);
    const ai = new AdaptiveAI(game.config);
    const res = ai.chooseMove(game, 'casual');
    assert.ok(res && res.move, `AI should return a valid move for N=${N}`);
    const san = game.playMove(res.move);
    assert.ok(san.length >= 2, `SAN should be non-empty for N=${N}`);
  }
});

test('Procedural SVG piece icons and Balance/Atlas charts render valid markup across N=5..32', () => {
  const adapt = computeScalingSweep([5, 8, 12, 16, 24], true);
  const classic = computeScalingSweep([5, 8, 12, 16, 24], false);
  for (const metric of ['relativeToRook', 'value', 'meanTransit']) {
    const svg = renderScalingChartSVG(adapt, classic, metric, 16);
    assert.ok(svg.includes('<svg') && svg.includes('</svg>'), `Scaling chart SVG invalid for ${metric}`);
  }

  for (const N of [5, 8, 9, 12, 16, 24, 32]) {
    const audit = auditBoardBalance(N, { adaptiveScaling: true });
    const strip = renderPawnDefenseStrip(audit);
    assert.ok(strip.includes('pawn-def-strip'));

    const game = new ChessGame(N, { adaptiveScaling: true });
    for (const [code, def] of game.config.pieceCatalog.entries()) {
      for (const color of ['w', 'b']) {
        const icon = renderPieceSVG(code, color, def);
        assert.ok(icon.startsWith('<svg') && icon.endsWith('</svg>'), `Invalid icon for ${color}:${code} at N=${N}`);
      }
      const vecHtml = renderGeometryBoardHTML(def, N, 3, 3, 'vectors');
      const heatHtml = renderGeometryBoardHTML(def, N, 3, 3, 'heatmap');
      assert.ok(vecHtml.includes('geo-board') && heatHtml.includes('geo-board'));
    }
  }
});

test('Fifty-move rule is on by default and can be disabled (complexity variants)', () => {
  const withRule = new ChessGame(8);
  assert.equal(withRule.config.rules.fiftyMoveRule, true);
  withRule.loadFEN('4k3/8/8/8/8/8/8/R3K3 w - - 100 80');
  const s1 = withRule.getStatus();
  assert.equal(s1.over, true);
  assert.equal(s1.outcome, 'draw');

  const noRule = new ChessGame(8, { fiftyMoveRule: false });
  assert.equal(noRule.config.rules.fiftyMoveRule, false);
  noRule.loadFEN('4k3/8/8/8/8/8/8/R3K3 w - - 100 80');
  assert.equal(noRule.getStatus().over, false);
  assert.equal(noRule.clone().config.rules.fiftyMoveRule, false);
});

test('Lean material model matches the engine: Φ drops exactly when the half-move clock resets', () => {
  // Φ = Σ_pawns (distance to promotion + 2) + #officers, as in lean/Complexity.lean §2.
  const phi = (game) => {
    const N = game.N;
    let total = 0;
    for (let idx = 0; idx < N * N; idx++) {
      const p = game.squares[idx];
      if (!p) continue;
      if (p.code === 'P') {
        const y = Math.floor(idx / N);
        total += (p.color === 'w' ? N - 1 - y : y) + 2;
      } else {
        total += 1;
      }
    }
    return total;
  };
  let seed = 12345;
  const rand = (n) => {
    seed = (seed * 1103515245 + 12345) % 2147483648;
    return seed % n;
  };
  let plies = 0;
  let resets = 0;
  for (const N of [5, 8, 9, 12]) {
    for (let g = 0; g < 6; g++) {
      const game = new ChessGame(N);
      const bound = (N * N * (N + 1) + 1) * 2 * game.config.rules.fiftyMoveLimit;
      for (let ply = 0; ply < 400; ply++) {
        if (game.getStatus().over) break;
        const legal = game.generateLegalMoves();
        const before = phi(game);
        game.playMove(legal[rand(legal.length)]);
        const after = phi(game);
        if (game.halfmoveClock === 0) {
          assert.ok(after < before, `N=${N}: clock reset but Φ did not drop (${before} -> ${after})`);
          resets++;
        } else {
          assert.equal(after, before, `N=${N}: reversible ply changed Φ`);
        }
        assert.ok(after <= N * N * (N + 1), `N=${N}: Φ exceeds N²(N+1)`);
        assert.ok(game.history.length <= bound);
        plies++;
      }
    }
  }
  assert.ok(plies > 1000 && resets > 100, `too few plies sampled (${plies}, ${resets} resets)`);
});

test('Hardness gadgets: every queen-race board still behaves as lean/LatticeChess/Gadgets.lean proves', () => {
  assert.equal(checkRaceGadgets({ quiet: true }), true);
});

test('Hardness gadgets: the race formula of lean/LatticeChess/RaceFamily.lean draws buildRace at every size, and larger races play out as proved', () => {
  assert.equal(checkRaceFamily({ quiet: true }), true);
});

test('Theorem D, step 1: the QBF -> G3 encoding is correct and every play is short', () => {
  const r = checkQbfEncoding(5000);
  assert.equal(r.ok, true);
  assert.ok(r.trues > 500 && r.trues < 4500, `unbalanced sample (${r.trues} true of 5000)`);
});

test('Hardness gadgets: the one-way switch still behaves as lean/LatticeChess/Switch.lean proves', () => {
  assert.equal(checkSwitch({ quiet: true }), true);
});

test('Long forced wins: the knight snake of lean/LatticeChess/KnightSnake.lean moves and mates as proved', () => {
  // every cell of either route: exactly the knight's step on, its step back and the reservoir
  // push are legal, and the knight on the last cell mates
  for (const H of [8, 9, 14, 15]) assert.equal(checkSnakeSize(H, { quiet: true }), true, `H=${H}`);
  // small races played out by search
  assert.equal(checkSnakeSearch({ quiet: true }), true);
  // the 28x28 starting board in KnightSnake.lean (`snakePos_14`) is the one drawn here
  const lean = readFileSync(new URL('../lean/LatticeChess/KnightSnake.lean', import.meta.url), 'utf8');
  const block = lean.slice(lean.indexOf('def snake14Rows'), lean.indexOf(']', lean.indexOf('def snake14Rows')));
  const rows = [...block.matchAll(/"([^"]*)"/g)].map(m => m[1]);
  assert.deepEqual(rows, snakeStartRows(14));
});

test('PSPACE plan: the check walk is a forced mate with exactly one legal move at every ply', () => {
  // a black king driven up a diagonal by checking pawn pushes (docs/PSPACE-PLAN.md)
  assert.equal(checkWalk({ quiet: true }), true);
});

test('PSPACE plan: the chooser\'s exit control has exactly the intended moves in every scenario', () => {
  // flip pawn unset/set x queen at home or on either exit (docs/PSPACE-PLAN.md, "The chooser")
  assert.equal(checkController({ quiet: true }), true);
});

test('PSPACE plan: the merged controller meets every requirement, with room for its channels and clocks', () => {
  // flip pawn + black queen + white queen + shared clock square E (docs/PSPACE-PLAN.md)
  const r = checkMergedController({ quiet: true });
  assert.deepEqual([...r], []);
  // the two known answerable captures (a queen for a pawn), in both states
  assert.deepEqual(r.notes.map(n => n.split(':')[0] + ':' + n.split(':')[1]).sort(), [
    'set, home: C on 9,6', 'set, home: Q on 9,5', 'unset, home: C on 9,6', 'unset, home: Q on 9,5']);
  for (const [k, v] of Object.entries(r.exits)) assert.ok(v.length > 0, `room for ${k}`);
});

test('PSPACE plan: guarded segments (channels and hostile lines) behave exactly, for both colours', () => {
  // straight lines in every pawn-wall direction, lengths 1-5, and turning channels (segment.mjs)
  assert.equal(checkSegments({ quiet: true }), true);
});

test('PSPACE plan: channel crossings (islands and through-crossings) behave exactly', () => {
  // islands (two diagonals; a file and a diagonal), the all-pawn through-crossing of a file and a
  // diagonal on the boundary of White's wall and the checkerboard, and the crossing of two
  // diagonals of opposite colours, at several sizes (crossing.mjs)
  assert.equal(checkCrossings({ quiet: true }), true);
  // the one sidestep beside the crossing is forced: without the timing allowance it is reported
  const c = buildBoundary(20, [9, 11]);
  const { errs } = checkCrossing(c.rows, { ...c, arm: 3, kind: 'through' });
  assert.deepEqual(errs.sort(), ['queen on 8,10: turns onto the other corridor at 9,10', 'queen on 9,10: turns onto the other corridor at 8,10']);
  // timing: changing corridors takes 2 queen moves at an island, 3 at the through-crossing
  assert.deepEqual(switchDistances({ ...c, kind: 'through' }), [3, 3, 3, 3]);
  for (const i of CROSSINGS) assert.deepEqual(switchDistances(i), [2, 2, 2, 2], i.name);
});

test('PSPACE plan: the controller in the global layout, with every channel isolated', () => {
  // the merged controller's scenarios (answerable captures allowed), and for every channel and
  // clock a first stop safe also from the queen released onto the clock square, in the layout's
  // directions (controller.mjs, CONTROLLER_GLOBAL_ROWS)
  const r = checkControllerGlobal({ quiet: true });
  assert.deepEqual([...r], []);
  assert.deepEqual(r.stops.C, ['5,5']);
  assert.deepEqual(r.stops.notV, ['9,10', '10,11', '11,12']);
  assert.deepEqual(r.stops.v, ['11,11', '12,12']);
  assert.ok(r.stops.detour.length > 0);
});

test('PSPACE plan: a controller whose two literal channels part, one up a file and one up its diagonal', () => {
  // in plain wall the two channels cannot run side by side (controller.mjs, CONTROLLER_PARTED_ROWS)
  assert.deepEqual([...checkControllerParted({ quiet: true })], []);
});

test('PSPACE plan: C turns down a file, which a black queen that follows it cannot reach', () => {
  // controller.mjs, CONTROLLER_CFILE_ROWS: the parted controller's scenarios, C's turn a proper stop
  // and its file lost for C, and once C has gone a black queen is lost on the turn
  const errs = checkControllerCFile({ quiet: true });
  assert.deepEqual([...errs], []);
  assert.deepEqual(errs.answerable, ['7,6', '7,5']);
  // backlash.mjs: Q, once set and C has gone, reaches neither the turn nor any square of the file
  const L = CONTROLLER_PARTED_LAYOUT, k = ([x, y]) => `${x},${y}`;
  const r = reach(CONTROLLER_CFILE_ROWS, 'b', k(L.h), { over: { [k(L.c)]: '.', [k(L.p0)]: '.', [k(L.p1)]: 'P' } });
  for (const s of [CONTROLLER_CFILE_LEG.stop, ...CONTROLLER_CFILE_LEG.leg]) assert.ok(!r.has(s), s);
});

test('PSPACE plan: the v channel turns up a file at a corner, which keeps C out', () => {
  // controller.mjs, CONTROLLER_V_ROWS: C's file and the v corner on one board. Everything
  // checkControllerCFile checks, with Q's channels running up both files; the corner a proper stop
  // for Q, from which it can also slide back into C's channel (as from its first stop); and once Q
  // has gone, a white queen on the corner is lost and C gets no further up the leg than (16,16)
  const errs = checkControllerV({ quiet: true });
  assert.deepEqual([...errs], []);
  assert.deepEqual(errs.answerable, ['17,17', '18,18', '7,6', '7,5']);
  assert.deepEqual(errs.back, ['8,8', '9,9', '10,10', '11,11']);
  assert.deepEqual(errs.reached, ['15,15', '16,16']);
});

test('PSPACE plan: the clocks leave E on legs of the checkerboard\'s kind', () => {
  // clock.mjs, CONTROLLER_CLOCK_ROWS: every position of each clock's progress, with the other
  // side's pushes into emptied squares, holds; so do the controller's scenarios with the legs in
  // place of the clocks' first stops (docs/PSPACE-PLAN.md, "Clocks")
  const errs = checkClockBoard({ quiet: true });
  assert.deepEqual([...errs], []);
  assert.deepEqual(errs.positions, { b: 4, w: 8 });
  assert.deepEqual(errs.answerable.b, ['12,7', '13,9', '15,9', '16,11', '17,12', '18,13', '19,14', '21,16']);
  assert.deepEqual(errs.answerable.w, ['14,7', '13,5', '15,5']);
});

test('PSPACE plan: both clocks run from E past a delay line of any length to a corner and up a file', () => {
  // clockroute.mjs: CONTROLLER_CLOCK_ROWS on a larger board, Black's leg on up x - y = 5 through a
  // delay line (its two ends from delay.py, its middle repeated) to a corner and a file, White's the
  // same mirrored. Every position of each clock's progress holds, with all of the other side's
  // pushes (docs/PSPACE-PLAN.md, "Clocks"). Lines of both parities (an entry for each parity of
  // SB), from the shortest, 4 and 5; 9 and 8 run the two clocks equally long
  for (const [nb, nw, pos] of [[8, 8, { b: 24, w: 28 }], [9, 8, { b: 26, w: 28 }], [4, 5, { b: 16, w: 22 }], [5, 12, { b: 18, w: 36 }]]) {
    const board = clockRouteBoard({ nb, nw });
    const res = checkClockRoutes(board);
    assert.deepEqual([...res.b], []);
    assert.deepEqual([...res.w], []);
    assert.deepEqual({ b: res.b.positions, w: res.w.positions }, pos);
    // the controller's scenarios on its own window of the board
    assert.deepEqual([...checkControllerV({ quiet: true, rows: controllerWindow(board), legged: ['blackClock', 'whiteClock'] })], []);
    if (nb !== 8) continue;
    // answerable: the controller's, three squares under each of two pieces where the line starts,
    // two where it ends and the two before the corner (in the controller's coordinates)
    const down = (s) => { const [x, y] = s.split(',').map(Number); return `${x},${y - board.B}`; };
    assert.deepEqual(res.b.answerable.map(down), ['12,7', '13,9', '15,9', '16,11', '17,12', '18,13', '19,14', '21,16', '28,20', '28,21', '28,22', '30,23', '30,21', '30,22', '34,28', '36,30', '41,36', '42,37']);
    assert.deepEqual(res.w.answerable.map(down), ['14,7', '13,5', '15,5', '28,-7', '28,-6', '28,-5', '30,-8', '30,-7', '30,-6', '34,-13', '36,-15', '41,-21', '42,-22']);
  }
});

test('PSPACE plan: each clock runs from E through its delay line and across its region to mate, both on their 9th move', () => {
  // clockmate.mjs: Black's clock with 5 delay pieces to its corner (43,38) and up the file x = 43,
  // across the region on top (both literal routes, the staircase layout) to the coup de grace and
  // White's king; White's with 4 to its corner and down x = 43, across White's region (Black's kind
  // turned half round, the colours swapped) to Black's king. Each file crosses the literal diagonals
  // strictly and the coup de grace at its junction; on Black's board the other files cross the coup
  // de grace strictly (docs/PSPACE-PLAN.md, "Clocks"). White's queen takes two pieces before its leg
  // turns, so with one delay piece fewer both mate on the same move
  const black = buildClockMate({ nb: 5 }), white = buildWhiteClockMate({ nw: 4 });
  assert.deepEqual([black.N, white.N], [146, 130]);
  const eb = checkClockMate(black), ew = checkClockMate(white);
  assert.deepEqual([...eb], []);
  assert.deepEqual([...ew], []);
  assert.deepEqual([eb.moves, ew.moves], [9, 9]);
  assert.deepEqual([eb.positions, ew.positions], [18, 20]);
  // each file's stops in its region: two before each strict crossing, three before the junction, and the junction
  assert.deepEqual(eb.stops, ['43,92', '43,94', '43,113', '43,115', '43,134', '43,136', '43,138', '43,139']);
  assert.deepEqual(ew.stops, ['43,53', '43,51', '43,32', '43,30', '43,11', '43,9', '43,7', '43,6']);
  assert.deepEqual([black.Z, black.J, black.K, ...black.strict], ['43,38', '43,139', '47,143', '43,118', '43,97']);
  assert.deepEqual([white.Z, white.J, white.K, ...white.strict], ['43,77', '43,6', '39,2', '43,27', '43,48']);
  assert.deepEqual(black.cdgStrict, ['7,103', '13,109', '19,115', '25,121', '31,127', '37,133']);
  // answerable (in the controller's coordinates): the controller's, the line's ends and the two before each corner
  const down = (s) => { const [x, y] = s.split(',').map(Number); return `${x},${y - white.B}`; };
  assert.deepEqual(eb.answerable, ['12,7', '13,9', '15,9', '16,11', '17,12', '18,13', '19,14', '21,16', '29,21', '29,22', '29,23', '31,24', '31,22', '31,23', '32,26', '34,28', '41,36', '42,37']);
  assert.deepEqual(ew.answerable.map(down), ['14,7', '13,5', '15,5', '28,-7', '28,-6', '28,-5', '30,-9', '30,-8', '30,-7', '30,-6', '32,-11', '41,-21', '42,-22']);
});

test('PSPACE plan: blocking — a queen on its exit shuts the other in, and one that stepped out first keeps it off', () => {
  // backlash.mjs, blocking(), on CONTROLLER_V_ROWS once set (docs/PSPACE-PLAN.md, "Blocking")
  const { shut, kept } = blocking();
  assert.deepEqual(shut['C on p0'], ['12,9', '13,8']);
  assert.deepEqual(shut['Q on eT'], ['11,9', '13,8']);
  // the shared diagonal from C's turn to the corner, the v file above it and C's file below the turn
  const route = new Set([...Array.from({ length: 13 }, (_, i) => `${7 + i},${7 + i}`), ...Array.from({ length: 8 }, (_, i) => `19,${20 + i}`), ...Array.from({ length: 5 }, (_, i) => `7,${6 - i}`)]);
  for (const [k, v] of Object.entries(kept)) assert.deepEqual(v.filter(s => route.has(s)), [], k);
  assert.deepEqual(kept['Q on eT'].sort(), ['11,10', '11,9', '13,7', '13,8']);
  assert.deepEqual(kept['C on p0'].sort(), ['12,8', '12,9', '13,8']);
});

test('PSPACE plan: the race of one attack — true terms win, false and three-set terms lose, set-state queens go first', () => {
  // termrace.mjs: blocking, clocks, flips and the detour, searched exhaustively (docs/PSPACE-PLAN.md, "Blocking")
  assert.deepEqual([...checkTermRace([2, 3, 4])], []);
  // clock queens that wait, back along their legs or into a controller's gap, change nothing
  assert.deepEqual([...checkTermRace([2, 3], { waits: [2, 2] })], []);
  const byName = Object.fromEntries(termRaceCases().map(([n, lits]) => [n, lits]));
  // with two set-state literals, opening with the unset one loses; either set one wins
  const lits = byName['W-LOSE z ∧ ¬a0 ∧ d0'];
  assert.deepEqual([0, 1, 2].map(i => attackWins({ t: 3, lits, first: `launch ${i}` }).win), [true, false, true]);
  // the margin is one move: a clock one move shorter beats the true term
  assert.equal(attackWins({ t: 3, lits, clock: 3 * 3 + 2 }).win, false);
  // on our board the attack ends in 5 moves, not 3 (the altar's exit turns into a file:
  // clausemate.mjs), and clocks of kt + 5 moves give the same outcomes
  assert.deepEqual([...checkTermRace([2, 3, 4], { c: 5 })], []);
  assert.equal(attackWins({ t: 4, c: 5, lits, clock: 3 * 4 + 4 }).win, false);
  // terms of four literals, for clauses of three, padded with unset constants: the same outcomes,
  // and a clause with two of Black's literals still loses to blocking (`node
  // scripts/gadgets/termrace.mjs` also lets the clock queens wait)
  assert.deepEqual([...checkTermRace([2, 3, 4], { k: 4, c: 5 })], []);
});

test('PSPACE plan: the whole game as races — the winner\'s explicit strategy beats every deviation', () => {
  // gamerace.mjs `strategy`, against every move of the other side's (docs/PSPACE-PLAN.md, item 9),
  // and the argument's count at each of the other side's turns (`--audit`)
  const race = (spec, qbf, opts = {}) => {
    const winner = qbfValue(qbf) ? 'w' : 'b', G = raceGame(spec, { t: 2, c: 1, winner, audit: true, ...opts });
    return { G, X: winner === 'w' ? 0 : 1 };
  };
  const beats = (spec, qbf, opts) => {
    const { G, X } = race(spec, qbf, opts), won = G.beats(G.start(), X), { checked, failed } = G.stats().audited;
    return won && checked > 0 && failed === 0;
  };
  assert.ok(beats(TINY, QBF.tiny));
  assert.ok(beats(TINY, QBF.tiny, { t: 4, c: 5 }));
  for (const { name, qbf } of smallQBFs()) assert.ok(beats(specOf(qbf), qbf), name);
  assert.ok(beats(specOf(QBF.two), QBF.two));
  // (without the cut, which test:slow checks, the same take 1 to 1.6 M positions each)
  // in the push phase only a term that holds is attacked: after a₀ c₀ b₁ c₁ White has b₁ ∧ ¬c₀ ∧ ¬d₀
  // by a detour, one move slower than the clock it would open for Black, and pushes z instead
  const two = race(specOf(QBF.two), QBF.two).G;
  assert.equal(two.strategy(two.start(['a0', 'c0', 'b1', 'c1']))[0], 'set z');
  // the loser's queens may also cross over to another corridor on their clause islands, one move,
  // and then fill any literal of any term, as on the board (`--foreign`): the strategy still wins,
  // and the count, with each literal filled by its own queen or by another across, still holds
  const foreign = { foreign: true };
  assert.ok(beats(TINY, QBF.tiny, foreign));
  for (const { name, qbf } of smallQBFs()) assert.ok(beats(specOf(qbf), qbf, foreign), name);
  assert.ok(beats(specOf(QBF.two), QBF.two, foreign));
});

test('PSPACE plan: the unset constant — a black pawn on p1 keeps the flip pawn from pushing, and Q leaves by eF', () => {
  const errs = checkConstant({ quiet: true });
  assert.deepEqual([...errs], []);
  assert.deepEqual(errs.answerable, []);
  // the base controller's four answerable captures, and C on (10,11), taken by the black pawn
  assert.equal(errs.notes.length, 5);
  assert.ok(errs.notes.some(n => n.includes('C on 10,11')));
  // with the region on top, its channel comes up to its islands in 2 and 3 moves
  const e = checkEntry(buildEntry(CONSTANT_ENTRY));
  assert.deepEqual([...e], []);
  assert.equal(e.info.notV.island, 2);
  assert.equal(e.info.notV.clause, 3);
  // Black's constant K' is the mirror image: the same moves from the other side
  const N = CONSTANT_ROWS.length;
  const flip = (m) => m.replace(/(\d+),(\d+)/g, (_, x, y) => `${N - 1 - x},${N - 1 - y}`);
  for (const turn of ['w', 'b']) assert.deepEqual(legal(CONSTANT_ROWS, turn).map(flip).sort(), legal(mirror(CONSTANT_ROWS), turn === 'w' ? 'b' : 'w').sort());
});

test('PSPACE plan: with the region on top, both channels come up their files to their islands in 2 moves', () => {
  // entry.mjs, V_ENTRY: the not-v file x = 13 and the v file x = 19 both run up into the region
  const errs = checkEntry(buildEntry(V_ENTRY));
  assert.deepEqual([...errs], []);
  for (const n of ['notV', 'v']) {
    assert.equal(errs.info[n].island, 2, n);
    assert.equal(errs.info[n].clause, 3, n);
  }
});

test('PSPACE plan: with the crossing region on top, the not-v channel comes up its file to its island in 2 moves', () => {
  // the controller's scenarios hold with the region in place, every square of the route is lost
  // or a proper stop, and the island and the clause island are stops 2 and 3 moves from eF
  const errs = checkEntry(buildEntry());
  assert.deepEqual([...errs], []);
  assert.equal(errs.info.notV.island, 2);
  assert.equal(errs.info.notV.clause, 3);
});

test('PSPACE plan: the staircase layout — the not-v file ends at a gated island, and C following Q stops below it', () => {
  // entry.mjs, buildEntry with `stair`: the diagonal starts at its island, White's wall below and to
  // its left, and ISLAND_GATE around the island (z3, grid_patch.py --gate --answerable)
  const E = buildEntry(undefined, { stair: true });
  const errs = checkEntry(E);
  assert.deepEqual([...errs], []);
  assert.equal(errs.info.notV.island, 2);
  assert.equal(errs.info.notV.clause, 3);
  assert.ok(errs.info.notV.stops.includes(E.isl.notV));
  // the gate: a black pawn above and to the left of the island takes a white queen there
  assert.ok(ISLAND_GATE.some(([dx, dy, c]) => dx === -1 && dy === 1 && c === 'p'));
  // backlash.mjs: once Q has gone, C comes up the not-v file no further than (13,49), unset or set;
  // it reaches neither island and can take nothing without being taken back at once
  for (const v of Object.values(cOnEntry(E))) {
    assert.equal(v.region, 24);
    assert.equal(v.highest, '13,49');
    assert.equal(v.isl.notV.island, null);
    assert.equal(v.isl.notV.clause, null);
    assert.deepEqual(v.safeCaptures, []);
  }
});

test('PSPACE plan: the races — the other queen of a controller never catches a queen on its route', () => {
  // backlash.mjs, chaseEntry on the staircase layouts: Q by eF (White may push the flip pawn at any
  // time), Q by eT and C by p0 (each waiting on its exit first), and the constant's Q by eF
  const runs = [[V_ENTRY, { cFile: CONTROLLER_CFILE_LEG }, ['notV', 'v', 'C']], [CONSTANT_ENTRY, {}, ['notV']]];
  for (const [ctrl, opts, names] of runs) {
    const r = chaseEntry(buildEntry(ctrl, { stair: true }), opts);
    assert.deepEqual(Object.keys(r), names);
    for (const n of names) assert.deepEqual([...r[n]], [], n);
  }
  // without the staircase and its gates, C follows Q up her file into the region and sees where
  // she waits on the clause file
  const open = chaseEntry(buildEntry(V_ENTRY));
  assert.ok(open.notV.some(e => e.includes('sees')));
});

test('PSPACE plan: a crossing region of files and diagonals, with islands as local patches', () => {
  // two islands on one file, islands on neighbouring files of a diagonal, through-crossings between
  const g = buildGrid({ N: 47, files: [5, 11, 17, 23, 29, 35, 41], diags: [30, 9], yb: 3, islands: [[11, 20], [17, 26], [23, 32], [5, 35]] });
  const kinds = Object.fromEntries(g.crossings.map(c => [c.X.join(','), c.kind]));
  assert.deepEqual(kinds, { '5,35': 'island', '5,14': 'through', '11,41': 'through', '11,20': 'island', '17,26': 'island', '23,32': 'island', '29,38': 'through', '35,44': 'through' });
  // every crossing away from the top edge (the board edges are not part of the design)
  assert.deepEqual(checkGrid(g, { at: g.crossings.filter(c => c.X[1] <= 41).map(c => c.X), arm: 3 }), []);
  // the same ending in White's wall, with the files coming up from below through it
  const w = buildGrid({ N: 59, files: [5, 11, 17, 23, 29, 35, 41, 47, 53], diags: [42, 21], yb: 3, islands: [[11, 32], [17, 38]], bottom: 8 });
  assert.deepEqual(checkGrid(w, { at: w.crossings.filter(c => c.X[1] <= 50).map(c => c.X), arm: 3 }), []);
  const low = w.corridors.filter(s => Number(s.split(',')[1]) <= 22);
  assert.deepEqual(checkCorridors(w.rows, w.corridors, { answerable: true, only: low }).errs, []);
});

test('PSPACE plan: a clock file crosses literal diagonals strictly, so no queen steps across', () => {
  // at a plain through-crossing a queen steps across between X+(-1,-1) and X+(0,-1), a move late:
  // harmless onto a clause file, but a literal queen on a clock file would ride it to mate past its
  // altar. The strict patch (z3, grid_patch.py --strict) makes X+(0,-1) answerable (docs/PSPACE-PLAN.md, "Clocks")
  const plain = buildGrid({ N: 47, files: [5, 11, 17, 23, 29, 35, 41], diags: [30, 9], yb: 3 });
  assert.deepEqual(stepsAcross(plain.rows, plain.corridors, [29, 38]), [['28,37', '29,37'], ['29,37', '28,37']]);
  // a clock's file x = 5 crossing both diagonals strictly, another strict crossing beside islands
  const w = buildGrid({ N: 59, files: [5, 11, 17, 23, 29, 35, 41, 47, 53], diags: [42, 21], yb: 3, islands: [[11, 32], [17, 38]], strict: [[5, 47], [5, 26], [29, 50]], bottom: 8 });
  assert.deepEqual(w.crossings.filter(c => c.kind === 'strict').map(c => c.X.join(',')), ['5,47', '5,26', '29,50']);
  assert.deepEqual(checkGrid(w, { at: w.crossings.filter(c => c.X[1] <= 50).map(c => c.X), arm: 3 }), []);
  // the whole clock file, from where it comes up through White's wall to the upper diagonal: lost
  // or a stop (the checkerboard's, below each diagonal)
  const file = w.corridors.filter(s => s.startsWith('5,') && Number(s.split(',')[1]) <= 50);
  const r = checkCorridors(w.rows, w.corridors, { answerable: true, only: file });
  assert.deepEqual(r.errs, []);
  assert.deepEqual(r.stops, ['5,21', '5,23', '5,42', '5,44']);
});

test('PSPACE plan: an altar with one rook lets two queens through in 4 moves and holds one off for ever', () => {
  assert.deepEqual(checkAltar(ALTAR), []);
});

test('PSPACE plan: the coup de grace: a queen that reaches the junction of the last channel mates', () => {
  assert.deepEqual(checkMate(MATE), []);
  // one channel, two junctions: two clauses' exits side by side
  assert.deepEqual(checkMate(MATE2), []);
});

test('PSPACE plan: the coup de grace as a crossing region: a queen that stops on any junction of its diagonal mates', () => {
  // one diagonal ending at White's king, files crossing it at islands, so that clocks can come up files
  for (const spec of [CDG_SMALL, CDG_LARGE]) {
    const C = buildCdg(spec);
    assert.deepEqual(checkCdg(C), []);
    assert.equal(C.junctions.length, spec.junctions.length);
  }
});

test('PSPACE plan: delay lines of every length, by repeating a period of walls, hold a queen back move by move', () => {
  assert.ok(checkDelays({ quiet: true, upTo: 7 }));
  assert.deepEqual(checkDelay(stretch(DELAY_DOWN, 12)), []);
});

test('PSPACE plan: a clause attack end to end: altar, delay line and coup de grace mate in exactly 8 moves with two queens, never with one', () => {
  assert.deepEqual(checkAttack(composeAttack({ k: 3 }), 8), []);
});

test('PSPACE plan: a clause file leaves the crossing region for an altar: three queens (or four) get through while White has 2 moves elsewhere, two (three) never do', () => {
  assert.ok(checkFileClause({ quiet: true, four: 'fast' }));
});

test('PSPACE plan: mirror() gives the same position from the other side (Black\'s controllers)', () => {
  const N = CONTROLLER_ROWS.length;
  const flip = (m) => m.replace(/(\d+),(\d+)/g, (_, x, y) => `${N - 1 - x},${N - 1 - y}`);
  for (const turn of ['w', 'b']) {
    const a = legal(CONTROLLER_ROWS, turn).map(flip).sort();
    const b = legal(mirror(CONTROLLER_ROWS), turn === 'w' ? 'b' : 'w').sort();
    assert.deepEqual(a, b);
  }
});

test('PSPACE plan: the tiny instance as one position (1422 x 1422): its layout, the fifty-move room, only the controllers move, and every controller window passes its checks as it stands', () => {
  // only fastboard can load this board; `npm run instance` checks the rest in place (clocks,
  // routes, crossings, and each clause with its fight)
  const was = useEngine('fast');
  try {
    const I = buildInstance();
    assert.deepEqual([I.N, I.Y0], [1422, 684]);
    // the winner mates within 3·nc + 2L + k moves, far inside the fifty-move limit of 2·L(N) plies
    assert.deepEqual(fiftyRoom(I), { nc: 7, k: 3, L: 17, moves: 58, plies: 115, limit: 17776 });
    const layout = (S) => [S.routes.map(r => `${r.lit} ${r.x}`).join(', '), S.clocks.map(c => `${c.ctrl} ${c.x}`).join(', '), S.file.join(' '), S.ocdg, S.K, S.clash.length];
    assert.deepEqual(layout(I.B), ['¬a0 13, a0 19, ¬b0 79, b0 85, c0 139, d0 205, z 283, ¬K 409', "a0 49, b0 115, c0 181, d0 247, z 313, K' 379", '421 433 445 457 469 481', 939, '479,1418', 0]);
    assert.deepEqual(layout(I.W), ["¬c0 145, c0 151, ¬d0 211, d0 217, z 271, ¬K' 343", 'a0 49, b0 115, c0 181, d0 247, z 313, K 445', '457 469', 951, '467,1418', 0]);
    const F = frames(I);
    assert.deepEqual([...checkStatic(F)], []);
    assert.deepEqual([...checkWindows(F)], []);
  } finally {
    useEngine(was);
  }
});

test('PSPACE plan: a two-round instance from its formula (2334 x 2334): its layout, only the controllers move, and every controller window passes its checks', () => {
  // ∃x0 ∀y0 ∃x1 ∀y1 (x1 ∨ y0) ∧ (¬x1 ∨ ¬y0) ∧ (x0 ∨ y1); `node scripts/gadgets/instance.mjs
  // --qbf=two --check=all --fight` checks the rest in place and plays its three lines
  const was = useEngine('fast');
  try {
    const I = buildInstance(specOf(QBF.two));
    assert.deepEqual([I.N, I.Y0], [2334, 1134]);
    assert.deepEqual(fiftyRoom(I), { nc: 11, k: 3, L: 17, moves: 70, plies: 139, limit: 29176 });
    const layout = (S) => [S.routes.map(r => `${r.lit} ${r.x}`).join(', '), S.clocks.map(c => `${c.ctrl} ${c.x}`).join(', '), S.file.join(' '), S.ocdg, S.K, S.clash.length];
    assert.deepEqual(layout(I.B), [
      '¬a0 13, a0 19, ¬b0 79, b0 85, c0 139, d0 205, ¬a1 277, a1 283, ¬b1 343, b1 349, c1 403, d1 469, z 547, ¬K 673',
      "a0 49, b0 115, c0 181, d0 247, a1 313, b1 379, c1 445, d1 511, z 577, K' 643",
      '685 697 709 721 733 745 757 769 781 793 805 817', 1515, '815,2330', 0,
    ]);
    assert.deepEqual(layout(I.W), [
      "¬c0 145, c0 151, ¬d0 211, d0 217, a1 271, b1 337, ¬c1 409, c1 415, ¬d1 475, d1 481, z 535, ¬K' 607",
      'a0 49, b0 115, c0 181, d0 247, a1 313, b1 379, c1 445, d1 511, z 577, K 709',
      '721 733 745 757 769 781 793', 1539, '791,2330', 0,
    ]);
    const F = frames(I);
    assert.deepEqual([...checkStatic(F)], []);
    assert.deepEqual([...checkWindows(F)], []);
  } finally {
    useEngine(was);
  }
});

test('PSPACE plan: an instance with a clause of three (2644 x 2644): terms of four literals, clocks of 21 moves, four-queen altars; its layout, only the controllers move, every window passes', () => {
  // ∃x0 ∀y0 ∃x1 ∀y1 (x0 ∨ x1 ∨ y0) ∧ (¬x1 ∨ ¬y0); `node scripts/gadgets/instance.mjs --qbf=four
  // --check=all --fight` checks the rest in place and plays its three lines
  const was = useEngine('fast');
  try {
    const I = buildInstance(specOf(QBF.four));
    assert.deepEqual([I.N, I.Y0, I.B.k, I.W.k], [2644, 1298, 4, 4]);
    assert.deepEqual(fiftyRoom(I), { nc: 13, k: 4, L: 21, moves: 85, plies: 169, limit: 33050 });
    const layout = (S) => [S.routes.map(r => `${r.lit} ${r.x}`).join(', '), S.clocks.map(c => `${c.ctrl} ${c.x}`).join(', '), S.file.join(' '), S.ocdg, S.K, S.clash.length];
    // each clock's corner, and so its file, lies 6 columns further right than for k = 3 (55, not 49)
    assert.deepEqual(layout(I.B), [
      '¬a0 13, a0 19, ¬b0 79, b0 85, c0 139, d0 205, ¬a1 277, a1 283, ¬b1 343, b1 349, c1 403, d1 469, z 547, ¬K 739, ¬K2 805',
      "a0 55, b0 121, c0 187, d0 253, a1 319, b1 385, c1 451, d1 517, z 583, K' 649, K2' 715",
      '817 829 841 853 865 877 889 901 913 925 937', 1706, '935,2641', 0,
    ]);
    assert.deepEqual(layout(I.W), [
      "¬c0 145, c0 151, ¬d0 211, d0 217, a1 271, b1 337, ¬c1 409, c1 415, ¬d1 475, d1 481, z 535, ¬K' 607, ¬K2' 673",
      'a0 55, b0 121, c0 187, d0 253, a1 319, b1 385, c1 451, d1 517, z 583, K 781, K2 847',
      '859 871 883 895 907 919 931', 1712, '929,2641', 0,
    ]);
    const F = frames(I);
    assert.deepEqual([...checkStatic(F)], []);
    assert.deepEqual([...checkWindows(F)], []);
  } finally {
    useEngine(was);
  }
});

test('PSPACE plan: the spec of any QBF from its formula: the tiny one is TINY, and each intended line ends in the attack it was written for', () => {
  assert.deepEqual(specOf(QBF.tiny), TINY);
  const attacks = Object.entries(QBF).flatMap(([q, Q]) => {
    const spec = specOf(Q);
    return Object.entries(Q.lines).map(([name, sets]) => { const { frame, term } = attackOf(spec, sets); return `${q} ${name}: ${frame} ${spec.terms[frame][term].join(' ')}`; });
  });
  assert.deepEqual(attacks, [
    "tiny win: w c0 d0 ¬K'", 'tiny lose: b z ¬a0 d0',
    "two win: w c1 d1 ¬K'", 'two lose: b z ¬b1 c0', 'two early: w c1 ¬c0 ¬d0',
    "four win: w c1 d1 ¬K' ¬K2'", 'four lose: b z ¬a0 ¬a1 d0', 'four both: b a0 b0 ¬K ¬K2',
  ]);
  // a line must stop where its mover loses, set only its mover's variables, and end in a loss
  assert.throws(() => attackOf(TINY, ['a0', 'c0', 'b0', 'd0']), /White loses at once by setting b0/);
  assert.throws(() => attackOf(TINY, ['c0']), /White cannot set c0/);
  assert.throws(() => attackOf(TINY, ['a0', "K'"]), /Black cannot set K'/);
  assert.throws(() => attackOf(TINY, ['a0', 'c0']), /no term holds/);
  // a clause of three makes terms of four literals, the others padded with one or two constants;
  // an altar takes no more than four queens
  const x = (i, pos = true) => ({ y: false, i, pos }), y = (i, pos = true) => ({ y: true, i, pos });
  const four = specOf(QBF.four);
  assert.equal(four.k, 4);
  assert.deepEqual(four.controllers.filter(c => c.constant).map(c => c.name), ["K'", "K2'", 'K', 'K2']);
  assert.deepEqual([four.terms.b[0], four.terms.b[1], four.terms.b.at(-2)], [['a0', 'b0', '¬K', '¬K2'], ['c0', '¬a0', '¬b0', '¬K'], ['z', '¬a0', '¬a1', 'd0']]);
  assert.throws(() => specOf({ n: 3, phi: [[x(0), x(1), x(2), y(0)]] }), /three or four queens/);
  // a clause with two of Black's literals would need three set-state queens; the copy rewrite
  // leaves one: ∃x0 ∀y0 ∃x1 ∀y1 (y0 ∨ ¬y1) becomes, over four rounds, (x1 ∨ ¬x3) with x1 = y0, x3 = y2
  assert.throws(() => specOf({ n: 2, phi: [[y(0), y(1, false)]] }), /three set-state queens/);
  assert.deepEqual(copyQBF({ n: 2, phi: [[y(0), y(1, false)]] }), {
    n: 4,
    phi: [[x(1), x(3, false)], [x(1), y(0, false)], [x(1, false), y(0)], [x(3), y(2, false)], [x(3, false), y(2)]],
  });
  assert.equal(specOf(copyQBF({ n: 2, phi: [[y(0), y(1, false)]] })).controllers.length, 4 * 4 + 3);
});

test('Hardness gadgets: fastboard, the engine for boards too big for the real one, plays exactly as the real engine (random positions, every move compared)', () => {
  const seen = crossCheckFast();
  assert.ok(seen.moves > 1000 && seen.ep >= 10 && seen.promotions >= 50 && seen.mates > 0 && seen.reloads >= 50, JSON.stringify(seen));
});

test('Docs figures are drawn from the current gadget boards (run `npm run figures` after changing a builder)', () => {
  for (const [name, make] of Object.entries(FIGURES)) {
    const onDisk = readFileSync(new URL(`../docs/figures/${name}`, import.meta.url), 'utf8');
    assert.equal(onDisk, make(), `docs/figures/${name} is stale`);
  }
});

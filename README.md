# Lattice Chess $N \times N$

A zero-dependency generalization of chess to arbitrary $N \times N$ boards ($N \ge 5$, both even and odd) that preserves **exact FIDE standard chess at $8 \times 8$**, extends piece movement cleanly through the **$D_4$ integer lattice**, keeps piece power **scale-invariant as $N \to \infty$**, and includes **mechanically verified Lean 4 proofs** of its core geometric and balance theorems.

<p align="center">
  <img src="./assets/16x16-pawn-first-moves.png" alt="16x16 Lattice Chess showing a White pawn's 6 legal first moves from h2 to h8" width="100%" />
</p>

> *Yes, on 16×16 a pawn really can launch 6 squares up the board on move 1 (`h2 → h3…h8`) — the exact geometric generalization of `1. e4` so opposing pawns still meet face-to-face at the midline, leaving a 5-square generalized en passant trail behind it.*

---

## Highlights

- **Exact $8 \times 8$ FIDE Compatibility** — Verified against standard Perft benchmarks (Start position depth 1–4 = `197,281`, Kiwipete depth 1–3 = `97,862`, En-Passant Pin Position 3 depth 1–4 = `43,238`, Promotion Position 4 depth 1–3 = `9,467`).
- **Unified $D_4$ Lattice Piece Grammar** — Every non-pawn piece is generated from primitive coprime vectors $(a,b)$ under $D_4$ symmetry with step cap $k$, cleanly introducing **Archbishop**, **Nightrider**, **Camel**, **Chancellor**, **Zebra**, **Camelrider**, **Zebrarider**, **Giraffe**, and procedural higher coprime pieces for $N \ge 32$.
- **Scale-Invariant Adaptive Leaper Scaling** — Scaling leaper hop caps as $k = \max(1, \lfloor N / (4b) \rfloor)$ keeps Knight/Rook mobility and board transit speed $O(1)$ across all $N$, preventing the $>50\%$ decay of classic unscaled Knights on large boards.
- **Zero Move-0 Opening Snipes & 100% Move-0 Pawn Defense** — Oblique riders ($b \ge 2$) are capped at Chebyshev span $N - 3$ (unrestricted from the center for $N \ge 6$, zero Move-0 threats for all $N \ge 5$), and odd-$N$ rosters use parity-preserving wing pairing to maintain exact Light/Dark color-complex balance.
- **Mechanically Verified Lean 4 Proofs** — 34 sorry-free theorems in [`lean/LatticeChess.lean`](./lean/LatticeChess.lean) (Lean 4 core, zero external dependencies) proving $D_4$ symmetry, color-bound unreachability, odd/even mirror parity, Move-0 safety, central unboundedness, leaper collapse vs. two-sided uniform scale invariance for all $N \ge 8$, pawn midline meeting, and castling bounds.
- **Executable Rules in Lean** — The full rules (move generation, check, castling, generalized en passant, promotion, game status) are ported to Lean in [`lean/LatticeChess/Rules.lean`](./lean/LatticeChess/Rules.lean) and cross-checked against the JS engine: identical perft counts, root moves and game status on all 409 exported positions from $N = 5$ to $40$ (8.2 million perft nodes; `npm run crosscheck`). See [`lean/README.md`](./lean/README.md).
- **Computational Complexity** — Deciding who wins from a position is as hard as in generalized chess, rule for rule. With the scaled fifty-move rule it is PSPACE-complete: every game provably lasts $O(N^4)$ plies (proved in Lean for the ported rules), and the hardness comes from Fraenkel–Lichtenstein's construction on short instances. With `fiftyMoveRule: false` it is EXPTIME-complete, so some positions provably need exponential time, and no efficient procedure can reduce the $(N+1)\times(N+1)$ game to the $N\times N$ one. Forced wins also get longer: on every even-sized board from 28×28 up there are positions whose shortest forced mate takes about $N^2/12$ moves, with or without the fifty-move rule (proved in Lean). The hardness proofs are paper proofs that transfer Fraenkel–Lichtenstein's construction, with some steps machine-checked, among them the queen race gadget at every board size. See [`docs/COMPLEXITY.md`](./docs/COMPLEXITY.md). Building that construction in lattice chess, gadget by gadget (walls found with the z3 solver, every board checked with the engine), is work in progress: [`docs/PSPACE-PLAN.md`](./docs/PSPACE-PLAN.md).
- **Interactive Web App + Adaptive AI + Balance Lab** — Play any $N \times N$ (`5×5` to `28×28+`) against an adaptive alpha-beta AI or in AI-vs-AI watch mode, inspect live SVG movement vectors, explore scaling curves in the **Balance Lab**, and visualize $D_4$ rays & BFS transit heatmaps in the **Piece Atlas**.

---

## Quick Start

```bash
# Launch the interactive web app (http://127.0.0.1:4821)
npm start

# Run FIDE 8x8 Perft + N=5..32 invariant tests + UI smoke tests (+ the faster hardness gadget checks)
npm test

# Run the hardness gadget checks on large composed boards (slow; npm run test:all runs both)
npm run test:slow

# The gadget checks on fastboard, a stand-in engine for boards too big for the real one ('fast'),
# or on both engines at once, failing wherever they differ ('check'); the default is 'real'
LATTICE_ENGINE=fast npm test
LATTICE_ENGINE=check npm run test:all

# Build the tiny PSPACE instance (1422 x 1422), check every gadget in place, and play both intended lines to mate, on fastboard
npm run instance

# The same for a larger QBF: two rounds (2334 x 2334), or a clause of three literals (--qbf=four, 2644 x 2644)
node scripts/gadgets/instance.mjs --qbf=two --check=all --fight

# The whole game as races, for every QBF with one variable a side: its winner beats every deviation
node --max-old-space-size=9000 scripts/gadgets/gamerace.mjs --all

# The winner's explicit strategy against every deviation: the tiny instance, the small QBFs, random ones
# (--audit also checks the count of moves behind it at each of the other side's turns)
node scripts/gadgets/gamerace.mjs --strategy --audit
node scripts/gadgets/gamerace.mjs --all --strategy
node --max-old-space-size=4000 scripts/gadgets/gamerace.mjs --random=100 --strategy --audit

# Print 8x8 calibration, N=5..24 rosters, and scale-invariance ratios
npm run analyze

# Verify all Lean 4 formal proofs (requires Lean 4 via elan; the toolchain is pinned)
npm run prove

# Cross-check the Lean rules against the JS engine (perft + game status)
npm run crosscheck

# Cross-check the race game and the winner's strategy in Lean against gamerace.mjs
npm run racecheck

# Cross-check the board of a QBF in Lean against instance.mjs, square by square
npm run boardcheck
```

---

## Project Structure

```text
├── DESIGN.md                 # Full mathematical specification & scaling proofs
├── docs/
│   ├── COMPLEXITY.md         # PSPACE / EXPTIME analysis of deciding the winner
│   ├── PSPACE-PLAN.md        # Building the PSPACE-hardness construction, gadget by gadget
│   └── figures/              # Gadget diagrams, drawn by scripts/figures.mjs
├── lean/                     # Lake project (see lean/README.md)
│   ├── LatticeChess.lean     # Geometry & balance proofs (34 theorems, 0 sorry)
│   ├── LatticeChess/
│   │   ├── Complexity.lean   # Potential–clock lemma & repetition lemmas
│   │   ├── Rules.lean        # The rules as executable Lean functions
│   │   ├── GameLength.lean   # O(N⁴) game-length bound for those rules
│   │   ├── Moves.lean        # General facts about moves, attacks and check
│   │   ├── G3.lean           # QBF -> short G3 game, proved (PSPACE-hardness, step 1)
│   │   ├── G3Pairs.lean      # The same game without the moves that set a variable both ways
│   │   ├── G3Neg.lean        # The same game with White's falsifiers negative: two set variables a term
│   │   ├── G3Copy.lean       # Copying each universal: at most one of Black's literals a clause
│   │   ├── ForcedWins.lean   # Forced wins with and without the fifty-move rule
│   │   ├── Gadgets.lean      # Kernel-checked hardness gadgets: queen races
│   │   ├── Switch.lean       # Kernel-checked one-way switch
│   │   ├── SwitchForever.lean # The switch stays shut forever, on every board size
│   │   ├── Frame.lean        # Padding: gadgets work inside any bigger board
│   │   ├── Walls.lean        # Stuck pieces and walls, for every board size
│   │   ├── RaceFamily.lean   # The queen race, proved for every length and board size
│   │   └── KnightSnake.lean  # Forced wins of quadratic length, with the fifty-move rule too
│   └── Crosscheck.lean       # Lean-vs-JS differential test executable
├── src/
│   ├── engine/
│   │   ├── geometry.js       # D4 symmetry orbits, adaptive hop scaling, piece definitions
│   │   ├── setup.js          # Algorithmic NxN roster generator & color-parity / pawn-defense solver
│   │   ├── board.js          # NxN rules engine (make/unmake, Zobrist, castling, multi-sq EP, SAN, FEN)
│   │   └── ai.js             # Adaptive alpha-beta AI with procedural NxN piece-square tables
│   ├── analysis/
│   │   └── balance.js        # First-principles mobility, occupancy, BFS transit, and invariant auditor
│   └── ui/
│       ├── icons.js          # Procedural sculptural SVG piece icons
│       ├── charts.js         # Zero-dependency SVG scaling curves & geometry studio visuals
│       └── app.js            # Interactive Play Board, Balance Lab, and Piece Atlas UI
├── scripts/
│   ├── export-crosscheck.mjs # Exports engine positions + perft for the Lean cross-check
│   ├── figures.mjs           # Draws the gadget figures in docs/figures/ from the real boards
│   ├── design/               # z3 searches for gadget walls (optional, Python; see its README)
│   └── gadgets/              # Builds the hardness gadgets and checks them with the engine
│       ├── race.mjs          # Queen races (timing); `load`, which every gadget check uses
│       ├── fastboard.mjs     # A fast engine for huge gadget boards, cross-checked with the real one
│       ├── snake.mjs         # Knight snakes (long forced wins)
│       ├── switch.mjs        # The one-way switch
│       ├── qbf-g3.mjs        # The QBF -> short G3 encoding (Theorem D, step 1)
│       ├── walk.mjs          # The check walk, a fully forced line (an earlier design)
│       ├── controller.mjs    # Boolean controllers: the chooser and the merged controller
│       ├── clock.mjs         # The clocks' legs out of the controller
│       ├── clockroute.mjs    # Each clock's route on: a delay line of any length, a corner, a file
│       ├── clockmate.mjs     # Each clock from E across its region to mate, on one board
│       ├── clausemate.mjs    # Each clause through its altar, a turn and a file to the clocks' mate
│       ├── instance.mjs      # A QBF as one position: every gadget checked in place, its lines played to mate
│       ├── termrace.mjs      # One term's attack against one clock, as a race
│       ├── gamerace.mjs      # The whole game as races: every controller, both attacks, both clocks
│       ├── export-racecheck.mjs # Exports race positions for the Lean race game's cross-check
│       ├── export-boardcheck.mjs # Exports the boards of QBFs for the Lean board's cross-check
│       ├── segment.mjs       # Guarded segments: channels, hostile lines, a turn
│       ├── crossing.mjs      # Channel crossings and whole crossing regions
│       ├── altar.mjs         # Altars: a clause's queens fight their way past a pawn
│       ├── delay.mjs         # Delay lines of any length
│       ├── mate.mjs          # The coup-de-grace channel: a queen at a junction mates
│       ├── cdg.mjs           # The coup de grace as a crossing region, so that files reach it
│       ├── attack.mjs        # One clause's attack end to end
│       ├── fileclause.mjs    # A clause file from a crossing region up to its altar
│       ├── region.mjs        # A crossing region for a list of terms, with altars and mate
│       └── paired.mjs        # The one-way controller's engine check (no walls found)
├── test/
│   ├── engine.test.mjs       # FIDE Perft & N=5..32 invariant test suite, gadget checks
│   ├── slow.test.mjs         # Gadget checks on large composed boards (npm run test:slow)
│   └── balance.mjs           # CLI balance benchmark script
├── index.html
├── styles.css
└── server.mjs                # Zero-dependency local static server
```

## License

MIT © Bryson Tang. See [LICENSE](LICENSE).

# Lean 4 formalization

A Lake project with no dependencies beyond Lean's core library (pinned in `lean-toolchain`).

```bash
cd lean
lake build                 # type-check every proof and build the cross-check executable
```

From the repository root, `npm run prove` does the same, and `npm run crosscheck` compares the Lean rules with the JavaScript engine (see below). `npm run racecheck` compares the race game of `Race.lean` with `scripts/gadgets/gamerace.mjs` in the same way: every move and the winner's strategy, on positions from plays of the strategy against random moves (65 K positions in 5 seconds; 537 K with `--plays=2000`, all agreeing), and for each of the 21 instances built from a QBF, the spec that `specOf` (`RaceSpec.lean`) builds against `instance.mjs`'s.

## Modules

| File | What it contains |
|---|---|
| `LatticeChess.lean` | Geometry and balance theorems: D₄ orbits, color-bound parity, mirror parity, Move-0 safety, scale invariance, pawn and castling bounds, roster audits |
| `LatticeChess/Complexity.lean` | Abstract potential–clock lemma (`run_length_bound`), the material model, and repetition-freeness of rank-decreasing plays |
| `LatticeChess/Rules.lean` | **The rules of lattice chess as executable Lean functions**: pieces and atoms, pseudo-legal and legal move generation, `play`, check, castling, generalized en passant, promotion, insufficient material, game status, perft |
| `LatticeChess/GameLength.lean` | Theorems about those rules: every move lowers the potential Φ or ticks the clock (`pseudo_phi`), Φ ≤ N²(N+1) (`phi_le`), and every game lasts at most (N²(N+1)+1)·2L(N) plies (`game_length_le`, `fide_game_length_le`) |
| `LatticeChess/Moves.lean` | General facts about the rules: what a piece's walks, moves and attacks are, when a side is in check, and that the half-move clock does not affect the legal moves (`legalMoves_congr`) |
| `LatticeChess/G3.lean` | Stockmeyer–Chandra's game G₃ and the short encoding of QBF used for PSPACE-hardness: the game's value is exactly the QBF's value (`encode_correct`), and the loser loses within n+1 turns (`encode_wins`, `encode_loses`, `encode_never_wins`). The same holds when a move may only set a variable (`encodeS_correct`), as for pawns that push once. Self-contained; does not use the chess rules |
| `LatticeChess/G3Pairs.lean` | The set-only game with the moves that set a variable both ways taken away, on `encode` without its two-literal "set both ways" terms (`encodeP`): it has exactly the set-only game's value, hence the QBF's (`encodeP_correct`, `encodeP_loses`), and every remaining term has at least three literals once every clause has two (`encodeP_terms_long`). So a chooser that cannot set a variable twice, and altars that take three queens or more, suffice |
| `LatticeChess/G3Neg.lean` | `encode` with its clause terms naming White's falsifiers negatively (¬a_i for b_i, ¬b_i for a_i; `encodeN`). Once White has ended without a fixed term holding, every x_i is decided exactly one way (`decided`), so W-LOSE is the same function (`holds_wLoseN`) and all four games keep `encode`'s values (`encodeN_correct`, `encodeNS_correct`, `encodeN_loses`, `encodeNS_loses`). Every term then needs at most two set variables once each clause has at most one literal of Black's variables (`encodeN_set_le_two`): a defender can shut a set variable's queen in with one move, and that is the most the races allow |
| `LatticeChess/G3Copy.lean` | The copy rewrite: each universal y_i gets an existential copy chosen right after it, two clauses force the copy to equal y_i, the copy replaces y_i in φ, and a dummy universal keeps the alternation (`copyCNF`, 2n rounds). It keeps the QBF's value (`qbf_copy`) and leaves at most one literal of Black's variables in each clause (`copyCNF_oneY`). So every QBF has a G₃ encoding with exactly its value, in the set-only game too, whose every term needs at most two set variables (`encodeCopy_correct`, `encodeCopy_loses`, `encodeCopy_set_le_two`) |
| `LatticeChess/ForcedWins.lean` | Bounded forced-mate search with and without the fifty-move rule, and proofs that the rule cannot change a forced win that fits on the clock (`winsWithin50_of_room`, `winsWithin50_imp`): the padding step of the PSPACE-hardness proof |
| `LatticeChess/Gadgets.lean` | Building blocks of the hardness reduction as concrete positions, with claims checked by the kernel (`decide +kernel`): the queen race, F–L's timing primitive, on seven 16×16 boards (26 theorems) |
| `LatticeChess/Walls.lean` | Stuck pieces, for every position and every board size: a blocked pawn has no moves (`pawnMoves_eq_nil`), a piece hemmed in by its own pieces has none (`officerMoves_eq_nil`), and if every piece of the side to move is stuck it has no legal move (`legalMoves_eq_nil`). Corollary: a solid back-to-back pawn wall cannot move on any board size (`wall_stuck`) |
| `LatticeChess/RaceFamily.lean` | **The queen race at every length:** the race board as a formula, for every board size `2H` and route lengths `a, b ≥ 1` with `H ≥ max(a, b) + 5`. Proved from the rules: walls are stuck (`stuck`), kings cannot move (`king_move_check`), queens step one stair at a time (`queen_moves`), and White, to move, mates within `a` moves when `a ≤ b`, loses within `b` when `b < a`, and never mates sooner (`race_white_wins`, `race_white_loses`, `race_white_not_sooner`). So forced wins get longer as the board grows (`race_mate_length`). The formula draws exactly the seven boards of `Gadgets.lean`, whose outcomes follow (`gadget_races_from_family`) |
| `LatticeChess/Switch.lean` | A one-way switch for a black queen on a 12×12 board, checked by the kernel: the queen gets through A → B in 4 moves against every White reply (`switch_forward`) |
| `LatticeChess/SwitchForever.lean` | **The switch stays shut forever, on every board size:** whatever Black plays, the queen never gets through B → A, in any number of moves (`switch_shut_forever`). The same holds in the corner of any board of side at least 12 filled with wall, where the 4-move route A → B also works (`switch_shut_forever_any_size`, `switch_forward_any_size`). The kernel checks that the 128 positions arising against White's strategy form a closed set and pass the padding theorem's local checks; an induction gives every number of moves |
| `LatticeChess/KnightSnake.lean` | **Forced wins of quadratic length, with or without the fifty-move rule.** A knight race whose routes snake back and forth through the pawn walls, for every board size `2H`: walls are stuck (`stuck`), the knight steps one cell at a time even where knights may ride several leaps (`knight_moves`), kings cannot move (`king_move_check`), and the faster knight wins (`race_wins`, `race_not_sooner`). Each half has a reservoir pawn whose pushes reset the clock, so the race also runs under the fifty-move rule (`race_wins50`). On every board with `N = 2H ≥ 28`, White forces mate in exactly `D` moves, where `N² ≤ 12 D + 32 N`, and in no fewer even with the rule (`snake_mate_length`). The formula draws exactly the 28×28 board that `scripts/gadgets/snake.mjs` checks with the engine (`snakePos_14`) |
| `LatticeChess/Frame.lean` | **Padding: gadgets work on every board size.** A position on an `M × M` board, put in the corner of any bigger board filled with back-to-back pawn wall, has exactly the same legal moves leading to the same positions, provided it passes local checks that the kernel can decide (`legalMoves_embed`, `play_embed`, `frameB_sound`) |
| `LatticeChess/Race.lean` | **The whole hardness game as races**, as `scripts/gadgets/gamerace.mjs` plays it: a `Spec` (the controllers, who owns each, the two attacks' terms, the clocks), the positions (`State`: each queen at home, on its way along an exit with the stops it has passed, or dead; each pawn's push; the clocks), every move of either side (`Spec.moves`), mate, and the winner's explicit strategy (`Spec.sigma`), with G₃'s good pushes (`Spec.goodPush`) |
| `LatticeChess/RaceMoves.lean` | The race game's moves, exactly: each kind of move and the position it leads to (`Spec.Mv`, `mem_moves`); what a move leaves alone (the other side's queens and clock, the pawns only move forward, routes stay short); where a queen on a guarded exit comes from (`exposed_source`); and the strategy's choice when its clock runs (`sigma_tick`, `sigma_pxq`, `sigma_altar1`) |
| `LatticeChess/RaceLeast.lean` | The count of item 9's argument: the fewest moves a side still needs to mate (`NeedsGE`: its clock, or for each of its terms the moves its queens need to reach the altar). A move lowers its mover's count by at most one, unless it stops on a guarded exit (`needs_step`, from `termCost_step` for the terms and `clockLeast_step` for the clock), so a side that needs two more moves cannot mate with this one (`mv_not_mated`) |
| `LatticeChess/RaceClock.lean` | **A clock that nothing can take wins** (`clock_wins`). In the clock phase (`ClockInv`), no move of the loser's mates. The winner's strategy mates within its clock plus one move for each of the loser's queens still on the board (`WinsIn`) |
| `LatticeChess/RacePlan.lean` | The winner's attack, move by move: the plan for its target term in closed form (`termPlan_eq`), what the plan's lists hold (`mem_home`, `mem_away`), what it depends on (`termPlan_congr`), how one queen's move changes its count (`plan_change`), and the strategy's next move along its target (`pick_next`) and its other choices (`sigma_target`, `sigma_altar`) |
| `LatticeChess/RaceAttack.lean` | **The winner's attack wins** (`attack_wins`). In the attack phase (`AttackInv`), no move of the loser's mates. The strategy takes a queen stopped on a guarded exit, falls back on a clock that nothing can take when the loser shuts in a queen of its target (`BlockData`: blocking cases (a) and (b)), and otherwise plays its target's next move; it mates within its target's count plus the loser's unpushed pawns and queens plus `L` |
| `LatticeChess/RacePush.lean` | **The push and stopped phases win** (`push_wins`, `stopped_wins`). With everything at home (`HomeInv`), each term of the loser's needs `L + 1` moves (`TermsGE`). In the push phase (`PushInv`), the strategy answers a push by attacking a term of its own that holds or by G₃'s good push (`push_reply`), takes a queen stopped on a guarded exit, which starts the stopped phase (`StopInv`), and answers any other move by a clock that nothing can take. Two facts are hypotheses, for the encoding to give: what the G₃ game keeps of the pawns (`Reach`, `hreach`) and that each attack starts with `BlockOK` (`hstart`) |
| `LatticeChess/RaceSpec.lean` | **The race game of a QBF** (`specOf`), as `instance.mjs` and `gamerace.mjs` build it: a controller for each of `encode`'s variables and `k - 2` unset constants a side; White attacks B-LOSE, Black W-LOSE with White's falsifiers negative (`encodeN`), each padded with the other side's constants, in the order `encode` lists them (`wLoseJS`, `bLoseJS`: the same terms as `G3.lean`'s, `mem_wLoseJS`, `mem_bLoseJS`) |
| `Crosscheck.lean` | Executable that recomputes perft, the per-move perft split and the game status for positions exported by the JS engine |
| `RaceCheck.lean` | Executable (`lake exe racecheck`) that recomputes every move and the winner's strategy with `Race.lean` for race positions exported by `scripts/gadgets/export-racecheck.mjs`, and reports every disagreement |

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no `native_decide`.

## How the Lean rules relate to the JavaScript engine

`LatticeChess/Rules.lean` is a line-by-line port of `src/engine/` (`geometry.js`, `setup.js`, `board.js`). A `Variant` takes the board size, the back-rank roster, and the two engine options (`adaptive`, `fiftyMoveRule`). Theorems therefore hold for any roster, not only the ones `generateBackRank` produces.

Fidelity is **tested, not proved**. `npm run crosscheck` exports positions from the JS engine and checks that the Lean rules give the same perft counts, the same legal moves at the root, and the same game status:

- the starting position for N = 5–17, 20, 24, 25, 32, 33 and 40, with and without adaptive scaling;
- the standard FIDE perft suite (Kiwipete and positions 3–5);
- positions sampled from random games;
- random sparse positions (all roster pieces, checkmates, stalemates, fifty-move and insufficient-material draws).

The executable also checks the FIDE start position directly: perft 1–4 = 20, 400, 8,902, 197,281.

The current export has 409 positions and 8,158,304 perft nodes, and the Lean rules agree with the engine on all of them. Positions are checked in parallel. `npm run crosscheck:quick` runs a 52-position subset in under a minute.

The representation differs from the engine in ways that are equivalent on every position reachable in play:

- the board is a function `Sq → Option Piece`, not an array;
- check detection finds the king by scanning, rather than tracking `kingPos`;
- attacks are computed piece by piece, rather than with the engine's ray-from-target lookup tables (these agree because every D₄ orbit is closed under negation);
- unbounded riders get step cap `N`, which is enough to cross any N×N board.

## What is proved about the rules

`GameLength.lean` proves the polynomial game-length bound that puts lattice chess (with the fifty-move rule) in PSPACE. It is proved directly from the move generator in `Rules.lean`, with no modelling assumption:

- **`pseudo_phi`**: every pseudo-legal move falls into one of two cases. In the first, it strictly lowers Φ = Σ(pawn: distance to promotion + 2; other man: 1) and resets the half-move clock; these are pawn moves and captures. In the second, it leaves Φ unchanged and adds one to the clock; these are piece moves and castling. The proof goes case by case through the generator, including en passant and the generalized castling geometry.
- **`game_length_le`**: every game, meaning a sequence of legal moves each played from a position whose status is `ongoing`, starting from a fresh clock, lasts at most (N²(N+1)+1)·2L(N) plies. That is O(N⁴), and at most 57,700 plies for standard chess (`fide_game_length_le`).

See [`docs/COMPLEXITY.md`](../docs/COMPLEXITY.md) for the complexity results these support.

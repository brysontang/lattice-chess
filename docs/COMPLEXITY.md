# Computational Complexity of $N \times N$ Lattice Chess

This note asks how hard it is to decide who wins a lattice-chess position as the board grows. The answer depends on one rule, the scaled fifty-move draw:

| Variant | Engine option | Upper bound | Lower bound | Status |
|---|---|---|---|---|
| **With** the fifty-move rule (default) | `fiftyMoveRule: true` | **PSPACE** | PSPACE-hard expected | upper bound proved (game-length bound in Lean, for the Lean port of the rules); hardness open |
| **Without** the fifty-move rule | `fiftyMoveRule: false` | **EXPTIME** | **EXPTIME-hard** | upper bound proved (key lemma in Lean); hardness by adapting Fraenkel–Lichtenstein, with the proof obligations listed in §4 |

Unless PSPACE = EXPTIME (open, and widely believed false), the default game is therefore **not** EXPTIME-complete. The fifty-move rule changes the game's complexity class, not just its pacing.

What each label means:

- **Lean**: kernel-checked in [`lean/LatticeChess/`](../lean/LatticeChess/). It needs only Lean's standard axioms and has no `sorry`.
- **Paper**: a complete argument written here that is not machine-checked.
- **Sketch**: the argument structure plus explicit obligations that still have to be verified.

---

## 1. The decision problem

**LATTICE-CHESS** takes as input a board size $N \ge 5$ and a legal lattice-chess position on the $N \times N$ board. A position is the placement of men from that $N$'s roster, the side to move, castling rights, the en-passant trail and the half-move clock. The question is whether the side to move can force checkmate.

- Draw rules are the engine's (`ChessGame.getStatus`): stalemate, insufficient material, automatic threefold repetition and, in the default variant, the scaled fifty-move rule. The limit is $L(N) = \max(50, \operatorname{round}(50N/8))$ moves, i.e. $2L(N)$ plies.
- The repetition count starts from an empty history at the given position.
- The input has size $\Theta(N^2 \log N)$ bits, so "polynomial" means polynomial in $N$.

## 2. With the fifty-move rule: PSPACE

**Theorem A (Lean + paper).** Every game from any position on an $N\times N$ board with a fresh clock lasts at most
$$(N^2(N+1) + 1)\cdot 2L(N) \;\le\; (N^2(N+1)+1)(14N+100) = O(N^4)$$
plies. At $N = 8$ that is at most 57,700 plies. Hence LATTICE-CHESS with the fifty-move rule is in **PSPACE**.

*The length bound is proved in Lean for the rules themselves.* [`lean/LatticeChess/Rules.lean`](../lean/LatticeChess/Rules.lean) ports the engine's rules to Lean: move generation, `play`, check, castling, generalized en passant, promotion and game status. [`lean/LatticeChess/GameLength.lean`](../lean/LatticeChess/GameLength.lean) proves, directly from that move generator:

1. **Potential.** Let $\Phi = \sum_{\text{pawns}} (d + 2) + \#\text{officers}$, where $d$ is a pawn's distance to its promotion rank and officers are all non-pawn men (kings included).
2. **Every pseudo-legal move lowers $\Phi$ or ticks the clock** (`pseudo_phi`).
   - Pawn moves and captures strictly lower $\Phi$ and reset the clock. Pushes of any length, diagonal captures and en passant lower $d$. A promotion swaps a weight of $d+2 \ge 2$ for 1. A capture removes a man.
   - Every other move (piece moves, castling) keeps $\Phi$ and adds one to the clock. The castling case uses the generalized geometry: the king lands strictly between its square and the rook's, and the rook lands on an emptied square.
3. **$\Phi \le N^2(N+1)$** on every board (`phi_le`).
4. **Potential–clock lemma** (`run_length_bound` in [`Complexity.lean`](../lean/LatticeChess/Complexity.lean)). Between two drops of $\Phi$ there are fewer than $2L(N)$ plies, so a game has at most $(\Phi_0+1)\cdot 2L(N)$ plies.
5. **$L(N) \le 7N + 50$** (`fiftyMoveLimit_le`). It agrees with `getRuleParameters` for $N = 5,\dots,500$.

The resulting theorems are `game_length_le` (any game in which every move is legal and played from a position whose status is `ongoing`, for any repetition count), `legalGame_length_poly` (the $O(N^4)$ closed form) and `fide_game_length_le` (57,700 plies for standard chess).

*The Lean rules are the engine's rules.* That step is tested, not proved. `npm run crosscheck` exports positions from the JS engine and checks that the Lean port gives identical perft counts, root moves and game status; it currently agrees on all 409 positions (8.2 million perft nodes). The positions are starting positions for $N = 5$–$40$, the FIDE perft suite, positions from random games, and random sparse positions covering every roster piece and every draw rule. An engine-side test also checks on random games that $\Phi$ drops exactly when `halfmoveClock` resets.

*From length to PSPACE (paper).* Evaluate the game tree by depth-first minimax:

- The recursion depth is at most $O(N^4)$ by the bound above.
- Each stack frame stores one position ($O(N^2\log N)$ bits) and a move index.
- Repetition detection only needs the positions on the current path, which are already on the stack.
- Move generation is polynomial time.

Total space: $O(N^6 \log N)$ bits. $\square$

**Hardness (open).** PSPACE-hardness is the natural conjecture. Storer (1983) studies $N\times N$ chess with polynomially bounded game length. Transferring a PSPACE-hardness reduction here needs gadgets that make an irreversible move at least once every $2L(N) = \Theta(N)$ plies. Sliders cross the board in one move, which makes that plausible, but it has not been checked.

## 3. Without the fifty-move rule: EXPTIME membership

**Theorem B (paper, key lemma in Lean).** With `fiftyMoveRule: false`, LATTICE-CHESS is in **EXPTIME**.

*Proof.*

1. **Few positions.** Drop the half-move clock from the state. A position is then a placement (at most $2P+1$ choices per square, where the roster size $P$ is $O(N)$), plus the side to move, 4 castling bits, and an en-passant trail (at most $N^3$ choices). That gives at most $2^{O(N^2\log N)}$ positions.
2. **Retrograde analysis.** Treat infinite play as a draw. Then the win/loss/draw value of every position can be computed by backward induction (attractor computation) in time polynomial in the number of positions, i.e. $2^{O(N^2\log N)}$.
3. **The repetition rule doesn't change the value.** From an empty history, the value with automatic threefold repetition equals the retrograde value:
   - *If White wins the infinite game:* White's attractor strategy decreases the attractor rank on every ply. So no position ever repeats (`StrictDecr.nodup` in Lean), and the win takes at most rank-many plies (`StrictDecr.length_le`). The repetition rule never interrupts it.
   - *Otherwise:* Black can stay outside White's attractor forever. Any game that results ends in a draw (stalemate, insufficient material, repetition) or goes on indefinitely, so White cannot force a win.
   - Stalemate and insufficient material are terminal positions and are already part of the retrograde computation. $\square$

## 4. Without the fifty-move rule: EXPTIME-hardness

**Theorem C (sketch).** With `fiftyMoveRule: false`, LATTICE-CHESS is **EXPTIME-hard**, and so EXPTIME-complete by Theorem B.

*Why the classical proof applies.* Fraenkel & Lichtenstein (1981) proved generalized $n\times n$ chess EXPTIME-complete. They reduce from one of Stockmeyer–Chandra's EXPTIME-complete Boolean games, building positions from kings, queens, rooks, bishops and pawns. In lattice chess, these five pieces:

- are in the roster for **every** $N \ge 5$ (`generateBackRank`: rooks on the corners, Q and K in the centre, B in every wing from $N = 5$ on);
- move **exactly as in FIDE chess**. Q, R and B are unbounded sliders (`makeAtom(·,·,Infinity)` in `geometry.js`). The Chebyshev reach cap and the adaptive hop scaling only apply to oblique riders and leapers ($b \ge 2$).

So the only differences are rule-level ones. Each must be checked against the F–L construction:

| Obligation | Why it matters | Suggested fix |
|---|---|---|
| Pawns on their start rank | Lattice pawns push up to $s(N) = \lfloor (N-4)/2 \rfloor$ squares from the start rank, which also creates multi-square en passant | Embed the construction so no pawn stands on its own start rank (shift it, or pad with fully blocked pawn walls), and check the padding gives sliders no escape lanes |
| Promotion | Promotion offers the whole roster (e.g. Amazon, Chancellor), not just Q/R/B/N | Verify the F–L gadgets never allow a promotion, or that any promotion they allow is already decisive |
| Castling | Castling distance is $d(N)$, not 2 | Give the constructed positions no castling rights |
| Threefold repetition | The engine draws automatically | Harmless by the argument in Theorem B (from an empty history, the value is unchanged) |
| Insufficient material, stalemate | Same as FIDE | Same as in F–L |
| Board size | F–L positions on $n\times n$ have polynomially many men | The reduction stays polynomial-time |

Discharging these obligations needs a careful re-reading of the F–L gadgets. It is the next step toward turning Theorem C from a sketch into a proof.

## 5. What a full formalization would need

Done so far: the rules of lattice chess as Lean definitions (`Rules.lean`, tested against the engine), and the combinatorial cores of both upper bounds (game length for the actual rules, repetition-freeness). A complete machine-checked result would additionally need:

1. a machine model with time/space cost (no such library exists in core Lean; Mathlib has partial Turing-machine support but no complexity classes);
2. formal definitions of PSPACE, EXPTIME and polynomial-time reductions;
3. a formalized EXPTIME-complete source problem (a Stockmeyer–Chandra game);
4. the gadget reduction itself, which is the bulk of the work. With the rules now in Lean, individual gadgets can at least be stated and checked as concrete lattice-chess positions.

As far as we know, no chess-hardness reduction has been formalized in any proof assistant.

## References

- A. S. Fraenkel and D. Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *J. Combinatorial Theory, Series A* 31(2), 1981, 199–214.
- L. J. Stockmeyer and A. K. Chandra, "Provably difficult combinatorial games", *SIAM J. Computing* 8(2), 1979, 151–174.
- J. A. Storer, "On the complexity of chess", *J. Computer and System Sciences* 27(1), 1983, 77–100.
- J. M. Robson, "N by N checkers is Exptime complete", *SIAM J. Computing* 13(2), 1984, 252–267.

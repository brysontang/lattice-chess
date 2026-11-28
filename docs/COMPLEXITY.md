# Computational Complexity of $N \times N$ Lattice Chess

This note asks how hard it is to decide who wins a lattice-chess position as the board grows. The answer depends on one rule, the scaled fifty-move draw:

| Variant | Engine option | Upper bound | Lower bound | Status |
|---|---|---|---|---|
| **With** the fifty-move rule (default) | `fiftyMoveRule: true` | **PSPACE** | PSPACE-hard expected | upper bound proved (game-length bound in Lean, for the Lean port of the rules); hardness open |
| **Without** the fifty-move rule | `fiftyMoveRule: false` | **EXPTIME** | **EXPTIME-hard** | upper bound proved (key lemma in Lean); hardness by transferring Fraenkel–Lichtenstein's construction (paper proof, §4) |

Unless PSPACE = EXPTIME (open, and widely believed false), the default game is therefore **not** EXPTIME-complete. The fifty-move rule changes the game's complexity class, not just its pacing.

What each label means:

- **Lean**: kernel-checked in [`lean/LatticeChess/`](../lean/LatticeChess/). It needs only Lean's standard axioms and has no `sorry`.
- **Paper**: a complete argument written here (or, for Theorem C, a published proof plus the transfer argument written here) that is not machine-checked.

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

**Theorem C (paper proof, transferring Fraenkel–Lichtenstein).** With `fiftyMoveRule: false`, LATTICE-CHESS is **EXPTIME-hard**, and so EXPTIME-complete by Theorem B.

Because P ≠ EXPTIME (the time hierarchy theorem), this lower bound is **unconditional**. Some positions cannot be solved by any algorithm in polynomial time; F–L give a bound of the form $c^{|\pi|^d}$ for constants $c > 1$, $d > 0$. Difficulty provably grows exponentially with the board. Two limits apply: this is about **arbitrary** positions (as in F–L, not positions reachable from the opening), and it is a worst-case statement, not a statement about typical play.

### What Fraenkel and Lichtenstein construct

They reduce from Stockmeyer and Chandra's EXPTIME-complete game $G_3$. In $G_3$, two players take turns flipping one Boolean variable each, and a player loses when their 12-DNF formula (W-LOSE or B-LOSE) becomes true. Every $G_3$ instance becomes a chess position in which White wins if and only if White wins $G_3$.

- **Pieces.** One king per side, plus queens, rooks, bishops and pawns. No knights.
- **Variables.** Each variable gets one rook, whose square on its rook channel encodes the variable's value, and two queens. Every other piece is locked in place in "shields" of pawns and bishops.
- **Gadgets.** Boolean controllers, one-way switches, channel crossings, altars, delay lines, clock channels, and coup-de-grâce channels that lead the winning queens to the enemy king.
- **Timing.** Every channel segment has length at least $U = 2(k(t+1)+2)$ and every shield has thickness at least $U$. Here $k \le 12$ is the largest clause size and $t = 8$. Once a race to the enemy king starts, the winner mates within $k(t+1)+2 = U/2$ moves, and their Section 4 shows that every move outside the simulation (an "illegal" move) lets the opponent win.
- **Size.** The board side is $n = O(p+q)$, polynomial in the formula size.

### Why it carries over to lattice chess

1. **Same pieces, same moves.** K, Q, R, B and P are in the roster for every $N \ge 5$, and they move exactly as in FIDE chess. Q, R and B are unbounded sliders; the reach caps and hop scaling apply only to atoms with $b \ge 2$. The constructed positions contain no lattice-specific pieces, so lattice geometry never enters.
2. **Long first push and multi-square en passant.** The only pawns that can move in F–L's construction are the switch pawns (their Fig. 4) and, in each Boolean controller, two black pawns and one white pawn (their Sections 4.I and 4.D). Each moves one square, inside the construction; every other pawn is blocked. Embed the construction with a margin, so that none of these pawns stands on its own start rank (rank 1 for White, $N-2$ for Black) and every pawn that does stand on a start rank is blocked in front. Then no pawn can ever push more than one square, and no en-passant trail ever arises. The margin should be filled with F–L's locked shield texture rather than empty squares, so that any wall the construction takes from the board edge stays a wall. FIDE's two-square push needs the same embedding, which F–L do not discuss.
3. **Promotion to the larger roster.** A pawn moves one square per move, and to promote it would have to cross at least $U$ rows of shield and margin. Every pawn move is either a one-square switch move or a deviation, and after a deviation F–L's winning line takes at most about $U/2$ more moves. So no line that matters contains a promotion, and pieces such as the Amazon or long-range leapers never appear. (FIDE's promotion to a knight raises the same issue, and the same thickness argument covers it.)
4. **Castling.** The constructed positions have no castling rights, so the generalized castling distance never matters.
5. **Threefold repetition.** The engine draws automatically on the third occurrence. From an empty history this does not change who wins (Theorem B, `StrictDecr.nodup`), and F–L's winning lines make progress on every move.
6. **Fifty-move rule.** Off, by assumption. With it on, the $G_3$ phase can run exponentially long with no pawn move or capture, so the reduction fails. It has to fail: that variant is in PSPACE.
7. **Other draw rules.** Insufficient material cannot trigger, because pawns stay on the board. Stalemate and check are as in FIDE.

### How solid this is

F–L verify their gadgets informally, with figures and a case analysis of deviations. Theorem C is as reliable as their published proof (the standard citation for EXPTIME-completeness of chess) plus the transfer argument above. It is **not** machine-checked.

### Machine-checked so far: the queen race

The first gadget is built and checked: the queen race, the timing primitive behind F–L's clocks and delay lines ([`lean/LatticeChess/Gadgets.lean`](../lean/LatticeChess/Gadgets.lean)).

- **The boards.** Each half of a 16×16 board is a locked wall of one colour: white pawns facing up on top, black pawns facing down below, back to back. Each queen runs a staircase channel through its own colour's wall toward the enemy king's pocket, one move per stair. The boards use the real 16×16 lattice roster.
- **What the kernel checks.** For seven boards with route lengths $a, b \in \{1, 2, 3\}$, Lean's kernel checks four claims by running the rules (`decide +kernel`, standard axioms only):
  - only the two queens can move (every wall piece and both kings are stuck);
  - neither king starts in check;
  - White, to move, wins exactly when $a \le b$: it mates within $a$ moves, or else loses within $b$;
  - no mate comes sooner than the route allows.
- **Regeneration.** `scripts/gadgets/race.mjs` regenerates the boards and re-checks them with the JS engine. The same check runs in `npm test`.

These are fixed-size instances. F–L's argument needs the same facts for every length (parametric proofs), and it needs the other gadgets too.

**Next: the one-way switch.** A queen's reachability on a fixed board is symmetric: any slide that goes one way also goes back. So a one-way switch cannot come from geometry alone. It needs a reply from White that only becomes available depending on the direction the queen came from. F–L use a pawn that can step forward only after the queen has captured the pawn in front of it, and that step opens a line of bishops covering the backward route. Their black queens travel through White's walls along corridors lined with black pawns, so that white pawns cannot attack them.

## 5. What a full formalization would need

Done so far: the rules of lattice chess as Lean definitions (`Rules.lean`, tested against the engine), the combinatorial cores of both upper bounds (game length for the actual rules, repetition-freeness), and the first hardness gadget (the queen race, checked on fixed-size boards). A complete machine-checked result would additionally need:

1. a machine model with time/space cost (no such library exists in core Lean; Mathlib has partial Turing-machine support but no complexity classes);
2. formal definitions of PSPACE, EXPTIME and polynomial-time reductions;
3. a formalized EXPTIME-complete source problem (a Stockmeyer–Chandra game);
4. the gadget reduction itself, which is the bulk of the work: the remaining gadgets (switches, Boolean controllers, crossings, altars), proofs for every size, and the argument that they compose.

As far as we know, no chess-hardness reduction has been formalized in any proof assistant.

## References

- A. S. Fraenkel and D. Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *J. Combinatorial Theory, Series A* 31(2), 1981, 199–214.
- L. J. Stockmeyer and A. K. Chandra, "Provably difficult combinatorial games", *SIAM J. Computing* 8(2), 1979, 151–174.
- J. A. Storer, "On the complexity of chess", *J. Computer and System Sciences* 27(1), 1983, 77–100.
- J. M. Robson, "N by N checkers is Exptime complete", *SIAM J. Computing* 13(2), 1984, 252–267.

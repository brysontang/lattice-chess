# Computational Complexity of $N \times N$ Lattice Chess

This note asks how hard it is to decide who wins a lattice-chess position as the board grows. The answer depends on one rule, the scaled fifty-move draw:

| Variant | Engine option | Upper bound | Lower bound | Status |
|---|---|---|---|---|
| **With** the fifty-move rule (default) | `fiftyMoveRule: true` | **PSPACE** | **PSPACE-hard** | **PSPACE-complete.** Upper bound: game-length bound in Lean, for the Lean port of the rules (§2). Hardness: F–L's construction (paper), with the QBF encoding and the fifty-move step proved in Lean (§5) |
| **Without** the fifty-move rule | `fiftyMoveRule: false` | **EXPTIME** | **EXPTIME-hard** | **EXPTIME-complete.** Upper bound: key lemma in Lean (§3). Hardness: transferring Fraenkel–Lichtenstein's construction (paper proof, §4) |

Unless PSPACE = EXPTIME (open, and widely believed false), the default game is therefore **not** EXPTIME-complete. The fifty-move rule changes the game's complexity class, not just its pacing.

Both classifications are tight, and they match generalized chess rule for rule: EXPTIME-complete with no move limit, as Fraenkel and Lichtenstein proved for chess, and PSPACE-complete with the scaled fifty-move rule, the most any game with a polynomial move limit can be.

What each label means:

- **Lean**: kernel-checked in [`lean/LatticeChess/`](../lean/LatticeChess/). It needs only Lean's standard axioms and has no `sorry`.
- **Paper**: a complete argument written here (or, for Theorems C and D, a published proof plus the transfer argument written here) that is not machine-checked.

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

**Hardness.** The default game is also PSPACE-hard (Theorem D, §5), so it is PSPACE-complete.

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

### Machine-checked so far: the queen race, at every length

The first gadget is built and proved: the queen race, the timing primitive behind F–L's clocks and delay lines. It was first checked by search on fixed boards ([`lean/LatticeChess/Gadgets.lean`](../lean/LatticeChess/Gadgets.lean)), and is now proved for every route length and board size ([`lean/LatticeChess/RaceFamily.lean`](../lean/LatticeChess/RaceFamily.lean)).

![The queen race on 18×18: the white queen climbs a staircase through White's pawn wall to mate the black king in its pocket, while the black queen does the same through Black's wall below.](figures/race.svg)

- **The boards.** Each half of a 16×16 board is a locked wall of one colour: white pawns facing up on top, black pawns facing down below, back to back. Each queen runs a staircase channel through its own colour's wall toward the enemy king's pocket, one move per stair. The boards use the real 16×16 lattice roster.
- **What the kernel checks.** For seven boards with route lengths $a, b \in \{1, 2, 3\}$, Lean's kernel checks four claims by running the rules (`decide +kernel`, standard axioms only):
  - only the two queens can move (every wall piece and both kings are stuck);
  - neither king starts in check;
  - White, to move, wins exactly when $a \le b$: it mates within $a$ moves, or else loses within $b$;
  - no mate comes sooner than the route allows.
- **Regeneration.** `scripts/gadgets/race.mjs` regenerates the boards and re-checks them with the JS engine. The same check runs in `npm test`.
- **Every length, by proof.** `RaceFamily.lean` defines the race board by a formula: a $2H \times 2H$ board with routes of $a, b \ge 1$ moves, for every $H \ge \max(a, b) + 5$. Each half is described in its own coordinates, so every lemma about a half is proved once and holds for both colours. From the rules, with no search, it proves:
  - every pawn, bishop and rook is stuck, wherever the queens stand (`stuck`);
  - every king move walks into an attack: an enemy pawn covers each square next to a king's pocket (`king_move_check`);
  - from stair $k$, a queen can only step to stair $k \pm 1$ (`queen_moves`);
  - a queen short of its last stair attacks nothing of the enemy, and on its last stair it gives check (`no_check`, `check_arrived`). So the side to move has exactly the two queen steps, and is checkmated once the other queen arrives (`mem_legalMoves`, `mated`);
  - by induction over the game: White, to move, mates within $a$ moves when $a \le b$; loses within $b$ moves, whatever it plays, when $b < a$; and can never mate sooner than $a$ moves (`race_white_wins`, `race_white_loses`, `race_white_not_sooner`). With the fifty-move rule on, nothing changes.

  The formula reproduces the seven 16×16 boards exactly, and the twelve race outcomes checked by search there follow from the general theorems (`gadget_races_from_family`). On the JS side, `node scripts/gadgets/race.mjs family` (part of `npm test`) checks that the formula draws the same boards as the JS builder at every even size up to 32×32 (506 boards), and that the engine finds the proved outcomes on 20×20 and 22×22 races.

F–L's argument also needs their other gadgets at every size, and the argument that the gadgets compose.

### Machine-checked so far: the one-way switch

A one-way switch lets a black queen through a stretch of White's wall in one direction only; F–L use switches to stop queens running backwards through the network. The switch is built in [`lean/LatticeChess/Switch.lean`](../lean/LatticeChess/Switch.lean), on a 12×12 board with the real roster. [`lean/LatticeChess/SwitchForever.lean`](../lean/LatticeChess/SwitchForever.lean) proves it stays shut forever, and that it works on every board size.

![The one-way switch on 12×12: (a) the black queen gets from A to B in 4 moves; (b) coming back from B it must step onto row 4, the white pawn L steps into the gate, and the two white rooks cover row 4.](figures/switch.svg)

- **Why it needs a trap.** A queen's reachability on a fixed board is symmetric: any slide can be retraced. So a one-way switch cannot come from geometry alone. It needs a reply from White that only becomes available depending on the direction the queen came from.
- **The mechanism.** The gate square holds a white pawn U, with a second white pawn L directly below it. L is all that blocks two white rooks aimed along the A corridor.
  - **A → B:** the queen comes along the corridor while the rooks are blocked, captures U on the gate, and leaves diagonally, off the rooks' line.
  - **B → A:** the queen captures U and must then step onto the rooks' line. Now L can step up into the empty gate, the rooks see down the line, and the queen is captured wherever it stops.
- **What the kernel checks** (`decide +kernel`, standard axioms only):
  - only the intended pieces can move;
  - neither king is in check;
  - **A → B is open:** Black forces its queen through in 4 moves, against every White reply (`switch_forward`);
  - **B → A is shut forever:** whatever Black plays, its queen never gets through, in any number of moves (`switch_shut_forever`).

  The forward claim is checked against a stated strategy for Black, and a soundness lemma turns that into the strategy-free statement.
- **Why "forever" can be checked.** F–L's timing constant grows with the formula, so a switch that holds for a fixed number of moves is not enough. White's strategy is simple: capture the queen if possible, else spring the trap, else wait with a tempo rook. Against it, only 128 positions with Black to move ever arise from the B end, each the switch board with at most nine squares changed. The kernel checks, in 16 chunks, that this set is closed: from each position every Black move keeps the queen off the A end, and White's reply is legal and leads back into the set. An induction on the number of moves then gives the statement for every number of moves.
- **On every board size.** Put the switch in the corner of any board of side at least 12, in any variant, and fill the rest with back-to-back pawn wall. A general padding theorem ([`lean/LatticeChess/Frame.lean`](../lean/LatticeChess/Frame.lean), `legalMoves_embed`) says a position passing a few local checks has exactly the same legal moves inside the wall as on its own small board:
  - every ray of the side to move that leaves the box runs into its own wall;
  - knights' first hops are blocked;
  - kings are unique and not attacked by wall pawns;
  - no pawn of the side to move is near a start or promotion rank.

  The same kernel check that proves closure also checks these conditions on every position of the closed set. So the switch stays shut forever on every board size (`switch_shut_forever_any_size`), and the forward route works there too (`switch_forward_any_size`).

  ![The 12×12 switch in the corner of a 20×20 board, the rest filled with back-to-back pawn wall.](figures/frame.svg)
- **JS cross-check** (`scripts/gadgets/switch.mjs`): as part of `npm test`, the engine re-checks the forward route and, against White's strategy, the backward block for 8 moves. Run directly, it also does a full 6-move search for the backward direction (162,294 positions).

## 5. With the fifty-move rule: PSPACE-hardness

**Theorem D (paper proof; steps 1 and 4 in Lean).** With the default fifty-move rule, LATTICE-CHESS is **PSPACE-hard**, and so PSPACE-complete by Theorem A.

F–L's construction alone does not give this. Their source game $G_3$ lets players flip variables forever, so its plays can be exponentially long, while under the fifty-move rule any long stretch without a pawn move or capture is a draw. The proof first restricts to short $G_3$ instances, then makes the board so large that the fifty-move limit is never reached.

### Step 1: QBF as a short $G_3$ game

Start from a quantified Boolean formula $\exists x_0 \forall y_0 \cdots \exists x_{n-1} \forall y_{n-1}\, \varphi$ with $n \ge 1$ and $\varphi$ in CNF with at most 3 literals per clause. Deciding such formulas (TQBF) is PSPACE-complete.

**Variables.** All start false. White may flip $a_i$ ("$x_i$ true"), $b_i$ ("$x_i$ false") for $i < n$, and an end marker $z$. Black may flip $c_i$ ("$y_i$ true") and $d_i$ ("$y_i$ false").

**W-LOSE** (White loses if it is true after White's move) has these terms, for every $i$ where they make sense:

| Term | White loses because it… |
|---|---|
| $a_i \wedge b_i$ | set $x_i$ both ways |
| $a_{i+1} \wedge \neg a_i \wedge \neg b_i$, $\ b_{i+1} \wedge \neg a_i \wedge \neg b_i$ | set $x_{i+1}$ before $x_i$ |
| $c_i \wedge \neg a_i \wedge \neg b_i$, $\ d_i \wedge \neg a_i \wedge \neg b_i$ | unset $x_i$ after Black set $y_i$ |
| $z \wedge \neg a_{n-1} \wedge \neg b_{n-1}$ | ended before choosing $x_{n-1}$ |
| $z \wedge$ (every literal of $C$ is false), for each clause $C$ of $\varphi$ | ended with $\varphi$ false |

In the last row, "$x_i$ is false" is $b_i$, "$\neg x_i$ is false" is $a_i$, "$y_i$ is false" is $d_i$ and "$\neg y_i$ is false" is $c_i$.

The $z$ row names White's own last choice. "Ended before Black's last choice" ($z \wedge \neg c_{n-1} \wedge \neg d_{n-1}$) would do as well: White only moves right after Black has chosen, so the two differ only after a move that already lost. But in chess, Black's attack can carry literals of White's variables either way, while it carries its own variables only as positive literals.

**B-LOSE** mirrors this for Black:
- $c_i \wedge d_i$ (set $y_i$ both ways);
- $c_{i+1} \wedge \neg c_i \wedge \neg d_i$ and $d_{i+1} \wedge \neg c_i \wedge \neg d_i$ (set $y_{i+1}$ before $y_i$);
- $a_{i+1} \wedge \neg c_i \wedge \neg d_i$ and $b_{i+1} \wedge \neg c_i \wedge \neg d_i$ (unset $y_i$ after White set $x_{i+1}$);
- $z \wedge \neg c_{n-1} \wedge \neg d_{n-1}$ (unset $y_{n-1}$ after White ended).

Every term has at most 4 literals ($G_3$ allows 12).

**The game is forced.** Check each flip against the terms:
- **White's $j$-th turn.** The only flips that do not lose on the spot are $a_j$ and $b_j$, i.e. choosing $x_j$. Re-flipping an earlier $x_i$ sets it both ways or unsets it after $y_i$; flipping a later $x_i$ skips one; flipping $z$ early is caught by the $z$ term.
- **Black's $j$-th turn.** Likewise, only $c_j$ and $d_j$ survive.
- **The end.** After all $2n$ choices, White's only surviving flip is $z$, and it survives exactly when $\varphi$ holds. After it, every Black flip loses.

So White wins this $G_3$ instance if and only if the QBF is true, and every play ends within $2n+2$ moves.

**This step is proved in Lean** ([`lean/LatticeChess/G3.lean`](../lean/LatticeChess/G3.lean), standard axioms only), for every $n \ge 1$ and every well-formed CNF:
- `encode_wins`: if the QBF is true, White forces a win within $n+1$ turns;
- `encode_loses`: if it is false, Black forces White's loss within $n+1$ turns;
- `encode_never_wins`: if it is false, White has no forced win at any depth;
- `encode_correct`: the game's value is exactly the QBF's value.

`scripts/gadgets/qbf-g3.mjs` also tests the encoding on 20,000 random QBFs (part of `npm test`).

### Step 2: F–L's construction on these instances

F–L turn any $G_3$ instance into a chess position of side $O(p+q)$ in which White can force a win if and only if White wins $G_3$.

- Each $G_3$ move is one rook move.
- Once $G_3$ is decided, the winner mates within $U/2$ moves.
- Any move outside the simulation lets the opponent win a clock race of $O(U)$ moves.

Since every play of the Step 1 instance ends within $2n+2$ moves, the side that wins $G_3$ forces mate within $T = O(n + U)$ plies. Here $U$ is a constant, because clauses have at most 12 literals.

### Step 3: Into lattice chess

Exactly as in §4: the same pieces with the same moves, an embedding margin so that no movable pawn starts on its start rank, no castling rights, and threefold repetition is harmless from an empty history.

### Step 4: Padding, so the fifty-move limit is never reached

Enlarge the board with more locked wall (thicker outer shields) to a side $N$ with $2L(N) > T$. Since $L(N) \ge 6.25N - 1$, a side of $N = O(n + U)$ is enough, so the reduction stays polynomial.

- **QBF true.** White forces mate within $T < 2L(N)$ plies without the rule. By `winsWithin50_of_room` ([`ForcedWins.lean`](../lean/LatticeChess/ForcedWins.lean)), the same win stands with the rule. White's strategy never repeats a position (Theorem B's argument), so repetition cannot interfere either.
- **QBF false.** White cannot force a win without the rule (F–L), so it cannot with the rule either: by `winsWithin50_imp`, every forced win under the rule is also one without it.

So White wins the padded lattice-chess position if and only if the QBF is true. $\square$

The construction of [`PSPACE-PLAN.md`](PSPACE-PLAN.md), which replaces F–L's in step 2, needs no extra wall: its controllers alone make the board's side at least 66 per controller, while the whole game takes at most about 6 plies per controller plus 91 (item 10 of "A tiny instance" there).

The padding step needs the fifty-move limit to grow with the board, as lattice chess's does. With FIDE's constant 50 moves it fails, and nothing here is claimed for that rule.

**What this means.** Lattice chess is as hard as generalized chess under each rule set:
- with no move limit, it is EXPTIME-complete, like F–L's generalized chess;
- with its scaled fifty-move rule, it is PSPACE-complete, the most any game with a polynomial move limit can be.

## 6. No shortcut from $N+1$ to $N$

Could the bigger board be beaten with what works on the smaller one? For example, by turning every $(N+1)\times(N+1)$ position into an $N\times N$ position with the same winner, and playing that one? The hardness theorems rule this out.

**Corollary E (paper, from Theorems C and D).** There is no polynomial-time procedure that maps every position on an $(N+1)\times(N+1)$ board to a position on a smaller board with the same outcome, for all $N \ge N_0$:
- without the fifty-move rule, unconditionally;
- with it (the default), unless P = PSPACE.

*Proof.* Suppose such maps exist, each computable in time polynomial in $N$. Given a position on an $N\times N$ board, apply the map for its size, then the map for the new size, and so on, until the board is at most $N_0\times N_0$. That takes at most $N$ steps, each polynomial in $N$. Only finitely many positions fit on boards up to $N_0$ (the clock matters only below the fifty-move limit), so a fixed table gives the outcome. Together this decides LATTICE-CHESS in polynomial time. Without the fifty-move rule the problem is EXPTIME-hard (Theorem C), and by the time hierarchy theorem no EXPTIME-hard problem is in P. With the rule it is PSPACE-hard (Theorem D), so P = PSPACE would follow. ∎

The same argument rules out any efficient map that shrinks the board at all. Playing a smaller board's strategy on the bigger board means exactly this kind of translation: map the position down, play the move the smaller board's strategy picks, map it back. The corollary says no efficient translation keeps the outcome. It does not rule out schemes that consult the smaller board's answers many times per position: chaining those down to a fixed size costs exponential time, so the argument above gives no contradiction.

What this does and does not say:
- **It is about all board sizes at once, not any single one.** For one particular $N$, a translation always exists as a finite table: solve every $(N+1)$-position by brute force, then map wins to one fixed won position and losses to one fixed lost position on the smaller board. So no theorem can say the step from $N$ to $N+1$ is hard at one particular size. What is ruled out is a single efficient method that works at every size.
- **With the fifty-move rule, the assumption cannot be dropped.** If P = PSPACE, every board could be solved quickly, and the table above becomes an efficient translation: work out the result on the big board, then map it to the fixed position with the same result. So proving Corollary E outright for the default rules would prove P ≠ PSPACE, a famous open problem. The assumption is weaker than P ≠ NP: since NP ⊆ PSPACE, P ≠ NP implies P ≠ PSPACE.
- It is about **positions**, the question of §1. It says nothing about the standard opening position, which, as for chess, nobody can solve at any interesting size.
- It is a **worst-case** statement: some positions on bigger boards are genuinely harder. Many positions are easy at every size.
- The opposite direction is easy: **the bigger board contains the smaller one.** Put a smaller position in a corner and fill the rest with locked wall, and the game is the same (`Frame.lean`, machine-checked for positions that pass its local checks). So the $(N+1)$-board is at least as hard as the $N$-board, and cannot be reduced back to it.
- **Forced wins get longer as the board grows**, quadratically (machine-checked, §7). A strategy that searches a fixed number of moves ahead, or any number growing more slowly than $N^2$, misses wins on large enough boards.

## 7. How long can a forced win be?

A Rubik's cube has a *God's number*: the most moves any scrambled position needs. The chess analogue is
$$G(N) = \text{the longest shortest forced win on the } N\times N \text{ board,}$$
the maximum, over positions where the side to move can force mate, of the fewest moves it needs against the best defense. A program that looks $k$ moves ahead finds every forced win only if $k \ge G(N)$, so the growth of $G(N)$ measures how much harder bigger boards get, in a way Corollary E does not: Corollary E is about computation time, $G(N)$ about lookahead.

| Variant | Lower bound on $G(N)$ | Upper bound on $G(N)$ |
|---|---|---|
| **With** the fifty-move rule (default) | $\ge (N^2 - 32N)/12$ for even $N \ge 28$ (Lean, `snake_mate_length`) | $O(N^4)$ (Lean, Theorem A: no game is longer) |
| **Without** the fifty-move rule | $\ge (N^2 - 32N)/12$ (Lean); superpolynomial unless PSPACE = EXPTIME (paper) | $2^{O(N^2 \log N)}$ (Theorem B: a winning strategy never repeats a position) |

For comparison, the $N\times N\times N$ cube's God's number is $\Theta(N^2/\log N)$ (Demaine et al., 2011). Lattice chess's longest forced wins already grow faster than that with the fifty-move rule. Without it they outgrow every polynomial, unless PSPACE = EXPTIME.

**Without the rule, $G(N)$ is superpolynomial unless PSPACE = EXPTIME (paper).** Suppose $G(N) \le p(N)$ for a polynomial $p$. Then "can the side to move force mate?" is the same question as "can it force mate within $p(N)$ moves?", and a depth-first search of the game tree to that depth answers it in polynomial space: it keeps one position per level, and a forced win never needs a repeated position (Theorem B). The problem is EXPTIME-hard (Theorem C), so EXPTIME would be inside PSPACE. With the rule, $G(N)$ is polynomial (Theorem A), and this argument says nothing, as it should: that game is in PSPACE.

### Machine-checked: forced wins of quadratic length

[`lean/LatticeChess/KnightSnake.lean`](../lean/LatticeChess/KnightSnake.lean) builds, on every $2H\times 2H$ board with $H \ge 14$, a position in which White forces mate, and proves:

- without the fifty-move rule, White forces mate in exactly $D$ moves and no fewer, where $N^2 \le 12D + 32N$;
- with the rule, White still forces mate, within $D + m - 2$ moves (one extra move per turn of the route, $m \approx N/6$), and still not in fewer than $D$.

For example, $D = 21$ on 28×28, $D = 657$ on 100×100 and $D = 2909$ on 200×200. The linear queen race gives 9, 45 and 95 on the same boards.

![The knight snake on 40×40: each knight's route zigzags through its own pawn wall in five segments joined by turn cells, ending with a check on the enemy king; each half's reservoir corridor runs up its edge.](figures/snake.svg)

- **The board.** Each half is again a back-to-back pawn wall of one colour. Through it a knight route snakes back and forth: $m$ horizontal segments of $w$ cells, with $w \approx N/2$ and $m \approx N/6$. Within a segment the knight zigzags between two rows, one cell per move. One extra cell joins each segment to the next. The route ends at a cell from which the knight checks the enemy king in its pocket.
  - A bishop stands under every route cell, so no pawn can push into the route. Where a bishop would see the route, under the turn cells and under the first cell of every segment after the first, a knight stands instead.
  - The route never passes a knight's leap from itself, and never takes the same leap twice in a row. So the knight can only step one cell on or back, even where the variant lets knights ride several leaps (adaptive knights on boards of side 16 and up).
- **Why a knight.** A queen's zigzag cannot turn a corner without touching itself, and the queen would then take a shortcut. A knight's route can turn with one extra cell.
- **The fifty-move rule.** A route of about $N^2/12$ moves with no pawn move would be a fifty-move draw: the limit is about $6N$ moves. So each half has a reservoir: a pawn at the foot of an empty corridor on the board's edge. The side that is ahead pushes it once per turn of the route, which resets the clock. The pushes cost moves, so Black's knight starts a whole segment behind White's.
- **The proof** follows the race of §4. From the rules, with no search:
  - every wall piece is stuck (`stuck`);
  - the knight can only step one cell on or back (`knight_moves`), and the reservoir pawn only up its corridor (`res_moves`);
  - nothing gives check until a knight reaches the end of its route, and its arrival is mate (`no_check`, `check_arrived`, `mated`);
  - by induction over the game, the side with the shorter route wins, and nobody mates sooner than their knight's distance (`race_wins`, `race_not_sooner`);
  - with the rule, the same induction also tracks the clock and the pushes still owed (`race_wins50`).
- **Cross-checks.** `node scripts/gadgets/snake.mjs check` builds the boards cell by cell and checks them with the JS engine at every size from 16×16 to 44×44:
  - at every cell of either route, the side to move has exactly the expected moves (the knight one cell on or back, the push);
  - the knight on the last cell mates;
  - small races, played out by search, end as the theorems say.

  `snakePos_14` proves that the Lean formula draws exactly the 28×28 board the script checks. The size checks, the searches and this board comparison run in `npm test`.

**What is open.** With the rule, the bounds are $N^2$ and $N^4$. Raising the lower bound would need forced wins that make many more irreversible moves, each separated by long reversible stretches. Without the rule, an unconditional superpolynomial lower bound would need a gadget that forces exponentially long play, for example a binary counter.

## 8. What a full formalization would need

Done so far:
- the rules of lattice chess as Lean definitions (`Rules.lean`, tested against the engine);
- the combinatorial cores of both upper bounds (game length for the actual rules, repetition-freeness);
- steps 1 and 4 of Theorem D (the short QBF encoding in `G3.lean`, the fifty-move padding in `ForcedWins.lean`);
- the queen race, proved at every length and board size (`RaceFamily.lean`);
- the one-way switch, open in 4 moves and shut forever, on every board size (`Switch.lean`, `SwitchForever.lean`);
- a padding theorem that carries any gadget passing local checks to every larger board (`Frame.lean`);
- forced wins of quadratic length, with and without the fifty-move rule (`KnightSnake.lean`, §7).
- for the construction of [`PSPACE-PLAN.md`](PSPACE-PLAN.md), which replaces F–L's: its whole game as races, won by the QBF's side for every QBF with an explicit strategy (`RaceQBF.lean`), and carried over to any board that realizes those races, under the fifty-move rule too (`RaceBoard.lean`); and the board of every QBF, built in Lean as the script builds it (`Instance.lean`, tested square by square against the script).

A complete machine-checked result would additionally need:

1. a machine model with time/space cost (no such library exists in core Lean; Mathlib has partial Turing-machine support but no complexity classes);
2. formal definitions of PSPACE, EXPTIME and polynomial-time reductions;
3. formalized source problems: Stockmeyer–Chandra's $G_3$ as EXPTIME-complete (the short QBF encoding of §5 is already proved, in `G3.lean`);
4. the gadget reduction itself, which is the bulk of the work: a board for every QBF that realizes its race games (`Realizes` in `RaceBoard.lean`), that is, the gadgets (Boolean controllers, crossings, altars), proofs for every size, and the argument that they compose.

**Gadgets of every size.** The reduction needs its gadgets at every size, which means reasoning about a whole family of boards rather than running the rules on one. The queen race is now done this way:
- [`Walls.lean`](../lean/LatticeChess/Walls.lean) proves, for every position and every board size, that a blocked pawn is stuck, that so is a piece hemmed in by its own pieces, and that a side whose pieces are all stuck has no legal move;
- [`RaceFamily.lean`](../lean/LatticeChess/RaceFamily.lean) builds on it with the rest of the race: queen moves along a staircase of any length, kings with no legal moves (attack reasoning: an enemy pawn covers every square next to a king's pocket), and the game-tree induction over the race.

The switch is done too, in two steps. Shut forever: the positions arising against White's strategy form a closed set, checked by the kernel. Every board size: the padding theorem of [`Frame.lean`](../lean/LatticeChess/Frame.lean) carries a gadget checked on its own small board to every bigger board filled with wall, given local conditions that the kernel checks along the way. The padding theorem applies to any gadget, so the remaining gadgets can be proved on small boards. What it does not give is composition, where gadgets interact through channels instead of sitting in inert wall.

**The construction in progress.** [`PSPACE-PLAN.md`](PSPACE-PLAN.md) tracks the attempt at step 2. That attempt aims at a position where, until every variable is set, each side has only the intended moves: one, or two at a choice. Its first gadget is a check walk in which every move of both sides is forced ([`walk.mjs`](../scripts/gadgets/walk.mjs)). It also records what blocks the next gadgets.

As far as we know, no chess-hardness reduction has been formalized in any proof assistant.

## References

- A. S. Fraenkel and D. Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *J. Combinatorial Theory, Series A* 31(2), 1981, 199–214.
- L. J. Stockmeyer and A. K. Chandra, "Provably difficult combinatorial games", *SIAM J. Computing* 8(2), 1979, 151–174.
- J. A. Storer, "On the complexity of chess", *J. Computer and System Sciences* 27(1), 1983, 77–100.
- J. M. Robson, "N by N checkers is Exptime complete", *SIAM J. Computing* 13(2), 1984, 252–267.
- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw and A. Winslow, "Algorithms for solving Rubik's cubes", *Proc. ESA 2011*, LNCS 6942, 689–700.

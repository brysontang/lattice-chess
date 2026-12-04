# Lattice Chess $N \times N$ — Mathematical Design & Balance Specification

This document specifies how orthodox $8 \times 8$ chess is generalized to an arbitrary $N \times N$ board ($N \ge 5$, both even and odd) while preserving **exact FIDE compliance at $N = 8$**, **dihedral $D_4$ piece geometry**, and **scale-invariant strategic balance**.

---

## 1. Unified $D_4$ Lattice Piece Grammar

Every non-pawn piece is defined as a finite union ($\oplus$) of primitive **MoveAtoms** $(a, b, k)$ with $0 \le a \le b$, $\gcd(a, b) = 1$, closed under the 8-element dihedral symmetry group $D_4$ of the square lattice $\mathbb{Z}^2$:

- **Orthogonal axis** $D_4(0,1)$: 4 rays $\{(\pm 1,0), (0,\pm 1)\}$
- **Diagonal axis** $D_4(1,1)$: 4 rays $\{(\pm 1,\pm 1)\}$
- **Oblique lattice families** $D_4(a,b)$ ($0 < a < b, \gcd(a,b)=1$): 8 rays $\{(\pm a,\pm b), (\pm b,\pm a)\}$, ordered by Euclidean step norm $\sqrt{a^2+b^2}$:
  - $(1,2)$ Knight / Nightrider ($\sqrt{5}$)
  - $(1,3)$ Camel / Camelrider ($\sqrt{10}$)
  - $(2,3)$ Zebra / Zebrarider ($\sqrt{13}$)
  - $(1,4)$ Giraffe / Girafferider ($\sqrt{17}$)
  - $(3,4)$ Antelope, $(1,5)$ Ibis, $(2,5)$ Flamingo, and procedurally beyond for $N \ge 32$.

Each atom specifies a step limit $k$:
- $k = 1$: **Leaper** $L(a,b)$
- $1 < k < \infty$: **Bounded Rider** $R_k(a,b)$
- $k = \infty$: **Full-Board Rider** $R_\infty(a,b)$

### Color-Bound Parity Theorem
A lattice generator $(a, b)$ preserves checkerboard parity $(x + y) \bmod 2$ if and only if $a + b$ is **even**:
- **Color-bound (50% board access)**: Bishop $(1,1)$, Camel / Camelrider $(1,3)$, Antelope $(3,4)$ is odd (full-board), Ibis $(1,5)$ is even (color-bound).
- **Color-alternating (100% board access)**: Rook $(0,1)$, Knight / Nightrider $(1,2)$, Zebra / Zebrarider $(2,3)$, Giraffe / Girafferider $(1,4)$.

---

## 2. Solving the Four Scaling Pathologies of $N \times N$ Chess

### Pathology A: Leaper Collapse ($O(1)$ vs $O(N)$ Mobility)
On an $N \times N$ board, axial and diagonal sliders scale linearly:
- Rook: $\bar{M}(R, N) = 2(N - 1) = O(N)$
- Bishop: $\bar{M}(B, N) = \frac{2(N-1)(2N-1)}{3N} \approx \frac{4}{3}N$
- Oblique Rider $R(a,b)$: $\bar{M}(R(a,b), N) \sim \frac{4}{b}\!\left(1 - \frac{a}{3b}\right)N = O(N)$

By contrast, an unscaled leaper $L(1,2)$ has constant $O(1)$ mobility ($\le 8$) and unbounded board transit time $\Theta(N)$, causing its relative value $V(N)/V(R)$ to collapse by $>50\%$ from $N = 8$ to $N = 24$.

**Solution — Adaptive Leaper Hop Scaling:**
$$k_{\text{leap}}(a, b, N) = \max\!\left(1, \left\lfloor \frac{N}{4b} \right\rfloor\right)$$
For the Knight $(1,2)$ ($4b = 8$):
- $N = 5\dots 15 \implies k = 1$ (classic 1-hop Knight)
- $N = 16\dots 23 \implies k = 2$ (2 collinear knight-hops)
- $N = 24\dots 31 \implies k = 3$ (3 collinear knight-hops)

This restores **$O(N)$ mobility scaling** and **$O(1)$ transit diameter**, holding Knight/Rook power ratio near $\approx 0.55\text{--}0.64$ for all $N$ (and keeping Chancellor strictly below Queen).

### Pathology B: Move-0 Cross-Board Opening Snipes
An unbounded oblique rider $R_\infty(a,b)$ with $b \ge 2$ leaps over the rank-1 pawn wall. On odd $N$ where $(N-1) \equiv 0 \pmod b$, a Nightrider on rank 0 would literally place Black's King in check on Move 0!

**Solution — Chebyshev Home-Span Reach Cap:**
For every oblique rider ($b \ge 2$):
$$k_{\text{rider}}(a, b, N) = \max\!\left(1, \left\lfloor \frac{N - 3}{b} \right\rfloor\right)$$
Because $b \cdot k_{\text{rider}} \le N - 3 < N - 2$, **no piece can attack an enemy pawn or back-rank square on Move 0 for any $N$**. Yet from the center of the board, distance to any edge is $\le \lfloor N/2 \rfloor \le N - 3$ (for all $N \ge 6$), so oblique riders play identically to unbounded riders in middlegames and endgames.

### Pathology C: Odd-$N$ Color-Complex Collapse & Undefended Pawns
- On **even $N$**, bilateral mirror pairing $(f, N - 1 - f)$ has sum $N - 1$ (odd), so every mirrored color-bound pair automatically occupies one Light and one Dark square.
- On **odd $N$**, $f + (N - 1 - f) = N - 1$ is **even** — naive mirroring puts both Bishops on the same color!
- Furthermore, naive historical variants (like Capablanca's 1920 $10 \times 10$ setup) leave flank pawns undefended on Move 0.

**Solution:**
1. **Even $N$**: Exact bilateral mirror around central royal pair `[Q, K]`.
2. **Odd $N \ge 9$**: Dead-center royal trio `[Q, K, Consort]` (`A` at $9$, `C` at $11\dots 15$, `AM` at $\ge 17$) with **Parity-Preserving Wing Pairing** on the right wing so every color-bound pair covers exact Light/Dark balance.
3. **Move-0 Pawn Defense Guarantee**: Deterministic parity-preserving wing arrangement ensuring **100% of rank-1 pawns have $\ge 1$ back-rank defender** (verified by unit test across every $N = 5 \dots 32$).

### Pathology D: Sluggish Pawns & Castling on Large Boards
- **Generalized Pawn Initial Push**:
  $$s_{\text{pawn}}(N) = \max\!\left(1, \left\lfloor \frac{N - 4}{2} \right\rfloor\right)$$
  At $N = 8$: $s = 2$ (exact FIDE). On every even $N \ge 6$, opposing pawns pushing $s$ squares meet face-to-face at the board midline on Move 1. Any push of $m \ge 2$ exposes all $m - 1$ skipped squares to **generalized *en passant***.
- **Generalized Castling Distance**:
  $$d_{\text{castle}}(N) = \min\!\left(\max\!\left(1, \left\lfloor \frac{N + 2}{4} \right\rfloor\right), |f_{\text{rook}} - f_{\text{king}}| - 1\right)$$
  At $N = 8$: $d = 2$ (exact FIDE). At $N = 10$: $d = 3$ (exact Capablanca). Keeps the castled King tucked inside the proportional flank shelter zone for every $N$.
- **Promotion**: Pawns promote to any non-royal, non-pawn piece present in that $N$'s roster (exact `Q, R, B, N` at $N = 8$).

---

## 3. Formal Lean 4 Proofs & Verification

All core geometric, parity, opening-safety, and asymptotic scale-invariance theorems are formally proved for **all $N \in \mathbb{N}$** (zero `sorry`s, zero external dependencies, kernel-checked in Lean 4) in [lean/LatticeChess.lean](./lean/LatticeChess.lean):

- **$D_4$ Symmetry & Reversibility**: `d4Orbit_neg`, `d4Orbit_rotate90`, `d4Orbit_reflect_x`, `d4Orbit_reflect_diag`, `d4Orbit_norm_sq`
- **Color-Bound Parity & Multi-Move Unreachability**: `d4Orbit_step_preserves_color`, `d4Orbit_step_flips_color`, `reachable_preserves_color_of_colorBound`
- **Even vs. Odd Mirror Parity**: `even_mirror_opposite_color`, `odd_mirror_same_color`, `odd_parity_pairing_opposite_color`
- **Move-0 Opening Safety & Central Unboundedness**: `oblique_rider_no_move0_attack`, `adaptive_leaper_no_move0_attack`, `oblique_rider_unbounded_from_center`
- **Scale-Invariance vs. Leaper Collapse**: `unscaled_knight_collapse`, `adaptive_knight_scale_invariance`, `adaptive_knight_mult8_tight`
- **Pawn Midline & Castling Bounds**: `pawn_pushes_never_collide`, `even_pawn_pushes_meet_at_midline`, `castle_destinations_valid`, plus kernel-decided roster audit `verified_rosters_8_9_10_12_16`.

**Executable rules in Lean** ([lean/LatticeChess/Rules.lean](./lean/LatticeChess/Rules.lean)): the complete rules (move generation, check, castling, generalized en passant, promotion, game status) are ported to Lean and cross-checked against this engine with `npm run crosscheck`. See [lean/README.md](./lean/README.md).

**Computational complexity** ([docs/COMPLEXITY.md](./docs/COMPLEXITY.md), proofs in [lean/LatticeChess/GameLength.lean](./lean/LatticeChess/GameLength.lean)): with the scaled fifty-move rule every game under those rules lasts $O(N^4)$ plies (`game_length_le`), and deciding the winner is PSPACE-complete; with `fiftyMoveRule: false` it is EXPTIME-complete. The hardness halves are paper proofs that transfer Fraenkel–Lichtenstein's construction.

Run the verification suite:

```bash
npm run prove       # Type-check all Lean 4 proofs (cd lean && lake build)
npm run crosscheck  # Compare the Lean rules with this engine (perft + game status)
npm test        # FIDE 8x8 Perft (Start, Kiwipete, Pos 3, Pos 4) + N=5..32 invariant suite
npm run analyze # Prints 8x8 calibration, N=5..24 rosters, and scale-invariance ratios
npm start       # Launches the interactive web app at http://127.0.0.1:4821
```

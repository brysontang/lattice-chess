/-
  Lattice Chess N×N — Forced Wins of Quadratic Length: the Knight Snake
  =====================================================================
  `RaceFamily.lean` proves the queen race at every length: on the `2H × 2H` board White can
  force mate in exactly `H - 5` moves and no fewer, so the longest forced win grows at least
  linearly with the board. This file makes it grow quadratically, under the fifty-move rule
  too.

  The board is again two back-to-back pawn walls, one per colour, described in each half's own
  coordinates `(u, v)` (`RaceFamily.glob`). Through each wall a knight route snakes back and
  forth: `m` horizontal segments of `w` cells each, a zigzag between two rows, one knight move
  per cell, joined by one extra cell per turn. A bishop stands under every cell (so no pawn can
  push into the route), a knight under the turn cells and the first cells of segments (where a
  bishop would see the route), and the enemy king sits in a pocket at the end. The route has
  `m (w + 1)` cells; with `w ≈ H` and `m ≈ H / 3` that is about `H² / 3 = N² / 12`.

  Column 0 of each half is a reservoir: a pawn at the bottom of an empty corridor of `l`
  squares. A push is a pawn move, so it resets the half-move clock: a knight that pushes once
  per segment can run its whole route under the fifty-move rule.

  ### Proved here, for every board size `2H` and all route sizes that fit (`Fits`)
  * `cell_iff`, `step_next`, `knight_adj`, `beyond_next`: the route is a path of knight
    leaps that never passes a leap away from itself and never goes straight on.
  * `stuck`: every pawn, bishop, rook and blocking knight is stuck, wherever the knights and
    reservoir pawns stand.
  * `knight_moves`, `res_moves`: the racing knight can only step one cell on or back along
    its route, even where the variant lets a knight ride several leaps
    (`Variant.leaperCap`), and the reservoir pawn only one square up its corridor.
  * `king_move_check`, `no_check`, `check_arrived`: the kings cannot move, and nothing gives
    check until a knight reaches the end of its route.
  * `mem_legalMoves`, `mated`: so the side to move has exactly its knight's step on, its step
    back and its reservoir push (where they exist), and is checkmated when the enemy knight
    arrives.
  * `race_wins`, `race_not_sooner`: the side with the shorter route (ties to the side to move)
    forces mate within its knight's distance, and no side can mate in fewer moves than that.
  * `race_wins50`: the same under the fifty-move rule, pushing once per turn of the route.
  * `snake_mate_length`: on every `2H × 2H` board with `H ≥ 14` the position `snakePos H` is a
    forced win for White in exactly `D = snakeLen H` moves without the fifty-move rule, within
    `D + m - 2` with it, and in no fewer than `D` either way; and `N² ≤ 12 D + 32 N`
    (`snakeLen_quadratic`), for `N = 2H`. The longest forced win grows quadratically.
  * `snakePos_14`: the formula draws exactly the 28×28 board that `scripts/gadgets/snake.mjs`
    checks with the JS engine.

  Everything uses only Lean's standard axioms: no `sorry`, no `native_decide`.
-/
import LatticeChess.RaceFamily
import LatticeChess.Frame

namespace LatticeChess.KnightSnake

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff d4Orbit_neg)
open LatticeChess.Rules
open LatticeChess.Complexity (fiftyMoveLimit)
open LatticeChess.RaceFamily (glob glob_flip glob_surj glob_inj glob_add glob_pawn glob_fwd
  pawnDir_cases local_dir onBoard_glob color_cases both pawn_attacks_glob dir_bound
  winsWithin_of_nil)

/-! ## The route, in a half's own coordinates

The segments start at column 4 and row 2. Segment `s` occupies rows `2 + 3s` (lower) and
`3 + 3s` (upper); even segments run right, odd ones left. Cell `(s, t)`, `t < w`, is
`(4 + 2t, ·)` or `(2w + 2 - 2t, ·)`, in the upper row for even `t` and the lower row for odd
`t`; cell `(s, w)` is the turn cell `(2w + 3, 4 + 3s)` or `(3, 4 + 3s)`. The last segment
`m - 1` is even (`m` is odd), and its turn cell `(2w + 3, 3m + 1)` is the mating square. -/

/-- The route cells of a half whose `m` segments have `w` cells each (closed form). -/
def IsCell (w m u v : Int) : Prop :=
  2 ≤ v ∧ (v - 2) / 3 < m ∧
    (((v - 2) % 3 = 2 ∧ (((v - 2) / 3 % 2 = 0 ∧ u = 2 * w + 3) ∨ ((v - 2) / 3 % 2 = 1 ∧ u = 3))) ∨
     ((u - 4) % 2 = 0 ∧ 4 ≤ u ∧ u ≤ 2 * w + 2 ∧
       (v - 2) % 3 = (1 + (u - 4) / 2 + (v - 2) / 3) % 2))

instance (w m u v : Int) : Decidable (IsCell w m u v) := by unfold IsCell; infer_instance

/-- The first cell `(s, 0)` of a segment `s ≥ 1`. -/
def IsFirst (w m u v : Int) : Prop :=
  6 ≤ v ∧ (v - 3) % 3 = 0 ∧ (v - 3) / 3 < m ∧
    (((v - 3) / 3 % 2 = 0 ∧ u = 4) ∨ ((v - 3) / 3 % 2 = 1 ∧ u = 2 * w + 2))

instance (w m u v : Int) : Decidable (IsFirst w m u v) := by unfold IsFirst; infer_instance

/-- The square of route cell `k = (s, t)`. -/
def cellSq (w : Int) (k : Int × Int) : Sq :=
  if k.2 < w then (if k.1 % 2 = 0 then 4 + 2 * k.2 else 2 * w + 2 - 2 * k.2, 3 + 3 * k.1 - k.2 % 2)
  else (if k.1 % 2 = 0 then 2 * w + 3 else 3, 4 + 3 * k.1)

/-- Route cells: `m` segments of `w` cells and a turn cell each. -/
def Valid (w m : Int) (k : Int × Int) : Prop := 0 ≤ k.1 ∧ k.1 < m ∧ 0 ≤ k.2 ∧ k.2 ≤ w

/-- The next and the previous cell along the route. -/
def next (w : Int) (k : Int × Int) : Int × Int := if k.2 < w then (k.1, k.2 + 1) else (k.1 + 1, 0)

def prev (w : Int) (k : Int × Int) : Int × Int := if 0 < k.2 then (k.1, k.2 - 1) else (k.1 - 1, w)

/-- The mating cell, at the end of the route. -/
def mateCell (w m : Int) : Int × Int := (m - 1, w)

/-- A knight's leap. -/
def KStep (e1 e2 : Int) : Prop :=
  ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 2 ∨ e2 = -2)) ∨ ((e1 = 2 ∨ e1 = -2) ∧ (e2 = 1 ∨ e2 = -1))

/-- The size conditions: segments of an even number `w ≥ 2` of cells, an odd number `m` of
    segments, and room for the king's pocket and the reservoir in the `2H × H` half. -/
structure Fits (H w m l : Int) : Prop where
  w2 : 2 ≤ w
  weven : w % 2 = 0
  m1 : 1 ≤ m
  modd : m % 2 = 1
  wH : 2 * w + 5 ≤ 2 * H
  mH : 3 * m + 5 ≤ H
  l0 : 0 ≤ l
  lH : l + 3 ≤ H

section arith

variable {w m : Int}

theorem cellSq_cell (hw : 2 ≤ w) (he : w % 2 = 0) {k : Int × Int} (hk : Valid w m k) :
    IsCell w m (cellSq w k).1 (cellSq w k).2 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid] at hk
  unfold cellSq IsCell
  by_cases ht : t < w <;> by_cases hs : s % 2 = 0 <;>
    simp only [ht, hs, ↓reduceIte, and_true, true_and, or_true, true_or] <;> omega

theorem cell_cellSq (hw : 2 ≤ w) (he : w % 2 = 0) {u v : Int} (h : IsCell w m u v) :
    ∃ k, Valid w m k ∧ cellSq w k = (u, v) := by
  unfold IsCell at h
  obtain ⟨hv, hs, h⟩ := h
  rcases h with ⟨hr, h⟩ | ⟨hu, hu4, huw, hr⟩
  · refine ⟨((v - 2) / 3, w), by simp only [Valid]; omega, ?_⟩
    unfold cellSq
    simp only [Int.lt_irrefl, ↓reduceIte, Prod.mk.injEq]
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · simp only [h1, ↓reduceIte, true_and]; omega
    · simp only [show ¬((v - 2) / 3 % 2 = 0) by omega, ↓reduceIte, true_and]; omega
  · by_cases h2 : (v - 2) / 3 % 2 = 0
    · refine ⟨((v - 2) / 3, (u - 4) / 2), by simp only [Valid]; omega, ?_⟩
      unfold cellSq
      simp only [show (u - 4) / 2 < w by omega, h2, ↓reduceIte, Prod.mk.injEq]
      omega
    · refine ⟨((v - 2) / 3, w - 1 - (u - 4) / 2), by simp only [Valid]; omega, ?_⟩
      unfold cellSq
      simp only [show w - 1 - (u - 4) / 2 < w by omega, h2, ↓reduceIte, Prod.mk.injEq]
      omega

/-- **The route, cell by cell:** the closed form describes exactly the squares of the cells. -/
theorem cell_iff (hw : 2 ≤ w) (he : w % 2 = 0) {u v : Int} :
    IsCell w m u v ↔ ∃ k, Valid w m k ∧ cellSq w k = (u, v) := by
  constructor
  · exact cell_cellSq hw he
  · rintro ⟨k, hk, hq⟩
    have := cellSq_cell hw he hk
    rw [hq] at this
    exact this

theorem cellSq_inj (hw : 2 ≤ w) {k k' : Int × Int} (hk : Valid w m k) (hk' : Valid w m k')
    (h : cellSq w k = cellSq w k') : k = k' := by
  obtain ⟨s, t⟩ := k
  obtain ⟨s', t'⟩ := k'
  simp only [Valid] at hk hk'
  unfold cellSq at h
  simp only [Prod.mk.injEq]
  by_cases ht : t < w <;> by_cases hs : s % 2 = 0 <;> by_cases ht' : t' < w <;>
    by_cases hs' : s' % 2 = 0 <;> simp only [ht, hs, ht', hs', ↓reduceIte, Prod.mk.injEq] at h <;>
    omega


theorem next_valid {k : Int × Int} (hk : Valid w m k) (hM : k ≠ mateCell w m) :
    Valid w m (next w k) := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM ⊢
  unfold next
  by_cases ht : t < w <;> simp only [ht, ↓reduceIte] <;> omega

theorem prev_valid {k : Int × Int} (hk : Valid w m k) (h0 : k ≠ (0, 0)) :
    Valid w m (prev w k) := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, ne_eq, Prod.mk.injEq] at hk h0 ⊢
  unfold prev
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte] <;> omega

theorem prev_next {k : Int × Int} (hk : Valid w m k) : prev w (next w k) = k := by
  obtain ⟨s, t⟩ := k
  simp only [Valid] at hk
  unfold next prev
  by_cases ht : t < w
  · simp only [ht, ↓reduceIte, show 0 < t + 1 by omega, Int.add_sub_cancel]
  · simp only [ht, ↓reduceIte, Int.lt_irrefl, Int.add_sub_cancel, Prod.mk.injEq, true_and]
    omega

theorem next_prev {k : Int × Int} (hk : Valid w m k) (h0 : k ≠ (0, 0)) : next w (prev w k) = k := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, ne_eq, Prod.mk.injEq] at hk h0
  unfold next prev
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, show t - 1 < w by omega, Int.sub_add_cancel]
  · simp only [ht, ↓reduceIte, Int.lt_irrefl, Int.sub_add_cancel, Prod.mk.injEq, true_and]
    omega

theorem next_ne (k : Int × Int) : next w k ≠ k := by
  obtain ⟨s, t⟩ := k
  unfold next
  by_cases ht : t < w <;> simp only [ht, ↓reduceIte, ne_eq, Prod.mk.injEq] <;> omega

theorem prev_ne (k : Int × Int) : prev w k ≠ k := by
  obtain ⟨s, t⟩ := k
  unfold prev
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte, ne_eq, Prod.mk.injEq] <;> omega

/-- **Consecutive cells are a knight's leap apart.** -/
theorem step_next (hw : 2 ≤ w) (he : w % 2 = 0) {k : Int × Int} (hk : Valid w m k)
    (hM : k ≠ mateCell w m) :
    KStep ((cellSq w (next w k)).1 - (cellSq w k).1) ((cellSq w (next w k)).2 - (cellSq w k).2) := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM
  unfold next cellSq KStep
  by_cases ht : t < w
  · by_cases ht1 : t + 1 < w <;> by_cases hs : s % 2 = 0 <;>
      simp only [ht, ht1, hs, ↓reduceIte] <;> omega
  · have hs1 : (s + 1) % 2 = 0 ↔ ¬(s % 2 = 0) := by omega
    by_cases hs : s % 2 = 0 <;>
      simp only [ht, hs, hs1, show (0 : Int) < w by omega, ↓reduceIte, not_true_eq_false,
        not_false_eq_true] <;> omega

theorem step_prev (hw : 2 ≤ w) (he : w % 2 = 0) {k : Int × Int} (hk : Valid w m k)
    (h0 : k ≠ (0, 0)) :
    KStep ((cellSq w (prev w k)).1 - (cellSq w k).1) ((cellSq w (prev w k)).2 - (cellSq w k).2) := by
  have hp := prev_valid hk h0
  have hn := next_prev hk h0
  have hM : prev w k ≠ mateCell w m := by
    intro h
    obtain ⟨s, t⟩ := k
    simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk h0 h
    unfold prev at h
    by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte, Prod.mk.injEq] at h <;> omega
  have := step_next hw he hp hM
  rw [hn] at this
  unfold KStep at this ⊢
  omega

/-- **The route never passes next to itself:** two cells a knight's leap apart are
    consecutive. -/
theorem knight_adj (hw : 2 ≤ w) (he : w % 2 = 0) {k k' : Int × Int} (hk : Valid w m k)
    (hk' : Valid w m k')
    (hs : KStep ((cellSq w k').1 - (cellSq w k).1) ((cellSq w k').2 - (cellSq w k).2)) :
    k' = next w k ∨ k' = prev w k := by
  obtain ⟨s, t⟩ := k
  obtain ⟨s', t'⟩ := k'
  simp only [Valid] at hk hk'
  unfold cellSq KStep at hs
  unfold next prev
  by_cases ht : t < w <;> by_cases hs0 : s % 2 = 0 <;> by_cases ht' : t' < w <;>
    by_cases hs0' : s' % 2 = 0 <;> by_cases hp : 0 < t <;>
    simp only [ht, hs0, ht', hs0', hp, ↓reduceIte, Prod.mk.injEq] at hs ⊢ <;> omega


/-- The enemy king's pocket, past the end of the route. -/
def kingLoc (w m : Int) : Sq := (2 * w + 2, 3 * m + 3)

/-- **The route never goes straight on:** one more leap in the same direction past the next
    (or previous) cell lands on no cell, nor on the king, and stays inside the half. -/
theorem beyond_next (hw : 2 ≤ w) (he : w % 2 = 0) (hm : m % 2 = 1) {k : Int × Int}
    (hk : Valid w m k) (hM : k ≠ mateCell w m) :
    ¬IsCell w m (2 * (cellSq w (next w k)).1 - (cellSq w k).1)
        (2 * (cellSq w (next w k)).2 - (cellSq w k).2) ∧
      (2 * (cellSq w (next w k)).1 - (cellSq w k).1,
        2 * (cellSq w (next w k)).2 - (cellSq w k).2) ≠ kingLoc w m ∧
      1 ≤ 2 * (cellSq w (next w k)).1 - (cellSq w k).1 ∧
      0 ≤ 2 * (cellSq w (next w k)).2 - (cellSq w k).2 ∧
      2 * (cellSq w (next w k)).2 - (cellSq w k).2 ≤ 3 * m + 4 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM
  unfold next cellSq IsCell kingLoc
  by_cases ht : t < w
  · have h2 : (t + 1) % 2 = 1 - t % 2 := by omega
    rcases Int.emod_two_eq t with htp | htp <;> rw [htp] at h2 <;>
    by_cases ht1 : t + 1 < w <;> by_cases hs : s % 2 = 0 <;>
      simp only [ht, ht1, hs, h2, htp, ↓reduceIte, ne_eq, Prod.mk.injEq] <;> omega
  · have hs1 : (s + 1) % 2 = 0 ↔ ¬(s % 2 = 0) := by omega
    by_cases hs : s % 2 = 0 <;>
      simp only [ht, hs, hs1, show (0 : Int) < w by omega, ↓reduceIte, not_true_eq_false,
        not_false_eq_true, ne_eq, Prod.mk.injEq] <;> omega

theorem beyond_prev (hw : 2 ≤ w) (he : w % 2 = 0) (hm : m % 2 = 1) {k : Int × Int}
    (hk : Valid w m k) (h0 : k ≠ (0, 0)) :
    ¬IsCell w m (2 * (cellSq w (prev w k)).1 - (cellSq w k).1)
        (2 * (cellSq w (prev w k)).2 - (cellSq w k).2) ∧
      (2 * (cellSq w (prev w k)).1 - (cellSq w k).1,
        2 * (cellSq w (prev w k)).2 - (cellSq w k).2) ≠ kingLoc w m ∧
      1 ≤ 2 * (cellSq w (prev w k)).1 - (cellSq w k).1 ∧
      0 ≤ 2 * (cellSq w (prev w k)).2 - (cellSq w k).2 ∧
      2 * (cellSq w (prev w k)).2 - (cellSq w k).2 ≤ 3 * m + 4 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, ne_eq, Prod.mk.injEq] at hk h0
  unfold prev cellSq IsCell kingLoc
  by_cases ht : 0 < t
  · have h2 : (t - 1) % 2 = 1 - t % 2 := by omega
    rcases Int.emod_two_eq t with htp | htp <;> rw [htp] at h2 <;>
    by_cases ht1 : t < w <;> by_cases ht2 : t - 1 < w <;> by_cases hs : s % 2 = 0 <;>
      simp only [ht, ht1, ht2, hs, h2, htp, ↓reduceIte, ne_eq, Prod.mk.injEq] <;> omega
  · have hs1 : (s - 1) % 2 = 0 ↔ ¬(s % 2 = 0) := by omega
    by_cases hs : s % 2 = 0 <;>
      simp only [ht, hs, hs1, show 0 < w by omega, show t < w by omega, Int.lt_irrefl,
        ↓reduceIte, not_true_eq_false, not_false_eq_true, ne_eq, Prod.mk.injEq] <;> omega

/-- **A leap from the route** stays inside the half, off the reservoir column, and reaches the
    enemy king only from the mating cell. -/
theorem leap_facts (hw : 2 ≤ w) (he : w % 2 = 0) (hm : m % 2 = 1) {k : Int × Int}
    (hk : Valid w m k) {e1 e2 : Int} (he12 : KStep e1 e2) :
    1 ≤ (cellSq w k).1 + e1 ∧ 0 ≤ (cellSq w k).2 + e2 ∧ (cellSq w k).2 + e2 ≤ 3 * m + 4 ∧
      (((cellSq w k).1 + e1, (cellSq w k).2 + e2) = kingLoc w m → k = mateCell w m) := by
  obtain ⟨s, t⟩ := k
  simp only [Valid] at hk
  unfold cellSq kingLoc mateCell KStep at *
  by_cases ht : t < w <;> by_cases hs : s % 2 = 0 <;>
    simp only [ht, hs, ↓reduceIte, Prod.mk.injEq] <;> omega

/-- The knight on the mating cell checks the king. -/
theorem mate_leap (hm : m % 2 = 1) :
    ((cellSq w (mateCell w m)).1 + -1, (cellSq w (mateCell w m)).2 + 2) = kingLoc w m := by
  unfold cellSq mateCell kingLoc
  simp only [Int.lt_irrefl, ↓reduceIte, show (m - 1) % 2 = 0 by omega, Prod.mk.injEq]
  omega

end arith

/-! ## One half of the board -/

/-- The classes of squares in a half. -/
inductive Tag
  | cell | bishop | knight | rook | king | pawn
  deriving DecidableEq, Repr

/-- The class of square `(u, v)`: route cells; under each cell a bishop, or a knight under a
    turn cell or a first cell (where a bishop would see the route); the rook and the knight
    beside the enemy king's pocket; pawns everywhere else. -/
def tag (w m u v : Int) : Tag :=
  if IsCell w m u v then .cell
  else if IsCell w m u (v + 1) then
    (if (u - 4) % 2 = 0 ∧ ¬IsFirst w m u (v + 1) then .bishop else .knight)
  else if u = 2 * w + 1 ∧ v = 3 * m + 2 then .rook
  else if u = 2 * w + 3 ∧ v = 3 * m + 2 then .knight
  else if u = 2 * w + 2 ∧ v = 3 * m + 3 then .king
  else .pawn

/-- The reservoir corridor, column 0 from row 0 to row `l`. -/
def InRes (l u v : Int) : Prop := u = 0 ∧ 0 ≤ v ∧ v ≤ l

instance (l u v : Int) : Decidable (InRes l u v) := by unfold InRes; infer_instance

/-- What stands on `(u, v)` in the half owned by `c`: its knight on route cell `k`, its
    reservoir pawn on row `h` of the corridor, and the walls. All of it is `c`'s except the
    enemy king in its pocket. -/
def halfPiece (c : Color) (w m l : Int) (k : Int × Int) (h u v : Int) : Option Piece :=
  if InRes l u v then (if v = h then some ⟨c, .P⟩ else none)
  else match tag w m u v with
    | .cell => if (u, v) = cellSq w k then some ⟨c, .leaper 1 2⟩ else none
    | .bishop => some ⟨c, .B⟩
    | .knight => some ⟨c, .leaper 1 2⟩
    | .rook => some ⟨c, .R⟩
    | .king => some ⟨c.opp, .K⟩
    | .pawn => some ⟨c, .P⟩

/-- Bishops stand under route cells away from turns. -/
def IsBishop (w m u v : Int) : Prop :=
  ¬IsCell w m u v ∧ IsCell w m u (v + 1) ∧ (u - 4) % 2 = 0 ∧ ¬IsFirst w m u (v + 1)

/-- Blocking knights: under turn cells and first cells, and beside the king. -/
def IsBlocker (w m u v : Int) : Prop :=
  (¬IsCell w m u v ∧ IsCell w m u (v + 1) ∧ ¬((u - 4) % 2 = 0 ∧ ¬IsFirst w m u (v + 1))) ∨
    (u = 2 * w + 3 ∧ v = 3 * m + 2)

/-- Wall pawns. -/
def IsPawn (w m u v : Int) : Prop :=
  ¬IsCell w m u v ∧ ¬IsCell w m u (v + 1) ∧ ¬(u = 2 * w + 1 ∧ v = 3 * m + 2) ∧
    ¬(u = 2 * w + 3 ∧ v = 3 * m + 2) ∧ ¬(u = 2 * w + 2 ∧ v = 3 * m + 3)

theorem tag_spec (w m u v : Int) :
    (tag w m u v = .cell ∧ IsCell w m u v) ∨ (tag w m u v = .bishop ∧ IsBishop w m u v) ∨
    (tag w m u v = .knight ∧ IsBlocker w m u v) ∨
    (tag w m u v = .rook ∧ u = 2 * w + 1 ∧ v = 3 * m + 2) ∨
    (tag w m u v = .king ∧ (u, v) = kingLoc w m) ∨ (tag w m u v = .pawn ∧ IsPawn w m u v) := by
  unfold IsBishop IsBlocker IsPawn kingLoc
  by_cases h1 : IsCell w m u v
  · exact Or.inl ⟨by rw [tag, ite_eq_left h1], h1⟩
  by_cases h2 : IsCell w m u (v + 1)
  · by_cases h3 : (u - 4) % 2 = 0 ∧ ¬IsFirst w m u (v + 1)
    · exact Or.inr (Or.inl ⟨by rw [tag, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3], h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [tag, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3],
        Or.inl ⟨h1, h2, h3⟩⟩))
  by_cases h4 : u = 2 * w + 1 ∧ v = 3 * m + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_left h4], h4⟩)))
  by_cases h5 : u = 2 * w + 3 ∧ v = 3 * m + 2
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_left h5],
      Or.inr h5⟩))
  by_cases h6 : u = 2 * w + 2 ∧ v = 3 * m + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6],
        by rw [h6.1, h6.2]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6],
        h1, h2, h4, h5, h6⟩))))

section halfPiece

variable {c : Color} {w m l : Int} {k : Int × Int} {h u v : Int}

/-- Inversion: what a piece found in a half can be. -/
theorem hp_inv {pc : Piece} (hp : halfPiece c w m l k h u v = some pc) :
    (pc = ⟨c, .P⟩ ∧ InRes l u v ∧ v = h) ∨
    (pc = ⟨c, .leaper 1 2⟩ ∧ ¬InRes l u v ∧ IsCell w m u v ∧ (u, v) = cellSq w k) ∨
    (pc = ⟨c, .B⟩ ∧ ¬InRes l u v ∧ IsBishop w m u v) ∨
    (pc = ⟨c, .leaper 1 2⟩ ∧ ¬InRes l u v ∧ IsBlocker w m u v) ∨
    (pc = ⟨c, .R⟩ ∧ ¬InRes l u v ∧ u = 2 * w + 1 ∧ v = 3 * m + 2) ∨
    (pc = ⟨c.opp, .K⟩ ∧ ¬InRes l u v ∧ (u, v) = kingLoc w m) ∨
    (pc = ⟨c, .P⟩ ∧ ¬InRes l u v ∧ IsPawn w m u v) := by
  unfold halfPiece at hp
  by_cases hr : InRes l u v
  · rw [ite_eq_left hr] at hp
    by_cases hv : v = h
    · rw [ite_eq_left hv] at hp
      exact Or.inl ⟨(Option.some.inj hp).symm, hr, hv⟩
    · rw [ite_eq_right hv] at hp; cases hp
  · rw [ite_eq_right hr] at hp
    rcases tag_spec w m u v with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
      rw [ht] at hp <;> simp only at hp
    · by_cases hq : (u, v) = cellSq w k
      · rw [ite_eq_left hq] at hp
        exact Or.inr (Or.inl ⟨(Option.some.inj hp).symm, hr, hc, hq⟩)
      · rw [ite_eq_right hq] at hp; cases hp
    · exact Or.inr (Or.inr (Or.inl ⟨(Option.some.inj hp).symm, hr, hc⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(Option.some.inj hp).symm, hr, hc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Option.some.inj hp).symm, hr, hc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(Option.some.inj hp).symm, hr, hc⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(Option.some.inj hp).symm, hr, hc⟩)))))

/-- The only empty squares of a half: route cells without the knight, and the corridor above
    and below the reservoir pawn. -/
theorem hp_none_iff :
    halfPiece c w m l k h u v = none ↔
      (InRes l u v ∧ v ≠ h) ∨ (¬InRes l u v ∧ IsCell w m u v ∧ (u, v) ≠ cellSq w k) := by
  unfold halfPiece
  by_cases hr : InRes l u v
  · rw [ite_eq_left hr]
    by_cases hv : v = h
    · subst hv; simp [hr]
    · simp [hv, hr]
  · rw [ite_eq_right hr]
    rcases tag_spec w m u v with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
      rw [ht] <;> simp only [hr, false_and, false_or, not_false_eq_true, true_and]
    · by_cases hq : (u, v) = cellSq w k <;> simp [hq, hc]
    · simp only [reduceCtorEq, false_iff, not_and]; intro h'; exact absurd h' hc.1
    · simp only [reduceCtorEq, false_iff, not_and]
      intro h'
      rcases hc with hc | hc
      · exact absurd h' hc.1
      · unfold IsCell at h'; omega
    · simp only [reduceCtorEq, false_iff, not_and]; intro h'; unfold IsCell at h'; omega
    · simp only [reduceCtorEq, false_iff, not_and]
      intro h'
      simp only [kingLoc, Prod.mk.injEq] at hc
      unfold IsCell at h'; omega
    · simp only [reduceCtorEq, false_iff, not_and]; intro h'; exact absurd h' hc.1

/-- A square that is neither empty nor the enemy king holds one of the half's own pieces. -/
theorem hp_own (hr : ¬InRes l u v ∨ v = h) (hc : ¬IsCell w m u v ∨ (u, v) = cellSq w k)
    (hk : (u, v) ≠ kingLoc w m) :
    ∃ pc, halfPiece c w m l k h u v = some pc ∧ pc.color = c := by
  cases hp : halfPiece c w m l k h u v with
  | none =>
    rcases hp_none_iff.mp hp with ⟨hr', hv⟩ | ⟨hr', hc', hq⟩
    · rcases hr with hr | hr
      · exact absurd hr' hr
      · exact absurd hr hv
    · rcases hc with hc | hc
      · exact absurd hc' hc
      · exact absurd hc hq
  | some pc =>
    refine ⟨pc, rfl, ?_⟩
    rcases hp_inv hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hK⟩ |
      ⟨rfl, -⟩
    all_goals first | rfl | exact absurd hK hk

theorem hp_knight (hc : IsCell w m u v) (hr : ¬InRes l u v) (hq : (u, v) = cellSq w k) :
    halfPiece c w m l k h u v = some ⟨c, .leaper 1 2⟩ := by
  unfold halfPiece
  rw [ite_eq_right hr]
  rcases tag_spec w m u v with ⟨ht, -⟩ | ⟨ht, hc'⟩ | ⟨ht, hc'⟩ | ⟨ht, hc'⟩ | ⟨ht, hc'⟩ | ⟨ht, hc'⟩
  · rw [ht]; simp only [hq, ↓reduceIte]
  all_goals exfalso
  · exact hc'.1 hc
  · rcases hc' with hc' | hc'
    · exact hc'.1 hc
    · unfold IsCell at hc; omega
  · unfold IsCell at hc; omega
  · simp only [kingLoc, Prod.mk.injEq] at hc'; unfold IsCell at hc; omega
  · exact hc'.1 hc

theorem hp_empty (hc : IsCell w m u v) (hr : ¬InRes l u v) (hq : (u, v) ≠ cellSq w k) :
    halfPiece c w m l k h u v = none :=
  hp_none_iff.mpr (Or.inr ⟨hr, hc, hq⟩)

theorem hp_king (hk : (u, v) = kingLoc w m) (hr : ¬InRes l u v) :
    halfPiece c w m l k h u v = some ⟨c.opp, .K⟩ := by
  simp only [kingLoc, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  unfold halfPiece
  rw [ite_eq_right hr, tag, ite_eq_right (by unfold IsCell; omega), ite_eq_right (by unfold IsCell; omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]

theorem hp_pawn (hp : IsPawn w m u v) (hr : ¬InRes l u v) :
    halfPiece c w m l k h u v = some ⟨c, .P⟩ := by
  unfold IsPawn at hp
  obtain ⟨h1, h2, h4, h5, h6⟩ := hp
  unfold halfPiece
  rw [ite_eq_right hr, tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

theorem hp_res (hr : InRes l u v) (hv : v = h) : halfPiece c w m l k h u v = some ⟨c, .P⟩ := by
  unfold halfPiece; rw [ite_eq_left hr, ite_eq_left hv]

theorem hp_res_empty (hr : InRes l u v) (hv : v ≠ h) : halfPiece c w m l k h u v = none := by
  unfold halfPiece; rw [ite_eq_left hr, ite_eq_right hv]

end halfPiece

/-! ## Walls are hemmed in: arithmetic around each kind of piece -/

section nbrs

variable {w m l : Int}

/-- Around a bishop: its four diagonal neighbours are not route cells, not the king, not the
    corridor, and in the same half. -/
theorem bishop_nbr (hw : 2 ≤ w) (he : w % 2 = 0) (hm : m % 2 = 1) {u v : Int}
    (hb : IsBishop w m u v) {e1 e2 : Int} (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :
    ¬IsCell w m (u + e1) (v + e2) ∧ (u + e1, v + e2) ≠ kingLoc w m ∧ ¬InRes l (u + e1) (v + e2) ∧
      0 ≤ v + e2 ∧ v + e2 ≤ 3 * m + 4 := by
  unfold IsBishop IsCell IsFirst at hb
  unfold IsCell InRes kingLoc
  simp only [ne_eq, Prod.mk.injEq]
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega

/-- Around a blocking knight: its eight leaps land on no route cell, not on the king, not in
    the corridor, and in the same half. -/
theorem blocker_nbr (hw : 2 ≤ w) (he : w % 2 = 0) (hm : m % 2 = 1) (hm1 : 1 ≤ m) {u v : Int}
    (hb : IsBlocker w m u v) {e1 e2 : Int} (he12 : KStep e1 e2) :
    ¬IsCell w m (u + e1) (v + e2) ∧ (u + e1, v + e2) ≠ kingLoc w m ∧ ¬InRes l (u + e1) (v + e2) ∧
      0 ≤ v + e2 ∧ v + e2 ≤ 3 * m + 4 := by
  unfold IsBlocker IsCell IsFirst at hb
  unfold IsCell InRes kingLoc
  unfold KStep at he12
  simp only [ne_eq, Prod.mk.injEq]
  rcases he12 with ⟨he1 | he1, he2 | he2⟩ | ⟨he1 | he1, he2 | he2⟩ <;> subst he1 he2 <;> omega

/-- Around the rook: its four neighbours likewise. -/
theorem rook_nbr (hw : 2 ≤ w) (hm : m % 2 = 1) (hm1 : 1 ≤ m) {u v : Int} (hu : u = 2 * w + 1)
    (hv : v = 3 * m + 2) {e1 e2 : Int}
    (he : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1))) :
    ¬IsCell w m (u + e1) (v + e2) ∧ (u + e1, v + e2) ≠ kingLoc w m ∧ ¬InRes l (u + e1) (v + e2) ∧
      0 ≤ v + e2 ∧ v + e2 ≤ 3 * m + 4 := by
  unfold IsCell InRes kingLoc
  simp only [ne_eq, Prod.mk.injEq]
  rcases he with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> omega

/-- A wall pawn is blocked (no route cell, no corridor square ahead) and has no king on its
    forward diagonals. -/
theorem pawn_nbr {u v : Int} (hp : IsPawn w m u v) (hr : ¬InRes l u v) (hv : 0 ≤ v) :
    ¬IsCell w m u (v + 1) ∧ ¬InRes l u (v + 1) ∧ (u + 1, v + 1) ≠ kingLoc w m ∧
      (u + -1, v + 1) ≠ kingLoc w m := by
  unfold IsPawn at hp
  obtain ⟨-, h2, h4, h5, -⟩ := hp
  refine ⟨h2, ?_, ?_, ?_⟩
  · unfold InRes at hr ⊢; omega
  · unfold kingLoc; simp only [ne_eq, Prod.mk.injEq]; omega
  · unfold kingLoc; simp only [ne_eq, Prod.mk.injEq]; omega

/-- Columns 0 and 1 hold only pawns (and the corridor). -/
theorem pawn_left (hw : 2 ≤ w) {u v : Int} (hu : u = 0 ∨ u = 1) : IsPawn w m u v := by
  unfold IsPawn IsCell
  omega

/-- **Every square next to the enemy king is covered by a pawn of the pocket's owner,**
    and none of those pawns stands on the king's own square. -/
theorem king_witness (hw : 2 ≤ w) (hm : m % 2 = 1) {e1 e2 : Int}
    (he : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
      ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1))) :
    ∃ f : Int, (f = 1 ∨ f = -1) ∧ IsPawn w m (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1) ∧
      ¬InRes l (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1) ∧
      (2 * w + 2 + e1 + f, 3 * m + 3 + e2 - 1) ≠ (2 * w + 2, 3 * m + 3) := by
  unfold IsPawn IsCell InRes
  simp only [ne_eq, Prod.mk.injEq]
  rcases he with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · exact ⟨-1, Or.inr rfl, by omega, by omega, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega, by omega, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega, by omega, by omega⟩
  · exact ⟨1, Or.inl rfl, by omega, by omega, by omega⟩
  · exact ⟨1, Or.inl rfl, by omega, by omega, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega, by omega, by omega⟩
  · exact ⟨-1, Or.inr rfl, by omega, by omega, by omega⟩
  · exact ⟨1, Or.inl rfl, by omega, by omega, by omega⟩

end nbrs

/-! ## The whole board -/

/-- The snake board on `2H × 2H`: in the half owned by `c` the knight stands on route cell
    `K c` and the reservoir pawn on row `R c`. -/
def board (H w m l : Int) (K : Color → Int × Int) (R : Color → Int) : Board := fun s =>
  if 0 ≤ s.1 ∧ s.1 < 2 * H ∧ 0 ≤ s.2 ∧ s.2 < 2 * H then
    if H ≤ s.2 then halfPiece .white w m l (K .white) (R .white) s.1 (s.2 - H)
    else halfPiece .black w m l (K .black) (R .black) (2 * H - 1 - s.1) (H - 1 - s.2)
  else none

/-- The race position, `turn` to move, with no castling rights and no en-passant trail. -/
def racePos (H w m l : Int) (K : Color → Int × Int) (R : Color → Int) (turn : Color)
    (n : Nat) : Position :=
  { board := board H w m l K R, turn, castling := ⟨false, false, false, false⟩, ep := none,
    halfmove := n }

/-- `c`'s knight, `c`'s king (in the pocket of the other half) and `c`'s reservoir pawn. -/
def knightSq (H w : Int) (K : Color → Int × Int) (c : Color) : Sq :=
  glob H c (cellSq w (K c)).1 (cellSq w (K c)).2

def kingSq (H w m : Int) (c : Color) : Sq := glob H c.opp (kingLoc w m).1 (kingLoc w m).2

def resSq (H : Int) (R : Color → Int) (c : Color) : Sq := glob H c 0 (R c)

theorem kstep_of_d4 {e1 e2 : Int} (h : (e1, e2) ∈ d4Raw 1 2) : KStep e1 e2 := by
  simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  unfold KStep; omega

theorem d4_of_kstep {e1 e2 : Int} (h : KStep e1 e2) : (e1, e2) ∈ d4Raw 1 2 := by
  unfold KStep at h
  simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

section board

variable {H w m l : Int} {K : Color → Int × Int} {R : Color → Int}

theorem board_glob (d : Color) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H) (hv : 0 ≤ v)
    (hv' : v < H) : board H w m l K R (glob H d u v) = halfPiece d w m l (K d) (R d) u v := by
  cases d
  · have h1 : 0 ≤ u ∧ u < 2 * H ∧ 0 ≤ H + v ∧ H + v < 2 * H := by omega
    have h2 : H ≤ H + v := by omega
    simp only [board, glob, h1, h2, and_self, ↓reduceIte, show H + v - H = v by omega]
  · have h1 : 0 ≤ 2 * H - 1 - u ∧ 2 * H - 1 - u < 2 * H ∧ 0 ≤ H - 1 - v ∧ H - 1 - v < 2 * H := by
      omega
    have h2 : ¬H ≤ H - 1 - v := by omega
    simp only [board, glob, h1, h2, and_self, ↓reduceIte,
      show 2 * H - 1 - (2 * H - 1 - u) = u by omega, show H - 1 - (H - 1 - v) = v by omega]

theorem board_glob_off (d : Color) {u v : Int} (h : ¬(0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H)) :
    board H w m l K R (glob H d u v) = none := by
  cases d
  · have h1 : ¬(0 ≤ u ∧ u < 2 * H ∧ 0 ≤ H + v ∧ H + v < 2 * H) := by omega
    simp only [board, glob, h1, ↓reduceIte]
  · have h1 : ¬(0 ≤ 2 * H - 1 - u ∧ 2 * H - 1 - u < 2 * H ∧ 0 ≤ H - 1 - v ∧ H - 1 - v < 2 * H) := by
      omega
    simp only [board, glob, h1, ↓reduceIte]

theorem board_glob_other (d : Color) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H) (hv : -H ≤ v)
    (hv' : v < 0) :
    board H w m l K R (glob H d u v) =
      halfPiece d.opp w m l (K d.opp) (R d.opp) (2 * H - 1 - u) (-1 - v) := by
  rw [glob_flip]
  exact board_glob d.opp (by omega) (by omega) (by omega) (by omega)

/-- Every piece on the board, seen from the half it stands in. -/
theorem board_some {s : Sq} {pc : Piece} (h : board H w m l K R s = some pc) :
    ∃ d u v, s = glob H d u v ∧ 0 ≤ u ∧ u < 2 * H ∧ 0 ≤ v ∧ v < H ∧
      halfPiece d w m l (K d) (R d) u v = some pc := by
  obtain ⟨u, v, rfl⟩ := glob_surj H .white s
  by_cases hon : 0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H
  · by_cases hv : 0 ≤ v
    · exact ⟨.white, u, v, rfl, hon.1, hon.2.1, hv, hon.2.2.2, by
        rwa [board_glob .white hon.1 hon.2.1 hv hon.2.2.2] at h⟩
    · refine ⟨.black, 2 * H - 1 - u, -1 - v, glob_flip H .white u v, by omega, by omega, by omega,
        by omega, ?_⟩
      rwa [board_glob_other .white hon.1 hon.2.1 hon.2.2.1 (by omega)] at h
  · rw [board_glob_off .white hon] at h
    cases h

/-- A square of a half that is neither empty nor the enemy king holds an own piece, on the
    whole board. -/
theorem board_own (hF : Fits H w m l) (d : Color) {u v : Int} (hv : 0 ≤ v) (hv' : v < H)
    (hr : ¬InRes l u v ∨ v = R d) (hc : ¬IsCell w m u v ∨ (u, v) = cellSq w (K d))
    (hk : (u, v) ≠ kingLoc w m) :
    board H w m l K R (glob H d u v) = none ∨
      ∃ q, board H w m l K R (glob H d u v) = some q ∧ q.color = d := by
  by_cases hu : 0 ≤ u ∧ u < 2 * H
  · right
    rw [board_glob d hu.1 hu.2 hv hv']
    exact hp_own hr hc hk
  · left
    exact board_glob_off d (by omega)

end board

/-! ## Walls are stuck, for every board size and route length -/

section stuck

variable {V : Variant} {H w m l : Int} {K : Color → Int × Int} {R : Color → Int}

/-- Every pawn, bishop, rook and blocking knight of a half is stuck, and so is the reservoir
    pawn once the corridor is full (seen in the half's own coordinates). -/
theorem stuck_local (hN : (V.N : Int) = 2 * H) (hF : Fits H w m l) (d : Color)
    {p : Position} (hp : p.board = board H w m l K R) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H)
    (hv : 0 ≤ v) (hv' : v < H) {pc : Piece} (hpc : halfPiece d w m l (K d) (R d) u v = some pc)
    (hkn : (u, v) ≠ cellSq w (K d)) (hres : InRes l u v → R d = l) (hK : pc.kind ≠ .K) :
    V.Stuck p (glob H d u v) pc := by
  have hw := hF.w2; have he := hF.weven; have hm := hF.modd; have hm1 := hF.m1
  have hmH := hF.mH; have hwH := hF.wH; have hl := hF.lH
  have hσ := pawnDir_cases d
  rcases hp_inv hpc with ⟨rfl, hR, hvh⟩ | ⟨rfl, -, -, hq⟩ | ⟨rfl, hr, hB⟩ | ⟨rfl, hr, hN'⟩ |
    ⟨rfl, hr, hRu, hRv⟩ | ⟨rfl, -⟩ | ⟨rfl, hr, hP⟩
  · -- the reservoir pawn, its corridor full: a wall pawn above, its own pawn diagonally
    have hRl := hres hR
    unfold InRes at hR
    obtain ⟨rfl, -, -⟩ := hR
    simp only [Variant.Stuck, ↓reduceIte]
    refine ⟨fun hon => ?_, fun dx hdx q hq => ?_⟩
    · rw [hp, glob_fwd]
      rw [glob_fwd, onBoard_glob hN] at hon
      rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
      intro h0
      rcases hp_none_iff.mp h0 with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · unfold InRes at h1; omega
      · have := (pawn_left (m := m) hw (v := v + 1) (Or.inl rfl)).1; exact this h1
    · rw [hp, glob_pawn] at hq
      by_cases hon : 0 ≤ 0 + pawnDir d * dx ∧ 0 + pawnDir d * dx < 2 * H ∧ -H ≤ v + 1 ∧ v + 1 < H
      · rw [board_glob d (by omega) (by omega) (by omega) (by omega)] at hq
        rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hK'⟩ |
          ⟨rfl, -⟩
        all_goals first | rfl | skip
        exfalso
        have hpd : pawnDir d * dx = 1 ∨ pawnDir d * dx = -1 := by
          rcases hσ with h | h <;> rcases hdx with rfl | rfl <;> rw [h] <;> omega
        simp only [kingLoc, Prod.mk.injEq] at hK'
        omega
      · rw [board_glob_off d hon] at hq
        cases hq
  · exact absurd hq hkn
  · -- a bishop: its four diagonal neighbours are its own pieces
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte]
    intro a' b' cap hatom e he' hon
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, -⟩ := hatom
    have hl' := local_dir he' d
    rw [hp, glob_add]
    rw [glob_add, onBoard_glob hN] at hon
    generalize pawnDir d * e.1 = e1 at hl' hon ⊢
    generalize pawnDir d * e.2 = e2 at hl' hon ⊢
    have he12 : (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) := by
      simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl'
      omega
    obtain ⟨n1, n2, n3, n4, n5⟩ := bishop_nbr (l := l) hw he hm hB he12.1 he12.2
    rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
    exact hp_own (Or.inl n3) (Or.inl n1) n2
  · -- a blocking knight: all eight leaps land on its own pieces
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte]
    intro a' b' cap hatom e he' hon
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, -⟩ := hatom
    have hl' := local_dir he' d
    rw [hp, glob_add]
    rw [glob_add, onBoard_glob hN] at hon
    generalize pawnDir d * e.1 = e1 at hl' hon ⊢
    generalize pawnDir d * e.2 = e2 at hl' hon ⊢
    obtain ⟨n1, n2, n3, n4, n5⟩ := blocker_nbr (l := l) hw he hm hm1 hN' (kstep_of_d4 hl')
    rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
    exact hp_own (Or.inl n3) (Or.inl n1) n2
  · -- the rook: its four neighbours are its own pieces
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte]
    intro a' b' cap hatom e he' hon
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, -⟩ := hatom
    have hl' := local_dir he' d
    rw [hp, glob_add]
    rw [glob_add, onBoard_glob hN] at hon
    generalize pawnDir d * e.1 = e1 at hl' hon ⊢
    generalize pawnDir d * e.2 = e2 at hl' hon ⊢
    have he12 : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) := by
      simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl'
      omega
    obtain ⟨n1, n2, n3, n4, n5⟩ := rook_nbr (l := l) hw hm hm1 hRu hRv he12
    rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
    exact hp_own (Or.inl n3) (Or.inl n1) n2
  · simp at hK
  · -- a wall pawn: blocked ahead, and no enemy on its forward diagonals
    obtain ⟨n1, n2, n3, n4⟩ := pawn_nbr hP hr hv
    simp only [Variant.Stuck, ↓reduceIte]
    refine ⟨fun hon => ?_, fun dx hdx q hq => ?_⟩
    · rw [glob_fwd, onBoard_glob hN] at hon
      rw [hp, glob_fwd, board_glob d (by omega) (by omega) (by omega) (by omega)]
      intro h0
      rcases hp_none_iff.mp h0 with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact n2 h1
      · exact n1 h1
    · rw [hp, glob_pawn] at hq
      by_cases hon : 0 ≤ u + pawnDir d * dx ∧ u + pawnDir d * dx < 2 * H ∧ -H ≤ v + 1 ∧ v + 1 < H
      · rw [board_glob d (by omega) (by omega) (by omega) (by omega)] at hq
        rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hK'⟩ |
          ⟨rfl, -⟩
        all_goals first | rfl | skip
        exfalso
        have hpd : pawnDir d * dx = 1 ∨ pawnDir d * dx = -1 := by
          rcases hσ with h | h <;> rcases hdx with rfl | rfl <;> rw [h] <;> omega
        rcases hpd with h | h <;> rw [h] at hK'
        · exact n3 hK'
        · exact n4 hK'
      · rw [board_glob_off d hon] at hq
        cases hq

end stuck

/-! ## Only the knights, the kings and the reservoir pawns move -/

/-- The square of route cell `k` in the half owned by `c`. -/
def cellG (H w : Int) (c : Color) (k : Int × Int) : Sq := glob H c (cellSq w k).1 (cellSq w k).2

theorem knightSq_eq (H w : Int) (K : Color → Int × Int) (c : Color) :
    knightSq H w K c = cellG H w c (K c) := rfl

/-- The race hypotheses: the board fits, every knight is on its route, every reservoir pawn in
    its corridor. -/
structure Ok (H w m l : Int) (K : Color → Int × Int) (R : Color → Int) : Prop where
  fits : Fits H w m l
  valid : ∀ c, Valid w m (K c)
  res : ∀ c, 0 ≤ R c ∧ R c ≤ l

section moves

variable {V : Variant} {H w m l : Int} {K : Color → Int × Int} {R : Color → Int}

theorem cellSq_bounds (hF : Fits H w m l) {k : Int × Int} (hk : Valid w m k) :
    3 ≤ (cellSq w k).1 ∧ (cellSq w k).1 ≤ 2 * w + 3 ∧ 2 ≤ (cellSq w k).2 ∧
      (cellSq w k).2 ≤ 3 * m + 1 := by
  have := hF.w2
  obtain ⟨s, t⟩ := k
  simp only [Valid] at hk
  unfold cellSq
  by_cases ht : t < w <;> by_cases hs : s % 2 = 0 <;> simp only [ht, hs, ↓reduceIte] <;> omega

theorem cellSq_notRes (hF : Fits H w m l) {k : Int × Int} (hk : Valid w m k) :
    ¬InRes l (cellSq w k).1 (cellSq w k).2 := by
  have := cellSq_bounds hF hk
  unfold InRes; omega

theorem board_knight (hF : Fits H w m l) (c : Color) (hk : Valid w m (K c)) :
    board H w m l K R (knightSq H w K c) = some ⟨c, .leaper 1 2⟩ := by
  have hb := cellSq_bounds hF hk
  have := hF.wH; have := hF.mH
  unfold knightSq
  rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
  exact hp_knight (cellSq_cell hF.w2 hF.weven hk) (cellSq_notRes hF hk) rfl

theorem board_cell_empty (hF : Fits H w m l) (c : Color) {k : Int × Int} (hk : Valid w m k)
    (hne : k ≠ K c) (hkc : Valid w m (K c)) : board H w m l K R (cellG H w c k) = none := by
  have hb := cellSq_bounds hF hk
  have := hF.wH; have := hF.mH
  unfold cellG
  rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
  exact hp_empty (cellSq_cell hF.w2 hF.weven hk) (cellSq_notRes hF hk)
    (fun h => hne (cellSq_inj hF.w2 hk hkc h))

theorem board_kingSq (hF : Fits H w m l) (c : Color) :
    board H w m l K R (kingSq H w m c) = some ⟨c, .K⟩ := by
  have := hF.wH; have := hF.mH; have := hF.w2; have := hF.m1
  unfold kingSq kingLoc
  rw [board_glob c.opp (by omega) (by omega) (by omega) (by omega)]
  rw [hp_king rfl (by unfold InRes; omega), Color.opp_opp]

theorem board_king_unique {c : Color} {s : Sq} (h : board H w m l K R s = some ⟨c, .K⟩) :
    s = kingSq H w m c := by
  obtain ⟨d, u, v, rfl, -, -, -, -, hpc⟩ := board_some h
  rcases hp_inv hpc with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -, hK⟩ | ⟨h1, -⟩ <;>
    simp only [Piece.mk.injEq, reduceCtorEq, and_false, and_true] at h1
  have hd : d = c.opp := by rw [h1, Color.opp_opp]
  subst hd
  unfold kingSq
  rw [← hK]

theorem board_res (hF : Fits H w m l) (c : Color) (hR : 0 ≤ R c ∧ R c ≤ l) :
    board H w m l K R (resSq H R c) = some ⟨c, .P⟩ := by
  have := hF.lH; have := hF.w2
  unfold resSq
  rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
  exact hp_res (by unfold InRes; omega) rfl

/-- **Walls are stuck:** every pawn, bishop, rook and blocking knight of either colour is
    stuck, wherever the knights and reservoir pawns stand, and so is a reservoir pawn at the top
    of its corridor. -/
theorem stuck (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {p : Position}
    (hp : p.board = board H w m l K R) {s : Sq} {pc : Piece} (hs : p.board s = some pc)
    (hkn : ∀ c, s ≠ knightSq H w K c) (hres : ∀ c, s = resSq H R c → R c = l)
    (hK : pc.kind ≠ .K) : V.Stuck p s pc := by
  rw [hp] at hs
  obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hs
  refine stuck_local hN hO.fits d hp hu hu' hv hv' hpc (fun h => hkn d ?_) (fun h => hres d ?_) hK
  · unfold knightSq; rw [← h]
  · unfold InRes at h
    unfold resSq
    rcases hp_inv hpc with ⟨-, -, hvh⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩ |
      ⟨-, hr, -⟩ | ⟨-, hr, -⟩
    · rw [h.1, hvh]
    all_goals exact absurd (by unfold InRes; exact h) hr

theorem notCell_of_blocker {u v : Int} (h : IsBlocker w m u v) : ¬IsCell w m u v := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.1
  · unfold IsCell; omega

theorem notCell_of_rook {u v : Int} (hu : u = 2 * w + 1) (hv : v = 3 * m + 2) :
    ¬IsCell w m u v := by
  subst hu hv; unfold IsCell; omega

/-- **Only the knight, the king and the reservoir pawn can move.** -/
theorem mem_pseudoMoves (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {c : Color} {n : Nat}
    {mv : Move} (h : mv ∈ V.pseudoMoves (racePos H w m l K R c n)) :
    mv ∈ V.officerMoves (board H w m l K R) (knightSq H w K c) ⟨c, .leaper 1 2⟩ ∨
    mv ∈ V.officerMoves (board H w m l K R) (kingSq H w m c) ⟨c, .K⟩ ∨
    (R c < l ∧ mv ∈ V.pawnMoves (racePos H w m l K R c n) (resSq H R c) c) := by
  obtain ⟨s, pc, -, hs, hcol, hm⟩ := V.mem_pseudoMoves h
  have hcas : (racePos H w m l K R c n).castling = ⟨false, false, false, false⟩ := rfl
  obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hs
  have hst := fun hkn hres hk =>
    stuck_local (V := V) hN hO.fits d (p := racePos H w m l K R c n) rfl hu hu' hv hv' hpc hkn
      hres hk
  have hkn : ¬IsCell w m u v → (u, v) ≠ cellSq w (K d) := fun hc hq =>
    hc (by have := cellSq_cell hO.fits.w2 hO.fits.weven (hO.valid d); rw [← hq] at this; exact this)
  simp only [racePos] at hcol
  rcases hp_inv hpc with ⟨rfl, hR, hvh⟩ | ⟨rfl, hr, hc, hq⟩ | ⟨rfl, hr, hB⟩ | ⟨rfl, hr, hB⟩ |
    ⟨rfl, hr, hRu, hRv⟩ | ⟨rfl, hr, hK⟩ | ⟨rfl, hr, hP⟩
  · -- the reservoir pawn
    simp only at hcol
    subst hcol
    have hsq : glob H d u v = resSq H R d := by
      unfold resSq; unfold InRes at hR; rw [hR.1, hvh]
    by_cases hRl : R d < l
    · rcases hm with ⟨-, hm⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
      · right; right; rw [hsq] at hm; exact ⟨hRl, hm⟩
      · exact absurd rfl hk
      · cases hk
    · exfalso
      have hRl' : R d = l := by have := (hO.res d).2; omega
      have hb := cellSq_bounds hO.fits (hO.valid d)
      have := hst (fun h' => by unfold InRes at hR; rw [Prod.mk.injEq] at h'; omega)
        (fun _ => hRl') (by simp)
      simp only [Variant.Stuck, ↓reduceIte] at this
      rcases hm with ⟨-, hm⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
      · rw [V.pawnMoves_eq_nil rfl this.1 this.2] at hm; cases hm
      · exact absurd rfl hk
      · cases hk
  · -- the racing knight
    simp only at hcol
    subst hcol
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · left
      have hsq : glob H d u v = knightSq H w K d := by
        unfold knightSq; rw [← hq]
      rw [← hsq]; exact hm
    · cases hk
  · -- a bishop
    have := hst (hkn hB.1) (fun h' => absurd h' hr) (by simp)
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at this
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · rw [V.officerMoves_eq_nil this] at hm; cases hm
    · cases hk
  · -- a blocking knight
    have := hst (hkn (notCell_of_blocker hB)) (fun h' => absurd h' hr) (by simp)
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at this
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · rw [V.officerMoves_eq_nil this] at hm; cases hm
    · cases hk
  · -- the rook
    have := hst (hkn (notCell_of_rook hRu hRv)) (fun h' => absurd h' hr) (by simp)
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at this
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · rw [V.officerMoves_eq_nil this] at hm; cases hm
    · cases hk
  · -- the king, in the other half
    simp only at hcol
    have hd : d = c.opp := by rw [← hcol, Color.opp_opp]
    subst hd
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨-, hm⟩
    · cases hk
    · right; left
      have hsq : glob H c.opp u v = kingSq H w m c := by
        unfold kingSq; rw [← hK]
      rw [← hsq]
      rw [Color.opp_opp] at hm
      exact hm
    · rw [V.castleMoves_eq_nil hcas] at hm
      cases hm
  · -- a wall pawn
    have := hst (hkn hP.1) (fun h' => absurd h' hr) (by simp)
    simp only [Variant.Stuck, ↓reduceIte] at this
    rcases hm with ⟨-, hm⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
    · rw [V.pawnMoves_eq_nil rfl this.1 this.2] at hm; cases hm
    · exact absurd rfl hk
    · cases hk

/-- **The reservoir pawn's only move** is one square up its corridor (while there is room). -/
theorem res_moves (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {c : Color} {n : Nat}
    (hRl : R c < l) :
    V.pawnMoves (racePos H w m l K R c n) (resSq H R c) c =
      [.push (resSq H R c) (glob H c 0 (R c + 1))] := by
  have hF := hO.fits
  have hR := hO.res c
  have := hF.lH; have := hF.w2; have := hF.wH
  have hσ := pawnDir_cases c
  rw [V.pawnMoves_simple rfl ?_ ?_]
  · have hfwd : ((resSq H R c).1, (resSq H R c).2 + pawnDir c) = glob H c 0 (R c + 1) := by
      unfold resSq; exact glob_fwd H c 0 (R c)
    rw [hfwd]
    have hon : V.onBoard (glob H c 0 (R c + 1)) = true :=
      (onBoard_glob hN c 0 (R c + 1)).mpr (by omega)
    have hemp : (racePos H w m l K R c n).board (glob H c 0 (R c + 1)) = none := by
      simp only [racePos]
      rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
      exact hp_res_empty (by unfold InRes; omega) (by omega)
    rw [ite_eq_left ⟨hon, hemp⟩]
    have hcap : ∀ dx : Int, (dx = -1 ∨ dx = 1) →
        V.pawnCap (racePos H w m l K R c n) (resSq H R c) c dx = [] := by
      intro dx hdx
      unfold Variant.pawnCap
      have e : ((resSq H R c).1 + dx, (resSq H R c).2 + pawnDir c) =
          glob H c (0 + pawnDir c * dx) (R c + 1) := by
        unfold resSq; exact glob_pawn H c 0 (R c) dx
      rw [e]
      have hpd : pawnDir c * dx = 1 ∨ pawnDir c * dx = -1 := by
        rcases hσ with h | h <;> rcases hdx with rfl | rfl <;> rw [h] <;> omega
      rcases hpd with hpd | hpd <;> rw [hpd]
      · have hb : (racePos H w m l K R c n).board (glob H c (0 + 1) (R c + 1)) = some ⟨c, .P⟩ := by
          simp only [racePos]
          rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
          exact hp_pawn (pawn_left hF.w2 (Or.inr rfl)) (by unfold InRes; omega)
        rw [hb]
        simp
      · have hoff : V.onBoard (glob H c (0 + -1) (R c + 1)) = false := by
          cases h : V.onBoard (glob H c (0 + -1) (R c + 1)) with
          | false => rfl
          | true => rw [onBoard_glob hN] at h; omega
        rw [hoff]
        rfl
    rw [hcap (-1) (Or.inl rfl), hcap 1 (Or.inr rfl)]
    rfl
  · unfold resSq Variant.startRank
    cases c <;> simp only [glob] <;> omega
  · unfold resSq Variant.promoRank
    cases c <;> simp only [glob, pawnDir] <;> omega

/-- The global step between two squares of a half is the local step, turned by the half. -/
theorem glob_sub (H : Int) (d : Color) (u v u' v' : Int) :
    (glob H d u' v').1 - (glob H d u v).1 = pawnDir d * (u' - u) ∧
      (glob H d u' v').2 - (glob H d u v).2 = pawnDir d * (v' - v) := by
  cases d <;> simp only [glob, pawnDir] <;> omega

theorem kstep_turn {e1 e2 : Int} (h : KStep e1 e2) (d : Color) :
    KStep (pawnDir d * e1) (pawnDir d * e2) := by
  unfold KStep at h ⊢
  rcases pawnDir_cases d with hd | hd <;> rw [hd] <;> omega

/-- A step to the cell `k'` of `c`'s route, a knight's leap away, is a move of `c`'s knight
    when that cell is empty. -/
theorem knight_step_mem (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    {k' : Int × Int} (hk' : Valid w m k') (hne : k' ≠ K c)
    (hs : KStep ((cellSq w k').1 - (cellSq w (K c)).1) ((cellSq w k').2 - (cellSq w (K c)).2)) :
    Move.step (knightSq H w K c) (cellG H w c k') ∈
      V.officerMoves (board H w m l K R) (knightSq H w K c) ⟨c, .leaper 1 2⟩ := by
  have hF := hO.fits
  have hb := cellSq_bounds hF hk'
  have := hF.wH; have := hF.mH
  obtain ⟨n, hn⟩ : ∃ n, V.leaperCap 2 = n + 1 := ⟨V.leaperCap 2 - 1, by
    have := leaperCap_pos V 2; omega⟩
  apply (V.mem_officerMoves_iff).mpr
  refine ⟨1, 2, V.leaperCap 2, by simp [Variant.atoms],
    ((cellG H w c k').1 - (knightSq H w K c).1, (cellG H w c k').2 - (knightSq H w K c).2), ?_,
    cellG H w c k', ?_, fun q hq => ?_, rfl⟩
  · rw [mem_d4Orbit_iff]
    obtain ⟨g1, g2⟩ := glob_sub H c (cellSq w (K c)).1 (cellSq w (K c)).2 (cellSq w k').1
      (cellSq w k').2
    unfold cellG knightSq
    rw [g1, g2]
    exact d4_of_kstep (kstep_turn hs c)
  · rw [hn]
    exact V.step_mem_walk ((onBoard_glob hN _ _ _).mpr (by omega))
  · rw [board_cell_empty hF c hk' hne (hO.valid c)] at hq
    cases hq

/-- **The knight moves one cell at a time:** short of the mating cell, `c`'s knight can only
    step to the next or the previous cell of its route, however far the variant lets a knight
    ride. -/
theorem knight_moves (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    (hM : K c ≠ mateCell w m) {mv : Move} :
    mv ∈ V.officerMoves (board H w m l K R) (knightSq H w K c) ⟨c, .leaper 1 2⟩ ↔
      mv = .step (knightSq H w K c) (cellG H w c (next w (K c))) ∨
      (K c ≠ (0, 0) ∧ mv = .step (knightSq H w K c) (cellG H w c (prev w (K c)))) := by
  have hF := hO.fits
  have hk := hO.valid c
  have hw := hF.w2; have he := hF.weven; have hm := hF.modd; have hmH := hF.mH
  have hwH := hF.wH
  have hb := cellSq_bounds hF hk
  constructor
  · intro hmv
    obtain ⟨a, b, cap, hatom, e, he', t, ht, hcol, rfl⟩ := (V.mem_officerMoves_iff).mp hmv
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, rfl⟩ := hatom
    have hl := kstep_of_d4 (local_dir he' c)
    obtain ⟨n, hn⟩ : ∃ n, V.leaperCap 2 = n + 1 := ⟨V.leaperCap 2 - 1, by
      have := leaperCap_pos V 2; omega⟩
    rw [hn] at ht
    unfold knightSq at ht
    rw [V.mem_walk_succ, glob_add] at ht
    generalize hE1 : pawnDir c * e.1 = e1 at hl ht
    generalize hE2 : pawnDir c * e.2 = e2 at hl ht
    obtain ⟨f1, f2, f3, f4⟩ := leap_facts hw he hm hk hl
    -- the first square of the leap is an empty cell, the next or the previous one
    have first : ∀ (hq : halfPiece c w m l (K c) (R c) ((cellSq w (K c)).1 + e1)
        ((cellSq w (K c)).2 + e2) = none), ∃ k', Valid w m k' ∧
        cellSq w k' = ((cellSq w (K c)).1 + e1, (cellSq w (K c)).2 + e2) ∧
        (k' = next w (K c) ∨ (K c ≠ (0, 0) ∧ k' = prev w (K c))) := by
      intro hq
      rcases hp_none_iff.mp hq with ⟨hr, -⟩ | ⟨-, hc, -⟩
      · unfold InRes at hr; omega
      · obtain ⟨k', hk', hq'⟩ := cell_cellSq hw he hc
        refine ⟨k', hk', hq', ?_⟩
        have hs : KStep ((cellSq w k').1 - (cellSq w (K c)).1)
            ((cellSq w k').2 - (cellSq w (K c)).2) := by
          rw [hq']
          have h1 : (cellSq w (K c)).1 + e1 - (cellSq w (K c)).1 = e1 := by omega
          have h2 : (cellSq w (K c)).2 + e2 - (cellSq w (K c)).2 = e2 := by omega
          simp only [h1, h2]; exact hl
        rcases knight_adj hw he hk hk' hs with h' | h'
        · exact Or.inl h'
        · refine Or.inr ⟨fun h0 => ?_, h'⟩
          rw [h', h0] at hk'
          simp [prev, Valid] at hk'
    obtain ⟨hon1, ht | ⟨hnone1, ht⟩⟩ := ht
    · -- the walk ends on the first square
      subst ht
      rw [onBoard_glob hN] at hon1
      have hbd := board_glob (H := H) (w := w) (m := m) (l := l) (K := K) (R := R) c
        (u := (cellSq w (K c)).1 + e1) (v := (cellSq w (K c)).2 + e2) (by omega) (by omega)
        (by omega) (by omega)
      cases hq : halfPiece c w m l (K c) (R c) ((cellSq w (K c)).1 + e1) ((cellSq w (K c)).2 + e2)
        with
      | some q =>
        exfalso
        rw [hq] at hbd
        have hc' := hcol q hbd
        rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hK'⟩ |
          ⟨rfl, -⟩
        all_goals first | exact hc' rfl | exact hM (f4 hK')
      | none =>
        obtain ⟨k', hk', hq', h'⟩ := first hq
        rcases h' with rfl | ⟨h0, rfl⟩
        · left; unfold cellG; rw [hq']
        · right; exact ⟨h0, by unfold cellG; rw [hq']⟩
    · -- past an empty first square, the walk stops on one of the knight's own pieces
      exfalso
      rw [onBoard_glob hN] at hon1
      rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone1
      obtain ⟨k', hk', hq', h'⟩ := first hnone1
      cases n with
      | zero => simp [Variant.walk] at ht
      | succ n =>
        rw [V.mem_walk_succ, glob_add, hE1, hE2] at ht
        have hbey : ¬IsCell w m ((cellSq w (K c)).1 + e1 + e1) ((cellSq w (K c)).2 + e2 + e2) ∧
            ((cellSq w (K c)).1 + e1 + e1, (cellSq w (K c)).2 + e2 + e2) ≠ kingLoc w m ∧
            1 ≤ (cellSq w (K c)).1 + e1 + e1 ∧ 0 ≤ (cellSq w (K c)).2 + e2 + e2 ∧
            (cellSq w (K c)).2 + e2 + e2 ≤ 3 * m + 4 := by
          have e1' : (cellSq w (K c)).1 + e1 + e1 = 2 * (cellSq w k').1 - (cellSq w (K c)).1 := by
            rw [hq']; omega
          have e2' : (cellSq w (K c)).2 + e2 + e2 = 2 * (cellSq w k').2 - (cellSq w (K c)).2 := by
            rw [hq']; omega
          rw [e1', e2']
          rcases h' with rfl | ⟨h0, rfl⟩
          · exact beyond_next hw he hm hk hM
          · exact beyond_prev hw he hm hk h0
        obtain ⟨g1, g2, g3, g4, g5⟩ := hbey
        obtain ⟨hon2, ht | ⟨hnone2, -⟩⟩ := ht
        · subst ht
          rw [onBoard_glob hN] at hon2
          obtain ⟨q, hq, hqc⟩ := hp_own (c := c) (k := K c) (h := R c) (l := l)
            (Or.inl (by unfold InRes; omega)) (Or.inl g1) g2
          rw [← board_glob (H := H) (w := w) (m := m) (l := l) (K := K) (R := R) c (by omega)
            (by omega) (by omega) (by omega)] at hq
          exact hcol q hq hqc
        · rw [onBoard_glob hN] at hon2
          rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone2
          rcases hp_none_iff.mp hnone2 with ⟨hr, -⟩ | ⟨-, hc, -⟩
          · unfold InRes at hr; omega
          · exact g1 hc
  · rintro (rfl | ⟨h0, rfl⟩)
    · exact knight_step_mem hN hO c (next_valid hk hM) (next_ne _) (step_next hw he hk hM)
    · exact knight_step_mem hN hO c (prev_valid hk h0) (prev_ne _) (step_prev hw he hk h0)

/-- **Where the knight's walks go:** onto the next or previous cell of its route (empty), or
    onto one of its own pieces, where the walk stops. -/
theorem knight_walk (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    (hM : K c ≠ mateCell w m) {e : Sq} (he' : e ∈ d4Orbit 1 2) {cap : Nat} {t : Sq}
    (ht : t ∈ V.walk (board H w m l K R) e (knightSq H w K c) cap) :
    (board H w m l K R t = none ∧ (t = cellG H w c (next w (K c)) ∨
      (K c ≠ (0, 0) ∧ t = cellG H w c (prev w (K c))))) ∨
    (∃ q, board H w m l K R t = some q ∧ q.color = c) := by
  have hF := hO.fits
  have hk := hO.valid c
  have hw := hF.w2; have he := hF.weven; have hm := hF.modd; have hmH := hF.mH
  have hwH := hF.wH
  have hb := cellSq_bounds hF hk
  have hl := kstep_of_d4 (local_dir he' c)
  cases cap with
  | zero => simp [Variant.walk] at ht
  | succ n =>
  unfold knightSq at ht
  rw [V.mem_walk_succ, glob_add] at ht
  generalize hE1 : pawnDir c * e.1 = e1 at hl ht
  generalize hE2 : pawnDir c * e.2 = e2 at hl ht
  obtain ⟨f1, f2, f3, f4⟩ := leap_facts hw he hm hk hl
  have first : ∀ (hq : halfPiece c w m l (K c) (R c) ((cellSq w (K c)).1 + e1)
      ((cellSq w (K c)).2 + e2) = none), ∃ k', Valid w m k' ∧
      cellSq w k' = ((cellSq w (K c)).1 + e1, (cellSq w (K c)).2 + e2) ∧
      (k' = next w (K c) ∨ (K c ≠ (0, 0) ∧ k' = prev w (K c))) := by
    intro hq
    rcases hp_none_iff.mp hq with ⟨hr, -⟩ | ⟨-, hc, -⟩
    · unfold InRes at hr; omega
    · obtain ⟨k', hk', hq'⟩ := cell_cellSq hw he hc
      refine ⟨k', hk', hq', ?_⟩
      have hs : KStep ((cellSq w k').1 - (cellSq w (K c)).1)
          ((cellSq w k').2 - (cellSq w (K c)).2) := by
        rw [hq']
        have h1 : (cellSq w (K c)).1 + e1 - (cellSq w (K c)).1 = e1 := by omega
        have h2 : (cellSq w (K c)).2 + e2 - (cellSq w (K c)).2 = e2 := by omega
        simp only [h1, h2]; exact hl
      rcases knight_adj hw he hk hk' hs with h' | h'
      · exact Or.inl h'
      · refine Or.inr ⟨fun h0 => ?_, h'⟩
        rw [h', h0] at hk'
        simp [prev, Valid] at hk'
  obtain ⟨hon1, ht | ⟨hnone1, ht⟩⟩ := ht
  · subst ht
    rw [onBoard_glob hN] at hon1
    rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
    cases hq : halfPiece c w m l (K c) (R c) ((cellSq w (K c)).1 + e1) ((cellSq w (K c)).2 + e2)
      with
    | some q =>
      right
      refine ⟨q, rfl, ?_⟩
      rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hK'⟩ |
        ⟨rfl, -⟩
      all_goals first | rfl | exact absurd (f4 hK') hM
    | none =>
      left
      obtain ⟨k', hk', hq', h'⟩ := first hq
      refine ⟨rfl, ?_⟩
      rcases h' with rfl | ⟨h0, rfl⟩
      · left; unfold cellG; rw [hq']
      · right; exact ⟨h0, by unfold cellG; rw [hq']⟩
  · rw [onBoard_glob hN] at hon1
    rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone1
    obtain ⟨k', hk', hq', h'⟩ := first hnone1
    cases n with
    | zero => simp [Variant.walk] at ht
    | succ n =>
      rw [V.mem_walk_succ, glob_add, hE1, hE2] at ht
      have hbey : ¬IsCell w m ((cellSq w (K c)).1 + e1 + e1) ((cellSq w (K c)).2 + e2 + e2) ∧
          ((cellSq w (K c)).1 + e1 + e1, (cellSq w (K c)).2 + e2 + e2) ≠ kingLoc w m ∧
          1 ≤ (cellSq w (K c)).1 + e1 + e1 ∧ 0 ≤ (cellSq w (K c)).2 + e2 + e2 ∧
          (cellSq w (K c)).2 + e2 + e2 ≤ 3 * m + 4 := by
        have e1' : (cellSq w (K c)).1 + e1 + e1 = 2 * (cellSq w k').1 - (cellSq w (K c)).1 := by
          rw [hq']; omega
        have e2' : (cellSq w (K c)).2 + e2 + e2 = 2 * (cellSq w k').2 - (cellSq w (K c)).2 := by
          rw [hq']; omega
        rw [e1', e2']
        rcases h' with rfl | ⟨h0, rfl⟩
        · exact beyond_next hw he hm hk hM
        · exact beyond_prev hw he hm hk h0
      obtain ⟨g1, g2, g3, g4, g5⟩ := hbey
      obtain ⟨hon2, ht | ⟨hnone2, -⟩⟩ := ht
      · subst ht
        right
        exact board_own hF c (by omega) (by omega) (Or.inl (by unfold InRes; omega)) (Or.inl g1) g2
          |>.resolve_left (by
            rw [onBoard_glob hN] at hon2
            rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
            intro h0
            rcases hp_none_iff.mp h0 with ⟨hr, -⟩ | ⟨-, hc, -⟩
            · unfold InRes at hr; omega
            · exact g1 hc)
      · exfalso
        rw [onBoard_glob hN] at hon2
        rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone2
        rcases hp_none_iff.mp hnone2 with ⟨hr, -⟩ | ⟨-, hc, -⟩
        · unfold InRes at hr; omega
        · exact g1 hc

/-! ### The kings cannot move -/

/-- **Every king move walks into an attack** by a pawn of the half that hosts the king. -/
theorem king_move_check (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {c : Color}
    {p : Position} (hp : p.board = board H w m l K R) {mv : Move}
    (hm : mv ∈ V.officerMoves (board H w m l K R) (kingSq H w m c) ⟨c, .K⟩) :
    V.inCheck (V.play p mv).board c = true := by
  have hF := hO.fits
  have hw := hF.w2; have hmo := hF.modd; have hmH := hF.mH; have hwH := hF.wH; have hm1 := hF.m1
  obtain ⟨e, he, rfl, hon, hcol⟩ := V.king_steps hm
  have hbK0 := board_kingSq (K := K) (R := R) hF c
  have hK : kingSq H w m c = glob H c.opp (2 * w + 2) (3 * m + 3) := rfl
  have he' : (pawnDir c.opp * e.1, pawnDir c.opp * e.2) ∈ d4Raw 0 1 ∨
      (pawnDir c.opp * e.1, pawnDir c.opp * e.2) ∈ d4Raw 1 1 := by
    rcases he with he | he
    · exact Or.inl (local_dir he c.opp)
    · exact Or.inr (local_dir he c.opp)
  rw [hK] at hbK0
  rw [hK, glob_add] at hon hcol ⊢
  generalize pawnDir c.opp * e.1 = e1 at he' hon hcol ⊢
  generalize pawnDir c.opp * e.2 = e2 at he' hon hcol ⊢
  have he'' : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
      ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1)) := by
    simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he'
    omega
  have hon' := (onBoard_glob hN _ _ _).mp hon
  obtain ⟨f, hf, hw1, hw2, hw3⟩ := king_witness (l := l) hw hmo he''
  simp only [ne_eq, Prod.mk.injEq] at hw3
  have htK : glob H c.opp (2 * w + 2 + e1) (3 * m + 3 + e2) ≠
      glob H c.opp (2 * w + 2) (3 * m + 3) := by
    intro h; have := glob_inj h; omega
  rw [V.play_step_board, hp, hbK0]
  rw [V.inCheck_eq hon (Board.set_same _ _ _)]
  · have hws_on : V.onBoard (glob H c.opp (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1)) = true :=
      (onBoard_glob hN _ _ _).mpr (by omega)
    have hwst : glob H c.opp (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1) ≠
        glob H c.opp (2 * w + 2 + e1) (3 * m + 3 + e2) := by
      intro h; have := glob_inj h; omega
    have hwsK : glob H c.opp (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1) ≠
        glob H c.opp (2 * w + 2) (3 * m + 3) := by
      intro h; have := glob_inj h; omega
    have hbws : board H w m l K R (glob H c.opp (2 * w + 2 + e1 + f) (3 * m + 3 + e2 - 1)) =
        some ⟨c.opp, .P⟩ := by
      rw [board_glob c.opp (by omega) (by omega) (by omega) (by omega)]
      exact hp_pawn hw1 hw2
    apply V.attacked_of hws_on (pc := ⟨c.opp, .P⟩)
    · rw [Board.set_ne _ _ hwst, Board.set_ne _ _ hwsK, hbws]
    · rfl
    · rw [pawn_attacks_glob]
      omega
  · intro s _ hs
    by_cases hst : s = glob H c.opp (2 * w + 2 + e1) (3 * m + 3 + e2)
    · exact hst
    · rw [Board.set_ne _ _ hst] at hs
      by_cases hsK : s = glob H c.opp (2 * w + 2) (3 * m + 3)
      · rw [hsK, Board.set_same] at hs
        cases hs
      · rw [Board.set_ne _ _ hsK] at hs
        exact absurd (board_king_unique hs) (by rw [hK]; exact hsK)

/-! ### Check -/

/-- **A half attacks only its own squares:** while its knight is short of the mating cell,
    every piece of a half attacks only empty squares and its own pieces. -/
theorem half_attacks (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    (hM : K c ≠ mateCell w m) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H) (hv : 0 ≤ v)
    (hv' : v < H) {pc : Piece} (hpc : halfPiece c w m l (K c) (R c) u v = some pc)
    (hcol : pc.color = c) {t : Sq}
    (ha : V.attacksFrom (board H w m l K R) (glob H c u v) pc t = true) :
    board H w m l K R t = none ∨ ∃ q, board H w m l K R t = some q ∧ q.color = c := by
  have hF := hO.fits
  have hkn : ¬IsCell w m u v → (u, v) ≠ cellSq w (K c) := fun hc hq =>
    hc (by have := cellSq_cell hF.w2 hF.weven (hO.valid c); rw [← hq] at this; exact this)
  have hst := fun hkn hres hk => stuck_local (V := V) hN hF c
    (p := racePos H w m l K R c 0) rfl hu hu' hv hv' hpc hkn hres hk
  -- the blocked officers attack only their first squares, which hold their own pieces
  have blocked : pc.kind ≠ .P → pc.kind ≠ .K → (u, v) ≠ cellSq w (K c) → ¬InRes l u v →
      board H w m l K R t = none ∨ ∃ q, board H w m l K R t = some q ∧ q.color = c := by
    intro hP hK hq hr
    have h := hst hq (fun h => absurd h hr) hK
    simp only [Variant.Stuck, hP, ↓reduceIte] at h
    obtain ⟨a, b, cap, hatom, e, he, rfl, hon⟩ := V.attacks_of_blocked hP
      (fun a b cap h' e he hon => by
        obtain ⟨q, hq, -⟩ := h a b cap h' e he hon
        intro h''; exact absurd (hq.symm.trans h'') (by simp)) ha
    obtain ⟨q, hq, hqc⟩ := h a b cap hatom e he hon
    exact Or.inr ⟨q, hq, by rw [hqc, hcol]⟩
  -- a pawn attacks its forward diagonals
  have pawn : pc = ⟨c, .P⟩ → (∀ dx : Int, (dx = -1 ∨ dx = 1) →
      ∀ q, board H w m l K R ((glob H c u v).1 + dx, (glob H c u v).2 + pawnDir c) = some q →
        q.color = c) →
      board H w m l K R t = none ∨ ∃ q, board H w m l K R t = some q ∧ q.color = c := by
    rintro rfl hdiag
    simp only [Variant.attacksFrom, decide_eq_true_eq] at ha
    obtain ⟨t1, t2⟩ := t
    obtain ⟨ht2, ht1⟩ := ha
    simp only at ht2 ht1
    subst ht2
    cases hbt : board H w m l K R (t1, (glob H c u v).2 + pawnDir c) with
    | none => exact Or.inl rfl
    | some q =>
      refine Or.inr ⟨q, rfl, ?_⟩
      rcases ht1 with rfl | rfl
      · exact hdiag 1 (Or.inr rfl) q hbt
      · rw [show (glob H c u v).1 - 1 = (glob H c u v).1 + -1 by omega] at hbt
        exact hdiag (-1) (Or.inl rfl) q hbt
  rcases hp_inv hpc with ⟨rfl, hR, hvh⟩ | ⟨rfl, hr, hc, hq⟩ | ⟨rfl, hr, hB⟩ | ⟨rfl, hr, hB⟩ |
    ⟨rfl, hr, hRu, hRv⟩ | ⟨rfl, -⟩ | ⟨rfl, hr, hP⟩
  · -- the reservoir pawn: its diagonals are a wall pawn and the board's edge
    apply pawn rfl
    intro dx hdx q hq
    unfold InRes at hR
    obtain ⟨rfl, -, -⟩ := hR
    have := hF.lH; have := hF.w2; have := (hO.res c).2
    rw [glob_pawn] at hq
    have hσ := pawnDir_cases c
    have hpd : pawnDir c * dx = 1 ∨ pawnDir c * dx = -1 := by
      rcases hσ with h | h <;> rcases hdx with rfl | rfl <;> rw [h] <;> omega
    rcases hpd with hpd | hpd <;> rw [hpd] at hq
    · rw [board_glob c (by omega) (by omega) (by omega) (by omega),
        hp_pawn (u := 0 + 1) (pawn_left hF.w2 (Or.inr rfl)) (by unfold InRes; omega)] at hq
      cases hq; rfl
    · rw [board_glob_off c (by omega)] at hq
      cases hq
  · -- the knight
    have hsq : glob H c u v = knightSq H w K c := by unfold knightSq; rw [← hq]
    rw [hsq] at ha
    obtain ⟨a, b, cap, hatom, e, he, ht⟩ := (V.attacksFrom_officer (by simp)).mp ha
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, rfl⟩ := hatom
    rcases knight_walk hN hO c hM he ht with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · exact blocked (by simp) (by simp) (hkn hB.1) hr
  · exact blocked (by simp) (by simp) (hkn (notCell_of_blocker hB)) hr
  · exact blocked (by simp) (by simp) (hkn (notCell_of_rook hRu hRv)) hr
  · exact absurd hcol (Color.opp_ne c)
  · apply pawn rfl
    have h := hst (hkn hP.1) (fun h => absurd h hr) (by simp)
    simp only [Variant.Stuck, ↓reduceIte] at h
    exact h.2

/-- **No check while the knights race:** while `c`'s knight is short of the mating cell,
    nothing of `c`'s attacks the enemy king. -/
theorem no_check (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    (hM : K c ≠ mateCell w m) :
    V.attacked (board H w m l K R) (kingSq H w m c.opp) c = false := by
  have hF := hO.fits
  apply V.attacked_eq_false
  intro s pc _ hbs hcol
  cases ha : V.attacksFrom (board H w m l K R) s pc (kingSq H w m c.opp) with
  | false => rfl
  | true =>
    exfalso
    have hK : board H w m l K R (kingSq H w m c.opp) = some ⟨c.opp, .K⟩ := board_kingSq hF c.opp
    obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hbs
    by_cases hdc : d = c
    · subst hdc
      rcases half_attacks hN hO d hM hu hu' hv hv' hpc hcol ha with h | ⟨q, hq, hqc⟩
      · rw [hK] at h; cases h
      · rw [hK] at hq; cases hq; exact Color.opp_ne _ hqc
    · have hd : d = c.opp := by cases d <;> cases c <;> first | rfl | exact absurd rfl hdc
      subst hd
      rcases hp_inv hpc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, hKl⟩ |
        ⟨rfl, -⟩
      all_goals try exact Color.opp_ne c hcol
      -- `c`'s own king, in the other half: it attacks only its neighbours there
      obtain ⟨e, he, ht⟩ := V.attacks_king ha
      have hb := dir_bound he c.opp
      have := hF.m1
      rw [glob_add, glob_flip H c.opp] at ht
      unfold kingSq at ht
      rw [Color.opp_opp] at ht
      simp only [kingLoc, Prod.mk.injEq] at hKl ht
      have := (glob_inj ht).2
      omega

/-- **The knight on the mating cell checks.** -/
theorem check_arrived (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color)
    (hM : K c = mateCell w m) :
    V.attacked (board H w m l K R) (kingSq H w m c.opp) c = true := by
  have hF := hO.fits
  have hb := cellSq_bounds hF (hO.valid c)
  have := hF.wH; have := hF.mH
  apply V.attacked_of (s := knightSq H w K c) (pc := ⟨c, .leaper 1 2⟩)
    ((onBoard_glob hN _ _ _).mpr (by omega)) (board_knight hF c (hO.valid c)) rfl
  apply (V.attacksFrom_officer (by simp)).mpr
  obtain ⟨n, hn⟩ : ∃ n, V.leaperCap 2 = n + 1 := ⟨V.leaperCap 2 - 1, by
    have := leaperCap_pos V 2; omega⟩
  refine ⟨1, 2, V.leaperCap 2, by simp [Variant.atoms],
    ((kingSq H w m c.opp).1 - (knightSq H w K c).1, (kingSq H w m c.opp).2 - (knightSq H w K c).2),
    ?_, ?_⟩
  · rw [mem_d4Orbit_iff]
    have hml := mate_leap (w := w) hF.modd
    unfold kingSq knightSq
    rw [Color.opp_opp, hM, ← hml]
    obtain ⟨g1, g2⟩ := glob_sub H c (cellSq w (mateCell w m)).1 (cellSq w (mateCell w m)).2
      ((cellSq w (mateCell w m)).1 + -1) ((cellSq w (mateCell w m)).2 + 2)
    rw [g1, g2]
    exact d4_of_kstep (kstep_turn (by unfold KStep; omega) c)
  · rw [hn]
    apply V.step_mem_walk
    unfold kingSq kingLoc
    exact (onBoard_glob hN _ _ _).mpr (by have := hF.w2; have := hF.m1; omega)

/-- Each side has exactly one king, so `c` is in check exactly when its king's square is
    attacked. -/
theorem inCheck_race (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) (c : Color) :
    V.inCheck (board H w m l K R) c = V.attacked (board H w m l K R) (kingSq H w m c) c.opp := by
  have hF := hO.fits
  apply V.inCheck_eq _ (board_kingSq hF c)
  · intro s _ hs
    exact board_king_unique hs
  · have := hF.w2; have := hF.m1; have := hF.mH; have := hF.wH
    unfold kingSq kingLoc
    exact (onBoard_glob hN _ _ _).mpr (by omega)

end moves

/-! ## Playing the race -/

/-- Move `c`'s knight to cell `k`, or its reservoir pawn to row `h`. -/
def setK (K : Color → Int × Int) (c : Color) (k : Int × Int) : Color → Int × Int :=
  fun d => if d = c then k else K d

def setR (R : Color → Int) (c : Color) (h : Int) : Color → Int := fun d => if d = c then h else R d

@[simp] theorem setK_self (K : Color → Int × Int) (c : Color) (k : Int × Int) :
    setK K c k c = k := by simp [setK]

@[simp] theorem setK_opp (K : Color → Int × Int) (c : Color) (k : Int × Int) :
    setK K c k c.opp = K c.opp := by simp [setK, Color.opp_ne]

@[simp] theorem setR_self (R : Color → Int) (c : Color) (h : Int) : setR R c h c = h := by
  simp [setR]

@[simp] theorem setR_opp (R : Color → Int) (c : Color) (h : Int) : setR R c h c.opp = R c.opp := by
  simp [setR, Color.opp_ne]

theorem halfPiece_congr_k {c : Color} {w m l : Int} {k k' : Int × Int} {h u v : Int}
    (hk : (u, v) ≠ cellSq w k) (hk' : (u, v) ≠ cellSq w k') :
    halfPiece c w m l k h u v = halfPiece c w m l k' h u v := by
  unfold halfPiece
  by_cases hr : InRes l u v
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    cases tag w m u v <;> simp only [hk, hk', ↓reduceIte]

theorem halfPiece_congr_h {c : Color} {w m l : Int} {k : Int × Int} {h h' u v : Int}
    (hh : ¬(InRes l u v ∧ (v = h ∨ v = h'))) :
    halfPiece c w m l k h u v = halfPiece c w m l k h' u v := by
  unfold halfPiece
  by_cases hr : InRes l u v
  · rw [ite_eq_left hr, ite_eq_left hr]
    rw [ite_eq_right (fun h1 => hh ⟨hr, Or.inl h1⟩), ite_eq_right (fun h1 => hh ⟨hr, Or.inr h1⟩)]
  · rw [ite_eq_right hr, ite_eq_right hr]

section play

variable {V : Variant} {H w m l : Int} {K : Color → Int × Int} {R : Color → Int}

theorem ok_setK (hO : Ok H w m l K R) {c : Color} {k : Int × Int} (hk : Valid w m k) :
    Ok H w m l (setK K c k) R :=
  ⟨hO.fits, fun d => by rcases color_cases c d with rfl | rfl <;> simp [hk, hO.valid], hO.res⟩

theorem ok_setR (hO : Ok H w m l K R) {c : Color} (hR : R c < l) :
    Ok H w m l K (setR R c (R c + 1)) :=
  ⟨hO.fits, hO.valid, fun d => by
    rcases color_cases c d with h | h
    · rw [h, setR_self]; have := hO.res c; omega
    · rw [h, setR_opp]; exact hO.res c.opp⟩

/-- Moving `c`'s knight changes the board only on the two cells involved. -/
theorem board_setK_ne {c : Color} {k : Int × Int} {x : Sq} (hf : x ≠ knightSq H w K c)
    (ht : x ≠ cellG H w c k) : board H w m l (setK K c k) R x = board H w m l K R x := by
  obtain ⟨u, v, rfl⟩ := glob_surj H c x
  by_cases hon : 0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H
  · by_cases hv : 0 ≤ v
    · rw [board_glob c hon.1 hon.2.1 hv hon.2.2.2, board_glob c hon.1 hon.2.1 hv hon.2.2.2,
        setK_self]
      apply halfPiece_congr_k
      · intro h; apply ht; unfold cellG; rw [← h]
      · intro h; apply hf; unfold knightSq; rw [← h]
    · rw [board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega),
        board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega), setK_opp]
  · rw [board_glob_off c hon, board_glob_off c hon]

/-- Pushing `c`'s reservoir pawn changes the board only on the two squares involved. -/
theorem board_setR_ne {c : Color} {h' : Int} {x : Sq} (hf : x ≠ resSq H R c)
    (ht : x ≠ glob H c 0 h') : board H w m l K (setR R c h') x = board H w m l K R x := by
  obtain ⟨u, v, rfl⟩ := glob_surj H c x
  by_cases hon : 0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H
  · by_cases hv : 0 ≤ v
    · rw [board_glob c hon.1 hon.2.1 hv hon.2.2.2, board_glob c hon.1 hon.2.1 hv hon.2.2.2,
        setR_self]
      apply halfPiece_congr_h
      rintro ⟨hr, hvh | hvh⟩
      · apply ht; unfold InRes at hr; rw [hr.1, hvh]
      · apply hf; unfold resSq; unfold InRes at hr; rw [hr.1, hvh]
    · rw [board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega),
        board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega), setR_opp]
  · rw [board_glob_off c hon, board_glob_off c hon]

/-- **Playing a knight step** gives the race position with the knight one cell on (or back),
    the other side to move, and the clock one tick on. -/
theorem play_knight (hO : Ok H w m l K R) {c : Color} {n : Nat} {k : Int × Int}
    (hk : Valid w m k) (hne : k ≠ K c) :
    V.play (racePos H w m l K R c n) (.step (knightSq H w K c) (cellG H w c k)) =
      racePos H w m l (setK K c k) R c.opp (n + 1) := by
  have hF := hO.fits
  have hq := board_knight (K := K) (R := R) hF c (hO.valid c)
  have he := board_cell_empty (K := K) (R := R) hF c hk hne (hO.valid c)
  have hne' : cellG H w c k ≠ knightSq H w K c := by
    intro h
    unfold cellG knightSq at h
    have := glob_inj h
    exact hne (cellSq_inj hF.w2 hk (hO.valid c) (Prod.ext this.1 this.2))
  simp only [Variant.play, Variant.finish, racePos, hq, he, Variant.isKindAt, Option.isSome_none,
    Bool.or_false, V.updateCastling_none, Position.mk.injEq, and_true, true_and]
  constructor
  · funext x
    by_cases hxt : x = cellG H w c k
    · rw [hxt, Board.set_same]
      have : cellG H w c k = knightSq H w (setK K c k) c := by simp [knightSq, cellG]
      rw [this, board_knight hF c (by simpa using hk)]
    · rw [Board.set_ne _ _ hxt]
      by_cases hxf : x = knightSq H w K c
      · rw [hxf, Board.set_same]
        have : knightSq H w K c = cellG H w c (K c) := rfl
        rw [this, board_cell_empty hF c (hO.valid c) (by simpa using hne.symm) (by simpa using hk)]
      · rw [Board.set_ne _ _ hxf, board_setK_ne hxf hxt]
  · simp

/-- **Pushing the reservoir pawn** gives the race position with the pawn one row up, the other
    side to move, and the clock reset. -/
theorem play_push (hO : Ok H w m l K R) {c : Color} {n : Nat} (hRl : R c < l) :
    V.play (racePos H w m l K R c n) (.push (resSq H R c) (glob H c 0 (R c + 1))) =
      racePos H w m l K (setR R c (R c + 1)) c.opp 0 := by
  have hF := hO.fits
  have hR := hO.res c
  have := hF.lH; have := hF.w2; have := hF.wH
  have hq := board_res (K := K) hF c hR
  have he : board H w m l K R (glob H c 0 (R c + 1)) = none := by
    rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
    exact hp_res_empty (by unfold InRes; omega) (by omega)
  have hne : glob H c 0 (R c + 1) ≠ resSq H R c := by
    intro h; unfold resSq at h; have := glob_inj h; omega
  have hep : Variant.epTrailOf (resSq H R c) (glob H c 0 (R c + 1)) = none := by
    unfold Variant.epTrailOf resSq
    have h1 := (glob_sub H c 0 (R c) 0 (R c + 1)).2
    have h2 : (glob H c 0 (R c + 1)).2 - (glob H c 0 (R c)).2 = 1 ∨
        (glob H c 0 (R c + 1)).2 - (glob H c 0 (R c)).2 = -1 := by
      rcases pawnDir_cases c with h | h <;> rw [h1, h] <;> omega
    simp only
    rcases h2 with h2 | h2 <;> rw [h2] <;> exact ite_eq_right (by decide)
  simp only [Variant.play, Variant.finish, racePos, hq, hep, Variant.isKindAt, Bool.true_or,
    ↓reduceIte, V.updateCastling_none, Position.mk.injEq, and_true, true_and, decide_true]
  funext x
  by_cases hxt : x = glob H c 0 (R c + 1)
  · rw [hxt, Board.set_same]
    have : glob H c 0 (R c + 1) = resSq H (setR R c (R c + 1)) c := by simp [resSq]
    rw [this, board_res hF c (by simp only [setR_self]; omega)]
  · rw [Board.set_ne _ _ hxt]
    by_cases hxf : x = resSq H R c
    · rw [hxf, Board.set_same]
      have : resSq H R c = glob H c 0 (R c) := rfl
      rw [this, board_glob c (by omega) (by omega) (by omega) (by omega), setR_self]
      exact (hp_res_empty (by unfold InRes; omega) (by omega)).symm
    · rw [Board.set_ne _ _ hxf, board_setR_ne hxf hxt]

/-- **The legal moves of the race:** while neither knight has arrived, the side to move has
    exactly its knight's step on, its step back (none from the first cell) and its reservoir
    push (while there is room). -/
theorem mem_legalMoves (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {c : Color} {n : Nat}
    (hM : ∀ d, K d ≠ mateCell w m) {mv : Move} :
    mv ∈ V.legalMoves (racePos H w m l K R c n) ↔
      mv = .step (knightSq H w K c) (cellG H w c (next w (K c))) ∨
      (K c ≠ (0, 0) ∧ mv = .step (knightSq H w K c) (cellG H w c (prev w (K c)))) ∨
      (R c < l ∧ mv = .push (resSq H R c) (glob H c 0 (R c + 1))) := by
  have hF := hO.fits
  have hk := hO.valid c
  have hb := cellSq_bounds hF hk
  have := hF.wH; have := hF.mH; have := hF.lH
  unfold Variant.legalMoves
  rw [List.mem_filter]
  -- after a knight step or a push, `c` is not in check
  have safe : ∀ (K' : Color → Int × Int) (R' : Color → Int), Ok H w m l K' R' →
      K' c.opp = K c.opp → ∀ n', V.inCheck (racePos H w m l K' R' c.opp n').board c = false := by
    intro K' R' hO' hK' n'
    simp only [racePos]
    rw [inCheck_race hN hO' c]
    have := no_check (V := V) hN hO' c.opp (by rw [hK']; exact hM c.opp)
    rwa [Color.opp_opp] at this
  constructor
  · rintro ⟨hm, hlegal⟩
    rcases mem_pseudoMoves hN hO hm with hm | hm | ⟨hRl, hm⟩
    · rcases (knight_moves hN hO c (hM c)).mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have := king_move_check hN hO (p := racePos H w m l K R c n) rfl hm
      rw [show (racePos H w m l K R c n).turn = c from rfl, this] at hlegal
      exact absurd hlegal (by decide)
    · rw [res_moves hN hO hRl, List.mem_singleton] at hm
      exact Or.inr (Or.inr ⟨hRl, hm⟩)
  · rintro (rfl | ⟨h0, rfl⟩ | ⟨hRl, rfl⟩)
    · refine ⟨V.mem_pseudoMoves_of_officer ((onBoard_glob hN _ _ _).mpr (by omega))
        (board_knight hF c hk) rfl (by simp) ((knight_moves hN hO c (hM c)).mpr (Or.inl rfl)), ?_⟩
      rw [play_knight hO (next_valid hk (hM c)) (next_ne _)]
      simp only [show (racePos H w m l K R c n).turn = c from rfl,
        safe _ _ (ok_setK hO (next_valid hk (hM c))) (setK_opp _ _ _), Bool.not_false]
    · refine ⟨V.mem_pseudoMoves_of_officer ((onBoard_glob hN _ _ _).mpr (by omega))
        (board_knight hF c hk) rfl (by simp)
        ((knight_moves hN hO c (hM c)).mpr (Or.inr ⟨h0, rfl⟩)), ?_⟩
      rw [play_knight hO (prev_valid hk h0) (prev_ne _)]
      simp only [show (racePos H w m l K R c n).turn = c from rfl,
        safe _ _ (ok_setK hO (prev_valid hk h0)) (setK_opp _ _ _), Bool.not_false]
    · refine ⟨V.mem_pseudoMoves_of_pawn (p := racePos H w m l K R c n) (s := resSq H R c)
        ((onBoard_glob hN _ _ _).mpr (by have := hO.res c; omega)) (board_res hF c (hO.res c))
        (by rw [show (racePos H w m l K R c n).turn = c from rfl, res_moves hN hO hRl];
            exact List.mem_singleton.mpr rfl), ?_⟩
      rw [play_push hO hRl]
      simp only [show (racePos H w m l K R c n).turn = c from rfl,
        safe _ _ (ok_setR hO hRl) rfl, Bool.not_false]

/-- **Checkmate when the other knight arrives:** if the opponent's knight stands on its mating
    cell while `c`'s has not arrived, `c` is in check and has no legal move. -/
theorem mated (hN : (V.N : Int) = 2 * H) (hO : Ok H w m l K R) {c : Color} {n : Nat}
    (hMc : K c ≠ mateCell w m) (hMo : K c.opp = mateCell w m) :
    V.legalMoves (racePos H w m l K R c n) = [] ∧ V.inCheck (board H w m l K R) c = true := by
  have hF := hO.fits
  have hk := hO.valid c
  have hchk : ∀ (K' : Color → Int × Int) (R' : Color → Int), Ok H w m l K' R' →
      K' c.opp = mateCell w m → V.inCheck (board H w m l K' R') c = true := by
    intro K' R' hO' h
    rw [inCheck_race hN hO' c]
    have := check_arrived (V := V) hN hO' c.opp h
    rwa [Color.opp_opp] at this
  refine ⟨?_, hchk K R hO hMo⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro mv hm
  unfold Variant.legalMoves at hm
  rw [List.mem_filter] at hm
  obtain ⟨hm, hlegal⟩ := hm
  rw [show (racePos H w m l K R c n).turn = c from rfl] at hlegal
  rcases mem_pseudoMoves hN hO hm with hm | hm | ⟨hRl, hm⟩
  · rcases (knight_moves hN hO c hMc).mp hm with rfl | ⟨h0, rfl⟩
    · rw [play_knight hO (next_valid hk hMc) (next_ne _)] at hlegal
      simp only [racePos, hchk _ _ (ok_setK (c := c) hO (next_valid hk hMc))
        (by rw [setK_opp]; exact hMo)] at hlegal
      exact absurd hlegal (by decide)
    · rw [play_knight hO (prev_valid hk h0) (prev_ne _)] at hlegal
      simp only [racePos, hchk _ _ (ok_setK (c := c) hO (prev_valid hk h0))
        (by rw [setK_opp]; exact hMo)] at hlegal
      exact absurd hlegal (by decide)
  · have := king_move_check hN hO (p := racePos H w m l K R c n) rfl hm
    rw [this] at hlegal
    exact absurd hlegal (by decide)
  · rw [res_moves hN hO hRl, List.mem_singleton] at hm
    subst hm
    rw [play_push hO hRl] at hlegal
    simp only [racePos, hchk _ _ (ok_setR hO hRl) hMo] at hlegal
    exact absurd hlegal (by decide)

end play

/-! ## The race at every length -/

/-- Knight moves still needed from cell `k` to the mating cell. -/
def dist (w m : Int) (k : Int × Int) : Int := (m - 1 - k.1) * (w + 1) + (w - k.2)

section dist

variable {w m : Int}

theorem dist_next {k : Int × Int} (hk : Valid w m k) (hM : k ≠ mateCell w m) :
    dist w m (next w k) = dist w m k - 1 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM
  unfold dist next
  by_cases ht : t < w
  · simp only [ht, ↓reduceIte]; omega
  · simp only [ht, ↓reduceIte]
    have : (m - 1 - s) * (w + 1) = (m - 1 - (s + 1)) * (w + 1) + (w + 1) := by
      rw [show m - 1 - s = (m - 1 - (s + 1)) + 1 by omega, Int.add_mul, Int.one_mul]
    omega

theorem dist_prev {k : Int × Int} (hk : Valid w m k) (h0 : k ≠ (0, 0)) :
    dist w m (prev w k) = dist w m k + 1 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, ne_eq, Prod.mk.injEq] at hk h0
  unfold dist prev
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]; omega
  · simp only [ht, ↓reduceIte]
    have : (m - 1 - (s - 1)) * (w + 1) = (m - 1 - s) * (w + 1) + (w + 1) := by
      rw [show m - 1 - (s - 1) = (m - 1 - s) + 1 by omega, Int.add_mul, Int.one_mul]
    omega

theorem dist_pos (hw : 0 ≤ w) {k : Int × Int} (hk : Valid w m k) (hM : k ≠ mateCell w m) :
    1 ≤ dist w m k := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM
  unfold dist
  simp only
  by_cases hs : s = m - 1
  · subst hs
    rw [show m - 1 - (m - 1) = 0 by omega, Int.zero_mul]
    omega
  · have : 1 * (w + 1) ≤ (m - 1 - s) * (w + 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem dist_mate : dist w m (mateCell w m) = 0 := by
  unfold dist mateCell
  simp only [Int.sub_self, Int.zero_mul, Int.zero_add]

end dist

@[simp] theorem setK_opp' (K : Color → Int × Int) (c : Color) (k : Int × Int) :
    setK K c.opp k c = K c := by simp [setK, Color.ne_opp]

@[simp] theorem setR_opp' (R : Color → Int) (c : Color) (h : Int) : setR R c.opp h c = R c := by
  simp [setR, Color.ne_opp]

section race

variable {V : Variant} {H w m l : Int}

theorem winsWithin_of_mated {k : Nat} {p : Position} (h : V.legalMoves p = []) :
    V.winsWithin k p = false := winsWithin_of_nil h

/-- With neither knight arrived, the side to move has a legal move: its knight's step on. -/
theorem legal_ne_nil (hN : (V.N : Int) = 2 * H) {K : Color → Int × Int} {R : Color → Int}
    (hO : Ok H w m l K R) (hM : ∀ d, K d ≠ mateCell w m) (c : Color) (n : Nat) :
    (V.legalMoves (racePos H w m l K R c n)).isEmpty = false := by
  have hmem := (mem_legalMoves (c := c) (n := n) hN hO hM
    (mv := .step (knightSq H w K c) (cellG H w c (next w (K c))))).mpr (Or.inl rfl)
  cases h : V.legalMoves (racePos H w m l K R c n) with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => rfl

/-- **The faster knight wins.** With `c` to move and neither knight arrived, if `c` needs no
    more knight moves than its opponent, then `c` forces mate within its own distance. -/
theorem race_wins (hN : (V.N : Int) = 2 * H) :
    ∀ (k : Nat) (c : Color) (K : Color → Int × Int) (R : Color → Int) (n : Nat),
      Ok H w m l K R → (∀ d, K d ≠ mateCell w m) → dist w m (K c) ≤ k →
      dist w m (K c) ≤ dist w m (K c.opp) → V.winsWithin k (racePos H w m l K R c n) = true
  | 0, c, K, R, n, hO, hM, hk, _ => by
    have := dist_pos (by have := hO.fits.w2; omega) (hO.valid c) (hM c); omega
  | k + 1, c, K, R, n, hO, hM, hk, hrace => by
    have hF := hO.fits
    have hw0 : 0 ≤ w := by have := hF.w2; omega
    have hkc := hO.valid c
    have hdn := dist_next hkc (hM c)
    have hdo := dist_pos hw0 (hO.valid c.opp) (hM c.opp)
    simp only [Variant.winsWithin, List.any_eq_true]
    refine ⟨.step (knightSq H w K c) (cellG H w c (next w (K c))),
      (mem_legalMoves hN hO hM).mpr (Or.inl rfl), ?_⟩
    rw [play_knight hO (next_valid hkc (hM c)) (next_ne _)]
    have hO1 := ok_setK (c := c) hO (next_valid hkc (hM c))
    by_cases harr : next w (K c) = mateCell w m
    · -- the knight arrives: checkmate
      obtain ⟨hnil, hchk⟩ := mated (V := V) (K := setK K c (next w (K c))) (c := c.opp)
        (n := n + 1) hN hO1 (by simpa using hM c.opp) (by rw [Color.opp_opp]; simpa using harr)
      rw [hnil]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact hchk
    · -- the race goes on, and whatever the opponent replies, `c` stays ahead
      have hdn1 := dist_pos hw0 (next_valid hkc (hM c)) harr
      have hM1 : ∀ d, setK K c (next w (K c)) d ≠ mateCell w m := by
        intro d; rcases color_cases c d with rfl | rfl
        · simpa using harr
        · simpa using hM c.opp
      rw [legal_ne_nil hN hO1 hM1 c.opp (n + 1)]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true]
      refine ⟨by omega, fun r hr => ?_⟩
      have hko := hO.valid c.opp
      have hko1 := hO1.valid c.opp
      have hK1o : setK K c (next w (K c)) c.opp = K c.opp := setK_opp _ _ _
      rcases (mem_legalMoves hN hO1 hM1).mp hr with rfl | ⟨h0, rfl⟩ | ⟨hRl, rfl⟩
      · -- the opponent's knight steps on
        have hMo : next w (setK K c (next w (K c)) c.opp) ≠ mateCell w m := by
          intro h; have := dist_next hko1 (hM1 c.opp); rw [h, dist_mate, hK1o] at this; omega
        rw [play_knight hO1 (next_valid hko1 (hM1 c.opp)) (next_ne _), Color.opp_opp]
        apply race_wins hN k c _ R (n + 1 + 1) (ok_setK hO1 (next_valid hko1 (hM1 c.opp)))
        · intro d; rcases color_cases c d with rfl | rfl
          · simpa using harr
          · simpa using hMo
        · simp only [setK_opp', setK_self]; omega
        · simp only [setK_opp', setK_self]
          rw [dist_next hko1 (hM1 c.opp), hK1o]; omega
      · -- the opponent's knight steps back
        have hMo : prev w (setK K c (next w (K c)) c.opp) ≠ mateCell w m := by
          intro h; have := dist_prev hko1 h0; rw [h, dist_mate, hK1o] at this; omega
        rw [play_knight hO1 (prev_valid hko1 h0) (prev_ne _), Color.opp_opp]
        apply race_wins hN k c _ R (n + 1 + 1) (ok_setK hO1 (prev_valid hko1 h0))
        · intro d; rcases color_cases c d with rfl | rfl
          · simpa using harr
          · simpa using hMo
        · simp only [setK_opp', setK_self]; omega
        · simp only [setK_opp', setK_self]
          rw [dist_prev hko1 h0, hK1o]; omega
      · -- the opponent pushes its reservoir pawn
        rw [play_push hO1 hRl, Color.opp_opp]
        apply race_wins hN k c _ _ 0 (ok_setR hO1 hRl) hM1
        · simp only [setK_self]; omega
        · simp only [setK_self, hK1o]; omega

/-- **No shortcut.** With neither knight arrived, `c` cannot force mate in fewer moves than its
    knight needs, whatever the opponent's route. -/
theorem race_not_sooner (hN : (V.N : Int) = 2 * H) :
    ∀ (k : Nat) (c : Color) (K : Color → Int × Int) (R : Color → Int) (n : Nat),
      Ok H w m l K R → (∀ d, K d ≠ mateCell w m) → (k : Int) < dist w m (K c) →
      V.winsWithin k (racePos H w m l K R c n) = false
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, c, K, R, n, hO, hM, hk => by
    have hF := hO.fits
    have hw0 : 0 ≤ w := by have := hF.w2; omega
    have hkc := hO.valid c
    have hko := hO.valid c.opp
    simp only [Variant.winsWithin, List.any_eq_false]
    intro mv hmv
    -- after any move of `c`, its knight is still short of the mating cell
    obtain ⟨K', R', hO', hK'c, hK'o, hR'o, hd', hplay⟩ : ∃ K' R', Ok H w m l K' R' ∧
        K' c ≠ mateCell w m ∧ K' c.opp = K c.opp ∧ R' c.opp = R c.opp ∧
        (k : Int) < dist w m (K' c) ∧
        ∃ n', V.play (racePos H w m l K R c n) mv = racePos H w m l K' R' c.opp n' := by
      rcases (mem_legalMoves hN hO hM).mp hmv with rfl | ⟨h0, rfl⟩ | ⟨hRl, rfl⟩
      · have hdn := dist_next hkc (hM c)
        refine ⟨_, R, ok_setK (c := c) hO (next_valid hkc (hM c)), ?_, by simp, rfl, ?_,
          n + 1, play_knight hO (next_valid hkc (hM c)) (next_ne _)⟩
        · intro h; simp only [setK_self] at h; rw [h, dist_mate] at hdn; omega
        · simp only [setK_self]; omega
      · have hdp := dist_prev hkc h0
        refine ⟨_, R, ok_setK (c := c) hO (prev_valid hkc h0), ?_, by simp, rfl, ?_,
          n + 1, play_knight hO (prev_valid hkc h0) (prev_ne _)⟩
        · intro h; simp only [setK_self] at h; rw [h, dist_mate] at hdp; omega
        · simp only [setK_self]; omega
      · exact ⟨K, _, ok_setR (c := c) hO hRl, hM c, rfl, by simp, by omega, 0, play_push hO hRl⟩
    obtain ⟨n', hplay⟩ := hplay
    rw [hplay]
    have hM' : ∀ d, K' d ≠ mateCell w m := by
      intro d; rcases color_cases c d with rfl | rfl
      · exact hK'c
      · rw [hK'o]; exact hM _
    rw [legal_ne_nil hN hO' hM' c.opp n']
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true]
    rintro ⟨-, hall⟩
    -- the opponent replies by racing its knight one cell on
    have hko' := hO'.valid c.opp
    have h := hall _ ((mem_legalMoves hN hO' hM').mpr (Or.inl rfl))
    rw [play_knight hO' (next_valid hko' (hM' c.opp)) (next_ne _), Color.opp_opp] at h
    have hO'' := ok_setK (c := c.opp) hO' (next_valid hko' (hM' c.opp))
    by_cases harr : next w (K' c.opp) = mateCell w m
    · -- the opponent's knight arrives first: `c` is mated
      have := (mated (V := V) (c := c) (n := n' + 1) hN hO'' (by simpa using hK'c)
        (by simpa using harr)).1
      rw [winsWithin_of_nil this] at h
      cases h
    · rw [race_not_sooner hN k c _ R' (n' + 1) hO'' (by
          intro d; rcases color_cases c d with rfl | rfl
          · simpa using hK'c
          · simpa using harr)
        (by simpa using hd')] at h
      cases h

/-! ### Under the fifty-move rule -/

/-- Reservoir pushes still to make: one at each turn still ahead (none at a turn cell once
    the clock has just been reset). -/
def pend (w m : Int) (k : Int × Int) (n : Nat) : Int :=
  if k.2 = w ∧ n ≤ 1 then m - 2 - k.1 else m - 1 - k.1

theorem pend_nonneg {k : Int × Int} (hk : Valid w m k) (hM : k ≠ mateCell w m) (n : Nat) :
    0 ≤ pend w m k n := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM
  unfold pend
  by_cases h : t = w ∧ n ≤ 1 <;> simp only [h, ↓reduceIte] <;> omega

/-- After a knight step that is not a due push, at most as many pushes remain, and the clock
    stays within its bound. -/
theorem pend_step (hw : 2 ≤ w) {k : Int × Int} (hk : Valid w m k) (hM : k ≠ mateCell w m)
    {n n' : Nat} (hc : ¬(k.2 = w ∧ 2 ≤ n)) (hn : (n : Int) ≤ 2 * k.2 + 3)
    (hn' : n' = n + 1 + 1 ∨ n' = 0) :
    pend w m (next w k) n' ≤ pend w m k n ∧ (n' : Int) ≤ 2 * (next w k).2 + 3 := by
  obtain ⟨s, t⟩ := k
  simp only [Valid, mateCell, ne_eq, Prod.mk.injEq] at hk hM hc hn
  unfold pend next
  by_cases ht : t < w
  · simp only [ht, ↓reduceIte]
    by_cases h1 : t + 1 = w ∧ n' ≤ 1 <;> by_cases h2 : t = w ∧ n ≤ 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  · simp only [ht, ↓reduceIte, show (0 : Int) ≠ w by omega, false_and]
    by_cases h2 : t = w ∧ n ≤ 1 <;> simp only [h2, ↓reduceIte] <;> omega

/-- A push at a turn cell settles that turn's push. -/
theorem pend_push {k : Int × Int} (ht : k.2 = w) {n n' : Nat} (hn : 2 ≤ n) (hn' : n' ≤ 1) :
    pend w m k n' = pend w m k n - 1 := by
  unfold pend
  rw [ite_eq_left ⟨ht, hn'⟩, ite_eq_right (by omega)]
  omega

theorem fifty_ok {p : Position} (h : p.halfmove < 2 * fiftyMoveLimit V.N) :
    V.fiftyDraw p = false := by
  unfold Variant.fiftyDraw
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  exact Or.inr h

/-- Whatever the opponent replies, the invariants of `race_wins50` are restored. -/
theorem replies50 (hN : (V.N : Int) = 2 * H) {k : Nat} {c : Color}
    (IH : ∀ (K : Color → Int × Int) (R : Color → Int) (n : Nat),
      Ok H w m l K R → (∀ d, K d ≠ mateCell w m) → (n : Int) ≤ 2 * (K c).2 + 3 →
      dist w m (K c) + pend w m (K c) n ≤ k →
      dist w m (K c) + pend w m (K c) n ≤ dist w m (K c.opp) →
      R c + pend w m (K c) n ≤ l → V.winsWithin50 k (racePos H w m l K R c n) = true)
    {K : Color → Int × Int} {R : Color → Int} {n : Nat} (hO : Ok H w m l K R)
    (hM : ∀ d, K d ≠ mateCell w m) (hdo : 2 ≤ dist w m (K c.opp))
    (inv : ∀ n' : Nat, (n' = n + 1 ∨ n' = 0) →
      (n' : Int) ≤ 2 * (K c).2 + 3 ∧ dist w m (K c) + pend w m (K c) n' ≤ k ∧
      dist w m (K c) + pend w m (K c) n' + 1 ≤ dist w m (K c.opp) ∧
      R c + pend w m (K c) n' ≤ l)
    {r : Move} (hr : r ∈ V.legalMoves (racePos H w m l K R c.opp n)) :
    V.winsWithin50 k (V.play (racePos H w m l K R c.opp n) r) = true := by
  have hko := hO.valid c.opp
  rcases (mem_legalMoves hN hO hM).mp hr with rfl | ⟨h0, rfl⟩ | ⟨hRl, rfl⟩
  · have hdn := dist_next hko (hM c.opp)
    have hMo : next w (K c.opp) ≠ mateCell w m := by
      intro h; rw [h, dist_mate] at hdn; omega
    rw [play_knight hO (next_valid hko (hM c.opp)) (next_ne _), Color.opp_opp]
    obtain ⟨i1, i2, i3, i4⟩ := inv (n + 1) (Or.inl rfl)
    apply IH _ R (n + 1) (ok_setK hO (next_valid hko (hM c.opp)))
    · intro d; rcases color_cases c d with rfl | rfl
      · simpa using hM d
      · simpa using hMo
    all_goals (try simp only [setK_opp', setK_self])
    all_goals omega
  · have hdp := dist_prev hko h0
    have hMo : prev w (K c.opp) ≠ mateCell w m := by
      intro h; rw [h, dist_mate] at hdp; omega
    rw [play_knight hO (prev_valid hko h0) (prev_ne _), Color.opp_opp]
    obtain ⟨i1, i2, i3, i4⟩ := inv (n + 1) (Or.inl rfl)
    apply IH _ R (n + 1) (ok_setK hO (prev_valid hko h0))
    · intro d; rcases color_cases c d with rfl | rfl
      · simpa using hM d
      · simpa using hMo
    all_goals (try simp only [setK_opp', setK_self])
    all_goals omega
  · rw [play_push hO hRl, Color.opp_opp]
    obtain ⟨i1, i2, i3, i4⟩ := inv 0 (Or.inr rfl)
    apply IH K _ 0 (ok_setR hO hRl) hM
    all_goals (try simp only [setR_opp'])
    all_goals omega

/-- **The faster knight wins under the fifty-move rule too.** Its side pushes its reservoir
    pawn once at each turn of the route (when the clock has not just been reset), so the clock
    never runs out; the pushes cost it one move per turn, which the race has room for. -/
theorem race_wins50 (hN : (V.N : Int) = 2 * H)
    (hL : 2 * w + 5 ≤ 2 * (fiftyMoveLimit V.N : Int)) :
    ∀ (k : Nat) (c : Color) (K : Color → Int × Int) (R : Color → Int) (n : Nat),
      Ok H w m l K R → (∀ d, K d ≠ mateCell w m) → (n : Int) ≤ 2 * (K c).2 + 3 →
      dist w m (K c) + pend w m (K c) n ≤ k →
      dist w m (K c) + pend w m (K c) n ≤ dist w m (K c.opp) →
      R c + pend w m (K c) n ≤ l → V.winsWithin50 k (racePos H w m l K R c n) = true
  | 0, c, K, R, n, hO, hM, hn, hk, _, _ => by
    have := dist_pos (by have := hO.fits.w2; omega) (hO.valid c) (hM c)
    have := pend_nonneg (hO.valid c) (hM c) n
    omega
  | k + 1, c, K, R, n, hO, hM, hn, hk, hrace, hroom => by
    have hF := hO.fits
    have hw := hF.w2
    have hw0 : 0 ≤ w := by omega
    have hkc := hO.valid c
    have hdc := dist_pos hw0 hkc (hM c)
    have hpc := pend_nonneg hkc (hM c) n
    have hwt : (K c).2 ≤ w := hkc.2.2.2
    simp only [Variant.winsWithin50, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    refine ⟨fifty_ok (by simp only [racePos]; omega), ?_⟩
    by_cases hA : (K c).2 = w ∧ 2 ≤ n
    · -- a turn cell, and the clock has run since the last reset: push the reservoir pawn
      have hs : (K c).1 ≤ m - 2 := by
        have h1 := hkc.2.1
        have h2 : (K c).1 ≠ m - 1 := fun h => hM c (Prod.ext h hA.1)
        omega
      have hpe : pend w m (K c) n = m - 1 - (K c).1 := by
        unfold pend; rw [ite_eq_right (by omega)]
      have hRl : R c < l := by omega
      refine ⟨.push (resSq H R c) (glob H c 0 (R c + 1)),
        (mem_legalMoves hN hO hM).mpr (Or.inr (Or.inr ⟨hRl, rfl⟩)), ?_⟩
      rw [play_push hO hRl]
      have hO1 := ok_setR (c := c) hO hRl
      rw [legal_ne_nil hN hO1 hM c.opp 0]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.all_eq_true]
      refine ⟨⟨by omega, fifty_ok (by simp only [racePos]; omega)⟩, fun r hr => ?_⟩
      apply replies50 hN (race_wins50 hN hL k c) hO1 hM (by omega) _ hr
      intro n' hn'
      have hn1 : n' ≤ 1 := by omega
      have hpp := pend_push (m := m) hA.1 hA.2 hn1
      simp only [setR_self]
      omega
    · -- otherwise: the knight steps on
      refine ⟨.step (knightSq H w K c) (cellG H w c (next w (K c))),
        (mem_legalMoves hN hO hM).mpr (Or.inl rfl), ?_⟩
      rw [play_knight hO (next_valid hkc (hM c)) (next_ne _)]
      have hO1 := ok_setK (c := c) hO (next_valid hkc (hM c))
      by_cases harr : next w (K c) = mateCell w m
      · obtain ⟨hnil, hchk⟩ := mated (V := V) (K := setK K c (next w (K c))) (c := c.opp)
          (n := n + 1) hN hO1 (by simpa using hM c.opp) (by rw [Color.opp_opp]; simpa using harr)
        rw [hnil]
        simp only [List.isEmpty_nil, ↓reduceIte]
        exact hchk
      · have hdn := dist_next hkc (hM c)
        have hdn1 := dist_pos hw0 (next_valid hkc (hM c)) harr
        have hM1 : ∀ d, setK K c (next w (K c)) d ≠ mateCell w m := by
          intro d; rcases color_cases c d with rfl | rfl
          · simpa using harr
          · simpa using hM _
        rw [legal_ne_nil hN hO1 hM1 c.opp (n + 1)]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
          Bool.not_eq_true', List.all_eq_true]
        refine ⟨⟨by omega, fifty_ok (by simp only [racePos]; omega)⟩, fun r hr => ?_⟩
        apply replies50 hN (race_wins50 hN hL k c) hO1 hM1 (by simp only [setK_opp]; omega) _ hr
        intro n' hn'
        have hn'' : n' = n + 1 + 1 ∨ n' = 0 := by omega
        obtain ⟨p1, p2⟩ := pend_step hw hkc (hM c) hA hn hn''
        simp only [setK_self, setK_opp]
        omega

end race

/-! ## Quadratically long forced wins on every board size -/

/-- The snake on the `2H × 2H` board: the widest even segments and the most (odd) number of
    segments that fit, with a reservoir as long as the number of segments. -/
def snakeW (H : Int) : Int := 2 * ((H - 3) / 2)

def snakeM (H : Int) : Int := 2 * (((H - 5) / 3 - 1) / 2) + 1

/-- A value for each colour, for route cells. -/
def bothK (x y : Int × Int) : Color → Int × Int
  | .white => x
  | .black => y

/-- The starting position: White's knight at the start of its second segment, Black's at the
    start of its route, both reservoir pawns at the bottom of their corridors, White to move. -/
def snakePos (H : Int) : Position :=
  racePos H (snakeW H) (snakeM H) (snakeM H) (bothK (1, 0) (0, 0)) (fun _ => 0) .white 0

/-- White's knight moves to the mating cell: `(m - 2)(w + 1) + w`. -/
def snakeLen (H : Int) : Int := (snakeM H - 2) * (snakeW H + 1) + snakeW H

theorem snake_fits {H : Int} (hH : 14 ≤ H) :
    Fits H (snakeW H) (snakeM H) (snakeM H) ∧ 3 ≤ snakeM H ∧ snakeM H ≤ snakeW H + 3 ∧
      H - 4 ≤ snakeW H ∧ H - 10 ≤ 3 * snakeM H := by
  unfold snakeW snakeM
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    by omega, by omega, by omega, by omega⟩

theorem snakeLen_eq (H : Int) :
    snakeLen H = dist (snakeW H) (snakeM H) (bothK (1, 0) (0, 0) .white) := by
  unfold snakeLen dist bothK
  simp only
  rw [show snakeM H - 1 - 1 = snakeM H - 2 by omega, Int.sub_zero]

/-- **The snake is long:** `N² ≤ 12 D + 32 N` for the route length `D` on the `N × N` board,
    `N = 2H`. -/
theorem snakeLen_quadratic {H : Int} (hH : 14 ≤ H) :
    (2 * H) * (2 * H) ≤ 12 * snakeLen H + 32 * (2 * H) := by
  obtain ⟨hF, hm3, -, hw, hm⟩ := snake_fits hH
  have hmH := hF.mH
  have hw' : snakeW H ≤ H - 3 := by unfold snakeW; omega
  unfold snakeLen
  generalize snakeW H = w at hw hw' ⊢
  generalize snakeM H = m at hm3 hm hmH ⊢
  -- 12 (m - 2)(w + 1) = 4 · 3(m - 2) · (w + 1) ≥ 4 (H - 16)(w + 1)
  have h1 : (H - 16) * (w + 1) ≤ (3 * (m - 2)) * (w + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.mul_assoc] at h1
  have hsq : (2 * H) * (2 * H) = 4 * (H * H) := by
    rw [Int.mul_assoc, Int.mul_comm H (2 * H), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  rw [hsq]
  by_cases h16 : 16 ≤ H
  · -- (H - 16)(w + 1) ≥ (H - 16)(H - 3) = H² - 19H + 48
    have h2 : (H - 16) * (H - 3) ≤ (H - 16) * (w + 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : (H - 16) * (H - 3) = H * H - 19 * H + 48 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_comm 16 H]
      omega
    omega
  · -- H = 14 or 15: then w = 10 or 12 and m = 3
    have hH' : H = 14 ∨ H = 15 := by omega
    rcases hH' with rfl | rfl
    · have : w = 10 ∨ w = 11 := by omega
      have : m = 3 := by omega
      subst this
      rcases this with rfl | rfl <;> decide
    · have : w = 11 ∨ w = 12 := by omega
      have : m = 3 := by omega
      subst this
      rcases this with rfl | rfl <;> decide

/-- **Forced wins get quadratically long, with or without the fifty-move rule.** On every
    `2H × 2H` board with `H ≥ 14` (so `N = 2H ≥ 28`), White to move in `snakePos H`:
    * forces mate within `D = snakeLen H` moves without the fifty-move rule,
    * forces mate within `D + m - 2` moves with it (`m = snakeM H` segments: one reservoir
      push per turn of the route keeps the clock alive),
    * and cannot force mate in fewer than `D` moves, with or without the rule;
    and `N² ≤ 12 D + 32 N`. So a strategy that looks a fixed number of moves ahead — or any
    number growing more slowly than `N²` — misses forced wins on large enough boards. -/
theorem snake_mate_length (V : Variant) {H : Nat} (hN : V.N = 2 * H) (hH : 14 ≤ H) :
    V.winsWithin (snakeLen H).toNat (snakePos H) = true ∧
    V.winsWithin ((snakeLen H).toNat - 1) (snakePos H) = false ∧
    V.winsWithin50 (snakeLen H + snakeM H - 2).toNat (snakePos H) = true ∧
    V.winsWithin50 ((snakeLen H).toNat - 1) (snakePos H) = false ∧
    ((V.N : Int) * V.N ≤ 12 * snakeLen H + 32 * V.N) := by
  have hN' : (V.N : Int) = 2 * (H : Int) := by omega
  obtain ⟨hF, hm3, hmw, hw, hm⟩ := snake_fits (H := (H : Int)) (by omega)
  have hO : Ok H (snakeW H) (snakeM H) (snakeM H) (bothK (1, 0) (0, 0)) (fun _ => 0) :=
    ⟨hF, fun c => by cases c <;> simp only [bothK, Valid] <;> have := hF.w2 <;> omega,
      fun c => ⟨Int.le_refl 0, hF.l0⟩⟩
  have hM : ∀ d, bothK (1, 0) (0, 0) d ≠ mateCell (snakeW H) (snakeM H) := by
    intro d; cases d <;> simp only [bothK, mateCell, ne_eq, Prod.mk.injEq] <;> omega
  have hlen := snakeLen_eq (H : Int)
  have hdW := dist_pos (by have := hF.w2; omega) (hO.valid .white) (hM .white)
  -- Black's knight is a whole segment behind
  have hdB : dist (snakeW H) (snakeM H) (bothK (1, 0) (0, 0) .black) =
      snakeLen H + (snakeW H + 1) := by
    rw [hlen]; unfold dist bothK; simp only
    have : (snakeM H - 1 - 0) * (snakeW H + 1) = (snakeM H - 1 - 1) * (snakeW H + 1) +
        (snakeW H + 1) := by
      rw [show snakeM H - 1 - 0 = (snakeM H - 1 - 1) + 1 by omega, Int.add_mul, Int.one_mul]
    omega
  have hpend : pend (snakeW H) (snakeM H) (bothK (1, 0) (0, 0) .white) 0 = snakeM H - 2 := by
    unfold pend bothK; simp only; rw [ite_eq_right (by have := hF.w2; omega)]; omega
  have hlen0 : 0 ≤ snakeLen H := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply race_wins hN' _ .white _ _ 0 hO hM
    · rw [← hlen]; omega
    · simp only [Color.opp]; rw [hdB, ← hlen]; omega
  · apply race_not_sooner hN' _ .white _ _ 0 hO hM
    rw [← hlen]; omega
  · have hL : 2 * snakeW H + 5 ≤ 2 * (fiftyMoveLimit V.N : Int) := by
      have := Nat.le_max_right 50 ((25 * V.N + 2) / 4)
      unfold fiftyMoveLimit
      have := hF.wH
      omega
    apply race_wins50 hN' hL _ .white _ _ 0 hO hM
    · simp only [bothK]; omega
    · rw [hpend, ← hlen]; omega
    · simp only [Color.opp]; rw [hpend, hdB, ← hlen]; omega
    · rw [hpend]; omega
  · cases h : V.winsWithin50 ((snakeLen H).toNat - 1) (snakePos H) with
    | false => rfl
    | true =>
      have := V.winsWithin50_imp _ _ h
      unfold snakePos at this
      rw [race_not_sooner hN' _ .white _ _ 0 hO hM (by rw [← hlen]; omega)] at this
      cases this
  · rw [hN']
    exact snakeLen_quadratic (by omega)

/-! ## The formula draws the board the JS engine checks

`scripts/gadgets/snake.mjs` builds the snake boards cell by cell, checks them with the JS
engine at every size from 16×16 to 44×44 (every route cell's moves, and the mate), and prints
the starting board (`node scripts/gadgets/snake.mjs lean 14`). Here the formula is shown to
draw exactly that board on 28×28. -/

section instance14

open LatticeChess.Gadgets

/-- The 28×28 starting board, as printed by `snake.mjs`. -/
def snake14Rows : List (List Char) := rows! [
  "PPPPPPPPPPPPPPPPPPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPPPPPPPPkPPPPP",
  "PPPPPPPPPPPPPPPPPPPPPRPNPPPP",
  "PPPPPPPPPPPPPPPPPPPPPPP.PPPP",
  "PPPP.PPP.PPP.PPP.PPP.PPNPPPP",
  "PPPPNP.PBP.PBP.PBP.PBP.PPPPP",
  "PPP.PPBPPPBPPPBPPPBPPPBPPPPP",
  "PPPNPP.PPP.PPP.PPP.PPPNPPPPP",
  "PPPP.PBP.PBP.PBP.PBP.PNPPPPP",
  "PPPPBPPPBPPPBPPPBPPPBPP.PPPP",
  ".PPP.PPP.PPP.PPP.PPP.PPNPPPP",
  ".PPPBP.PBP.PBP.PBP.PBP.PPPPP",
  ".PPPPPBPPPBPPPBPPPBPPPBPPPPP",
  "PPPPPPPPPPPPPPPPPPPPPPPPPPPP",
  "pppppppppppppppppppppppppppp",
  "pppppbpppbpppbpppbpppbppppp.",
  "ppppp.pbp.pbp.pbp.pbp.pbppp.",
  "ppppnpp.ppp.ppp.ppp.pppnppp.",
  "pppp.ppbpppbpppbpppbpppbpppp",
  "pppppnp.pbp.pbp.pbp.pbp.pppp",
  "ppppp.ppp.ppp.ppp.ppp.ppnppp",
  "pppppbpppbpppbpppbpppbpp.ppp",
  "ppppp.pbp.pbp.pbp.pbp.pnpppp",
  "ppppnpp.ppp.ppp.ppp.ppp.pppp",
  "pppp.ppppppppppppppppppppppp",
  "ppppnprppppppppppppppppppppp",
  "pppppKpppppppppppppppppppppp",
  "pppppppppppppppppppppppppppp"]

theorem board_eq_boardOf' (rows : List (List Char)) (H : Nat) (w m l : Int)
    (K : Color → Int × Int) (R : Color → Int)
    (hlen : rows.length = 2 * H) (hrow : ∀ r ∈ rows, r.length = 2 * H)
    (h : ∀ x < 2 * H, ∀ y < 2 * H,
      board H w m l K R ((x : Int), (y : Int)) = boardOf rows ((x : Int), (y : Int))) :
    board H w m l K R = boardOf rows := by
  funext s
  by_cases hs : 0 ≤ s.1 ∧ s.1 < (2 * H : Nat) ∧ 0 ≤ s.2 ∧ s.2 < (2 * H : Nat)
  · obtain ⟨x, y⟩ := s
    simp only at hs
    have hx : x = ((x.toNat : Nat) : Int) := by omega
    have hy : y = ((y.toNat : Nat) : Int) := by omega
    rw [hx, hy]
    exact h _ (by omega) _ (by omega)
  · rw [boardOf_off rows (2 * H) hlen hrow hs]
    have : ¬(0 ≤ s.1 ∧ s.1 < 2 * (H : Int) ∧ 0 ≤ s.2 ∧ s.2 < 2 * (H : Int)) := by omega
    simp only [board, this, ↓reduceIte]

/-- **The formula draws the checked board:** `snakePos 14` is the 28×28 board of `snake.mjs`. -/
theorem snakePos_14 : snakePos 14 = ofRows snake14Rows .white := by
  have h : board 14 (snakeW 14) (snakeM 14) (snakeM 14) (bothK (1, 0) (0, 0)) (fun _ => 0) =
      boardOf snake14Rows :=
    board_eq_boardOf' snake14Rows 14 _ _ _ _ _ (by decide) (by decide) (by decide +kernel)
  unfold snakePos racePos ofRows
  rw [h]

end instance14

end LatticeChess.KnightSnake

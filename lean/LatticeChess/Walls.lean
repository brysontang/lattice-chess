/-
  Lattice Chess N×N — Stuck Pieces, for Every Position and Every Board Size
  ========================================================================
  The gadgets of the hardness reduction are mostly walls: masses of pieces that must never
  move. `Gadgets.lean` and `Switch.lean` check that on specific boards. This file proves the
  general facts behind it, for every position on every board size:

  * `pawnMoves_eq_nil`: a pawn whose square ahead is occupied (or off the board) and whose
    two forward diagonals hold no enemy piece has no moves (with no en-passant trail);
  * `officerMoves_eq_nil`: a non-pawn piece whose first step along every direction of every
    one of its atoms lands on one of its own pieces (or off the board) has no moves;
  * `castleMoves_eq_nil`: without castling rights there are no castling moves;
  * `pseudoMoves_eq_nil` / `legalMoves_eq_nil`: if every piece of the side to move is stuck,
    that side has no moves at all;
  * `wall_stuck`: a solid back-to-back pawn wall (white pawns facing up above black pawns
    facing down) cannot move, on any board size, whichever side is to move.

  These are the first step toward proving the race and switch gadgets for every size
  (docs/COMPLEXITY.md §6).
-/
import LatticeChess.GameLength

namespace LatticeChess.Rules

open LatticeChess (d4Orbit pawnInitialPush)

namespace Variant

variable (V : Variant)

/-- **A blocked pawn is stuck.** -/
theorem pawnMoves_eq_nil {p : Position} {s : Sq} {c : Color} (hep : p.ep = none)
    (hfwd : V.onBoard (s.1, s.2 + pawnDir c) = true → p.board (s.1, s.2 + pawnDir c) ≠ none)
    (hdiag : ∀ dx : Int, (dx = -1 ∨ dx = 1) →
      ∀ q, p.board (s.1 + dx, s.2 + pawnDir c) = some q → q.color = c) :
    V.pawnMoves p s c = [] := by
  unfold pawnMoves
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  constructor
  · -- no push: the first square ahead is occupied or off the board
    intro t ht
    simp only [List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨hw, hempty⟩ := ht
    exfalso
    generalize hk : (if s.2 = V.startRank c then pawnInitialPush V.N else 1) = k at hw
    cases k with
    | zero => simp [walk] at hw
    | succ k =>
      simp only [walk, Int.add_zero] at hw
      split at hw
      · rename_i hon
        split at hw
        · rename_i hnone
          exact hfwd hon hnone
        · rcases List.mem_singleton.mp hw with rfl
          rename_i _ hsome
          rw [hsome] at hempty
          cases hempty
      · cases hw
  · -- no capture: the diagonals hold no enemy, and there is no en-passant trail
    intro dx hdx
    have hdx' : dx = -1 ∨ dx = 1 := by simpa using hdx
    split
    · split
      · rename_i q hq
        rw [ite_eq_left (hdiag dx hdx' q hq)]
      · rw [hep]
    · rfl

/-- **A piece hemmed in by its own pieces is stuck.** -/
theorem officerMoves_eq_nil {bd : Board} {s : Sq} {pc : Piece}
    (h : ∀ a b cap, (a, b, cap) ∈ V.atoms pc.kind → ∀ v ∈ d4Orbit a b,
      V.onBoard (s.1 + v.1, s.2 + v.2) = true →
        ∃ q, bd (s.1 + v.1, s.2 + v.2) = some q ∧ q.color = pc.color) :
    V.officerMoves bd s pc = [] := by
  unfold officerMoves
  simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  rintro ⟨a, b, cap⟩ hatom v hv t ht
  cases cap with
  | zero => simp [walk] at ht
  | succ k =>
    simp only [walk] at ht
    split at ht
    · rename_i hon
      obtain ⟨q, hq, hcol⟩ := h a b (k + 1) hatom v hv hon
      rw [hq] at ht
      rcases List.mem_singleton.mp ht with rfl
      simp [hq, hcol]
    · cases ht

theorem tryCastle_eq_nil {p : Position} {s : Sq} (right : Bool)
    (h : p.castling = ⟨false, false, false, false⟩) : V.tryCastle p s right = [] := by
  have hget : ∀ c r, p.castling.get c r = false := by
    intro c r; rw [h]; cases c <;> cases r <;> rfl
  unfold tryCastle
  split
  · rfl
  · simp [hget]

/-- Without castling rights there is no castling move. -/
theorem castleMoves_eq_nil {p : Position} {s : Sq}
    (h : p.castling = ⟨false, false, false, false⟩) : V.castleMoves p s = [] := by
  unfold castleMoves
  split
  · rw [V.tryCastle_eq_nil true h, V.tryCastle_eq_nil false h]
    rfl
  · rfl

/-- A piece is *stuck* in `p` when the conditions of the lemmas above hold for it. -/
def Stuck (p : Position) (s : Sq) (pc : Piece) : Prop :=
  if pc.kind = .P then
    (V.onBoard (s.1, s.2 + pawnDir pc.color) = true → p.board (s.1, s.2 + pawnDir pc.color) ≠ none) ∧
    (∀ dx : Int, (dx = -1 ∨ dx = 1) →
      ∀ q, p.board (s.1 + dx, s.2 + pawnDir pc.color) = some q → q.color = pc.color)
  else
    ∀ a b cap, (a, b, cap) ∈ V.atoms pc.kind → ∀ v ∈ d4Orbit a b,
      V.onBoard (s.1 + v.1, s.2 + v.2) = true →
        ∃ q, p.board (s.1 + v.1, s.2 + v.2) = some q ∧ q.color = pc.color

/-- **If every piece of the side to move is stuck, it has no pseudo-legal move.** -/
theorem pseudoMoves_eq_nil {p : Position} (hep : p.ep = none)
    (hcas : p.castling = ⟨false, false, false, false⟩)
    (h : ∀ s ∈ V.squares, ∀ pc, p.board s = some pc → pc.color = p.turn → V.Stuck p s pc) :
    V.pseudoMoves p = [] := by
  unfold pseudoMoves
  simp only [List.flatMap_eq_nil_iff]
  intro s hs
  split
  · rename_i pc hpc
    split
    · rename_i hcol
      have hst := h s hs pc hpc hcol
      unfold Stuck at hst
      split
      · rename_i hk
        rw [ite_eq_left hk] at hst
        exact V.pawnMoves_eq_nil hep hst.1 hst.2
      · rename_i hk
        rw [ite_eq_right (by rw [hk]; decide)] at hst
        rw [V.officerMoves_eq_nil hst, V.castleMoves_eq_nil hcas]
        rfl
      · rename_i hnP hnK
        rw [ite_eq_right hnP] at hst
        exact V.officerMoves_eq_nil hst
    · rfl
  · rfl

/-- …and so no legal move. -/
theorem legalMoves_eq_nil {p : Position} (hep : p.ep = none)
    (hcas : p.castling = ⟨false, false, false, false⟩)
    (h : ∀ s ∈ V.squares, ∀ pc, p.board s = some pc → pc.color = p.turn → V.Stuck p s pc) :
    V.legalMoves p = [] := by
  unfold legalMoves
  rw [V.pseudoMoves_eq_nil hep hcas h]
  rfl

end Variant

/-! ## A solid wall cannot move, on any board size -/

/-- The back-to-back wall on an `N × N` board: white pawns (facing up) on ranks `≥ h`, black
    pawns (facing down) below. -/
def wall (N h : Nat) : Board := fun s =>
  if 0 ≤ s.1 ∧ s.1 < N ∧ 0 ≤ s.2 ∧ s.2 < N then
    some (if (h : Int) ≤ s.2 then ⟨.white, .P⟩ else ⟨.black, .P⟩)
  else none

/-- **Walls can't move, at every size:** in a position whose board is a solid back-to-back
    wall, the side to move has no legal move, for every board size `N` and every height `h`
    of the boundary, whichever side is to move. -/
theorem wall_stuck (V : Variant) (h : Nat) (p : Position) (hb : p.board = wall V.N h)
    (hep : p.ep = none) (hcas : p.castling = ⟨false, false, false, false⟩) :
    V.legalMoves p = [] := by
  apply V.legalMoves_eq_nil hep hcas
  intro s hs pc hpc _
  have hon := V.mem_squares hs
  rw [Variant.onBoard_iff] at hon
  rw [hb] at hpc
  simp only [wall, hon, and_self, ↓reduceIte, Option.some.injEq] at hpc
  unfold Variant.Stuck
  by_cases hup : (h : Int) ≤ s.2
  · rw [ite_eq_left hup] at hpc
    subst hpc
    simp only [↓reduceIte, pawnDir]
    refine ⟨fun hfwd => ?_, fun dx _ q hq => ?_⟩
    · rw [Variant.onBoard_iff] at hfwd
      rw [hb]
      unfold wall
      rw [ite_eq_left (by simp only at hfwd ⊢; omega)]
      simp
    · rw [hb] at hq
      unfold wall at hq
      by_cases hc : 0 ≤ s.1 + dx ∧ s.1 + dx < V.N ∧ 0 ≤ s.2 + 1 ∧ s.2 + 1 < V.N
      · rw [ite_eq_left hc, ite_eq_left (by simp only; omega)] at hq
        cases hq
        rfl
      · rw [ite_eq_right hc] at hq
        cases hq
  · rw [ite_eq_right hup] at hpc
    subst hpc
    simp only [↓reduceIte, pawnDir]
    refine ⟨fun hfwd => ?_, fun dx _ q hq => ?_⟩
    · rw [Variant.onBoard_iff] at hfwd
      rw [hb]
      unfold wall
      rw [ite_eq_left (by simp only at hfwd ⊢; omega)]
      simp
    · rw [hb] at hq
      unfold wall at hq
      by_cases hc : 0 ≤ s.1 + dx ∧ s.1 + dx < V.N ∧ 0 ≤ s.2 + -1 ∧ s.2 + -1 < V.N
      · rw [ite_eq_left hc, ite_eq_right (by simp only; omega)] at hq
        cases hq
        rfl
      · rw [ite_eq_right hc] at hq
        cases hq

end LatticeChess.Rules

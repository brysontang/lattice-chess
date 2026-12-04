/-
  Lattice Chess N×N — The realization, step 1: where a move can start
  ====================================================================
  A position in play on the board of a QBF is the start with a few squares changed: the
  controllers' pieces, the queens out on their routes, the clocks that run, the altars, and the
  squares where a stray queen was taken. By the static lemma (`build_stuck_at`) every other piece
  stays stuck, so a move, legal or merely pseudo-legal, starts on a changed square, next to one,
  in a controller's window, or where a king stands at the start (`build_active`). The later steps
  of the realization (docs/PSPACE-PLAN.md, item 11) then only need the moves of those pieces.
-/
import LatticeChess.StaticBoard

namespace LatticeChess.Instance

open LatticeChess.Race (Side kOf QOK)
open LatticeChess.G3 (CNF)
open LatticeChess.Rules

variable {n : Nat} {φ : CNF}

/-- Where a move can start: on or next to a square that differs from the start, in a
    controller's window, or on a king's square of the start. -/
def Active (n : Nat) (φ : CNF) (P : Position) (s : Sq) : Prop :=
  (∃ dx dy : Int, -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧
      P.board (s.1 + dx, s.2 + dy) ≠ (build n φ).position.board (s.1 + dx, s.2 + dy)) ∨
    inWindows n φ s.1 s.2 ∨ ∃ pc, (build n φ).position.board s = some pc ∧ pc.kind = .K

/-- **No move starts on a square that is not active.** -/
theorem pieceMoves_eq_nil_of_inactive (H : QOK n φ) (hk : kOf φ ≤ 4) (V : Variant)
    (hN : (V.N : Int) = (build n φ).N) {P : Position} (hep : P.ep = none)
    (hcas : P.castling = ⟨false, false, false, false⟩)
    (hoff : ∀ t, V.onBoard t = false → P.board t = none) {s : Sq} (hs : ¬ Active n φ P s) :
    V.pieceMoves P s = [] := by
  apply pieceMoves_eq_nil_of_stuck V hep hcas
  intro pc hpc _
  have hagree : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      P.board (s.1 + dx, s.2 + dy) = (build n φ).position.board (s.1 + dx, s.2 + dy) := by
    intro dx dy h1 h2 h3 h4
    by_cases h : P.board (s.1 + dx, s.2 + dy) = (build n φ).position.board (s.1 + dx, s.2 + dy)
    · exact h
    · exact absurd (Or.inl ⟨dx, dy, h1, h2, h3, h4, h⟩) hs
  have h0 : (build n φ).position.board (s.1, s.2) = some pc := by
    have := hagree 0 0 (by decide) (by decide) (by decide) (by decide)
    simp only [Int.add_zero] at this
    rw [← this]; exact hpc
  have hK : pc.kind ≠ .K := fun h => hs (Or.inr (Or.inr ⟨pc, h0, h⟩))
  have hw : ¬ inWindows n φ s.1 s.2 := fun h => hs (Or.inr (Or.inl h))
  exact build_stuck_at H hk V hN hoff h0 hK hw hagree

/-- **Where a move can start**: in a position of the board of a QBF, every pseudo-legal move, so
    every legal one, is a move of a piece on an active square. -/
theorem build_active (H : QOK n φ) (hk : kOf φ ≤ 4) (V : Variant)
    (hN : (V.N : Int) = (build n φ).N) {P : Position} (hep : P.ep = none)
    (hcas : P.castling = ⟨false, false, false, false⟩)
    (hoff : ∀ t, V.onBoard t = false → P.board t = none) {m : Move}
    (hm : m ∈ V.pseudoMoves P) :
    ∃ s, V.onBoard s = true ∧ m ∈ V.pieceMoves P s ∧ Active n φ P s := by
  obtain ⟨s, hs, hms⟩ := V.mem_pseudoMoves_iff.mp hm
  refine ⟨s, hs, hms, ?_⟩
  by_cases ha : Active n φ P s
  · exact ha
  · rw [pieceMoves_eq_nil_of_inactive H hk V hN hep hcas hoff ha] at hms
    cases hms

theorem build_active_legal (H : QOK n φ) (hk : kOf φ ≤ 4) (V : Variant)
    (hN : (V.N : Int) = (build n φ).N) {P : Position} (hep : P.ep = none)
    (hcas : P.castling = ⟨false, false, false, false⟩)
    (hoff : ∀ t, V.onBoard t = false → P.board t = none) {m : Move}
    (hm : m ∈ V.legalMoves P) :
    ∃ s, V.onBoard s = true ∧ m ∈ V.pieceMoves P s ∧ Active n φ P s :=
  build_active H hk V hN hep hcas hoff (List.mem_filter.mp hm).1

end LatticeChess.Instance

/-
  Lattice Chess N×N — Forced Wins and the Fifty-Move Rule
  ========================================================
  `winsWithin V k p`: the side to move can force checkmate within `k` of its own moves.
  `winsWithin50 V k p`: the same, but a position whose half-move clock has reached the
  fifty-move limit is a draw (checkmate still takes precedence, as in `getStatus`).

  Main results:
  * `winsWithin50_imp`: a forced win under the fifty-move rule is a forced win without it.
  * `winsWithin50_of_room`: if the clock has room for the whole win
    (`halfmove + 2k ≤ 2·L(N)`), a forced win without the rule is also one with it.

  Together: the fifty-move rule changes nothing about forced wins that are shorter than the
  limit. This is the padding step of the PSPACE-hardness proof (docs/COMPLEXITY.md §5):
  embed a hard position in a board large enough that `2·L(N)` exceeds the whole forced win.

  Both searches ignore the threefold-repetition and insufficient-material draws.
-/
import LatticeChess.Rules

namespace LatticeChess.Rules

open LatticeChess.Complexity (fiftyMoveLimit)

namespace Variant

variable (V : Variant)

/-- The side to move can force checkmate within `k` of its own moves (draw rules ignored). -/
def winsWithin : Nat → Position → Bool
  | 0, _ => false
  | k + 1, p => (V.legalMoves p).any fun m =>
      let q := V.play p m
      let replies := V.legalMoves q
      if replies.isEmpty then V.inCheck q.board q.turn
      else k != 0 && replies.all fun r => winsWithin k (V.play q r)

/-- Whatever the side to move plays, it is checkmated within `k` opponent moves. -/
def losesWithin (k : Nat) (p : Position) : Bool :=
  let ms := V.legalMoves p
  if ms.isEmpty then V.inCheck p.board p.turn
  else ms.all fun m => winsWithin V k (V.play p m)

/-- The position is a fifty-move draw (if it has a legal move; checkmate comes first). -/
def fiftyDraw (p : Position) : Bool :=
  V.fiftyMoveRule && decide (2 * fiftyMoveLimit V.N ≤ p.halfmove)

/-- `winsWithin` under the fifty-move rule: the winner may not move from, or leave the
    opponent in, a position where the fifty-move draw applies, unless it is checkmate. -/
def winsWithin50 : Nat → Position → Bool
  | 0, _ => false
  | k + 1, p => !V.fiftyDraw p && (V.legalMoves p).any fun m =>
      let q := V.play p m
      let replies := V.legalMoves q
      if replies.isEmpty then V.inCheck q.board q.turn
      else k != 0 && !V.fiftyDraw q && replies.all fun r => winsWithin50 k (V.play q r)

/-- A move adds at most one to the half-move clock. -/
theorem halfmove_play_le (p : Position) (m : Move) :
    (V.play p m).halfmove ≤ p.halfmove + 1 := by
  cases m <;> simp only [play, finish] <;> split <;> omega

/-- **A forced win under the fifty-move rule is a forced win without it.** -/
theorem winsWithin50_imp : ∀ (k : Nat) (p : Position),
    V.winsWithin50 k p = true → V.winsWithin k p = true
  | 0, _, h => by simp [winsWithin50] at h
  | k + 1, p, h => by
    simp only [winsWithin50, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    obtain ⟨_, m, hm, hwin⟩ := h
    simp only [winsWithin, List.any_eq_true]
    refine ⟨m, hm, ?_⟩
    by_cases hempty : (V.legalMoves (V.play p m)).isEmpty = true
    · simp only [hempty, ↓reduceIte] at hwin ⊢
      exact hwin
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true] at hwin ⊢
      obtain ⟨⟨hk, _⟩, hall⟩ := hwin
      exact ⟨hk, fun r hr => winsWithin50_imp k _ (hall r hr)⟩

/-- **The fifty-move rule cannot spoil a forced win that fits on the clock.** If the side to
    move can force mate within `k` moves without the rule, and `halfmove + 2k ≤ 2·L(N)`, it can
    force mate within `k` moves with the rule too. -/
theorem winsWithin50_of_room : ∀ (k : Nat) (p : Position),
    p.halfmove + 2 * k ≤ 2 * fiftyMoveLimit V.N →
    V.winsWithin k p = true → V.winsWithin50 k p = true
  | 0, _, _, h => by simp [winsWithin] at h
  | k + 1, p, hroom, h => by
    simp only [winsWithin, List.any_eq_true] at h
    obtain ⟨m, hm, hwin⟩ := h
    have hq := V.halfmove_play_le p m
    have hp_ok : V.fiftyDraw p = false := by
      simp only [fiftyDraw, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hq_ok : V.fiftyDraw (V.play p m) = false := by
      simp only [fiftyDraw, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    simp only [winsWithin50, hp_ok, Bool.not_false, Bool.true_and, List.any_eq_true]
    refine ⟨m, hm, ?_⟩
    by_cases hempty : (V.legalMoves (V.play p m)).isEmpty = true
    · simp only [hempty, ↓reduceIte] at hwin ⊢
      exact hwin
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true] at hwin ⊢
      obtain ⟨hk, hall⟩ := hwin
      refine ⟨⟨hk, by simp [hq_ok]⟩, fun r hr => ?_⟩
      have hr' := V.halfmove_play_le (V.play p m) r
      exact winsWithin50_of_room k _ (by omega) (hall r hr)

/-- With room on the clock the two notions agree exactly. -/
theorem winsWithin50_eq_of_room {k : Nat} {p : Position}
    (hroom : p.halfmove + 2 * k ≤ 2 * fiftyMoveLimit V.N) :
    V.winsWithin50 k p = V.winsWithin k p := by
  cases h : V.winsWithin k p
  · cases h50 : V.winsWithin50 k p
    · rfl
    · have := V.winsWithin50_imp k p h50; rw [h] at this; cases this
  · exact V.winsWithin50_of_room k p hroom h

end Variant

end LatticeChess.Rules

/-
  Lattice Chess N×N — The Queen Race at Every Length
  ==================================================
  `Gadgets.lean` checks the queen race, the timing primitive of Fraenkel and Lichtenstein's
  reduction, on seven 16×16 boards by running the rules. This file defines the race board by
  a formula, for every pair of route lengths and every board size, and proves that it is a
  race at every length.

  The board is `2H × 2H`. Each half belongs to one colour and is described in the half's own
  coordinates `(u, v)`: row `v = 0` meets the other half and the half's pawns face `+v`. The
  top half is White's (`(u, v)` is the square `(u, H + v)`); the bottom half is Black's, the
  same picture turned by 180° (`(u, v)` is `(2H - 1 - u, H - 1 - v)`). Both halves look the
  same in their own coordinates, so every lemma about "a half" is proved once and used for
  both colours.

  In a half with route length `a`, the owner's queen runs up a staircase of stairs
  `cₖ = (sx k, k + 2)`, `k = 0 … a + 1`, zigzagging between columns 4 and 5. Under every
  stair stands a bishop. Stair `c_{a+1}` is the line from `c_a` to the enemy king's pocket at
  the top of the staircase, and a rook stands where a pawn would check the king. Everything
  else is pawns.

  ### Proved here, for every board size `2H` and route lengths `a, b ≥ 1` (`H ≥ max(a, b) + 5`)
  * `board_race11` … `board_race33`: the formula draws exactly the seven boards of
    `Gadgets.lean`.
  * `stuck`: every pawn, bishop and rook of either half is stuck, wherever the queens are.
  * `king_move_check`: every king move walks into an attack.
  * `queen_moves`: from stair `k` the queen can only step to stair `k + 1` or `k - 1`.
  * `no_check`, `check_arrived`: no piece attacks the enemy king until the queen reaches
    stair `a`, and from there it gives check.
  * `mem_legalMoves`, `mated`: so the side to move has exactly the two queen steps, and when
    the other queen arrives it is checkmated.
  * `race_white_wins`, `race_white_loses`, `race_white_not_sooner`: White, to move, forces
    mate within `a` moves when `a ≤ b`; loses within `b` moves, whatever it plays, when
    `b < a`; and can never mate sooner than `a` moves. With the fifty-move rule on, nothing
    changes (`race_white_wins_with_fifty_move_rule`).
  * `gadget_races_from_family`: the race outcomes of `Gadgets.lean`, re-derived from these
    theorems instead of by search.

  Everything uses only Lean's standard axioms: no `sorry`, no `native_decide`.
-/
import LatticeChess.Walls
import LatticeChess.Gadgets

/-! ## General facts about the rules

Used below, but true of every variant and position. -/

namespace LatticeChess.Rules

theorem Color.opp_opp (c : Color) : c.opp.opp = c := by cases c <;> rfl

theorem Color.opp_ne (c : Color) : c.opp ≠ c := by cases c <;> decide

theorem Color.ne_opp (c : Color) : c ≠ c.opp := by cases c <;> decide

end LatticeChess.Rules

namespace LatticeChess.Rules.Variant

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

variable (V : Variant)

theorem mem_squares_of_onBoard {s : Sq} (h : V.onBoard s = true) : s ∈ V.squares := by
  rw [Variant.onBoard_iff] at h
  obtain ⟨x, y⟩ := s
  simp only [Variant.squares, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨y.toNat, by omega, x.toNat, by omega, by simp only [Prod.mk.injEq]; omega⟩

theorem mem_officerMoves_iff {bd : Board} {s : Sq} {pc : Piece} {m : Move} :
    m ∈ V.officerMoves bd s pc ↔ ∃ a b cap, (a, b, cap) ∈ V.atoms pc.kind ∧ ∃ w ∈ d4Orbit a b,
      ∃ t ∈ V.walk bd w s cap, (∀ q, bd t = some q → q.color ≠ pc.color) ∧ m = .step s t := by
  simp only [Variant.officerMoves, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, cap⟩, hatom, w, hw, t, ht, hm⟩
    refine ⟨a, b, cap, hatom, w, hw, t, ht, fun q hq => ?_, ?_⟩
    · rw [hq] at hm
      simp only at hm
      split at hm
      · cases hm
      · assumption
    · split at hm
      · split at hm
        · cases hm
        · exact (Option.some.inj hm).symm
      · exact (Option.some.inj hm).symm
  · rintro ⟨a, b, cap, hatom, w, hw, t, ht, hcol, rfl⟩
    refine ⟨(a, b, cap), hatom, w, hw, t, ht, ?_⟩
    cases hbt : bd t with
    | none => rfl
    | some q => simp only [ite_eq_right (hcol q hbt)]

theorem mem_walk_one {bd : Board} {w s t : Sq} :
    t ∈ V.walk bd w s 1 ↔ t = (s.1 + w.1, s.2 + w.2) ∧ V.onBoard t = true := by
  simp only [Variant.walk]
  split
  · rename_i hon
    split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      constructor <;> (try rintro rfl) <;> (try exact ⟨rfl, hon⟩) <;> (try rintro ⟨rfl, -⟩) <;>
      (try rfl)
  · rename_i hoff
    simp only [List.not_mem_nil, false_iff, not_and]
    rintro rfl
    simpa using hoff

/-- A king step goes to an adjacent square on the board not held by its own side. -/
theorem king_steps {bd : Board} {c : Color} {s : Sq} {m : Move}
    (hm : m ∈ V.officerMoves bd s ⟨c, .K⟩) :
    ∃ w : Sq, (w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1) ∧ m = .step s (s.1 + w.1, s.2 + w.2) ∧
      V.onBoard (s.1 + w.1, s.2 + w.2) = true ∧
      ∀ q, bd (s.1 + w.1, s.2 + w.2) = some q → q.color ≠ c := by
  obtain ⟨a, b, cap, hatom, w, hw, t, ht, hcol, rfl⟩ := (V.mem_officerMoves_iff).mp hm
  simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hatom
  rcases hatom with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · obtain ⟨rfl, hon⟩ := (V.mem_walk_one).mp ht
    exact ⟨w, by simp [hw], rfl, hon, hcol⟩

theorem kingSq?_eq {bd : Board} {c : Color} {k : Sq} (hk : V.onBoard k = true)
    (hbk : bd k = some ⟨c, .K⟩)
    (huniq : ∀ s, V.onBoard s = true → bd s = some ⟨c, .K⟩ → s = k) :
    V.kingSq? bd c = some k := by
  unfold Variant.kingSq?
  cases hf : V.squares.find? (fun s => decide (bd s = some ⟨c, .K⟩)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hbk) (hf k (V.mem_squares_of_onBoard hk))
  | some x =>
    have hx := List.find?_some hf
    have hxs := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hx
    rw [huniq x (V.mem_squares hxs) hx]

theorem attacked_of {bd : Board} {t s : Sq} {pc : Piece} {c : Color} (hs : V.onBoard s = true)
    (hbs : bd s = some pc) (hc : pc.color = c) (ha : V.attacksFrom bd s pc t = true) :
    V.attacked bd t c = true := by
  unfold Variant.attacked
  rw [List.any_eq_true]
  refine ⟨s, V.mem_squares_of_onBoard hs, ?_⟩
  rw [hbs]
  simp [hc, ha]

theorem attacked_eq_false {bd : Board} {t : Sq} {c : Color}
    (h : ∀ s pc, V.onBoard s = true → bd s = some pc → pc.color = c →
      V.attacksFrom bd s pc t = false) :
    V.attacked bd t c = false := by
  unfold Variant.attacked
  rw [List.any_eq_false]
  intro s hs
  cases hbs : bd s with
  | none => simp
  | some pc =>
    by_cases hc : pc.color = c
    · simp [hc, h s pc (V.mem_squares hs) hbs hc]
    · simp [hc]

theorem inCheck_eq {bd : Board} {c : Color} {k : Sq} (hk : V.onBoard k = true)
    (hbk : bd k = some ⟨c, .K⟩)
    (huniq : ∀ s, V.onBoard s = true → bd s = some ⟨c, .K⟩ → s = k) :
    V.inCheck bd c = V.attacked bd k c.opp := by
  unfold Variant.inCheck
  rw [V.kingSq?_eq hk hbk huniq]

theorem play_step_board (p : Position) (f t : Sq) :
    (V.play p (.step f t)).board = (p.board.set f none).set t (p.board f) := rfl

theorem mem_walk_succ {bd : Board} {w s t : Sq} {n : Nat} :
    t ∈ V.walk bd w s (n + 1) ↔ V.onBoard (s.1 + w.1, s.2 + w.2) = true ∧
      (t = (s.1 + w.1, s.2 + w.2) ∨
        (bd (s.1 + w.1, s.2 + w.2) = none ∧ t ∈ V.walk bd w (s.1 + w.1, s.2 + w.2) n)) := by
  simp only [Variant.walk]
  split
  · rename_i hon
    split
    · rename_i hnone
      simp only [List.mem_cons, hon, hnone, true_and]
    · rename_i q hq
      simp only [List.mem_singleton, hon, hq, reduceCtorEq, false_and, or_false, true_and]
  · rename_i hoff
    simp only [List.not_mem_nil, false_iff, not_and]
    intro h
    exact absurd h hoff

/-- What a non-pawn piece attacks: a square on one of its walks. -/
theorem attacksFrom_officer {bd : Board} {s t : Sq} {pc : Piece}
    (hk : pc.kind ≠ .P) :
    V.attacksFrom bd s pc t = true ↔
      ∃ a b cap, (a, b, cap) ∈ V.atoms pc.kind ∧ ∃ w ∈ d4Orbit a b, t ∈ V.walk bd w s cap := by
  have key : V.attacksFrom bd s pc t = (V.atoms pc.kind).any fun (a, b, cap) =>
      (d4Raw a b).any fun v => (V.walk bd v s cap).contains t := by
    unfold Variant.attacksFrom
    cases h : pc.kind <;> first | exact absurd h hk | rfl
  rw [key]
  simp only [List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a, b, cap⟩, hatom, w, hw, ht⟩
    exact ⟨a, b, cap, hatom, w, (mem_d4Orbit_iff a b w).mpr hw, ht⟩
  · rintro ⟨a, b, cap, hatom, w, hw, ht⟩
    exact ⟨(a, b, cap), hatom, w, (mem_d4Orbit_iff a b w).mp hw, ht⟩

/-- A piece whose first step in every direction is blocked attacks only those first squares. -/
theorem attacks_of_blocked {bd : Board} {s t : Sq} {pc : Piece}
    (hk : pc.kind ≠ .P)
    (hblk : ∀ a b cap, (a, b, cap) ∈ V.atoms pc.kind → ∀ w ∈ d4Orbit a b,
      V.onBoard (s.1 + w.1, s.2 + w.2) = true → bd (s.1 + w.1, s.2 + w.2) ≠ none)
    (h : V.attacksFrom bd s pc t = true) :
    ∃ a b cap, (a, b, cap) ∈ V.atoms pc.kind ∧ ∃ w ∈ d4Orbit a b,
      t = (s.1 + w.1, s.2 + w.2) ∧ V.onBoard t = true := by
  obtain ⟨a, b, cap, hatom, w, hw, ht⟩ := (V.attacksFrom_officer hk).mp h
  refine ⟨a, b, cap, hatom, w, hw, ?_⟩
  cases cap with
  | zero => simp [Variant.walk] at ht
  | succ n =>
    obtain ⟨hon, ht | ⟨hnone, -⟩⟩ := (V.mem_walk_succ).mp ht
    · exact ⟨ht, ht ▸ hon⟩
    · exact absurd hnone (hblk a b (n + 1) hatom w hw hon)

/-- A king attacks only the squares next to it. -/
theorem attacks_king {bd : Board} {s t : Sq} {c : Color}
    (h : V.attacksFrom bd s ⟨c, .K⟩ t = true) :
    ∃ w : Sq, (w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1) ∧ t = (s.1 + w.1, s.2 + w.2) := by
  obtain ⟨a, b, cap, hatom, w, hw, ht⟩ := (V.attacksFrom_officer (by simp)).mp h
  simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hatom
  rcases hatom with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · exact ⟨w, by simp [hw], ((V.mem_walk_one).mp ht).1⟩

/-- A move of a non-pawn piece of the side to move is pseudo-legal. -/
theorem mem_pseudoMoves_of_officer {p : Position} {s : Sq}
    {pc : Piece} {m : Move} (hs : V.onBoard s = true) (hbs : p.board s = some pc)
    (hc : pc.color = p.turn) (hk : pc.kind ≠ .P) (hm : m ∈ V.officerMoves p.board s pc) :
    m ∈ V.pseudoMoves p := by
  unfold Variant.pseudoMoves
  rw [List.mem_flatMap]
  refine ⟨s, V.mem_squares_of_onBoard hs, ?_⟩
  rw [hbs]
  simp only [hc, ↓reduceIte]
  cases h : pc.kind <;> first | exact absurd h hk | exact hm | exact List.mem_append_left _ hm

/-- One step from `s` straight to `t` is the first square of the walk in direction `t - s`. -/
theorem step_mem_walk {bd : Board} {s t : Sq} {n : Nat}
    (hon : V.onBoard t = true) : t ∈ V.walk bd (t.1 - s.1, t.2 - s.2) s (n + 1) := by
  have e : ((s.1 + (t.1 - s.1), s.2 + (t.2 - s.2)) : Sq) = t := by
    obtain ⟨x, y⟩ := t; simp only [Prod.mk.injEq]; omega
  rw [V.mem_walk_succ, e]
  exact ⟨hon, Or.inl rfl⟩

theorem updateCastling_none (c : Color) (km : Bool) (f t : Sq) :
    V.updateCastling ⟨false, false, false, false⟩ c km f t = ⟨false, false, false, false⟩ := by
  unfold Variant.updateCastling
  cases km <;> cases c <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> rfl

end LatticeChess.Rules.Variant

namespace LatticeChess.RaceFamily

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff d4Orbit_neg)
open LatticeChess.Rules

/-- Column of stair `i`: the staircase zigzags between columns 4 and 5. (A macro, so that
    `omega` sees the arithmetic.) -/
local macro "sx" i:term:max : term => `((4 : Int) + $i % 2)

/-! ## One half of the board, in its own coordinates -/

/-- The classes of squares in a half. -/
inductive Tag
  | stair | bishop | king | rook | pawn
  deriving DecidableEq, Repr

/-- The class of square `(u, v)` in a half whose queen route has length `a`. -/
def tag (a u v : Int) : Tag :=
  if 2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2) then .stair
  else if 1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1) then .bishop
  else if u = 2 * sx (a + 1) - sx a ∧ v = a + 4 then .king
  else if u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3 then .rook
  else .pawn

/-- What stands on `(u, v)` in the half owned by `c`, with route length `a` and the queen on
    stair `q`: all of it is `c`'s, except the enemy king in its pocket. -/
def halfPiece (c : Color) (a q u v : Int) : Option Piece :=
  match tag a u v with
  | .stair => if v = q + 2 then some ⟨c, .Q⟩ else none
  | .bishop => some ⟨c, .B⟩
  | .king => some ⟨c.opp, .K⟩
  | .rook => some ⟨c, .R⟩
  | .pawn => some ⟨c, .P⟩

theorem tag_spec (a u v : Int) :
    (tag a u v = .stair ∧ (2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2))) ∨
    (tag a u v = .bishop ∧ (1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1))) ∨
    (tag a u v = .king ∧ (u = 2 * sx (a + 1) - sx a ∧ v = a + 4)) ∨
    (tag a u v = .rook ∧ (u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3)) ∨
    (tag a u v = .pawn ∧ ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∧
      ¬(1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1)) ∧ ¬(u = 2 * sx (a + 1) - sx a ∧ v = a + 4) ∧
      ¬(u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3)) := by
  by_cases h1 : 2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)
  · exact Or.inl ⟨by rw [tag, ite_eq_left h1], h1⟩
  by_cases h2 : 1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1)
  · exact Or.inr (Or.inl ⟨by rw [tag, ite_eq_right h1, ite_eq_left h2], h2⟩)
  by_cases h3 : u = 2 * sx (a + 1) - sx a ∧ v = a + 4
  · exact Or.inr (Or.inr (Or.inl
      ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3], h3⟩))
  by_cases h4 : u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4], h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by rw [tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4],
        h1, h2, h3, h4⟩)))

section halfPiece

variable {c : Color} {a q u v : Int}

/-- Inversion: what a piece found in a half can be. -/
theorem hp_inv {pc : Piece} (h : halfPiece c a q u v = some pc) :
    (pc = ⟨c, .Q⟩ ∧ (2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∧ v = q + 2) ∨
    (pc = ⟨c, .B⟩ ∧ (1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1))) ∨
    (pc = ⟨c.opp, .K⟩ ∧ (u = 2 * sx (a + 1) - sx a ∧ v = a + 4)) ∨
    (pc = ⟨c, .R⟩ ∧ (u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3)) ∨
    (pc = ⟨c, .P⟩ ∧ ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∧
      ¬(1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1)) ∧ ¬(u = 2 * sx (a + 1) - sx a ∧ v = a + 4) ∧
      ¬(u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3)) := by
  rcases tag_spec a u v with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
    simp only [halfPiece, ht] at h
  · split at h
    · exact Or.inl ⟨(Option.some.inj h).symm, hc, by assumption⟩
    · cases h
  · exact Or.inr (Or.inl ⟨(Option.some.inj h).symm, hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(Option.some.inj h).symm, hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(Option.some.inj h).symm, hc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(Option.some.inj h).symm, hc⟩)))

/-- The only empty squares of a half are the stairs without the queen. -/
theorem hp_none_inv (h : halfPiece c a q u v = none) :
    (2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∧ v ≠ q + 2 := by
  rcases tag_spec a u v with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
    simp only [halfPiece, ht] at h
  · split at h
    · cases h
    · exact ⟨hc, by assumption⟩
  all_goals cases h

theorem hp_own (hs : ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∨ v = q + 2)
    (hk : ¬(u = 2 * sx (a + 1) - sx a ∧ v = a + 4)) :
    ∃ pc, halfPiece c a q u v = some pc ∧ pc.color = c := by
  rcases tag_spec a u v with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
    simp only [halfPiece, ht]
  · rw [ite_eq_left (by omega)]; exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact absurd hc hk
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem hp_some (hs : ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∨ v = q + 2) :
    halfPiece c a q u v ≠ none := by
  intro h
  have := hp_none_inv h
  omega

theorem hp_pawn (h1 : ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)))
    (h2 : ¬(1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1))) (h3 : ¬(u = 2 * sx (a + 1) - sx a ∧ v = a + 4))
    (h4 : ¬(u = 3 * sx (a + 1) - 2 * sx a ∧ v = a + 3)) : halfPiece c a q u v = some ⟨c, .P⟩ := by
  rw [halfPiece, tag, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem hp_queen (h : 2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) (hq : v = q + 2) :
    halfPiece c a q u v = some ⟨c, .Q⟩ := by
  rw [halfPiece, tag, ite_eq_left h]
  exact ite_eq_left hq

theorem hp_empty (h : 2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) (hq : v ≠ q + 2) :
    halfPiece c a q u v = none := by
  rw [halfPiece, tag, ite_eq_left h]
  exact ite_eq_right hq

theorem hp_king (h : u = 2 * sx (a + 1) - sx a ∧ v = a + 4) :
    halfPiece c a q u v = some ⟨c.opp, .K⟩ := by
  have h1 : ¬(2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) := by omega
  have h2 : ¬(1 ≤ v ∧ v ≤ a + 2 ∧ u = sx (v - 1)) := by omega
  rw [halfPiece, tag, ite_eq_right h1, ite_eq_right h2, ite_eq_left h]

end halfPiece

/-! ## The whole board -/

/-- The square of local square `(u, v)` of the half owned by `d`. Rows `v < 0` of a half's
    coordinates are the other half (`glob_flip`). -/
def glob (H : Int) : Color → Int → Int → Sq
  | .white, u, v => (u, H + v)
  | .black, u, v => (2 * H - 1 - u, H - 1 - v)

/-- The race board on `2H × 2H`: in the half owned by `c` the queen route has length `L c`
    and the queen stands on stair `S c`. -/
def board (H : Int) (L S : Color → Int) : Board := fun s =>
  if 0 ≤ s.1 ∧ s.1 < 2 * H ∧ 0 ≤ s.2 ∧ s.2 < 2 * H then
    if H ≤ s.2 then halfPiece .white (L .white) (S .white) s.1 (s.2 - H)
    else halfPiece .black (L .black) (S .black) (2 * H - 1 - s.1) (H - 1 - s.2)
  else none

/-- The race position, `turn` to move, with no castling rights and no en-passant trail. -/
def racePos (H : Int) (L S : Color → Int) (turn : Color) (h : Nat) : Position :=
  { board := board H L S, turn, castling := ⟨false, false, false, false⟩, ep := none,
    halfmove := h }

/-- A value for each colour: `x` for White, `y` for Black. -/
def both (x y : Int) : Color → Int
  | .white => x
  | .black => y

theorem glob_flip (H : Int) (d : Color) (u v : Int) :
    glob H d u v = glob H d.opp (2 * H - 1 - u) (-1 - v) := by
  cases d <;> simp only [glob, Color.opp, Prod.mk.injEq, true_and, and_true] <;> omega

theorem glob_surj (H : Int) (d : Color) (s : Sq) : ∃ u v, s = glob H d u v := by
  obtain ⟨x, y⟩ := s
  cases d
  · exact ⟨x, y - H, by simp only [glob, Prod.mk.injEq, true_and]; omega⟩
  · exact ⟨2 * H - 1 - x, H - 1 - y, by simp only [glob, Prod.mk.injEq]; omega⟩

theorem glob_inj {H : Int} {d : Color} {u v u' v' : Int} (h : glob H d u v = glob H d u' v') :
    u = u' ∧ v = v' := by
  cases d <;> simp only [glob, Prod.mk.injEq] at h <;> omega

/-- A global step `w` from a square of the half owned by `d` is the local step
    `pawnDir d • w` (the identity for White, a half-turn for Black). -/
theorem glob_add (H : Int) (d : Color) (u v : Int) (w : Sq) :
    (((glob H d u v).1 + w.1, (glob H d u v).2 + w.2) : Sq) =
      glob H d (u + pawnDir d * w.1) (v + pawnDir d * w.2) := by
  cases d <;> simp only [glob, pawnDir, Prod.mk.injEq, true_and, and_true] <;> omega

theorem glob_pawn (H : Int) (d : Color) (u v dx : Int) :
    (((glob H d u v).1 + dx, (glob H d u v).2 + pawnDir d) : Sq) =
      glob H d (u + pawnDir d * dx) (v + 1) := by
  cases d <;> simp only [glob, pawnDir, Prod.mk.injEq, true_and, and_true] <;> omega

theorem glob_fwd (H : Int) (d : Color) (u v : Int) :
    (((glob H d u v).1, (glob H d u v).2 + pawnDir d) : Sq) = glob H d u (v + 1) := by
  cases d <;> simp only [glob, pawnDir, Prod.mk.injEq, true_and, and_true] <;> omega

theorem pawnDir_cases (d : Color) : pawnDir d = 1 ∨ pawnDir d = -1 := by
  cases d <;> simp [pawnDir]

/-- Local directions: the D₄ orbit seen from either half is the same set. -/
theorem local_dir {a b : Nat} {w : Sq} (hw : w ∈ d4Orbit a b) (d : Color) :
    (pawnDir d * w.1, pawnDir d * w.2) ∈ d4Raw a b := by
  cases d
  · simp only [pawnDir, Int.one_mul]
    exact (mem_d4Orbit_iff a b w).mp hw
  · obtain ⟨w1, w2⟩ := w
    have := d4Orbit_neg hw
    rw [mem_d4Orbit_iff] at this
    simpa only [pawnDir, Int.neg_one_mul] using this

section board

variable {H : Int} {L S : Color → Int}

theorem onBoard_glob {V : Variant} (hN : (V.N : Int) = 2 * H) (d : Color) (u v : Int) :
    V.onBoard (glob H d u v) = true ↔ 0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H := by
  rw [Variant.onBoard_iff, hN]
  cases d <;> simp only [glob] <;> omega

theorem board_glob (d : Color) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H) (hv : 0 ≤ v)
    (hv' : v < H) : board H L S (glob H d u v) = halfPiece d (L d) (S d) u v := by
  cases d
  · have h1 : 0 ≤ u ∧ u < 2 * H ∧ 0 ≤ H + v ∧ H + v < 2 * H := by omega
    have h2 : H ≤ H + v := by omega
    simp only [board, glob, h1, h2, and_self, ↓reduceIte, show H + v - H = v by omega]
  · have h1 : 0 ≤ 2 * H - 1 - u ∧ 2 * H - 1 - u < 2 * H ∧ 0 ≤ H - 1 - v ∧ H - 1 - v < 2 * H := by
      omega
    have h2 : ¬H ≤ H - 1 - v := by omega
    simp only [board, glob, h1, h2, and_self, ↓reduceIte,
      show 2 * H - 1 - (2 * H - 1 - u) = u by omega, show H - 1 - (H - 1 - v) = v by omega]

theorem board_glob_other (d : Color) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H) (hv : -H ≤ v)
    (hv' : v < 0) :
    board H L S (glob H d u v) = halfPiece d.opp (L d.opp) (S d.opp) (2 * H - 1 - u) (-1 - v) := by
  rw [glob_flip]
  exact board_glob d.opp (by omega) (by omega) (by omega) (by omega)

theorem board_glob_off (d : Color) {u v : Int} (h : ¬(0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H)) :
    board H L S (glob H d u v) = none := by
  cases d
  · have h1 : ¬(0 ≤ u ∧ u < 2 * H ∧ 0 ≤ H + v ∧ H + v < 2 * H) := by omega
    simp only [board, glob, h1, ↓reduceIte]
  · have h1 : ¬(0 ≤ 2 * H - 1 - u ∧ 2 * H - 1 - u < 2 * H ∧ 0 ≤ H - 1 - v ∧ H - 1 - v < 2 * H) := by
      omega
    simp only [board, glob, h1, ↓reduceIte]

/-- Every piece on the race board, seen from the half it stands in. -/
theorem board_some {s : Sq} {pc : Piece} (h : board H L S s = some pc) :
    ∃ d u v, s = glob H d u v ∧ 0 ≤ u ∧ u < 2 * H ∧ 0 ≤ v ∧ v < H ∧
      halfPiece d (L d) (S d) u v = some pc := by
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

end board

/-- The square of the queen in the half owned by `c`. -/
def queenSq (H : Int) (S : Color → Int) (c : Color) : Sq := glob H c (sx (S c)) (S c + 2)

/-- The square of `c`'s king: the pocket at the top of the other half's staircase. -/
def kingSq (H : Int) (L : Color → Int) (c : Color) : Sq :=
  glob H c.opp (2 * sx (L c.opp + 1) - sx (L c.opp)) (L c.opp + 4)

/-! ## Walls are stuck, for every board size and route length -/

section stuck

variable {V : Variant} {H : Int} {L S : Color → Int}

/-- Every pawn, bishop and rook of a half is stuck (seen in the half's own coordinates). -/
theorem stuck_local (hN : (V.N : Int) = 2 * H) (d : Color) (hL : 0 ≤ L d) (hH : L d + 5 ≤ H)
    {p : Position} (hp : p.board = board H L S) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H)
    (hv : 0 ≤ v) (hv' : v < H) {pc : Piece} (hpc : halfPiece d (L d) (S d) u v = some pc)
    (hk : pc.kind = .P ∨ pc.kind = .B ∨ pc.kind = .R) : V.Stuck p (glob H d u v) pc := by
  have hσ := pawnDir_cases d
  rcases hp_inv hpc with ⟨rfl, -⟩ | ⟨rfl, hB⟩ | ⟨rfl, -⟩ | ⟨rfl, hR⟩ | ⟨rfl, hP⟩
  · simp at hk
  · -- a bishop: its four diagonal neighbours are its own pieces
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte]
    intro a' b' cap hatom w hw _
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, -⟩ := hatom
    have he := local_dir hw d
    rw [hp, glob_add]
    generalize pawnDir d * w.1 = e1 at he ⊢
    generalize pawnDir d * w.2 = e2 at he ⊢
    simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
    exact hp_own (Or.inl (by omega)) (by omega)
  · simp at hk
  · -- the rook: its four neighbours are its own pieces
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte]
    intro a' b' cap hatom w hw _
    simp only [Variant.atoms, List.mem_singleton, Prod.mk.injEq] at hatom
    obtain ⟨rfl, rfl, -⟩ := hatom
    have he := local_dir hw d
    rw [hp, glob_add]
    generalize pawnDir d * w.1 = e1 at he ⊢
    generalize pawnDir d * w.2 = e2 at he ⊢
    simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rw [board_glob d (by omega) (by omega) (by omega) (by omega)]
    exact hp_own (Or.inl (by omega)) (by omega)
  · -- a pawn: blocked ahead (no pawn stands under a stair), and its forward diagonals hold
    -- no enemy (the enemy king's lower diagonals are a stair and the rook)
    simp only [Variant.Stuck, ↓reduceIte]
    refine ⟨fun hon => ?_, fun dx hdx q hq => ?_⟩
    · rw [glob_fwd, onBoard_glob hN] at hon
      rw [hp, glob_fwd, board_glob d (by omega) (by omega) (by omega) (by omega)]
      exact hp_some (Or.inl (by omega))
    · rw [hp, glob_pawn] at hq
      rcases hdx with rfl | rfl
      · by_cases hon : 0 ≤ u + pawnDir d * -1 ∧ u + pawnDir d * -1 < 2 * H ∧ -H ≤ v + 1 ∧ v + 1 < H
        · rw [board_glob d (by omega) (by omega) (by omega) (by omega)] at hq
          rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hK⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          all_goals first | rfl | (exfalso; omega)
        · rw [board_glob_off d hon] at hq
          cases hq
      · by_cases hon : 0 ≤ u + pawnDir d * 1 ∧ u + pawnDir d * 1 < 2 * H ∧ -H ≤ v + 1 ∧ v + 1 < H
        · rw [board_glob d (by omega) (by omega) (by omega) (by omega)] at hq
          rcases hp_inv hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hK⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          all_goals first | rfl | (exfalso; omega)
        · rw [board_glob_off d hon] at hq
          cases hq

/-- **Walls are stuck:** on every race board, for every board size and route length and
    wherever the queens stand, every pawn, bishop and rook of either colour is stuck. -/
theorem stuck (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    {p : Position} (hp : p.board = board H L S) {s : Sq} {pc : Piece}
    (hs : p.board s = some pc) (hk : pc.kind = .P ∨ pc.kind = .B ∨ pc.kind = .R) :
    V.Stuck p s pc := by
  rw [hp] at hs
  obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hs
  exact stuck_local hN d (hL d) (hH d) hp hu hu' hv hv' hpc hk

/-- **Only the queen and the king can move:** every pseudo-legal move of the side to move
    is a queen move or a king move. -/
theorem mem_pseudoMoves (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    {c : Color} {n : Nat} {m : Move} (h : m ∈ V.pseudoMoves (racePos H L S c n)) :
    m ∈ V.officerMoves (board H L S) (queenSq H S c) ⟨c, .Q⟩ ∨
    m ∈ V.officerMoves (board H L S) (kingSq H L c) ⟨c, .K⟩ := by
  obtain ⟨s, pc, -, hs, hcol, hm⟩ := V.mem_pseudoMoves h
  have hst := fun hk => stuck (V := V) hN hL hH (p := racePos H L S c n) rfl hs hk
  have hcas : (racePos H L S c n).castling = ⟨false, false, false, false⟩ := rfl
  obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hs
  rcases hp_inv hpc with ⟨rfl, hQ, hq⟩ | ⟨rfl, -⟩ | ⟨rfl, hK⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · -- the queen
    simp only [racePos] at hcol
    subst hcol
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · left
      have hsq : glob H d u v = queenSq H S d := by
        simp only [queenSq]
        rw [show u = sx (S d) by omega, show v = S d + 2 by omega]
      rw [← hsq]
      exact hm
    · cases hk
  · -- a bishop
    have := hst (Or.inr (Or.inl rfl))
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at this
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · rw [V.officerMoves_eq_nil this] at hm
      cases hm
    · cases hk
  · -- the king, in the other half
    simp only [racePos] at hcol
    have hd : d = c.opp := by rw [← hcol, Color.opp_opp]
    subst hd
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨-, hm⟩
    · cases hk
    · right
      have hsq : glob H c.opp u v = kingSq H L c := by
        simp only [kingSq]
        rw [hK.1, hK.2]
      rw [← hsq]
      rw [Color.opp_opp] at hm
      exact hm
    · rw [V.castleMoves_eq_nil hcas] at hm
      cases hm
  · -- the rook
    have := hst (Or.inr (Or.inr rfl))
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at this
    rcases hm with ⟨hk, -⟩ | ⟨-, hm⟩ | ⟨hk, -⟩
    · cases hk
    · rw [V.officerMoves_eq_nil this] at hm
      cases hm
    · cases hk
  · -- a pawn
    have := hst (Or.inl rfl)
    simp only [Variant.Stuck, ↓reduceIte] at this
    rcases hm with ⟨-, hm⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
    · rw [V.pawnMoves_eq_nil rfl this.1 this.2] at hm
      cases hm
    · exact absurd rfl hk
    · cases hk

end stuck


/-- A pawn of the half's owner attacks the two squares diagonally ahead of it, in the half's
    own coordinates. -/
theorem pawn_attacks_glob {V : Variant} {bd : Board} {H : Int} {d : Color} {u v tu tv : Int} :
    V.attacksFrom bd (glob H d u v) ⟨d, .P⟩ (glob H d tu tv) = true ↔
      tv = v + 1 ∧ (tu = u + 1 ∨ tu = u - 1) := by
  simp only [Variant.attacksFrom, decide_eq_true_eq]
  cases d <;> simp only [glob, pawnDir] <;> omega

/-! ## The kings cannot move -/

section kings

variable {V : Variant} {H : Int} {L S : Color → Int}

theorem board_kingSq (c : Color) (hL : 0 ≤ L c.opp) (hH : L c.opp + 5 ≤ H) :
    board H L S (kingSq H L c) = some ⟨c, .K⟩ := by
  unfold kingSq
  rw [board_glob c.opp (by omega) (by omega) (by omega) (by omega), hp_king ⟨rfl, rfl⟩,
    Color.opp_opp]

theorem board_king_unique {c : Color} {s : Sq} (h : board H L S s = some ⟨c, .K⟩) :
    s = kingSq H L c := by
  obtain ⟨d, u, v, rfl, -, -, -, -, hpc⟩ := board_some h
  rcases hp_inv hpc with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, hK⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    simp only [Piece.mk.injEq, reduceCtorEq, and_false, and_true] at h1
  have hd : d = c.opp := by rw [h1, Color.opp_opp]
  subst hd
  simp only [kingSq]
  rw [hK.1, hK.2]

/-- Around a king's pocket, a pawn of the pocket's owner covers each of the king's
    neighbours, and none of those pawns stands on the king's own square. (`e` is the king's
    step in the half's coordinates.) -/
theorem king_witness {A e1 e2 : Int} (he : (e1, e2) ∈ d4Raw 0 1 ∨ (e1, e2) ∈ d4Raw 1 1) :
    ∃ f : Int, (f = 1 ∨ f = -1) ∧
      ¬(2 ≤ A + 3 + e2 ∧ A + 3 + e2 ≤ A + 3 ∧
        2 * sx (A + 1) - sx A + e1 + f = sx (A + 3 + e2 - 2)) ∧
      ¬(1 ≤ A + 3 + e2 ∧ A + 3 + e2 ≤ A + 2 ∧
        2 * sx (A + 1) - sx A + e1 + f = sx (A + 3 + e2 - 1)) ∧
      ¬(2 * sx (A + 1) - sx A + e1 + f = 2 * sx (A + 1) - sx A ∧ A + 3 + e2 = A + 4) ∧
      ¬(2 * sx (A + 1) - sx A + e1 + f = 3 * sx (A + 1) - 2 * sx A ∧ A + 3 + e2 = A + 3) := by
  simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases Int.emod_two_eq A with hA | hA <;>
  rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  first
    | exact ⟨1, Or.inl rfl, by omega, by omega, by omega, by omega⟩
    | exact ⟨-1, Or.inr rfl, by omega, by omega, by omega, by omega⟩


/-- **Every king move walks into an attack**, as long as the queen of the king's host half
    is not on the last stair of its route (it never gets there). -/
theorem king_move_check (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c)
    (hH : ∀ c, L c + 5 ≤ H) {c : Color} (hS : S c.opp ≤ L c.opp) {p : Position}
    (hp : p.board = board H L S) {m : Move}
    (hm : m ∈ V.officerMoves (board H L S) (kingSq H L c) ⟨c, .K⟩) :
    V.inCheck (V.play p m).board c = true := by
  obtain ⟨w, hw, rfl, hon, hcol⟩ := V.king_steps hm
  have hL' := hL c.opp
  have hH' := hH c.opp
  have hbK0 := board_kingSq (S := S) c (hL c.opp) (hH c.opp)
  generalize hA : L c.opp = A at hL' hH' hS
  -- the king's square and its target, in the host half's coordinates
  have hK : kingSq H L c = glob H c.opp (2 * sx (A + 1) - sx A) (A + 4) := by
    simp only [kingSq, hA]
  have he : (pawnDir c.opp * w.1, pawnDir c.opp * w.2) ∈ d4Raw 0 1 ∨
      (pawnDir c.opp * w.1, pawnDir c.opp * w.2) ∈ d4Raw 1 1 := by
    rcases hw with hw | hw
    · exact Or.inl (local_dir hw c.opp)
    · exact Or.inr (local_dir hw c.opp)
  rw [hK] at hbK0
  rw [hK, glob_add] at hon hcol ⊢
  generalize pawnDir c.opp * w.1 = e1 at he hon hcol ⊢
  generalize pawnDir c.opp * w.2 = e2 at he hon hcol ⊢
  have he' : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
      ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1)) := by
    simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    omega
  have hon' := (onBoard_glob hN _ _ _).mp hon
  obtain ⟨f, hf, hw1, hw2, hw3, hw4⟩ := king_witness (A := A) he
  have htK : glob H c.opp (2 * sx (A + 1) - sx A + e1) (A + 4 + e2) ≠
      glob H c.opp (2 * sx (A + 1) - sx A) (A + 4) := by
    intro h; have := glob_inj h; omega
  rw [V.play_step_board, hp, hbK0]
  rw [V.inCheck_eq hon (Board.set_same _ _ _)]
  · -- the witness pawn
    have hws_on : V.onBoard (glob H c.opp (2 * sx (A + 1) - sx A + e1 + f) (A + 3 + e2)) = true :=
      (onBoard_glob hN _ _ _).mpr (by omega)
    have hwst : glob H c.opp (2 * sx (A + 1) - sx A + e1 + f) (A + 3 + e2) ≠
        glob H c.opp (2 * sx (A + 1) - sx A + e1) (A + 4 + e2) := by
      intro h; have := glob_inj h; omega
    have hwsK : glob H c.opp (2 * sx (A + 1) - sx A + e1 + f) (A + 3 + e2) ≠
        glob H c.opp (2 * sx (A + 1) - sx A) (A + 4) := by
      intro h; have := glob_inj h; omega
    have hbws : board H L S (glob H c.opp (2 * sx (A + 1) - sx A + e1 + f) (A + 3 + e2)) =
        some ⟨c.opp, .P⟩ := by
      rw [board_glob c.opp (by omega) (by omega) (by omega) (by omega), hA]
      exact hp_pawn hw1 hw2 hw3 hw4
    apply V.attacked_of hws_on (pc := ⟨c.opp, .P⟩)
    · rw [Board.set_ne _ _ hwst, Board.set_ne _ _ hwsK, hbws]
    · rfl
    · rw [pawn_attacks_glob]
      clear hcol hbws hbK0 hp hm hws_on hwst hwsK htK hon he hw hw1 hw2 hw3 hw4
      omega
  · intro s _ hs
    by_cases hst : s = glob H c.opp (2 * sx (A + 1) - sx A + e1) (A + 4 + e2)
    · exact hst
    · rw [Board.set_ne _ _ hst] at hs
      by_cases hsK : s = glob H c.opp (2 * sx (A + 1) - sx A) (A + 4)
      · rw [hsK, Board.set_same] at hs
        cases hs
      · rw [Board.set_ne _ _ hsK] at hs
        exact absurd (board_king_unique hs) (by rw [hK]; exact hsK)

end kings

/-! ## The queens: one stair at a time -/

/-- Stair `k` of the half owned by `c`. -/
def stairSq (H : Int) (c : Color) (k : Int) : Sq := glob H c (sx k) (k + 2)

theorem queenSq_eq (H : Int) (S : Color → Int) (c : Color) : queenSq H S c = stairSq H c (S c) :=
  rfl

section queens

variable {V : Variant} {H : Int} {L S : Color → Int}

theorem hp_none_or_own {c : Color} {a q u v : Int}
    (hk : ¬(u = 2 * sx (a + 1) - sx a ∧ v = a + 4)) :
    halfPiece c a q u v = none ∨ ∃ pc, halfPiece c a q u v = some pc ∧ pc.color = c := by
  cases h : halfPiece c a q u v with
  | none => exact Or.inl rfl
  | some pc =>
    right
    rcases hp_inv h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, hK⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first | exact ⟨_, rfl, rfl⟩ | exact absurd hK hk

theorem board_queen (c : Color) (hS0 : 0 ≤ S c) (hS : S c ≤ L c + 1) (hH : L c + 5 ≤ H) :
    board H L S (queenSq H S c) = some ⟨c, .Q⟩ := by
  unfold queenSq
  rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
  exact hp_queen (by omega) rfl

theorem board_stair_empty (c : Color) {k : Int} (hk0 : 0 ≤ k) (hk : k ≤ L c + 1)
    (hkS : k ≠ S c) (hH : L c + 5 ≤ H) : board H L S (stairSq H c k) = none := by
  unfold stairSq
  rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
  exact hp_empty (by omega) (by omega)

/-- The global direction from one stair to the next is a diagonal. -/
theorem stair_dir (H : Int) (c : Color) (k k' : Int) (hk : k' = k + 1 ∨ k' = k - 1) :
    ((stairSq H c k').1 - (stairSq H c k).1, (stairSq H c k').2 - (stairSq H c k).2) ∈
      d4Orbit 1 1 := by
  rw [mem_d4Orbit_iff]
  have h : ∀ e1 e2 : Int, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e1, e2) ∈ d4Raw 1 1 := by
    rintro e1 e2 (rfl | rfl) (rfl | rfl) <;> decide
  apply h <;> cases c <;> simp only [stairSq, glob] <;> omega

/-- **The queen's rays.** From stair `k < a`, each ray of the queen meets only an empty stair
    next to it (`k ± 1`) and then its own pieces: it attacks nothing of the enemy. -/
theorem queen_ray (hN : (V.N : Int) = 2 * H) (c : Color) (hL : 0 ≤ L c) (hH : L c + 5 ≤ H)
    (hS0 : 0 ≤ S c) (hS : S c ≤ L c - 1) {w : Sq} (hw : w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1)
    {n : Nat} {t : Sq} (ht : t ∈ V.walk (board H L S) w (queenSq H S c) n) :
    (board H L S t = none ∧
      (t = stairSq H c (S c + 1) ∨ (1 ≤ S c ∧ t = stairSq H c (S c - 1)))) ∨
    (∃ q, board H L S t = some q ∧ q.color = c) := by
  have he : (pawnDir c * w.1, pawnDir c * w.2) ∈ d4Raw 0 1 ∨
      (pawnDir c * w.1, pawnDir c * w.2) ∈ d4Raw 1 1 := by
    rcases hw with hw | hw
    · exact Or.inl (local_dir hw c)
    · exact Or.inr (local_dir hw c)
  unfold queenSq at ht
  cases n with
  | zero => simp [Variant.walk] at ht
  | succ n =>
    rw [V.mem_walk_succ, glob_add] at ht
    obtain ⟨hon1, ht | ⟨hnone1, ht⟩⟩ := ht
    · -- the first square
      subst ht
      rw [onBoard_glob hN] at hon1
      generalize pawnDir c * w.1 = e1 at he hon1 ⊢
      generalize pawnDir c * w.2 = e2 at he hon1 ⊢
      have he' : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
          ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1)) := by
        simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
        omega
      clear he
      rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
      rcases hp_none_or_own (c := c) (a := L c) (q := S c) (u := sx (S c) + e1)
        (v := S c + 2 + e2) (by omega) with h | h
      · left
        refine ⟨h, ?_⟩
        have hst := hp_none_inv h
        unfold stairSq
        by_cases he2 : e2 = 1
        · left
          rw [show sx (S c) + e1 = sx (S c + 1) by omega, show S c + 2 + e2 = S c + 1 + 2 by omega]
        · right
          refine ⟨by omega, ?_⟩
          rw [show sx (S c) + e1 = sx (S c - 1) by omega, show S c + 2 + e2 = S c - 1 + 2 by omega]
      · right; exact h
    · -- beyond the first square, which must be an empty stair, lies one of the queen's own
      cases n with
      | zero => simp [Variant.walk] at ht
      | succ n =>
        rw [V.mem_walk_succ, glob_add] at ht
        obtain ⟨hon2, ht | ⟨hnone2, -⟩⟩ := ht
        · subst ht
          rw [onBoard_glob hN] at hon1 hon2
          generalize pawnDir c * w.1 = e1 at he hon1 hon2 hnone1 ⊢
          generalize pawnDir c * w.2 = e2 at he hon1 hon2 hnone1 ⊢
          have he' : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
              ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1)) := by
            simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
            omega
          clear he
          rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone1
          have hst := hp_none_inv hnone1
          right
          rw [board_glob c (by omega) (by omega) (by omega) (by omega)]
          exact hp_own (Or.inl (by omega)) (by omega)
        · exfalso
          rw [onBoard_glob hN] at hon1 hon2
          generalize pawnDir c * w.1 = e1 at he hon1 hon2 hnone1 hnone2
          generalize pawnDir c * w.2 = e2 at he hon1 hon2 hnone1 hnone2
          have he' : (e1 = 0 ∧ (e2 = 1 ∨ e2 = -1)) ∨ (e2 = 0 ∧ (e1 = 1 ∨ e1 = -1)) ∨
              ((e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1)) := by
            simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
            omega
          clear he
          rw [board_glob c (by omega) (by omega) (by omega) (by omega)] at hnone1 hnone2
          have hst := hp_none_inv hnone1
          exact hp_some (Or.inl (by omega)) hnone2

/-- **The queen moves one stair at a time:** from stair `k < a` its only moves are to the
    stairs `k + 1` and (if `k ≥ 1`) `k - 1`. -/
theorem queen_moves (hN : (V.N : Int) = 2 * H) (c : Color) (hL : 0 ≤ L c) (hH : L c + 5 ≤ H)
    (hS0 : 0 ≤ S c) (hS : S c ≤ L c - 1) {m : Move} :
    m ∈ V.officerMoves (board H L S) (queenSq H S c) ⟨c, .Q⟩ ↔
      m = .step (queenSq H S c) (stairSq H c (S c + 1)) ∨
      (1 ≤ S c ∧ m = .step (queenSq H S c) (stairSq H c (S c - 1))) := by
  constructor
  · intro hm
    obtain ⟨a, b, cap, hatom, w, hw, t, ht, hcol, rfl⟩ := (V.mem_officerMoves_iff).mp hm
    have hw' : w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1 := by
      simp only [Variant.atoms, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hatom
      rcases hatom with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact Or.inl hw
      · exact Or.inr hw
    rcases queen_ray hN c hL hH hS0 hS hw' ht with ⟨-, rfl | ⟨h1, rfl⟩⟩ | ⟨q, hq, hqc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, rfl⟩
    · exact absurd hqc (hcol q hq)
  · have hN2 : V.N = (V.N - 1) + 1 := by omega
    rintro (rfl | ⟨h1, rfl⟩)
    · apply (V.mem_officerMoves_iff).mpr
      refine ⟨1, 1, V.N, by simp [Variant.atoms], _, stair_dir H c (S c) (S c + 1) (Or.inl rfl),
        stairSq H c (S c + 1), ?_, fun q hq => ?_, rfl⟩
      · rw [hN2]
        exact V.step_mem_walk ((onBoard_glob hN _ _ _).mpr (by omega))
      · rw [board_stair_empty c (by omega) (by omega) (by omega) hH] at hq
        cases hq
    · apply (V.mem_officerMoves_iff).mpr
      refine ⟨1, 1, V.N, by simp [Variant.atoms], _, stair_dir H c (S c) (S c - 1) (Or.inr rfl),
        stairSq H c (S c - 1), ?_, fun q hq => ?_, rfl⟩
      · rw [hN2]
        exact V.step_mem_walk ((onBoard_glob hN _ _ _).mpr (by omega))
      · rw [board_stair_empty c (by omega) (by omega) (by omega) hH] at hq
        cases hq

/-- **A half attacks only its own squares:** while its queen is short of the last stair,
    every piece of a half attacks only empty squares and its own pieces. -/
theorem half_attacks (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    (c : Color) (hS0 : 0 ≤ S c) (hS : S c ≤ L c - 1) {u v : Int} (hu : 0 ≤ u) (hu' : u < 2 * H)
    (hv : 0 ≤ v) (hv' : v < H) {pc : Piece} (hpc : halfPiece c (L c) (S c) u v = some pc)
    (hcol : pc.color = c) {t : Sq} (ha : V.attacksFrom (board H L S) (glob H c u v) pc t = true) :
    board H L S t = none ∨ ∃ q, board H L S t = some q ∧ q.color = c := by
  have hst := fun hk => stuck_local (V := V) hN c (hL c) (hH c) (p := racePos H L S c 0) rfl
    hu hu' hv hv' hpc hk
  rcases hp_inv hpc with ⟨rfl, hQ, hq⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · -- the queen
    have hsq : glob H c u v = queenSq H S c := by
      unfold queenSq
      rw [show u = sx (S c) by omega, show v = S c + 2 by omega]
    rw [hsq] at ha
    obtain ⟨a, b, cap, hatom, w, hw, ht⟩ := (V.attacksFrom_officer (by simp)).mp ha
    have hw' : w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1 := by
      simp only [Variant.atoms, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hatom
      rcases hatom with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact Or.inl hw
      · exact Or.inr hw
    rcases queen_ray hN c (hL c) (hH c) hS0 hS hw' ht with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · -- a bishop: it attacks only its own neighbours
    have hst := hst (Or.inr (Or.inl rfl))
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at hst
    obtain ⟨a, b, cap, hatom, w, hw, rfl, hon⟩ := V.attacks_of_blocked (by simp)
      (fun a b cap h w hw hon => by
        obtain ⟨q, hq, -⟩ := hst a b cap h w hw hon
        intro h'; exact absurd (hq.symm.trans h') (by simp)) ha
    exact Or.inr (hst a b cap hatom w hw hon)
  · exact absurd hcol (Color.opp_ne c)
  · -- the rook: likewise
    have hst := hst (Or.inr (Or.inr rfl))
    simp only [Variant.Stuck, reduceCtorEq, ↓reduceIte] at hst
    obtain ⟨a, b, cap, hatom, w, hw, rfl, hon⟩ := V.attacks_of_blocked (by simp)
      (fun a b cap h w hw hon => by
        obtain ⟨q, hq, -⟩ := hst a b cap h w hw hon
        intro h'; exact absurd (hq.symm.trans h') (by simp)) ha
    exact Or.inr (hst a b cap hatom w hw hon)
  · -- a pawn: its forward diagonals hold no enemy
    have hst := hst (Or.inl rfl)
    simp only [Variant.Stuck, ↓reduceIte] at hst
    simp only [Variant.attacksFrom, decide_eq_true_eq] at ha
    obtain ⟨t1, t2⟩ := t
    obtain ⟨ht2, ht1⟩ := ha
    simp only at ht2 ht1
    subst ht2
    cases hbt : board H L S (t1, (glob H c u v).2 + pawnDir c) with
    | none => exact Or.inl rfl
    | some q =>
      refine Or.inr ⟨q, rfl, ?_⟩
      rcases ht1 with rfl | rfl
      · exact hst.2 1 (Or.inr rfl) q hbt
      · rw [show (glob H c u v).1 - 1 = (glob H c u v).1 + -1 by omega] at hbt
        exact hst.2 (-1) (Or.inl rfl) q hbt

/-- A king step, seen from either half, moves at most one square in each coordinate. -/
theorem dir_bound {w : Sq} (hw : w ∈ d4Orbit 0 1 ∨ w ∈ d4Orbit 1 1) (d : Color) :
    (pawnDir d * w.1 = -1 ∨ pawnDir d * w.1 = 0 ∨ pawnDir d * w.1 = 1) ∧
      (pawnDir d * w.2 = -1 ∨ pawnDir d * w.2 = 0 ∨ pawnDir d * w.2 = 1) := by
  rcases hw with hw | hw <;>
  · have he := local_dir hw d
    simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    omega

/-- **No check while the queens race:** while `c`'s queen is short of the last stair,
    nothing of `c`'s attacks the enemy king. -/
theorem no_check (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    (c : Color) (hS0 : 0 ≤ S c) (hS : S c ≤ L c - 1) :
    V.attacked (board H L S) (kingSq H L c.opp) c = false := by
  apply V.attacked_eq_false
  intro s pc _ hbs hcol
  cases ha : V.attacksFrom (board H L S) s pc (kingSq H L c.opp) with
  | false => rfl
  | true =>
    exfalso
    have hK : board H L S (kingSq H L c.opp) = some ⟨c.opp, .K⟩ :=
      board_kingSq c.opp (by rw [Color.opp_opp]; exact hL c) (by rw [Color.opp_opp]; exact hH c)
    obtain ⟨d, u, v, rfl, hu, hu', hv, hv', hpc⟩ := board_some hbs
    by_cases hdc : d = c
    · subst hdc
      rcases half_attacks hN hL hH d hS0 hS hu hu' hv hv' hpc hcol ha with h | ⟨q, hq, hqc⟩
      · rw [hK] at h; cases h
      · rw [hK] at hq; cases hq; exact Color.opp_ne _ hqc
    · have hd : d = c.opp := by cases d <;> cases c <;> first | rfl | exact absurd rfl hdc
      subst hd
      rcases hp_inv hpc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      all_goals try exact Color.opp_ne c hcol
      -- `c`'s own king, in the other half: it attacks only its neighbours
      obtain ⟨w, hw, ht⟩ := V.attacks_king ha
      have hb := dir_bound hw c.opp
      rw [glob_add, glob_flip H c.opp] at ht
      unfold kingSq at ht
      rw [Color.opp_opp] at ht
      have := (glob_inj ht).2
      omega

/-- **The queen on the last stair checks:** once `c`'s queen reaches stair `a`, it attacks
    the enemy king along the line through stair `a + 1`. -/
theorem check_arrived (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    (c : Color) (hS : S c = L c) :
    V.attacked (board H L S) (kingSq H L c.opp) c = true := by
  have hLc := hL c
  have hHc := hH c
  apply V.attacked_of (s := queenSq H S c) (pc := ⟨c, .Q⟩)
    ((onBoard_glob hN _ _ _).mpr (by omega)) (board_queen c (by omega) (by omega) hHc) rfl
  apply (V.attacksFrom_officer (by simp)).mpr
  refine ⟨1, 1, V.N, by simp [Variant.atoms], _, stair_dir H c (S c) (S c + 1) (Or.inl rfl), ?_⟩
  rw [show V.N = (V.N - 2) + 1 + 1 by omega, V.mem_walk_succ]
  have e1 : (((queenSq H S c).1 + ((stairSq H c (S c + 1)).1 - (stairSq H c (S c)).1),
      (queenSq H S c).2 + ((stairSq H c (S c + 1)).2 - (stairSq H c (S c)).2)) : Sq) =
      stairSq H c (S c + 1) := by
    rw [queenSq_eq]
    generalize stairSq H c (S c + 1) = x
    generalize stairSq H c (S c) = y
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq]
    omega
  rw [e1]
  refine ⟨(onBoard_glob hN _ _ _).mpr (by omega),
    Or.inr ⟨board_stair_empty c (by omega) (by omega) (by omega) hHc, ?_⟩⟩
  rw [V.mem_walk_succ]
  have e2 : (((stairSq H c (S c + 1)).1 + ((stairSq H c (S c + 1)).1 - (stairSq H c (S c)).1),
      (stairSq H c (S c + 1)).2 + ((stairSq H c (S c + 1)).2 - (stairSq H c (S c)).2)) : Sq) =
      kingSq H L c.opp := by
    unfold stairSq kingSq
    rw [Color.opp_opp]
    cases c <;> simp only [glob, Prod.mk.injEq] <;> omega
  rw [e2]
  exact ⟨(onBoard_glob hN _ _ _).mpr (by rw [Color.opp_opp]; omega), Or.inl rfl⟩

end queens

/-! ## Playing the race -/

/-- Move `c`'s queen to stair `k`. -/
def setS (S : Color → Int) (c : Color) (k : Int) : Color → Int := fun d => if d = c then k else S d

@[simp] theorem setS_self (S : Color → Int) (c : Color) (k : Int) : setS S c k c = k := by
  simp [setS]

@[simp] theorem setS_opp (S : Color → Int) (c : Color) (k : Int) : setS S c k c.opp = S c.opp := by
  simp [setS, Color.opp_ne]

/-- Every colour is `c` or `c.opp`. -/
theorem color_cases (c d : Color) : d = c ∨ d = c.opp := by
  cases c <;> cases d <;> simp [Color.opp]

/-- The queen's stair matters only on the stairs it moves between. -/
theorem halfPiece_congr_q {c : Color} {a q q' u v : Int}
    (h : ¬((2 ≤ v ∧ v ≤ a + 3 ∧ u = sx (v - 2)) ∧ (v = q + 2 ∨ v = q' + 2))) :
    halfPiece c a q u v = halfPiece c a q' u v := by
  rcases tag_spec a u v with ⟨ht, hc⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ <;>
    simp only [halfPiece, ht]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

section play

variable {V : Variant} {H : Int} {L S : Color → Int}

/-- Moving `c`'s queen changes the board only on the two stairs involved. -/
theorem board_setS_ne {c : Color} {k : Int} {x : Sq} (hf : x ≠ queenSq H S c)
    (ht : x ≠ stairSq H c k) : board H L (setS S c k) x = board H L S x := by
  obtain ⟨u, v, rfl⟩ := glob_surj H c x
  by_cases hon : 0 ≤ u ∧ u < 2 * H ∧ -H ≤ v ∧ v < H
  · by_cases hv : 0 ≤ v
    · rw [board_glob c hon.1 hon.2.1 hv hon.2.2.2, board_glob c hon.1 hon.2.1 hv hon.2.2.2,
        setS_self]
      apply halfPiece_congr_q
      rintro ⟨hst, hq | hq⟩
      · apply ht
        unfold stairSq
        rw [show u = sx k by omega, show v = k + 2 by omega]
      · apply hf
        unfold queenSq
        rw [show u = sx (S c) by omega, show v = S c + 2 by omega]
    · rw [board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega),
        board_glob_other c hon.1 hon.2.1 hon.2.2.1 (by omega), setS_opp]
  · rw [board_glob_off c hon, board_glob_off c hon]

/-- **Playing a queen step** gives the race position with the queen one stair on, the other
    side to move, and the clock one tick on. -/
theorem play_queen (hH : ∀ c, L c + 5 ≤ H) {c : Color} {n : Nat} {k : Int} (hS0 : 0 ≤ S c)
    (hS : S c ≤ L c + 1) (hk0 : 0 ≤ k) (hk : k ≤ L c + 1) (hkS : k ≠ S c) :
    V.play (racePos H L S c n) (.step (queenSq H S c) (stairSq H c k)) =
      racePos H L (setS S c k) c.opp (n + 1) := by
  have hq := board_queen (L := L) (S := S) c hS0 hS (hH c)
  have he := board_stair_empty (L := L) (S := S) c hk0 hk hkS (hH c)
  have hne : stairSq H c k ≠ queenSq H S c := by
    intro h
    unfold stairSq queenSq at h
    have := glob_inj h
    omega
  simp only [Variant.play, Variant.finish, racePos, hq, he, Variant.isKindAt, Option.isSome_none,
    Bool.or_false, V.updateCastling_none, Position.mk.injEq, and_true, true_and]
  constructor
  · funext x
    by_cases hxt : x = stairSq H c k
    · rw [hxt, Board.set_same]
      have : stairSq H c k = queenSq H (setS S c k) c := by simp [queenSq, stairSq]
      rw [this, board_queen c (by simp; omega) (by simp; omega) (hH c)]
    · rw [Board.set_ne _ _ hxt]
      by_cases hxf : x = queenSq H S c
      · rw [hxf, Board.set_same]
        have : queenSq H S c = stairSq H (c) (S c) := rfl
        rw [this, board_stair_empty c hS0 hS (by simp; omega) (hH c)]
      · rw [Board.set_ne _ _ hxf, board_setS_ne hxf hxt]
  · simp

/-- Each side has exactly one king, so `c` is in check exactly when its king's square is
    attacked. -/
theorem inCheck_race (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    (c : Color) :
    V.inCheck (board H L S) c = V.attacked (board H L S) (kingSq H L c) c.opp := by
  have hk := board_kingSq (S := S) c (hL c.opp) (hH c.opp)
  apply V.inCheck_eq _ hk
  · intro s _ hs
    exact board_king_unique hs
  · unfold kingSq
    exact (onBoard_glob hN _ _ _).mpr (by have := hL c.opp; have := hH c.opp; omega)

/-- **The legal moves of the race:** while neither queen has arrived, the side to move has
    exactly two legal moves, its queen one stair up or one stair down (none down from
    stair 0). -/
theorem mem_legalMoves (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    {c : Color} {n : Nat} (hS0 : ∀ d, 0 ≤ S d) (hS : ∀ d, S d ≤ L d - 1) {m : Move} :
    m ∈ V.legalMoves (racePos H L S c n) ↔
      m = .step (queenSq H S c) (stairSq H c (S c + 1)) ∨
      (1 ≤ S c ∧ m = .step (queenSq H S c) (stairSq H c (S c - 1))) := by
  unfold Variant.legalMoves
  rw [List.mem_filter]
  constructor
  · rintro ⟨hm, hlegal⟩
    rcases mem_pseudoMoves hN hL hH hm with hm | hm
    · exact (queen_moves hN c (hL c) (hH c) (hS0 c) (hS c)).mp hm
    · have := king_move_check hN hL hH (by have := hS c.opp; omega) (p := racePos H L S c n) rfl hm
      rw [show (racePos H L S c n).turn = c from rfl, this] at hlegal
      exact absurd hlegal (by decide)
  · intro hm
    have hq := (queen_moves hN c (hL c) (hH c) (hS0 c) (hS c)).mpr hm
    refine ⟨V.mem_pseudoMoves_of_officer ((onBoard_glob hN _ _ _).mpr
      (by have := hS0 c; have := hS c; have := hH c; omega))
      (board_queen c (hS0 c) (by have := hS c; omega) (hH c)) rfl (by simp) hq, ?_⟩
    have hS' := hS c
    have hS0' := hS0 c
    have hHc := hH c
    have key : ∀ k : Int, 0 ≤ k → k ≤ L c → k ≠ S c →
        V.inCheck (V.play (racePos H L S c n) (.step (queenSq H S c) (stairSq H c k))).board
          c = false := by
      intro k hk0 hk hkS
      rw [play_queen hH hS0' (by omega) hk0 (by omega) hkS]
      simp only [racePos]
      rw [inCheck_race hN hL hH c]
      have := no_check (V := V) (S := setS S c k) hN hL hH c.opp (by simp [hS0 c.opp])
        (by simp [hS c.opp])
      rwa [Color.opp_opp] at this
    simp only [racePos, Bool.not_eq_eq_eq_not, Bool.not_true]
    rcases hm with rfl | ⟨h1, rfl⟩
    · exact key _ (by omega) (by omega) (by omega)
    · exact key _ (by omega) (by omega) (by omega)

/-- **Checkmate when the other queen arrives:** if the opponent's queen stands on its last
    stair while `c`'s has not arrived, `c` is in check and has no legal move. -/
theorem mated (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    {c : Color} {n : Nat} (hS0 : ∀ d, 0 ≤ S d) (hSc : S c ≤ L c - 1) (hSo : S c.opp = L c.opp) :
    V.legalMoves (racePos H L S c n) = [] ∧ V.inCheck (board H L S) c = true := by
  have hchk : ∀ S' : Color → Int, S' c.opp = L c.opp → V.inCheck (board H L S') c = true := by
    intro S' h
    rw [inCheck_race hN hL hH c]
    have := check_arrived (V := V) (S := S') hN hL hH c.opp h
    rwa [Color.opp_opp] at this
  refine ⟨?_, hchk S hSo⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  unfold Variant.legalMoves at hm
  rw [List.mem_filter] at hm
  obtain ⟨hm, hlegal⟩ := hm
  have hS0' := hS0 c
  have hHc := hH c
  rcases mem_pseudoMoves hN hL hH hm with hm | hm
  · have key : ∀ k : Int, 0 ≤ k → k ≤ L c → k ≠ S c →
        V.inCheck (V.play (racePos H L S c n) (.step (queenSq H S c) (stairSq H c k))).board
          c = true := by
      intro k hk0 hk hkS
      rw [play_queen hH hS0' (by omega) hk0 (by omega) hkS]
      exact hchk _ (by simp [hSo])
    rw [show (racePos H L S c n).turn = c from rfl] at hlegal
    rcases (queen_moves hN c (hL c) (hH c) hS0' hSc).mp hm with rfl | ⟨h1, rfl⟩
    · rw [key _ (by omega) (by omega) (by omega)] at hlegal
      exact absurd hlegal (by decide)
    · rw [key _ (by omega) (by omega) (by omega)] at hlegal
      exact absurd hlegal (by decide)
  · have := king_move_check hN hL hH (by omega) (p := racePos H L S c n) rfl hm
    rw [show (racePos H L S c n).turn = c from rfl, this] at hlegal
    exact absurd hlegal (by decide)

end play

/-! ## The race at every length -/

section race

variable {V : Variant} {H : Int} {L : Color → Int}

theorem winsWithin_of_nil {k : Nat} {p : Position} (h : V.legalMoves p = []) :
    V.winsWithin k p = false := by
  cases k <;> simp [Variant.winsWithin, h]

/-- **The faster queen wins.** With `c` to move and neither queen arrived, if `c` needs no
    more moves than its opponent, then `c` forces mate within `L c - S c` moves. -/
theorem race_wins (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H) :
    ∀ (k : Nat) (c : Color) (S : Color → Int) (n : Nat),
      (∀ d, 0 ≤ S d) → (∀ d, S d ≤ L d - 1) → L c - S c ≤ k →
      L c - S c ≤ L c.opp - S c.opp → V.winsWithin k (racePos H L S c n) = true
  | 0, c, S, n, hS0, hS, hk, _ => by have := hS c; omega
  | k + 1, c, S, n, hS0, hS, hk, hrace => by
    have hS0c := hS0 c
    have hSc := hS c
    have hS0o := hS0 c.opp
    have hSo := hS c.opp
    simp only [Variant.winsWithin, List.any_eq_true]
    refine ⟨.step (queenSq H S c) (stairSq H c (S c + 1)),
      (mem_legalMoves hN hL hH hS0 hS).mpr (Or.inl rfl), ?_⟩
    rw [play_queen hH hS0c (by omega) (by omega) (by omega) (by omega)]
    have hS10 : ∀ d, 0 ≤ setS S c (S c + 1) d := by
      intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
    by_cases harr : S c + 1 = L c
    · -- the queen arrives: checkmate
      obtain ⟨hnil, hchk⟩ := mated (V := V) (S := setS S c (S c + 1)) (c := c.opp) (n := n + 1)
        hN hL hH hS10 (by simp; omega) (by rw [Color.opp_opp]; simp; omega)
      rw [hnil]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact hchk
    · -- the race goes on, and whatever the opponent replies, `c` stays ahead
      have hS1 : ∀ d, setS S c (S c + 1) d ≤ L d - 1 := by
        intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
      have hmem := (mem_legalMoves (c := c.opp) (n := n + 1) hN hL hH hS10 hS1
        (m := .step (queenSq H (setS S c (S c + 1)) c.opp)
          (stairSq H c.opp (setS S c (S c + 1) c.opp + 1)))).mpr (Or.inl rfl)
      have hne :
          (V.legalMoves (racePos H L (setS S c (S c + 1)) c.opp (n + 1))).isEmpty = false := by
        cases h : V.legalMoves (racePos H L (setS S c (S c + 1)) c.opp (n + 1)) with
        | nil => rw [h] at hmem; cases hmem
        | cons _ _ => rfl
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true]
      refine ⟨by omega, fun r hr => ?_⟩
      have key : ∀ k' : Int, (k' = S c.opp + 1 ∨ (1 ≤ S c.opp ∧ k' = S c.opp - 1)) →
          V.winsWithin k (V.play (racePos H L (setS S c (S c + 1)) c.opp (n + 1))
            (.step (queenSq H (setS S c (S c + 1)) c.opp) (stairSq H c.opp k'))) = true := by
        intro k' hk'
        rw [play_queen hH (by simp; omega) (by simp; omega) (by omega) (by omega)
          (by simp; omega), Color.opp_opp]
        apply race_wins hN hL hH k c _ (n + 1 + 1)
        · intro d; rcases color_cases c d with rfl | rfl <;>
            simp [setS, Color.opp_ne, Color.ne_opp] <;> omega
        · intro d; rcases color_cases c d with rfl | rfl <;>
            simp [setS, Color.opp_ne, Color.ne_opp] <;> omega
        · simp [setS, Color.ne_opp]; omega
        · simp [setS, Color.opp_ne, Color.ne_opp]; omega
      rcases (mem_legalMoves hN hL hH hS10 hS1).mp hr with rfl | ⟨h1, rfl⟩
      · exact key _ (Or.inl (by simp))
      · exact key _ (Or.inr ⟨by simpa using h1, by simp⟩)

/-- **No shortcut.** With neither queen arrived, `c` cannot force mate in fewer moves than
    its queen needs, whatever the opponent's route. -/
theorem race_not_sooner (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H) :
    ∀ (k : Nat) (c : Color) (S : Color → Int) (n : Nat),
      (∀ d, 0 ≤ S d) → (∀ d, S d ≤ L d - 1) → (k : Int) < L c - S c →
      V.winsWithin k (racePos H L S c n) = false
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, c, S, n, hS0, hS, hk => by
    have hS0c := hS0 c
    have hSc := hS c
    have hS0o := hS0 c.opp
    have hSo := hS c.opp
    simp only [Variant.winsWithin, List.any_eq_false]
    intro m hm
    obtain ⟨k', hk', rfl⟩ : ∃ k' : Int, (k' = S c + 1 ∨ (1 ≤ S c ∧ k' = S c - 1)) ∧
        m = .step (queenSq H S c) (stairSq H c k') := by
      rcases (mem_legalMoves hN hL hH hS0 hS).mp hm with rfl | ⟨h1, rfl⟩
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨h1, rfl⟩, rfl⟩
    rw [play_queen hH hS0c (by omega) (by omega) (by omega) (by omega)]
    have hS10 : ∀ d, 0 ≤ setS S c k' d := by
      intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
    have hS1 : ∀ d, setS S c k' d ≤ L d - 1 := by
      intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
    -- the opponent replies by racing its queen one stair up
    have hmem := (mem_legalMoves (c := c.opp) (n := n + 1) hN hL hH hS10 hS1
      (m := .step (queenSq H (setS S c k') c.opp)
        (stairSq H c.opp (setS S c k' c.opp + 1)))).mpr (Or.inl rfl)
    have hne : (V.legalMoves (racePos H L (setS S c k') c.opp (n + 1))).isEmpty = false := by
      cases h : V.legalMoves (racePos H L (setS S c k') c.opp (n + 1)) with
      | nil => rw [h] at hmem; cases hmem
      | cons _ _ => rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true]
    rintro ⟨-, hall⟩
    have h := hall _ hmem
    rw [play_queen hH (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega), Color.opp_opp] at h
    by_cases harr : S c.opp + 1 = L c.opp
    · -- the opponent's queen arrives first: `c` is mated
      have := (mated (V := V) (c := c) (n := n + 1 + 1) hN hL hH
        (S := setS (setS S c k') c.opp (setS S c k' c.opp + 1))
        (by intro d; rcases color_cases c d with rfl | rfl <;>
          simp [setS, Color.opp_ne, Color.ne_opp] <;> omega)
        (by simp [setS, Color.ne_opp]; omega)
        (by simp [setS, Color.opp_ne]; omega)).1
      rw [winsWithin_of_nil this] at h
      cases h
    · rw [race_not_sooner hN hL hH k c _ (n + 1 + 1)
        (by intro d; rcases color_cases c d with rfl | rfl <;>
          simp [setS, Color.opp_ne, Color.ne_opp] <;> omega)
        (by intro d; rcases color_cases c d with rfl | rfl <;>
          simp [setS, Color.opp_ne, Color.ne_opp] <;> omega)
        (by simp [setS, Color.ne_opp]; omega)] at h
      cases h

/-- **The slower queen loses.** With `c` to move, if the opponent needs strictly fewer moves,
    then whatever `c` plays, the opponent mates within its own route length. -/
theorem race_loses (hN : (V.N : Int) = 2 * H) (hL : ∀ c, 0 ≤ L c) (hH : ∀ c, L c + 5 ≤ H)
    {c : Color} {S : Color → Int} {n : Nat} (hS0 : ∀ d, 0 ≤ S d) (hS : ∀ d, S d ≤ L d - 1)
    (hrace : L c.opp - S c.opp < L c - S c) :
    V.losesWithin (L c.opp - S c.opp).toNat (racePos H L S c n) = true := by
  have hS0c := hS0 c
  have hSc := hS c
  have hS0o := hS0 c.opp
  have hSo := hS c.opp
  have hmem := (mem_legalMoves (c := c) (n := n) hN hL hH hS0 hS
    (m := .step (queenSq H S c) (stairSq H c (S c + 1)))).mpr (Or.inl rfl)
  have hne : (V.legalMoves (racePos H L S c n)).isEmpty = false := by
    cases h : V.legalMoves (racePos H L S c n) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  simp only [Variant.losesWithin, hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
  intro m hm
  have key : ∀ k' : Int, (k' = S c + 1 ∨ (1 ≤ S c ∧ k' = S c - 1)) →
      V.winsWithin (L c.opp - S c.opp).toNat
        (V.play (racePos H L S c n) (.step (queenSq H S c) (stairSq H c k'))) = true := by
    intro k' hk'
    rw [play_queen hH hS0c (by omega) (by omega) (by omega) (by omega)]
    apply race_wins hN hL hH _ c.opp _ (n + 1)
    · intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
    · intro d; rcases color_cases c d with rfl | rfl <;> simp <;> omega
    · simp; omega
    · rw [Color.opp_opp]; simp; omega
  rcases (mem_legalMoves hN hL hH hS0 hS).mp hm with rfl | ⟨h1, rfl⟩
  · exact key _ (Or.inl rfl)
  · exact key _ (Or.inr ⟨h1, rfl⟩)

end race

/-! ## The race from the start, for every route length and board size -/

section start

variable (V : Variant) {H a b : Nat}

theorem start_hyps (hN : V.N = 2 * H) (hHa : a + 5 ≤ H) (hHb : b + 5 ≤ H) :
    (V.N : Int) = 2 * (H : Int) ∧ (∀ c, 0 ≤ both a b c) ∧ (∀ c, both a b c + 5 ≤ (H : Int)) := by
  refine ⟨by omega, fun c => ?_, fun c => ?_⟩ <;> cases c <;> simp only [both] <;> omega

/-- **The queen race works at every length.** On the `2H × 2H` race board with routes of
    `a, b ≥ 1` moves (`H ≥ max(a, b) + 5`), White to move forces mate within `a` moves
    whenever `a ≤ b`. -/
theorem race_white_wins (hN : V.N = 2 * H) (ha : 1 ≤ a) (hb : 1 ≤ b) (hHa : a + 5 ≤ H)
    (hHb : b + 5 ≤ H) (hab : a ≤ b) :
    V.winsWithin a (racePos H (both a b) (both 0 0) .white 0) = true := by
  obtain ⟨hN', hL, hH⟩ := start_hyps V hN hHa hHb
  exact race_wins hN' hL hH a .white _ 0 (fun c => by cases c <;> simp [both])
    (fun c => by cases c <;> simp only [both] <;> omega) (by simp [both])
    (by simp only [both, Color.opp]; omega)

/-- **…and loses whenever `b < a`:** whatever White plays, Black mates within `b` moves. -/
theorem race_white_loses (hN : V.N = 2 * H) (ha : 1 ≤ a) (hb : 1 ≤ b) (hHa : a + 5 ≤ H)
    (hHb : b + 5 ≤ H) (hba : b < a) :
    V.losesWithin b (racePos H (both a b) (both 0 0) .white 0) = true := by
  obtain ⟨hN', hL, hH⟩ := start_hyps V hN hHa hHb
  have := race_loses (V := V) (c := .white) (n := 0) hN' hL hH (S := both 0 0)
    (fun c => by cases c <;> simp [both]) (fun c => by cases c <;> simp only [both] <;> omega)
    (by simp only [both, Color.opp]; omega)
  simpa [both, Color.opp] using this

/-- **…and never sooner:** White cannot force mate in fewer than `a` moves. -/
theorem race_white_not_sooner (hN : V.N = 2 * H) (ha : 1 ≤ a) (hb : 1 ≤ b) (hHa : a + 5 ≤ H)
    (hHb : b + 5 ≤ H) :
    V.winsWithin (a - 1) (racePos H (both a b) (both 0 0) .white 0) = false := by
  obtain ⟨hN', hL, hH⟩ := start_hyps V hN hHa hHb
  exact race_not_sooner hN' hL hH (a - 1) .white _ 0 (fun c => by cases c <;> simp [both])
    (fun c => by cases c <;> simp only [both] <;> omega) (by simp only [both]; omega)

/-- With the fifty-move rule on, nothing changes: the whole race fits on the clock. -/
theorem race_white_wins_with_fifty_move_rule (hN : V.N = 2 * H) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hHa : a + 5 ≤ H) (hHb : b + 5 ≤ H) (hab : a ≤ b) :
    V.winsWithin50 a (racePos H (both a b) (both 0 0) .white 0) = true := by
  apply V.winsWithin50_of_room
  · simp only [racePos, LatticeChess.Complexity.fiftyMoveLimit, hN]
    have := Nat.le_max_right 50 ((25 * (2 * H) + 2) / 4)
    omega
  · exact race_white_wins V hN ha hb hHa hHb hab

end start

/-! ## The formula draws the seven boards of `Gadgets.lean` -/

section instances

open LatticeChess.Gadgets

theorem boardOf_off (rows : List (List Char)) (n : Nat) (hlen : rows.length = n)
    (hrow : ∀ r ∈ rows, r.length = n) {s : Sq}
    (hs : ¬(0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n)) : boardOf rows s = none := by
  unfold boardOf
  split
  · rfl
  · rename_i h
    split
    · rename_i row hr
      have hmem : row ∈ rows := List.mem_of_getElem? hr
      have := hrow row hmem
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rfl

theorem board_eq_boardOf (rows : List (List Char)) (H : Nat) (L S : Color → Int)
    (hlen : rows.length = 2 * H) (hrow : ∀ r ∈ rows, r.length = 2 * H)
    (h : ∀ x < 2 * H, ∀ y < 2 * H,
      board H L S ((x : Int), (y : Int)) = boardOf rows ((x : Int), (y : Int))) :
    board H L S = boardOf rows := by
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

theorem board_race11 : board 8 (both 1 1) (both 0 0) = race11.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race21 : board 8 (both 2 1) (both 0 0) = race21.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race12 : board 8 (both 1 2) (both 0 0) = race12.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race22 : board 8 (both 2 2) (both 0 0) = race22.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race32 : board 8 (both 3 2) (both 0 0) = race32.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race23 : board 8 (both 2 3) (both 0 0) = race23.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)
theorem board_race33 : board 8 (both 3 3) (both 0 0) = race33.board :=
  board_eq_boardOf _ 8 _ _ (by decide) (by decide) (by decide +kernel)

/-- The seven race positions of `Gadgets.lean` are members of the family. -/
theorem racePos_eq (a b : Int) (rows : List (List Char))
    (hb : board 8 (both a b) (both 0 0) = boardOf rows) :
    racePos 8 (both a b) (both 0 0) .white 0 = ofRows rows .white := by
  simp only [racePos, ofRows, hb]

end instances

/-! ## The seven boards of `Gadgets.lean` are instances

`Gadgets.lean` checks seven race boards by running the rules in the kernel. The theorems
above prove the same facts for every size; here they are re-derived for those seven boards,
by deduction instead of search. -/

section gadgets

open LatticeChess.Gadgets

theorem racePos_race11 :
    racePos (8 : Nat) (both (1 : Nat) (1 : Nat)) (both 0 0) .white 0 = race11 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((1 : Nat) : Int) ((1 : Nat) : Int) = both 1 1 from rfl, board_race11]
  rfl

theorem racePos_race21 :
    racePos (8 : Nat) (both (2 : Nat) (1 : Nat)) (both 0 0) .white 0 = race21 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((2 : Nat) : Int) ((1 : Nat) : Int) = both 2 1 from rfl, board_race21]
  rfl

theorem racePos_race12 :
    racePos (8 : Nat) (both (1 : Nat) (2 : Nat)) (both 0 0) .white 0 = race12 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((1 : Nat) : Int) ((2 : Nat) : Int) = both 1 2 from rfl, board_race12]
  rfl

theorem racePos_race22 :
    racePos (8 : Nat) (both (2 : Nat) (2 : Nat)) (both 0 0) .white 0 = race22 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((2 : Nat) : Int) ((2 : Nat) : Int) = both 2 2 from rfl, board_race22]
  rfl

theorem racePos_race32 :
    racePos (8 : Nat) (both (3 : Nat) (2 : Nat)) (both 0 0) .white 0 = race32 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((3 : Nat) : Int) ((2 : Nat) : Int) = both 3 2 from rfl, board_race32]
  rfl

theorem racePos_race23 :
    racePos (8 : Nat) (both (2 : Nat) (3 : Nat)) (both 0 0) .white 0 = race23 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((2 : Nat) : Int) ((3 : Nat) : Int) = both 2 3 from rfl, board_race23]
  rfl

theorem racePos_race33 :
    racePos (8 : Nat) (both (3 : Nat) (3 : Nat)) (both 0 0) .white 0 = race33 := by
  unfold racePos
  rw [show ((8 : Nat) : Int) = 8 from rfl,
    show both ((3 : Nat) : Int) ((3 : Nat) : Int) = both 3 3 from rfl, board_race33]
  rfl

/-- The twelve race outcomes that `Gadgets.lean` checks by search, re-derived from the
    theorems for every size. -/
theorem gadget_races_from_family :
    V16.winsWithin 1 race11 = true ∧
    V16.losesWithin 1 race21 = true ∧ V16.winsWithin 1 race21 = false ∧
    V16.winsWithin 1 race12 = true ∧
    V16.winsWithin 2 race22 = true ∧ V16.winsWithin 1 race22 = false ∧
    V16.losesWithin 2 race32 = true ∧ V16.winsWithin 2 race32 = false ∧
    V16.winsWithin 2 race23 = true ∧ V16.winsWithin 1 race23 = false ∧
    V16.winsWithin 3 race33 = true ∧ V16.winsWithin 2 race33 = false := by
  have hN : V16.N = 2 * 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← racePos_race11]
    exact race_white_wins V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race21]
    exact race_white_loses V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race21]
    exact race_white_not_sooner V16 (H := 8) (a := 2) (b := 1) hN
      (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race12]
    exact race_white_wins V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race22]
    exact race_white_wins V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race22]
    exact race_white_not_sooner V16 (H := 8) (a := 2) (b := 2) hN
      (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race32]
    exact race_white_loses V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race32]
    exact race_white_not_sooner V16 (H := 8) (a := 3) (b := 2) hN
      (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race23]
    exact race_white_wins V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race23]
    exact race_white_not_sooner V16 (H := 8) (a := 2) (b := 3) hN
      (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race33]
    exact race_white_wins V16 hN (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← racePos_race33]
    exact race_white_not_sooner V16 (H := 8) (a := 3) (b := 3) hN
      (by decide) (by decide) (by decide) (by decide)

end gadgets

end LatticeChess.RaceFamily

/-
  Lattice Chess N×N — General Facts About Moves and Attacks
  ========================================================
  Lemmas about the executable rules (`LatticeChess.Rules`) that hold for every variant and
  every position, used by the gadget proofs:

  * walks: one step (`mem_walk_one`, `mem_walk_succ`, `step_mem_walk`);
  * which moves a piece generates (`mem_officerMoves_iff`, `king_steps`,
    `mem_pseudoMoves_of_officer`) and which squares it attacks (`attacksFrom_officer`,
    `attacks_of_blocked`, `attacks_king`);
  * check: the king's square, attacks witnessed or excluded (`kingSq?_eq`, `inCheck_eq`,
    `attacked_of`, `attacked_eq_false`);
  * the clock does not matter: positions that differ only in the half-move clock have the
    same legal moves, and moves keep them so (`legalMoves_congr`, `play_congr`).
-/
import LatticeChess.GameLength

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


/-! ## The half-move clock does not matter -/

/-- Positions that agree on everything but the half-move clock have the same legal moves. -/
theorem legalMoves_congr {p p' : Position} (hb : p.board = p'.board) (ht : p.turn = p'.turn)
    (hc : p.castling = p'.castling) (he : p.ep = p'.ep) : V.legalMoves p = V.legalMoves p' := by
  obtain ⟨b, t, c, e, h⟩ := p
  obtain ⟨b', t', c', e', h'⟩ := p'
  simp only at hb ht hc he
  subst hb ht hc he
  have hps : V.pseudoMoves ⟨b, t, c, e, h⟩ = V.pseudoMoves ⟨b, t, c, e, h'⟩ := rfl
  unfold Variant.legalMoves
  rw [hps]
  congr 1
  funext m
  cases m <;> rfl

/-- …and a move keeps them agreeing. -/
theorem play_congr {p p' : Position} (hb : p.board = p'.board) (ht : p.turn = p'.turn)
    (hc : p.castling = p'.castling) (he : p.ep = p'.ep) (m : Move) :
    (V.play p m).board = (V.play p' m).board ∧ (V.play p m).turn = (V.play p' m).turn ∧
      (V.play p m).castling = (V.play p' m).castling ∧ (V.play p m).ep = (V.play p' m).ep := by
  obtain ⟨b, t, c, e, h⟩ := p
  obtain ⟨b', t', c', e', h'⟩ := p'
  simp only at hb ht hc he
  subst hb ht hc he
  cases m <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A move hands the turn to the other side. -/
theorem play_turn (p : Position) (m : Move) : (V.play p m).turn = p.turn.opp := by
  cases m <;> rfl

end LatticeChess.Rules.Variant

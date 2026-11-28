/-
  Lattice Chess N×N — Polynomial Game Length for the Actual Rules
  ================================================================
  Connects the executable rules (`LatticeChess.Rules`) to the potential–clock lemma of
  `LatticeChess.Complexity`. The potential is

      Φ = Σ over squares of  (pawn: distance to promotion + 2,  other man: 1,  empty: 0).

  Main results:
  * `pseudo_phi`: every pseudo-legal move either strictly lowers Φ and resets the
    half-move clock, or keeps Φ and ticks the clock. (This is the fact the material model
    of `Complexity.lean` §2 assumed; here it is proved from the move generator.)
  * `phi_le`: Φ ≤ N²(N + 1) on every board.
  * `legalGame_length_le`: every game played by the rules from a position with a fresh
    clock, with the fifty-move rule in force, lasts at most (N²(N+1) + 1) · 2·L(N) plies.
-/
import LatticeChess.Rules
import LatticeChess.Complexity

namespace LatticeChess.Rules

open LatticeChess (d4Orbit pawnInitialPush castleDistance)
open LatticeChess.Complexity (fiftyMoveLimit Run run_length_le fiftyMoveLimit_le)

/-! ## Sums with one entry changed -/

theorem sum_map_congr {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, g x = f x) → (l.map g).sum = (l.map f).sum
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), sum_map_congr f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Changing a function at one point `a` of a duplicate-free list changes the sum by
    exactly the difference at `a`. -/
theorem sum_map_update {α : Type} (f g : α → Nat) (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l → (∀ x ∈ l, x ≠ a → g x = f x) →
      (l.map g).sum + f a = (l.map f).sum + g a
  | [], _, ha, _ => by cases ha
  | x :: xs, hnd, ha, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have : (xs.map g).sum = (xs.map f).sum :=
        sum_map_congr f g xs fun y hy => h y (List.mem_cons_of_mem _ hy) (fun e => hx (e ▸ hy))
      omega
    · have hgx : g x = f x := h x (List.mem_cons_self ..) hxa
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hxa
        · exact e
      have ih := sum_map_update f g a xs hxs ha' fun y hy hya => h y (List.mem_cons_of_mem _ hy) hya
      omega

/-! ## The potential Φ -/

namespace Variant

variable (V : Variant)

/-- Distance from rank `y` to colour `c`'s promotion rank. -/
def pawnDist (c : Color) (y : Int) : Nat :=
  match c with
  | .white => ((V.N : Int) - 1 - y).toNat
  | .black => y.toNat

/-- Weight of what stands on square `s`. -/
def weight (s : Sq) : Option Piece → Nat
  | none => 0
  | some pc => if pc.kind = .P then V.pawnDist pc.color s.2 + 2 else 1

/-- Total weight of one rank. -/
def rowPhi (bd : Board) (y : Nat) : Nat :=
  ((List.range V.N).map fun (x : Nat) => V.weight ((x : Int), (y : Int)) (bd ((x : Int), (y : Int)))).sum

/-- The potential Φ of a board. -/
def phi (bd : Board) : Nat := ((List.range V.N).map (V.rowPhi bd)).sum

@[simp] theorem weight_none (s : Sq) : V.weight s none = 0 := rfl

theorem weight_some_pos (s : Sq) (pc : Piece) : 1 ≤ V.weight s (some pc) := by
  simp only [weight]; split <;> omega

theorem weight_officer {s : Sq} {pc : Piece} (h : pc.kind ≠ .P) : V.weight s (some pc) = 1 := by
  simp [weight, h]

theorem weight_pawn (s : Sq) (c : Color) : V.weight s (some ⟨c, .P⟩) = V.pawnDist c s.2 + 2 := by
  simp [weight]

theorem onBoard_iff {s : Sq} :
    V.onBoard s = true ↔ 0 ≤ s.1 ∧ s.1 < V.N ∧ 0 ≤ s.2 ∧ s.2 < V.N := by
  simp [onBoard]

end Variant

theorem Board.set_same (b : Board) (s : Sq) (x : Option Piece) : (b.set s x) s = x := by
  simp [Board.set]

theorem Board.set_ne (b : Board) {s t : Sq} (x : Option Piece) (h : t ≠ s) :
    (b.set s x) t = b t := by
  simp [Board.set, h]

theorem natSq_ne {i j a b : Nat} (h : i ≠ a ∨ j ≠ b) :
    (((i : Int), (j : Int)) : Sq) ≠ ((a : Int), (b : Int)) := by
  intro e
  simp only [Prod.mk.injEq, Int.ofNat_inj] at e
  omega

namespace Variant

variable (V : Variant)

/-- **Point update.** Overwriting an on-board square changes Φ by the change of weight there. -/
theorem phi_set {bd : Board} {s : Sq} (hs : V.onBoard s = true) (x : Option Piece) :
    V.phi (bd.set s x) + V.weight s (bd s) = V.phi bd + V.weight s x := by
  obtain ⟨h0, h1, h2, h3⟩ := (V.onBoard_iff).mp hs
  obtain ⟨sx, sy⟩ := s
  simp only at h0 h1 h2 h3
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h2
  have ha : a < V.N := by omega
  have hb : b < V.N := by omega
  -- the rank of `s`
  have hrow : V.rowPhi (bd.set ((a : Int), (b : Int)) x) b + V.weight ((a : Int), (b : Int)) (bd ((a : Int), (b : Int))) =
      V.rowPhi bd b + V.weight ((a : Int), (b : Int)) x := by
    have key := sum_map_update
      (fun (i : Nat) => V.weight ((i : Int), (b : Int)) (bd ((i : Int), (b : Int))))
      (fun (i : Nat) => V.weight ((i : Int), (b : Int)) ((bd.set ((a : Int), (b : Int)) x) ((i : Int), (b : Int))))
      a (List.range V.N) List.nodup_range (List.mem_range.mpr ha)
      (fun i _ hi => by
        rw [Board.set_ne _ _ (natSq_ne (Or.inl hi))])
    simp only [Board.set_same] at key
    exact key
  -- the other ranks are unchanged
  have hother : ∀ y ∈ List.range V.N, y ≠ b →
      V.rowPhi (bd.set ((a : Int), (b : Int)) x) y = V.rowPhi bd y := by
    intro y _ hy
    unfold rowPhi
    apply sum_map_congr
    intro i _
    rw [Board.set_ne _ _ (natSq_ne (Or.inr hy))]
  have hsum := sum_map_update (V.rowPhi bd) (V.rowPhi (bd.set ((a : Int), (b : Int)) x)) b
    (List.range V.N) List.nodup_range (List.mem_range.mpr hb) hother
  unfold phi
  omega

/-- Overwriting an off-board square does not change Φ. -/
theorem phi_set_off {bd : Board} {s : Sq} (hs : V.onBoard s = false) (x : Option Piece) :
    V.phi (bd.set s x) = V.phi bd := by
  unfold phi
  apply sum_map_congr
  intro y hy
  unfold rowPhi
  apply sum_map_congr
  intro i hi
  have hne : ((i : Int), (y : Int)) ≠ s := by
    intro e
    have : V.onBoard s = true := by
      rw [← e, onBoard_iff]
      simp only [List.mem_range] at hi hy
      omega
    rw [hs] at this; cases this
  simp [Board.set, hne]

/-- Emptying a square never raises Φ. -/
theorem phi_set_none_le (bd : Board) (s : Sq) : V.phi (bd.set s none) ≤ V.phi bd := by
  cases hs : V.onBoard s
  · rw [V.phi_set_off hs]; exact Nat.le_refl _
  · have := V.phi_set hs (bd := bd) none
    simp only [weight] at this
    omega

/-- Φ never grows by more than the weight written. -/
theorem phi_set_le (bd : Board) (s : Sq) (x : Option Piece) :
    V.phi (bd.set s x) ≤ V.phi bd + V.weight s x := by
  cases hs : V.onBoard s
  · rw [V.phi_set_off hs]; exact Nat.le_add_right _ _
  · have := V.phi_set hs (bd := bd) x
    omega

/-- Moving a man `s → t` that lands lighter than it left strictly lowers Φ, whatever stood
    on `t` (and whatever else is emptied on the way, see `phi_move_lt'`). -/
theorem phi_move_lt {bd : Board} {s t : Sq} {x : Option Piece} (hs : V.onBoard s = true)
    (hw : V.weight t x < V.weight s (bd s)) :
    V.phi ((bd.set s none).set t x) < V.phi bd := by
  have h1 := V.phi_set hs (bd := bd) none
  have h2 := V.phi_set_le (bd.set s none) t x
  rw [weight_none] at h1
  omega

theorem phi_move_lt' {bd : Board} {s c t : Sq} {x : Option Piece} (hs : V.onBoard s = true)
    (hw : V.weight t x < V.weight s (bd s)) :
    V.phi (((bd.set s none).set c none).set t x) < V.phi bd := by
  have h1 := V.phi_set hs (bd := bd) none
  have h2 := V.phi_set_none_le (bd.set s none) c
  have h3 := V.phi_set_le ((bd.set s none).set c none) t x
  rw [weight_none] at h1
  omega

/-! ## What the move generator guarantees -/

theorem mem_squares {s : Sq} (h : s ∈ V.squares) : V.onBoard s = true := by
  simp only [squares, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨y, hy, x, hx, rfl⟩ := h
  rw [onBoard_iff]
  simp only
  omega

/-- Squares visited by a walk are on the board, and lie strictly ahead of the start in every
    coordinate in which the step is nonzero. -/
theorem mem_walk {bd : Board} {v : Sq} :
    ∀ (n : Nat) (cur t : Sq), t ∈ V.walk bd v cur n →
      V.onBoard t = true ∧ (v.1 = 0 → t.1 = cur.1) ∧ (0 < v.2 → cur.2 < t.2) ∧
        (v.2 < 0 → t.2 < cur.2)
  | 0, _, _, h => by simp [walk] at h
  | n + 1, cur, t, h => by
    simp only [walk] at h
    split at h
    · rename_i hon
      split at h
      · rcases List.mem_cons.mp h with rfl | h'
        · refine ⟨hon, ?_, ?_, ?_⟩ <;> intro hv <;> simp only <;> omega
        · obtain ⟨hb, h1, h2, h3⟩ := mem_walk n _ t h'
          simp only at h1 h2 h3
          refine ⟨hb, ?_, ?_, ?_⟩ <;> intro hv
          · have := h1 hv; omega
          · have := h2 hv; omega
          · have := h3 hv; omega
      · rcases List.mem_singleton.mp h with rfl
        refine ⟨hon, ?_, ?_, ?_⟩ <;> intro hv <;> simp only <;> omega
    · cases h

theorem mem_officerMoves {bd : Board} {s : Sq} {pc : Piece} {m : Move}
    (h : m ∈ V.officerMoves bd s pc) :
    ∃ t, m = .step s t ∧ V.onBoard t = true ∧ ∀ q, bd t = some q → q.color ≠ pc.color := by
  simp only [officerMoves, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨a, b, cap⟩, _, v, _, t, ht, hm⟩ := h
  have hon := (V.mem_walk cap s t ht).1
  refine ⟨t, ?_, hon, ?_⟩
  · split at hm
    · split at hm
      · cases hm
      · exact (Option.some.inj hm).symm
    · exact (Option.some.inj hm).symm
  · intro q hq
    rw [hq] at hm
    simp only at hm
    split at hm
    · cases hm
    · assumption

/-- A pawn of colour `c` moving `s → t` goes strictly toward its promotion rank. -/
def Forward (c : Color) (s t : Sq) : Prop :=
  V.onBoard t = true ∧ ((c = .white ∧ s.2 < t.2) ∨ (c = .black ∧ t.2 < s.2))

theorem pawnDist_lt {c : Color} {s t : Sq} (h : V.Forward c s t) :
    V.pawnDist c t.2 < V.pawnDist c s.2 := by
  obtain ⟨hon, hdir⟩ := h
  rw [onBoard_iff] at hon
  rcases hdir with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ <;> simp only [pawnDist] <;> omega

theorem mem_promotionKinds {k : Kind} (h : k ∈ V.promotionKinds) : k ≠ .P := by
  simp only [promotionKinds] at h
  have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
  simp only [decide_eq_true_eq] at this
  exact this.2

theorem forward_capture {c : Color} {s t : Sq} (hon : V.onBoard t = true)
    (ht : t.2 = s.2 + pawnDir c) : V.Forward c s t := by
  refine ⟨hon, ?_⟩
  cases c
  · left; simp only [pawnDir] at ht; exact ⟨rfl, by omega⟩
  · right; simp only [pawnDir] at ht; exact ⟨rfl, by omega⟩

theorem mem_pawnMoves {p : Position} {s : Sq} {c : Color} {m : Move}
    (h : m ∈ V.pawnMoves p s c) :
    (∃ t, m = .push s t ∧ V.Forward c s t) ∨
    (∃ t k, m = .promote s t k ∧ k ≠ .P) ∨
    (∃ t, m = .pawnCapture s t ∧ V.Forward c s t) ∨
    (∃ t cap, m = .enPassant s t cap ∧ V.Forward c s t) := by
  simp only [pawnMoves, List.mem_append, List.mem_flatMap, List.mem_filter] at h
  rcases h with ⟨t, ⟨ht, _⟩, hm⟩ | ⟨dx, _, hm⟩
  · -- pushes
    obtain ⟨hon, _, h2, h3⟩ := V.mem_walk _ s t ht
    split at hm
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      exact Or.inr (Or.inl ⟨t, k, rfl, V.mem_promotionKinds hk⟩)
    · rcases List.mem_singleton.mp hm with rfl
      refine Or.inl ⟨t, rfl, hon, ?_⟩
      cases c
      · left; exact ⟨rfl, h2 (by simp [pawnDir])⟩
      · right; exact ⟨rfl, h3 (by simp [pawnDir])⟩
  · -- captures and en passant
    split at hm
    · rename_i hon
      split at hm
      · split at hm
        · cases hm
        · split at hm
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
            exact Or.inr (Or.inl ⟨_, k, rfl, V.mem_promotionKinds hk⟩)
          · rcases List.mem_singleton.mp hm with rfl
            exact Or.inr (Or.inr (Or.inl ⟨_, rfl, V.forward_capture hon rfl⟩))
      · split at hm
        · split at hm
          · rcases List.mem_singleton.mp hm with rfl
            exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, V.forward_capture hon rfl⟩))
          · cases hm
        · cases hm
    · cases hm

theorem mem_between {a b f : Int} (h : (a < f ∧ f < b) ∨ (b < f ∧ f < a)) :
    f ∈ between a b := by
  unfold between
  split
  · apply List.mem_map.mpr
    refine ⟨(f - a - 1).toNat, ?_, ?_⟩
    · simp only [List.mem_range]; omega
    · omega
  · apply List.mem_map.mpr
    refine ⟨(f - b - 1).toNat, ?_, ?_⟩
    · simp only [List.mem_range]; omega
    · omega

theorem mem_ite_singleton {α : Type} {c : Prop} [Decidable c] {x m : α}
    (h : m ∈ (if c then [x] else [])) : m = x := by
  split at h
  · exact List.mem_singleton.mp h
  · cases h

theorem castleDistance_pos (N : Nat) : 1 ≤ castleDistance N := by
  unfold castleDistance; omega

/-- What a generated castling move looks like: the rook stands in a corner, every square
    between king and rook is empty, the king lands strictly between them, and the rook lands
    between the king's old and new squares (possibly on the king's old square). -/
theorem mem_tryCastle {p : Position} {s : Sq} {right : Bool} {m : Move}
    (h : m ∈ V.tryCastle p s right) :
    ∃ rf kd rd : Int,
      m = .castle s (kd, V.homeRank p.turn) (rf, V.homeRank p.turn) (rd, V.homeRank p.turn) ∧
      p.board (rf, V.homeRank p.turn) = some ⟨p.turn, .R⟩ ∧
      (rf = 0 ∨ rf = (V.N : Int) - 1) ∧
      (∀ f, (s.1 < f ∧ f < rf ∨ rf < f ∧ f < s.1) → p.board (f, V.homeRank p.turn) = none) ∧
      ((s.1 < kd ∧ kd < rf ∧ s.1 ≤ rd ∧ rd < kd) ∨ (rf < kd ∧ kd < s.1 ∧ kd < rd ∧ rd ≤ s.1)) := by
  simp only [tryCastle] at h
  split at h
  · cases h
  · rename_i rf hrf
    have hrf' : rf = 0 ∨ rf = (V.N : Int) - 1 := by
      cases right
      · simp only [Bool.false_eq_true, ↓reduceIte, leftRookFile] at hrf
        split at hrf
        · left; exact (Option.some.inj hrf).symm
        · cases hrf
      · simp only [↓reduceIte, rightRookFile] at hrf
        split at hrf
        · right; exact (Option.some.inj hrf).symm
        · cases hrf
    split at h
    · rename_i hcond
      split at h
      · cases h
      · rename_i hspan
        split at h
        · rename_i hbet
          have hmx := mem_ite_singleton h
          subst hmx
          refine ⟨rf, _, _, rfl, hcond.2, hrf', ?_, ?_⟩
          · intro f hf
            have := List.all_eq_true.mp hbet f (mem_between hf)
            simpa using this
          · have hcd := castleDistance_pos V.N
            generalize hd : min (castleDistance V.N) ((rf - s.1).natAbs - 1) = d
            have hd1 : 1 ≤ d := by omega
            have hd2 : d ≤ (rf - s.1).natAbs - 1 := by omega
            by_cases hgt : rf > s.1
            · simp only [hgt, ↓reduceIte]; left; omega
            · simp only [hgt, ↓reduceIte]; right; omega
        · cases h
    · cases h

theorem mem_castleMoves {p : Position} {s : Sq} {m : Move} (h : m ∈ V.castleMoves p s) :
    s.2 = V.homeRank p.turn ∧ (m ∈ V.tryCastle p s true ∨ m ∈ V.tryCastle p s false) := by
  simp only [castleMoves] at h
  split at h
  · rename_i hc
    exact ⟨hc.1, List.mem_append.mp h⟩
  · cases h

theorem mem_pseudoMoves {p : Position} {m : Move} (h : m ∈ V.pseudoMoves p) :
    ∃ s pc, V.onBoard s = true ∧ p.board s = some pc ∧ pc.color = p.turn ∧
      ((pc.kind = .P ∧ m ∈ V.pawnMoves p s pc.color) ∨
       (pc.kind ≠ .P ∧ m ∈ V.officerMoves p.board s pc) ∨
       (pc.kind = .K ∧ m ∈ V.castleMoves p s)) := by
  simp only [pseudoMoves, List.mem_flatMap] at h
  obtain ⟨s, hs, hm⟩ := h
  split at hm
  · rename_i pc hpc
    split at hm
    · rename_i hcol
      refine ⟨s, pc, V.mem_squares hs, hpc, hcol, ?_⟩
      split at hm
      · rename_i hk; exact Or.inl ⟨hk, hm⟩
      · rename_i hk
        rcases List.mem_append.mp hm with hm | hm
        · exact Or.inr (Or.inl ⟨by rw [hk]; decide, hm⟩)
        · exact Or.inr (Or.inr ⟨hk, hm⟩)
      · rename_i hnP _
        exact Or.inr (Or.inl ⟨hnP, hm⟩)
    · cases hm
  · cases hm

/-! ## Every move lowers Φ or ticks the clock -/

theorem onBoard_homeRank {s : Sq} (hs : V.onBoard s = true) (c : Color) {f : Int}
    (hf0 : 0 ≤ f) (hfN : f < V.N) : V.onBoard (f, V.homeRank c) = true := by
  rw [onBoard_iff] at hs ⊢
  cases c <;> simp only [homeRank] <;> omega

/-- **Every pseudo-legal move either strictly lowers Φ and resets the half-move clock, or
    keeps Φ and ticks the clock.** Pawn moves and captures are the first kind, all other
    moves (piece moves, castling) the second. -/
theorem pseudo_phi {p : Position} {m : Move} (h : m ∈ V.pseudoMoves p) :
    (V.phi (V.play p m).board < V.phi p.board ∧ (V.play p m).halfmove = 0) ∨
    (V.phi (V.play p m).board = V.phi p.board ∧ (V.play p m).halfmove = p.halfmove + 1) := by
  obtain ⟨s, pc, hs, hbs, hcol, hcase⟩ := V.mem_pseudoMoves h
  rcases hcase with ⟨hP, hm⟩ | ⟨hP, hm⟩ | ⟨hK, hm⟩
  · -- Pawn moves strictly lower Φ and reset the clock.
    left
    have hpawn : isKindAt p.board s .P = true := by simp [isKindAt, hbs, hP]
    have hws : V.weight s (p.board s) = V.pawnDist pc.color s.2 + 2 := by
      rw [hbs]; simp [weight, hP]
    have hwt : ∀ t, V.Forward pc.color s t → V.weight t (p.board s) < V.weight s (p.board s) := by
      intro t hf
      rw [hws, hbs]
      simp only [weight, hP, ↓reduceIte]
      have := V.pawnDist_lt hf
      omega
    rcases V.mem_pawnMoves hm with ⟨t, rfl, hf⟩ | ⟨t, k, rfl, hk⟩ | ⟨t, rfl, hf⟩ | ⟨t, cap, rfl, hf⟩
    · exact ⟨V.phi_move_lt hs (hwt t hf), by simp [play, finish, hpawn]⟩
    · refine ⟨V.phi_move_lt hs ?_, by simp [play, finish, hpawn]⟩
      rw [hws, V.weight_officer hk]
      omega
    · exact ⟨V.phi_move_lt hs (hwt t hf), by simp [play, finish, hpawn]⟩
    · exact ⟨V.phi_move_lt' hs (hwt t hf), by simp [play, finish, hpawn]⟩
  · -- A piece move keeps Φ, or lowers it by capturing (which resets the clock).
    obtain ⟨t, rfl, hon, hnotown⟩ := V.mem_officerMoves hm
    have hts : t ≠ s := by
      intro e; subst e; exact hnotown pc hbs rfl
    have hnotpawn : isKindAt p.board s .P = false := by simp [isKindAt, hbs, hP]
    have h1 := V.phi_set hs (bd := p.board) none
    have h2 := V.phi_set hon (bd := p.board.set s none) (p.board s)
    rw [Board.set_ne _ _ hts, hbs, V.weight_officer hP] at h2
    rw [hbs, V.weight_officer hP, weight_none] at h1
    have hb : (V.play p (.step s t)).board = (p.board.set s none).set t (p.board s) := rfl
    rw [hb, hbs]
    cases hbt : p.board t with
    | none =>
      right
      rw [hbt, weight_none] at h2
      refine ⟨by omega, ?_⟩
      simp [play, finish, hnotpawn, hbt]
    | some q =>
      left
      rw [hbt] at h2
      have := V.weight_some_pos t q
      refine ⟨by omega, ?_⟩
      simp [play, finish, hbt]
  · -- Castling moves two officers onto empty squares: Φ unchanged, clock ticks.
    right
    obtain ⟨hhome, hm'⟩ := V.mem_castleMoves hm
    have hnotpawn : isKindAt p.board s .P = false := by simp [isKindAt, hbs, hK]
    have hgen : ∀ rf kd rd : Int,
        p.board (rf, V.homeRank p.turn) = some ⟨p.turn, .R⟩ →
        (rf = 0 ∨ rf = (V.N : Int) - 1) →
        (∀ f, (s.1 < f ∧ f < rf ∨ rf < f ∧ f < s.1) → p.board (f, V.homeRank p.turn) = none) →
        ((s.1 < kd ∧ kd < rf ∧ s.1 ≤ rd ∧ rd < kd) ∨ (rf < kd ∧ kd < s.1 ∧ kd < rd ∧ rd ≤ s.1)) →
        V.phi (V.play p (.castle s (kd, V.homeRank p.turn) (rf, V.homeRank p.turn)
          (rd, V.homeRank p.turn))).board = V.phi p.board ∧
        (V.play p (.castle s (kd, V.homeRank p.turn) (rf, V.homeRank p.turn)
          (rd, V.homeRank p.turn))).halfmove = p.halfmove + 1 := by
      intro rf kd rd hrook hrf hbetween hgeo
      have hsN := (V.onBoard_iff).mp hs
      have hR : V.onBoard (rf, V.homeRank p.turn) = true :=
        V.onBoard_homeRank hs p.turn (by omega) (by omega)
      have hKon : V.onBoard (kd, V.homeRank p.turn) = true :=
        V.onBoard_homeRank hs p.turn (by omega) (by omega)
      have hR'on : V.onBoard (rd, V.homeRank p.turn) = true :=
        V.onBoard_homeRank hs p.turn (by omega) (by omega)
      have hS : s = (s.1, V.homeRank p.turn) := by rw [← hhome]
      -- distinct squares
      have hRS : ((rf, V.homeRank p.turn) : Sq) ≠ s := by
        intro e; rw [e, hbs] at hrook; cases hrook; simp at hK
      have hKS : ((kd, V.homeRank p.turn) : Sq) ≠ s := by
        intro e; rw [hS] at e; simp only [Prod.mk.injEq] at e; omega
      have hKR : ((kd, V.homeRank p.turn) : Sq) ≠ (rf, V.homeRank p.turn) := by
        intro e; simp only [Prod.mk.injEq] at e; omega
      have hR'K : ((rd, V.homeRank p.turn) : Sq) ≠ (kd, V.homeRank p.turn) := by
        intro e; simp only [Prod.mk.injEq] at e; omega
      have hR'R : ((rd, V.homeRank p.turn) : Sq) ≠ (rf, V.homeRank p.turn) := by
        intro e; simp only [Prod.mk.injEq] at e; omega
      -- landing squares are empty
      have hKe : p.board (kd, V.homeRank p.turn) = none := hbetween kd (by omega)
      have hR'e : (p.board.set s none) (rd, V.homeRank p.turn) = none := by
        by_cases e : ((rd, V.homeRank p.turn) : Sq) = s
        · rw [e, Board.set_same]
        · rw [Board.set_ne _ _ e]
          apply hbetween
          have : rd ≠ s.1 := by intro h'; apply e; rw [hS, h']
          omega
      -- the four updates
      have h1 := V.phi_set hs (bd := p.board) none
      have h2 := V.phi_set hR (bd := p.board.set s none) none
      have h3 := V.phi_set hKon (bd := (p.board.set s none).set (rf, V.homeRank p.turn) none)
        (p.board s)
      have h4 := V.phi_set hR'on
        (bd := ((p.board.set s none).set (rf, V.homeRank p.turn) none).set
          (kd, V.homeRank p.turn) (p.board s)) (p.board (rf, V.homeRank p.turn))
      rw [Board.set_ne _ _ hRS, hrook] at h2
      rw [Board.set_ne _ _ hKR, Board.set_ne _ _ hKS, hKe, hbs] at h3
      rw [Board.set_ne _ _ hR'K, Board.set_ne _ _ hR'R, hR'e, hrook] at h4
      rw [hbs] at h1
      have wK : V.weight s (some pc) = 1 := V.weight_officer (by rw [hK]; decide)
      have wK' : V.weight (kd, V.homeRank p.turn) (some pc) = 1 :=
        V.weight_officer (by rw [hK]; decide)
      have wR : ∀ sq : Sq, V.weight sq (some ⟨p.turn, .R⟩) = 1 := fun _ =>
        V.weight_officer (by simp)
      rw [wK, weight_none] at h1
      rw [wR, weight_none] at h2
      rw [wK', weight_none] at h3
      rw [wR, weight_none] at h4
      refine ⟨?_, ?_⟩
      · show V.phi ((((p.board.set s none).set (rf, V.homeRank p.turn) none).set
            (kd, V.homeRank p.turn) (p.board s)).set (rd, V.homeRank p.turn)
            (p.board (rf, V.homeRank p.turn))) = V.phi p.board
        rw [hrook]
        rw [hbs] at h4 ⊢
        omega
      · simp [play, finish, hnotpawn]
    rcases hm' with hm' | hm' <;>
    · obtain ⟨rf, kd, rd, rfl, hrook, hrf, hbetween, hgeo⟩ := V.mem_tryCastle hm'
      exact hgen rf kd rd hrook hrf hbetween hgeo

/-- Legal moves are pseudo-legal, so they obey `pseudo_phi` too. -/
theorem legal_phi {p : Position} {m : Move} (h : m ∈ V.legalMoves p) :
    (V.phi (V.play p m).board < V.phi p.board ∧ (V.play p m).halfmove = 0) ∨
    (V.phi (V.play p m).board = V.phi p.board ∧ (V.play p m).halfmove = p.halfmove + 1) :=
  V.pseudo_phi (List.mem_filter.mp h).1

/-! ## Φ is at most N²(N + 1) -/

theorem sum_map_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := sum_map_le f B xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem weight_le {x y : Nat} (hy : y < V.N) (o : Option Piece) :
    V.weight ((x : Int), (y : Int)) o ≤ V.N + 1 := by
  cases o with
  | none => simp
  | some pc =>
    simp only [weight]
    split
    · cases pc.color <;> simp only [pawnDist] <;> omega
    · omega

/-- **Φ ≤ N²(N + 1)** on every board. -/
theorem phi_le (bd : Board) : V.phi bd ≤ V.N * V.N * (V.N + 1) := by
  have hrow : ∀ y ∈ List.range V.N, V.rowPhi bd y ≤ V.N * (V.N + 1) := by
    intro y hy
    have := sum_map_le
      (fun (x : Nat) => V.weight ((x : Int), (y : Int)) (bd ((x : Int), (y : Int))))
      (V.N + 1) (List.range V.N) (fun x _ => V.weight_le (List.mem_range.mp hy) _)
    simpa [rowPhi] using this
  have := sum_map_le (V.rowPhi bd) (V.N * (V.N + 1)) (List.range V.N) hrow
  simp only [List.length_range] at this
  unfold phi
  rw [Nat.mul_assoc]
  exact this

/-! ## Polynomial game length -/

/-- A game of `n` plies under the rules: every ply is a legal move, played while the
    fifty-move limit has not been reached. -/
inductive LegalGame : Position → Nat → Prop
  | stop (p : Position) : LegalGame p 0
  | move {p : Position} {m : Move} {n : Nat} :
      p.halfmove < 2 * fiftyMoveLimit V.N → m ∈ V.legalMoves p →
      LegalGame (V.play p m) n → LegalGame p (n + 1)

theorem legalGame_run {p : Position} {n : Nat} (h : V.LegalGame p n) :
    Run (fun q => V.phi q.board) (fun q => q.halfmove) (2 * fiftyMoveLimit V.N)
      (fun q q' => ∃ m ∈ V.legalMoves q, q' = V.play q m) p n := by
  induction h with
  | stop p => exact Run.nil p
  | @move p m n hlt hm _ ih => exact Run.cons hlt ⟨m, hm, rfl⟩ (V.legal_phi hm) ih

/-- **Polynomial game length for the actual rules.** Every game played by the lattice-chess
    rules on an N×N board, from any position with a fresh half-move clock, with the
    fifty-move limit in force, lasts at most `(N²(N + 1) + 1) · 2·L(N)` plies. -/
theorem legalGame_length_le {p : Position} {n : Nat} (h : V.LegalGame p n)
    (h0 : p.halfmove = 0) :
    n ≤ (V.N * V.N * (V.N + 1) + 1) * (2 * fiftyMoveLimit V.N) := by
  have h1 := run_length_le (V.legalGame_run h) h0
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ (V.phi_le p.board)))

/-- The same bound in closed form: O(N⁴). -/
theorem legalGame_length_poly {p : Position} {n : Nat} (h : V.LegalGame p n)
    (h0 : p.halfmove = 0) :
    n ≤ (V.N * V.N * (V.N + 1) + 1) * (14 * V.N + 100) := by
  have h1 := V.legalGame_length_le h h0
  have hL : 2 * fiftyMoveLimit V.N ≤ 14 * V.N + 100 := by
    have := fiftyMoveLimit_le V.N; omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hL)

/-- If the fifty-move rule is on, a position whose status is `ongoing` has its half-move
    clock below the limit (whatever the repetition count). -/
theorem halfmove_lt_of_ongoing {p : Position} {r : Nat} (hrule : V.fiftyMoveRule = true)
    (h : V.status p r = .ongoing) : p.halfmove < 2 * fiftyMoveLimit V.N := by
  apply Nat.lt_of_not_le
  intro hge
  unfold status at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · simp [hrule, hge] at h

/-- A game as the engine plays it: every ply is a legal move made from a position whose
    status is `ongoing`, for whatever repetition count `r` the history gives. -/
inductive Game : Position → Nat → Prop
  | stop (p : Position) : Game p 0
  | move {p : Position} {m : Move} {n : Nat} (r : Nat) :
      V.status p r = .ongoing → m ∈ V.legalMoves p →
      Game (V.play p m) n → Game p (n + 1)

theorem Game.toLegalGame {p : Position} {n : Nat} (hrule : V.fiftyMoveRule = true)
    (h : V.Game p n) : V.LegalGame p n := by
  induction h with
  | stop p => exact LegalGame.stop p
  | move r hst hm _ ih => exact LegalGame.move (V.halfmove_lt_of_ongoing hrule hst) hm ih

/-- **Every lattice-chess game ends within `(N²(N+1) + 1) · 2·L(N)` plies.** For the
    default rules (fifty-move rule on), from the starting position or any other position with
    a fresh clock. -/
theorem game_length_le {p : Position} {n : Nat} (hrule : V.fiftyMoveRule = true)
    (h : V.Game p n) (h0 : p.halfmove = 0) :
    n ≤ (V.N * V.N * (V.N + 1) + 1) * (2 * fiftyMoveLimit V.N) :=
  V.legalGame_length_le (h.toLegalGame V hrule) h0

/-- In particular from the starting position of any variant. -/
theorem game_from_initial_length_le {n : Nat} (hrule : V.fiftyMoveRule = true)
    (h : V.Game V.initial n) :
    n ≤ (V.N * V.N * (V.N + 1) + 1) * (2 * fiftyMoveLimit V.N) :=
  V.game_length_le hrule h rfl

end Variant

/-- Standard chess (N = 8): at most 57 700 plies. -/
theorem fide_game_length_le {n : Nat} (h : fide.Game fide.initial n) : n ≤ 57700 := by
  have := fide.game_from_initial_length_le rfl h
  have h50 : fiftyMoveLimit 8 = 50 := by decide
  simpa [fide, h50] using this

end LatticeChess.Rules

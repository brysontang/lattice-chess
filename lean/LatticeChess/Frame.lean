/-
  Lattice Chess N×N — Gadgets Work on Every Board Size
  ====================================================
  A gadget checked on its own small board should work inside any bigger board, provided the
  extra space is filled with locked wall. This file proves it, for the back-to-back pawn wall
  used by the gadgets (black pawns facing down below a row `r`, white pawns facing up from
  row `r`).

  `embedBoard M r B` puts an `M × M` board `B` in the corner `[0, M)²` of a bigger board and
  fills the rest with that wall. The main theorem (`legalMoves_embed`): if a position passes
  a few local checks, then on every bigger board, in every variant, it has exactly the same
  legal moves, and they lead to the embedded versions of the same positions (`play_embed`).
  `legal_embed_of` is the one-move version: a single legal move stays legal, given
  conditions only about the piece that moves and the board before and after.

  The checks (`BoardOK`, `MovesOK`):
  * every piece is a king, queen, rook, bishop, pawn or knight, each side has one king, and
    no wall pawn attacks a king;
  * knights' first hops inside the box are blocked, so the longer knight hops of bigger
    adaptive boards never come into play;
  * every ray of the side to move that leaves the box runs into its own wall first;
  * no pawn of the side to move is on a start rank, moves to a promotion rank, or could
    capture into the wall;
  * the wall pawns of the side to move are blocked by the box's edge column.

  `frameB` computes all of them on the small board, so the kernel can check them for a
  concrete position (`frameB_sound`); `keepsB` checks that a move keeps the board conditions,
  so they need checking only once along a game (`keepsB_sound`).
-/
import LatticeChess.Moves
import LatticeChess.Walls

namespace LatticeChess.Rules

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

/-- The `k`-th square from `s` in direction `w`. -/
def rayAt (s w : Sq) (k : Nat) : Sq := (s.1 + (k : Int) * w.1, s.2 + (k : Int) * w.2)

theorem rayAt_succ (s w : Sq) (k : Nat) :
    rayAt (rayAt s w 1) w k = rayAt s w (k + 1) := by
  simp only [rayAt, Prod.mk.injEq]
  rw [Int.natCast_add, Int.add_mul, Int.add_mul]
  omega

theorem rayAt_one (s w : Sq) : rayAt s w 1 = ((s.1 + w.1, s.2 + w.2) : Sq) := by
  simp [rayAt]

namespace Variant

variable (V : Variant)

/-- **Walks, square by square:** `t` is on the walk iff it is the `k`-th square of the ray,
    for some `1 ≤ k ≤ n`, on the board, and every square before it is on the board and
    empty. -/
theorem mem_walk_iff {bd : Board} {w : Sq} : ∀ (n : Nat) (s t : Sq),
    t ∈ V.walk bd w s n ↔ ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧ t = rayAt s w k ∧ V.onBoard t = true ∧
      ∀ j : Nat, 1 ≤ j → j < k → V.onBoard (rayAt s w j) = true ∧ bd (rayAt s w j) = none
  | 0, s, t => by
    simp only [Variant.walk, List.not_mem_nil, false_iff, not_exists, not_and]
    intro k hk1 hk0
    omega
  | n + 1, s, t => by
    rw [V.mem_walk_succ, ← rayAt_one, mem_walk_iff n (rayAt s w 1) t]
    constructor
    · rintro ⟨hon, rfl | ⟨hnone, k, hk1, hkn, rfl, hont, hint⟩⟩
      · exact ⟨1, Nat.le_refl _, by omega, rfl, hon, fun j hj1 hj => by omega⟩
      · refine ⟨k + 1, by omega, by omega, rayAt_succ s w k, rayAt_succ s w k ▸ hont,
          fun j hj1 hj => ?_⟩
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have : j = 1 := by omega
          subst this
          exact ⟨hon, hnone⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [← rayAt_succ s w j']
          exact hint j' (by omega) (by omega)
    · rintro ⟨k, hk1, hkn, rfl, hont, hint⟩
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have : k = 1 := by omega
        subst this
        exact ⟨hont, Or.inl rfl⟩
      · obtain ⟨hon1, hnone1⟩ := hint 1 (Nat.le_refl _) hk2
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine ⟨hon1, Or.inr ⟨hnone1, k', by omega, by omega, (rayAt_succ s w k').symm,
          hont, fun j hj1 hj => ?_⟩⟩
        rw [rayAt_succ s w j]
        exact hint (j + 1) (by omega) (by omega)

end Variant

/-! ## The box and the wall around it -/

/-- The box `[0, M)²`. -/
def inBox (M : Nat) (s : Sq) : Bool :=
  decide (0 ≤ s.1 ∧ s.1 < (M : Int) ∧ 0 ≤ s.2 ∧ s.2 < (M : Int))

theorem inBox_iff {M : Nat} {s : Sq} :
    inBox M s = true ↔ 0 ≤ s.1 ∧ s.1 < (M : Int) ∧ 0 ≤ s.2 ∧ s.2 < (M : Int) := by
  simp [inBox]

theorem onBoard_of_inBox {V : Variant} {M : Nat} (hM : M ≤ V.N) {s : Sq}
    (h : inBox M s = true) : V.onBoard s = true := by
  rw [inBox_iff] at h
  rw [Variant.onBoard_iff]
  omega

theorem onBoard_iff_inBox {V : Variant} {M : Nat} (hM : V.N = M) {s : Sq} :
    V.onBoard s = inBox M s := by
  simp [Variant.onBoard, inBox, hM]

/-- A coordinate between two others, in the order of the ray. -/
theorem between_mul {a w : Int} {j k : Nat} (hjk : j ≤ k) :
    (0 ≤ w → a ≤ a + (j : Int) * w ∧ a + (j : Int) * w ≤ a + (k : Int) * w) ∧
    (w ≤ 0 → a + (k : Int) * w ≤ a + (j : Int) * w ∧ a + (j : Int) * w ≤ a) := by
  constructor
  · intro hw
    have h1 : 0 ≤ (j : Int) * w := Int.mul_nonneg (by omega) hw
    have h2 : (j : Int) * w ≤ (k : Int) * w := Int.mul_le_mul_of_nonneg_right (by omega) hw
    omega
  · intro hw
    have h1 : (j : Int) * w ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hw
    have h2 : (k : Int) * w ≤ (j : Int) * w := Int.mul_le_mul_of_nonpos_right (by omega) hw
    omega

/-- **Boxes are convex along rays:** squares of a ray between two squares of the box are in
    the box. -/
theorem inBox_ray_mid {M : Nat} {s w : Sq} {j k : Nat} (hs : inBox M s = true)
    (ht : inBox M (rayAt s w k) = true) (hjk : j ≤ k) : inBox M (rayAt s w j) = true := by
  rw [inBox_iff] at hs ht ⊢
  simp only [rayAt] at ht ⊢
  have h1 := between_mul (a := s.1) (w := w.1) hjk
  have h2 := between_mul (a := s.2) (w := w.2) hjk
  rcases Int.le_total 0 w.1 with hw1 | hw1 <;> rcases Int.le_total 0 w.2 with hw2 | hw2
  · have := h1.1 hw1; have := h2.1 hw2; omega
  · have := h1.1 hw1; have := h2.2 hw2; omega
  · have := h1.2 hw1; have := h2.1 hw2; omega
  · have := h1.2 hw1; have := h2.2 hw2; omega

theorem le_mul_of_one_le {k : Nat} {w : Int} (hw : 1 ≤ w) : (k : Int) ≤ (k : Int) * w := by
  have := Int.mul_le_mul_of_nonneg_left hw (show (0 : Int) ≤ k by omega)
  simpa using this

/-- **A ray stays in the box for fewer than `M` steps.** -/
theorem ray_lt_of_inBox {M : Nat} {s w : Sq} {k : Nat} (hs : inBox M s = true)
    (ht : inBox M (rayAt s w k) = true) (hw : w ≠ (0, 0)) : k < M := by
  rw [inBox_iff] at hs ht
  simp only [rayAt] at ht
  obtain ⟨w1, w2⟩ := w
  simp only at ht ⊢
  have hw' : w1 ≠ 0 ∨ w2 ≠ 0 := by
    by_cases h1 : w1 = 0
    · right
      intro h2
      exact hw (by rw [h1, h2])
    · exact Or.inl h1
  rcases hw' with hw1 | hw2
  · rcases Int.lt_or_gt_of_ne hw1 with hneg | hpos
    · have := le_mul_of_one_le (k := k) (show 1 ≤ -w1 by omega)
      rw [Int.mul_neg] at this
      omega
    · have := le_mul_of_one_le (k := k) (show 1 ≤ w1 by omega)
      omega
  · rcases Int.lt_or_gt_of_ne hw2 with hneg | hpos
    · have := le_mul_of_one_le (k := k) (show 1 ≤ -w2 by omega)
      rw [Int.mul_neg] at this
      omega
    · have := le_mul_of_one_le (k := k) (show 1 ≤ w2 by omega)
      omega

/-- Back-to-back wall: black pawns (facing down) below row `r`, white pawns (facing up) from
    row `r` up. -/
def wallPad (r : Int) (s : Sq) : Piece := if s.2 < r then ⟨.black, .P⟩ else ⟨.white, .P⟩

theorem wallPad_lt {r : Int} {s : Sq} (h : s.2 < r) : wallPad r s = ⟨.black, .P⟩ := by
  simp [wallPad, h]

theorem wallPad_ge {r : Int} {s : Sq} (h : r ≤ s.2) : wallPad r s = ⟨.white, .P⟩ := by
  simp [wallPad, show ¬s.2 < r by omega]

/-- The board `B` in the box `[0, M)²`, with wall everywhere else (and nothing at negative
    coordinates, which are off every board). -/
def embedBoard (M : Nat) (r : Int) (B : Board) : Board := fun s =>
  if inBox M s then B s else if 0 ≤ s.1 ∧ 0 ≤ s.2 then some (wallPad r s) else none

/-- The position `P` (on an `M × M` board) inside wall. -/
def embedPos (M : Nat) (r : Int) (P : Position) : Position :=
  { P with board := embedBoard M r P.board }

theorem embedBoard_in {M : Nat} {r : Int} {B : Board} {s : Sq} (h : inBox M s = true) :
    embedBoard M r B s = B s := by
  simp [embedBoard, h]

theorem embedBoard_out {M : Nat} {r : Int} {B : Board} {s : Sq} (h : inBox M s = false)
    (h1 : 0 ≤ s.1) (h2 : 0 ≤ s.2) : embedBoard M r B s = some (wallPad r s) := by
  simp [embedBoard, h, h1, h2]

theorem embedBoard_neg {M : Nat} {r : Int} {B : Board} {s : Sq} (h : s.1 < 0 ∨ s.2 < 0) :
    embedBoard M r B s = none := by
  have : inBox M s = false := by
    rw [← Bool.not_eq_true, inBox_iff]; omega
  have h' : ¬(0 ≤ s.1 ∧ 0 ≤ s.2) := by omega
  simp [embedBoard, this, h']

/-! ## Walks inside and outside the box -/

section walks

variable {Vs Vb : Variant} {M : Nat} {r : Int} {B : Board}

/-- **Inside the box, walks agree:** a square of the box is on the walk in the wall-padded big
    board iff it is on the walk in the small board, as long as the two step caps agree about
    it. -/
theorem walk_embed_box (hM : Vs.N = M) (hMN : M ≤ Vb.N) {s w t : Sq} {n n' : Nat}
    (hs : inBox M s = true) (ht : inBox M t = true)
    (hcap : ∀ k : Nat, 1 ≤ k → t = rayAt s w k →
      (∀ j, 1 ≤ j → j < k → B (rayAt s w j) = none) → (k ≤ n ↔ k ≤ n')) :
    t ∈ Vb.walk (embedBoard M r B) w s n' ↔ t ∈ Vs.walk B w s n := by
  rw [Vb.mem_walk_iff, Vs.mem_walk_iff]
  constructor
  · rintro ⟨k, hk1, hkn, rfl, -, hint⟩
    have hmid : ∀ j, j ≤ k → inBox M (rayAt s w j) = true :=
      fun j hj => inBox_ray_mid hs ht hj
    have hint' : ∀ j, 1 ≤ j → j < k → B (rayAt s w j) = none := by
      intro j hj1 hj
      have := (hint j hj1 hj).2
      rwa [embedBoard_in (hmid j (by omega))] at this
    refine ⟨k, hk1, (hcap k hk1 rfl hint').mpr hkn, rfl, ?_, fun j hj1 hj => ⟨?_, hint' j hj1 hj⟩⟩
    · rw [onBoard_iff_inBox hM]; exact ht
    · rw [onBoard_iff_inBox hM]; exact hmid j (by omega)
  · rintro ⟨k, hk1, hkn, rfl, -, hint⟩
    have hmid : ∀ j, j ≤ k → inBox M (rayAt s w j) = true :=
      fun j hj => inBox_ray_mid hs ht hj
    have hint' : ∀ j, 1 ≤ j → j < k → B (rayAt s w j) = none := fun j hj1 hj => (hint j hj1 hj).2
    refine ⟨k, hk1, (hcap k hk1 rfl hint').mp hkn, rfl, onBoard_of_inBox hMN ht,
      fun j hj1 hj => ⟨onBoard_of_inBox hMN (hmid j (by omega)), ?_⟩⟩
    rw [embedBoard_in (hmid j (by omega))]
    exact hint' j hj1 hj

/-- **Outside the box, a walk can only reach the first wall square:** every square before it
    is in the box and empty. -/
theorem walk_embed_out {s w t : Sq} {n' : Nat} (ht : inBox M t = false)
    (h : t ∈ Vb.walk (embedBoard M r B) w s n') :
    ∃ k : Nat, 1 ≤ k ∧ t = rayAt s w k ∧ Vb.onBoard t = true ∧
      ∀ j, 1 ≤ j → j < k → inBox M (rayAt s w j) = true ∧ B (rayAt s w j) = none := by
  rw [Vb.mem_walk_iff] at h
  obtain ⟨k, hk1, -, rfl, hon, hint⟩ := h
  refine ⟨k, hk1, rfl, hon, fun j hj1 hj => ?_⟩
  obtain ⟨hjon, hjb⟩ := hint j hj1 hj
  rw [Variant.onBoard_iff] at hjon
  cases hb : inBox M (rayAt s w j)
  · rw [embedBoard_out hb hjon.1 hjon.2.2.1] at hjb; cases hjb
  · rw [embedBoard_in hb] at hjb; exact ⟨rfl, hjb⟩

end walks

/-! ## Attacks and check agree -/

/-- The kinds handled here: king, queen, rook, bishop, pawn and knight. -/
def frameKind : Kind → Bool
  | .K | .Q | .R | .B | .P => true
  | .leaper a b => a == 1 && b == 2
  | _ => false

theorem leaperCap_pos (V : Variant) (b : Nat) : 1 ≤ V.leaperCap b := by
  unfold Variant.leaperCap LatticeChess.leaperStepCap
  split <;> omega

theorem d4_ne_zero {a b : Nat} (hab : a ≠ 0 ∨ b ≠ 0) {w : Sq} (hw : w ∈ d4Orbit a b) :
    w ≠ (0, 0) := by
  rw [mem_d4Orbit_iff] at hw
  obtain ⟨w1, w2⟩ := w
  simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
  intro h
  simp only [Prod.mk.injEq] at h
  omega

theorem Variant.attacked_iff (V : Variant) {bd : Board} {t : Sq} {c : Color} :
    V.attacked bd t c = true ↔
      ∃ s, V.onBoard s = true ∧ ∃ pc, bd s = some pc ∧ pc.color = c ∧
        V.attacksFrom bd s pc t = true := by
  unfold Variant.attacked
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    cases hbs : bd s with
    | none => rw [hbs] at h; cases h
    | some pc =>
      rw [hbs] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨s, V.mem_squares hs, pc, hbs, h.1, h.2⟩
  · rintro ⟨s, hs, pc, hbs, hc, ha⟩
    refine ⟨s, V.mem_squares_of_onBoard hs, ?_⟩
    rw [hbs]
    simp [hc, ha]

section attacks

variable {Vs Vb : Variant} {M : Nat} {r : Int} {B : Board}

/-- A knight on `s` has its first hops inside the box blocked. -/
def KnightBlocked (M : Nat) (B : Board) (s : Sq) : Prop :=
  ∀ w ∈ d4Raw 1 2, inBox M (rayAt s w 1) = true → B (rayAt s w 1) ≠ none

/-- **A piece's rays agree** on squares of the box, for every kind handled here (for a
    knight, given that its first hops are blocked). -/
theorem rays_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) {s t : Sq} {k : Kind}
    (hk : frameKind k = true) (hP : k ≠ .P) (hs : inBox M s = true) (ht : inBox M t = true)
    (hkn : k = .leaper 1 2 → KnightBlocked M B s) :
    (∃ a b cap, (a, b, cap) ∈ Vb.atoms k ∧ ∃ w ∈ d4Orbit a b,
        t ∈ Vb.walk (embedBoard M r B) w s cap) ↔
      (∃ a b cap, (a, b, cap) ∈ Vs.atoms k ∧ ∃ w ∈ d4Orbit a b, t ∈ Vs.walk B w s cap) := by
  -- the walk lemma for a slider (cap = board size) and for a one-step piece
  have slider : ∀ {a b : Nat}, (a ≠ 0 ∨ b ≠ 0) → ∀ w ∈ d4Orbit a b,
      (t ∈ Vb.walk (embedBoard M r B) w s Vb.N ↔ t ∈ Vs.walk B w s Vs.N) := by
    intro a b hab w hw
    apply walk_embed_box hM hMN hs ht
    intro j _ hjt _
    have := ray_lt_of_inBox hs (hjt ▸ ht) (d4_ne_zero hab hw)
    omega
  have step : ∀ w : Sq, (t ∈ Vb.walk (embedBoard M r B) w s 1 ↔ t ∈ Vs.walk B w s 1) := by
    intro w
    exact walk_embed_box hM hMN hs ht (fun _ _ _ _ => Iff.rfl)
  cases k with
  | K =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      · exact ⟨0, 1, 1, Or.inl ⟨rfl, rfl, rfl⟩, w, hw, (step w).mp ht'⟩
      · exact ⟨1, 1, 1, Or.inr ⟨rfl, rfl, rfl⟩, w, hw, (step w).mp ht'⟩
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      · exact ⟨0, 1, 1, Or.inl ⟨rfl, rfl, rfl⟩, w, hw, (step w).mpr ht'⟩
      · exact ⟨1, 1, 1, Or.inr ⟨rfl, rfl, rfl⟩, w, hw, (step w).mpr ht'⟩
  | Q =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      · exact ⟨0, 1, Vs.N, Or.inl ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mp ht'⟩
      · exact ⟨1, 1, Vs.N, Or.inr ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mp ht'⟩
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      · exact ⟨0, 1, Vb.N, Or.inl ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mpr ht'⟩
      · exact ⟨1, 1, Vb.N, Or.inr ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mpr ht'⟩
  | R =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨0, 1, Vs.N, ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mp ht'⟩
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨0, 1, Vb.N, ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mpr ht'⟩
  | B =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨1, 1, Vs.N, ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mp ht'⟩
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨1, 1, Vb.N, ⟨rfl, rfl, rfl⟩, w, hw, (slider (by omega) w hw).mpr ht'⟩
  | P => exact absurd rfl hP
  | leaper a b =>
    simp only [frameKind, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hkb := hkn rfl
    -- a knight reaches only its first hop: a second hop would cross an empty square of the box
    have knight : ∀ w ∈ d4Orbit 1 2,
        (t ∈ Vb.walk (embedBoard M r B) w s (Vb.leaperCap 2) ↔
          t ∈ Vs.walk B w s (Vs.leaperCap 2)) := by
      intro w hw
      apply walk_embed_box hM hMN hs ht
      intro j hj1 hjt hint
      have h1 := leaperCap_pos Vs 2
      have h2 := leaperCap_pos Vb 2
      rcases Nat.lt_or_ge j 2 with hj | hj
      · constructor <;> intro <;> omega
      · exfalso
        exact hkb w ((mem_d4Orbit_iff 1 2 w).mp hw)
          (inBox_ray_mid hs (hjt ▸ ht) (by omega)) (hint 1 (Nat.le_refl _) hj)
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨1, 2, Vs.leaperCap 2, ⟨rfl, rfl, rfl⟩, w, hw, (knight w hw).mp ht'⟩
    · rintro ⟨a, b, cap, ⟨rfl, rfl, rfl⟩, w, hw, ht'⟩
      exact ⟨1, 2, Vb.leaperCap 2, ⟨rfl, rfl, rfl⟩, w, hw, (knight w hw).mpr ht'⟩
  | A => simp [frameKind] at hk
  | C => simp [frameKind] at hk
  | AM => simp [frameKind] at hk
  | rider a b => simp [frameKind] at hk

/-- **Attacks agree inside the box.** -/
theorem attacksFrom_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) {s t : Sq} {pc : Piece}
    (hk : frameKind pc.kind = true) (hs : inBox M s = true) (ht : inBox M t = true)
    (hkn : pc.kind = .leaper 1 2 → KnightBlocked M B s) :
    Vb.attacksFrom (embedBoard M r B) s pc t = Vs.attacksFrom B s pc t := by
  by_cases hP : pc.kind = .P
  · unfold Variant.attacksFrom
    rw [hP]
  · apply Bool.eq_iff_iff.mpr
    rw [Vb.attacksFrom_officer hP, Vs.attacksFrom_officer hP]
    exact rays_embed hM hMN hk hP hs ht hkn

/-- One king of each colour in the box, and no wall pawn attacks it. (The two squares from
    which an enemy pawn would attack a king are in the box, off the board, or hold a wall pawn
    of the king's own colour.) -/
def KingsOK (M : Nat) (r : Int) (B : Board) : Prop :=
  ∀ c : Color, ∃ k, inBox M k = true ∧ B k = some ⟨c, .K⟩ ∧
    (∀ x, inBox M x = true → B x = some ⟨c, .K⟩ → x = k) ∧
    ∀ dx : Int, (dx = 1 ∨ dx = -1) →
      let a : Sq := (k.1 + dx, k.2 - pawnDir c.opp)
      inBox M a = true ∨ a.1 < 0 ∨ a.2 < 0 ∨ (wallPad r a).color = c

/-- The board conditions for check to agree: every piece of a kind handled here, every
    knight's first hops in the box blocked, and the kings as in `KingsOK`. -/
structure BoardOK (M : Nat) (r : Int) (B : Board) : Prop where
  kinds : ∀ s pc, inBox M s = true → B s = some pc → frameKind pc.kind = true
  knights : ∀ s c, inBox M s = true → B s = some ⟨c, .leaper 1 2⟩ → KnightBlocked M B s
  kings : KingsOK M r B

/-- **Check agrees:** in the wall-padded big board a side is in check iff it is in the small
    board. -/
theorem inCheck_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) (hB : BoardOK M r B) (c : Color) :
    Vb.inCheck (embedBoard M r B) c = Vs.inCheck B c := by
  obtain ⟨k, hk, hbk, huniq, hsafe⟩ := hB.kings c
  rw [Vs.inCheck_eq (by rw [onBoard_iff_inBox hM]; exact hk) hbk
      (fun x hx hbx => huniq x (by rw [← onBoard_iff_inBox hM]; exact hx) hbx),
    Vb.inCheck_eq (onBoard_of_inBox hMN hk) (by rw [embedBoard_in hk]; exact hbk)
      (fun x hxon hbx => by
        cases hxb : inBox M x
        · rw [Variant.onBoard_iff] at hxon
          rw [embedBoard_out hxb hxon.1 hxon.2.2.1] at hbx
          simp only [wallPad, Option.some.injEq] at hbx
          split at hbx <;> cases hbx
        · rw [embedBoard_in hxb] at hbx
          exact huniq x hxb hbx)]
  apply Bool.eq_iff_iff.mpr
  rw [Vb.attacked_iff, Vs.attacked_iff]
  constructor
  · rintro ⟨s, hs, pc, hbs, hcol, ha⟩
    cases hsb : inBox M s
    · -- a wall pawn cannot attack the king: it would stand on a square `KingsOK` vets
      exfalso
      rw [Variant.onBoard_iff] at hs
      rw [embedBoard_out hsb hs.1 hs.2.2.1] at hbs
      cases hbs
      have hpawn : (wallPad r s).kind = .P := by unfold wallPad; split <;> rfl
      simp only [Variant.attacksFrom, hpawn, decide_eq_true_eq] at ha
      rw [hcol] at ha
      have := hsafe (s.1 - k.1) (by omega)
      simp only at this
      have e : ((k.1 + (s.1 - k.1), k.2 - pawnDir c.opp) : Sq) = s := by
        obtain ⟨s1, s2⟩ := s
        simp only [Prod.mk.injEq] at ha ⊢
        constructor <;> omega
      rw [e, hsb] at this
      rcases this with h | h | h | h
      · cases h
      · omega
      · omega
      · rw [hcol] at h; exact Color.opp_ne c h
    · rw [embedBoard_in hsb] at hbs
      refine ⟨s, by rw [onBoard_iff_inBox hM]; exact hsb, pc, hbs, hcol, ?_⟩
      rw [← attacksFrom_embed (r := r) hM hMN (hB.kinds s pc hsb hbs) hsb hk
        (fun h => hB.knights s pc.color hsb (by rw [hbs, ← h]))]
      exact ha
  · rintro ⟨s, hs, pc, hbs, hcol, ha⟩
    have hsb : inBox M s = true := by rw [← onBoard_iff_inBox hM]; exact hs
    refine ⟨s, onBoard_of_inBox hMN hsb, pc, by rw [embedBoard_in hsb]; exact hbs, hcol, ?_⟩
    rw [attacksFrom_embed hM hMN (hB.kinds s pc hsb hbs) hsb hk
      (fun h => hB.knights s pc.color hsb (by rw [hbs, ← h]))]
    exact ha

end attacks

/-! ## Moves agree -/

namespace Variant

variable (V : Variant)

/-- A pawn's capture onto the square `dx` files over (no en passant). -/
def pawnCap (p : Position) (s : Sq) (c : Color) (dx : Int) : List Move :=
  if V.onBoard (s.1 + dx, s.2 + pawnDir c) then
    match p.board (s.1 + dx, s.2 + pawnDir c) with
    | some q => if q.color = c then [] else [Move.pawnCapture s (s.1 + dx, s.2 + pawnDir c)]
    | none => []
  else []

/-- **A pawn's moves, written out**, when it is off its start rank, nothing it can reach is on
    its promotion rank, and there is no en-passant trail. -/
theorem pawnMoves_simple {p : Position} {s : Sq} {c : Color} (hep : p.ep = none)
    (hstart : s.2 ≠ V.startRank c) (hpromo : s.2 + pawnDir c ≠ V.promoRank c) :
    V.pawnMoves p s c =
      (if V.onBoard (s.1, s.2 + pawnDir c) = true ∧ p.board (s.1, s.2 + pawnDir c) = none
        then [Move.push s (s.1, s.2 + pawnDir c)] else []) ++
      (V.pawnCap p s c (-1) ++ V.pawnCap p s c 1) := by
  unfold pawnMoves pawnCap
  simp only [hstart, ↓reduceIte, hep]
  congr 1
  · simp only [walk, Int.add_zero]
    split
    · rename_i hon
      split
      · rename_i hnone
        simp [hon, hnone, hpromo]
      · rename_i q hq
        simp [hq]
    · rename_i hoff
      simp [hoff]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    · by_cases hon : V.onBoard (s.1 + -1, s.2 + pawnDir c) = true
      · simp only [hon, ↓reduceIte]
        cases hb : p.board (s.1 + -1, s.2 + pawnDir c) with
        | none => rfl
        | some q => by_cases hq : q.color = c <;> simp [hq, hpromo]
      · simp [hon]
    · by_cases hon : V.onBoard (s.1 + 1, s.2 + pawnDir c) = true
      · simp only [hon, ↓reduceIte]
        cases hb : p.board (s.1 + 1, s.2 + pawnDir c) with
        | none => rfl
        | some q => by_cases hq : q.color = c <;> simp [hq, hpromo]
      · simp [hon]


/-- A move of a pawn of the side to move is pseudo-legal. -/
theorem mem_pseudoMoves_of_pawn {p : Position} {s : Sq} {m : Move} (hs : V.onBoard s = true)
    (hbs : p.board s = some ⟨p.turn, .P⟩) (hm : m ∈ V.pawnMoves p s p.turn) :
    m ∈ V.pseudoMoves p := by
  unfold Variant.pseudoMoves
  rw [List.mem_flatMap]
  refine ⟨s, V.mem_squares_of_onBoard hs, ?_⟩
  rw [hbs]
  simpa using hm

end Variant

/-- For the kinds handled here, the two variants' atoms have the same directions. -/
theorem atoms_dirs {V V' : Variant} {k : Kind} (hk : frameKind k = true) {a b cap : Nat}
    (h : (a, b, cap) ∈ V.atoms k) : ∃ cap', (a, b, cap') ∈ V'.atoms k := by
  cases k with
  | K =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | Q =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨V'.N, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨V'.N, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | R =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨V'.N, rfl, rfl, rfl⟩
  | B =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨V'.N, rfl, rfl, rfl⟩
  | P => simp [Variant.atoms] at h
  | leaper a' b' =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨V'.leaperCap b, rfl, rfl, rfl⟩
  | A => simp [frameKind] at hk
  | C => simp [frameKind] at hk
  | AM => simp [frameKind] at hk
  | rider _ _ => simp [frameKind] at hk

theorem atoms_ne_zero {V : Variant} {k : Kind} (hk : frameKind k = true) {a b cap : Nat}
    (h : (a, b, cap) ∈ V.atoms k) : a ≠ 0 ∨ b ≠ 0 := by
  cases k with
  | K | Q | R | B | P =>
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h <;>
      omega
  | leaper a' b' =>
    simp only [frameKind, Bool.and_eq_true, beq_iff_eq] at hk
    simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  | A => simp [frameKind] at hk
  | C => simp [frameKind] at hk
  | AM => simp [frameKind] at hk
  | rider _ _ => simp [frameKind] at hk

/-- A pawn that is stuck in both boards: blocked ahead, and nothing to capture (in the box no
    enemy piece, outside it a wall pawn of its own colour). -/
def PawnStuckBoth (M : Nat) (r : Int) (B : Board) (s : Sq) (c : Color) : Prop :=
  (inBox M (s.1, s.2 + pawnDir c) = true → B (s.1, s.2 + pawnDir c) ≠ none) ∧
  ∀ dx : Int, (dx = -1 ∨ dx = 1) →
    (inBox M (s.1 + dx, s.2 + pawnDir c) = true →
      ∀ q, B (s.1 + dx, s.2 + pawnDir c) = some q → q.color = c) ∧
    (inBox M (s.1 + dx, s.2 + pawnDir c) = false → 0 ≤ s.1 + dx → 0 ≤ s.2 + pawnDir c →
      (wallPad r (s.1 + dx, s.2 + pawnDir c)).color = c)

/-- A pawn away from start and promotion ranks, which cannot capture into the wall. -/
def PawnFree (M : Nat) (r : Int) (s : Sq) (c : Color) : Prop :=
  (match c with
    | .white => s.2 ≠ 1 ∧ s.2 + 2 < M
    | .black => s.2 + 2 < M ∧ 2 ≤ s.2) ∧
  ∀ dx : Int, (dx = -1 ∨ dx = 1) →
    inBox M (s.1 + dx, s.2 + pawnDir c) = false → 0 ≤ s.1 + dx → 0 ≤ s.2 + pawnDir c →
      (wallPad r (s.1 + dx, s.2 + pawnDir c)).color = c

/-- **The conditions for the moves of the side to move to agree.** -/
structure MovesOK (Vs : Variant) (M : Nat) (r : Int) (P : Position) : Prop where
  off : ∀ s, inBox M s = false → P.board s = none
  ep : P.ep = none
  castling : P.castling = ⟨false, false, false, false⟩
  board : BoardOK M r P.board
  /-- Every ray of an officer of the side to move that leaves the box meets its own wall. -/
  exits : ∀ s pc, inBox M s = true → P.board s = some pc → pc.color = P.turn → pc.kind ≠ .P →
    ∀ a b cap, (a, b, cap) ∈ Vs.atoms pc.kind → ∀ w ∈ d4Orbit a b, ∀ k : Nat, 1 ≤ k → k ≤ M →
      (∀ j, 1 ≤ j → j < k → inBox M (rayAt s w j) = true ∧ P.board (rayAt s w j) = none) →
      inBox M (rayAt s w k) = false → 0 ≤ (rayAt s w k).1 → 0 ≤ (rayAt s w k).2 →
      (wallPad r (rayAt s w k)).color = P.turn
  /-- Every pawn of the side to move is stuck in both boards, or free of rank effects. -/
  pawns : ∀ s, inBox M s = true → P.board s = some ⟨P.turn, .P⟩ →
    PawnStuckBoth M r P.board s P.turn ∨ PawnFree M r s P.turn
  /-- The wall pawns of the side to move find nothing to capture on the box's edge column. -/
  edge : ∀ y : Int, 0 ≤ y → y < M →
    (P.turn = .white → r + 1 ≤ y → ∀ q, P.board ((M : Int) - 1, y) = some q → q.color = .white) ∧
    (P.turn = .black → y ≤ r - 2 → ∀ q, P.board ((M : Int) - 1, y) = some q → q.color = .black)

section moves

variable {Vs Vb : Variant} {M : Nat} {r : Int}

/-- The wall pawns of the side to move are stuck. -/
theorem wall_pawn_stuck (hr : 1 ≤ r ∧ r ≤ M) {P : Position}
    (hP : MovesOK Vs M r P) {s : Sq} (hs : Vb.onBoard s = true) (hsb : inBox M s = false)
    (hcol : (wallPad r s).color = P.turn) :
    Vb.pawnMoves (embedPos M r P) s P.turn = [] := by
  rw [Variant.onBoard_iff] at hs
  have hsb' : ¬(0 ≤ s.1 ∧ s.1 < (M : Int) ∧ 0 ≤ s.2 ∧ s.2 < (M : Int)) := by
    rw [← inBox_iff, hsb]; simp
  -- a black wall pawn (below row `r`) or a white one (from row `r` up)
  have hside : (s.2 < r ∧ P.turn = .black) ∨ (r ≤ s.2 ∧ P.turn = .white) := by
    unfold wallPad at hcol
    by_cases hy : s.2 < r
    · rw [ite_eq_left hy] at hcol; exact Or.inl ⟨hy, hcol.symm⟩
    · rw [ite_eq_right hy] at hcol; exact Or.inr ⟨by omega, hcol.symm⟩
  apply Vb.pawnMoves_eq_nil (p := embedPos M r P) hP.ep
  · -- ahead of a wall pawn is more wall
    intro hon
    rw [Variant.onBoard_iff] at hon
    have hout : inBox M (s.1, s.2 + pawnDir P.turn) = false := by
      rw [← Bool.not_eq_true, inBox_iff]
      rcases hside with ⟨hy, ht⟩ | ⟨hy, ht⟩ <;> rw [ht] <;> simp only [pawnDir] <;> omega
    simp only at hon
    simp [embedPos, embedBoard_out hout hs.1 hon.2.2.1]
  · -- its forward diagonals hold its own wall, or its own pieces on the edge column
    intro dx hdx q hq
    simp only [embedPos] at hq
    cases hin : inBox M (s.1 + dx, s.2 + pawnDir P.turn)
    · by_cases hneg : s.1 + dx < 0 ∨ s.2 + pawnDir P.turn < 0
      · rw [embedBoard_neg hneg] at hq; cases hq
      rw [embedBoard_out hin (by omega) (by omega)] at hq
      cases hq
      rcases hside with ⟨hy, ht⟩ | ⟨hy, ht⟩ <;> rw [ht]
      · rw [wallPad_lt (by simp only [pawnDir]; omega)]
      · rw [wallPad_ge (by simp only [pawnDir]; omega)]
    · rw [embedBoard_in hin] at hq
      rw [inBox_iff] at hin
      have hedge := hP.edge (s.2 + pawnDir P.turn) hin.2.2.1 hin.2.2.2
      rcases hside with ⟨hy, ht⟩ | ⟨hy, ht⟩
      · rw [ht] at hq hedge hin ⊢
        simp only [pawnDir] at hq hedge hin
        have hx : s.1 + dx = (M : Int) - 1 := by omega
        rw [hx] at hq
        exact hedge.2 trivial (by omega) q hq
      · rw [ht] at hq hedge hin ⊢
        simp only [pawnDir] at hq hedge hin
        have hx : s.1 + dx = (M : Int) - 1 := by omega
        rw [hx] at hq
        exact hedge.1 trivial (by omega) q hq

/-- **A pawn's moves agree.** -/
theorem pawnMoves_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) {P : Position} (hP : MovesOK Vs M r P)
    {s : Sq} (hs : inBox M s = true) (hpawn : P.board s = some ⟨P.turn, .P⟩) :
    Vb.pawnMoves (embedPos M r P) s P.turn = Vs.pawnMoves P s P.turn := by
  have hs' := (inBox_iff).mp hs
  rcases hP.pawns s hs hpawn with ⟨hfwd, hdiag⟩ | ⟨hranks, hdiag⟩
  · -- stuck in both boards
    rw [Vb.pawnMoves_eq_nil (p := embedPos M r P) hP.ep ?_ ?_, Vs.pawnMoves_eq_nil hP.ep ?_ ?_]
    · intro hon
      rw [onBoard_iff_inBox hM] at hon
      exact hfwd hon
    · intro dx hdx q hq
      cases hin : inBox M (s.1 + dx, s.2 + pawnDir P.turn)
      · rw [hP.off _ hin] at hq; cases hq
      · exact (hdiag dx hdx).1 hin q hq
    · intro hon
      rw [Variant.onBoard_iff] at hon
      simp only [embedPos]
      cases hin : inBox M (s.1, s.2 + pawnDir P.turn)
      · rw [embedBoard_out hin hon.1 hon.2.2.1]; simp
      · rw [embedBoard_in hin]; exact hfwd hin
    · intro dx hdx q hq
      simp only [embedPos] at hq
      cases hin : inBox M (s.1 + dx, s.2 + pawnDir P.turn)
      · by_cases hneg : s.1 + dx < 0 ∨ s.2 + pawnDir P.turn < 0
        · rw [embedBoard_neg hneg] at hq; cases hq
        · rw [embedBoard_out hin (by omega) (by omega)] at hq
          cases hq
          exact (hdiag dx hdx).2 hin (by omega) (by omega)
      · rw [embedBoard_in hin] at hq
        exact (hdiag dx hdx).1 hin q hq
  · -- away from start and promotion ranks: compare the written-out moves
    have hrank : ∀ V : Variant, M ≤ V.N →
        s.2 ≠ V.startRank P.turn ∧ s.2 + pawnDir P.turn ≠ V.promoRank P.turn := by
      intro V hV
      generalize hc : P.turn = c at hranks ⊢
      cases c <;> simp only [Variant.startRank, Variant.promoRank, pawnDir] at hranks ⊢ <;> omega
    obtain ⟨hsb1, hpb1⟩ := hrank Vb hMN
    obtain ⟨hss1, hps1⟩ := hrank Vs (by omega)
    rw [Vb.pawnMoves_simple (p := embedPos M r P) hP.ep hsb1 hpb1,
      Vs.pawnMoves_simple hP.ep hss1 hps1]
    congr 1
    · -- the push
      have hiff : (Vb.onBoard (s.1, s.2 + pawnDir P.turn) = true ∧
            (embedPos M r P).board (s.1, s.2 + pawnDir P.turn) = none) ↔
          (Vs.onBoard (s.1, s.2 + pawnDir P.turn) = true ∧
            P.board (s.1, s.2 + pawnDir P.turn) = none) := by
        simp only [embedPos]
        constructor
        · rintro ⟨hon, hb⟩
          cases hin : inBox M (s.1, s.2 + pawnDir P.turn)
          · rw [Variant.onBoard_iff] at hon
            rw [embedBoard_out hin hon.1 hon.2.2.1] at hb; cases hb
          · rw [embedBoard_in hin] at hb
            exact ⟨by rw [onBoard_iff_inBox hM]; exact hin, hb⟩
        · rintro ⟨hon, hb⟩
          rw [onBoard_iff_inBox hM] at hon
          exact ⟨onBoard_of_inBox hMN hon, by rw [embedBoard_in hon]; exact hb⟩
      by_cases h1 : Vs.onBoard (s.1, s.2 + pawnDir P.turn) = true ∧
          P.board (s.1, s.2 + pawnDir P.turn) = none
      · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hiff.mp h)), ite_eq_right h1]
    · -- the captures
      have hcap : ∀ dx : Int, (dx = -1 ∨ dx = 1) →
          Vb.pawnCap (embedPos M r P) s P.turn dx = Vs.pawnCap P s P.turn dx := by
        intro dx hdx
        unfold Variant.pawnCap
        simp only [embedPos]
        cases hin : inBox M (s.1 + dx, s.2 + pawnDir P.turn)
        · have hvs : Vs.onBoard (s.1 + dx, s.2 + pawnDir P.turn) = false := by
            rw [onBoard_iff_inBox hM]; exact hin
          rw [hvs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hon
            rw [Variant.onBoard_iff] at hon
            simp only at hon
            rw [embedBoard_out hin hon.1 hon.2.2.1]
            simp only
            rw [ite_eq_left ((hdiag dx hdx) hin hon.1 hon.2.2.1)]
          · rfl
        · rw [onBoard_of_inBox hMN hin, show Vs.onBoard (s.1 + dx, s.2 + pawnDir P.turn) = true by
            rw [onBoard_iff_inBox hM]; exact hin, embedBoard_in hin]
      rw [hcap (-1) (Or.inl rfl), hcap 1 (Or.inr rfl)]

/-- **An officer's moves agree.** -/
theorem officerMoves_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) {P : Position}
    (hP : MovesOK Vs M r P) {s : Sq} {pc : Piece} (hs : inBox M s = true)
    (hbs : P.board s = some pc) (hcol : pc.color = P.turn) (hk : pc.kind ≠ .P) {m : Move} :
    m ∈ Vb.officerMoves (embedBoard M r P.board) s pc ↔ m ∈ Vs.officerMoves P.board s pc := by
  have hs' := inBox_iff.mp hs
  have hkind := hP.board.kinds s pc hs hbs
  have hkn : pc.kind = .leaper 1 2 → KnightBlocked M P.board s := fun h =>
    hP.board.knights s pc.color hs (by rw [hbs, ← h])
  rw [Vb.mem_officerMoves_iff, Vs.mem_officerMoves_iff]
  constructor
  · rintro ⟨a, b, cap, hatom, w, hw, t, ht, hnot, rfl⟩
    cases htb : inBox M t
    · -- a square outside the box would be the first wall square, of the mover's own colour
      exfalso
      obtain ⟨k, hk1, rfl, hon, hint⟩ := walk_embed_out htb ht
      rw [Variant.onBoard_iff] at hon
      have hw0 := d4_ne_zero (atoms_ne_zero hkind hatom) hw
      obtain ⟨cap', hatom'⟩ := atoms_dirs (V' := Vs) hkind hatom
      have hkM : k ≤ M := by
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · omega
        · have := ray_lt_of_inBox hs (hint (k - 1) (by omega) (by omega)).1 hw0
          omega
      have := hP.exits s pc hs hbs hcol hk a b cap' hatom' w hw k hk1 hkM hint htb hon.1 hon.2.2.1
      apply hnot (wallPad r (rayAt s w k)) (embedBoard_out htb hon.1 hon.2.2.1)
      rw [this, hcol]
    · obtain ⟨a', b', cap', hatom', w', hw', ht'⟩ :=
        (rays_embed hM hMN hkind hk hs htb hkn).mp ⟨a, b, cap, hatom, w, hw, ht⟩
      refine ⟨a', b', cap', hatom', w', hw', t, ht', fun q hq => ?_, rfl⟩
      exact hnot q (by rw [embedBoard_in htb]; exact hq)
  · rintro ⟨a, b, cap, hatom, w, hw, t, ht, hnot, rfl⟩
    have htb : inBox M t = true := by
      rw [← onBoard_iff_inBox hM]; exact (Vs.mem_walk cap s t ht).1
    obtain ⟨a', b', cap', hatom', w', hw', ht'⟩ :=
      (rays_embed (r := r) hM hMN hkind hk hs htb hkn).mpr ⟨a, b, cap, hatom, w, hw, ht⟩
    refine ⟨a', b', cap', hatom', w', hw', t, ht', fun q hq => ?_, rfl⟩
    rw [embedBoard_in htb] at hq
    exact hnot q hq

/-- **Pseudo-legal moves agree.** -/
theorem pseudoMoves_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) (hr : 1 ≤ r ∧ r ≤ M)
    {P : Position} (hP : MovesOK Vs M r P) (m : Move) :
    m ∈ Vb.pseudoMoves (embedPos M r P) ↔ m ∈ Vs.pseudoMoves P := by
  constructor
  · intro h
    obtain ⟨s, pc, hs, hbs, hcol, hm⟩ := Vb.mem_pseudoMoves h
    simp only [embedPos] at hbs hcol
    cases hsb : inBox M s
    · -- a wall pawn: stuck
      exfalso
      have hs' := (Variant.onBoard_iff Vb).mp hs
      rw [embedBoard_out hsb hs'.1 hs'.2.2.1] at hbs
      cases hbs
      have hpk : (wallPad r s).kind = .P := by unfold wallPad; split <;> rfl
      rcases hm with ⟨-, hm⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
      · rw [hcol, wall_pawn_stuck hr hP hs hsb hcol] at hm
        cases hm
      · exact hk hpk
      · rw [hpk] at hk; cases hk
    · rw [embedBoard_in hsb] at hbs
      have hsv : Vs.onBoard s = true := by rw [onBoard_iff_inBox hM]; exact hsb
      rcases hm with ⟨hk, hm⟩ | ⟨hk, hm⟩ | ⟨hk, hm⟩
      · have hpc : pc = ⟨P.turn, .P⟩ := by
          obtain ⟨c, k⟩ := pc; simp only at hk hcol; rw [hk, hcol]
        subst hpc
        rw [pawnMoves_embed hM hMN hP hsb hbs] at hm
        exact Vs.mem_pseudoMoves_of_pawn hsv hbs hm
      · exact Vs.mem_pseudoMoves_of_officer hsv hbs hcol hk
          ((officerMoves_embed hM hMN hP hsb hbs hcol hk).mp hm)
      · rw [Vb.castleMoves_eq_nil (p := embedPos M r P) hP.castling] at hm
        cases hm
  · intro h
    obtain ⟨s, pc, hs, hbs, hcol, hm⟩ := Vs.mem_pseudoMoves h
    have hsb : inBox M s = true := by rw [← onBoard_iff_inBox hM]; exact hs
    have hbe : (embedPos M r P).board s = some pc := by
      simp only [embedPos]; rw [embedBoard_in hsb]; exact hbs
    rcases hm with ⟨hk, hm⟩ | ⟨hk, hm⟩ | ⟨hk, hm⟩
    · have hpc : pc = ⟨P.turn, .P⟩ := by
        obtain ⟨c, k⟩ := pc; simp only at hk hcol; rw [hk, hcol]
      subst hpc
      rw [← pawnMoves_embed hM hMN hP hsb hbs] at hm
      exact Vb.mem_pseudoMoves_of_pawn (onBoard_of_inBox hMN hsb) hbe hm
    · exact Vb.mem_pseudoMoves_of_officer (onBoard_of_inBox hMN hsb) hbe hcol hk
        ((officerMoves_embed hM hMN hP hsb hbs hcol hk).mpr hm)
    · rw [Vs.castleMoves_eq_nil hP.castling] at hm
      cases hm

/-- A move inside the box that lifts one piece and puts it down. -/
def BoxMove (M : Nat) : Move → Prop
  | .step f t | .push f t | .pawnCapture f t => inBox M f = true ∧ inBox M t = true
  | _ => False

theorem pawn_ranks {M : Nat} {r : Int} {s : Sq} {c : Color} (h : PawnFree M r s c) (V : Variant)
    (hV : M ≤ V.N) : s.2 ≠ V.startRank c ∧ s.2 + pawnDir c ≠ V.promoRank c := by
  obtain ⟨hranks, -⟩ := h
  cases c <;> simp only [Variant.startRank, Variant.promoRank, pawnDir] at hranks ⊢ <;> omega

theorem vs_pawnMoves_nil (hM : Vs.N = M) {P : Position} (hP : MovesOK Vs M r P) {s : Sq}
    (hst : PawnStuckBoth M r P.board s P.turn) : Vs.pawnMoves P s P.turn = [] :=
  Vs.pawnMoves_eq_nil hP.ep (fun hon => hst.1 (by rwa [onBoard_iff_inBox hM] at hon))
    (fun dx hdx q hq => by
      cases hin : inBox M (s.1 + dx, s.2 + pawnDir P.turn)
      · rw [hP.off _ hin] at hq; cases hq
      · exact (hst.2 dx hdx).1 hin q hq)

/-- Every pseudo-legal move on the small board stays in the box. -/
theorem pseudo_boxMove (hM : Vs.N = M) {P : Position} (hP : MovesOK Vs M r P) {m : Move}
    (h : m ∈ Vs.pseudoMoves P) : BoxMove M m := by
  obtain ⟨s, pc, hs, hbs, hcol, hm⟩ := Vs.mem_pseudoMoves h
  have hsb : inBox M s = true := by rw [← onBoard_iff_inBox hM]; exact hs
  rcases hm with ⟨hk, hm⟩ | ⟨hk, hm⟩ | ⟨hk, hm⟩
  · have hpc : pc = ⟨P.turn, .P⟩ := by
      obtain ⟨c, k⟩ := pc; simp only at hk hcol; rw [hk, hcol]
    subst hpc
    rcases hP.pawns s hsb hbs with hst | hfree
    · rw [vs_pawnMoves_nil hM hP hst] at hm; cases hm
    · obtain ⟨hss, hps⟩ := pawn_ranks hfree Vs (by omega)
      rw [Vs.pawnMoves_simple hP.ep hss hps] at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm | hm
      · split at hm
        · rename_i hc
          rcases List.mem_singleton.mp hm with rfl
          exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hc.1⟩
        · cases hm
      all_goals
        unfold Variant.pawnCap at hm
        split at hm
        · rename_i hon
          split at hm
          · split at hm
            · cases hm
            · rcases List.mem_singleton.mp hm with rfl
              exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hon⟩
          · cases hm
        · cases hm
  · obtain ⟨t, rfl, hon, -⟩ := Vs.mem_officerMoves hm
    exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hon⟩
  · rw [Vs.castleMoves_eq_nil hP.castling] at hm
    cases hm

/-- **Playing a move commutes with the embedding.** -/
theorem play_embed {P : Position} (hcas : P.castling = ⟨false, false, false, false⟩) {m : Move}
    (hm : BoxMove M m) : Vb.play (embedPos M r P) m = embedPos M r (Vs.play P m) := by
  have hboard : ∀ f t : Sq, inBox M f = true → inBox M t = true →
      ((embedBoard M r P.board).set f none).set t (P.board f) =
        embedBoard M r ((P.board.set f none).set t (P.board f)) := by
    intro f t hf ht
    funext x
    by_cases hxt : x = t
    · subst hxt
      rw [Board.set_same, embedBoard_in ht, Board.set_same]
    · rw [Board.set_ne _ _ hxt]
      by_cases hxf : x = f
      · subst hxf
        rw [Board.set_same, embedBoard_in hf, Board.set_ne _ _ hxt, Board.set_same]
      · rw [Board.set_ne _ _ hxf]
        unfold embedBoard
        split
        · rw [Board.set_ne _ _ hxt, Board.set_ne _ _ hxf]
        · rfl
  cases m with
  | step f t | push f t | pawnCapture f t =>
    obtain ⟨hf, ht⟩ := hm
    simp only [Variant.play, Variant.finish, embedPos, hcas, Vb.updateCastling_none,
      Vs.updateCastling_none, Variant.isKindAt, embedBoard_in hf, embedBoard_in ht, hboard f t hf ht]
    try rfl
  | _ => exact hm.elim

/-- **Legal moves agree:** on the wall-padded big board the legal moves of a position passing
    the local checks are exactly its legal moves on the small board. -/
theorem legalMoves_embed (hM : Vs.N = M) (hMN : M ≤ Vb.N) (hr : 1 ≤ r ∧ r ≤ M)
    {P : Position} (hP : MovesOK Vs M r P)
    (hpost : ∀ m ∈ Vs.pseudoMoves P, BoardOK M r (Vs.play P m).board) (m : Move) :
    m ∈ Vb.legalMoves (embedPos M r P) ↔ m ∈ Vs.legalMoves P := by
  unfold Variant.legalMoves
  rw [List.mem_filter, List.mem_filter, pseudoMoves_embed hM hMN hr hP m]
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨hm, ?_⟩
    rw [play_embed hP.castling (pseudo_boxMove hM hP hm)] at hc
    simp only [embedPos] at hc
    rw [inCheck_embed hM hMN (hpost m hm)] at hc
    exact hc
  · rintro ⟨hm, hc⟩
    refine ⟨hm, ?_⟩
    rw [play_embed hP.castling (pseudo_boxMove hM hP hm)]
    simp only [embedPos]
    rw [inCheck_embed hM hMN (hpost m hm)]
    exact hc

/-- The square a move starts from. -/
def Move.origin : Move → Sq
  | .step f _ | .push f _ | .pawnCapture f _ | .promote f _ _ | .enPassant f _ _
  | .castle f _ _ _ => f

/-! ### One move at a time

The other direction alone: a legal move on the small board stays legal on the big one, given
only conditions about the piece that moves and the board after the move. -/

/-- A free pawn's moves agree. -/
theorem pawnMoves_embed_free (hM : Vs.N = M) (hMN : M ≤ Vb.N) {P : Position}
    (hep : P.ep = none) {s : Sq} {c : Color} (hfree : PawnFree M r s c) :
    Vb.pawnMoves (embedPos M r P) s c = Vs.pawnMoves P s c := by
  obtain ⟨hsb1, hpb1⟩ := pawn_ranks hfree Vb hMN
  obtain ⟨hss1, hps1⟩ := pawn_ranks hfree Vs (by omega)
  have hdiag := hfree.2
  rw [Vb.pawnMoves_simple (p := embedPos M r P) hep hsb1 hpb1, Vs.pawnMoves_simple hep hss1 hps1]
  congr 1
  · have hiff : (Vb.onBoard (s.1, s.2 + pawnDir c) = true ∧
          (embedPos M r P).board (s.1, s.2 + pawnDir c) = none) ↔
        (Vs.onBoard (s.1, s.2 + pawnDir c) = true ∧ P.board (s.1, s.2 + pawnDir c) = none) := by
      simp only [embedPos]
      constructor
      · rintro ⟨hon, hb⟩
        cases hin : inBox M (s.1, s.2 + pawnDir c)
        · rw [Variant.onBoard_iff] at hon
          rw [embedBoard_out hin hon.1 hon.2.2.1] at hb; cases hb
        · rw [embedBoard_in hin] at hb
          exact ⟨by rw [onBoard_iff_inBox hM]; exact hin, hb⟩
      · rintro ⟨hon, hb⟩
        rw [onBoard_iff_inBox hM] at hon
        exact ⟨onBoard_of_inBox hMN hon, by rw [embedBoard_in hon]; exact hb⟩
    by_cases h1 : Vs.onBoard (s.1, s.2 + pawnDir c) = true ∧ P.board (s.1, s.2 + pawnDir c) = none
    · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (hiff.mp h)), ite_eq_right h1]
  · have hcap : ∀ dx : Int, (dx = -1 ∨ dx = 1) →
        Vb.pawnCap (embedPos M r P) s c dx = Vs.pawnCap P s c dx := by
      intro dx hdx
      unfold Variant.pawnCap
      simp only [embedPos]
      cases hin : inBox M (s.1 + dx, s.2 + pawnDir c)
      · have hvs : Vs.onBoard (s.1 + dx, s.2 + pawnDir c) = false := by
          rw [onBoard_iff_inBox hM]; exact hin
        rw [hvs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hon
          rw [Variant.onBoard_iff] at hon
          simp only at hon
          rw [embedBoard_out hin hon.1 hon.2.2.1]
          simp only
          rw [ite_eq_left ((hdiag dx hdx) hin hon.1 hon.2.2.1)]
        · rfl
      · rw [onBoard_of_inBox hMN hin, show Vs.onBoard (s.1 + dx, s.2 + pawnDir c) = true by
          rw [onBoard_iff_inBox hM]; exact hin, embedBoard_in hin]
    rw [hcap (-1) (Or.inl rfl), hcap 1 (Or.inr rfl)]

/-- **A single legal move stays legal on the big board**, given only that the board satisfies
    `BoardOK` before and after it, and that a pawn making it is free of rank effects. -/
theorem legal_embed_of (hM : Vs.N = M) (hMN : M ≤ Vb.N) {Q : Position}
    (hep : Q.ep = none) (hcas : Q.castling = ⟨false, false, false, false⟩)
    (hB : BoardOK M r Q.board) {m : Move} (hm : m ∈ Vs.legalMoves Q)
    (hpawn : ∀ c, Q.board (Move.origin m) = some ⟨c, .P⟩ → PawnFree M r (Move.origin m) c)
    (hpost : BoardOK M r (Vs.play Q m).board) :
    m ∈ Vb.legalMoves (embedPos M r Q) ∧ BoxMove M m := by
  unfold Variant.legalMoves at hm ⊢
  rw [List.mem_filter] at hm ⊢
  obtain ⟨hps, hchk⟩ := hm
  obtain ⟨s, pc, hs, hbs, hcol, hmv⟩ := Vs.mem_pseudoMoves hps
  have hsb : inBox M s = true := by rw [← onBoard_iff_inBox hM]; exact hs
  have hbe : (embedPos M r Q).board s = some pc := by
    simp only [embedPos]; rw [embedBoard_in hsb]; exact hbs
  -- the move is pseudo-legal on the big board, and stays in the box
  have hpseudo : m ∈ Vb.pseudoMoves (embedPos M r Q) ∧ BoxMove M m := by
    rcases hmv with ⟨hk, hmv⟩ | ⟨hk, hmv⟩ | ⟨hk, hmv⟩
    · have hpc : pc = ⟨Q.turn, .P⟩ := by
        obtain ⟨c, k⟩ := pc; simp only at hk hcol; rw [hk, hcol]
      subst hpc
      have hfrm : Move.origin m = s := by
        rcases Vs.mem_pawnMoves hmv with ⟨t, rfl, -⟩ | ⟨t, k, rfl, -⟩ | ⟨t, rfl, -⟩ | ⟨t, c, rfl, -⟩ <;>
          rfl
      have hfree := hpawn Q.turn (by rw [hfrm]; exact hbs)
      rw [hfrm] at hfree
      refine ⟨Vb.mem_pseudoMoves_of_pawn (onBoard_of_inBox hMN hsb) hbe
        (by show m ∈ Vb.pawnMoves (embedPos M r Q) s Q.turn
            rw [pawnMoves_embed_free hM hMN hep hfree]; exact hmv), ?_⟩
      obtain ⟨hss, hps'⟩ := pawn_ranks hfree Vs (by omega)
      rw [Vs.pawnMoves_simple hep hss hps'] at hmv
      simp only [List.mem_append] at hmv
      rcases hmv with hmv | hmv | hmv
      · split at hmv
        · rename_i hc
          rcases List.mem_singleton.mp hmv with rfl
          exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hc.1⟩
        · cases hmv
      all_goals
        unfold Variant.pawnCap at hmv
        split at hmv
        · rename_i hon
          split at hmv
          · split at hmv
            · cases hmv
            · rcases List.mem_singleton.mp hmv with rfl
              exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hon⟩
          · cases hmv
        · cases hmv
    · have hkind := hB.kinds s pc hsb hbs
      have hkn : pc.kind = .leaper 1 2 → KnightBlocked M Q.board s := fun h =>
        hB.knights s pc.color hsb (by rw [hbs, ← h])
      refine ⟨Vb.mem_pseudoMoves_of_officer (onBoard_of_inBox hMN hsb) hbe hcol hk ?_, ?_⟩
      · rw [Vb.mem_officerMoves_iff]
        rw [Vs.mem_officerMoves_iff] at hmv
        obtain ⟨a, b, cap, hatom, w, hw, t, ht, hnot, rfl⟩ := hmv
        have htb : inBox M t = true := by
          rw [← onBoard_iff_inBox hM]; exact (Vs.mem_walk cap s t ht).1
        obtain ⟨a', b', cap', hatom', w', hw', ht'⟩ :=
          (rays_embed (r := r) hM hMN hkind hk hsb htb hkn).mpr ⟨a, b, cap, hatom, w, hw, ht⟩
        refine ⟨a', b', cap', hatom', w', hw', t, ht', fun q hq => ?_, rfl⟩
        simp only [embedPos] at hq
        rw [embedBoard_in htb] at hq
        exact hnot q hq
      · obtain ⟨t, rfl, hon, -⟩ := Vs.mem_officerMoves hmv
        exact ⟨hsb, by rw [← onBoard_iff_inBox hM]; exact hon⟩
    · rw [Vs.castleMoves_eq_nil hcas] at hmv
      cases hmv
  refine ⟨⟨hpseudo.1, ?_⟩, hpseudo.2⟩
  rw [play_embed hcas hpseudo.2]
  simp only [embedPos]
  rw [inCheck_embed hM hMN hpost]
  exact hchk

end moves

/-! ## Checking the conditions by computation

Boolean versions of `BoardOK` and `MovesOK`, for the kernel to evaluate on the small board,
with soundness proofs. -/

section check

variable (Vs : Variant) (M : Nat) (r : Int)

def kindsB (B : Board) : Bool :=
  Vs.squares.all fun s => match B s with
    | some pc => frameKind pc.kind
    | none => true

def knightsB (B : Board) : Bool :=
  Vs.squares.all fun s => match B s with
    | some pc =>
      if pc.kind = .leaper 1 2 then
        (d4Raw 1 2).all fun w => !inBox M (rayAt s w 1) || (B (rayAt s w 1)).isSome
      else true
    | none => true

def kingSafeB (c : Color) (k : Sq) : Bool :=
  [(1 : Int), -1].all fun dx =>
    inBox M (k.1 + dx, k.2 - pawnDir c.opp) || decide (k.1 + dx < 0) ||
      decide (k.2 - pawnDir c.opp < 0) ||
      decide ((wallPad r (k.1 + dx, k.2 - pawnDir c.opp)).color = c)

def kingsB (B : Board) : Bool :=
  [Color.white, Color.black].all fun c =>
    match Vs.squares.filter (fun s => decide (B s = some ⟨c, .K⟩)) with
    | [k] => kingSafeB M r c k
    | _ => false

def boardB (B : Board) : Bool := kindsB Vs B && knightsB Vs M B && kingsB Vs M r B

/-- Walk along a ray from step `k`; where it leaves the box before meeting a piece, check that
    it leaves the board or meets a wall pawn of colour `c`. -/
def exitB (B : Board) (s w : Sq) (c : Color) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    if inBox M (rayAt s w k) then
      (if (B (rayAt s w k)).isSome then true else exitB B s w c fuel (k + 1))
    else decide ((rayAt s w k).1 < 0) || decide ((rayAt s w k).2 < 0) ||
      decide ((wallPad r (rayAt s w k)).color = c)

def exitsB (P : Position) : Bool :=
  Vs.squares.all fun s => match P.board s with
    | some pc =>
      if pc.color = P.turn ∧ pc.kind ≠ .P then
        (Vs.atoms pc.kind).all fun (a, b, _) =>
          (d4Raw a b).all fun w => exitB M r P.board s w P.turn (M + 1) 1
      else true
    | none => true

def pawnStuckB (B : Board) (s : Sq) (c : Color) : Bool :=
  (!inBox M (s.1, s.2 + pawnDir c) || (B (s.1, s.2 + pawnDir c)).isSome) &&
  [(-1 : Int), 1].all fun dx =>
    if inBox M (s.1 + dx, s.2 + pawnDir c) then
      (match B (s.1 + dx, s.2 + pawnDir c) with
        | some q => decide (q.color = c)
        | none => true)
    else decide (s.1 + dx < 0) || decide (s.2 + pawnDir c < 0) ||
      decide ((wallPad r (s.1 + dx, s.2 + pawnDir c)).color = c)

def pawnFreeB (s : Sq) (c : Color) : Bool :=
  (match c with
    | .white => decide (s.2 ≠ 1 ∧ s.2 + 2 < M)
    | .black => decide (s.2 + 2 < M ∧ 2 ≤ s.2)) &&
  [(-1 : Int), 1].all fun dx =>
    inBox M (s.1 + dx, s.2 + pawnDir c) || decide (s.1 + dx < 0) ||
      decide (s.2 + pawnDir c < 0) || decide ((wallPad r (s.1 + dx, s.2 + pawnDir c)).color = c)

def pawnsB (P : Position) : Bool :=
  Vs.squares.all fun s =>
    if P.board s = some ⟨P.turn, .P⟩ then
      pawnStuckB M r P.board s P.turn || pawnFreeB M r s P.turn
    else true

def edgeB (P : Position) : Bool :=
  (List.range M).all fun y =>
    (match P.turn with
      | .white => !decide (r + 1 ≤ (y : Int)) ||
          (match P.board ((M : Int) - 1, (y : Int)) with
            | some q => decide (q.color = .white)
            | none => true)
      | .black => !decide ((y : Int) ≤ r - 2) ||
          (match P.board ((M : Int) - 1, (y : Int)) with
            | some q => decide (q.color = .black)
            | none => true))

def notKnight (o : Option Piece) : Bool :=
  match o with
  | some pc => decide (pc.kind ≠ .leaper 1 2)
  | none => true

def notKing (o : Option Piece) : Bool :=
  match o with
  | some pc => decide (pc.kind ≠ .K)
  | none => true

/-- A move keeps the board conditions: it captures no king, moves no knight, uncovers no
    knight's hop, and a moving king lands where no wall pawn attacks it. -/
def keepsB (B : Board) (f t : Sq) : Bool :=
  (B f).isSome && notKing (B t) && notKnight (B f) &&
    (match B f with
      | some pc => if pc.kind = .K then kingSafeB M r pc.color t else true
      | none => true) &&
    (d4Raw 1 2).all fun w =>
      !inBox M (rayAt f w 1) || decide (rayAt f w 1 = t) || notKnight (B (rayAt f w 1))

def postB (B : Board) : Move → Bool
  | .step f t | .push f t | .pawnCapture f t => keepsB M r B f t
  | _ => false

/-- The local checks about the side to move (the board conditions are checked separately). -/
def frameMovesB (P : Position) : Bool :=
  decide (P.ep = none) && decide (P.castling = ⟨false, false, false, false⟩) &&
    exitsB Vs M r P && pawnsB Vs M r P && edgeB M r P &&
    (Vs.pseudoMoves P).all (postB M r P.board)

/-- **All the local checks**, as one computation on the small board. -/
def frameB (P : Position) : Bool := boardB Vs M r P.board && frameMovesB Vs M r P

/-- A pawn about to move is free of rank effects. -/
def pawnOKB (Q : Position) (m : Move) : Bool :=
  match Q.board (Move.origin m) with
  | some ⟨c, .P⟩ => pawnFreeB M r (Move.origin m) c
  | _ => true

end check

/-! ### Soundness of the checks -/

section soundness

variable {Vs : Variant} {M : Nat} {r : Int}

theorem mem_squares_of_inBox (hM : Vs.N = M) {s : Sq} (h : inBox M s = true) : s ∈ Vs.squares :=
  Vs.mem_squares_of_onBoard (by rw [onBoard_iff_inBox hM]; exact h)

theorem kingSafeB_sound {c : Color} {k : Sq} (h : kingSafeB M r c k = true) :
    ∀ dx : Int, (dx = 1 ∨ dx = -1) →
      let a : Sq := (k.1 + dx, k.2 - pawnDir c.opp)
      inBox M a = true ∨ a.1 < 0 ∨ a.2 < 0 ∨ (wallPad r a).color = c := by
  intro dx hdx
  simp only [kingSafeB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, decide_eq_true_eq] at h
  have := h dx (by omega)
  simp only
  rcases this with ((h1 | h1) | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

theorem boardB_sound (hM : Vs.N = M) {B : Board} (h : boardB Vs M r B = true) :
    BoardOK M r B := by
  simp only [boardB, Bool.and_eq_true] at h
  obtain ⟨⟨hkinds, hknights⟩, hkings⟩ := h
  refine ⟨fun s pc hs hbs => ?_, fun s c hs hbs => ?_, fun c => ?_⟩
  · have := List.all_eq_true.mp hkinds s (mem_squares_of_inBox hM hs)
    rw [hbs] at this
    exact this
  · intro w hw hin
    have := List.all_eq_true.mp hknights s (mem_squares_of_inBox hM hs)
    rw [hbs] at this
    simp only [↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at this
    rcases this w hw with h1 | h1
    · rw [hin] at h1; cases h1
    · intro hn; rw [hn] at h1; cases h1
  · have hc := List.all_eq_true.mp hkings c (by cases c <;> simp)
    split at hc
    · rename_i k hk
      have hmem : ∀ x, x ∈ Vs.squares.filter (fun s => decide (B s = some ⟨c, .K⟩)) ↔ x = k := by
        intro x; rw [hk]; simp
      have hkk := (hmem k).mpr rfl
      rw [List.mem_filter, decide_eq_true_eq] at hkk
      refine ⟨k, by rw [← onBoard_iff_inBox hM]; exact Vs.mem_squares hkk.1, hkk.2,
        fun x hx hbx => (hmem x).mp (List.mem_filter.mpr ⟨mem_squares_of_inBox hM hx, by simp [hbx]⟩),
        fun dx hdx => ?_⟩
      exact kingSafeB_sound hc dx hdx
    · cases hc

theorem exitB_sound {B : Board} {s w : Sq} {c : Color} : ∀ (fuel k0 : Nat),
    exitB M r B s w c fuel k0 = true → ∀ k, k0 ≤ k → k < k0 + fuel →
      (∀ j, k0 ≤ j → j < k → inBox M (rayAt s w j) = true ∧ B (rayAt s w j) = none) →
      inBox M (rayAt s w k) = false →
      (rayAt s w k).1 < 0 ∨ (rayAt s w k).2 < 0 ∨ (wallPad r (rayAt s w k)).color = c
  | 0, _, _, k, h1, h2, _, _ => by omega
  | fuel + 1, k0, h, k, h1, h2, hint, hout => by
    unfold exitB at h
    by_cases hin : inBox M (rayAt s w k0) = true
    · rw [ite_eq_left hin] at h
      rcases Nat.lt_or_ge k0 k with hlt | hge
      · have hj := hint k0 (Nat.le_refl _) hlt
        rw [hj.2] at h
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        exact exitB_sound fuel (k0 + 1) h k (by omega) (by omega)
          (fun j hj1 hj2 => hint j (by omega) hj2) hout
      · have : k = k0 := by omega
        subst this
        rw [hin] at hout; cases hout
    · rw [ite_eq_right hin] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_ge k0 k with hlt | hge
      · exact absurd (hint k0 (Nat.le_refl _) hlt).1 hin
      · have : k = k0 := by omega
        subst this
        rcases h with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem d4_12_neg {w : Sq} (hw : w ∈ d4Raw 1 2) : ((-w.1, -w.2) : Sq) ∈ d4Raw 1 2 := by
  obtain ⟨w1, w2⟩ := w
  simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem rayAt_neg (s w : Sq) : rayAt (rayAt s w 1) ((-w.1, -w.2) : Sq) 1 = s := by
  obtain ⟨s1, s2⟩ := s
  simp only [rayAt, Prod.mk.injEq]
  constructor <;> omega

/-- **A move passing `keepsB` keeps the board conditions.** -/
theorem keepsB_sound {B : Board} (hB : BoardOK M r B) {f t : Sq} (hf : inBox M f = true)
    (ht : inBox M t = true) (h : keepsB M r B f t = true) :
    BoardOK M r ((B.set f none).set t (B f)) := by
  simp only [keepsB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hsome, hnk⟩, hnn⟩, hks⟩, hhop⟩ := h
  have hval : ∀ x, ((B.set f none).set t (B f)) x =
      if x = t then B f else if x = f then none else B x := by
    intro x; simp only [Board.set]
  refine ⟨fun x pc hx hbx => ?_, fun x c hx hbx => ?_, fun c => ?_⟩
  · -- kinds: every piece is one of `B`'s
    rw [hval] at hbx
    split at hbx
    · exact hB.kinds f pc hf hbx
    · split at hbx
      · cases hbx
      · exact hB.kinds x pc hx hbx
  · -- knights: no knight moved, and none lost a blocker
    intro w hw hin
    rw [hval] at hbx
    split at hbx
    · simp [notKnight, hbx] at hnn
    · rename_i hxt
      split at hbx
      · cases hbx
      · rename_i hxf
        rw [hval]
        split
        · intro hn
          rw [hn] at hsome
          cases hsome
        · split
          · rename_i hyt hyf
            -- the knight's hop is `f`: then the knight stands on a hop of `f`
            exfalso
            have hneg := d4_12_neg hw
            have hback : rayAt f ((-w.1, -w.2) : Sq) 1 = x := by rw [← hyf]; exact rayAt_neg x w
            have := hhop (-w.1, -w.2) hneg
            rw [hback] at this
            rcases this with (h1 | h1) | h1
            · rw [hx] at h1; cases h1
            · exact hxt h1
            · simp [notKnight, hbx] at h1
          · exact hB.knights x c hx hbx w hw hin
  · -- kings: still one of each colour, and safe
    obtain ⟨k, hk, hbk, huniq, hsafe⟩ := hB.kings c
    by_cases hfk : B f = some ⟨c, .K⟩
    · -- this king moved to `t`
      have hkf : f = k := huniq f hf hfk
      refine ⟨t, ht, by rw [hval]; simp [hfk], fun x hx hbx => ?_, ?_⟩
      · rw [hval] at hbx
        split at hbx
        · assumption
        · split at hbx
          · cases hbx
          · rename_i _ hxf
            exact absurd (hkf ▸ huniq x hx hbx) hxf
      · rw [hfk] at hks
        simp only [↓reduceIte] at hks
        exact kingSafeB_sound hks
    · -- this king stayed where it was
      have hkt : k ≠ t := by
        intro e
        rw [e] at hbk
        simp [notKing, hbk] at hnk
      have hkf : k ≠ f := by intro e; rw [e] at hbk; exact hfk hbk
      refine ⟨k, hk, by rw [hval, ite_eq_right hkt, ite_eq_right hkf]; exact hbk, fun x hx hbx => ?_, hsafe⟩
      rw [hval] at hbx
      split at hbx
      · exact absurd hbx hfk
      · split at hbx
        · cases hbx
        · exact huniq x hx hbx

theorem pawnFreeB_sound {s : Sq} {c : Color} (h : pawnFreeB M r s c = true) : PawnFree M r s c := by
  simp only [pawnFreeB, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hranks, hd⟩ := h
  refine ⟨?_, fun dx hdx hin h1 h2 => ?_⟩
  · cases c <;> simpa using hranks
  · have := hd dx (by omega)
    rw [hin] at this
    simp only [Bool.false_eq_true, false_or] at this
    rcases this with (h | h) | h
    · omega
    · omega
    · exact h

theorem pawnOKB_sound {Q : Position} {m : Move} (h : pawnOKB M r Q m = true) :
    ∀ c, Q.board (Move.origin m) = some ⟨c, .P⟩ → PawnFree M r (Move.origin m) c := by
  intro c hc
  unfold pawnOKB at h
  rw [hc] at h
  exact pawnFreeB_sound h

/-- **The computed checks imply the conditions of the padding theorem** (given the board
    conditions). -/
theorem frameMovesB_sound (hM : Vs.N = M) {P : Position} (h : frameMovesB Vs M r P = true)
    (hboard : BoardOK M r P.board) (hoff : ∀ s, inBox M s = false → P.board s = none) :
    MovesOK Vs M r P ∧ ∀ m ∈ Vs.pseudoMoves P, BoardOK M r (Vs.play P m).board := by
  simp only [frameMovesB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hep, hcas⟩, hexits⟩, hpawns⟩, hedge⟩, hpost⟩ := h
  suffices hmo : MovesOK Vs M r P by
    refine ⟨hmo, fun m hm => ?_⟩
    have hk := List.all_eq_true.mp hpost m hm
    have hbox := pseudo_boxMove hM hmo hm
    cases m with
    | step f t | push f t | pawnCapture f t =>
      exact keepsB_sound hboard hbox.1 hbox.2 hk
    | _ => exact hbox.elim
  refine ⟨hoff, hep, hcas, hboard, ?_, ?_, ?_⟩
  · -- exits
    intro s pc hs hbs hcol hk a b cap hatom w hw k hk1 hkM hint hout h1 h2
    have hx := List.all_eq_true.mp hexits s (mem_squares_of_inBox hM hs)
    rw [hbs] at hx
    simp only [hcol, ne_eq, hk, not_false_eq_true, and_self, ↓reduceIte] at hx
    have hx2 := List.all_eq_true.mp hx (a, b, cap) hatom
    simp only at hx2
    have hx3 := List.all_eq_true.mp hx2 w ((mem_d4Orbit_iff a b w).mp hw)
    rcases exitB_sound (M + 1) 1 hx3 k hk1 (by omega)
      (fun j hj1 hj2 => hint j hj1 hj2) hout with h' | h' | h'
    · omega
    · omega
    · exact h'
  · -- pawns
    intro s hs hbs
    have hx := List.all_eq_true.mp hpawns s (mem_squares_of_inBox hM hs)
    rw [ite_eq_left hbs] at hx
    simp only [Bool.or_eq_true] at hx
    rcases hx with hst | hfree
    · left
      simp only [pawnStuckB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hst
      obtain ⟨hf, hd⟩ := hst
      refine ⟨fun hin hn => ?_, fun dx hdx => ⟨fun hin q hq => ?_, fun hin h1 h2 => ?_⟩⟩
      · rcases hf with hf | hf
        · rw [hin] at hf; cases hf
        · rw [hn] at hf; cases hf
      · have := hd dx (by omega)
        rw [ite_eq_left hin, hq] at this
        simpa using this
      · have := hd dx (by omega)
        rw [ite_eq_right (by rw [hin]; simp)] at this
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        rcases this with (h | h) | h
        · omega
        · omega
        · exact h
    · exact Or.inr (pawnFreeB_sound hfree)
  · -- edge
    intro y hy0 hyM
    have hx := List.all_eq_true.mp hedge y.toNat (by simp only [List.mem_range]; omega)
    rw [show ((y.toNat : Nat) : Int) = y by omega] at hx
    constructor
    · intro ht hry q hq
      rw [ht] at hx
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        hq] at hx
      rcases hx with hx | hx
      · omega
      · simpa using hx
    · intro ht hry q hq
      rw [ht] at hx
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        hq] at hx
      rcases hx with hx | hx
      · omega
      · simpa using hx

/-- **The computed checks imply the conditions of the padding theorem.** -/
theorem frameB_sound (hM : Vs.N = M) {P : Position} (h : frameB Vs M r P = true)
    (hoff : ∀ s, inBox M s = false → P.board s = none) :
    MovesOK Vs M r P ∧ ∀ m ∈ Vs.pseudoMoves P, BoardOK M r (Vs.play P m).board := by
  simp only [frameB, Bool.and_eq_true] at h
  exact frameMovesB_sound hM h.2 (boardB_sound hM h.1) hoff

end soundness

end LatticeChess.Rules

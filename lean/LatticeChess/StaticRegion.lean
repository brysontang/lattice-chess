/-
  Lattice Chess N×N — The static lemma over a half's whole region
  ================================================================
  Every piece of a half's region but White's king, from two rows over the region's bottom to
  the top edge, is stuck (`Lay.region_stuckAt`). A piece near an anchor is in that anchor's
  picture: a route's island (`ritPic`, `riPic`), a clause island (`ciPic`), a strict crossing
  (`scPic`), an island on the coup de grace's diagonal (`kiPic`), an altar (`alPic`) or White's
  king's corner (`kgPic`); the wrappers here turn each picture's box lemma into `StuckAt`. A
  piece off all of them is at the board's edges (`StaticEdge.lean`) or in the region's middle,
  where every square next to it is far from the anchors (`Lay.far_nb`) and `StaticMid.lean`
  applies.
-/
import LatticeChess.StaticMid

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- Inside the board, from the seam up, a half's frame is the half. -/
theorem frame_in {N Y0 : Int} {H H' : Half} {x y : Int} (hY : Y0 ≤ y) (hx : 0 ≤ x)
    (hx' : x < N) (hy : 0 ≤ y) (hy' : y < N) : frameCell N Y0 H H' x y = H.cell x y := by
  unfold frameCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The altar's centres, as boxes. -/
theorem alCenters_mem {a b : Int} (h : (-9 ≤ a ∧ a ≤ 4 ∧ -5 ≤ b ∧ b ≤ 5) ∨
    (-9 ≤ a ∧ a ≤ -2 ∧ 6 ≤ b ∧ b ≤ 14)) : (a, b) ∈ alCenters := by
  unfold alCenters
  rcases h with h | h
  · apply List.mem_append_left
    rw [List.mem_flatMap]
    refine ⟨(a + 9).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(b + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    simp only [Prod.mk.injEq]
    omega
  · apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨(a + 9).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(b - 6).toNat, List.mem_range.mpr (by omega), ?_⟩
    simp only [Prod.mk.injEq]
    omega

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- Around the highest route's island: `ritPic`. -/
theorem rit_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : L.rx 0 - 4 ≤ x) (hx' : x ≤ L.rx 0 + 4) (hy : L.rx 0 + P.top - 4 ≤ y)
    (hy' : y ≤ L.rx 0 + P.top + 4) : StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hm := L.rx_mod (Nat.zero_le L.R)
  have hrR := L.rx_mono (Nat.zero_le L.R) (Nat.le_refl L.R)
  obtain ⟨a, ha, ha9⟩ : ∃ a : Nat, x - L.rx 0 + 4 = (a : Int) ∧ a < 9 :=
    ⟨(x - L.rx 0 + 4).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb9⟩ : ∃ b : Nat, y - (L.rx 0 + P.top) + 4 = (b : Int) ∧ b < 9 :=
    ⟨(y - (L.rx 0 + P.top) + 4).toNat, by omega, by omega⟩
  refine ⟨ritPic, (a : Int) - 4, (b : Int) - 4, rit_stuck f ⟨a, ha9⟩ ⟨b, hb9⟩,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.rit_box (dx := (a : Int) - 4 + dx) (dy := (b : Int) - 4 + dy) (by omega) (by omega)
      (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a route's island under the highest: `riPic`. -/
theorem ri_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom) {i : Nat}
    (hi : i ≤ L.R) (h0 : i ≠ 0) (hx : L.rx i - 4 ≤ x) (hx' : x ≤ L.rx i + 4)
    (hy : L.rx i + (P.top - 21 * (i : Int)) - 4 ≤ y)
    (hy' : y ≤ L.rx i + (P.top - 21 * (i : Int)) + 8) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hm := L.rx_mod hi
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  obtain ⟨a, ha, ha9⟩ : ∃ a : Nat, x - L.rx i + 4 = (a : Int) ∧ a < 9 :=
    ⟨(x - L.rx i + 4).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb13⟩ : ∃ b : Nat,
      y - (L.rx i + (P.top - 21 * (i : Int))) + 4 = (b : Int) ∧ b < 13 :=
    ⟨(y - (L.rx i + (P.top - 21 * (i : Int))) + 4).toNat, by omega, by omega⟩
  refine ⟨riPic, (a : Int) - 4, (b : Int) - 4, ri_stuck f ⟨a, ha9⟩ ⟨b, hb13⟩,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.ri_box hi h0 (dx := (a : Int) - 4 + dx) (dy := (b : Int) - 4 + dy) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a clause island: `ciPic`. -/
theorem ci_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    {q : Int × Int} (hq : q ∈ P.cisl) (hx : q.1 - 3 ≤ x) (hx' : x ≤ q.1 + 3) (hy : q.2 - 3 ≤ y)
    (hy' : y ≤ q.2 + 3) : StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨fx, hfx, i, hi, rfl⟩ := L.cisl q hq
  simp only at hx hx' hy hy'
  have hf := L.file_mem hfx
  obtain ⟨a, ha, ha7⟩ : ∃ a : Nat, x - fx + 3 = (a : Int) ∧ a < 7 :=
    ⟨(x - fx + 3).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb7⟩ : ∃ b : Nat,
      y - (fx + (P.top - 21 * (i : Int))) + 3 = (b : Int) ∧ b < 7 :=
    ⟨(y - (fx + (P.top - 21 * (i : Int))) + 3).toNat, by omega, by omega⟩
  refine ⟨ciPic (if i = 0 then 21 else 0), (a : Int) - 3, (b : Int) - 3,
    ci_stuck f _ (by split <;> simp) ⟨a, ha7⟩ ⟨b, hb7⟩, fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.ci_box hfx hi hq (dx := (a : Int) - 3 + dx) (dy := (b : Int) - 3 + dy) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a strict crossing: `scPic`. -/
theorem sc_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    {cl : Clock} (hcl : cl ∈ P.clocks) {i : Nat} (hi : i ≤ L.R) (hlt : L.rx i < cl.x)
    (hx : cl.x - 4 ≤ x) (hx' : x ≤ cl.x + 4) (hy : cl.x + (P.top - 21 * (i : Int)) - 4 ≤ y)
    (hy' : y ≤ cl.x + (P.top - 21 * (i : Int)) + 4) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hcm := L.clock_mod hcl; have hcc := L.c1clock cl hcl
  obtain ⟨a, ha, ha9⟩ : ∃ a : Nat, x - cl.x + 4 = (a : Int) ∧ a < 9 :=
    ⟨(x - cl.x + 4).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb9⟩ : ∃ b : Nat,
      y - (cl.x + (P.top - 21 * (i : Int))) + 4 = (b : Int) ∧ b < 9 :=
    ⟨(y - (cl.x + (P.top - 21 * (i : Int))) + 4).toNat, by omega, by omega⟩
  refine ⟨scPic (if i = 0 then 21 else 0), (a : Int) - 4, (b : Int) - 4,
    sc_stuck f _ (by split <;> simp) ⟨a, ha9⟩ ⟨b, hb9⟩, fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.sc_box hcl hi hlt (dx := (a : Int) - 4 + dx) (dy := (b : Int) - 4 + dy) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a clock's island on the coup de grace's diagonal: `kiPic`. -/
theorem kic_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    {cl : Clock} (hcl : cl ∈ P.clocks) (hx : cl.x - 3 ≤ x) (hx' : x ≤ cl.x + 3)
    (hy : cl.x + P.ocdg - 3 ≤ y) (hy' : y ≤ cl.x + P.ocdg + 3) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hcm := L.clock_mod hcl; have hcc := L.c1clock cl hcl
  obtain ⟨a, ha, ha7⟩ : ∃ a : Nat, x - cl.x + 3 = (a : Int) ∧ a < 7 :=
    ⟨(x - cl.x + 3).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb7⟩ : ∃ b : Nat, y - (cl.x + P.ocdg) + 3 = (b : Int) ∧ b < 7 :=
    ⟨(y - (cl.x + P.ocdg) + 3).toNat, by omega, by omega⟩
  refine ⟨kiPic, (a : Int) - 3, (b : Int) - 3, ki_stuck f ⟨a, ha7⟩ ⟨b, hb7⟩,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.kic_box hcl (dx := (a : Int) - 3 + dx) (dy := (b : Int) - 3 + dy) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a turn's island on the coup de grace's diagonal, but the last turn's: `kiPic`. -/
theorem kit_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    {a : Int} (ha : a ∈ P.turnFile) (hk : a ≠ P.kx - 4) (hx : a - 3 ≤ x) (hx' : x ≤ a + 3)
    (hy : a + P.ocdg - 3 ≤ y) (hy' : y ≤ a + P.ocdg + 3) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hf := L.file_mem (L.turn_mem ha)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨u, hu, hu7⟩ : ∃ u : Nat, x - a + 3 = (u : Int) ∧ u < 7 :=
    ⟨(x - a + 3).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb7⟩ : ∃ b : Nat, y - (a + P.ocdg) + 3 = (b : Int) ∧ b < 7 :=
    ⟨(y - (a + P.ocdg) + 3).toNat, by omega, by omega⟩
  refine ⟨kiPic, (u : Int) - 3, (b : Int) - 3, ki_stuck f ⟨u, hu7⟩ ⟨b, hb7⟩,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.kit_box ha hk (dx := (u : Int) - 3 + dx) (dy := (b : Int) - 3 + dy) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around a clause file's altar: `alPic`. -/
theorem al_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    {fx : Int} (hfx : fx ∈ P.file)
    (h : (fx - 9 ≤ x ∧ x ≤ fx + 4 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 5) ∨
      (fx - 9 ≤ x ∧ x ≤ fx - 2 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 14)) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hf := L.file_mem hfx
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  refine ⟨alPic (decide (P.k = 4)), x - fx, y - (fx + P.dA),
    al_stuck f (decide (P.k = 4)) (x - fx, y - (fx + P.dA)) (alCenters_mem (by omega)),
    fun dx dy h1 h2 h3 h4 => ?_⟩
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.al_box hfx (dx := x - fx + dx) (dy := y - (fx + P.dA) + dy) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
  congr 1 <;> omega

include L in
/-- Around White's king, but the king itself: `kgPic`. -/
theorem kg_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : P.kx - 8 ≤ x) (hx' : x ≤ P.kx + 5) (hy : P.kx + P.ocdg - 8 ≤ y) (hy' : y ≤ N - 1)
    (hk : ¬ (x = P.kx ∧ y = P.kx + P.ocdg))
    (hcl : ∀ cl ∈ P.clocks, 3 < (x - cl.x).natAbs ∨ 3 < (y - (cl.x + P.ocdg)).natAbs) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨a, ha, ha14⟩ : ∃ a : Nat, x - P.kx + 8 = (a : Int) ∧ a < 14 :=
    ⟨(x - P.kx + 8).toNat, by omega, by omega⟩
  obtain ⟨b, hb', hb12⟩ : ∃ b : Nat, y - (P.kx + P.ocdg) + 8 = (b : Int) ∧ b < 12 :=
    ⟨(y - (P.kx + P.ocdg) + 8).toNat, by omega, by omega⟩
  have hT : N - 1 - (P.kx + P.ocdg) ∈ [(2 : Int), 3] := by
    rcases (show N - 1 - (P.kx + P.ocdg) = 2 ∨ N - 1 - (P.kx + P.ocdg) = 3 by omega)
      with h | h <;> rw [h] <;> simp
  refine ⟨kgPic (N - 1 - (P.kx + P.ocdg)), (a : Int) - 8, (b : Int) - 8,
    kg_stuck f _ hT ⟨a, ha14⟩ ⟨b, hb12⟩ (by simp only; omega) (by simp only; omega),
    fun dx dy h1 h2 h3 h4 => ?_⟩
  by_cases hT' : N ≤ y + dy
  · unfold frameCell kgPic
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [frame_in (by omega) (by omega) (by omega) (by omega) (by omega),
    ← L.kg_box (dx := (a : Int) - 8 + dx) (dy := (b : Int) - 8 + dy) (by omega) (by omega)
      (by omega) (by omega) (fun cl hc => by have := hcl cl hc; omega)]
  congr 1 <;> omega

include L in
/-- **Next to a square off every anchored picture**, every square is far from the anchors. -/
theorem far_nb {x y : Int}
    (hRI : ∀ i, i ≤ L.R → ¬ (L.rx i - 4 ≤ x ∧ x ≤ L.rx i + 4 ∧
      L.rx i + (P.top - 21 * (i : Int)) - 4 ≤ y ∧
      y ≤ L.rx i + (P.top - 21 * (i : Int)) + (if i = 0 then 4 else 8)))
    (hCI : ∀ q ∈ P.cisl, ¬ (q.1 - 3 ≤ x ∧ x ≤ q.1 + 3 ∧ q.2 - 3 ≤ y ∧ y ≤ q.2 + 3))
    (hSC : ∀ cl ∈ P.clocks, ∀ i, i ≤ L.R → L.rx i < cl.x → ¬ (cl.x - 4 ≤ x ∧ x ≤ cl.x + 4 ∧
      cl.x + (P.top - 21 * (i : Int)) - 4 ≤ y ∧ y ≤ cl.x + (P.top - 21 * (i : Int)) + 4))
    (hKI : ∀ cl ∈ P.clocks, ¬ (cl.x - 3 ≤ x ∧ x ≤ cl.x + 3 ∧ cl.x + P.ocdg - 3 ≤ y ∧
      y ≤ cl.x + P.ocdg + 3))
    (hKT : ∀ a ∈ P.turnFile, a ≠ P.kx - 4 → ¬ (a - 3 ≤ x ∧ x ≤ a + 3 ∧ a + P.ocdg - 3 ≤ y ∧
      y ≤ a + P.ocdg + 3))
    (hAL : ∀ fx ∈ P.file, ¬ ((fx - 9 ≤ x ∧ x ≤ fx + 4 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 5) ∨
      (fx - 9 ≤ x ∧ x ≤ fx - 2 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 14)))
    (hKG : ¬ (P.kx - 8 ≤ x ∧ x ≤ P.kx + 5 ∧ P.kx + P.ocdg - 8 ≤ y))
    {dx dy : Int} (h1 : -1 ≤ dx) (h2 : dx ≤ 1) (h3 : -1 ≤ dy) (h4 : dy ≤ 1) :
    L.Far (x + dx) (y + dy) := by
  refine ⟨by omega, fun f hf => ?_, fun i hi => ?_, fun q hq => ?_, fun cl hcl => ?_,
    fun a ha => ?_, fun cl hcl i hi hlt => ?_⟩
  · have := hAL f hf
    omega
  · have := hRI i hi
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at this
      have hc : L.capI i = L.rx i + P.ocdg - 14 := by unfold capI; rw [ite_eq_left h0]
      exact ⟨by omega, fun hx => by omega⟩
    · rw [ite_eq_right h0] at this
      have hc : L.capI i = L.rx i + (P.top - 21 * (i : Int)) + 7 := by
        unfold capI; rw [ite_eq_right h0]
      exact ⟨by omega, fun hx => by omega⟩
  · have := hCI q hq
    omega
  · have := hKI cl hcl
    omega
  · by_cases hk : a = P.kx - 4
    · omega
    · have := hKT a ha hk
      omega
  · have := hSC cl hcl i hi hlt
    omega

include L in
/-- **Every piece of a half's region but White's king is stuck**: from two rows over the
    region's bottom up, each piece's 3 × 3 square is that of one of the reference pictures. -/
theorem region_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 0 ≤ x) (hx' : x ≤ N - 1) (hy : P.bottom + 2 ≤ y) (hy' : y ≤ N - 1)
    (hpc : (mkHalf N P).cell x y ≠ '.') (hk : ¬ (x = P.kx ∧ y = P.kx + P.ocdg)) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  -- the anchored pictures
  by_cases hRI : ∃ i, i ≤ L.R ∧ (L.rx i - 4 ≤ x ∧ x ≤ L.rx i + 4 ∧
      L.rx i + (P.top - 21 * (i : Int)) - 4 ≤ y ∧
      y ≤ L.rx i + (P.top - 21 * (i : Int)) + (if i = 0 then 4 else 8))
  · obtain ⟨i, hi, h1, h2, h3, h4⟩ := hRI
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at h4
      subst h0
      exact L.rit_stuckAt f Y0 H' hY h1 h2 (by omega) (by omega)
    · rw [ite_eq_right h0] at h4
      exact L.ri_stuckAt f Y0 H' hY hi h0 h1 h2 h3 h4
  by_cases hCI : ∃ q ∈ P.cisl, q.1 - 3 ≤ x ∧ x ≤ q.1 + 3 ∧ q.2 - 3 ≤ y ∧ y ≤ q.2 + 3
  · obtain ⟨q, hq, h1, h2, h3, h4⟩ := hCI
    exact L.ci_stuckAt f Y0 H' hY hq h1 h2 h3 h4
  by_cases hSC : ∃ cl ∈ P.clocks, ∃ i, i ≤ L.R ∧ L.rx i < cl.x ∧ (cl.x - 4 ≤ x ∧
      x ≤ cl.x + 4 ∧ cl.x + (P.top - 21 * (i : Int)) - 4 ≤ y ∧
      y ≤ cl.x + (P.top - 21 * (i : Int)) + 4)
  · obtain ⟨cl, hcl, i, hi, hlt, h1, h2, h3, h4⟩ := hSC
    exact L.sc_stuckAt f Y0 H' hY hcl hi hlt h1 h2 h3 h4
  by_cases hKI : ∃ cl ∈ P.clocks, cl.x - 3 ≤ x ∧ x ≤ cl.x + 3 ∧ cl.x + P.ocdg - 3 ≤ y ∧
      y ≤ cl.x + P.ocdg + 3
  · obtain ⟨cl, hcl, h1, h2, h3, h4⟩ := hKI
    exact L.kic_stuckAt f Y0 H' hY hcl h1 h2 h3 h4
  by_cases hKT : ∃ a ∈ P.turnFile, a ≠ P.kx - 4 ∧ (a - 3 ≤ x ∧ x ≤ a + 3 ∧
      a + P.ocdg - 3 ≤ y ∧ y ≤ a + P.ocdg + 3)
  · obtain ⟨a, ha, hne, h1, h2, h3, h4⟩ := hKT
    exact L.kit_stuckAt f Y0 H' hY ha hne h1 h2 h3 h4
  by_cases hAL : ∃ fx ∈ P.file, (fx - 9 ≤ x ∧ x ≤ fx + 4 ∧ fx + P.dA - 5 ≤ y ∧
      y ≤ fx + P.dA + 5) ∨ (fx - 9 ≤ x ∧ x ≤ fx - 2 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 14)
  · obtain ⟨fx, hfx, h⟩ := hAL
    exact L.al_stuckAt f Y0 H' hY hfx h
  by_cases hKG : P.kx - 8 ≤ x ∧ x ≤ P.kx + 5 ∧ P.kx + P.ocdg - 8 ≤ y
  · exact L.kg_stuckAt f Y0 H' hY hKG.1 hKG.2.1 hKG.2.2 hy' hk (fun cl hcl => by
      have : ¬ (cl.x - 3 ≤ x ∧ x ≤ cl.x + 3 ∧ cl.x + P.ocdg - 3 ≤ y ∧
          y ≤ cl.x + P.ocdg + 3) := fun h => hKI ⟨cl, hcl, h⟩
      omega)
  -- the board's edges
  by_cases hLE : x ≤ 2 ∧ P.ocdg - 16 ≤ y - x ∧ y - x ≤ P.ocdg + 3
  · exact L.le_stuckAt f Y0 H' hY hx hLE.1 hLE.2.1 hLE.2.2
  by_cases hTE : N - 3 ≤ y ∧ 1 ≤ x ∧ x ≤ 6 * ((N + 2) / 6 - 1)
  · exact L.te_stuckAt f Y0 H' hY hTE.2.1 hTE.2.2 hTE.1 hy' (by omega)
  by_cases hx0 : x = 0
  · subst hx0
    exact L.gsl_stuckAt f Y0 H' hY hy hy' (by omega)
  by_cases hxr : 6 * ((N + 2) / 6 - 1) + 1 ≤ x
  · exact L.gsr_stuckAt f Y0 H' hY hxr hx' hy hy'
  -- the middle: White's wall beside the staircase, else the region with the band
  have hF : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → L.Far (x + dx) (y + dy) :=
    fun dx dy h1 h2 h3 h4 => L.far_nb (fun i hi h => hRI ⟨i, hi, h⟩)
      (fun q hq h => hCI ⟨q, hq, h⟩) (fun cl hcl i hi hlt h => hSC ⟨cl, hcl, i, hi, hlt, h⟩)
      (fun cl hcl h => hKI ⟨cl, hcl, h⟩) (fun a ha hne h => hKT ⟨a, ha, hne, h⟩)
      (fun fx hfx h => hAL ⟨fx, hfx, h⟩) hKG h1 h2 h3 h4
  by_cases hS : ∃ dx dy, -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧
      P.stairAt N (x + dx) (y + dy) = true
  · obtain ⟨sx, sy, h1, h2, h3, h4, hst⟩ := hS
    exact L.gs_stuckAt f Y0 H' hY (by omega) (by omega) hy (by omega) hF h1 h2 h3 h4 hst hpc
  · refine L.br_stuckAt f Y0 H' hY (by omega) (by omega) hy (by omega) hF
      (fun dx dy h1 h2 h3 h4 => ?_) (fun fx hfx h => hAL ⟨fx, hfx, h⟩) hLE
    cases h : P.stairAt N (x + dx) (y + dy)
    · rfl
    · exact absurd ⟨dx, dy, h1, h2, h3, h4, h⟩ hS

end Lay

end LatticeChess.Instance

/-
  Lattice Chess N×N — The static lemma around the region's islands and crossings
  ==============================================================================
  Around each island and crossing of the crossing region a half is, square for square, one of
  the pictures of `StaticRef.lean`, on every half `build` lays out: a route's island under the
  highest with its gate, its cap and the staircase (`Lay.ri_box`), the highest route's island
  with the band over it (`Lay.rit_box`), a clause island (`Lay.ci_box`), a strict crossing of a
  clock's file with a route's diagonal (`Lay.sc_box`), and the islands of the clocks and the
  turns on the coup de grace's diagonal (`Lay.kic_box`, `Lay.kit_box`). Each layer is read off
  where only one anchor reaches (`Lay.capLayer_near`, `Lay.isl_near`, `Lay.strict_near`), and
  the region's background near a route's diagonal or the coup de grace's is the model region's
  (`bg_mid_model`, `bg_top_model`, `bgRegion_cdg`).
-/
import LatticeChess.StaticLayers

namespace LatticeChess.Instance

open LatticeChess.Rules

/-! ## Folds where one anchor paints -/

theorem findSome?_eq_of {α β : Type} {g : α → Option β} {v : Option β} : ∀ {l : List α},
    (∀ a ∈ l, g a = none ∨ g a = v) → (v ≠ none → ∃ a ∈ l, g a = v) → l.findSome? g = v
  | [], _, h2 => by
    cases v with
    | none => rfl
    | some c =>
      obtain ⟨a, ha, -⟩ := h2 (by simp)
      cases ha
  | b :: l, h1, h2 => by
    rw [List.findSome?_cons]
    rcases h1 b (List.mem_cons_self ..) with hb | hb
    · rw [hb]
      exact findSome?_eq_of (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) fun hv => by
        obtain ⟨a, ha, hga⟩ := h2 hv
        rcases List.mem_cons.mp ha with rfl | ha
        · exact absurd (hb ▸ hga).symm hv
        · exact ⟨a, ha, hga⟩
    · rw [hb]
      cases v with
      | some c => rfl
      | none =>
        exact findSome?_eq_of (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) fun hv =>
          absurd rfl hv

/-- Anchors that paint the same where they paint at all: the fold gives what they paint. -/
theorem foldl_orElse_same {α β : Type} {g : α → Option β} {l : List α} {v : Option β}
    (h1 : ∀ a ∈ l, g a = none ∨ g a = v) (h2 : v ≠ none → ∃ a ∈ l, g a = v) :
    l.foldl (fun acc a => g a <|> acc) none = v := by
  rw [foldl_orElse, findSome?_eq_of (fun a ha => h1 a (List.mem_reverse.mp ha)) fun hv => by
    obtain ⟨a, ha, h⟩ := h2 hv
    exact ⟨a, List.mem_reverse.mpr ha, h⟩]
  cases v <;> rfl

/-- What one route's cap paints: its gate, and its file up to the cap. -/
def capG (N x y : Int) (rc : Route × Int) : Option Char :=
  islandGate.cell (x - rc.1.x) (y - (rc.1.x + rc.1.o)) <|>
    if x = rc.1.x ∧ rc.1.x + rc.1.o + 1 ≤ y ∧ y ≤ min rc.2 (N - 2) then
      some (if y = rc.2 then 'B' else 'P') else none

theorem capLayer_eq_fold (caps : List (Route × Int)) (N x y : Int) :
    capLayer caps N x y = caps.foldl (fun acc rc => capG N x y rc <|> acc) none := by
  unfold capLayer capG
  congr 1
  funext acc rc
  dsimp only
  exact (orElse_assoc _ _ _).symm

/-! ## The background near a diagonal, as the model region shows it -/

/-- Near a route's diagonal under the highest. -/
theorem bg_mid_model {lo ocdg o d u : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg)
    (ho : lo ≤ o) (ho' : o + 21 ≤ lo + 21 * R) (hom : (o - lo) % 21 = 0) (hd : -20 ≤ d)
    (hd' : d ≤ 21) : bgRegion lo ocdg R u (o + d) = bgRegion 0 73 1 u d := by
  rw [bgRegion_band hocdg (by omega) (by omega), bgRegion_band (by omega) (by omega) (by omega)]
  congr 1
  omega

/-- Near the highest route's diagonal, the coup de grace's 52 over it. -/
theorem bg_top_model {lo ocdg d u : Int} {R : Nat} (hocdg : ocdg = lo + 21 * R + 52)
    (hu : 0 ≤ u ∧ u < 6) (hd : -20 ≤ d) (hd' : d ≤ 32) :
    bgRegion lo ocdg R u (lo + 21 * R + d) = bgRegion 0 73 1 u (21 + d) := by
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    unfold bgRegion
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega) |
      (rw [seamPat_P (by omega), seamPat_P (by omega)])
  · rw [bgRegion_top (by omega) hR hu (by omega) (by omega)]
    congr 1
    omega

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- The altars paint nothing away from each clause file's altar. -/
theorem altar_none {x y : Int}
    (h : ∀ f ∈ P.file, x < f - 8 ∨ f + 3 < x ∨ y < f + P.dA - 4 ∨ f + P.dA + 13 < y) :
    P.altarLayer (mkHalf N P).bs x y = none := by
  rw [L.bs_eq]
  unfold Plan.altarLayer
  refine foldl_id fun fb hfb acc => ?_
  have hz := zip_map_self (fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2)) P.file []
  rw [List.append_nil] at hz
  rw [hz, List.mem_map] at hfb
  obtain ⟨f, hf, rfl⟩ := hfb
  have h1 := h f hf
  have hab : ∀ e ∈ (if P.k = 4 then altar4 else altar3).cells,
      -6 ≤ e.1 ∧ e.1 ≤ 3 ∧ -4 ≤ e.2.1 ∧ e.2.1 ≤ 4 := by
    split
    · exact altar4_box
    · exact altar3_box
  dsimp only
  rw [Patch.cell_box turnP_box (by omega), ite_eq_right (by omega),
    Patch.cell_box hab (by omega),
    ite_eq_right (by
      intro hc
      have hq := List.contains_iff_mem.mp hc
      simp only [alBs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hq
      omega),
    ite_eq_right (by omega)]
  rfl

/-- **One route's cap paints**: near route `i`'s island, where every other route's gate and
    file are away. -/
theorem capLayer_near {i : Nat} (hi : i ≤ L.R) {x y : Int}
    (h : ∀ j, j ≤ L.R → j ≠ i → (3 < (x - L.rx j).natAbs ∨
      3 < (y - (L.rx j + (P.top - 21 * (j : Int)))).natAbs) ∧
      (x = L.rx j → y ≤ L.rx j + (P.top - 21 * (j : Int)) ∨ L.capI j < y)) :
    capLayer (P.routes.map fun r => (r, capRow P r)) N x y =
      (islandGate.cell (x - L.rx i) (y - (L.rx i + (P.top - 21 * (i : Int)))) <|>
        if x = L.rx i ∧ L.rx i + (P.top - 21 * (i : Int)) + 1 ≤ y ∧ y ≤ min (L.capI i) (N - 2)
        then some (if y = L.capI i then 'B' else 'P') else none) := by
  have htop := L.top
  have hcap : ∀ r ∈ P.routes, ∀ j, r.x = L.rx j → r.o = P.top - 21 * (j : Int) →
      capRow P r = L.capI j := by
    intro r _ j hx ho
    unfold capRow capI
    by_cases h0 : j = 0
    · rw [ite_eq_left (by omega), ite_eq_left h0, hx]
    · rw [ite_eq_right (by omega), ite_eq_right h0, hx, ho]
  rw [capLayer_eq_fold, List.foldl_map]
  refine foldl_orElse_same (fun r hr => ?_) (fun _ => ?_)
  · obtain ⟨j, hj, hx, ho⟩ := L.route r hr
    by_cases hji : j = i
    · subst hji
      right
      unfold capG
      simp only
      rw [hx, ho, hcap r hr j hx ho]
    · left
      obtain ⟨h1, h2⟩ := h j hj hji
      unfold capG
      simp only
      rw [Patch.cell_far (by rw [islandGate_r, hx, ho]; omega), hcap r hr j hx ho,
        ite_eq_right (by rw [hx, ho]; omega)]
      rfl
  · obtain ⟨r, hr, hx, ho⟩ := L.route' i hi
    refine ⟨r, hr, ?_⟩
    unfold capG
    simp only
    rw [hx, ho, hcap r hr i hx ho]

/-- The island patch paints nothing three away from its island, nor two along its diagonal. -/
theorem islandP_none {dx dy : Int}
    (h : 2 < dx.natAbs ∨ 2 < dy.natAbs ∨ (dx = dy ∧ (dx = 2 ∨ dx = -2))) :
    islandP.cell dx dy = none := by
  rcases h with h | h | ⟨rfl, rfl | rfl⟩
  · exact Patch.cell_far (by rw [islandP_r]; exact Or.inl h)
  · exact Patch.cell_far (by rw [islandP_r]; exact Or.inr h)
  · decide
  · decide

/-- **One island paints**: near the island `a`, where every other island is away. -/
theorem isl_near {a : Int × Int} (ha : a ∈ (P.grid N).islands) {x y : Int}
    (h1 : ∀ i, i ≤ L.R → (L.rx i, L.rx i + (P.top - 21 * (i : Int))) ≠ a →
      2 < (x - L.rx i).natAbs ∨ 2 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs ∨
      (x - L.rx i = y - (L.rx i + (P.top - 21 * (i : Int))) ∧
        (x - L.rx i = 2 ∨ x - L.rx i = -2)))
    (h2 : ∀ fx ∈ P.file, ∀ i, i ≤ L.R → (fx, fx + (P.top - 21 * (i : Int))) ≠ a →
      2 < (x - fx).natAbs ∨ 2 < (y - (fx + (P.top - 21 * (i : Int)))).natAbs ∨
      (x - fx = y - (fx + (P.top - 21 * (i : Int))) ∧ (x - fx = 2 ∨ x - fx = -2)))
    (h3 : ∀ cl ∈ P.clocks, (cl.x, cl.x + P.ocdg) ≠ a →
      2 < (x - cl.x).natAbs ∨ 2 < (y - (cl.x + P.ocdg)).natAbs ∨
      (x - cl.x = y - (cl.x + P.ocdg) ∧ (x - cl.x = 2 ∨ x - cl.x = -2)))
    (h4 : ∀ b ∈ P.turnFile, (b, b + P.ocdg) ≠ a →
      2 < (x - b).natAbs ∨ 2 < (y - (b + P.ocdg)).natAbs ∨
      (x - b = y - (b + P.ocdg) ∧ (x - b = 2 ∨ x - b = -2))) :
    islandP.cellAny (P.grid N).islands x y = islandP.cell (x - a.1) (y - a.2) := by
  unfold Patch.cellAny
  refine foldl_orElse_one (g := fun q => islandP.cell (x - q.1) (y - q.2)) ha
    fun q hq hne => islandP_none ?_
  rcases L.mem_islands hq with ⟨i, hi, rfl⟩ | ⟨fx, hfx, i, hi, rfl⟩ | ⟨cl, hcl, rfl⟩ |
    ⟨b, hb, rfl⟩
  · exact h1 i hi hne
  · exact h2 fx hfx i hi hne
  · exact h3 cl hcl hne
  · exact h4 b hb hne

theorem route_isl {i : Nat} (hi : i ≤ L.R) :
    (L.rx i, L.rx i + (P.top - 21 * (i : Int))) ∈ (P.grid N).islands := by
  obtain ⟨r, hr, hx, ho⟩ := L.route' i hi
  simp only [Plan.grid, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl ⟨r, hr, by rw [hx, ho]⟩))

theorem cisl_isl {q : Int × Int} (hq : q ∈ P.cisl) : q ∈ (P.grid N).islands := by
  simp only [Plan.grid, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr hq))

theorem clock_isl {cl : Clock} (hcl : cl ∈ P.clocks) :
    (cl.x, cl.x + P.ocdg) ∈ (P.grid N).islands := by
  simp only [Plan.grid, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨cl, hcl, rfl⟩)

theorem turn_isl {a : Int} (ha : a ∈ P.turnFile) : (a, a + P.ocdg) ∈ (P.grid N).islands := by
  simp only [Plan.grid, List.mem_append, List.mem_map]
  exact Or.inr ⟨a, ha, rfl⟩

theorem strict_mem {cl : Clock} (hcl : cl ∈ P.clocks) {i : Nat} (hi : i ≤ L.R)
    (hlt : L.rx i < cl.x) : (cl.x, cl.x + (P.top - 21 * (i : Int))) ∈ (P.grid N).strict := by
  obtain ⟨r, hr, hx, ho⟩ := L.route' i hi
  simp only [Plan.grid, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨cl, hcl, r, ⟨hr, by omega⟩, by rw [ho]⟩

/-- **One crossing paints**: near the strict crossing `a`, where every other is away. -/
theorem strict_near {a : Int × Int} (ha : a ∈ (P.grid N).strict) {x y : Int}
    (h : ∀ cl ∈ P.clocks, ∀ i, i ≤ L.R → L.rx i < cl.x →
      (cl.x, cl.x + (P.top - 21 * (i : Int))) ≠ a →
      3 < (x - cl.x).natAbs ∨ 3 < (y - (cl.x + (P.top - 21 * (i : Int)))).natAbs) :
    strictP.cellAny (P.grid N).strict x y = strictP.cell (x - a.1) (y - a.2) := by
  refine Patch.cellAny_one ha fun q hq hne => ?_
  rw [strictP_r]
  obtain ⟨cl, hcl, i, hi, hlt, rfl⟩ := L.mem_strict hq
  exact h cl hcl i hi hlt hne

/-- No crossing paints three away from every crossing. -/
theorem strict_none' {x y : Int} (h : ∀ cl ∈ P.clocks, ∀ i, i ≤ L.R →
    3 < (x - cl.x).natAbs ∨ 3 < (y - (cl.x + (P.top - 21 * (i : Int)))).natAbs) :
    strictP.cellAny (P.grid N).strict x y = none := by
  refine Patch.cellAny_far fun q hq => ?_
  rw [strictP_r]
  obtain ⟨cl, hcl, i, hi, -, rfl⟩ := L.mem_strict hq
  exact h cl hcl i hi

end Lay

/-! ## Around a route's island -/

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

/-- Near route `i`'s island: the staircase left of its file on and under its diagonal. -/
theorem stair_route {i : Nat} (hi : i ≤ L.R) {dx dy : Int} (h1 : -5 ≤ dx) (h2 : dx ≤ 5)
    (h3 : -10 ≤ dy - dx) (h4 : dy - dx ≤ 20)
    (hy : P.bottom ≤ L.rx i + (P.top - 21 * (i : Int)) + dy)
    (hy' : L.rx i + (P.top - 21 * (i : Int)) + dy ≤ N - 2) :
    P.stairAt N (L.rx i + dx) (L.rx i + (P.top - 21 * (i : Int)) + dy) =
      decide (dx < 0 ∧ dx % 6 ≠ 0 ∧ dy - dx ≤ 0) := by
  have hm := L.rx_mod hi
  have hb := L.bot; have htop := L.top
  apply Bool.eq_iff_iff.mpr
  rw [L.stairAt_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨-, -, -, hf, j, hj, hx, ht, hs⟩
    have hf' := hf
    unfold isFile at hf'
    simp only [decide_eq_false_iff_not] at hf'
    rcases Nat.lt_trichotomy j i with h | rfl | h
    · have := L.sorted j i h hi; omega
    · omega
    · omega
  · rintro ⟨ha, hb', hc⟩
    exact ⟨hy, hy', by omega, isFile_false (by omega), i, hi, by omega, by omega,
      Or.inr (by omega)⟩

/-- No band on a clock's file. -/
theorem bandAt_clockfile {G : Grid} {cl : Clock} (hcl : cl ∈ P.clocks) (y : Int) :
    P.bandAt G cl.x y = none := by
  unfold Plan.bandAt
  rw [ite_eq_right (by
    rintro ⟨-, h⟩
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
    exact h cl hcl rfl)]

/-- No band left of the turns' files, under four over the highest diagonal. -/
theorem band_low {x y : Int} (hx : 7 ≤ x) (hxr : x + 6 < L.c1) (hy : y < x + P.top + 4) :
    P.bandAt (P.grid N) x y = none := by
  have hN := L.Ntop; have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hoc := L.ocdg; have htop := L.top; have hb := L.bot
  by_cases hf : x % 6 = 1
  · by_cases hc : ∃ cl ∈ P.clocks, cl.x = x
    · obtain ⟨cl, hcl, rfl⟩ := hc
      unfold Plan.bandAt
      rw [ite_eq_right (by
        rintro ⟨-, h⟩
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
        exact h cl hcl rfl)]
    · rw [bandAt_plain hf hx (by omega)
        (fun h => by have := L.file_mem h; omega)
        (fun h => by have := L.file_mem (L.turn_mem h); omega)
        (fun cl hcl h => hc ⟨cl, hcl, h⟩),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact bandAt_nonfile (isFile_false hf)

/-- **Around a route's island under the highest**, the half is `riPic`. -/
theorem ri_box {i : Nat} (hi : i ≤ L.R) (h0 : i ≠ 0) {dx dy : Int} (h1 : -5 ≤ dx)
    (h2 : dx ≤ 5) (h3 : -5 ≤ dy) (h4 : dy ≤ 9) :
    (mkHalf N P).cell (L.rx i + dx) (L.rx i + (P.top - 21 * (i : Int)) + dy) = riPic dx dy := by
  have hm := L.rx_mod hi
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  have h0' := L.sorted 0 i (Nat.pos_of_ne_zero h0) hi
  have hm0 := L.rx_mod (Nat.zero_le L.R)
  have hsh := L.shape.ocdg
  have hcap : (if L.rx i + dx = L.rx i ∧ L.rx i + (P.top - 21 * (i : Int)) + 1 ≤
        L.rx i + (P.top - 21 * (i : Int)) + dy ∧
        L.rx i + (P.top - 21 * (i : Int)) + dy ≤ min (L.capI i) (N - 2) then
        some (if L.rx i + (P.top - 21 * (i : Int)) + dy = L.capI i then 'B' else 'P')
      else none) =
      (if dx = 0 ∧ 1 ≤ dy ∧ dy ≤ 7 then some (if dy = 7 then 'B' else 'P') else none) := by
    unfold capI
    rw [ite_eq_right h0]
    by_cases hc : dx = 0 ∧ 1 ≤ dy ∧ dy ≤ 7
    · rw [ite_eq_left (by omega), ite_eq_left hc]
      by_cases hd : dy = 7
      · rw [ite_eq_left (by omega), ite_eq_left hd]
      · rw [ite_eq_right (by omega), ite_eq_right hd]
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
    L.altar_none (fun f hf => by have := L.file_mem hf; omega),
    L.band_low (by omega) (by omega) (by omega), L.caps_eq,
    L.capLayer_near hi (fun j hj hji => by
      rcases Nat.lt_or_gt_of_ne hji with h | h
      · have := L.sorted j i h hi; constructor <;> omega
      · have := L.sorted i j h hj; constructor <;> omega),
    L.stair_route hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    Grid.cell_mid (by omega) (by show _ < N - 2; omega),
    L.strict_none (fun cl hcl => by have := L.clock_route hcl hi; omega),
    L.isl_near (L.route_isl hi)
      (fun j hj hne => by
        rcases Nat.lt_trichotomy j i with h | rfl | h
        · have := L.sorted j i h hi; omega
        · exact absurd rfl hne
        · have := L.sorted i j h hj; omega)
      (fun f hf j _ _ => by have := L.file_mem hf; omega)
      (fun cl hcl _ => by have := L.clock_route hcl hi; omega)
      (fun b hb' _ => by have := L.file_mem (L.turn_mem hb'); omega),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    show L.rx i + dx - L.rx i = dx by omega,
    show L.rx i + (P.top - 21 * (i : Int)) + dy - (L.rx i + (P.top - 21 * (i : Int))) = dy by
      omega,
    show (L.rx i + dx - 1) % 6 = dx % 6 by omega,
    show L.rx i + (P.top - 21 * (i : Int)) + dy - (L.rx i + dx) =
      (P.top - 21 * (i : Int)) + (dy - dx) by omega,
    bg_mid_model hsh (by omega) (by omega) (by omega) (by omega) (by omega), hcap]
  unfold riPic capPic mbg
  simp only [decide_eq_true_eq]
  rfl

/-- **Around the highest route's island**, the half is `ritPic`. -/
theorem rit_box {dx dy : Int} (h1 : -5 ≤ dx) (h2 : dx ≤ 5) (h3 : -5 ≤ dy) (h4 : dy ≤ 5) :
    (mkHalf N P).cell (L.rx 0 + dx) (L.rx 0 + P.top + dy) = ritPic dx dy := by
  have hi : (0 : Nat) ≤ L.R := Nat.zero_le _
  have hm := L.rx_mod hi
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  have e : L.rx 0 + P.top + dy = L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy := by omega
  have hband : P.bandAt (P.grid N) (L.rx 0 + dx) (L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy) =
      if dx = 0 ∧ 4 ≤ dy then some 'P' else none := by
    by_cases hd : dx = 0
    · rw [hd, Int.add_zero, bandAt_plain hm.1 hm.2 (by omega)
        (fun h => by have := L.file_mem h; omega)
        (fun h => by have := L.file_mem (L.turn_mem h); omega)
        (fun cl hcl h => by have := L.clock_route hcl hi; omega)]
      by_cases h4' : 4 ≤ dy
      · rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, h4'⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [bandAt_nonfile (isFile_false (by omega)), ite_eq_right (by omega)]
  have hci : L.capI 0 = L.rx 0 + P.ocdg - 14 := by unfold capI; exact ite_eq_left rfl
  have hcap : (if L.rx 0 + dx = L.rx 0 ∧ L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + 1 ≤
        L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy ∧
        L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy ≤ min (L.capI 0) (N - 2) then
        some (if L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy = L.capI 0 then 'B' else 'P')
      else none) =
      (if dx = 0 ∧ 1 ≤ dy ∧ dy ≤ 1000 then some (if dy = 1000 then 'B' else 'P') else none) := by
    rw [hci]
    by_cases hc : dx = 0 ∧ 1 ≤ dy ∧ dy ≤ 1000
    · rw [ite_eq_left (by omega), ite_eq_left hc, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  rw [e, reg_cell L (by omega), kingAt_none (by omega) (by omega),
    L.altar_none (fun f hf => by have := L.file_mem hf; omega), hband, L.caps_eq,
    L.capLayer_near hi (fun j hj hji => by
      have := L.sorted 0 j (Nat.pos_of_ne_zero hji) hj; constructor <;> omega),
    L.stair_route hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    Grid.cell_mid (by omega) (by show _ < N - 2; omega),
    L.strict_none (fun cl hcl => by have := L.clock_route hcl hi; omega),
    L.isl_near (L.route_isl hi)
      (fun j hj hne => by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · exact absurd rfl hne
        · have := L.sorted 0 j h hj; omega)
      (fun f hf j _ _ => by have := L.file_mem hf; omega)
      (fun cl hcl _ => by have := L.clock_route hcl hi; omega)
      (fun b hb' _ => by have := L.file_mem (L.turn_mem hb'); omega),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    show L.rx 0 + dx - L.rx 0 = dx by omega,
    show L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy -
      (L.rx 0 + (P.top - 21 * ((0 : Nat) : Int))) = dy by omega,
    show (L.rx 0 + dx - 1) % 6 = dx % 6 by omega,
    show L.rx 0 + (P.top - 21 * ((0 : Nat) : Int)) + dy - (L.rx 0 + dx) =
      P.bottom + 12 + 21 * (L.R : Int) + (dy - dx) by omega,
    bg_top_model (by omega) (by omega) (by omega) (by omega), hcap]
  unfold ritPic capPic mbg
  simp only [decide_eq_true_eq]
  rw [show (21 : Int) + (dy - dx) = dy - dx + 21 by omega]
  rfl

/-- **Around a clause island**, the half is `ciPic`, with `w0 = 21` on the highest route's
    diagonal. -/
theorem ci_box {fx : Int} {i : Nat} (hfx : fx ∈ P.file) (hi : i ≤ L.R)
    (hq : (fx, fx + (P.top - 21 * (i : Int))) ∈ P.cisl) {dx dy : Int} (h1 : -4 ≤ dx)
    (h2 : dx ≤ 4) (h3 : -4 ≤ dy) (h4 : dy ≤ 4) :
    (mkHalf N P).cell (fx + dx) (fx + (P.top - 21 * (i : Int)) + dy) =
      ciPic (if i = 0 then 21 else 0) dx dy := by
  have hf := L.file_mem hfx
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hsh := L.shape.ocdg
  have hband : P.bandAt (P.grid N) (fx + dx) (fx + (P.top - 21 * (i : Int)) + dy) = none := by
    by_cases hd : dx = 0
    · rw [hd, Int.add_zero, L.bandAt_clause hfx, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · exact bandAt_nonfile (isFile_false (by omega))
  have hcell : (mkHalf N P).cell (fx + dx) (fx + (P.top - 21 * (i : Int)) + dy) =
      (islandP.cell dx dy).getD
        (bgRegion (P.bottom + 12) P.ocdg L.R (dx % 6) ((P.top - 21 * (i : Int)) + (dy - dx))) := by
    rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
      L.altar_none (fun f hf' => by have := L.file_mem hf'; omega), hband, L.caps_eq,
      L.capLayer_none' (fun j hj => by have := hrR j hj; constructor <;> omega),
      L.stairAt_false (fun j hj h _ _ => by have := hrR j hj; omega),
      Grid.cell_mid (by omega) (by show _ < N - 2; omega),
      L.strict_none (fun cl hcl => by have := L.c1clock cl hcl; omega),
      L.isl_near (cisl_isl hq)
        (fun j hj _ => by have := hrR j hj; omega)
        (fun f hf' j hj hne => by
          have := L.file_mem hf'
          by_cases hff : f = fx
          · subst hff
            have : j ≠ i := fun h => hne (by rw [h])
            omega
          · omega)
        (fun cl hcl _ => by have := L.c1clock cl hcl; omega)
        (fun b hb' _ => by have := L.file_mem (L.turn_mem hb'); omega),
      L.base_bg (by omega) (by omega) (by omega) (by omega),
      show fx + dx - fx = dx by omega,
      show fx + (P.top - 21 * (i : Int)) + dy - (fx + (P.top - 21 * (i : Int))) = dy by omega,
      show (fx + dx - 1) % 6 = dx % 6 by omega,
      show fx + (P.top - 21 * (i : Int)) + dy - (fx + dx) =
        (P.top - 21 * (i : Int)) + (dy - dx) by omega]
    rfl
  rw [hcell]
  unfold ciPic mbg
  by_cases h0 : i = 0
  · rw [ite_eq_left h0,
      show P.top - 21 * (i : Int) + (dy - dx) = P.bottom + 12 + 21 * (L.R : Int) + (dy - dx) by
        omega,
      bg_top_model (by omega) (by omega) (by omega) (by omega),
      show (21 : Int) + dy - dx = 21 + (dy - dx) by omega]
  · rw [ite_eq_right h0, bg_mid_model hsh (by omega) (by omega) (by omega) (by omega) (by omega),
      show (0 : Int) + dy - dx = dy - dx by omega]

/-- **Around a strict crossing** of a clock's file with route `i`'s diagonal, the half is
    `scPic`. -/
theorem sc_box {cl : Clock} (hcl : cl ∈ P.clocks) {i : Nat} (hi : i ≤ L.R)
    (hlt : L.rx i < cl.x) {dx dy : Int} (h1 : -5 ≤ dx) (h2 : dx ≤ 5) (h3 : -5 ≤ dy)
    (h4 : dy ≤ 5) :
    (mkHalf N P).cell (cl.x + dx) (cl.x + (P.top - 21 * (i : Int)) + dy) =
      scPic (if i = 0 then 21 else 0) dx dy := by
  have hcm := L.clock_mod hcl; have hcr := L.clock_route hcl hi; have hcc := L.c1clock cl hcl
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hsh := L.shape.ocdg
  have hband : P.bandAt (P.grid N) (cl.x + dx) (cl.x + (P.top - 21 * (i : Int)) + dy) =
      none := by
    by_cases hd : dx = 0
    · rw [hd, Int.add_zero]; exact bandAt_clockfile hcl _
    · exact bandAt_nonfile (isFile_false (by omega))
  have hcell : (mkHalf N P).cell (cl.x + dx) (cl.x + (P.top - 21 * (i : Int)) + dy) =
      (strictP.cell dx dy).getD
        (bgRegion (P.bottom + 12) P.ocdg L.R (dx % 6) ((P.top - 21 * (i : Int)) + (dy - dx))) := by
    rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
      L.altar_none (fun f hf' => by have := L.file_mem hf'; omega), hband, L.caps_eq,
      L.capLayer_none' (fun j hj => by
        have := L.clock_route hcl hj; constructor <;> omega),
      L.stairAt_false (fun j hj h5 h6 _ => by
        rcases Nat.lt_or_ge i j with h | h
        · omega
        · have := L.rx_mono h hi; omega),
      Grid.cell_mid (by omega) (by show _ < N - 2; omega),
      L.strict_near (L.strict_mem hcl hi hlt) (fun cl' hcl' j hj _ hne => by
        have := L.clock_clock hcl hcl'
        by_cases hxx : cl'.x = cl.x
        · have : j ≠ i := fun h => hne (by rw [hxx, h])
          omega
        · omega),
      L.isl_none
        (fun j hj => by have := L.clock_route hcl hj; omega)
        (fun f hf' j _ => by have := L.file_mem hf'; omega)
        (fun cl' hcl' => by have := L.clock_clock hcl hcl'; omega)
        (fun b hb' => by have := L.file_mem (L.turn_mem hb'); omega),
      L.base_bg (by omega) (by omega) (by omega) (by omega),
      show cl.x + dx - cl.x = dx by omega,
      show cl.x + (P.top - 21 * (i : Int)) + dy - (cl.x + (P.top - 21 * (i : Int))) = dy by
        omega,
      show (cl.x + dx - 1) % 6 = dx % 6 by omega,
      show cl.x + (P.top - 21 * (i : Int)) + dy - (cl.x + dx) =
        (P.top - 21 * (i : Int)) + (dy - dx) by omega, orElse_none' (strictP.cell dx dy)]
    rfl
  rw [hcell]
  unfold scPic mbg
  by_cases h0 : i = 0
  · rw [ite_eq_left h0,
      show P.top - 21 * (i : Int) + (dy - dx) = P.bottom + 12 + 21 * (L.R : Int) + (dy - dx) by
        omega,
      bg_top_model (by omega) (by omega) (by omega) (by omega),
      show (21 : Int) + dy - dx = 21 + (dy - dx) by omega]
  · rw [ite_eq_right h0, bg_mid_model hsh (by omega) (by omega) (by omega) (by omega) (by omega),
      show (0 : Int) + dy - dx = dy - dx by omega]

include L in
/-- **Around a clock's island on the coup de grace's diagonal**, the half is `kiPic`. -/
theorem kic_box {cl : Clock} (hcl : cl ∈ P.clocks) {dx dy : Int} (h1 : -4 ≤ dx) (h2 : dx ≤ 4)
    (h3 : -4 ≤ dy) (h4 : dy ≤ 4) :
    (mkHalf N P).cell (cl.x + dx) (cl.x + P.ocdg + dy) = kiPic dx dy := by
  have hcm := L.clock_mod hcl; have hcc := L.c1clock cl hcl
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hsh := L.shape.ocdg
  have hband : P.bandAt (P.grid N) (cl.x + dx) (cl.x + P.ocdg + dy) = none := by
    by_cases hd : dx = 0
    · rw [hd, Int.add_zero]; exact bandAt_clockfile hcl _
    · exact bandAt_nonfile (isFile_false (by omega))
  rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
    L.altar_none (fun f hf' => by have := L.file_mem hf'; omega), hband, L.caps_eq,
    L.capLayer_none' (fun j hj => by have := L.clock_route hcl hj; constructor <;> omega),
    L.stairAt_false (fun j hj _ h6 _ => by omega),
    Grid.cell_mid (by omega) (by show _ < N - 2; omega),
    L.strict_none' (fun cl' hcl' j hj => by have := L.clock_clock hcl hcl'; omega),
    L.isl_near (clock_isl hcl)
      (fun j hj _ => by have := L.clock_route hcl hj; omega)
      (fun f hf' j _ _ => by have := L.file_mem hf'; omega)
      (fun cl' hcl' hne => by
        have := L.clock_clock hcl hcl'
        have : cl'.x ≠ cl.x := fun h => hne (by rw [h])
        omega)
      (fun b hb' _ => by have := L.file_mem (L.turn_mem hb'); omega),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    show cl.x + dx - cl.x = dx by omega,
    show cl.x + P.ocdg + dy - (cl.x + P.ocdg) = dy by omega,
    show (cl.x + dx - 1) % 6 = dx % 6 by omega,
    show cl.x + P.ocdg + dy - (cl.x + dx) = P.ocdg + (dy - dx) by omega,
    bgRegion_cdg hsh (by omega),
    show P.ocdg + (dy - dx) - P.ocdg + 73 = 73 + dy - dx by omega]
  rfl

include L in
/-- **Around a turn's island on the coup de grace's diagonal**, but the last turn's (by the
    king), the half is `kiPic`. -/
theorem kit_box {a : Int} (ha : a ∈ P.turnFile) (hk : a ≠ P.kx - 4) {dx dy : Int}
    (h1 : -4 ≤ dx) (h2 : dx ≤ 4) (h3 : -4 ≤ dy) (h4 : dy ≤ 4) :
    (mkHalf N P).cell (a + dx) (a + P.ocdg + dy) = kiPic dx dy := by
  have hf := L.file_mem (L.turn_mem ha)
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hsh := L.shape.ocdg
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hband : P.bandAt (P.grid N) (a + dx) (a + P.ocdg + dy) = none := by
    by_cases hd : dx = 0
    · rw [hd, Int.add_zero, L.bandAt_turn ha, ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact bandAt_nonfile (isFile_false (by omega))
  rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
    L.altar_none (fun f hf' => by have := L.file_mem hf'; omega), hband, L.caps_eq,
    L.capLayer_none' (fun j hj => by have := hrR j hj; constructor <;> omega),
    L.stairAt_false (fun j hj _ h6 _ => by omega),
    Grid.cell_mid (by omega) (by show _ < N - 2; omega),
    L.strict_none' (fun cl hcl j hj => by have := L.c1clock cl hcl; omega),
    L.isl_near (turn_isl ha)
      (fun j hj _ => by have := hrR j hj; omega)
      (fun f hf' j _ _ => by have := L.file_mem hf'; omega)
      (fun cl hcl _ => by have := L.c1clock cl hcl; have := L.clock_mod hcl; omega)
      (fun b hb' hne => by
        have := L.file_mem (L.turn_mem hb')
        have : b ≠ a := fun h => hne (by rw [h])
        omega),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    show a + dx - a = dx by omega,
    show a + P.ocdg + dy - (a + P.ocdg) = dy by omega,
    show (a + dx - 1) % 6 = dx % 6 by omega,
    show a + P.ocdg + dy - (a + dx) = P.ocdg + (dy - dx) by omega,
    bgRegion_cdg hsh (by omega),
    show P.ocdg + (dy - dx) - P.ocdg + 73 = 73 + dy - dx by omega]
  rfl

end Lay

end LatticeChess.Instance

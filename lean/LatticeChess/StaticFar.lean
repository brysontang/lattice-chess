/-
  Lattice Chess N×N — The static lemma far from the region's anchors
  ===================================================================
  Away from White's king, the altars, the routes' islands and caps, the other islands and the
  strict crossings, a half's square is the band over the staircase over the region with its top
  edge's fixes (`Lay.far_cell`), and the region is the model region (`bgRegion 0 73 1`, the
  reference pictures' background) shifted along `y - x` (`bg_shift`). This file proves both, and
  what the region shows at the board's edges: column 0 (`base_col0`), the columns right of the
  last file (`base_right`), and the band on the inner files, on file 1 and on the last file.
-/
import LatticeChess.StaticTop

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- **The region is the model region shifted**, around any row of `y - x`: the background, the
    diagonals, the band and its bishop, and the coup de grace's diagonal, four rows each way,
    with the shifted row from 27 under the model's lower diagonal to 5 over its coup de grace's. -/
theorem bg_shift {lo ocdg : Int} {R : Nat} (hocdg : ocdg = lo + 21 * R + 52) (c : Int) :
    ∃ s : Int, -27 ≤ c - s ∧ c - s ≤ 78 ∧ ∀ t, c - 4 ≤ t → t ≤ c + 4 →
      (∀ u, 0 ≤ u → u < 6 → bgRegion lo ocdg R u t = bgRegion 0 73 1 u (t - s)) ∧
      ((t = ocdg ∨ (lo ≤ t ∧ t ≤ lo + 21 * R ∧ (t - lo) % 21 = 0)) ↔
        (t - s = 0 ∨ t - s = 21 ∨ t - s = 73)) ∧
      ((lo + 21 * R + 4 ≤ t ∧ t ≤ ocdg - 15) ↔ (25 ≤ t - s ∧ t - s ≤ 58)) ∧
      (t = ocdg - 14 ↔ t - s = 59) ∧ (t = ocdg ↔ t - s = 73) := by
  rcases (show ocdg + 4 < c ∨ (lo + 21 * (R : Int) - 16 ≤ c ∧ c ≤ ocdg + 4) ∨
      (lo - 10 ≤ c ∧ c < lo + 21 * (R : Int) - 16) ∨ (lo - 27 ≤ c ∧ c < lo - 10) ∨
      c < lo - 27 by omega) with h | h | h | h | h
  · refine ⟨c - 78, by omega, by omega, fun t h1 h2 =>
      ⟨fun u hu hu' => ?_, by omega, by omega, by omega, by omega⟩⟩
    unfold bgRegion
    repeat' split
    all_goals first | rfl | omega
  · refine ⟨lo + 21 * R - 21, by omega, by omega, fun t h1 h2 =>
      ⟨fun u hu hu' => ?_, by omega, by omega, by omega, by omega⟩⟩
    have := bg_upper_model (d := t - (lo + 21 * R)) hocdg ⟨hu, hu'⟩ (by omega)
    rw [show lo + 21 * (R : Int) + (t - (lo + 21 * R)) = t by omega,
      show 21 + (t - (lo + 21 * (R : Int))) = t - (lo + 21 * R - 21) by omega] at this
    exact this
  · refine ⟨lo + 21 * ((c - lo + 10) / 21), by omega, by omega, fun t h1 h2 =>
      ⟨fun u hu hu' => ?_, by omega, by omega, by omega, by omega⟩⟩
    have := bg_mid_model (o := lo + 21 * ((c - lo + 10) / 21))
      (d := t - (lo + 21 * ((c - lo + 10) / 21))) (u := u)
      (by omega : lo + 21 * R + 52 ≤ ocdg) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show lo + 21 * ((c - lo + 10) / 21) + (t - (lo + 21 * ((c - lo + 10) / 21))) = t by
      omega] at this
  · refine ⟨lo, by omega, by omega, fun t h1 h2 =>
      ⟨fun u hu hu' => ?_, by omega, by omega, by omega, by omega⟩⟩
    unfold bgRegion
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  · refine ⟨c + 27, by omega, by omega, fun t h1 h2 =>
      ⟨fun u hu hu' => ?_, by omega, by omega, by omega, by omega⟩⟩
    unfold bgRegion
    repeat' split
    all_goals first | rfl | omega | (rw [seamPat_P (by omega), seamPat_P (by omega)])

/-- Three squares or more from White's king, its corner and its diagonal, and off the region's
    top left corner: nothing of the king's. -/
theorem kingAt_none' {P : Plan} {N x y : Int} (hN : N ≤ P.kx + P.ocdg + 4)
    (h1 : 3 < (x - P.kx).natAbs ∨ 3 < (y - (P.kx + P.ocdg)).natAbs)
    (h3 : x ≠ 0 ∨ y ≠ N - 1) : P.kingAt N x y = none := by
  unfold Plan.kingAt
  rw [Patch.cell_far (by rw [cdgCorner_r]; omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

/-- The region off its corners' kings. -/
theorem Grid.cell_eq' {G : Grid} {fx : List (Int × Int × Char)} {x y : Int} (h0 : 0 < y)
    (hx : x ≠ 0 ∨ y ≠ G.N - 1) :
    G.cell fx x y = (strictP.cellAny G.strict x y <|> (islandP.cellAny G.islands x y <|>
      (if G.N - 2 ≤ y then lastWrite fx x y else none))).getD (G.base x y) := by
  unfold Grid.cell
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The seam at the board's left edge: ten rows under the diagonal. -/
theorem seamRow_col0 {G : Grid} (hN : 4 ≤ G.N) (o : Int) : G.seamRow 0 0 o = o - 10 := by
  unfold Grid.seamRow Grid.strip Grid.nf
  dsimp only
  simp only [isFile, decide_eq_true_eq, ↓reduceIte]
  have h0 : min ((G.N + 2) / 6) (max 0 ((0 + 4) / 6)) = 0 := by omega
  simp only [h0, ↓reduceIte]
  repeat' split
  all_goals omega

/-- Right of the last file the seam under the lowest diagonal lies over the board. -/
theorem seamRow_right {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R)
    (hN : 8 ≤ G.N) {x : Int} (hx : 6 * ((G.N + 2) / 6 - 1) + 1 < x) (hx' : x ≤ G.N - 1)
    (hlo : 30 ≤ lo) :
    G.N + 2 ≤ G.seamRow x (1 + (R - 0)) (lo + 21 * (0 : Nat)) := by
  have hb := below_cdg (ocdg := ocdg) (lo := lo) (hm := (Nat.zero_le R))
  rw [← hG.diags] at hb
  have hbelow : (if 1 + (R - 0) = 0 then lo + 21 * ((0 : Nat) : Int) - 21
      else G.diags.getD (1 + (R - 0) + 1) (G.diags.getLastD 0 - 21)) = lo - 21 := by
    rw [ite_eq_right (by omega), hb]; simp
  unfold Grid.seamRow Grid.strip Grid.nf
  dsimp only
  rw [hbelow]
  have hs : min ((G.N + 2) / 6) (max 0 ((x + 4) / 6)) = (G.N + 2) / 6 := by omega
  simp only [isFile, decide_eq_true_eq, hs]
  repeat' split
  all_goals omega

/-- **Right of the last file**, White's wall. -/
theorem at0_right {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) (hN : 8 ≤ G.N)
    {x y : Int} (hx : 6 * ((G.N + 2) / 6 - 1) + 1 < x) (hx' : x ≤ G.N - 1) (hy : y ≤ G.N - 1)
    (hlo : 30 ≤ lo) (hyb : G.yb + 13 ≤ lo) (hNlo : lo ≤ G.N) : G.at0 x y = 'P' := by
  have hoc := hG.ocdg
  have hsr := seamRow_right hG hN hx hx' hlo
  unfold Grid.at0
  rw [hG.diags]
  have hc : ¬ ((ocdg :: progr lo (R + 1)).contains (y - x) = true ∧ G.yb + 3 ≤ y) := by
    rintro ⟨h, -⟩
    rw [List.contains_iff_mem, List.mem_cons, mem_progr] at h
    rcases h with h | ⟨m, -, h⟩ <;> omega
  rw [ite_eq_right hc, List.headD_cons, ite_eq_right (by omega),
    stripOf_cdg (m := 0) (Nat.zero_le R) (by omega) (Or.inl rfl)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Right of the last file the seam under any high diagonal lies over the board. -/
theorem seamRow_right0 {G : Grid} (hN : 8 ≤ G.N) {x o : Int}
    (hx : 6 * ((G.N + 2) / 6 - 1) + 1 < x) (hx' : x ≤ G.N - 1) (ho : 30 ≤ o) :
    G.N + 2 ≤ G.seamRow x 0 o := by
  unfold Grid.seamRow Grid.strip Grid.nf
  dsimp only
  have hs : min ((G.N + 2) / 6) (max 0 ((x + 4) / 6)) = (G.N + 2) / 6 := by omega
  simp only [isFile, decide_eq_true_eq, hs, ↓reduceIte]
  repeat' split
  all_goals omega

theorem alBs_diag : ∀ q ∈ alBs, q.2 = -q.1 - 1 ∧ -5 ≤ q.1 ∧ q.1 ≤ -1 := by decide

/-- Where an altar paints nothing: off its patch, off its exit and the bishops under it (the
    squares themselves), and off its turn with the pawn under it. -/
theorem altG_none' {P : Plan} {x y f : Int}
    (h1 : f + 3 < x ∨ x < f - 6 ∨ f + P.dA + 4 < y ∨ y < f + P.dA - 4)
    (h2 : ¬ (1 ≤ f - x ∧ f - x ≤ 6 ∧
      (y - (f + P.dA) = f - x ∨ y - (f + P.dA) = f - x - 1)))
    (h3 : f - 3 < x ∨ x < f - 8 ∨ y < f + P.dA + 3 ∨ f + P.dA + 13 < y) :
    altG P x y (f, alBs.map fun q => (f + q.1, f + P.dA + q.2)) = none := by
  have hb : (alBs.map fun q => (f + q.1, f + P.dA + q.2)).contains (x, y) = false := by
    cases hc : (alBs.map fun q => (f + q.1, f + P.dA + q.2)).contains (x, y)
    · rfl
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      have := alBs_diag q hq
      simp only [Prod.ext_iff] at he
      omega
  unfold altG
  simp only
  rw [Patch.cell_box turnP_box (by omega), ite_eq_right (by omega),
    Patch.cell_box (altarK_box P) (by omega), hb, ite_eq_right Bool.false_ne_true,
    ite_eq_right (show ¬(1 ≤ f - x ∧ f - x ≤ 6 ∧ y - (f + P.dA) = f - x) by omega)]
  rfl

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- Where no altar paints: off each one's patch, exit and turn (`altG_none'`). -/
theorem altar_none' {x y : Int}
    (h : ∀ f ∈ P.file, (f + 3 < x ∨ x < f - 6 ∨ f + P.dA + 4 < y ∨ y < f + P.dA - 4) ∧
      ¬ (1 ≤ f - x ∧ f - x ≤ 6 ∧ (y - (f + P.dA) = f - x ∨ y - (f + P.dA) = f - x - 1)) ∧
      (f - 3 < x ∨ x < f - 8 ∨ y < f + P.dA + 3 ∨ f + P.dA + 13 < y)) :
    P.altarLayer (mkHalf N P).bs x y = none := by
  rw [L.bs_eq, altarLayer_eq_fold]
  refine foldl_id fun fb hfb acc => ?_
  have hz := zip_map_self (fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2)) P.file []
  rw [List.append_nil] at hz
  rw [hz, List.mem_map] at hfb
  obtain ⟨f, hf, rfl⟩ := hfb
  obtain ⟨h1, h2, h3⟩ := h f hf
  rw [altG_none' h1 h2 h3]
  rfl

include L in
/-- No island's patch reaches a square three away from every island. -/
theorem isl_none' {x y : Int}
    (h1 : ∀ i, i ≤ L.R → 2 < (x - L.rx i).natAbs ∨
      2 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs)
    (h2 : ∀ q ∈ P.cisl, 2 < (x - q.1).natAbs ∨ 2 < (y - q.2).natAbs)
    (h3 : ∀ cl ∈ P.clocks, 2 < (x - cl.x).natAbs ∨ 2 < (y - (cl.x + P.ocdg)).natAbs)
    (h4 : ∀ a ∈ P.turnFile, 2 < (x - a).natAbs ∨ 2 < (y - (a + P.ocdg)).natAbs) :
    islandP.cellAny (P.grid N).islands x y = none := by
  refine Patch.cellAny_far fun q hq => ?_
  rw [islandP_r]
  simp only [Plan.grid, List.mem_append, List.mem_map] at hq
  rcases hq with ((⟨r, hr, rfl⟩ | hq) | ⟨cl, hcl, rfl⟩) | ⟨a, ha, rfl⟩
  · obtain ⟨i, hi, hx, ho⟩ := L.route r hr
    simp only
    rw [hx, ho]
    exact h1 i hi
  · exact h2 q hq
  · exact h3 cl hcl
  · exact h4 a ha

/-- No strict crossing's patch reaches a square four away from every crossing. -/
theorem strict_none'' {x y : Int} (h : ∀ cl ∈ P.clocks, ∀ i, i ≤ L.R → L.rx i < cl.x →
    3 < (x - cl.x).natAbs ∨ 3 < (y - (cl.x + (P.top - 21 * (i : Int)))).natAbs) :
    strictP.cellAny (P.grid N).strict x y = none := by
  refine Patch.cellAny_far fun q hq => ?_
  rw [strictP_r]
  obtain ⟨cl, hcl, i, hi, hlt, rfl⟩ := L.mem_strict hq
  exact h cl hcl i hi hlt

include L in
/-- **The caps under the band**: away from the routes' islands and gates, a cap paints only on
    the highest route's file four or more over its island, where the band paints the same. -/
theorem bandcap {x y : Int}
    (h : ∀ i, i ≤ L.R → (3 < (x - L.rx i).natAbs ∨
      3 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs) ∧
      (x = L.rx i → y ≤ L.rx i + (P.top - 21 * (i : Int)) ∨ L.capI i < y ∨
        (i = 0 ∧ L.rx i + (P.top - 21 * (i : Int)) + 4 ≤ y))) :
    (P.bandAt (P.grid N) x y <|> capLayer (mkHalf N P).caps N x y) =
      P.bandAt (P.grid N) x y := by
  rw [L.caps_eq]
  have hc0 : L.capI 0 = L.rx 0 + P.ocdg - 14 := rfl
  by_cases hc : x = L.rx 0 ∧ L.rx 0 + P.top + 4 ≤ y ∧ y ≤ L.capI 0
  · obtain ⟨hx, h1, h2⟩ := hc
    subst hx
    have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
    have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
    have hR0 := L.rx_mod (Nat.zero_le L.R)
    have hrR := L.rx_mono (Nat.zero_le L.R) (Nat.le_refl _)
    obtain ⟨ch, hch⟩ : ∃ ch, P.bandAt (P.grid N) (L.rx 0) y = some ch := by
      rw [bandAt_plain hR0.1 hR0.2 (by omega)
        (fun hf => by have := L.file_mem hf; omega)
        (fun ht => by have := L.file_mem (L.turn_mem ht); omega)
        (fun cl hcl he => by
          have := L.clock_route hcl (Nat.zero_le L.R); omega)]
      split
      · exact ⟨_, rfl⟩
      · rw [ite_eq_left ⟨by omega, by omega⟩]
        exact ⟨_, rfl⟩
    rw [hch]
    rfl
  · rw [L.capLayer_none' (fun i hi => ⟨(h i hi).1, fun hx => by
        rcases (h i hi).2 hx with h' | h' | ⟨h0, h'⟩
        · exact Or.inl h'
        · exact Or.inr h'
        · subst h0
          right
          have : ¬ (y ≤ L.capI 0) := fun hy' => hc ⟨hx, by omega, hy'⟩
          omega⟩),
      orElse_none']

/-- **A square far from every anchor**: three or more from White's king, off the altars, three
    or more from each route's island and gate and off its file between the island and the cap
    (but the highest's file four or more over its island), and from the other islands, and four
    or more from the strict crossings. -/
structure Far (x y : Int) : Prop where
  king : 3 < (x - P.kx).natAbs ∨ 3 < (y - (P.kx + P.ocdg)).natAbs
  altar : ∀ f ∈ P.file, (f + 3 < x ∨ x < f - 6 ∨ f + P.dA + 4 < y ∨ y < f + P.dA - 4) ∧
      ¬ (1 ≤ f - x ∧ f - x ≤ 6 ∧ (y - (f + P.dA) = f - x ∨ y - (f + P.dA) = f - x - 1)) ∧
      (f - 3 < x ∨ x < f - 8 ∨ y < f + P.dA + 3 ∨ f + P.dA + 13 < y)
  cap : ∀ i, i ≤ L.R → (3 < (x - L.rx i).natAbs ∨
      3 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs) ∧
      (x = L.rx i → y ≤ L.rx i + (P.top - 21 * (i : Int)) ∨ L.capI i < y ∨
        (i = 0 ∧ L.rx i + (P.top - 21 * (i : Int)) + 4 ≤ y))
  isl2 : ∀ q ∈ P.cisl, 2 < (x - q.1).natAbs ∨ 2 < (y - q.2).natAbs
  isl3 : ∀ cl ∈ P.clocks, 2 < (x - cl.x).natAbs ∨ 2 < (y - (cl.x + P.ocdg)).natAbs
  isl4 : ∀ a ∈ P.turnFile, 2 < (x - a).natAbs ∨ 2 < (y - (a + P.ocdg)).natAbs
  strict : ∀ cl ∈ P.clocks, ∀ i, i ≤ L.R → L.rx i < cl.x →
      3 < (x - cl.x).natAbs ∨ 3 < (y - (cl.x + (P.top - 21 * (i : Int)))).natAbs

include L in
/-- **Far from every anchor**, the half is the band over the staircase over the region with its
    top edge's fixes. -/
theorem far_cell {x y : Int} (hF : L.Far x y) (hy : P.bottom + 1 ≤ y)
    (hc : x ≠ 0 ∨ y ≠ N - 1) :
    (mkHalf N P).cell x y = (P.bandAt (P.grid N) x y).getD (if P.stairAt N x y then 'P' else
      ((if N - 2 ≤ y then lastWrite (P.grid N).fixes x y else none).getD
        ((P.grid N).base x y))) := by
  have hN := L.Ntop
  have hb := L.bot
  rw [reg_cell L (by omega), kingAt_none' (by omega) hF.king hc, L.altar_none' hF.altar,
    L.bandcap hF.cap, Grid.cell_eq' (by omega) hc, L.strict_none'' hF.strict,
    L.isl_none' (fun i hi => by have := (hF.cap i hi).1; omega) hF.isl2 hF.isl3 hF.isl4]
  rfl

include L in
/-- Under the top edge. -/
theorem plain_cell {x y : Int} (hF : L.Far x y) (hy : P.bottom + 1 ≤ y) (hy' : y ≤ N - 3) :
    (mkHalf N P).cell x y = (P.bandAt (P.grid N) x y).getD
      (if P.stairAt N x y then 'P' else (P.grid N).base x y) := by
  rw [L.far_cell hF hy (Or.inr (by omega)), ite_eq_right (show ¬ (N - 2 ≤ y) by omega)]
  rfl

include L in
theorem base_bg' {x y : Int} (hx : 1 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1)
    (hy : P.bottom ≤ y) (hy' : y ≤ N - 2) :
    (P.grid N).base x y = bgRegion (P.bottom + 12) P.ocdg L.R ((x - 1) % 6) (y - x) :=
  Grid.base_eq L.shape hx hx' hy hy'

include L in
/-- **The board's left edge over the highest route's diagonal**: White's wall, but the coup de
    grace's diagonal and Black's pawns on every other square under it, down to its seam, two
    rows higher than the strip's pattern. -/
theorem base_col0 {y : Int} (hy : P.top < y) (hy' : y ≤ N - 2) :
    (P.grid N).base 0 y = if y = P.ocdg then '.' else if P.ocdg < y then 'P'
      else if P.ocdg - 9 ≤ y ∧ (P.ocdg - y) % 2 = 1 then 'p' else 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hyb := L.shape.yb
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  have hsr := seamRow_col0 (G := P.grid N) (by omega) P.ocdg
  unfold Grid.base
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (show ¬ isFile (P.grid N).N 0 = true by unfold isFile; simp)]
  unfold Grid.at0
  rw [L.shape.diags]
  have hmem : (P.ocdg :: progr (P.bottom + 12) (L.R + 1)).contains (y - 0) = true ↔
      y = P.ocdg := by
    rw [List.contains_iff_mem, List.mem_cons, mem_progr]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · omega
      · omega
    · intro h; exact Or.inl (by omega)
  by_cases h0 : y = P.ocdg
  · rw [ite_eq_left ⟨hmem.mpr h0, by omega⟩, ite_eq_left h0]
  rw [ite_eq_right (fun h => h0 (hmem.mp h.1)), ite_eq_right h0, List.headD_cons]
  by_cases h1 : P.ocdg < y
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  rw [ite_eq_right (by omega), ite_eq_right h1]
  have hs : stripOf (P.ocdg :: progr (P.bottom + 12) (L.R + 1)) (y - 0) 0 =
      some (0, P.ocdg) := by
    simp only [progr]; rw [stripOf, ite_eq_left (by omega)]
  rw [hs]
  dsimp only
  rw [hsr, ite_eq_right (by omega)]
  by_cases h2 : P.ocdg - 10 < y
  · rw [ite_eq_left h2]
    by_cases h3 : (P.ocdg - y) % 2 = 1
    · rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, h3⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [ite_eq_right h2, ite_eq_right (show ¬ (P.ocdg - 9 ≤ y ∧ (P.ocdg - y) % 2 = 1) by omega)]
  by_cases h4 : y = P.ocdg - 10
  · rw [ite_eq_left h4, ite_eq_right (by omega)]
  rw [ite_eq_right h4]
  by_cases h5 : y = P.ocdg - 10 - 1
  · rw [ite_eq_left h5, ite_eq_right (by omega)]
  rw [ite_eq_right h5]

include L in
/-- **Right of the last file**, White's wall. -/
theorem base_right {x y : Int} (hx : 6 * ((N + 2) / 6 - 1) + 1 < x) (hx' : x ≤ N - 1)
    (hy : P.bottom ≤ y) (hy' : y ≤ N - 1) : (P.grid N).base x y = 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hyb := L.shape.yb
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  unfold Grid.base
  rw [ite_eq_right (by omega)]
  by_cases h1 : y = (P.grid N).N - 1
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right (show ¬ isFile (P.grid N).N x = true by
    unfold isFile; simp only [decide_eq_true_eq]; omega)]
  exact at0_right L.shape (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- **An inner file's band** under the top edge: White's wall from four over the highest
    route's diagonal up to 15 under the coup de grace's, and a bishop over it. -/
theorem bandAt_plain' {x y : Int} (hf : x % 6 = 1) (hx : 7 ≤ x)
    (hx' : x + 1 ≤ 6 * ((N + 2) / 6 - 1) + 1)
    (hnf : x ∉ P.file) (hnt : x ∉ P.turnFile) (hcl : ∀ cl ∈ P.clocks, cl.x ≠ x)
    (hy : y ≤ N - 2) :
    P.bandAt (P.grid N) x y =
      if P.top + 4 ≤ y - x ∧ y - x ≤ P.ocdg - 15 then some 'P'
      else if y - x = P.ocdg - 14 then some 'B' else none := by
  have hGN : (P.grid N).N = N := rfl
  have hnf' : (P.grid N).nf = (N + 2) / 6 := rfl
  unfold Plan.bandAt
  rw [ite_eq_left ⟨isFile_iff.mpr ⟨by omega, by show x < N - 2; omega, hf⟩, noclock hcl⟩]
  have e1 : P.file.contains x = false := by
    cases h : P.file.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnf
  have e2 : P.turnFile.contains x = false := by
    cases h : P.turnFile.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnt
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rw [Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega),
    Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega)]
  by_cases h1 : P.top + 4 ≤ y - x ∧ y - x ≤ P.ocdg - 15
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : y - x = P.ocdg - 14
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]

include L in
/-- **File 1's band**: two rows longer than an inner file's, the seam at the board's edge
    lying two rows higher. -/
theorem bandAt_one {y : Int} (hy : y ≤ N - 2) :
    P.bandAt (P.grid N) 1 y =
      if P.top + 5 ≤ y ∧ y ≤ P.ocdg - 12 then some 'P'
      else if y = P.ocdg - 11 then some 'B' else none := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hGN : (P.grid N).N = N := rfl
  have hnf' : (P.grid N).nf = (N + 2) / 6 := rfl
  unfold Plan.bandAt
  rw [ite_eq_left ⟨isFile_iff.mpr ⟨by omega, by show (1 : Int) < N - 2; omega, by omega⟩,
    noclock (fun cl hcl => by have := L.clock_mod hcl; omega)⟩]
  have e1 : P.file.contains 1 = false := by
    cases h : P.file.contains 1
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) (fun hm => by have := L.file_mem hm; omega)
  have e2 : P.turnFile.contains 1 = false := by
    cases h : P.turnFile.contains 1
    · rfl
    · exact absurd (List.contains_iff_mem.mp h)
        (fun hm => by have := L.file_mem (L.turn_mem hm); omega)
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rw [show (1 : Int) - 1 = 0 by omega, seamRow_col0 (by omega),
    Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega)]
  by_cases h1 : P.top + 5 ≤ y ∧ y ≤ P.ocdg - 12
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : y = P.ocdg - 11
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]

include L in
/-- **The last file has no band**: the board ends under it. -/
theorem bandAt_xl {y : Int} (hy : y ≤ N - 1) :
    P.bandAt (P.grid N) (6 * ((N + 2) / 6 - 1) + 1) y = none := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hGN : (P.grid N).N = N := rfl
  have hnf' : (P.grid N).nf = (N + 2) / 6 := rfl
  have hr := seamRow_right0 (G := P.grid N) (x := 6 * ((N + 2) / 6 - 1) + 1 + 1) (o := P.ocdg)
    (by omega) (by omega) (by omega) (by omega)
  unfold Plan.bandAt
  split
  · dsimp only
    have e1 : P.file.contains (6 * ((N + 2) / 6 - 1) + 1) = false := by
      cases h : P.file.contains (6 * ((N + 2) / 6 - 1) + 1)
      · rfl
      · exact absurd (List.contains_iff_mem.mp h) (fun hm => by have := L.file_mem hm; omega)
    have e2 : P.turnFile.contains (6 * ((N + 2) / 6 - 1) + 1) = false := by
      cases h : P.turnFile.contains (6 * ((N + 2) / 6 - 1) + 1)
      · rfl
      · exact absurd (List.contains_iff_mem.mp h)
          (fun hm => by have := L.file_mem (L.turn_mem hm); omega)
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
    rw [Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

include L in
/-- **No band ten rows under the coup de grace's diagonal and higher.** -/
theorem bandAt_above {x y : Int} (hx : 1 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1)
    (hy : x + P.ocdg - 10 ≤ y) : P.bandAt (P.grid N) x y = none := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hGN : (P.grid N).N = N := rfl
  have hnf' : (P.grid N).nf = (N + 2) / 6 := rfl
  unfold Plan.bandAt
  split
  · rename_i hf
    have hfile : x % 6 = 1 := (isFile_iff.mp hf.1).2.2
    have hto : (if P.turnFile.contains x = true then x + 6 + P.dA + 6
        else min ((P.grid N).seamRow (x - 1) 0 P.ocdg) ((P.grid N).seamRow (x + 1) 0 P.ocdg)) ≤
        x + P.ocdg - 10 := by
      split
      · omega
      · by_cases h1 : x = 1
        · subst h1
          rw [show (1 : Int) - 1 = 0 by omega, seamRow_col0 (by omega)]
          omega
        · rw [Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega)]
          omega
    dsimp only
    generalize (if P.turnFile.contains x = true then x + 6 + P.dA + 6
      else min ((P.grid N).seamRow (x - 1) 0 P.ocdg) ((P.grid N).seamRow (x + 1) 0 P.ocdg)) = T
      at hto ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

end Lay

end LatticeChess.Instance

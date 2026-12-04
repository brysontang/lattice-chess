/-
  Lattice Chess N×N — The static lemma in the region's middle
  ============================================================
  Away from every anchor and the board's edges a half shows one of two pictures. Beside the
  staircase it is White's wall with a file that is empty but for its band's first square
  (`gsPic`, `Lay.gs_stuckAt`): just over a route's diagonal the region is White's wall, and a
  route's file under its island is empty, so no piece sits across it. Elsewhere it is the model
  region shifted along `y - x` (`bg_shift`) with each file's band on or off (`bandRegion`,
  `Lay.br_stuckAt`): a file's band is on or off for three rows at a time away from the altars
  and from the coup de grace's strip at the left edge (`Lay.file_br`).
-/
import LatticeChess.StaticEdge

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- Just over a diagonal, the region is White's wall off the files. -/
theorem bgRegion_over {lo ocdg : Int} {R : Nat} (hocdg : ocdg = lo + 21 * R + 52) {u t : Int}
    (hu : 1 ≤ u) (hu' : u ≤ 5) {j : Nat} (hj : j ≤ R) (ht : lo + 21 * (j : Int) < t)
    (ht' : t ≤ lo + 21 * (j : Int) + 4) : bgRegion lo ocdg R u t = 'P' := by
  have hjR : (j : Int) ≤ R := by omega
  unfold bgRegion seamPat
  rw [ite_eq_right (by omega)]
  by_cases h1 : ocdg < t
  · omega
  rw [ite_eq_right h1, ite_eq_right (by omega)]
  by_cases h2 : lo + 21 * (R : Int) < t
  · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Left of file 1, over the highest diagonal and off the coup de grace's strip: White's
    wall. -/
theorem bgRegion_left {lo ocdg : Int} {R : Nat} (hocdg : ocdg = lo + 21 * R + 52) {t : Int}
    (h1 : lo + 21 * (R : Int) < t) (h2 : t ≤ ocdg - 15 ∨ ocdg < t) :
    bgRegion lo ocdg R 5 t = 'P' := by
  unfold bgRegion seamPat
  rw [ite_eq_right (by omega)]
  by_cases h3 : ocdg < t
  · rw [ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem seamPat_vals (u v : Int) :
    seamPat u v = '.' ∨ seamPat u v = 'P' ∨ seamPat u v = 'B' ∨ seamPat u v = 'p' := by
  generalize hc : seamPat u v = c
  unfold seamPat at hc
  repeat' (split at hc)
  all_goals (subst hc; simp)

theorem bandRegion_vals {lo ocdg : Int} {R : Nat} {banded kray : Bool} {u t : Int} :
    bandRegion lo ocdg R banded kray u t = '.' ∨ bandRegion lo ocdg R banded kray u t = 'P' ∨
      bandRegion lo ocdg R banded kray u t = 'B' ∨ bandRegion lo ocdg R banded kray u t = 'p' := by
  generalize hc : bandRegion lo ocdg R banded kray u t = c
  unfold bandRegion bgRegion at hc
  repeat' (split at hc)
  all_goals first | (subst hc; simp) | (rw [← hc]; exact seamPat_vals _ _)

theorem flipC_bandRegion_ne {f : Bool} {lo ocdg : Int} {R : Nat} {banded kray : Bool}
    {u t : Int} : flipC f (bandRegion lo ocdg R banded kray u t) ≠ '#' := by
  rcases bandRegion_vals (lo := lo) (ocdg := ocdg) (R := R) (banded := banded) (kray := kray)
    (u := u) (t := t) with h | h | h | h <;> rw [h] <;> cases f <;> decide

/-- The model region with the band as a picture of the square `(a, b)`: `b - a` is `y - x`. -/
theorem picNb_band (f banded kray : Bool) (u t : Int) :
    picNb f (fun a b => bandRegion 0 73 1 banded kray (a % 6) (b - a)) u (t + u) =
      bandNb f 0 73 1 banded kray u t := by
  funext dx dy
  unfold picNb bandNb pieceIn
  dsimp only
  rw [ite_eq_right flipC_bandRegion_ne,
    show t + u + (if f = true then -dy else dy) - (u + dx) = t + (if f = true then -dy else dy) - dx
      by omega]

theorem bandRegion_zero {lo ocdg : Int} {R : Nat} {banded kray : Bool} {t : Int} :
    bandRegion lo ocdg R banded kray 0 t =
      if banded = true ∧ lo + 21 * (R : Int) + 4 ≤ t ∧ t ≤ ocdg - 15 then 'P'
      else if banded = true ∧ t = ocdg - 14 then 'B' else '.' := by
  unfold bandRegion
  rw [ite_eq_left rfl]

/-- The region with the band, shifted as `bg_shift` shifts it. -/
theorem bandRegion_shift {lo ocdg : Int} {R : Nat} {banded : Bool} {u t t' : Int} (hu : 0 ≤ u)
    (hu' : u < 6) (hbg : ∀ u, 0 ≤ u → u < 6 → bgRegion lo ocdg R u t = bgRegion 0 73 1 u t')
    (hbd : (lo + 21 * (R : Int) + 4 ≤ t ∧ t ≤ ocdg - 15) ↔ (25 ≤ t' ∧ t' ≤ 58))
    (hB : t = ocdg - 14 ↔ t' = 59) :
    bandRegion lo ocdg R banded false u t = bandRegion 0 73 1 banded false u t' := by
  by_cases h0 : u = 0
  · subst h0
    rw [bandRegion_zero, bandRegion_zero]
    have e1 : ((1 : Nat) : Int) = 1 := Int.natCast_one
    have hP : (banded = true ∧ lo + 21 * (R : Int) + 4 ≤ t ∧ t ≤ ocdg - 15) ↔
        (banded = true ∧ 0 + 21 * ((1 : Nat) : Int) + 4 ≤ t' ∧ t' ≤ 73 - 15) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by have := hbd.mp h2; omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hbd.mpr (by omega)⟩
    have hB' : (banded = true ∧ t = ocdg - 14) ↔ (banded = true ∧ t' = 73 - 14) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by have := hB.mp h2; omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hB.mpr (by omega)⟩
    simp only [hP, hB']
  · unfold bandRegion
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (by simp), ite_eq_right (by simp)]
    exact hbg u hu hu'

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- A file's square far from the anchors: its band, else empty. -/
theorem file_cell {x y : Int} (hF : L.Far x y) (hx : 1 ≤ x)
    (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1) (hf : x % 6 = 1) (hy : P.bottom + 1 ≤ y)
    (hy' : y ≤ N - 3) : (mkHalf N P).cell x y = (P.bandAt (P.grid N) x y).getD '.' := by
  have hN := L.Ntop; have hkx := L.kx; have hoc := L.ocdg; have htop := L.top; have hb := L.bot
  have hs : P.stairAt N x y = false := by
    unfold Plan.stairAt
    rw [(isFile_iff (N := N)).mpr ⟨hx, by omega, hf⟩]
    simp
  rw [L.plain_cell hF hy hy', hs, ite_eq_right Bool.false_ne_true,
    L.base_bg' hx hx' (by omega) (by omega)]
  unfold bgRegion
  rw [ite_eq_left (by omega)]

include L in
/-- Off the files and the staircase, far from the anchors: the region. -/
theorem nonfile_cell {x y : Int} (hF : L.Far x y) (hx : 1 ≤ x)
    (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1) (hf : x % 6 ≠ 1) (hs : P.stairAt N x y = false)
    (hy : P.bottom + 1 ≤ y) (hy' : y ≤ N - 3) :
    (mkHalf N P).cell x y = bgRegion (P.bottom + 12) P.ocdg L.R ((x - 1) % 6) (y - x) := by
  rw [L.plain_cell hF hy hy', bandAt_nonfile (isFile_false hf), hs,
    ite_eq_right Bool.false_ne_true, L.base_bg' hx hx' (by omega) (by omega)]
  rfl

include L in
/-- Left of the turns' files, up to four over the highest diagonal, a file's band is at most
    its first square. -/
theorem band_le4 {x y : Int} (hx : 1 ≤ x) (hf : x % 6 = 1) (hxc : x + 6 < L.c1)
    (ht : y - x ≤ P.top + 4) (hy' : y ≤ N - 2) :
    P.bandAt (P.grid N) x y = none ∨
      (P.bandAt (P.grid N) x y = some 'P' ∧ y - x = P.top + 4) := by
  have hN := L.Ntop; have hkx := L.kx; have hoc := L.ocdg; have htop := L.top; have hb := L.bot
  have hm1 := L.m1; have hc1 := L.c1route
  by_cases h1 : x = 1
  · subst h1
    rw [L.bandAt_one hy']
    by_cases h2 : y - 1 = P.top + 4
    · right; rw [ite_eq_left (by omega)]; exact ⟨rfl, h2⟩
    · left; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h2 : y - x < P.top + 4
  · left; exact L.band_low (by omega) hxc (by omega)
  by_cases hc : ∃ cl ∈ P.clocks, cl.x = x
  · obtain ⟨cl, hcl, rfl⟩ := hc
    left; exact bandAt_clockfile hcl y
  right
  have hnf : x ∉ P.file := fun h => by have := L.file_mem h; omega
  have hnt : x ∉ P.turnFile := fun h => by have := L.file_mem (L.turn_mem h); omega
  rw [bandAt_plain hf (by omega) (by omega) hnf hnt (fun cl hcl he => hc ⟨cl, hcl, he⟩)]
  exact ⟨by rw [ite_eq_left (by omega)], by omega⟩

include L in
/-- **Beside the staircase**, a piece's 3 × 3 square is White's wall with a file that is empty
    but for its band's first square (`gsPic`): just over a diagonal the region is White's wall,
    and across a route's file (empty under its island) there is no piece to look at. -/
theorem gs_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 1 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1)) (hy : P.bottom + 2 ≤ y) (hy' : y ≤ N - 4)
    (hF : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → L.Far (x + dx) (y + dy))
    {sx sy : Int} (hsx : -1 ≤ sx) (hsx' : sx ≤ 1) (hsy : -1 ≤ sy) (hsy' : sy ≤ 1)
    (hst : P.stairAt N (x + sx) (y + sy) = true) (hpc : (mkHalf N P).cell x y ≠ '.') :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨-, -, -, -, i, hi, hs1, hs2, hs3⟩ := L.stairAt_iff.mp hst
  have hri := L.rx_mod hi
  have hrR := L.rx_mono hi (Nat.le_refl _)
  -- off the files: White's wall
  have hP : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (x + dx) % 6 ≠ 1 →
      (mkHalf N P).cell (x + dx) (y + dy) = 'P' := by
    intro dx dy h1 h2 h3 h4 hu
    have hF' := hF dx dy h1 h2 h3 h4
    cases hs' : P.stairAt N (x + dx) (y + dy)
    · by_cases hx0 : x + dx = 0
      · rw [hx0]
        exact L.cell_col0_P (by omega) (by omega) (Or.inl (by omega))
      have hn : ∀ j, j ≤ L.R → x + dx < L.rx j → y + dy - (x + dx) ≤ P.top - 21 * (j : Int) →
          (j = L.R ∨ P.top - 21 * (j : Int) - 21 < y + dy - (x + dx)) → False := by
        intro j hj h5 h6 h7
        have := L.stairAt_iff.mpr ⟨by omega, by omega, by omega, isFile_false hu, j, hj, h5, h6,
          h7⟩
        rw [hs'] at this
        exact Bool.false_ne_true this
      rw [L.nonfile_cell hF' (by omega) (by omega) hu hs' (by omega) (by omega)]
      by_cases hc : P.top - 21 * (i : Int) < y + dy - (x + dx)
      · exact bgRegion_over (j := L.R - i) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      exfalso
      by_cases hc' : i = L.R ∨ P.top - 21 * (i : Int) - 21 < y + dy - (x + dx)
      · -- across the route's file: the centre stands on it, under its island, empty
        have h5 : ¬ (x + dx < L.rx i) := fun h => hn i hi h (by omega) hc'
        have hxr : x = L.rx i := by omega
        have hF0 := hF 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [Int.add_zero, Int.add_zero] at hF0
        rw [L.file_cell hF0 hx (by omega) (by omega) (by omega) (by omega),
          L.band_low (by omega) (by omega) (by omega)] at hpc
        exact hpc rfl
      · -- under the next diagonal: the next route's file is too far right
        have hiR : i < L.R := by omega
        have := L.sorted i (i + 1) (by omega) (by omega)
        exact hn (i + 1) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · rw [L.plain_cell hF' (by omega) (by omega), bandAt_nonfile (isFile_false hu), hs']
      rfl
  -- the file: empty, but for the band's first square on top
  have hfile : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → (x + dx) % 6 = 1 →
      (mkHalf N P).cell (x + dx) (y + dy) = '.' ∨
        ((mkHalf N P).cell (x + dx) (y + dy) = 'P' ∧ dy = 1) := by
    intro dx dy h1 h2 h3 h4 hu
    rw [L.file_cell (hF dx dy h1 h2 h3 h4) (by omega) (by omega) hu (by omega) (by omega)]
    rcases L.band_le4 (x := x + dx) (y := y + dy) (by omega) hu (by omega) (by omega) (by omega)
      with h | ⟨h, h'⟩
    · left; rw [h]; rfl
    · right; rw [h]; exact ⟨rfl, by omega⟩
  obtain ⟨fdx, hfdx⟩ : ∃ fdx : Int, ∀ dx, -1 ≤ dx → dx ≤ 1 → (x + dx) % 6 = 1 → dx = fdx :=
    ⟨if (x - 1) % 6 = 5 then 1 else -((x - 1) % 6), fun dx h1 h2 hu => by split <;> omega⟩
  obtain ⟨fc, hfc, hcol⟩ : ∃ fc ∈ fileCols, ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (x + dx) % 6 = 1 →
        (mkHalf N P).cell (x + dx) (y + dy) = fc.toList.getD (dy + 1).toNat '.' := by
    by_cases hc : (mkHalf N P).cell (x + fdx) (y + 1) = 'P'
    · refine ⟨"..P", by decide, fun dx dy h1 h2 h3 h4 hu => ?_⟩
      rcases hfile dx dy h1 h2 h3 h4 hu with h | ⟨h, rfl⟩
      · rw [h]
        rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl
        · rfl
        · rfl
        · rw [hfdx dx h1 h2 hu, hc] at h
          exact absurd h (by decide)
      · rw [h]; rfl
    · refine ⟨"...", by decide, fun dx dy h1 h2 h3 h4 hu => ?_⟩
      rcases hfile dx dy h1 h2 h3 h4 hu with h | ⟨h, rfl⟩
      · rw [h]
        rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;> rfl
      · rw [hfdx dx h1 h2 hu] at h
        exact absurd h hc
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  refine ⟨gsPic (u : Int) fc false false false, 0, 0, gs_stuck f ⟨u, hu6⟩ fc hfc _ _ _,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell gsPic
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Int.zero_add, Bool.false_eq_true, false_and, or_self, ↓reduceIte]
  by_cases hu' : (x + dx) % 6 = 1
  · rw [ite_eq_left (by omega)]
    exact hcol dx dy h1 h2 h3 h4 hu'
  · rw [ite_eq_right (by omega)]
    exact hP dx dy h1 h2 h3 h4 hu'

include L in
/-- **A file in the region with the band**: away from the altars and the coup de grace's
    strip at the left edge, its band is on or off for three rows at a time. -/
theorem file_br {xf x y : Int} (hf : xf % 6 = 1) (hxf : 1 ≤ xf)
    (hxf' : xf ≤ 6 * ((N + 2) / 6 - 1) + 1) (hx : xf - 1 ≤ x) (hx' : x ≤ xf + 1)
    (hy' : y ≤ N - 4)
    (hAL : ∀ fx ∈ P.file, ¬ ((fx - 9 ≤ x ∧ x ≤ fx + 4 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 5) ∨
      (fx - 9 ≤ x ∧ x ≤ fx - 2 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 14)))
    (hLE : ¬ (x ≤ 2 ∧ P.ocdg - 16 ≤ y - x ∧ y - x ≤ P.ocdg + 3)) :
    ∃ banded : Bool, ∀ dy, -1 ≤ dy → dy ≤ 1 →
      (P.bandAt (P.grid N) xf (y + dy)).getD '.' =
        bandRegion (P.bottom + 12) P.ocdg L.R banded false 0 (y + dy - xf) := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  simp only [bandRegion_zero]
  by_cases h1 : xf = 1
  · subst h1
    refine ⟨true, fun dy h2 h3 => ?_⟩
    rw [L.bandAt_one (by omega)]
    simp only [true_and]
    (repeat' split) <;> first | rfl | omega
  by_cases h2 : xf = 6 * ((N + 2) / 6 - 1) + 1
  · refine ⟨false, fun dy h3 h4 => ?_⟩
    rw [h2, L.bandAt_xl (by omega)]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.getD_none]
  by_cases h3 : ∃ cl ∈ P.clocks, cl.x = xf
  · obtain ⟨cl, hcl, rfl⟩ := h3
    refine ⟨false, fun dy h4 h5 => ?_⟩
    rw [bandAt_clockfile hcl]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, Option.getD_none]
  by_cases h4 : xf ∈ P.file
  · have hal := hAL xf h4
    by_cases h5 : xf + P.dA < y
    · refine ⟨true, fun dy h6 h7 => ?_⟩
      rw [L.bandAt_clause h4]
      simp only [true_and]
      (repeat' split) <;> first | rfl | omega
    · refine ⟨false, fun dy h6 h7 => ?_⟩
      rw [L.bandAt_clause h4]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      (repeat' split) <;> first | rfl | omega
  by_cases h5 : xf ∈ P.turnFile
  · have hal := hAL (xf + 6) (L.turn_mem h5)
    by_cases h6 : y ≤ xf + P.dA
    · refine ⟨true, fun dy h7 h8 => ?_⟩
      rw [L.bandAt_turn h5]
      simp only [true_and]
      (repeat' split) <;> first | rfl | omega
    · refine ⟨false, fun dy h7 h8 => ?_⟩
      rw [L.bandAt_turn h5]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      (repeat' split) <;> first | rfl | omega
  refine ⟨true, fun dy h6 h7 => ?_⟩
  rw [bandAt_plain' hf (by omega) (by omega) h4 h5 (fun cl hcl he => h3 ⟨cl, hcl, he⟩)
    (by omega)]
  simp only [true_and]
  (repeat' split) <;> first | rfl | omega

include L in
/-- **The region with the band**: away from the anchors and the staircase, a piece's 3 × 3
    square is the model region shifted along `y - x` (`bg_shift`), its file's band on or off
    (`bandRegion`, `bandCheck`). -/
theorem br_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 1 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1)) (hy : P.bottom + 2 ≤ y) (hy' : y ≤ N - 4)
    (hF : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → L.Far (x + dx) (y + dy))
    (hS : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      P.stairAt N (x + dx) (y + dy) = false)
    (hAL : ∀ fx ∈ P.file, ¬ ((fx - 9 ≤ x ∧ x ≤ fx + 4 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 5) ∨
      (fx - 9 ≤ x ∧ x ≤ fx - 2 ∧ fx + P.dA - 5 ≤ y ∧ y ≤ fx + P.dA + 14)))
    (hLE : ¬ (x ≤ 2 ∧ P.ocdg - 16 ≤ y - x ∧ y - x ≤ P.ocdg + 3)) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hR0 := (L.rx_mod (Nat.zero_le L.R)).2
  obtain ⟨fdx, hfdx⟩ : ∃ fdx : Int, ∀ dx, -1 ≤ dx → dx ≤ 1 → (x + dx) % 6 = 1 → dx = fdx :=
    ⟨if (x - 1) % 6 = 5 then 1 else -((x - 1) % 6), fun dx h1 h2 hu => by split <;> omega⟩
  obtain ⟨banded, hbf⟩ : ∃ banded : Bool, (x + fdx) % 6 = 1 → -1 ≤ fdx → fdx ≤ 1 →
      ∀ dy, -1 ≤ dy → dy ≤ 1 → (P.bandAt (P.grid N) (x + fdx) (y + dy)).getD '.' =
        bandRegion (P.bottom + 12) P.ocdg L.R banded false 0 (y + dy - (x + fdx)) := by
    by_cases hfx : (x + fdx) % 6 = 1 ∧ -1 ≤ fdx ∧ fdx ≤ 1
    · obtain ⟨b, hb'⟩ := L.file_br (xf := x + fdx) hfx.1 (by omega) (by omega) (by omega)
        (by omega) hy' hAL hLE
      exact ⟨b, fun _ _ _ => hb'⟩
    · exact ⟨true, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hfx⟩
  have hband : ∀ dx dy, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (mkHalf N P).cell (x + dx) (y + dy) = bandRegion (P.bottom + 12) P.ocdg L.R banded false
        ((x + dx - 1) % 6) (y + dy - (x + dx)) := by
    intro dx dy h1 h2 h3 h4
    by_cases hu : (x + dx) % 6 = 1
    · have := hfdx dx h1 h2 hu
      subst this
      rw [L.file_cell (hF _ dy h1 h2 h3 h4) (by omega) (by omega) hu (by omega) (by omega),
        hbf hu h1 h2 dy h3 h4, show (x + dx - 1) % 6 = 0 by omega]
    · unfold bandRegion
      rw [ite_eq_right (show ¬ ((x + dx - 1) % 6 = 0) by omega), ite_eq_right (by simp)]
      by_cases hx0 : x + dx = 0
      · have hst0 := hS dx dy h1 h2 h3 h4
        rw [hx0] at hst0
        have htop' : P.top < y + dy := by
          by_cases hc : y + dy ≤ P.top
          · have := L.stair_left (x := 0) (y := y + dy) (by omega) (by omega)
              (isFile_false (by omega)) (by omega) (by omega) (by omega)
            rw [hst0] at this
            exact absurd this Bool.false_ne_true
          · omega
        rw [hx0, L.cell_col0_P (by omega) (by omega) (by omega),
          show ((0 : Int) - 1) % 6 = 5 by decide, Int.sub_zero,
          bgRegion_left (by omega) (by omega) (by omega)]
      · exact L.nonfile_cell (hF dx dy h1 h2 h3 h4) (by omega) (by omega) hu
          (hS dx dy h1 h2 h3 h4) (by omega) (by omega)
  obtain ⟨s, hs1, hs2, hs⟩ := bg_shift (lo := P.bottom + 12) (ocdg := P.ocdg) (R := L.R)
    (by omega) (y - x)
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  obtain ⟨w, hw, hw6⟩ : ∃ w : Nat, y - x - s + 27 = (w : Int) ∧ w < 106 :=
    ⟨(y - x - s + 27).toNat, by omega, by omega⟩
  refine ⟨fun a b => bandRegion 0 73 1 banded false (a % 6) (b - a), u, (w : Int) - 27 + u, ?_,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  · rw [picNb_band f banded false]
    exact bandCheck f banded false ⟨u, hu6⟩ ⟨w, hw6⟩
  unfold frameCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), hband dx dy h1 h2 h3 h4]
  dsimp only
  obtain ⟨hbg, -, hbd, hB, -⟩ := hs (y + dy - (x + dx)) (by omega) (by omega)
  rw [show (w : Int) - 27 + u + dy - (u + dx) = y + dy - (x + dx) - s by omega,
    show ((u : Int) + dx) % 6 = (x + dx - 1) % 6 by omega]
  exact bandRegion_shift (by omega) (by omega) hbg hbd hB

end Lay

end LatticeChess.Instance

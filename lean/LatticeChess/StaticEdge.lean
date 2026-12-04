/-
  Lattice Chess N×N — The static lemma at the board's edges
  ==========================================================
  Along the board's three outer edges a half is one of the reference pictures: the top edge
  (`tePic`, its row of fixes over the band and the region's last rows, `Lay.te_stuckAt`), the
  left edge (`gsPic` on column 0 next to file 1, `Lay.gsl_stuckAt`, and `lePic` where the coup de
  grace's diagonal meets it, `Lay.le_stuckAt`) and the wall right of the last file (`gsPic`,
  `Lay.gsr_stuckAt`). Each lemma gives, for a square there, a picture whose centre is stuck and
  that agrees with the half's frame on the square's 3 × 3 square (`StuckAt`).
-/
import LatticeChess.StaticFar

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- `teCell` read from its square `(u, T, j)`: the background `f u d` at `d` rows of `y - x`
    from the top square's, the diagonals `dg d`, the band `bP d` and its bishop `bB d`. -/
def teV (f : Int → Int → Char) (dg bP bB : Int → Bool) (u j : Int) : Char :=
  if j < 0 then '#'
  else if j = 0 then
    (if dg 0 && (f u (-1) ≠ '.' && (f (u + 1) (-2) = 'p' || f (u + 1) (-2) = '.')) then 'p'
     else if u % 6 = 0 ∧ f 5 0 = 'p' ∧ f 1 (-2) = 'p' then 'b' else 'P')
  else if u % 6 = 0 ∧ bP (-j) = true then 'P'
  else if u % 6 = 0 ∧ bB (-j) = true then 'B'
  else if j = 1 && dg 1 && !(f (u - 1) 0 ≠ '.' && (f u (-1) = 'p' || f u (-1) = '.')) then 'P'
  else f u (-j)

theorem teCell_teV (u T j : Int) : teCell u T j =
    teV (fun u d => bgRegion 0 73 1 (u % 6) (T + d))
      (fun d => (T + d = 0 || T + d = 21 || T + d = 73))
      (fun d => decide (25 ≤ T + d ∧ T + d ≤ 58)) (fun d => decide (T + d = 59)) u j := by
  unfold teCell teV
  simp only [Int.add_zero, Int.add_sub_cancel, Int.sub_add_cancel, decide_eq_true_eq,
    show T + 1 - 2 = T + -1 by omega, ← Int.sub_eq_add_neg]

theorem teV_congr {f f' : Int → Int → Char} {dg dg' bP bP' bB bB' : Int → Bool} {u j : Int}
    (hj : j ≤ 3) (hf : ∀ u d, -3 ≤ d → d ≤ 0 → f u d = f' u d)
    (hdg : ∀ d, 0 ≤ d → d ≤ 1 → dg d = dg' d)
    (hP : ∀ d, -3 ≤ d → d ≤ 0 → bP d = bP' d) (hB : ∀ d, -3 ≤ d → d ≤ 0 → bB d = bB' d) :
    teV f dg bP bB u j = teV f' dg' bP' bB' u j := by
  unfold teV
  by_cases h0 : j < 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0, hf u (-1) (by omega) (by omega),
    hf (u + 1) (-2) (by omega) (by omega), hf 5 0 (by omega) (by omega),
    hf 1 (-2) (by omega) (by omega), hf (u - 1) 0 (by omega) (by omega),
    hf u (-j) (by omega) (by omega), hdg 0 (by omega) (by omega), hdg 1 (by omega) (by omega),
    hP (-j) (by omega) (by omega), hB (-j) (by omega) (by omega)]

theorem bandAt_top {P : Plan} {G : Grid} {x y : Int} (hy : y = G.N - 1) :
    P.bandAt G x y = none := by
  unfold Plan.bandAt
  split
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

/-- The region's top left corner: a white pawn. -/
theorem kingAt_corner {P : Plan} {N : Int} (h : 4 ≤ P.kx) :
    P.kingAt N 0 (N - 1) = some 'P' := by
  unfold Plan.kingAt
  rw [Patch.cell_far (by rw [cdgCorner_r]; omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  rfl

/-- Far under the lowest diagonal, the region is White's wall off the files. -/
theorem bgRegion_below {lo ocdg : Int} {R : Nat} {u t : Int} (hu : 1 ≤ u) (hu' : u ≤ 5)
    (ht : t + u + 9 ≤ lo) (hl : lo ≤ ocdg) : bgRegion lo ocdg R u t = 'P' := by
  unfold bgRegion seamPat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
theorem cell_corner : (mkHalf N P).cell 0 (N - 1) = 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  rw [reg_cell L (by omega), kingAt_corner (by omega)]
  rfl

include L in
theorem mem_diags {o : Int} : o ∈ (P.grid N).diags ↔ (o = P.ocdg ∨ (P.bottom + 12 ≤ o ∧
    o ≤ P.bottom + 12 + 21 * (L.R : Int) ∧ (o - (P.bottom + 12)) % 21 = 0)) := by
  rw [L.shape.diags, List.mem_cons, mem_progr]
  constructor
  · rintro (h | ⟨m, hm, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨((o - (P.bottom + 12)) / 21).toNat, by omega, by omega⟩

include L in
/-- **Over the whole region but White's king**, every square is far from the anchors. -/
theorem far_high {x y : Int} (hy : P.kx + P.ocdg - 1 ≤ y) (hk : 3 < (x - P.kx).natAbs) :
    L.Far x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  refine ⟨Or.inl hk, fun f hf => ?_, fun i hi => ?_, fun q hq => ?_, fun cl hcl => ?_,
    fun a ha => ?_, fun cl hcl i hi _ => ?_⟩
  · have := L.file_mem hf
    omega
  · have := hrR i hi
    have : L.capI i ≤ L.rx i + P.ocdg - 14 := by unfold capI; split <;> omega
    omega
  · obtain ⟨fx, hfx, i, hi, rfl⟩ := L.cisl q hq
    have := L.file_mem hfx
    simp only
    omega
  · have := L.c1clock cl hcl
    omega
  · have := L.file_mem (L.turn_mem ha)
    omega
  · have := L.c1clock cl hcl
    omega

include L in
/-- **Under the top edge**, the band on every file left or right of White's king. -/
theorem band_top {x y : Int} (hx : 0 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1)
    (hy : N - 4 ≤ y) (hy' : y ≤ N - 2) (hk : x ≤ P.kx - 8 ∨ P.kx + 5 ≤ x) :
    P.bandAt (P.grid N) x y =
      if (x - 1) % 6 = 0 ∧ P.top + 4 ≤ y - x ∧ y - x ≤ P.ocdg - 15 then some 'P'
      else if (x - 1) % 6 = 0 ∧ y - x = P.ocdg - 14 then some 'B' else none := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  by_cases hf : (x - 1) % 6 = 0
  · rcases hk with hk | hk
    · rw [L.bandAt_above (by omega) hx' (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · by_cases hxl : x = 6 * ((N + 2) / 6 - 1) + 1
      · rw [hxl, L.bandAt_xl (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [bandAt_plain' (by omega) (by omega) (by omega)
          (fun h => by have := L.file_mem h; omega)
          (fun h => by have := L.file_mem (L.turn_mem h); omega)
          (fun cl hcl h => by have := L.c1clock cl hcl; omega) hy']
        simp only [hf, true_and]
  · rw [bandAt_nonfile (isFile_false (by omega)), ite_eq_right (by omega),
      ite_eq_right (by omega)]

include L in
/-- No staircase within four rows of the top. -/
theorem stair_high {x y : Int} (hy : P.kx + P.ocdg - 1 ≤ y) : P.stairAt N x y = false := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  exact L.stairAt_false (fun i hi h1 h2 _ => by have := L.rx_mono hi (Nat.le_refl _); omega)

include L in
/-- The row under the top, from column 0 to the column right of the last file: the region's
    background. -/
theorem base_N2 {x : Int} (hx : 0 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 2) :
    (P.grid N).base x (N - 2) =
      bgRegion (P.bottom + 12) P.ocdg L.R ((x - 1) % 6) (N - 2 - x) := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hsh := L.shape.ocdg
  by_cases h0 : x = 0
  · subst h0
    rw [L.base_col0 (by omega) (Int.le_refl _), ite_eq_right (by omega), ite_eq_left (by omega)]
    unfold bgRegion
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h1 : x = 6 * ((N + 2) / 6 - 1) + 2
  · rw [L.base_right (by omega) (by omega) (by omega) (by omega)]
    unfold bgRegion
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    unfold seamPat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact L.base_bg' (by omega) (by omega) (by omega) (Int.le_refl _)

include L in
/-- **The top edge as `teV` reads it**, from column 0 to the last file, off White's king: the
    region's background, its diagonals and its band, with the top edge's fixes. -/
theorem te_real {x y u : Int} (hx : 0 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1) + 1)
    (hy : N - 4 ≤ y) (hy' : y ≤ N - 1) (hk : x ≤ P.kx - 8 ∨ P.kx + 5 ≤ x)
    (hu : u % 6 = (x - 1) % 6) :
    (mkHalf N P).cell x y =
      teV (fun u d => bgRegion (P.bottom + 12) P.ocdg L.R (u % 6) (N - 1 - x + d))
        (fun d => decide (N - 1 - x + d = P.ocdg ∨ (P.bottom + 12 ≤ N - 1 - x + d ∧
          N - 1 - x + d ≤ P.bottom + 12 + 21 * (L.R : Int) ∧
          (N - 1 - x + d - (P.bottom + 12)) % 21 = 0)))
        (fun d => decide (P.bottom + 12 + 21 * (L.R : Int) + 4 ≤ N - 1 - x + d ∧
          N - 1 - x + d ≤ P.ocdg - 15))
        (fun d => decide (N - 1 - x + d = P.ocdg - 14)) u (N - 1 - y) := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hsh := L.shape.ocdg
  have hyb := L.shape.yb
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  have hnf : (P.grid N).nf = (N + 2) / 6 := rfl
  have hD := L.diags_D
  have hP := L.diags_pw
  have hF := L.far_high (x := x) (y := y) (by omega) (by omega)
  have e1 : bgRegion (P.bottom + 12) P.ocdg L.R (u % 6) (N - 2 - x) =
      (P.grid N).base x (N - 2) := by
    rw [L.base_N2 hx (by omega), hu]
  have e2 : bgRegion (P.bottom + 12) P.ocdg L.R ((u + 1) % 6) (N - 3 - x) =
      (P.grid N).base (x + 1) (N - 2) := by
    rw [L.base_N2 (by omega) (by omega), show (u + 1) % 6 = (x + 1 - 1) % 6 by omega,
      show N - 3 - x = N - 2 - (x + 1) by omega]
  have hdiag : ∀ o, (o = P.ocdg ∨ (P.bottom + 12 ≤ o ∧ o ≤ P.bottom + 12 + 21 * (L.R : Int) ∧
      (o - (P.bottom + 12)) % 21 = 0)) ↔ o ∈ (P.grid N).diags := fun o => L.mem_diags.symm
  unfold teV
  simp only [Int.add_zero, show N - 1 - x + -(N - 1 - y) = y - x by omega,
    show N - 1 - x + 1 = N - x by omega, show N - 1 - x + -1 = N - 2 - x by omega,
    show N - 1 - x + -2 = N - 3 - x by omega, hdiag, e1, e2]
  by_cases hy1 : y = N - 1
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases hx0 : x = 0
    · subst hx0
      rw [hy1, L.cell_corner, ite_eq_right (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨h, -⟩
        rcases L.diags_range h with h | h <;> omega), ite_eq_right (by omega)]
    rw [L.far_cell hF (by omega) (Or.inl hx0), bandAt_top (by omega), L.stair_high (by omega)]
    simp only [Option.getD_none, Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by omega), show y = (P.grid N).N - 1 by omega]
    by_cases hd : ∃ o ∈ (P.grid N).diags, x = N - 1 - o ∧ (P.grid N).fixCond o
    · obtain ⟨o, ho, hxo, hc⟩ := hd
      have hl : lastWrite (P.grid N).fixes x ((P.grid N).N - 1) = some 'p' := by
        rw [show x = (P.grid N).N - 1 - o by omega]
        exact Grid.fixes_N1_p _ hD hP ho hc
      rw [hl, ite_eq_left]
      · rfl
      unfold Grid.fixCond at hc
      rw [show (P.grid N).N - 2 - o + 1 = x by omega,
        show (P.grid N).N - 2 - o + 2 = x + 1 by omega, hGN] at hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨by rw [show N - 1 - x = o by omega]; exact ho, hc⟩
    have hW := Grid.fixes_N1_W1 _ hD hP (x := x) (fun o ho => by
      by_cases h : x = (P.grid N).N - 1 - o
      · exact Or.inr fun hc => hd ⟨o, ho, by omega, hc⟩
      · exact Or.inl h)
    rw [hW, ite_eq_right (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rintro ⟨ho, hc⟩
      exact hd ⟨N - 1 - x, ho, by omega, by
        unfold Grid.fixCond
        rw [show (P.grid N).N - 2 - (N - 1 - x) + 1 = x by omega,
          show (P.grid N).N - 2 - (N - 1 - x) + 2 = x + 1 by omega, hGN]
        exact hc⟩)]
    have hbt : (P.grid N).base x ((P.grid N).N - 1) = 'P' := by
      unfold Grid.base
      rw [ite_eq_right (by omega), ite_eq_left rfl]
    by_cases hf : u % 6 = 0
    · have e4 : bgRegion (P.bottom + 12) P.ocdg L.R (5 % 6) (N - 1 - x) =
          (P.grid N).base (x - 1) (N - 2) := by
        rw [L.base_N2 (by omega) (by omega), show (5 : Int) % 6 = (x - 1 - 1) % 6 by omega,
          show N - 1 - x = N - 2 - (x - 1) by omega]
      have e5 : bgRegion (P.bottom + 12) P.ocdg L.R (1 % 6) (N - 3 - x) =
          (P.grid N).base (x + 1) (N - 2) := by
        rw [L.base_N2 (by omega) (by omega), show (1 : Int) % 6 = (x + 1 - 1) % 6 by omega,
          show N - 3 - x = N - 2 - (x + 1) by omega]
      rw [e4, e5]
      have hm : ((x - 1) / 6).toNat < (P.grid N).nf.toNat := by rw [hnf]; omega
      have hxm : x = 1 + 6 * (((x - 1) / 6).toNat : Int) := by omega
      by_cases hbb : (P.grid N).base (x - 1) (N - 2) = 'p' ∧
          (P.grid N).base (x + 1) (N - 2) = 'p'
      · rw [ite_eq_left ⟨hf, hbb⟩]
        have := Grid.fixW1_b (P.grid N) hm (by rw [← hxm, hGN]; exact hbb.1)
          (by rw [← hxm, hGN]; exact hbb.2)
        rw [← hxm] at this
        rw [this]
        rfl
      · rw [ite_eq_right (fun h => hbb h.2), Grid.fixW1_none _ (fun m _ hxm' => by
          by_cases h1 : (P.grid N).base (x - 1) ((P.grid N).N - 2) = 'p'
          · right
            intro h2
            exact hbb ⟨by rw [hGN] at h1; exact h1, by rw [hGN] at h2; exact h2⟩
          · exact Or.inl h1)]
        exact hbt
    · rw [ite_eq_right (fun h => hf h.1), Grid.fixW1_none _ (fun m _ hxm' => by omega)]
      exact hbt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hx0 : x = 0
  · subst hx0
    rw [L.far_cell hF (by omega) (Or.inr (by omega)),
      bandAt_nonfile (isFile_false (by omega)), L.stair_high (by omega)]
    simp only [Option.getD_none, Bool.false_eq_true, ite_false]
    have hl : (if N - 2 ≤ y then lastWrite (P.grid N).fixes 0 y else none) = none := by
      by_cases h2 : N - 2 ≤ y
      · rw [ite_eq_left h2, show y = (P.grid N).N - 2 by omega]
        exact Grid.fixes_N2_none _ hD hP fun o ho => Or.inl (by
          rcases L.diags_range ho with h | h <;> omega)
      · exact ite_eq_right h2
    rw [hl, Option.getD_none, L.base_col0 (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨-, h⟩, -⟩
        rcases L.diags_range h with h | h <;> omega)]
    unfold bgRegion
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [L.far_cell hF (by omega) (Or.inl hx0), L.band_top hx hx' hy (by omega) hk,
    L.stair_high (by omega), ← hu, htop]
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
  have e6 : bgRegion (P.bottom + 12) P.ocdg L.R (u % 6) (y - x) = (P.grid N).base x y := by
    rw [L.base_bg' (by omega) hx' (by omega) (by omega), hu]
  rw [e6]
  by_cases hband : u % 6 = 0 ∧ P.bottom + 12 + 21 * (L.R : Int) + 4 ≤ y - x ∧
      y - x ≤ P.ocdg - 15
  · rw [ite_eq_left hband, ite_eq_left hband]
    rfl
  rw [ite_eq_right hband, ite_eq_right hband]
  by_cases hB : u % 6 = 0 ∧ y - x = P.ocdg - 14
  · rw [ite_eq_left hB, ite_eq_left hB]
    rfl
  rw [ite_eq_right hB, ite_eq_right hB, Option.getD_none]
  by_cases hy2 : y = N - 2
  · subst hy2
    rw [ite_eq_left (Int.le_refl _)]
    have e3 : bgRegion (P.bottom + 12) P.ocdg L.R ((u - 1) % 6) (N - 1 - x) =
        (P.grid N).base (x - 1) (N - 2) := by
      rw [L.base_N2 (by omega) (by omega), show (u - 1) % 6 = (x - 1 - 1) % 6 by omega,
        show N - 1 - x = N - 2 - (x - 1) by omega]
    rw [e3]
    by_cases hd : ∃ o ∈ (P.grid N).diags, x = N - o ∧ ¬ (P.grid N).fixCond o
    · obtain ⟨o, ho, hxo, hc⟩ := hd
      have hl : lastWrite (P.grid N).fixes x (N - 2) = some 'P' := by
        rw [show x = (P.grid N).N - o by omega, show N - 2 = (P.grid N).N - 2 from rfl]
        exact Grid.fixes_N2_P _ hD hP ho hc
      rw [hl, ite_eq_left]
      · rfl
      unfold Grid.fixCond at hc
      rw [show (P.grid N).N - 2 - o + 1 = x - 1 by omega,
        show (P.grid N).N - 2 - o + 2 = x by omega, hGN] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨by omega, by rw [show N - x = o by omega]; exact ho⟩, ?_⟩
      by_cases h1 : (P.grid N).base (x - 1) (N - 2) = '.'
      · exact Or.inl (fun h => h h1)
      · right
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hc ⟨h1, Or.inl h⟩, fun h => hc ⟨h1, Or.inr h⟩⟩
    · have hl : lastWrite (P.grid N).fixes x (N - 2) = none := by
        rw [show N - 2 = (P.grid N).N - 2 from rfl]
        exact Grid.fixes_N2_none _ hD hP fun o ho => by
          by_cases h : x = (P.grid N).N - o
          · exact Or.inr (by
              by_cases hc : (P.grid N).fixCond o
              · exact hc
              · exact absurd ⟨o, ho, by omega, hc⟩ hd)
          · exact Or.inl h
      rw [hl, Option.getD_none, ite_eq_right]
      intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.or_eq_false_iff] at h
      obtain ⟨⟨-, ho⟩, h⟩ := h
      have hc : (P.grid N).fixCond (N - x) := by
        by_cases hc : (P.grid N).fixCond (N - x)
        · exact hc
        · exact absurd ⟨N - x, ho, by omega, hc⟩ hd
      unfold Grid.fixCond at hc
      rw [show (P.grid N).N - 2 - (N - x) + 1 = x - 1 by omega,
        show (P.grid N).N - 2 - (N - x) + 2 = x by omega, hGN] at hc
      rcases h with h | ⟨h1, h2⟩
      · exact h hc.1
      · rcases hc.2 with h' | h'
        · exact h1 h'
        · exact h2 h'
  · rw [ite_eq_right (by omega), Option.getD_none, ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

include L in
/-- **No piece on the board's top three rows can move**, left and right of White's king, from
    column 1 to the column left of the last file: the top edge is `tePic`. -/
theorem te_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 1 ≤ x) (hx' : x ≤ 6 * ((N + 2) / 6 - 1)) (hy : N - 3 ≤ y) (hy' : y ≤ N - 1)
    (hk : x < P.kx - 8 ∨ P.kx + 5 < x) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨s, hs1, hs2, hs⟩ := bg_shift (lo := P.bottom + 12) (ocdg := P.ocdg) (R := L.R)
    (by omega) (N - 1 - x)
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  obtain ⟨w, hw, hw6⟩ : ∃ w : Nat, N - 1 - x - s + 27 = (w : Int) ∧ w < 106 :=
    ⟨(N - 1 - x - s + 27).toNat, by omega, by omega⟩
  obtain ⟨j, hj, hj3⟩ : ∃ j : Nat, N - 1 - y = (j : Int) ∧ j < 3 :=
    ⟨(N - 1 - y).toNat, by omega, by omega⟩
  refine ⟨tePic (u : Int) ((w : Int) - 27) (j : Int), 0, 0,
    te_stuck f ⟨u, hu6⟩ ⟨w, hw6⟩ ⟨j, hj3⟩, fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell tePic
  rw [teCell_teV]
  by_cases hT : N ≤ y + dy
  · rw [ite_eq_left (by omega)]
    unfold teV
    rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    L.te_real (u := (u : Int) + (0 + dx)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), show N - 1 - (y + dy) = (j : Int) - (0 + dy) by omega]
  refine teV_congr (by omega) (fun u' d h5 h6 => ?_) (fun d h5 h6 => ?_) (fun d h5 h6 => ?_)
    (fun d h5 h6 => ?_)
  · have := (hs (N - 1 - (x + dx) + d) (by omega) (by omega)).1 (u' % 6) (by omega) (by omega)
    rw [this, show N - 1 - (x + dx) + d - s = (w : Int) - 27 - (0 + dx) + d by omega]
  · have := (hs (N - 1 - (x + dx) + d) (by omega) (by omega)).2.1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    rw [this, show N - 1 - (x + dx) + d - s = (w : Int) - 27 - (0 + dx) + d by omega]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · have := (hs (N - 1 - (x + dx) + d) (by omega) (by omega)).2.2.1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [this, show N - 1 - (x + dx) + d - s = (w : Int) - 27 - (0 + dx) + d by omega]
  · have := (hs (N - 1 - (x + dx) + d) (by omega) (by omega)).2.2.2.1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [show P.ocdg - 14 = P.ocdg - 14 from rfl, this,
      show N - 1 - (x + dx) + d - s = (w : Int) - 27 - (0 + dx) + d by omega]

include L in
/-- **At the board's edges**, three columns from the left or from the column left of the last
    file on, every square is far from the anchors. -/
theorem far_side {x y : Int} (hx : x ≤ 3 ∨ 6 * ((N + 2) / 6 - 1) ≤ x) : L.Far x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  refine ⟨Or.inl (by omega), fun f hf => ?_, fun i hi => ?_, fun q hq => ?_, fun cl hcl => ?_,
    fun a ha => ?_, fun cl hcl i hi _ => ?_⟩
  · have := L.file_mem hf
    omega
  · have := hrR i hi
    have := (L.rx_mod hi).2
    exact ⟨Or.inl (by omega), fun h => by omega⟩
  · obtain ⟨fx, hfx, i, hi, rfl⟩ := L.cisl q hq
    have := L.file_mem hfx
    simp only
    omega
  · have := L.c1clock cl hcl
    have := (L.clock_mod hcl).2
    omega
  · have := L.file_mem (L.turn_mem ha)
    omega
  · have := L.c1clock cl hcl
    have := (L.clock_mod hcl).2
    omega

include L in
/-- **The staircase left of every route**: a square that is not a file, left of the first
    route's file, from the region's bottom up to the highest route's diagonal. -/
theorem stair_left {x y : Int} (hx : 0 ≤ x) (hx' : x < L.rx 0) (hf : isFile N x = false)
    (hy : P.bottom ≤ y) (hy' : y ≤ N - 2) (ht : y - x ≤ P.top) : P.stairAt N x y = true := by
  have htop := L.top
  refine (L.stairAt_iff).mpr ⟨hy, hy', hx, hf, ?_⟩
  by_cases hi : (P.top - (y - x)) / 21 ≤ (L.R : Int)
  · refine ⟨((P.top - (y - x)) / 21).toNat, by omega, ?_, by omega, Or.inr (by omega)⟩
    have := L.rx_mono (Nat.zero_le (((P.top - (y - x)) / 21).toNat)) (by omega)
    omega
  · refine ⟨L.R, Nat.le_refl _, ?_, by omega, Or.inl rfl⟩
    have := L.rx_mono (Nat.zero_le L.R) (Nat.le_refl _)
    omega

include L in
/-- **The board's left edge** over the highest route's diagonal, under the top edge. -/
theorem cell_col0 {y : Int} (hy : P.top < y) (hy' : y ≤ N - 2) :
    (mkHalf N P).cell 0 y = if y = P.ocdg then '.' else if P.ocdg < y then 'P'
      else if P.ocdg - 9 ≤ y ∧ (P.ocdg - y) % 2 = 1 then 'p' else 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  rw [L.far_cell (L.far_side (Or.inl (by omega))) (by omega) (Or.inr (by omega)),
    bandAt_nonfile (isFile_false (by omega)),
    L.stairAt_false (fun i hi h1 h2 _ => by
      have := L.rx_mono (Nat.zero_le i) hi
      omega)]
  have hl : (if N - 2 ≤ y then lastWrite (P.grid N).fixes 0 y else none) = none := by
    by_cases h2 : N - 2 ≤ y
    · rw [ite_eq_left h2, show y = (P.grid N).N - 2 by show y = N - 2; omega]
      exact Grid.fixes_N2_none _ L.diags_D L.diags_pw fun o ho => Or.inl (by
        show (0 : Int) ≠ N - o
        rcases L.diags_range ho with h | h <;> omega)
    · exact ite_eq_right h2
  simp only [Bool.false_eq_true, ite_false]
  rw [hl, Option.getD_none, L.base_col0 hy hy']
  rfl

include L in
/-- **The board's left edge is White's wall**, from the region's bottom to the top, but at the
    coup de grace's diagonal and the black pawns under it. -/
theorem cell_col0_P {y : Int} (hy : P.bottom + 1 ≤ y) (hy' : y ≤ N - 1)
    (h : y < P.ocdg - 9 ∨ P.ocdg < y) : (mkHalf N P).cell 0 y = 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  by_cases h1 : y = N - 1
  · subst h1
    exact L.cell_corner
  by_cases h2 : P.top < y
  · rw [L.cell_col0 h2 (by omega), ite_eq_right (by omega)]
    rcases h with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left h]
  rw [L.far_cell (L.far_side (Or.inl (by omega))) (by omega) (Or.inr h1),
    bandAt_nonfile (isFile_false (by omega)),
    L.stair_left (Int.le_refl _) (by have := (L.rx_mod (Nat.zero_le L.R)).2; omega)
      (isFile_false (by omega)) (by omega) (by omega) (by omega)]
  rfl


include L in
/-- **File 1**, from the region's bottom to the top: its band, two rows longer than an inner
    file's, and White's pawn on the top row. -/
theorem cell_col1 {y : Int} (hy : P.bottom + 1 ≤ y) (hy' : y ≤ N - 1) :
    (mkHalf N P).cell 1 y = if P.top + 5 ≤ y ∧ y ≤ P.ocdg - 12 then 'P'
      else if y = P.ocdg - 11 then 'B' else if y = N - 1 then 'P' else '.' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hyb := L.shape.yb
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  have hs : P.stairAt N 1 y = false := by
    unfold Plan.stairAt
    rw [isFile_iff.mpr ⟨by omega, by omega, by omega⟩]
    simp
  rw [L.far_cell (L.far_side (Or.inl (by omega))) (by omega) (Or.inl (by omega)), hs]
  simp only [Bool.false_eq_true, ite_false]
  by_cases h1 : y = N - 1
  · subst h1
    rw [bandAt_top (G := P.grid N) (y := N - 1) rfl, Option.getD_none, ite_eq_left (by omega),
      show N - 1 = (P.grid N).N - 1 from rfl,
      Grid.fixes_N1_W1 _ L.diags_D L.diags_pw (fun o ho => Or.inl (by
        show (1 : Int) ≠ N - 1 - o
        rcases L.diags_range ho with h | h <;> omega)),
      Grid.fixW1_none _ (fun m _ hx => Or.inl (by
        rw [show (1 : Int) - 1 = 0 from rfl, hGN, L.base_col0 (by omega) (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        decide)),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    unfold Grid.base
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  rw [L.bandAt_one (by omega), ite_eq_right (show ¬ (y = N - 1) from h1)]
  have hbase : ((if N - 2 ≤ y then lastWrite (P.grid N).fixes 1 y else none).getD
      ((P.grid N).base 1 y)) = '.' := by
    have hl : (if N - 2 ≤ y then lastWrite (P.grid N).fixes 1 y else none) = none := by
      by_cases h2 : N - 2 ≤ y
      · rw [ite_eq_left h2, show y = (P.grid N).N - 2 by show y = N - 2; omega]
        exact Grid.fixes_N2_none _ L.diags_D L.diags_pw fun o ho => Or.inl (by
          show (1 : Int) ≠ N - o
          rcases L.diags_range ho with h | h <;> omega)
      · exact ite_eq_right h2
    rw [hl, Option.getD_none, L.base_bg' (by omega) (by omega) (by omega) (by omega)]
    unfold bgRegion
    rw [ite_eq_left (by omega)]
  by_cases h2 : P.top + 5 ≤ y ∧ y ≤ P.ocdg - 12
  · rw [ite_eq_left h2, ite_eq_left h2]
    rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : y = P.ocdg - 11
  · rw [ite_eq_left h3, ite_eq_left h3]
    rfl
  rw [ite_eq_right h3, ite_eq_right h3, Option.getD_none, hbase]

include L in
/-- **Right of the last file's left neighbour**: White's wall, the last file empty under the top
    row. -/
theorem cell_right {x y : Int} (hx : 6 * ((N + 2) / 6 - 1) ≤ x) (hx' : x ≤ N - 1)
    (hy : P.bottom + 1 ≤ y) (hy' : y ≤ N - 1) :
    (mkHalf N P).cell x y =
      if x = 6 * ((N + 2) / 6 - 1) + 1 ∧ y ≤ N - 2 then '.' else 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hyb := L.shape.yb
  have hsh := L.shape.ocdg
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  have hnf : (P.grid N).nf = (N + 2) / 6 := rfl
  have hband : P.bandAt (P.grid N) x y = none := by
    by_cases h : x = 6 * ((N + 2) / 6 - 1) + 1
    · rw [h]; exact L.bandAt_xl hy'
    · refine bandAt_nonfile ?_
      unfold isFile
      simp only [decide_eq_false_iff_not]
      show ¬ (1 ≤ x ∧ x < N - 2 ∧ x % 6 = 1)
      omega
  have hbP : ∀ x' y', 6 * ((N + 2) / 6 - 1) ≤ x' → x' ≤ N - 1 → P.bottom ≤ y' → y' ≤ N - 2 →
      (P.grid N).base x' y' = if x' = 6 * ((N + 2) / 6 - 1) + 1 then '.' else 'P' := by
    intro x' y' h0 h0' h1 h2
    by_cases h3 : x' = 6 * ((N + 2) / 6 - 1)
    · rw [L.base_bg' (by omega) (by omega) h1 h2, ite_eq_right (by omega)]
      exact bgRegion_below (by omega) (by omega) (by omega) (by omega)
    by_cases h4 : x' = 6 * ((N + 2) / 6 - 1) + 1
    · rw [L.base_bg' (by omega) (by omega) h1 h2, ite_eq_left h4]
      unfold bgRegion
      rw [ite_eq_left (by omega)]
    rw [L.base_right (by omega) h0' h1 (by omega), ite_eq_right h4]
  rw [L.far_cell (L.far_side (Or.inr hx)) (by omega) (Or.inl (by omega)), hband,
    L.stairAt_false (fun i hi h1 _ _ => by have := L.rx_mono hi (Nat.le_refl _); omega),
    Option.getD_none]
  simp only [Bool.false_eq_true, ite_false]
  by_cases h1 : y = N - 1
  · subst h1
    rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show N - 1 = (P.grid N).N - 1 from rfl,
      Grid.fixes_N1_W1 _ L.diags_D L.diags_pw (fun o ho => Or.inl (by
        show x ≠ N - 1 - o
        rcases L.diags_range ho with h | h <;> omega)),
      Grid.fixW1_none _ (fun m hm hx2 => Or.inl (by
        rw [hnf] at hm
        rw [hGN, show x - 1 = 6 * ((N + 2) / 6 - 1) by omega,
          hbP _ _ (by omega) (by omega) (by omega) (by omega), ite_eq_right (by omega)]
        decide))]
    unfold Grid.base
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  have hl : (if N - 2 ≤ y then lastWrite (P.grid N).fixes x y else none) = none := by
    by_cases h2 : N - 2 ≤ y
    · rw [ite_eq_left h2, show y = (P.grid N).N - 2 by show y = N - 2; omega]
      exact Grid.fixes_N2_none _ L.diags_D L.diags_pw fun o ho => Or.inl (by
        show x ≠ N - o
        rcases L.diags_range ho with h | h <;> omega)
    · exact ite_eq_right h2
  rw [hl, Option.getD_none, hbP x y hx hx' (by omega) (by omega)]
  by_cases h4 : x = 6 * ((N + 2) / 6 - 1) + 1
  · rw [ite_eq_left h4, ite_eq_left ⟨h4, by omega⟩]
  · rw [ite_eq_right h4, ite_eq_right (fun h => h4 h.1)]


include L in
/-- **No piece on the board's left edge can move** off the coup de grace's strip: White's wall
    with file 1 beside it (`gsPic`). -/
theorem gsl_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {y : Int} (hY : Y0 ≤ P.bottom)
    (hy : P.bottom + 2 ≤ y) (hy' : y ≤ N - 1) (hle : y < P.ocdg - 16 ∨ P.ocdg + 3 < y) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') 0 y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨fc, hfc, hcol⟩ : ∃ fc ∈ fileCols, ∀ dy : Int, -1 ≤ dy → dy ≤ 1 → y + dy ≤ N - 1 →
      (mkHalf N P).cell 1 (y + dy) = fc.toList.getD (dy + 1).toNat '.' := by
    rcases (show y + 1 ≤ P.top + 4 ∨ y = P.top + 4 ∨ y = P.top + 5 ∨
        (P.top + 6 ≤ y ∧ y ≤ P.ocdg - 17) ∨ (P.ocdg + 4 ≤ y ∧ y ≤ N - 3) ∨ y = N - 2 ∨
        y = N - 1 by omega) with h | h | h | h | h | h | h
    · refine ⟨"...", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨"..P", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨".PP", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨"PPP", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨"...", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨"..P", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · refine ⟨".P#", by decide, fun dy h1 h2 h3 => ?_⟩
      rw [L.cell_col1 (by omega) h3]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
  refine ⟨gsPic 5 fc true false (decide (y = N - 1)), 0, 0,
    gs_stuck f ⟨5, by decide⟩ fc hfc _ _ _, fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell gsPic
  simp only [Int.zero_add, decide_eq_true_eq, true_and, Bool.false_eq_true, false_and, false_or]
  by_cases hL : dx = -1
  · subst hL
    rw [ite_eq_left (Or.inl (by omega)), ite_eq_left (Or.inl rfl)]
  by_cases hT : y + dy = N
  · rw [ite_eq_left (by omega), ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h0 : dx = 0
  · subst h0
    rw [ite_eq_right (by decide), L.cell_col0_P (by omega) (by omega) (by omega)]
  · rw [show dx = 1 by omega, ite_eq_left (by decide)]
    exact hcol dy h3 h4 (by omega)

include L in
/-- **No piece right of the last file's left neighbour can move**: White's wall with the last
    file empty under the top row (`gsPic`). -/
theorem gsr_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 6 * ((N + 2) / 6 - 1) + 1 ≤ x) (hx' : x ≤ N - 1) (hy : P.bottom + 2 ≤ y)
    (hy' : y ≤ N - 1) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  let fc : String := if x ≤ 6 * ((N + 2) / 6 - 1) + 4 then
    (if y ≤ N - 3 then "..." else if y = N - 2 then "..P" else ".P#") else "PPP"
  have hfc : fc ∈ fileCols := by
    simp only [fc]
    split
    · split
      · decide
      · split <;> decide
    · decide
  refine ⟨gsPic u fc false (decide (x = N - 1)) (decide (y = N - 1)), 0, 0,
    gs_stuck f ⟨u, hu6⟩ fc hfc _ _ _, fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell gsPic
  simp only [Int.zero_add, decide_eq_true_eq, Bool.false_eq_true, false_and, false_or]
  by_cases hR : x + dx = N
  · rw [ite_eq_left (by omega), ite_eq_left (Or.inl ⟨by omega, by omega⟩)]
  by_cases hT : y + dy = N
  · rw [ite_eq_left (by omega), ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    L.cell_right (by omega) (by omega) (by omega) (by omega)]
  by_cases hf : ((u : Int) + dx) % 6 = 0
  · rw [ite_eq_left hf]
    by_cases hxl : x + dx = 6 * ((N + 2) / 6 - 1) + 1
    · simp only [fc]
      rw [ite_eq_left (c := x ≤ 6 * ((N + 2) / 6 - 1) + 4) (by omega)]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
        (repeat' split) <;> first | rfl | omega
    · simp only [fc]
      rw [ite_eq_right (fun h => hxl h.1), ite_eq_right (by omega)]
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right hf, ite_eq_right (by omega)]

include L in
/-- **No piece at the board's left edge on the coup de grace's strip can move**: column 0's
    black pawns and file 1's bishop (`lePic`). -/
theorem le_stuckAt (f : Bool) (Y0 : Int) (H' : Half) {x y : Int} (hY : Y0 ≤ P.bottom)
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (ht : P.ocdg - 16 ≤ y - x) (ht' : y - x ≤ P.ocdg + 3) :
    StuckAt f (frameCell N Y0 (mkHalf N P) H') x y := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hsh := L.shape.ocdg
  obtain ⟨i, rfl, hi3⟩ : ∃ i : Nat, x = (i : Int) ∧ i < 3 := ⟨x.toNat, by omega, by omega⟩
  obtain ⟨w, hw, hw20⟩ : ∃ w : Nat, y - (i : Int) - (P.ocdg - 16) = (w : Int) ∧ w < 20 :=
    ⟨(y - (i : Int) - (P.ocdg - 16)).toNat, by omega, by omega⟩
  refine ⟨lePic, (i : Int), 57 + (w : Int) + (i : Int), le_stuck f ⟨i, hi3⟩ ⟨w, hw20⟩,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell lePic
  by_cases hL : (i : Int) + dx < 0
  · rw [ite_eq_left (Or.inl hL), ite_eq_left hL]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hL]
  by_cases h0 : (i : Int) + dx = 0
  · rw [ite_eq_left h0, h0, L.cell_col0 (by omega) (by omega)]
    simp only [show 57 + (w : Int) + (i : Int) + dy = 73 ↔ y + dy = P.ocdg by omega,
      show 73 < 57 + (w : Int) + (i : Int) + dy ↔ P.ocdg < y + dy by omega,
      show 64 ≤ 57 + (w : Int) + (i : Int) + dy ∧ (73 - (57 + (w : Int) + (i : Int) + dy)) % 2 = 1
        ↔ P.ocdg - 9 ≤ y + dy ∧ (P.ocdg - (y + dy)) % 2 = 1 by omega]
  rw [ite_eq_right h0]
  by_cases h1' : (i : Int) + dx = 1
  · rw [ite_eq_left h1', h1', L.cell_col1 (by omega) (by omega), ite_eq_right (c := y + dy = N - 1)
      (by omega)]
    simp only [show 25 ≤ 57 + (w : Int) + (i : Int) + dy - 1 ∧
        57 + (w : Int) + (i : Int) + dy - 1 ≤ 60 ↔ P.top + 5 ≤ y + dy ∧ y + dy ≤ P.ocdg - 12 by
        omega,
      show 57 + (w : Int) + (i : Int) + dy - 1 = 61 ↔ y + dy = P.ocdg - 11 by omega]
  rw [ite_eq_right h1', L.plain_cell (L.far_side (Or.inl (by omega))) (by omega) (by omega),
    bandAt_nonfile (isFile_false (by omega)),
    L.stairAt_false (fun j hj _ h6 _ => by omega)]
  simp only [Option.getD_none, Bool.false_eq_true, ite_false]
  rw [L.base_bg' (by omega) (by omega) (by omega) (by omega), bgRegion_cdg hsh (by omega)]
  unfold mbg
  congr 1
  omega

end Lay

end LatticeChess.Instance

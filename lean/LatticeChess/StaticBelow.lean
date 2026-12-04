/-
  Lattice Chess N×N — The static lemma under the region
  =====================================================
  Under the crossing region a half holds only its controllers, their routes' and clocks' files
  and White's wall: the kings, the altars, the coup de grace's band and the routes' caps all
  stand higher up (`low_cell`). There the controllers' layer is, in each controller's 66
  columns, that controller's map alone (`ctrlAt_of`), and so are the channels (`channelAt_block`):
  the half looks like the controller's picture `routePic` (`StaticLow.lean`) with its routes'
  files emptied (`low_eq`), and right of the last controller like the plain wall.

  So no piece there outside the controllers' windows can move (`low_stuckAt`), in the half's own
  frame (`frameCell`: the other half under the seam, turned over): on the seam, White's wall
  over Black's (`seam_stuckAt`); around a clock route, its picture's box (`rt_stuckAt`); and
  elsewhere White's wall, whose files show the patterns `gs_stuck` knows (`gs_stuckAt_block`,
  checked in the kernel column by column, and `gs_stuckAt_beyond`).
-/
import LatticeChess.StaticLow
import LatticeChess.StaticLayout

namespace LatticeChess.Instance

open LatticeChess.Rules
open LatticeChess.Race (Side kOf QOK specOf_term)
open LatticeChess.G3 (CNF)

/-- A fold whose every step leaves its accumulator as it is. -/
theorem foldl_id {α β : Type} {f : β → α → β} : ∀ {l : List α} {init : β},
    (∀ a ∈ l, ∀ acc, f acc a = acc) → l.foldl f init = init
  | [], _, _ => rfl
  | a :: l, init, h => by
    rw [List.foldl_cons, h a (List.mem_cons_self ..),
      foldl_id fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem altar3_r : altar3.r = 6 := by decide
theorem altar4_r : altar4.r = 6 := by decide
theorem turnP_r : turnP.r = 7 := by decide

theorem kingAt_none {P : Plan} {N x y : Int} (h1 : y < P.kx + P.ocdg - 3) (h2 : y ≠ N - 1) :
    P.kingAt N x y = none := by
  unfold Plan.kingAt
  rw [Patch.cell_far (by rw [cdgCorner_r]; omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem altarLayer_none {P : Plan} {bs : List (List (Int × Int))} {x y : Int}
    (hf : ∀ fx ∈ P.file, 0 ≤ fx) (hb : ∀ l ∈ bs, ∀ q ∈ l, P.dA ≤ q.2) (hy : y + 7 < P.dA) :
    P.altarLayer bs x y = none := by
  unfold Plan.altarLayer
  refine foldl_id fun fb hfb acc => ?_
  have h0 := hf _ (List.of_mem_zip hfb).1
  have hq := hb _ (List.of_mem_zip hfb).2
  have hr : (if P.k = 4 then altar4 else altar3).r = 6 := by split <;> decide
  dsimp only
  rw [Patch.cell_far (by rw [turnP_r]; omega), ite_eq_right (by omega),
    Patch.cell_far (by rw [hr]; omega),
    ite_eq_right (by
      intro h
      have := hq _ (List.contains_iff_mem.mp h)
      simp only at this; omega),
    ite_eq_right (by omega)]
  rfl

/-- The seam under the coup de grace's diagonal lies at most ten rows under it. -/
theorem seamRow_ge0 {G : Grid} (hN : 1 ≤ G.N) (x o : Int) : o - 10 ≤ G.seamRow x 0 o := by
  unfold Grid.seamRow Grid.strip
  dsimp only
  have h6 : 0 ≤ G.nf := by unfold Grid.nf; omega
  repeat' split
  all_goals omega

theorem bandAt_none {P : Plan} {G : Grid} {x y : Int} (hN : 1 ≤ G.N) (hy : y < P.top + 5)
    (hy2 : y + 12 < P.ocdg) (hdA : P.top + 4 ≤ P.dA) : P.bandAt G x y = none := by
  unfold Plan.bandAt
  split
  · rename_i h
    have hx : 1 ≤ x := by
      have := h.1; unfold isFile at this; simp only [decide_eq_true_eq] at this; omega
    have h1 := seamRow_ge0 hN (x - 1) P.ocdg
    have h2 := seamRow_ge0 hN (x + 1) P.ocdg
    dsimp only
    have hfr : y < (if P.file.contains x = true then x + P.dA + 1 else x + P.top + 4) := by
      split <;> omega
    by_cases ht : P.turnFile.contains x = true
    · simp only [ht, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

theorem capLayer_none {caps : List (Route × Int)} {N x y : Int}
    (hc : ∀ rc ∈ caps, y + 3 < rc.1.x + rc.1.o) : capLayer caps N x y = none := by
  unfold capLayer
  refine foldl_id fun rc hrc acc => ?_
  have h := hc rc hrc
  dsimp only
  rw [Patch.cell_far (by rw [islandGate_r]; omega), ite_eq_right (by omega)]
  rfl

/-- Each altar's bishops stand under its exit, on or over the altars' row `dA`. -/
theorem bsOf_rows {P : Plan} {pre : Int → Int → Char} (hf : ∀ fx ∈ P.file, 0 ≤ fx) :
    ∀ l ∈ bsOf P pre, ∀ q ∈ l, P.dA ≤ q.2 := by
  have key : ∀ (fs : List Int) (acc : List (List (Int × Int))), (∀ fx ∈ fs, 0 ≤ fx) →
      (∀ l ∈ acc, ∀ q ∈ l, P.dA ≤ q.2) →
      ∀ l ∈ fs.foldl (fun acc fx =>
        let h := fx + P.dA
        let ex := Plan.exits fx h
        let g (x y : Int) : Char :=
          if ex.contains (x, y) then '.' else (P.altarLayer acc x y).getD (pre x y)
        acc ++ [ex.filterMap fun e => if g e.1 (e.2 - 1) = 'P' then some (e.1, e.2 - 1)
          else none]) acc, ∀ q ∈ l, P.dA ≤ q.2 := by
    intro fs
    induction fs with
    | nil => intro acc _ h; exact h
    | cons fx fs ih =>
      intro acc hfs hacc
      rw [List.foldl_cons]
      refine ih _ (fun f hf' => hfs f (List.mem_cons_of_mem _ hf')) ?_
      intro l hl q hq
      rcases List.mem_append.mp hl with hl | hl
      · exact hacc l hl q hq
      · rw [List.mem_singleton] at hl
        subst hl
        rw [List.mem_filterMap] at hq
        obtain ⟨e, he, hq⟩ := hq
        have h0 := hfs fx (List.mem_cons_self ..)
        unfold Plan.exits at he
        rw [List.mem_map] at he
        obtain ⟨t, -, rfl⟩ := he
        split at hq
        · rw [Option.some.injEq] at hq
          subst hq
          simp only
          omega
        · cases hq
  exact key P.file [] hf (by simp)

/-- The caps are the routes', in order. -/
theorem capsOf_mem {P : Plan} {N : Int} {pre : Int → Int → Char} :
    ∀ rc ∈ capsOf P N pre, rc.1 ∈ P.routes := by
  have key : ∀ (rs : List Route) (acc : List (Route × Int)), (∀ r ∈ rs, r ∈ P.routes) →
      (∀ rc ∈ acc, rc.1 ∈ P.routes) →
      ∀ rc ∈ rs.foldl (fun acc r =>
        let g (x y : Int) : Char := (capLayer acc N x y).getD (pre x y)
        let t := scanUp g r.x N (N.toNat + 1) (r.x + r.o + 4)
        acc ++ [(r, if N - 2 < t then N - 1 else t - 2)]) acc, rc.1 ∈ P.routes := by
    intro rs
    induction rs with
    | nil => intro acc _ h; exact h
    | cons r rs ih =>
      intro acc hrs hacc
      rw [List.foldl_cons]
      refine ih _ (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) ?_
      intro rc hrc
      rcases List.mem_append.mp hrc with h | h
      · exact hacc rc h
      · rw [List.mem_singleton] at h
        subst h
        exact hrs r (List.mem_cons_self ..)
  exact key P.routes [] (fun r hr => hr) (by simp)

/-- Under the region's islands, crossings and top edge, the region is its background. -/
theorem Grid.cell_low {G : Grid} {fx : List (Int × Int × Char)} {x y : Int} (h0 : 0 < y)
    (h2 : y < G.N - 2) (hs : ∀ q ∈ G.strict, y + 3 < q.2) (hi : ∀ q ∈ G.islands, y + 2 < q.2) :
    G.cell fx x y = G.base x y := by
  unfold Grid.cell
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    Patch.cellAny_far (fun q hq => Or.inr (by rw [strictP_r]; have := hs q hq; omega)),
    Patch.cellAny_far (fun q hq => Or.inr (by rw [islandP_r]; have := hi q hq; omega)),
    ite_eq_right (by omega)]
  rfl

/-- The seam under the lowest route's diagonal `lo`, in the strip of column `x`: ten rows under
    it at the board's left edge, at most six from the second strip on. -/
theorem seamRow_low {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) (hN : 8 ≤ G.N)
    {x : Int} (hx : 0 ≤ x) (hx' : x ≤ G.N - 1) :
    (2 ≤ x → lo - 6 ≤ G.seamRow x (1 + (R - 0)) (lo + 21 * (0 : Nat))) ∧
      (x ≤ 1 → G.seamRow x (1 + (R - 0)) (lo + 21 * (0 : Nat)) = lo - 10) := by
  have hb := below_cdg (ocdg := ocdg) (lo := lo) (hm := (Nat.zero_le R))
  rw [← hG.diags] at hb
  have hbelow : (if 1 + (R - 0) = 0 then lo + 21 * ((0 : Nat) : Int) - 21
      else G.diags.getD (1 + (R - 0) + 1) (G.diags.getLastD 0 - 21)) = lo - 21 := by
    rw [ite_eq_right (by omega), hb]; simp
  unfold Grid.seamRow Grid.strip Grid.nf
  dsimp only
  rw [hbelow]
  simp only [isFile, decide_eq_true_eq]
  constructor
  · intro h2
    repeat' split
    all_goals omega
  · intro h1
    repeat' split
    all_goals omega

/-- **The region's background under its bottom**: White's wall (but on a file at the bottom,
    where the next row up starts the seam's pattern), from the half's seam up to two rows over
    the region's bottom (`lo - 10`), across the whole board. -/
theorem at0_low {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) (hN : 8 ≤ G.N)
    (hlo : G.yb + 13 ≤ lo) {x y : Int} (hx : 0 ≤ x) (hx' : x ≤ G.N - 1) (hy' : y ≤ lo - 10)
    (h1 : x = 1 → y ≤ lo - 12) : G.at0 x y = 'P' := by
  have hoc := hG.ocdg
  have hsr := seamRow_low hG hN hx hx'
  unfold Grid.at0
  rw [hG.diags]
  have hc : ¬ ((ocdg :: progr lo (R + 1)).contains (y - x) = true ∧ G.yb + 3 ≤ y) := by
    rintro ⟨h, -⟩
    rw [List.contains_iff_mem, List.mem_cons, mem_progr] at h
    rcases h with h | ⟨m, -, h⟩ <;> omega
  rw [ite_eq_right hc, List.headD_cons, ite_eq_right (by omega),
    stripOf_cdg (m := 0) (Nat.zero_le R) (by omega) (Or.inl rfl)]
  dsimp only
  by_cases h2 : 2 ≤ x
  · have := hsr.1 h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [hsr.2 (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hr : y = lo - 10
    · rw [ite_eq_left hr, ite_eq_right (by omega)]
    rw [ite_eq_right hr]
    by_cases hr1 : y = lo - 10 - 1
    · rw [ite_eq_left hr1, ite_eq_right (by omega)]
    rw [ite_eq_right hr1]

/-- White's wall under the region, with the files ending on a bishop under its bottom row. -/
def lowBase (N bot x y : Int) : Char :=
  if isFile N x then (if bot ≤ y then '.' else if y = bot - 1 then 'B' else 'P') else 'P'

theorem base_low {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) (hN : 8 ≤ G.N)
    (hlo : G.yb + 13 ≤ lo) (hbot : G.bottom + 12 = lo) {x y : Int} (hx : 0 ≤ x)
    (hx' : x ≤ G.N - 1) (hy : G.yb < y) (hy' : y ≤ lo - 10) (hyN : y < G.N - 1) :
    G.base x y = lowBase G.N G.bottom x y := by
  unfold Grid.base lowBase
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hf : isFile G.N x = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    by_cases hb : G.bottom ≤ y
    · rw [ite_eq_left ⟨hb, by omega⟩, ite_eq_left hb]
    rw [ite_eq_right (by omega), ite_eq_right hb]
    by_cases hb1 : y = G.bottom - 1
    · rw [ite_eq_left hb1, ite_eq_left hb1]
    rw [ite_eq_right hb1, ite_eq_right hb1]
    exact at0_low hG hN hlo hx hx' hy' (fun _ => by omega)
  · rw [ite_eq_right hf, ite_eq_right hf]
    refine at0_low hG hN hlo hx hx' hy' (fun h1 => ?_)
    subst h1
    exact absurd (by unfold isFile; simp only [decide_eq_true_eq]; omega) hf

/-! ## A half of the board -/

/-- **A half of a QBF's board as `build` lays it out**: side `s`'s, with its seam at row `Y0` of
    its own frame, room under the seam for the other half's controllers and over the region for
    White's king, and the controllers well inside the board. -/
structure HalfOK (n : Nat) (φ : CNF) (s : Side) (Y0 N : Int) : Prop where
  qok : QOK n φ
  k4 : kOf φ ≤ 4
  y0 : (ctrlOf (kOf φ)).bottom + 59 ≤ Y0
  top : Y0 + (ctrlOf (kOf φ)).bottom + 59 ≤ N
  cols : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) + 80 ≤ N

section Half

variable {n : Nat} {φ : CNF}

theorem build_okB (H : QOK n φ) (hk : kOf φ ≤ 4) :
    HalfOK n φ .B (build n φ).Y0 (build n φ).N :=
  ⟨H, hk, build_Y0_ge _ rfl, build_N_ge _ rfl,
    Int.le_trans build_N_cols (by have := build_N_ge (n := n) (φ := φ) _ rfl
                                  have := ctrlOf_bottom (kOf φ); omega)⟩

theorem build_okW (H : QOK n φ) (hk : kOf φ ≤ 4) :
    HalfOK n φ .W ((build n φ).N - (build n φ).Y0) (build n φ).N := by
  have h1 := build_N_ge (n := n) (φ := φ) _ rfl
  have h2 := build_Y0_ge (n := n) (φ := φ) _ rfl
  have h3 := build_N_cols (n := n) (φ := φ)
  have h4 := ctrlOf_bottom (kOf φ)
  exact ⟨H, hk, by omega, by omega, by omega⟩

theorem termsOf_ne (s : Side) : termsOf n φ s ≠ [] := by
  cases s with
  | W => exact termsOf_W_ne
  | B =>
    have e : termsOf n φ .B = (LatticeChess.Race.wLoseJS n φ).map
        (LatticeChess.Race.pad (kOf φ) (4 * n + 1 + (kOf φ - 2))) := rfl
    rw [e]
    simp [LatticeChess.Race.wLoseJS]

/-- Every half has a route at least. -/
theorem routes_ne (H : QOK n φ) (s : Side) (Y0 : Int) :
    1 ≤ (planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)).routes.length := by
  obtain ⟨tm, htm⟩ := List.exists_mem_of_ne_nil _ (termsOf_ne (n := n) (φ := φ) s)
  obtain ⟨tm0, ok, he, -⟩ := specOf_term (t := 0) (c := 0) (w := .W) H s htm
  obtain ⟨v, hv⟩ := ok.pos
  have hl : (v, true) ∈ tm := by rw [he]; exact LatticeChess.Race.mem_pad hv
  obtain ⟨r, hr, -⟩ := termsOf_route H Y0 htm hl
  exact List.length_pos_of_mem hr

end Half

section Plan

variable {n : Nat} {φ : CNF} {s : Side} {Y0 N : Int}

-- The half's layout.
set_option hygiene false in
local notation "planOf" => planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)

theorem planOf_route_x {r : Route} (hr : r ∈ (planOf).routes) : 7 ≤ r.x := by
  obtain ⟨c, hc, h⟩ := planSide_route hr
  have := (mem_ctrlsOf hc).1
  rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega

theorem planOf_clock_x {cl : Clock} (hcl : cl ∈ (planOf).clocks) : 0 ≤ cl.x := by
  obtain ⟨c, hc, -, h, -⟩ := planSide_clock hcl
  have := (mem_ctrlsOf hc).1
  have h1 := zxOf_ge (ctrlOf (kOf φ)).NB
  have h2 := zxOf_ge (ctrlOf (kOf φ)).NW
  have e1 : (ctrlOf (kOf φ)).cornerB.1 = zxOf (ctrlOf (kOf φ)).NB := rfl
  have e2 : (ctrlOf (kOf φ)).cornerW.1 = zxOf (ctrlOf (kOf φ)).NW := rfl
  have e3 : (ctrlOf (kOf φ)).NB = 4 * (kOf φ : Int) + 1 := rfl
  have e4 : (ctrlOf (kOf φ)).NW = 4 * (kOf φ : Int) := rfl
  split at h <;> omega

/-- The region's rows in a half's frame. -/
theorem planOf_rows :
    (planOf).bottom = Y0 - 12 + (ctrlOf (kOf φ)).bottom ∧
      (planOf).bottom + 12 ≤ (planOf).top ∧
      (planOf).ocdg = (planOf).top + 52 ∧
      (planOf).dA = (planOf).top + 16 ∧
      4 ≤ (planOf).kx ∧ (planOf).Y0 = Y0 ∧ (planOf).base = Y0 - 12 :=
  ⟨planSide_bottom .., planSide_top_ge, planSide_ocdg .., rfl, planSide_kx.1, rfl, rfl⟩

/-- **Under the region, a half is its controllers' routes and channels on White's wall**: from
    its seam to two rows over the region's bottom, the layers over the staircase paint nothing,
    and the region there is its background (`lowBase`). -/
theorem low_cell (hh : HalfOK n φ s Y0 N) {x y : Int} (hx : 0 ≤ x) (hx' : x < N) (hy : Y0 ≤ y)
    (hy' : y ≤ (planOf).bottom + 2) :
    (mkHalf N planOf).cell x y =
      if (planOf).stairAt N x y then 'P'
      else if (planOf).channelAt x y then '.'
      else ((planOf).ctrlAt x y).getD (lowBase N (planOf).bottom x y) := by
  obtain ⟨hb, htop, hoc, hdA, hkx, hY0, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hc := ctrlOf_bottom (kOf φ)
  have h1 := hh.y0
  have h2 := hh.top
  have hfile : ∀ fx ∈ (planOf).file, 12 ≤ fx := fun fx h => (planSide_file h).2.1
  have hro : ∀ r ∈ (planOf).routes, (planOf).bottom + 12 ≤ r.o :=
    fun r hr => planSide_route_o hr
  unfold Half.cell mkHalf
  dsimp only
  have hGN : ((planOf).grid N).N = N := rfl
  rw [hGN, kingAt_none (N := N) (by omega) (by omega),
    altarLayer_none (fun fx h => by have := hfile fx h; omega) (bsOf_rows
      (fun fx h => by have := hfile fx h; omega)) (by omega)]
  show (planOf).upToBand _ _ _ x y = _
  unfold Plan.upToBand
  rw [bandAt_none (G := (planOf).grid N) (by show (1 : Int) ≤ N; omega) (by omega)
      (by omega) (by omega),
    capLayer_none (fun rc hrc => by
      have hr := capsOf_mem rc hrc
      have := planOf_route_x hr
      have := hro _ hr
      omega)]
  show (planOf).upToStairs _ _ x y = _
  unfold Plan.upToStairs
  -- the region is its background there
  obtain ⟨R, hR⟩ : ∃ R : Nat, (planOf).routes.length = R + 1 :=
    ⟨(planOf).routes.length - 1, by have := routes_ne hh.qok s Y0; omega⟩
  have hG := planSide_shape Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ) N hR
  have hcell : ((planOf).grid N).cell ((planOf).grid N).fixes x y =
      lowBase N (planOf).bottom x y := by
    rw [Grid.cell_low (G := (planOf).grid N) (by omega) (by show y < N - 2; omega)]
    · exact base_low (G := (planOf).grid N) hG (by show (8 : Int) ≤ N; omega)
        (by show Y0 - 1 + 13 ≤ _; omega) rfl hx (by show x ≤ N - 1; omega)
        (by show Y0 - 1 < y; omega) (by omega) (by show y < N - 1; omega)
    · intro q hq
      show y + 3 < q.2
      simp only [Plan.grid, List.mem_flatMap, List.mem_map, List.mem_filter] at hq
      obtain ⟨cl, hcl, r, ⟨hr, -⟩, rfl⟩ := hq
      have := planOf_clock_x hcl
      have := hro r hr
      simp only; omega
    · intro q hq
      show y + 2 < q.2
      simp only [Plan.grid, List.mem_append, List.mem_map] at hq
      rcases hq with ((⟨r, hr, rfl⟩ | hq) | ⟨cl, hcl, rfl⟩) | ⟨a, ha, rfl⟩
      · have := planOf_route_x hr
        have := hro r hr
        simp only; omega
      · obtain ⟨fx, hfx, r, hr, rfl⟩ := planSide_cisl
          (fun t ht l hl => termsOf_route hh.qok Y0 ht hl) hq
        have := hfile fx hfx
        have := hro r hr
        simp only; omega
      · have := planOf_clock_x hcl
        simp only; omega
      · have := hfile _ (planSide_turnFile ha)
        simp only; omega
  rw [hcell]
  rfl

end Plan

/-! ## The controllers' layer -/

theorem clockCorner_r : clockCorner.r = 4 := by decide
theorem lineExit_r : lineExit.r = 6 := by decide
theorem lineEntry0_r : lineEntry0.r = 5 := by decide
theorem lineEntry1_r : lineEntry1.r = 6 := by decide


/-- Black's clock route far right of its corner: White's wall or nothing. -/
theorem blackRouteAt_far {n sb zx top x y : Int} (hzx : zx + 5 < x) (hexit : sb + n + 6 < x)
    (hentry : sb + 6 < x) (_hdelay : n + sb - 5 < x - 11) (_hband : 2 * zx - 5 < 2 * x - 11) :
    blackRouteAt n sb zx top x y = none ∨ blackRouteAt n sb zx top x y = some 'P' := by
  unfold blackRouteAt
  have hE : (if sb % 2 = 0 then lineEntry0 else lineEntry1).r ≤ 6 := by split <;> decide
  dsimp only
  rw [Patch.cell_far (p := clockCorner) (by rw [clockCorner_r]; omega), ite_eq_right (by omega),
    Patch.cell_far (p := lineExit) (by rw [lineExit_r]; omega),
    Patch.cell_far (p := if sb % 2 = 0 then lineEntry0 else lineEntry1) (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
  split
  · rw [ite_eq_right (by omega)]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem orElse_none' {α : Type} (a : Option α) : (a <|> none) = a := by cases a <;> rfl

theorem ctrlOf4_zx : (ctrlOf 4).cornerB.1 = 55 := by decide
theorem ctrlOf4_NB : (ctrlOf 4).NB = 17 := by decide
theorem ctrlOf4_NW : (ctrlOf 4).NW = 16 := by decide
theorem ctrlOf4_bottom : (ctrlOf 4).bottom = 62 := by decide
theorem ctrlOf4_cornerB2 : (ctrlOf 4).cornerB.2 = 50 := by decide

/-- **A controller's map spills into the next one's first two columns** (terms of four
    literals), but only with White's wall (as the controller stands). -/
theorem ctrlMapAt_spill (flip constant clock : Bool) {xc yc : Int} (hx : 66 ≤ xc)
    (hx' : xc ≤ 67) : ctrlMapAt flip constant 4 clock xc yc = none ∨
      ctrlMapAt flip constant 4 clock xc yc = some (if flip then 'p' else 'P') := by
  unfold ctrlMapAt
  dsimp only
  have hw : ¬ (0 ≤ xc ∧ xc < 30 ∧ 0 ≤ yc ∧ yc < 30) := by omega
  rw [ctrlOf4_zx, ite_eq_right (by omega)]
  simp only [hw, ↓reduceIte, orElse_none']
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ctrlOf4_NB, show sbOf 17 = 28 by decide, show zxOf 17 = 55 by decide]
    exact blackRouteAt_far (by omega) (by omega) (by omega) (by omega) (by omega)
  | true =>
    simp only [↓reduceIte]
    rw [ctrlOf4_NW, show sbOf 16 = 27 by decide, show zxOf 16 = 55 by decide]
    unfold whiteRouteAt
    dsimp only
    rw [ite_eq_right (by omega)]
    rcases blackRouteAt_far (n := 16) (sb := 27) (zx := 55) (top := (ctrlOf 4).bottom - 10)
      (y := 15 - yc) (x := xc) (by omega) (by omega) (by omega) (by omega) (by omega) with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (by decide)

theorem ctrlOf3_zx : (ctrlOf 3).cornerB.1 = 49 := by decide

/-- What one controller paints over the region (`Plan.ctrlAt`'s step). -/
def ctrlPaint (P : Plan) (c : Ctrl) (x y : Int) : Option Char :=
  match ctrlMapAt c.flip c.constant P.k c.clock (x - c.X)
      (if c.flip then P.base + 23 - y else y - P.base) with
  | some p0 =>
    if (if c.flip then swap p0 else p0) = (if P.Y0 ≤ y then 'P' else 'p') then none
    else some (if c.flip then swap p0 else p0)
  | none => none

theorem ctrlAt_eq_fold (P : Plan) (x y : Int) :
    P.ctrlAt x y = P.ctrls.foldl (fun acc c => ctrlPaint P c x y <|> acc) none := by
  unfold Plan.ctrlAt
  congr 1
  funext acc c
  unfold ctrlPaint
  cases ctrlMapAt c.flip c.constant P.k c.clock (x - c.X)
      (if c.flip then P.base + 23 - y else y - P.base) with
  | none => rfl
  | some p0 =>
    dsimp only
    by_cases hc : (if c.flip then swap p0 else p0) = (if P.Y0 ≤ y then 'P' else 'p')
    · rw [ite_eq_left hc, ite_eq_left hc]; rfl
    · rw [ite_eq_right hc, ite_eq_right hc]; rfl

theorem ctrlMapAt_far {flip constant : Bool} {k : Nat} {clock : Bool} {xc yc : Int}
    (h : xc < 0 ∨ (ctrlOf k).cornerB.1 + 12 < xc) :
    ctrlMapAt flip constant k clock xc yc = none := by
  unfold ctrlMapAt
  dsimp only
  rw [ite_eq_left h]

/-- **A controller paints nothing outside its own 66 columns** over the region's side of the
    seam (with terms of three or four literals). -/
theorem ctrlPaint_far {P : Plan} {c : Ctrl} {x y : Int} (hk : P.k = 3 ∨ P.k = 4) (hy : P.Y0 ≤ y)
    (hx : x < c.X ∨ c.X + 66 ≤ x) : ctrlPaint P c x y = none := by
  unfold ctrlPaint
  rcases hk with hk | hk
  · rw [ctrlMapAt_far (by rw [hk, ctrlOf3_zx]; omega)]
  · by_cases hs : x - c.X = 66 ∨ x - c.X = 67
    · rw [hk]
      rcases ctrlMapAt_spill c.flip c.constant c.clock (xc := x - c.X)
        (yc := if c.flip then P.base + 23 - y else y - P.base) (by omega) (by omega) with h | h
      · rw [h]
      · rw [h]
        dsimp only
        rw [ite_eq_left (by cases c.flip <;> simp [hy] <;> decide)]
    · rw [ctrlMapAt_far (by rw [hk, ctrlOf4_zx]; omega)]

/-! ## The pieces under the region -/

theorem kOf_ge3 (φ : CNF) : 3 ≤ kOf φ := Nat.le_max_left _ _

theorem ctrlOf3_cornerW : (ctrlOf 3).cornerW.1 = 49 := by decide
theorem ctrlOf4_cornerW : (ctrlOf 4).cornerW.1 = 55 := by decide
theorem ctrlOf3_bottom : (ctrlOf 3).bottom = 56 := by decide

set_option maxRecDepth 100000 in
theorem ctrlFrame_low3 : ∀ flip clock : Bool, ∀ i : Fin 66, ∀ j : Fin 3,
    ctrlFrame flip 3 clock (i : Nat) ((j : Nat) + 56 : Int) = none ∨
      ctrlFrame flip 3 clock (i : Nat) ((j : Nat) + 56 : Int) = some 'P' := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ctrlFrame_low4 : ∀ flip clock : Bool, ∀ i : Fin 66, ∀ j : Fin 3,
    ctrlFrame flip 4 clock (i : Nat) ((j : Nat) + 62 : Int) = none ∨
      ctrlFrame flip 4 clock (i : Nat) ((j : Nat) + 62 : Int) = some 'P' := by
  decide +kernel

/-- Over the region's bottom a controller's map has nothing but White's pawns. -/
theorem ctrlFrame_low {k : Nat} (hk : k = 3 ∨ k = 4) (flip clock : Bool) {xc yc : Int}
    (hx : 0 ≤ xc) (hx' : xc < 66) (hy : (ctrlOf k).bottom ≤ yc)
    (hy' : yc ≤ (ctrlOf k).bottom + 2) :
    ctrlFrame flip k clock xc yc = none ∨ ctrlFrame flip k clock xc yc = some 'P' := by
  obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i := ⟨xc.toNat, by omega⟩
  rcases hk with rfl | rfl
  · rw [ctrlOf3_bottom] at hy hy'
    obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 56 := ⟨(yc - 56).toNat, by omega⟩
    exact ctrlFrame_low3 flip clock ⟨i, by omega⟩ ⟨j, by omega⟩
  · rw [ctrlOf4_bottom] at hy hy'
    obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 62 := ⟨(yc - 62).toNat, by omega⟩
    exact ctrlFrame_low4 flip clock ⟨i, by omega⟩ ⟨j, by omega⟩

/-- An unset constant's map differs from a variable's only on its two squares. -/
theorem ctrlMapAt_const {flip : Bool} {k : Nat} {clock : Bool} {xc ym : Int}
    (h : ¬ (10 ≤ xc ∧ xc ≤ 11 ∧ 11 ≤ ym ∧ ym ≤ 12)) :
    ctrlMapAt flip true k clock xc ym = ctrlMapAt flip false k clock xc ym := by
  unfold ctrlMapAt
  dsimp only
  rw [ite_eq_right (fun ⟨_, a, b⟩ => h (by omega) : ¬ ((true = true) ∧ xc = 11 ∧ ym = 12)),
    ite_eq_right (fun ⟨_, a, b⟩ => h (by omega) : ¬ ((true = true) ∧ xc = 10 ∧ ym = 11)),
    ite_eq_right (fun ⟨a, _⟩ => Bool.false_ne_true a : ¬ ((false = true) ∧ xc = 11 ∧ ym = 12)),
    ite_eq_right (fun ⟨a, _⟩ => Bool.false_ne_true a : ¬ ((false = true) ∧ xc = 10 ∧ ym = 11))]

/-- Each route a controller sends up starts at its file and stop. -/
theorem planSide_route_mem {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {c : Ctrl} (hc : c ∈ ctrls) :
    (c.rv = true → ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.x = c.X + 19 ∧
      r.stopY = (if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19)) ∧
    (c.rnotV = true → ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.x = c.X + 13 ∧
      r.stopY = (if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14)) ∧
    (c.rc = true → ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.x = c.X + 7 ∧
      r.stopY = (if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7)) := by
  have key : ∀ e ∈ ctrls.flatMap (fun c =>
      (if c.rv then [((c.X + 19, if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19,
        (c.idx, true)) : Int × Int × (Nat × Bool))] else []) ++
      (if c.rnotV then [(c.X + 13, if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14,
        (c.idx, false))] else []) ++
      (if c.rc then [(c.X + 7, if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7,
        (c.idx, true))] else [])),
      ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.x = e.1 ∧ r.stopY = e.2.1 := by
    intro e he
    have he' := (List.mem_mergeSort (le := fun a b => decide (a.1 ≤ b.1))).mpr he
    obtain ⟨i, hi⟩ := exists_mem_numbered (j := 0) he'
    simp only [planSide, List.mem_map]
    exact ⟨_, ⟨(e, i), hi, rfl⟩, rfl, rfl⟩
  refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · exact key (c.X + 19, if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19, (c.idx, true))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)
  · exact key (c.X + 13, if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14, (c.idx, false))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)
  · exact key (c.X + 7, if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7, (c.idx, true))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)

/-- A controller's channels, relative to its window's left edge and the half's `base`: the
    files of the routes it sends up, from over their stops up to the region, and its clock's
    square under the region. -/
def chanAt (c : Ctrl) (k : Nat) (xc yc : Int) : Bool :=
  (c.rv && decide (xc = 19 ∧ 19 < yc ∧ yc < (ctrlOf k).bottom)) ||
  (c.rnotV && decide (xc = 13 ∧ 14 < yc ∧ yc < (ctrlOf k).bottom)) ||
  (c.rc && decide (xc = 7 ∧ 16 < yc ∧ yc < (ctrlOf k).bottom)) ||
  (c.clock && decide (xc = (ctrlOf k).cornerB.1 ∧ yc = (ctrlOf k).bottom - 1))

set_option maxRecDepth 100000 in
/-- The seam's two rows of a controller's picture, from its window's right column on. -/
theorem route_seam3 : ∀ flip clock : Bool, ∀ i : Fin 38, ∀ j : Fin 2,
    routePic flip 3 clock ((i : Nat) + 28 : Int) ((j : Nat) + 12 : Int) = 'P' := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem route_seam4 : ∀ flip clock : Bool, ∀ i : Fin 38, ∀ j : Fin 2,
    routePic flip 4 clock ((i : Nat) + 28 : Int) ((j : Nat) + 12 : Int) = 'P' := by
  decide +kernel

/-- The seam's two rows on its window's left column. -/
theorem route_seam0 : ∀ flip clock : Bool, ∀ k : Fin 2, ∀ j : Fin 2,
    routePic flip ((k : Nat) + 3) clock 0 ((j : Nat) + 12 : Int) = 'P' := by
  decide +kernel

/-- **The seam's two rows of a controller's picture are White's wall** but in its window. -/
theorem routePic_seam {k : Nat} (hk : k = 3 ∨ k = 4) (flip clock : Bool) {xc yc : Int}
    (hx : xc = 0 ∨ 28 ≤ xc ∧ xc ≤ 65) (hy : 12 ≤ yc) (hy' : yc ≤ 13) :
    routePic flip k clock xc yc = 'P' := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 12 := ⟨(yc - 12).toNat, by omega⟩
  rcases hx with rfl | hx
  · rcases hk with rfl | rfl
    · exact route_seam0 flip clock ⟨0, by decide⟩ ⟨j, by omega⟩
    · exact route_seam0 flip clock ⟨1, by decide⟩ ⟨j, by omega⟩
  · obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i + 28 := ⟨(xc - 28).toNat, by omega⟩
    rcases hk with rfl | rfl
    · exact route_seam3 flip clock ⟨i, by omega⟩ ⟨j, by omega⟩
    · exact route_seam4 flip clock ⟨i, by omega⟩ ⟨j, by omega⟩

theorem ctrlOf_rows {k : Nat} (hk : k = 3 ∨ k = 4) :
    56 ≤ (ctrlOf k).bottom ∧ (ctrlOf k).bottom = (ctrlOf k).cornerB.1 + 7 ∧
      49 ≤ (ctrlOf k).cornerB.1 ∧ (ctrlOf k).cornerB.1 ≤ 55 ∧
      (ctrlOf k).cornerB.1 % 6 = 1 := by
  rcases hk with rfl | rfl <;> decide

/-- No channel reaches down to two rows over the seam. -/
theorem chanAt_low {c : Ctrl} {k : Nat} (hk : k = 3 ∨ k = 4) {xc yc : Int} (hy : yc ≤ 14) :
    chanAt c k xc yc = false := by
  have := ctrlOf_rows hk
  unfold chanAt
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> exact Or.inr (by omega)

/-- The channels lie on the files. -/
theorem chanAt_file {c : Ctrl} {k : Nat} (hk : k = 3 ∨ k = 4) {xc yc : Int}
    (h : chanAt c k xc yc = true) : xc % 6 = 1 := by
  have := ctrlOf_rows hk
  unfold chanAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The block a column lies in. -/
theorem ctrl_block {n : Nat} {φ : CNF} {s : Side} {x : Int} (hx : 0 ≤ x)
    (hx' : x < 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int)) :
    ∃ c ∈ ctrlsOf n φ s, c.X ≤ x ∧ x < c.X + 66 := by
  have hi : (x / 66).toNat < 4 * n + 1 + 2 * (kOf φ - 2) := by omega
  exact ⟨_, List.mem_of_getElem? (ctrlsOf_getElem? n φ s hi), by simp only; omega,
    by simp only; omega⟩

theorem stairAt_low {P : Plan} {N x y : Int} (hy : y < P.bottom) : P.stairAt N x y = false := by
  unfold Plan.stairAt
  rw [decide_eq_false (by omega : ¬ (P.bottom ≤ y ∧ y ≤ N - 2 ∧ 0 ≤ x))]
  rfl

theorem lowBase_low {N bot x y : Int} (hy : y < bot - 1) : lowBase N bot x y = 'P' := by
  unfold lowBase
  rw [ite_eq_right (by omega : ¬ bot ≤ y), ite_eq_right (by omega : ¬ y = bot - 1), ite_self]

/-- The box around a controller's clock route (`routeU3_stuck` and the others), relative to
    its window's left edge and the half's `base`. -/
def inBox (flip : Bool) (k : Nat) (xc yc : Int) : Bool :=
  let zx := (ctrlOf k).cornerB.1
  if flip then decide (19 ≤ xc ∧ xc ≤ zx + 3 ∧ 23 ≤ yc ∧ yc ≤ zx + 6)
  else decide (29 ≤ xc ∧ xc ≤ zx + 3 ∧ 17 ≤ yc ∧ yc ≤ zx - 1)

/-- **No piece in the box around a clock route can move**, in its controller's picture. -/
theorem routePic_stuck {k : Nat} (hk : k = 3 ∨ k = 4) (f flip clock : Bool)
    (hfc : flip = true → clock = true) {xc yc : Int} (hb : inBox flip k xc yc = true) :
    stuckN (picNb f (routePic flip k clock) xc yc) = true := by
  unfold inBox at hb
  have hr := ctrlOf_rows hk
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb
    obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i + 29 := ⟨(xc - 29).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 17 := ⟨(yc - 17).toNat, by omega⟩
    rcases hk with rfl | rfl
    · rw [ctrlOf3_zx] at hb
      exact routeU3_stuck f clock ⟨i, by omega⟩ ⟨j, by omega⟩
    · rw [ctrlOf4_zx] at hb
      exact routeU4_stuck f clock ⟨i, by omega⟩ ⟨j, by omega⟩
  | true =>
    obtain rfl := hfc rfl
    simp only [↓reduceIte, decide_eq_true_eq] at hb
    obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i + 19 := ⟨(xc - 19).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 23 := ⟨(yc - 23).toNat, by omega⟩
    rcases hk with rfl | rfl
    · rw [ctrlOf3_zx] at hb
      exact routeF3_stuck f ⟨i, by omega⟩ ⟨j, by omega⟩
    · rw [ctrlOf4_zx] at hb
      exact routeF4_stuck f ⟨i, by omega⟩ ⟨j, by omega⟩

/-- Around the box the only channel square is the clock's, under the region. -/
theorem chanAt_box {c : Ctrl} {k : Nat} (hk : k = 3 ∨ k = 4)
    (hfr : c.flip = true → c.rv = false ∧ c.rnotV = false) {xc yc dx dy : Int}
    (hb : inBox c.flip k xc yc = true) (_h1 : -1 ≤ dx) (_h2 : dx ≤ 1) (_h3 : -1 ≤ dy)
    (_h4 : dy ≤ 1) (h : chanAt c k (xc + dx) (yc + dy) = true) :
    c.clock = true ∧ xc + dx = (ctrlOf k).cornerB.1 ∧ yc + dy = (ctrlOf k).bottom - 1 := by
  have hr := ctrlOf_rows hk
  unfold inBox at hb
  unfold chanAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hf : c.flip with
  | false =>
    rw [hf] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb
    rcases h with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | h
    · omega
    · omega
    · omega
    · exact h
  | true =>
    rw [hf] at hb
    simp only [↓reduceIte, decide_eq_true_eq] at hb
    obtain ⟨hrv, hrn⟩ := hfr hf
    rcases h with ((⟨h, -⟩ | ⟨h, -⟩) | ⟨-, h⟩) | h
    · rw [hrv] at h; cases h
    · rw [hrn] at h; cases h
    · omega
    · exact h

/-- A half's view of the board in its own frame: its own cells from its seam `Y0` up, the
    other half's under it, turned over with the colours swapped, and `'#'` off the board. -/
def frameCell (N Y0 : Int) (H H' : Half) (x y : Int) : Char :=
  if x < 0 ∨ N ≤ x ∨ y < 0 ∨ N ≤ y then '#'
  else if y < Y0 then swap (H'.cell x (N - 1 - y)) else H.cell x y

/-- No piece on the square `(x, y)` of a half's frame `F` can move: its 3 × 3 square is that of
    a picture around a square whose piece `stuckN` passes. -/
def StuckAt (f : Bool) (F : Int → Int → Char) (x y : Int) : Prop :=
  ∃ (pic : Int → Int → Char) (cx cy : Int), stuckN (picNb f pic cx cy) = true ∧
    ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      F (x + dx) (y + dy) = pic (cx + dx) (cy + dy)

/-- A controller's window, relative to its left edge and the half's `base`, over the seam: up
    to its top row in a controller that stands as found, to row 23 in one turned over. -/
def inWin (flip : Bool) (xc yc : Int) : Bool :=
  decide (xc ≤ 29 ∧ yc ≤ (if flip then 23 else 29))

/-- The wall under the region with a controller's channels, relative to its window's left
    edge and the half's `base`. -/
def lowCh (c : Ctrl) (k : Nat) (xc yc : Int) : Char :=
  if chanAt c k xc yc then '.' else lowClock c.flip k c.clock xc yc

/-- Three squares of a file, from the bottom, show one of `fileCols`' patterns. -/
def colOK (a b c : Char) : Bool := fileCols.any fun fc => fc.toList == [a, b, c]

/-- The file in the 3 × 3 square around `(xc, yc)` of the wall with a controller's channels
    shows one of `fileCols`' patterns (if a file passes through it). -/
def gsColOK (c : Ctrl) (k : Nat) (xc yc : Int) : Bool :=
  let u := (xc - 1) % 6
  let fdx : Int := if u = 0 then 0 else if u = 1 then -1 else if u = 5 then 1 else 7
  fdx == 7 || colOK (lowCh c k (xc + fdx) (yc - 1)) (lowCh c k (xc + fdx) yc)
    (lowCh c k (xc + fdx) (yc + 1))

set_option maxRecDepth 100000 in
/-- **Outside a controller's window and its route's box, under the region, each file shows
    one of `fileCols`' patterns**, terms of three literals. -/
theorem gs_low3 : ∀ flip clock rv rnotV rc : Bool, ∀ i : Fin 66, ∀ j : Fin 45,
    (flip = true → clock = true ∧ rv = false ∧ rnotV = false) → (flip = false → rc = false) →
    inWin flip (i : Nat) ((j : Nat) + 13 : Int) = false →
    inBox flip 3 (i : Nat) ((j : Nat) + 13 : Int) = false →
    gsColOK ⟨0, 0, flip, false, rv, rnotV, rc, clock⟩ 3 (i : Nat) ((j : Nat) + 13 : Int) =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The same, terms of four literals. -/
theorem gs_low4 : ∀ flip clock rv rnotV rc : Bool, ∀ i : Fin 66, ∀ j : Fin 51,
    (flip = true → clock = true ∧ rv = false ∧ rnotV = false) → (flip = false → rc = false) →
    inWin flip (i : Nat) ((j : Nat) + 13 : Int) = false →
    inBox flip 4 (i : Nat) ((j : Nat) + 13 : Int) = false →
    gsColOK ⟨0, 0, flip, false, rv, rnotV, rc, clock⟩ 4 (i : Nat) ((j : Nat) + 13 : Int) =
      true := by
  decide +kernel

/-- Outside its window's core and its route's box a controller's picture is the wall with its
    clock's file. -/
theorem routePic_wall {k : Nat} (hk : k = 3 ∨ k = 4) (flip clock : Bool)
    (hfc : flip = true → clock = true) {xc yc : Int} (hx : 0 ≤ xc) (hx' : xc ≤ 65)
    (hy : 12 ≤ yc) (hy' : yc ≤ (ctrlOf k).bottom + 2) (hw : winCore flip xc yc = false)
    (hb : boxIn flip k xc yc = false) :
    routePic flip k clock xc yc = lowClock flip k clock xc yc := by
  obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i := ⟨xc.toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 12 := ⟨(yc - 12).toNat, by omega⟩
  rcases hk with rfl | rfl
  · rw [ctrlOf3_bottom] at hy'
    exact route3_wall flip clock ⟨i, by omega⟩ ⟨j, by omega⟩ hw hb hfc
  · rw [ctrlOf4_bottom] at hy'
    exact route4_wall flip clock ⟨i, by omega⟩ ⟨j, by omega⟩ hw hb hfc

/-- Off the files the wall with a controller's channels is White's pawns. -/
theorem lowCh_nonfile {c : Ctrl} {k : Nat} (hk : k = 3 ∨ k = 4) {xc yc : Int}
    (h : xc % 6 ≠ 1) : lowCh c k xc yc = 'P' := by
  have hr := ctrlOf_rows hk
  unfold lowCh
  rw [ite_eq_right (fun e => h (chanAt_file hk e))]
  unfold lowClock lowWall
  dsimp only
  have h1 : ¬ (c.clock = true ∧ xc = (ctrlOf k).cornerB.1 ∧
      (if c.flip = true then (ctrlOf k).cornerB.1 + 3 else (ctrlOf k).cornerB.1 - 5) < yc) :=
    fun e => h (by have := e.2.1; omega)
  rw [ite_eq_right h1, ite_eq_right (fun e => h e.1), ite_eq_right (fun e => h e.1)]

theorem gsColOK_of {k : Nat} (hk : k = 3 ∨ k = 4) {c : Ctrl}
    (hfc : c.flip = true → c.clock = true)
    (hfr : c.flip = true → c.rv = false ∧ c.rnotV = false) (hrc : c.flip = false → c.rc = false)
    {xc yc : Int} (hx : 0 ≤ xc) (hx' : xc ≤ 65) (hy : 13 ≤ yc)
    (hy' : yc ≤ (ctrlOf k).bottom + 1) (hw : inWin c.flip xc yc = false)
    (hb : inBox c.flip k xc yc = false) : gsColOK c k xc yc = true := by
  obtain ⟨idx, X, flip, constant, rv, rnotV, rc, clock⟩ := c
  obtain ⟨i, rfl⟩ : ∃ i : Nat, xc = i := ⟨xc.toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Nat, yc = j + 13 := ⟨(yc - 13).toNat, by omega⟩
  have h1 : flip = true → clock = true ∧ rv = false ∧ rnotV = false := fun h => ⟨hfc h, hfr h⟩
  rcases hk with rfl | rfl
  · rw [ctrlOf3_bottom] at hy'
    exact gs_low3 flip clock rv rnotV rc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 hrc hw hb
  · rw [ctrlOf4_bottom] at hy'
    exact gs_low4 flip clock rv rnotV rc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 hrc hw hb

theorem gsColOK_sem {c : Ctrl} {k : Nat} {xc yc : Int} (h : gsColOK c k xc yc = true) :
    (∀ dx : Int, -1 ≤ dx → dx ≤ 1 → (xc + dx) % 6 ≠ 1) ∨
      ∃ fdx : Int, -1 ≤ fdx ∧ fdx ≤ 1 ∧ (xc + fdx) % 6 = 1 ∧
        colOK (lowCh c k (xc + fdx) (yc - 1)) (lowCh c k (xc + fdx) yc)
          (lowCh c k (xc + fdx) (yc + 1)) = true := by
  unfold gsColOK at h
  dsimp only at h
  by_cases h0 : (xc - 1) % 6 = 0
  · rw [ite_eq_left h0, show ((0 : Int) == 7) = false by decide, Bool.false_or] at h
    exact Or.inr ⟨0, by omega, by omega, by omega, h⟩
  rw [ite_eq_right h0] at h
  by_cases h1 : (xc - 1) % 6 = 1
  · rw [ite_eq_left h1, show ((-1 : Int) == 7) = false by decide, Bool.false_or] at h
    exact Or.inr ⟨-1, by omega, by omega, by omega, h⟩
  rw [ite_eq_right h1] at h
  by_cases h5 : (xc - 1) % 6 = 5
  · rw [ite_eq_left h5, show ((1 : Int) == 7) = false by decide, Bool.false_or] at h
    exact Or.inr ⟨1, by omega, by omega, by omega, h⟩
  · exact Or.inl fun dx _ _ => by omega

theorem colOK_sem {a b c : Char} (h : colOK a b c = true) :
    ∃ fc ∈ fileCols, fc.toList = [a, b, c] := by
  unfold colOK at h
  obtain ⟨fc, hfc, he⟩ := List.any_eq_true.mp h
  exact ⟨fc, hfc, beq_iff_eq.mp he⟩

theorem getD3 (l : Int → Char) (y : Int) {dy : Int} (h3 : -1 ≤ dy) (h4 : dy ≤ 1) :
    [l (y - 1), l y, l (y + 1)].getD (dy + 1).toNat '.' = l (y + dy) := by
  obtain rfl | rfl | rfl : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
  · rw [show y + -1 = y - 1 by omega]; rfl
  · rw [Int.add_zero]; rfl
  · rfl

/-- A file of White's wall under the region: empty from the region's bottom `b` up, its
    bishop under it. -/
def wallFile (b t : Int) : Char := if b ≤ t then '.' else if t = b - 1 then 'B' else 'P'

theorem wallFile_col (b y : Int) :
    ∃ fc ∈ fileCols, fc.toList = [wallFile b (y - 1), wallFile b y, wallFile b (y + 1)] := by
  have hi : ∀ t, b ≤ t → wallFile b t = '.' := fun t h => by
    unfold wallFile; rw [ite_eq_left h]
  have hb : ∀ t, t = b - 1 → wallFile b t = 'B' := fun t h => by
    unfold wallFile; rw [ite_eq_right (by omega), ite_eq_left h]
  have hl : ∀ t, t < b - 1 → wallFile b t = 'P' := fun t h => by
    unfold wallFile; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h1 : b ≤ y - 1
  · rw [hi _ h1, hi y (by omega), hi _ (by omega)]
    exact ⟨"...", by decide, by decide⟩
  by_cases h2 : b ≤ y
  · rw [hb _ (by omega), hi y h2, hi _ (by omega)]
    exact ⟨"B..", by decide, by decide⟩
  by_cases h3 : b ≤ y + 1
  · rw [hl _ (by omega), hb y (by omega), hi _ h3]
    exact ⟨"PB.", by decide, by decide⟩
  by_cases h4 : y + 1 = b - 1
  · rw [hl _ (by omega), hl y (by omega), hb _ h4]
    exact ⟨"PPB", by decide, by decide⟩
  · rw [hl _ (by omega), hl y (by omega), hl _ (by omega)]
    exact ⟨"PPP", by decide, by decide⟩

theorem lowBase_col (N bot xf y : Int) : ∃ fc ∈ fileCols,
    fc.toList = [lowBase N bot xf (y - 1), lowBase N bot xf y, lowBase N bot xf (y + 1)] := by
  have e : ∀ t, lowBase N bot xf t = if isFile N xf then wallFile bot t else 'P' :=
    fun _ => rfl
  rw [e, e, e]
  by_cases hf : isFile N xf = true
  · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hf]
    exact wallFile_col bot y
  · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right hf]
    exact ⟨"PPP", by decide, by decide⟩

section Plan

variable {n : Nat} {φ : CNF} {s s' : Side} {Y0 N : Int}

set_option hygiene false in
local notation "planOf" => planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)

set_option hygiene false in
local notation "planOth" => planSide (N - Y0) (ctrlsOf n φ s') (termsOf n φ s') (kOf φ)

theorem kOf_34 (hh : HalfOK n φ s Y0 N) : kOf φ = 3 ∨ kOf φ = 4 := by
  have := kOf_ge3 φ; have := hh.k4; omega

/-- **In a controller's 66 columns the controllers' layer is that controller's alone.** -/
theorem ctrlAt_of (hh : HalfOK n φ s Y0 N) {c : Ctrl} (hc : c ∈ ctrlsOf n φ s) {x y : Int}
    (hx : c.X ≤ x) (hx' : x < c.X + 66) (hy : Y0 ≤ y) :
    (planOf).ctrlAt x y = ctrlPaint planOf c x y := by
  rw [ctrlAt_eq_fold, planSide_ctrls]
  refine foldl_orElse_one hc (fun c' hc' hne => ?_)
  have h1 := (mem_ctrlsOf hc).1
  have h2 := (mem_ctrlsOf hc').1
  have hi : c'.idx ≠ c.idx := fun e => hne (ctrlsOf_idx_inj hc' hc e)
  apply ctrlPaint_far (by rw [planSide_k]; exact kOf_34 hh) (by rw [planSide_Y0]; exact hy)
  omega

/-- Right of the last controller the controllers' layer is empty. -/
theorem ctrlAt_beyond (hh : HalfOK n φ s Y0 N) {x y : Int}
    (hx : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) ≤ x) (hy : Y0 ≤ y) :
    (planOf).ctrlAt x y = none := by
  rw [ctrlAt_eq_fold, planSide_ctrls]
  refine foldl_orElse_none fun c hc => ?_
  have h1 := (mem_ctrlsOf hc).1
  have h2 := (mem_ctrlsOf hc).2.1
  apply ctrlPaint_far (by rw [planSide_k]; exact kOf_34 hh) (by rw [planSide_Y0]; exact hy)
  omega

theorem zx_eq {k : Nat} (hk : k = 3 ∨ k = 4) : (ctrlOf k).cornerW.1 = (ctrlOf k).cornerB.1 := by
  rcases hk with rfl | rfl <;> decide

/-- **Under the region a half is, in each controller's 66 columns, the controller's picture
    with its routes' and clock's files emptied** (away from an unset constant's squares). -/
theorem low_eq (hh : HalfOK n φ s Y0 N) {c : Ctrl} (hc : c ∈ ctrlsOf n φ s) {x y : Int}
    (hx : c.X ≤ x) (hx' : x < c.X + 66) (hy : Y0 ≤ y) (hy' : y ≤ (planOf).bottom + 2)
    (hcon : c.constant = true →
      ¬ (10 ≤ x - c.X ∧ x - c.X ≤ 11 ∧ 11 ≤ y - (Y0 - 12) ∧ y - (Y0 - 12) ≤ 12)) :
    (mkHalf N planOf).cell x y = if (planOf).channelAt x y then '.'
      else routePic c.flip (kOf φ) c.clock (x - c.X) (y - (Y0 - 12)) := by
  obtain ⟨hX, hidx, -, -, -, -⟩ := mem_ctrlsOf hc
  have hcols := hh.cols
  have hk := kOf_34 hh
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hxN : x < N - 80 := by omega
  rw [low_cell hh (by omega) (by omega) hy hy', ctrlAt_of hh hc hx hx' hy]
  have hfile : isFile N x = true ↔ (x - c.X) % 6 = 1 := by
    simp only [isFile, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hbase : lowBase N (planOf).bottom x y = lowWall (kOf φ) (x - c.X) (y - (Y0 - 12)) := by
    unfold lowBase lowWall
    rw [hbot]
    by_cases hf : isFile N x = true
    · rw [ite_eq_left hf]
      have := hfile.mp hf
      repeat' split
      all_goals first | rfl | omega
    · rw [ite_eq_right hf]
      have : ¬ (x - c.X) % 6 = 1 := fun h => hf (hfile.mpr h)
      repeat' split
      all_goals first | rfl | omega
  by_cases hst : (planOf).stairAt N x y = true
  · rw [ite_eq_left hst]
    have hst' := hst
    simp only [Plan.stairAt, isFile, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hst'
    obtain ⟨⟨⟨hb1, -, -⟩, hnf⟩, -⟩ := hst'
    have hch : ¬ (planOf).channelAt x y = true := by
      unfold Plan.channelAt
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists,
        not_and]
      constructor <;> intros <;> omega
    rw [ite_eq_right hch]
    unfold routePic
    have hnc : ¬ (c.clock = true ∧ x - c.X = (ctrlOf (kOf φ)).cornerB.1 ∧
        y - (Y0 - 12) = (ctrlOf (kOf φ)).bottom - 1) := fun ⟨_, _, h⟩ => by omega
    rw [ite_eq_right hnc]
    have hw : lowWall (kOf φ) (x - c.X) (y - (Y0 - 12)) = 'P' := by
      unfold lowWall
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases ctrlFrame_low hk c.flip c.clock (xc := x - c.X) (yc := y - (Y0 - 12)) (by omega)
      (by omega) (by omega) (by omega) with h | h <;> simp only [h, hw, ite_self]
  · rw [ite_eq_right hst]
    by_cases hch : (planOf).channelAt x y = true
    · rw [ite_eq_left hch, ite_eq_left hch]
    · rw [ite_eq_right hch, ite_eq_right hch]
      have hnc : ¬ (c.clock = true ∧ x - c.X = (ctrlOf (kOf φ)).cornerB.1 ∧
          y - (Y0 - 12) = (ctrlOf (kOf φ)).bottom - 1) := by
        rintro ⟨hcl, h1, h2⟩
        apply hch
        obtain ⟨cl, hcl', hclx⟩ := planSide_clock_of (Y0 := Y0) (terms := termsOf n φ s)
          (k := kOf φ) hc hcl
        rw [zx_eq hk, ite_self] at hclx
        unfold Plan.channelAt
        rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
        exact Or.inr ⟨cl, hcl', by simp only [decide_eq_true_eq]; omega⟩
      unfold routePic
      rw [ite_eq_right hnc]
      unfold ctrlPaint ctrlFrame
      rw [planSide_k, planSide_base, planSide_Y0, ite_eq_left hy]
      have e : (if c.flip then Y0 - 12 + 23 - y else y - (Y0 - 12)) =
          (if c.flip then 23 - (y - (Y0 - 12)) else y - (Y0 - 12)) := by
        by_cases hf : c.flip = true
        · rw [ite_eq_left hf, ite_eq_left hf]; omega
        · rw [ite_eq_right hf, ite_eq_right hf]
      rw [e]
      have hconst : ctrlMapAt c.flip c.constant (kOf φ) c.clock (x - c.X)
            (if c.flip then 23 - (y - (Y0 - 12)) else y - (Y0 - 12)) =
          ctrlMapAt c.flip false (kOf φ) c.clock (x - c.X)
            (if c.flip then 23 - (y - (Y0 - 12)) else y - (Y0 - 12)) := by
        cases hcst : c.constant with
        | false => rfl
        | true =>
          apply ctrlMapAt_const
          intro h
          apply hcon hcst
          by_cases hf : c.flip = true
          · rw [ite_eq_left hf] at h; omega
          · rw [ite_eq_right hf] at h; omega
      rw [hconst, hbase]
      cases ctrlMapAt c.flip false (kOf φ) c.clock (x - c.X)
          (if c.flip then 23 - (y - (Y0 - 12)) else y - (Y0 - 12)) with
      | none => rfl
      | some p0 =>
        dsimp only [Option.map]
        by_cases hp : (if c.flip then swap p0 else p0) = 'P'
        · rw [ite_eq_left hp, ite_eq_left hp]; rfl
        · rw [ite_eq_right hp, ite_eq_right hp]; rfl

/-- **In a controller's 66 columns the channels are that controller's.** -/
theorem channelAt_block (hh : HalfOK n φ s Y0 N) {c : Ctrl} (hc : c ∈ ctrlsOf n φ s)
    {x y : Int} (hx : c.X ≤ x) (hx' : x < c.X + 66) :
    (planOf).channelAt x y = chanAt c (kOf φ) (x - c.X) (y - (Y0 - 12)) := by
  obtain ⟨hX, -, -, hfr, hfc, -⟩ := mem_ctrlsOf hc
  have hk := kOf_34 hh
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have same : ∀ c' ∈ ctrlsOf n φ s, c'.X ≤ x → x < c'.X + 66 → c' = c := by
    intro c' hc' h1 h2
    have := (mem_ctrlsOf hc').1
    exact ctrlsOf_idx_inj hc' hc (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [Plan.channelAt, chanAt, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨r, hr, hrx, hr1, hr2⟩ | ⟨cl, hcl, hclx, hcly⟩)
    · obtain ⟨c', hc', h⟩ := planSide_route hr
      have hX' := (mem_ctrlsOf hc').1
      rcases h with ⟨hv, h1, -, h2⟩ | ⟨hv, h1, -, h2⟩ | ⟨hv, h1, -, h2⟩
      · obtain rfl := same c' hc' (by omega) (by omega)
        have hf : c'.flip = false := by
          cases hf : c'.flip
          · rfl
          · rw [(hfr hf).1] at hv; cases hv
        rw [hf, ite_eq_right (by decide)] at h2
        exact Or.inl (Or.inl (Or.inl ⟨hv, by omega, by omega, by omega⟩))
      · obtain rfl := same c' hc' (by omega) (by omega)
        have hf : c'.flip = false := by
          cases hf : c'.flip
          · rfl
          · rw [(hfr hf).2] at hv; cases hv
        rw [hf, ite_eq_right (by decide)] at h2
        exact Or.inl (Or.inl (Or.inr ⟨hv, by omega, by omega, by omega⟩))
      · obtain rfl := same c' hc' (by omega) (by omega)
        have hf : c'.flip = true := by
          cases hf : c'.flip
          · rw [hfc hf] at hv; cases hv
          · rfl
        rw [hf, ite_eq_left rfl] at h2
        exact Or.inl (Or.inr ⟨hv, by omega, by omega, by omega⟩)
    · obtain ⟨c', hc', hk', h1, -⟩ := planSide_clock hcl
      rw [zx_eq hk, ite_self] at h1
      have hX' := (mem_ctrlsOf hc').1
      have : (ctrlOf (kOf φ)).cornerB.1 ≤ 55 := by rcases hk with h | h <;> rw [h] <;> decide
      have : 0 ≤ (ctrlOf (kOf φ)).cornerB.1 := by rcases hk with h | h <;> rw [h] <;> decide
      obtain rfl := same c' hc' (by omega) (by omega)
      exact Or.inr ⟨hk', by omega, by omega⟩
  · rintro (((⟨hv, h1, h2, h3⟩ | ⟨hv, h1, h2, h3⟩) | ⟨hv, h1, h2, h3⟩) | ⟨hv, h1, h2⟩)
    · obtain ⟨r, hr, hrx, hrs⟩ := (planSide_route_mem (Y0 := Y0) (terms := termsOf n φ s)
        (k := kOf φ) hc).1 hv
      have hf : c.flip = false := by
        cases hf : c.flip
        · rfl
        · rw [(hfr hf).1] at hv; cases hv
      rw [hf, ite_eq_right (by decide)] at hrs
      exact Or.inl ⟨r, hr, by omega, by omega, by omega⟩
    · obtain ⟨r, hr, hrx, hrs⟩ := (planSide_route_mem (Y0 := Y0) (terms := termsOf n φ s)
        (k := kOf φ) hc).2.1 hv
      have hf : c.flip = false := by
        cases hf : c.flip
        · rfl
        · rw [(hfr hf).2] at hv; cases hv
      rw [hf, ite_eq_right (by decide)] at hrs
      exact Or.inl ⟨r, hr, by omega, by omega, by omega⟩
    · obtain ⟨r, hr, hrx, hrs⟩ := (planSide_route_mem (Y0 := Y0) (terms := termsOf n φ s)
        (k := kOf φ) hc).2.2 hv
      have hf : c.flip = true := by
        cases hf : c.flip
        · rw [hfc hf] at hv; cases hv
        · rfl
      rw [hf, ite_eq_left rfl] at hrs
      exact Or.inl ⟨r, hr, by omega, by omega, by omega⟩
    · obtain ⟨cl, hcl, hclx⟩ := planSide_clock_of (Y0 := Y0) (terms := termsOf n φ s)
        (k := kOf φ) hc hv
      rw [zx_eq hk, ite_self] at hclx
      exact Or.inr ⟨cl, hcl, by omega, by omega⟩

/-- Right of the last controller there are no channels. -/
theorem channelAt_beyond (hh : HalfOK n φ s Y0 N) {x y : Int}
    (hx : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) ≤ x) :
    (planOf).channelAt x y = false := by
  have hk := kOf_34 hh
  have := ctrlOf_rows hk
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Plan.channelAt, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨r, hr, hrx, -⟩ | ⟨cl, hcl, hclx, -⟩
  · obtain ⟨c', hc', h⟩ := planSide_route hr
    obtain ⟨hX, hi, -⟩ := mem_ctrlsOf hc'
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  · obtain ⟨c', hc', -, h1, -⟩ := planSide_clock hcl
    rw [zx_eq hk, ite_self] at h1
    obtain ⟨hX, hi, -⟩ := mem_ctrlsOf hc'
    omega

/-- Right of the last controller, under the region, a half is the plain wall. -/
theorem beyond_cell (hh : HalfOK n φ s Y0 N) {x y : Int} (hx : 0 ≤ x) (hx' : x < N)
    (hb : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) ≤ x) (hy : Y0 ≤ y)
    (hy' : y ≤ (planOf).bottom + 2) :
    (mkHalf N planOf).cell x y = lowBase N (planOf).bottom x y := by
  rw [low_cell hh hx hx' hy hy', ctrlAt_beyond hh hb hy, channelAt_beyond hh hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none]
  split
  · rename_i hst
    simp only [Plan.stairAt, isFile, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hst
    unfold lowBase isFile
    rw [decide_eq_false hst.1.2]
    rfl
  · rfl

/-- **The seam's two rows are White's wall** but in the controllers' windows. -/
theorem seam_cell (hh : HalfOK n φ s Y0 N) {x y : Int} (hx : 0 ≤ x) (hx' : x < N)
    (hy : Y0 ≤ y) (hy' : y ≤ Y0 + 1)
    (hw : ∀ i : Nat, i < 4 * n + 1 + 2 * (kOf φ - 2) →
      ¬ (66 * (i : Int) + 1 ≤ x ∧ x ≤ 66 * i + 27)) :
    (mkHalf N planOf).cell x y = 'P' := by
  have hk := kOf_34 hh
  have hr := ctrlOf_rows hk
  have hy0 := hh.y0
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  by_cases hb : x < 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int)
  · obtain ⟨c, hc, h1, h2⟩ := ctrl_block (s := s) hx hb
    have hX := (mem_ctrlsOf hc).1
    have hwc := hw c.idx (mem_ctrlsOf hc).2.1
    rw [low_eq hh hc h1 h2 hy (by omega) (fun _ h => by omega), channelAt_block hh hc h1 h2,
      chanAt_low hk (by omega)]
    rw [ite_eq_right (by decide)]
    exact routePic_seam hk _ _ (by omega) (by omega) (by omega)
  · rw [beyond_cell hh hx hx' (by omega) hy (by omega), lowBase_low (by omega)]

/-- **No piece of the seam outside the controllers' windows can move.** -/
theorem seam_stuckAt (hh : HalfOK n φ s Y0 N) (hh' : HalfOK n φ s' (N - Y0) N) (f : Bool)
    {x : Int} (hx : 0 ≤ x) (hx' : x < N)
    (hw : ∀ i : Nat, i < 4 * n + 1 + 2 * (kOf φ - 2) → ¬ (66 * (i : Int) ≤ x ∧ x ≤ 66 * i + 29)) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) (mkHalf N planOth)) x Y0 := by
  have hy0 := hh.y0
  have htop := hh.top
  have hr := ctrlOf_rows (kOf_34 hh)
  have h0 := hw 0 (by omega)
  refine ⟨seamPic (decide (x = N - 1)), 0, 0, seam_stuck f _, fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell seamPic
  simp only [Int.zero_add, decide_eq_true_eq]
  by_cases hR : x + dx = N
  · rw [ite_eq_left (Or.inr (Or.inl (by omega))), ite_eq_left ⟨by omega, by omega⟩]
  · rw [ite_eq_right (by omega : ¬ (x + dx < 0 ∨ N ≤ x + dx ∨ Y0 + dy < 0 ∨ N ≤ Y0 + dy)),
      ite_eq_right (by omega : ¬ (x = N - 1 ∧ dx = 1))]
    by_cases hd : dy < 0
    · rw [ite_eq_left (by omega : Y0 + dy < Y0), ite_eq_left hd,
        show N - 1 - (Y0 + dy) = N - Y0 by omega,
        seam_cell hh' (by omega) (by omega) (by omega) (by omega)
          (fun i hi h => hw i hi (by omega))]
      rfl
    · rw [ite_eq_right (by omega : ¬ Y0 + dy < Y0), ite_eq_right hd]
      exact seam_cell hh (by omega) (by omega) (by omega) (by omega)
        (fun i hi h => hw i hi (by omega))

/-- **No piece in the box around a clock route can move.** -/
theorem rt_stuckAt (hh : HalfOK n φ s Y0 N) (f : Bool) (H' : Half) {c : Ctrl}
    (hc : c ∈ ctrlsOf n φ s) {x y : Int} (hx : c.X ≤ x) (hx' : x < c.X + 66)
    (hbox : inBox c.flip (kOf φ) (x - c.X) (y - (Y0 - 12)) = true) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) H') x y := by
  obtain ⟨hX, hidx, hfc, hfr, -, -⟩ := mem_ctrlsOf hc
  have hk := kOf_34 hh
  have hr := ctrlOf_rows hk
  have hcols := hh.cols
  have hy0 := hh.y0
  have htop := hh.top
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hb := hbox
  unfold inBox at hb
  have hbx : 18 ≤ x - c.X ∧ x - c.X ≤ (ctrlOf (kOf φ)).cornerB.1 + 3 ∧
      17 ≤ y - (Y0 - 12) ∧ y - (Y0 - 12) ≤ (ctrlOf (kOf φ)).cornerB.1 + 6 := by
    split at hb <;> simp only [decide_eq_true_eq] at hb <;> omega
  refine ⟨routePic c.flip (kOf φ) c.clock, x - c.X, y - (Y0 - 12),
    routePic_stuck hk f c.flip c.clock hfc hbox, fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    low_eq hh hc (by omega) (by omega) (by omega) (by omega) (fun _ h => by omega),
    channelAt_block hh hc (by omega) (by omega),
    show x + dx - c.X = x - c.X + dx by omega,
    show y + dy - (Y0 - 12) = y - (Y0 - 12) + dy by omega]
  split
  · rename_i hch
    unfold routePic
    rw [ite_eq_left (chanAt_box hk hfr hbox h1 h2 h3 h4 hch)]
  · rfl

/-- **Under the region, outside a window's core and its route's box, a half is the wall with
    the controller's channels.** -/
theorem low_ch (hh : HalfOK n φ s Y0 N) {c : Ctrl} (hc : c ∈ ctrlsOf n φ s) {x y : Int}
    (hx : c.X ≤ x) (hx' : x < c.X + 66) (hy : Y0 ≤ y) (hy' : y ≤ (planOf).bottom + 2)
    (hw : winCore c.flip (x - c.X) (y - (Y0 - 12)) = false)
    (hb : boxIn c.flip (kOf φ) (x - c.X) (y - (Y0 - 12)) = false) :
    (mkHalf N planOf).cell x y = lowCh c (kOf φ) (x - c.X) (y - (Y0 - 12)) := by
  obtain ⟨-, -, hfc, -, -, -⟩ := mem_ctrlsOf hc
  have hk := kOf_34 hh
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hcon : c.constant = true →
      ¬ (10 ≤ x - c.X ∧ x - c.X ≤ 11 ∧ 11 ≤ y - (Y0 - 12) ∧ y - (Y0 - 12) ≤ 12) := by
    intro _ h
    unfold winCore at hw
    cases hf : c.flip <;> rw [hf] at hw <;>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hw <;> omega
  rw [low_eq hh hc hx hx' hy hy' hcon, channelAt_block hh hc hx hx']
  unfold lowCh
  by_cases hch : chanAt c (kOf φ) (x - c.X) (y - (Y0 - 12)) = true
  · rw [ite_eq_left hch, ite_eq_left hch]
  · rw [ite_eq_right hch, ite_eq_right hch]
    exact routePic_wall hk _ _ hfc (by omega) (by omega) (by omega) (by omega) hw hb

/-- Off the files, under the region and outside the windows' cores and the routes' boxes, a
    half is White's pawns. -/
theorem low_wall_cell (hh : HalfOK n φ s Y0 N) {x y : Int} (hx : 0 ≤ x) (hx' : x < N)
    (hy : Y0 ≤ y) (hy' : y ≤ (planOf).bottom + 2) (hnf : x % 6 ≠ 1)
    (hw : ∀ c ∈ ctrlsOf n φ s, c.X ≤ x → x < c.X + 66 →
      winCore c.flip (x - c.X) (y - (Y0 - 12)) = false ∧
        boxIn c.flip (kOf φ) (x - c.X) (y - (Y0 - 12)) = false) :
    (mkHalf N planOf).cell x y = 'P' := by
  have hk := kOf_34 hh
  by_cases hb : x < 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int)
  · obtain ⟨c, hc, h1, h2⟩ := ctrl_block (s := s) hx hb
    have hX := (mem_ctrlsOf hc).1
    obtain ⟨hw1, hb1⟩ := hw c hc h1 h2
    rw [low_ch hh hc h1 h2 hy hy' hw1 hb1, lowCh_nonfile hk (by omega)]
  · rw [beyond_cell hh hx hx' (by omega) hy hy']
    unfold lowBase
    rw [ite_eq_right (by simp only [isFile, decide_eq_true_eq]; omega)]

end Plan

/-! ## The wall's pieces, and every piece under the region -/

theorem inWin_true {flip : Bool} {xc yc : Int} (h1 : xc ≤ 29) (h2 : yc ≤ 23) :
    inWin flip xc yc = true := by
  unfold inWin
  apply decide_eq_true
  refine ⟨h1, ?_⟩
  split <;> omega

section Plan

variable {n : Nat} {φ : CNF} {s s' : Side} {Y0 N : Int}

set_option hygiene false in
local notation "planOf" => planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)

set_option hygiene false in
local notation "planOth" => planSide (N - Y0) (ctrlsOf n φ s') (termsOf n φ s') (kOf φ)

/-- **No piece of White's wall under the region, outside the windows and the routes' boxes,
    can move**, in a controller's columns. -/
theorem gs_stuckAt_block (hh : HalfOK n φ s Y0 N) (f : Bool) (H' : Half) {c : Ctrl}
    (hc : c ∈ ctrlsOf n φ s) {x y : Int} (hx : c.X ≤ x) (hx' : x < c.X + 66)
    (hy : Y0 + 1 ≤ y) (hy' : y ≤ (planOf).bottom + 1)
    (hwin : inWin c.flip (x - c.X) (y - (Y0 - 12)) = false)
    (hbox : inBox c.flip (kOf φ) (x - c.X) (y - (Y0 - 12)) = false) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) H') x y := by
  obtain ⟨hX, hidx, hfc, hfr, hrc, -⟩ := mem_ctrlsOf hc
  have hk := kOf_34 hh
  have hr := ctrlOf_rows hk
  have hcols := hh.cols
  have hy0 := hh.y0
  have htop := hh.top
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hw' := hwin
  have hb' := hbox
  unfold inWin at hw'
  unfold inBox at hb'
  -- every neighbour avoids the windows' cores and the boxes
  have hnb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      ∀ c' ∈ ctrlsOf n φ s, c'.X ≤ x + dx → x + dx < c'.X + 66 →
        winCore c'.flip (x + dx - c'.X) (y + dy - (Y0 - 12)) = false ∧
          boxIn c'.flip (kOf φ) (x + dx - c'.X) (y + dy - (Y0 - 12)) = false := by
    intro dx dy h1 h2 h3 h4 c' hc' h5 h6
    have hX' := (mem_ctrlsOf hc').1
    unfold winCore boxIn
    by_cases hXX : c'.X = c.X
    · have e : c' = c := ctrlsOf_idx_inj hc' hc (by omega)
      rw [e]
      cases hf : c.flip <;> rw [hf] at hw' hb' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hw' hb' ⊢ <;>
        exact ⟨by omega, by omega⟩
    · cases c'.flip <;>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] <;>
        exact ⟨by omega, by omega⟩
  have hgs := gsColOK_of hk hfc hfr hrc (xc := x - c.X) (yc := y - (Y0 - 12)) (by omega)
    (by omega) (by omega) (by omega) hwin hbox
  -- the file through the 3 × 3 square, if any, shows a pattern of `fileCols`
  obtain ⟨fc, hfc', hfile⟩ : ∃ fc ∈ fileCols, ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy →
      dy ≤ 1 → (x + dx) % 6 = 1 →
        (mkHalf N planOf).cell (x + dx) (y + dy) = fc.toList.getD (dy + 1).toNat '.' := by
    rcases gsColOK_sem hgs with hno | ⟨fdx, h1, h2, h3, hok⟩
    · exact ⟨"PPP", by decide, fun dx dy h1 h2 _ _ h =>
        absurd h (by have := hno dx h1 h2; omega)⟩
    · obtain ⟨fc, hfc', hl⟩ := colOK_sem hok
      refine ⟨fc, hfc', fun dx dy h1' h2' h3' h4' h => ?_⟩
      have e : fdx = dx := by omega
      subst e
      obtain ⟨hw1, hb1⟩ := hnb fdx dy h1' h2' h3' h4' c hc (by omega) (by omega)
      rw [hl, low_ch hh hc (by omega) (by omega) (by omega) (by omega) hw1 hb1,
        show x + fdx - c.X = x - c.X + fdx by omega,
        show y + dy - (Y0 - 12) = y - (Y0 - 12) + dy by omega]
      exact (getD3 (lowCh c (kOf φ) (x - c.X + fdx)) (y - (Y0 - 12)) h3' h4').symm
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  refine ⟨gsPic u fc (decide (x = 0)) false false, 0, 0, gs_stuck f ⟨u, hu6⟩ fc hfc' _ _ _,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell gsPic
  simp only [Int.zero_add, decide_eq_true_eq, Bool.false_eq_true, false_and, or_false]
  by_cases hL : x + dx < 0
  · rw [ite_eq_left (Or.inl hL), ite_eq_left ⟨by omega, by omega⟩]
  · rw [ite_eq_right (by omega : ¬ (x + dx < 0 ∨ N ≤ x + dx ∨ y + dy < 0 ∨ N ≤ y + dy)),
      ite_eq_right (by omega : ¬ y + dy < Y0), ite_eq_right (by omega : ¬ (x = 0 ∧ dx = -1))]
    by_cases hf : ((u : Int) + dx) % 6 = 0
    · rw [ite_eq_left hf]
      exact hfile dx dy h1 h2 h3 h4 (by omega)
    · rw [ite_eq_right hf]
      exact low_wall_cell hh (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnb dx dy h1 h2 h3 h4)

/-- **No piece of White's wall under the region right of the last controller can move.** -/
theorem gs_stuckAt_beyond (hh : HalfOK n φ s Y0 N) (f : Bool) (H' : Half) {x y : Int}
    (hb : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) ≤ x) (hx' : x < N)
    (hy : Y0 + 1 ≤ y) (hy' : y ≤ (planOf).bottom + 1) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) H') x y := by
  have hk := kOf_34 hh
  have hr := ctrlOf_rows hk
  have hy0 := hh.y0
  have htop := hh.top
  obtain ⟨hbot, -, -, -, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  -- the file through the 3 × 3 square
  obtain ⟨fc, hfc, hfile⟩ : ∃ fc ∈ fileCols, ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy →
      dy ≤ 1 → (x + dx) % 6 = 1 → x + dx < N →
        (mkHalf N planOf).cell (x + dx) (y + dy) = fc.toList.getD (dy + 1).toNat '.' := by
    by_cases hf : ∃ fdx : Int, -1 ≤ fdx ∧ fdx ≤ 1 ∧ (x + fdx) % 6 = 1 ∧ x + fdx < N
    · obtain ⟨fdx, h1, h2, h3, h4⟩ := hf
      obtain ⟨fc, hfc, hl⟩ := lowBase_col N (planOf).bottom (x + fdx) y
      refine ⟨fc, hfc, fun dx dy h1' h2' h3' h4' h5 h6 => ?_⟩
      have e : fdx = dx := by omega
      subst e
      rw [hl, beyond_cell hh (by omega) h6 (by omega) (by omega) (by omega)]
      exact (getD3 (lowBase N (planOf).bottom (x + fdx)) y h3' h4').symm
    · exact ⟨"PPP", by decide, fun dx dy h1 h2 _ _ h5 h6 => absurd ⟨dx, h1, h2, h5, h6⟩ hf⟩
  obtain ⟨u, hu, hu6⟩ : ∃ u : Nat, (x - 1) % 6 = (u : Int) ∧ u < 6 :=
    ⟨((x - 1) % 6).toNat, by omega, by omega⟩
  refine ⟨gsPic u fc false (decide (x = N - 1)) false, 0, 0, gs_stuck f ⟨u, hu6⟩ fc hfc _ _ _,
    fun dx dy h1 h2 h3 h4 => ?_⟩
  unfold frameCell gsPic
  simp only [Int.zero_add, decide_eq_true_eq, Bool.false_eq_true, false_and, or_false,
    false_or]
  by_cases hR : N ≤ x + dx
  · rw [ite_eq_left (Or.inr (Or.inl hR)), ite_eq_left ⟨by omega, by omega⟩]
  · rw [ite_eq_right (by omega : ¬ (x + dx < 0 ∨ N ≤ x + dx ∨ y + dy < 0 ∨ N ≤ y + dy)),
      ite_eq_right (by omega : ¬ y + dy < Y0), ite_eq_right (by omega : ¬ (x = N - 1 ∧ dx = 1))]
    by_cases hf : ((u : Int) + dx) % 6 = 0
    · rw [ite_eq_left hf]
      exact hfile dx dy h1 h2 h3 h4 (by omega) (by omega)
    · rw [ite_eq_right hf]
      exact low_wall_cell hh (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun c' hc' h5 h6 => by
          have := (mem_ctrlsOf hc').1
          have := (mem_ctrlsOf hc').2.1
          unfold winCore boxIn
          cases c'.flip <;>
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] <;>
            exact ⟨by omega, by omega⟩)

/-- **No piece under the region outside the controllers' windows can move**: from the seam up
    to the row over the region's bottom, in a half's frame. -/
theorem low_stuckAt (hh : HalfOK n φ s Y0 N) (hh' : HalfOK n φ s' (N - Y0) N) (f : Bool)
    {x y : Int} (hx : 0 ≤ x) (hx' : x < N) (hy : Y0 ≤ y) (hy' : y ≤ (planOf).bottom + 1)
    (hw : ∀ c ∈ ctrlsOf n φ s, c.X ≤ x → inWin c.flip (x - c.X) (y - (Y0 - 12)) = false) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) (mkHalf N planOth)) x y := by
  by_cases hy0 : y = Y0
  · subst hy0
    refine seam_stuckAt hh hh' f hx hx' fun i hi h => ?_
    have hc := List.mem_of_getElem? (ctrlsOf_getElem? n φ s hi)
    have := hw _ hc (by simp only; omega)
    rw [inWin_true (by simp only; omega) (by omega)] at this
    cases this
  · by_cases hb : x < 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int)
    · obtain ⟨c, hc, h1, h2⟩ := ctrl_block (s := s) hx hb
      cases hbx : inBox c.flip (kOf φ) (x - c.X) (y - (Y0 - 12))
      · exact gs_stuckAt_block hh f _ hc h1 h2 (by omega) hy' (hw c hc h1) hbx
      · exact rt_stuckAt hh f _ hc h1 h2 hbx
    · exact gs_stuckAt_beyond hh f _ (by omega) hx' (by omega) hy'

end Plan

end LatticeChess.Instance

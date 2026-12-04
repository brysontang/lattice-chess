/-
  Lattice Chess N×N — Where things stand in the crossing region
  ==============================================================
  From the region's bottom up a half's squares come from its layout alone: the routes'
  diagonals 21 apart from the highest down, their files left to right at least six apart
  (`routes_sorted`), the clocks' files 66 apart and 18 or more from every route's, the clause
  files twelve apart right of them all, the turns six left of their files and White's king two
  left of the last file. `Lay` records these facts, with the region's shape and the controllers'
  maps ending under the region (`ctrlMapAt_high`), for every half `build` lays out that reaches
  its king's top (`lay_exists`). There a square is the king's corner or an altar, else the band
  or a cap, else the staircase (`Lay.stairAt_iff`) or the region with its islands and crossings
  (`reg_cell`). The patches paint only within their boxes (`Patch.cell_box`).
-/
import LatticeChess.StaticBelow

namespace LatticeChess.Instance

open LatticeChess.Rules
open LatticeChess.Race (Side kOf QOK specOf_term)
open LatticeChess.G3 (CNF)

/-! ## The routes, left to right -/

/-- The routes' entries before `planSide` sorts them: each controller's files and stops. -/
def rawRoutes (Y0 : Int) (ctrls : List Ctrl) : List (Int × Int × (Nat × Bool)) :=
  ctrls.flatMap fun c =>
    (if c.rv then [(c.X + 19, if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19,
      (c.idx, true))] else []) ++
    (if c.rnotV then [(c.X + 13, if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14,
      (c.idx, false))] else []) ++
    (if c.rc then [(c.X + 7, if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7,
      (c.idx, true))] else [])

/-- `planSide`'s routes, as the sorted entries numbered. -/
theorem planSide_routes_eq (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool)))
    (k : Nat) : (planSide Y0 ctrls terms k).routes =
      (numbered ((rawRoutes Y0 ctrls).mergeSort fun a b => decide (a.1 ≤ b.1)) 0).map
        fun (p : (Int × Int × (Nat × Bool)) × Nat) =>
          ({ x := p.1.1, stopY := p.1.2.1, lit := p.1.2.2,
             o := (planSide Y0 ctrls terms k).bottom + 12 + 21 *
               ((((rawRoutes Y0 ctrls).mergeSort fun a b => decide (a.1 ≤ b.1)).length : Int) -
                 1 - (p.2 : Int)) } : Route) := rfl

theorem mem_numbered_iff {α : Type} {a : α} {i : Nat} : ∀ {l : List α} {j : Nat},
    (a, i) ∈ numbered l j ↔ j ≤ i ∧ l[i - j]? = some a
  | [], j => by simp [numbered]
  | b :: l, j => by
    simp only [numbered, List.mem_cons, Prod.mk.injEq]
    rw [mem_numbered_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        rw [show i - j = (i - (j + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h2
    · rintro ⟨h1, h2⟩
      by_cases hij : i = j
      · subst hij; simp at h2; exact Or.inl ⟨h2.symm, rfl⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [show i - j = (i - (j + 1)) + 1 by omega, List.getElem?_cons_succ] at h2; exact h2

/-- Each controller's entries lie in its own columns, `X + 7` to `X + 19`, at most one a file. -/
theorem rawRoutes_pairwise {Y0 : Int} {n : Nat} {φ : CNF} {s : Side} :
    (rawRoutes Y0 (ctrlsOf n φ s)).Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold rawRoutes
  rw [List.pairwise_flatMap]
  constructor
  · intro c _
    cases c.rv <;> cases c.rnotV <;> cases c.rc <;> simp <;> omega
  · unfold ctrlsOf
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    intro a ha b hb
    simp only [List.mem_append] at ha hb
    have key : ∀ (c : Nat) (e : Int × Int × (Nat × Bool)) (rv rn rc fl : Bool),
        e ∈ ((if rv then [((66 * (c : Int)) + 19, if fl then Y0 - 12 + 23 - 19 else Y0 - 12 + 19,
          (c, true))] else []) ++
        (if rn then [((66 * (c : Int)) + 13, if fl then Y0 - 12 + 23 - 14 else Y0 - 12 + 14,
          (c, false))] else []) ++
        (if rc then [((66 * (c : Int)) + 7, if fl then Y0 - 12 + 23 - 7 else Y0 - 12 + 7,
          (c, true))] else [])) → 66 * (c : Int) + 7 ≤ e.1 ∧ e.1 ≤ 66 * (c : Int) + 19 := by
      intro c e rv rn rc fl he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he <;> split at he <;>
        simp only [List.mem_singleton, List.not_mem_nil] at he <;> subst he <;> simp
    have h1 := key i a _ _ _ _ (by simpa only [List.mem_append] using ha)
    have h2 := key j b _ _ _ _ (by simpa only [List.mem_append] using hb)
    omega

/-- Each entry stands at one of its controller's route files. -/
theorem rawRoutes_x {Y0 : Int} {n : Nat} {φ : CNF} {s : Side} {e : Int × Int × (Nat × Bool)}
    (he : e ∈ rawRoutes Y0 (ctrlsOf n φ s)) :
    ∃ c : Nat, c < 4 * n + 1 + 2 * (kOf φ - 2) ∧
      (e.1 = 66 * (c : Int) + 7 ∨ e.1 = 66 * (c : Int) + 13 ∨ e.1 = 66 * (c : Int) + 19) := by
  unfold rawRoutes at he
  rw [List.mem_flatMap] at he
  obtain ⟨c, hc, he⟩ := he
  obtain ⟨hX, hi, -⟩ := mem_ctrlsOf hc
  refine ⟨c.idx, hi, ?_⟩
  simp only [List.mem_append] at he
  rcases he with (he | he) | he <;> split at he <;>
    simp only [List.mem_singleton, List.not_mem_nil] at he <;> subst he <;> simp <;> omega

/-! ## Over the region's bottom: no channel, no controller -/

theorem ctrlOf3_eq : ctrlOf 3 = ⟨13, 12, (49, 44), (49, -29), 56⟩ := rfl
theorem ctrlOf4_eq : ctrlOf 4 = ⟨17, 16, (55, 50), (55, -35), 62⟩ := rfl

/-- Black's clock route high over its corner: nothing. -/
theorem blackRouteAt_high {n sb zx top x y : Int} (h1 : top + 2 < y) (h2 : zx - 1 < y)
    (h3 : sb + n + 1 < y) (h4 : sb + 1 < y) (_h5 : n + sb - 5 < y) :
    blackRouteAt n sb zx top x y = none := by
  unfold blackRouteAt
  have hE : (if sb % 2 = 0 then lineEntry0 else lineEntry1).r ≤ 6 := by split <;> decide
  dsimp only
  rw [Patch.cell_far (p := clockCorner) (by rw [clockCorner_r]; omega), ite_eq_right (by omega),
    Patch.cell_far (p := lineExit) (by rw [lineExit_r]; omega),
    Patch.cell_far (p := if sb % 2 = 0 then lineEntry0 else lineEntry1) (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

/-- **A controller's map reaches no higher than the region's bottom** (as it stands, and turned
    over: as low as its mirror). -/
theorem ctrlMapAt_high {k : Nat} (hk : k = 3 ∨ k = 4) (flip constant clock : Bool) {xc yc : Int}
    (hy : if flip then yc ≤ 22 - (ctrlOf k).bottom else (ctrlOf k).bottom + 1 ≤ yc) :
    ctrlMapAt flip constant k clock xc yc = none := by
  have hw : ¬ (0 ≤ xc ∧ xc < 30 ∧ 0 ≤ yc ∧ yc < 30) := by
    rcases hk with rfl | rfl <;> cases flip <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ctrlOf3_bottom, ctrlOf4_bottom] at hy <;> omega
  unfold ctrlMapAt
  dsimp only
  split
  · rfl
  rw [orElse_none']
  have e3 : (ctrlOf 3).NB = 13 ∧ (ctrlOf 3).NW = 12 ∧ (ctrlOf 3).bottom = 56 ∧
      (ctrlOf 3).cornerB.2 = 44 := ⟨rfl, rfl, rfl, rfl⟩
  have e4 : (ctrlOf 4).NB = 17 ∧ (ctrlOf 4).NW = 16 ∧ (ctrlOf 4).bottom = 62 ∧
      (ctrlOf 4).cornerB.2 = 50 := ⟨rfl, rfl, rfl, rfl⟩
  have z : sbOf 13 = 28 ∧ zxOf 13 = 49 ∧ sbOf 12 = 27 ∧ zxOf 12 = 49 ∧ sbOf 17 = 28 ∧
      zxOf 17 = 55 ∧ sbOf 16 = 27 ∧ zxOf 16 = 55 := by decide
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rcases hk with rfl | rfl
    · rw [e3.1, z.1, z.2.1]
      exact blackRouteAt_high (by split <;> omega) (by omega) (by omega) (by omega) (by omega)
    · rw [e4.1, z.2.2.2.2.1, z.2.2.2.2.2.1]
      exact blackRouteAt_high (by split <;> omega) (by omega) (by omega) (by omega) (by omega)
  | true =>
    simp only [↓reduceIte] at hy ⊢
    unfold whiteRouteAt
    rcases hk with rfl | rfl
    · rw [e3.2.1, z.2.2.1, z.2.2.2.1, ite_eq_right (by omega),
        blackRouteAt_high (by omega) (by omega) (by omega) (by omega) (by omega)]
      rfl
    · rw [e4.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2, ite_eq_right (by omega),
        blackRouteAt_high (by omega) (by omega) (by omega) (by omega) (by omega)]
      rfl

/-! ## What the region's proofs use of a half's layout -/

/-- **A half's layout as the region's proofs see it**: its routes left to right (the `i`-th on
    the file `rx i` and the diagonal `top - 21 i`), its clocks on the files of the controllers'
    corners (`zx` into each), the `m` clause files twelve apart from `c1`, right of every route
    and clock, the turns six left of them and White's king two left of the last, the clause
    islands on the routes' diagonals, the region's shape, and the board's top two or three rows
    over the king. The controllers and channels stay under the region's bottom. -/
structure Lay (P : Plan) (N : Int) where
  R : Nat
  rx : Nat → Int
  zx : Int
  c1 : Int
  m : Nat
  k34 : P.k = 3 ∨ P.k = 4
  nroutes : P.routes.length = R + 1
  top : P.top = P.bottom + 12 + 21 * (R : Int)
  ord : P.routes.map (·.o) = progr (P.bottom + 12) (R + 1)
  route : ∀ r ∈ P.routes, ∃ i, i ≤ R ∧ r.x = rx i ∧ r.o = P.top - 21 * (i : Int)
  route' : ∀ i, i ≤ R → ∃ r ∈ P.routes, r.x = rx i ∧ r.o = P.top - 21 * (i : Int)
  sorted : ∀ i j, i < j → j ≤ R → rx i + 6 ≤ rx j
  rxc : ∀ i, i ≤ R → ∃ c : Nat, rx i = 66 * (c : Int) + 7 ∨ rx i = 66 * (c : Int) + 13 ∨
    rx i = 66 * (c : Int) + 19
  zx49 : zx = 49 ∨ zx = 55
  clock : ∀ cl ∈ P.clocks, ∃ c : Nat, cl.x = 66 * (c : Int) + zx
  file : ∀ fx : Int, fx ∈ P.file ↔ ∃ j : Nat, j < m ∧ fx = c1 + 12 * (j : Int)
  fileEq : P.file = (List.range m).map fun (j : Nat) => c1 + 12 * (j : Int)
  c1mod : c1 % 6 = 1
  c1route : rx R + 12 ≤ c1
  c1clock : ∀ cl ∈ P.clocks, cl.x + 12 ≤ c1
  m1 : 1 ≤ m
  kx : P.kx = c1 + 12 * ((m : Int) - 1) - 2
  turn : P.turnFile = P.file.map (· - 6)
  cisl : ∀ q ∈ P.cisl, ∃ fx ∈ P.file, ∃ i, i ≤ R ∧ q = (fx, fx + (P.top - 21 * (i : Int)))
  dA : P.dA = P.top + 16
  ocdg : P.ocdg = P.top + 52
  bot : 100 ≤ P.bottom
  shape : (P.grid N).Shape (P.bottom + 12) P.ocdg R
  Ntop : P.kx + P.ocdg + 3 ≤ N ∧ N ≤ P.kx + P.ocdg + 4
  chan : ∀ x y, P.bottom ≤ y → P.channelAt x y = false
  ctrl : ∀ x y, P.bottom + 1 ≤ y → P.ctrlAt x y = none

section Routes

variable {n : Nat} {φ : CNF} {s : Side} {Y0 N : Int}

set_option hygiene false in
local notation "planOf" => planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)

/-- **The routes, left to right**: the `i`-th on the file `rx i`, on the diagonal `21 i` under
    the highest, each six columns or more right of the one before, on a controller's file. -/
theorem routes_sorted (hh : HalfOK n φ s Y0 N) :
    ∃ (R : Nat) (rx : Nat → Int), (planOf).routes.length = R + 1 ∧
      (planOf).top = (planOf).bottom + 12 + 21 * (R : Int) ∧
      (∀ r ∈ (planOf).routes, ∃ i, i ≤ R ∧ r.x = rx i ∧ r.o = (planOf).top - 21 * (i : Int)) ∧
      (∀ i, i ≤ R → ∃ r ∈ (planOf).routes, r.x = rx i ∧ r.o = (planOf).top - 21 * (i : Int)) ∧
      (∀ i j, i < j → j ≤ R → rx i + 6 ≤ rx j) ∧
      (∀ i, i ≤ R → ∃ c : Nat, c < 4 * n + 1 + 2 * (kOf φ - 2) ∧
        (rx i = 66 * (c : Int) + 7 ∨ rx i = 66 * (c : Int) + 13 ∨
          rx i = 66 * (c : Int) + 19)) := by
  let le : Int × Int × (Nat × Bool) → Int × Int × (Nat × Bool) → Bool :=
    fun a b => decide (a.1 ≤ b.1)
  let sorted := (rawRoutes Y0 (ctrlsOf n φ s)).mergeSort le
  have hsort : sorted.Pairwise (fun a b => a.1 < b.1) := by
    have h1 := List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega)
      (rawRoutes Y0 (ctrlsOf n φ s))
    have h2 : sorted.Pairwise (fun a b => a.1 ≠ b.1) :=
      ((List.mergeSort_perm (rawRoutes Y0 (ctrlsOf n φ s)) le).pairwise_iff
        (fun h e => h e.symm)).mpr rawRoutes_pairwise
    exact (h1.and h2).imp fun ⟨a, b⟩ => by simp only [le, decide_eq_true_eq] at a; omega
  have hlen : (planOf).routes.length = sorted.length := by
    rw [planSide_routes_eq]; simp only [List.length_map, numbered_length]; rfl
  obtain ⟨R, hR⟩ : ∃ R : Nat, (planOf).routes.length = R + 1 :=
    ⟨(planOf).routes.length - 1, by have := routes_ne hh.qok s Y0; omega⟩
  have htop := planSide_top Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ) hR
  let rx : Nat → Int := fun i => (sorted[i]?.map (·.1)).getD 0
  refine ⟨R, rx, hR, htop, fun r hr => ?_, fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩
  · rw [planSide_routes_eq, List.mem_map] at hr
    obtain ⟨⟨e, i⟩, hm, rfl⟩ := hr
    obtain ⟨-, he⟩ := mem_numbered_iff.mp hm
    rw [Nat.sub_zero] at he
    have hi : i < sorted.length := by
      rcases (List.getElem?_eq_some_iff.mp he) with ⟨h, -⟩; exact h
    refine ⟨i, by omega, ?_, ?_⟩
    · show e.1 = (sorted[i]?.map (·.1)).getD 0
      rw [he]; rfl
    · show (planOf).bottom + 12 + 21 * ((sorted.length : Int) - 1 - (i : Int)) = _
      rw [htop]; omega
  · obtain ⟨e, he⟩ : ∃ e, sorted[i]? = some e :=
      ⟨sorted[i]'(by omega), List.getElem?_eq_getElem _⟩
    refine ⟨_, List.mem_map.mpr ⟨(e, i), mem_numbered_iff.mpr ⟨Nat.zero_le _, by
      rw [Nat.sub_zero]; exact he⟩, rfl⟩, ?_, ?_⟩
    · show e.1 = (sorted[i]?.map (·.1)).getD 0
      rw [he]; rfl
    · show (planOf).bottom + 12 + 21 * ((sorted.length : Int) - 1 - (i : Int)) = _
      rw [htop]; omega
  · have h := List.pairwise_iff_getElem.mp hsort i j (by omega) (by omega) hij
    have ei : rx i = sorted[i].1 := by
      show (sorted[i]?.map (·.1)).getD 0 = _
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have ej : rx j = sorted[j].1 := by
      show (sorted[j]?.map (·.1)).getD 0 = _
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨ci, -, hci⟩ := rawRoutes_x (List.mem_mergeSort.mp (List.getElem_mem (l := sorted)
      (n := i) (by omega)))
    obtain ⟨cj, -, hcj⟩ := rawRoutes_x (List.mem_mergeSort.mp (List.getElem_mem (l := sorted)
      (n := j) (by omega)))
    omega
  · have ei : rx i = sorted[i].1 := by
      show (sorted[i]?.map (·.1)).getD 0 = _
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [ei]
    exact rawRoutes_x (List.mem_mergeSort.mp (List.getElem_mem (l := sorted) (n := i) (by omega)))

/-- **Every half `build` lays out has the layout** the region's proofs use, given that the
    board's top lies two or three rows over its king. -/
theorem lay_exists (hh : HalfOK n φ s Y0 N)
    (htop : (planOf).kx + (planOf).ocdg + 3 ≤ N ∧ N ≤ (planOf).kx + (planOf).ocdg + 4) :
    Nonempty (Lay planOf N) := by
  obtain ⟨R, rx, hR, htopR, hr, hr', hs, hc⟩ := routes_sorted hh
  obtain ⟨hbot, -, hoc, hdA, -, -, -⟩ := planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)
  have hk := kOf_34 hh
  have hcb := ctrlOf_bottom (kOf φ)
  have hy0 := hh.y0
  let c1 : Int :=
    nextFile ((((planOf).routes.map (·.x) ++ (planOf).clocks.map (·.x)).foldl max 0) + 12)
  let m : Nat := (termsOf n φ s).length
  have hfile : (planOf).file = (List.range m).map fun (j : Nat) => c1 + 12 * (j : Int) := rfl
  have hm : 1 ≤ m := by
    have := termsOf_ne (n := n) (φ := φ) s
    cases h : termsOf n φ s with
    | nil => exact absurd h this
    | cons a l => simp [m, h]
  have hc1 : c1 ∈ (planOf).file := by
    rw [hfile, List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), by simp⟩
  have hf1 := planSide_file hc1
  obtain ⟨rR, hrR, hrRx, -⟩ := hr' R (Nat.le_refl R)
  have hzx := ctrlOf_rows hk
  refine ⟨{
    R := R, rx := rx, zx := (ctrlOf (kOf φ)).cornerB.1, c1 := c1, m := m, k34 := hk,
    nroutes := hR,
    top := htopR, ord := by rw [planSide_routes_o, hR], route := hr, route' := hr',
    sorted := hs,
    rxc := fun i hi => by obtain ⟨c, -, h⟩ := hc i hi; exact ⟨c, h⟩,
    zx49 := by rcases hk with h | h <;> rw [h] <;> decide,
    clock := fun cl hcl => ?_, file := fun fx => ?_, fileEq := hfile, c1mod := hf1.1,
    c1route := by have := hf1.2.2.1 rR hrR; omega, c1clock := hf1.2.2.2, m1 := hm,
    kx := ?_, turn := rfl, cisl := fun q hq => ?_, dA := hdA, ocdg := hoc,
    bot := by omega, shape := planSide_shape _ _ _ _ N hR, Ntop := htop,
    chan := fun x y hy => ?_, ctrl := fun x y hy => ?_ }⟩
  · obtain ⟨c, hcm, -, hx, -⟩ := planSide_clock hcl
    obtain ⟨hX, -⟩ := mem_ctrlsOf hcm
    rw [zx_eq hk, ite_self] at hx
    exact ⟨c.idx, by rw [hx, hX]⟩
  · rw [hfile, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.mp hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.mpr hj, rfl⟩
  · have e : (planOf).kx = (planOf).turnFile.getLastD 0 + 4 := rfl
    have e2 : (planOf).turnFile = (planOf).file.map (· - 6) := rfl
    rw [e, e2, hfile, List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_map,
      List.getLast?_range, ite_eq_right (by omega)]
    simp only [Option.map_some, Option.getD_some]
    omega
  · obtain ⟨fx, hfx, r, hr2, rfl⟩ := planSide_cisl
      (fun t ht l hl => termsOf_route hh.qok Y0 ht hl) hq
    obtain ⟨i, hi, -, ho⟩ := hr r hr2
    exact ⟨fx, hfx, i, hi, by rw [ho]⟩
  · unfold Plan.channelAt
    simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, not_and]
    exact ⟨fun r _ _ _ h => by omega, fun c _ _ h => by omega⟩
  · rw [ctrlAt_eq_fold]
    refine foldl_orElse_none fun c _ => ?_
    unfold ctrlPaint
    rw [planSide_k, ctrlMapAt_high hk c.flip c.constant c.clock (by
      rw [planSide_base]; cases c.flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]

end Routes

/-! ## The region's layers -/

/-- **Over the region's bottom a half is its region's layers**: the king, the altars, the band,
    the caps and the staircase over the region; no channel or controller reaches there. -/
theorem reg_cell {P : Plan} {N : Int} (L : Lay P N) {x y : Int} (hy : P.bottom + 1 ≤ y) :
    (mkHalf N P).cell x y =
      (P.kingAt N x y <|> P.altarLayer (mkHalf N P).bs x y).getD
        ((P.bandAt (P.grid N) x y <|> capLayer (mkHalf N P).caps N x y).getD
          (if P.stairAt N x y then 'P' else (P.grid N).cell (P.grid N).fixes x y)) := by
  show (P.kingAt N x y <|> P.altarLayer (mkHalf N P).bs x y).getD
      (P.upToBand (P.grid N) (P.grid N).fixes (mkHalf N P).caps x y) = _
  unfold Plan.upToBand Plan.upToStairs
  rw [L.chan x y (by omega), L.ctrl x y hy]
  rfl


namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

theorem rx_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.R) : L.rx i ≤ L.rx j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact Int.le_refl _
  · have := L.sorted i j h hj; omega

theorem rx_mod {i : Nat} (hi : i ≤ L.R) : L.rx i % 6 = 1 ∧ 7 ≤ L.rx i := by
  obtain ⟨c, h⟩ := L.rxc i hi; omega

/-- The clocks' files lie 18 columns or more from every route's. -/
theorem clock_route {cl : Clock} (hcl : cl ∈ P.clocks) {i : Nat} (hi : i ≤ L.R) :
    cl.x + 18 ≤ L.rx i ∨ L.rx i + 18 ≤ cl.x := by
  obtain ⟨c, hc⟩ := L.clock cl hcl
  obtain ⟨c', hc'⟩ := L.rxc i hi
  have := L.zx49
  omega

include L in
theorem clock_mod {cl : Clock} (hcl : cl ∈ P.clocks) : cl.x % 6 = 1 ∧ 49 ≤ cl.x := by
  obtain ⟨c, hc⟩ := L.clock cl hcl
  have := L.zx49
  omega

include L in
/-- Two clocks stand on the same file or 66 columns apart or more. -/
theorem clock_clock {cl cl' : Clock} (hcl : cl ∈ P.clocks) (hcl' : cl' ∈ P.clocks) :
    cl.x = cl'.x ∨ cl.x + 66 ≤ cl'.x ∨ cl'.x + 66 ≤ cl.x := by
  obtain ⟨c, hc⟩ := L.clock cl hcl
  obtain ⟨c', hc'⟩ := L.clock cl' hcl'
  omega

theorem file_mem {fx : Int} (h : fx ∈ P.file) :
    fx % 6 = 1 ∧ L.c1 ≤ fx ∧ fx ≤ P.kx + 2 ∧ (fx - L.c1) % 12 = 0 := by
  obtain ⟨j, hj, rfl⟩ := (L.file fx).mp h
  have := L.kx; have := L.c1mod
  omega

include L in
theorem last_file : P.kx + 2 ∈ P.file :=
  (L.file _).mpr ⟨L.m - 1, by have := L.m1; omega, by rw [L.kx]; have := L.m1; omega⟩

include L in
theorem turn_mem {a : Int} (h : a ∈ P.turnFile) : a + 6 ∈ P.file := by
  rw [L.turn, List.mem_map] at h
  obtain ⟨fx, hfx, rfl⟩ := h
  rwa [Int.sub_add_cancel]

/-- Every route's diagonal, and every clock, lies left of the clause files. -/
theorem route_c1 {i : Nat} (hi : i ≤ L.R) : L.rx i + 12 ≤ L.c1 := by
  have := L.rx_mono hi (Nat.le_refl _); have := L.c1route; omega

end Lay

/-! ## The staircase -/

/-- The staircase of routes whose diagonals lie 21 apart, down to `lo`: left of a route's file
    on and under its diagonal, down to the next one's. -/
theorem stairBand_progr : ∀ (K : Nat) (l : List Route) (lo : Int),
    l.map (·.o) = progr lo (K + 1) → ∀ t x : Int,
      (Plan.stairBand l t x = true ↔ ∃ r ∈ l, x < r.x ∧ t ≤ r.o ∧ (r.o = lo ∨ r.o - 21 < t))
  | 0, l, lo, h, t, x => by
    rcases l with _ | ⟨r, _ | ⟨r', l'⟩⟩
    · simp [progr] at h
    · simp only [progr, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      simp only [Plan.stairBand, decide_eq_true_eq, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, Or.inl (by rw [h]; omega)⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · simp [progr] at h
  | K + 1, l, lo, h, t, x => by
    rcases l with _ | ⟨r, _ | ⟨r', l'⟩⟩
    · simp [progr] at h
    · cases K <;> simp [progr] at h
    · have h' := h
      simp only [progr, List.map_cons, List.cons.injEq] at h'
      obtain ⟨hr, hl⟩ := h'
      have ih := stairBand_progr K (r' :: l') lo
        (by simp only [progr, List.map_cons, List.cons.injEq]; exact hl) t x
      have hr' : r'.o = lo + 21 * (K : Int) := hl.1
      simp only [Plan.stairBand, Bool.or_eq_true, decide_eq_true_eq]
      rw [ih]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨q, hq, h1⟩)
        · exact ⟨r, List.mem_cons_self .., h1, h2, Or.inr (by omega)⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, h1⟩
      · rintro ⟨q, hq, h1, h2, h3⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · left; refine ⟨h1, h2, ?_⟩; rcases h3 with h3 | h3 <;> omega
        · right; exact ⟨q, hq, h1, h2, h3⟩

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

/-- **The staircase**: from the region's bottom to the row under the top, off the files, left
    of the route whose strip (from its diagonal down to the next) holds `y - x`. -/
theorem stairAt_iff {x y : Int} : P.stairAt N x y = true ↔
    P.bottom ≤ y ∧ y ≤ N - 2 ∧ 0 ≤ x ∧ isFile N x = false ∧
      ∃ i, i ≤ L.R ∧ x < L.rx i ∧ y - x ≤ P.top - 21 * (i : Int) ∧
        (i = L.R ∨ P.top - 21 * (i : Int) - 21 < y - x) := by
  unfold Plan.stairAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [stairBand_progr L.R P.routes (P.bottom + 12) L.ord]
  have htop := L.top
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, r, hr, h5, h6, h7⟩
    obtain ⟨i, hi, hx, ho⟩ := L.route r hr
    refine ⟨h1, h2, h3, h4, i, hi, by omega, by omega, ?_⟩
    rcases h7 with h7 | h7
    · left; omega
    · right; omega
  · rintro ⟨h1, h2, h3, h4, i, hi, h5, h6, h7⟩
    obtain ⟨r, hr, hx, ho⟩ := L.route' i hi
    refine ⟨⟨⟨h1, h2, h3⟩, h4⟩, r, hr, by omega, by omega, ?_⟩
    rcases h7 with h7 | h7
    · left; subst h7; omega
    · right; omega

/-- No staircase right of a route's file over its diagonal's strip and above, or right of every
    route. -/
theorem stairAt_false {x y : Int}
    (h : ∀ i, i ≤ L.R → x < L.rx i → y - x ≤ P.top - 21 * (i : Int) →
      (i = L.R ∨ P.top - 21 * (i : Int) - 21 < y - x) → False) :
    P.stairAt N x y = false := by
  cases hs : P.stairAt N x y
  · rfl
  · obtain ⟨-, -, -, -, i, hi, h1, h2, h3⟩ := (L.stairAt_iff).mp hs
    exact (h i hi h1 h2 h3).elim

end Lay

/-! ## Patches, where they paint -/

theorem Patch.cell_none_of {p : Patch} {dx dy : Int}
    (h : ∀ c ∈ p.cells, ¬ (c.1 = dx ∧ c.2.1 = dy)) : p.cell dx dy = none := by
  unfold Patch.cell
  split
  · rfl
  · exact foldl_id fun c hc acc => ite_eq_right (h c hc)

/-- A patch paints only within its cells' box. -/
theorem Patch.cell_box {p : Patch} {a b c d : Int}
    (hb : ∀ e ∈ p.cells, a ≤ e.1 ∧ e.1 ≤ b ∧ c ≤ e.2.1 ∧ e.2.1 ≤ d) {dx dy : Int}
    (h : dx < a ∨ b < dx ∨ dy < c ∨ d < dy) : p.cell dx dy = none :=
  Patch.cell_none_of fun e he ⟨h1, h2⟩ => by have := hb e he; omega

theorem islandP_box : ∀ e ∈ islandP.cells, -2 ≤ e.1 ∧ e.1 ≤ 2 ∧ -2 ≤ e.2.1 ∧ e.2.1 ≤ 2 := by
  decide
theorem strictP_box : ∀ e ∈ strictP.cells, -3 ≤ e.1 ∧ e.1 ≤ 3 ∧ -3 ≤ e.2.1 ∧ e.2.1 ≤ 2 := by
  decide
theorem islandGate_box : ∀ e ∈ islandGate.cells, -3 ≤ e.1 ∧ e.1 ≤ 3 ∧ -3 ≤ e.2.1 ∧ e.2.1 ≤ 3 := by
  decide
theorem cdgCorner_box : ∀ e ∈ cdgCorner.cells, -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ -2 ≤ e.2.1 ∧ e.2.1 ≤ 2 := by
  decide
theorem altar3_box : ∀ e ∈ altar3.cells, -6 ≤ e.1 ∧ e.1 ≤ 3 ∧ -4 ≤ e.2.1 ∧ e.2.1 ≤ 4 := by
  decide
theorem altar4_box : ∀ e ∈ altar4.cells, -6 ≤ e.1 ∧ e.1 ≤ 3 ∧ -4 ≤ e.2.1 ∧ e.2.1 ≤ 4 := by
  decide
theorem turnP_box : ∀ e ∈ turnP.cells, -2 ≤ e.1 ∧ e.1 ≤ 3 ∧ -3 ≤ e.2.1 ∧ e.2.1 ≤ 7 := by
  decide

end LatticeChess.Instance

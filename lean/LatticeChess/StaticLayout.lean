/-
  Lattice Chess N×N — Where things stand on a QBF's board
  ========================================================
  Facts about the layout `planSide` and `build` (`Instance.lean`) give every QBF's board, for the
  static lemma: the controllers stand 66 columns apart; each route starts at a controller's
  window; every literal of a side's terms has its route (`termsOf_route`), so each clause
  island lies on a route's diagonal; the clocks stand at the controllers' corners; and the
  clause files, the turns and White's king lie right of all of them. The seam lies high
  enough for White's half, the board's top high enough for Black's, and both lie far right of
  the last controller (`build_N_cols`).
-/
import LatticeChess.Region
import LatticeChess.RaceQBF

namespace LatticeChess.Instance

open LatticeChess.Race (Side specOf kOf ownerOf QOK specOf_term pad_mem)
open LatticeChess.G3 (CNF)

/-! ## The controllers -/

theorem ctrlsOf_length (n : Nat) (φ : CNF) (s : Side) :
    (ctrlsOf n φ s).length = 4 * n + 1 + 2 * (kOf φ - 2) := by
  simp [ctrlsOf]

theorem ctrlsOf_getElem? (n : Nat) (φ : CNF) (s : Side) {i : Nat}
    (hi : i < 4 * n + 1 + 2 * (kOf φ - 2)) :
    (ctrlsOf n φ s)[i]? = some
      { idx := i, X := 66 * i, flip := !(ownerOf n (kOf φ) i != s),
        constant := decide (4 * n < i),
        rv := (ownerOf n (kOf φ) i != s) && (termsOf n φ s).any (·.contains (i, true)),
        rnotV := (ownerOf n (kOf φ) i != s) && (termsOf n φ s).any (·.contains (i, false)),
        rc := !(ownerOf n (kOf φ) i != s) && (termsOf n φ s).any (·.contains (i, true)),
        clock := !(decide (4 * n < i) && (ownerOf n (kOf φ) i != s)) } := by
  simp [ctrlsOf, List.getElem?_map, List.getElem?_range hi]

theorem mem_ctrlsOf {n : Nat} {φ : CNF} {s : Side} {c : Ctrl} (hc : c ∈ ctrlsOf n φ s) :
    c.X = 66 * c.idx ∧ c.idx < 4 * n + 1 + 2 * (kOf φ - 2) ∧ (c.flip = true → c.clock = true) ∧
      (c.flip = true → c.rv = false ∧ c.rnotV = false) ∧ (c.flip = false → c.rc = false) ∧
      (ctrlsOf n φ s)[c.idx]? = some c := by
  simp only [ctrlsOf, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  refine ⟨rfl, hi, ?_, ?_, ?_, ?_⟩
  · intro h; simp_all
  · intro h; simp_all
  · intro h; simp_all
  · simp [ctrlsOf, List.getElem?_map, List.getElem?_range hi]

/-- Two controllers of a side with the same index are the same. -/
theorem ctrlsOf_idx_inj {n : Nat} {φ : CNF} {s : Side} {c c' : Ctrl} (hc : c ∈ ctrlsOf n φ s)
    (hc' : c' ∈ ctrlsOf n φ s) (h : c.idx = c'.idx) : c = c' := by
  have e := (mem_ctrlsOf hc).2.2.2.2.2
  have e' := (mem_ctrlsOf hc').2.2.2.2.2
  rw [h, e'] at e
  exact (Option.some.inj e).symm

/-! ## The routes -/

theorem mem_numbered {α : Type} {a : α} {i : Nat} : ∀ {l : List α} {j : Nat},
    (a, i) ∈ numbered l j → a ∈ l
  | [], _, h => by cases h
  | b :: l, j, h => by
    simp only [numbered, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_numbered h)

theorem exists_mem_numbered {α : Type} {a : α} : ∀ {l : List α} {j : Nat}, a ∈ l →
    ∃ i, (a, i) ∈ numbered l j
  | [], _, h => by cases h
  | b :: l, j, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨j, List.mem_cons_self ..⟩
    · obtain ⟨i, hi⟩ := exists_mem_numbered (j := j + 1) h
      exact ⟨i, List.mem_cons_of_mem _ hi⟩

/-- Where a half's routes start: each from a controller's window, at its file and stop. -/
theorem planSide_route {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))} {k : Nat}
    {r : Route} (hr : r ∈ (planSide Y0 ctrls terms k).routes) :
    ∃ c ∈ ctrls, (c.rv = true ∧ r.x = c.X + 19 ∧ r.lit = (c.idx, true) ∧
        r.stopY = (if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19)) ∨
      (c.rnotV = true ∧ r.x = c.X + 13 ∧ r.lit = (c.idx, false) ∧
        r.stopY = (if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14)) ∨
      (c.rc = true ∧ r.x = c.X + 7 ∧ r.lit = (c.idx, true) ∧
        r.stopY = (if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7)) := by
  simp only [planSide, List.mem_map] at hr
  obtain ⟨⟨⟨x, sy, l⟩, i⟩, hm, rfl⟩ := hr
  have h := List.mem_mergeSort.mp (mem_numbered hm)
  simp only [List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · cases hv : c.rv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
      List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · cases hv : c.rnotV <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
      List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · cases hv : c.rc <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
      List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- Each literal a controller sends up has its route. -/
theorem planSide_route_of {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {c : Ctrl} (hc : c ∈ ctrls) {b : Bool}
    (h : (b = true ∧ (c.rv = true ∨ c.rc = true)) ∨ (b = false ∧ c.rnotV = true)) :
    ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.lit = (c.idx, b) := by
  have key : ∀ e ∈ ctrls.flatMap (fun c =>
      (if c.rv then [((c.X + 19, if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19,
        (c.idx, true)) : Int × Int × (Nat × Bool))] else []) ++
      (if c.rnotV then [(c.X + 13, if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14,
        (c.idx, false))] else []) ++
      (if c.rc then [(c.X + 7, if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7,
        (c.idx, true))] else [])),
      ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.lit = e.2.2 := by
    intro e he
    have he' := (List.mem_mergeSort (le := fun a b => decide (a.1 ≤ b.1))).mpr he
    obtain ⟨i, hi⟩ := exists_mem_numbered (j := 0) he'
    simp only [planSide, List.mem_map]
    exact ⟨_, ⟨(e, i), hi, rfl⟩, rfl⟩
  rcases h with ⟨rfl, hv | hv⟩ | ⟨rfl, hv⟩
  · exact key (c.X + 19, if c.flip then Y0 - 12 + 23 - 19 else Y0 - 12 + 19, (c.idx, true))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)
  · exact key (c.X + 7, if c.flip then Y0 - 12 + 23 - 7 else Y0 - 12 + 7, (c.idx, true))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)
  · exact key (c.X + 13, if c.flip then Y0 - 12 + 23 - 14 else Y0 - 12 + 14, (c.idx, false))
      (List.mem_flatMap.mpr ⟨c, hc, by simp [hv]⟩)

/-- A literal of a side's term: a controller's, and the side's own only set. -/
theorem termsOf_lit {n : Nat} {φ : CNF} (H : QOK n φ) {s : Side} {tm : List (Nat × Bool)}
    (htm : tm ∈ termsOf n φ s) {v : Nat} {b : Bool} (hl : (v, b) ∈ tm) :
    v < 4 * n + 1 + 2 * (kOf φ - 2) ∧ (b = false → ownerOf n (kOf φ) v ≠ s) := by
  obtain ⟨tm0, ok, he, hm⟩ := specOf_term (t := 0) (c := 0) (w := .W) H s htm
  rw [he] at hl
  rcases pad_mem hl with h | ⟨m, hm', he'⟩
  · have := ok.le _ h
    refine ⟨by simp at this; omega, fun hb => ?_⟩
    subst hb
    exact ok.neg v h
  · rw [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨(hm m hm').2.2, fun _ => (hm m hm').1⟩

/-- **Every literal of a side's terms has its route** in the side's half. -/
theorem termsOf_route {n : Nat} {φ : CNF} (H : QOK n φ) {s : Side} (Y0 : Int)
    {tm : List (Nat × Bool)} (htm : tm ∈ termsOf n φ s) {l : Nat × Bool} (hl : l ∈ tm) :
    ∃ r ∈ (planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)).routes, r.lit = l := by
  obtain ⟨v, b⟩ := l
  obtain ⟨hv, hneg⟩ := termsOf_lit H htm hl
  have hc := List.mem_of_getElem? (ctrlsOf_getElem? n φ s hv)
  refine planSide_route_of hc ?_
  cases b with
  | true =>
    refine Or.inl ⟨rfl, ?_⟩
    by_cases ho : ownerOf n (kOf φ) v = s
    · right; simp only [ho]; simp <;> exact ⟨tm, htm, hl⟩
    · left; simp; exact ⟨ho, tm, htm, hl⟩
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    have ho := hneg rfl
    simp [ho] <;> exact ⟨tm, htm, hl⟩

/-! ## The clocks -/

theorem planSide_clock {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {cl : Clock} (h : cl ∈ (planSide Y0 ctrls terms k).clocks) :
    ∃ c ∈ ctrls, c.clock = true ∧
      cl.x = c.X + (if c.flip then (ctrlOf k).cornerW.1 else (ctrlOf k).cornerB.1) ∧
      cl.zy = (if c.flip then Y0 - 12 + 23 - (ctrlOf k).cornerW.2
        else Y0 - 12 + (ctrlOf k).cornerB.2) := by
  simp only [planSide, List.mem_filterMap] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  cases hk : c.clock <;> simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
    Option.some.injEq] at h
  subst h
  cases c.flip <;> simp

theorem planSide_clock_of {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {c : Ctrl} (hc : c ∈ ctrls) (hk : c.clock = true) :
    ∃ cl ∈ (planSide Y0 ctrls terms k).clocks,
      cl.x = c.X + (if c.flip then (ctrlOf k).cornerW.1 else (ctrlOf k).cornerB.1) := by
  simp only [planSide, List.mem_filterMap]
  refine ⟨_, ⟨c, hc, ite_eq_left hk⟩, ?_⟩
  cases c.flip <;> simp

/-! ## The files -/

theorem le_foldl_max : ∀ (l : List Int) (a : Int), a ≤ l.foldl max a
  | [], _ => Int.le_refl _
  | b :: l, a => by
    rw [List.foldl_cons]
    exact Int.le_trans (Int.le_max_left a b) (le_foldl_max l _)

theorem mem_le_foldl_max : ∀ {l : List Int} {x : Int} (a : Int), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => by cases h
  | b :: l, x, a, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_trans (Int.le_max_right a x) (le_foldl_max l _)
    · exact mem_le_foldl_max _ h

/-- The clause files: on the files (x = 1 mod 6), twelve or more right of every route and clock. -/
theorem planSide_file {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {fx : Int} (h : fx ∈ (planSide Y0 ctrls terms k).file) :
    fx % 6 = 1 ∧ 12 ≤ fx ∧ (∀ r ∈ (planSide Y0 ctrls terms k).routes, r.x + 12 ≤ fx) ∧
      (∀ cl ∈ (planSide Y0 ctrls terms k).clocks, cl.x + 12 ≤ fx) := by
  have e : ∀ fx ∈ (planSide Y0 ctrls terms k).file, ∃ j : Nat, fx = nextFile
      (((planSide Y0 ctrls terms k).routes.map (·.x) ++
        (planSide Y0 ctrls terms k).clocks.map (·.x)).foldl max 0 + 12) + 12 * (j : Int) := by
    intro fx h
    simp only [planSide, List.mem_map, List.mem_range] at h
    obtain ⟨j, -, rfl⟩ := h
    exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := e fx h
  have h0 := le_foldl_max ((planSide Y0 ctrls terms k).routes.map (·.x) ++
      (planSide Y0 ctrls terms k).clocks.map (·.x)) 0
  refine ⟨by unfold nextFile; omega, by unfold nextFile; omega, fun r hr => ?_, fun cl hcl => ?_⟩
  · have hm : r.x ∈ (planSide Y0 ctrls terms k).routes.map (·.x) ++
        (planSide Y0 ctrls terms k).clocks.map (·.x) :=
      List.mem_append_left _ (List.mem_map_of_mem (f := (·.x)) hr)
    have := mem_le_foldl_max 0 hm
    unfold nextFile; omega
  · have hm : cl.x ∈ (planSide Y0 ctrls terms k).routes.map (·.x) ++
        (planSide Y0 ctrls terms k).clocks.map (·.x) :=
      List.mem_append_right _ (List.mem_map_of_mem (f := (·.x)) hcl)
    have := mem_le_foldl_max 0 hm
    unfold nextFile; omega

theorem planSide_turnFile {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} {a : Int} (h : a ∈ (planSide Y0 ctrls terms k).turnFile) :
    a + 6 ∈ (planSide Y0 ctrls terms k).file := by
  have e : (planSide Y0 ctrls terms k).turnFile =
      (planSide Y0 ctrls terms k).file.map (· - 6) := rfl
  rw [e, List.mem_map] at h
  obtain ⟨fx, hfx, rfl⟩ := h
  rwa [Int.sub_add_cancel]

theorem getLastD_mem {α : Type} : ∀ (l : List α) (d : α), l.getLastD d ∈ l ∨ l = []
  | [], _ => Or.inr rfl
  | a :: l, d => by
    left
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
    exact List.getLast_mem _

/-- White's king stands at least four columns in, and four right of the last turn's file. -/
theorem planSide_kx {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))} {k : Nat} :
    4 ≤ (planSide Y0 ctrls terms k).kx ∧
      (terms ≠ [] → (planSide Y0 ctrls terms k).kx + 2 ∈ (planSide Y0 ctrls terms k).file) := by
  have e : (planSide Y0 ctrls terms k).kx =
      (planSide Y0 ctrls terms k).turnFile.getLastD 0 + 4 := rfl
  have hlen : (planSide Y0 ctrls terms k).turnFile.length = terms.length := by
    simp [planSide]
  rcases getLastD_mem (planSide Y0 ctrls terms k).turnFile 0 with h | h
  · have h6 := planSide_turnFile h
    have := (planSide_file h6).2.1
    refine ⟨by omega, fun _ => ?_⟩
    rw [e, show (planSide Y0 ctrls terms k).turnFile.getLastD 0 + 4 + 2 =
      (planSide Y0 ctrls terms k).turnFile.getLastD 0 + 6 by omega]
    exact h6
  · rw [h] at hlen e
    refine ⟨by rw [e]; decide, fun hne => ?_⟩
    exact absurd (List.eq_nil_of_length_eq_zero hlen.symm) hne

/-! ## The region's rows -/

section Rows

variable {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))} {k : Nat}

/-- Every route's diagonal lies 12 or more over the region's bottom. -/
theorem planSide_route_o {r : Route} (hr : r ∈ (planSide Y0 ctrls terms k).routes) :
    (planSide Y0 ctrls terms k).bottom + 12 ≤ r.o := by
  have h := List.mem_map_of_mem (f := (·.o)) hr
  rw [planSide_routes_o, mem_progr] at h
  obtain ⟨m, -, h⟩ := h
  omega

theorem planSide_top_ge :
    (planSide Y0 ctrls terms k).bottom + 12 ≤ (planSide Y0 ctrls terms k).top := by
  have e : (planSide Y0 ctrls terms k).top =
      ((planSide Y0 ctrls terms k).routes.head?.map (·.o)).getD
        ((planSide Y0 ctrls terms k).bottom + 12) := rfl
  rw [e]
  cases h : (planSide Y0 ctrls terms k).routes.head? with
  | none => exact Int.le_refl _
  | some r => exact planSide_route_o (List.mem_of_head? h)

theorem planSide_dA : (planSide Y0 ctrls terms k).dA = (planSide Y0 ctrls terms k).top + 16 := rfl

theorem planSide_Y0 : (planSide Y0 ctrls terms k).Y0 = Y0 := rfl
theorem planSide_base : (planSide Y0 ctrls terms k).base = Y0 - 12 := rfl
theorem planSide_k : (planSide Y0 ctrls terms k).k = k := rfl
theorem planSide_ctrls : (planSide Y0 ctrls terms k).ctrls = ctrls := rfl
theorem planSide_terms : (planSide Y0 ctrls terms k).terms = terms := rfl

/-- The clause islands: where a clause file crosses the diagonal of one of its term's routes,
    if every literal has its route. -/
theorem planSide_cisl
    (hlit : ∀ t ∈ terms, ∀ l ∈ t, ∃ r ∈ (planSide Y0 ctrls terms k).routes, r.lit = l)
    {q : Int × Int} (hq : q ∈ (planSide Y0 ctrls terms k).cisl) :
    ∃ fx ∈ (planSide Y0 ctrls terms k).file, ∃ r ∈ (planSide Y0 ctrls terms k).routes,
      q = (fx, fx + r.o) := by
  have e : (planSide Y0 ctrls terms k).cisl = (terms.zip (planSide Y0 ctrls terms k).file).flatMap
      fun (t, fx) => t.map fun l =>
        (fx, fx + (((planSide Y0 ctrls terms k).routes.find? (·.lit = l)).map (·.o)).getD 0) := rfl
  rw [e, List.mem_flatMap] at hq
  obtain ⟨⟨t, fx⟩, htf, hq⟩ := hq
  rw [List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  refine ⟨fx, (List.of_mem_zip htf).2, ?_⟩
  obtain ⟨r, hr, hrl⟩ := hlit t (List.of_mem_zip htf).1 l hl
  cases hf : (planSide Y0 ctrls terms k).routes.find? (·.lit = l) with
  | none =>
    have := List.find?_eq_none.mp hf r hr
    simp [hrl] at this
  | some r' => exact ⟨r', List.mem_of_find?_eq_some hf, by simp⟩

end Rows

/-! ## The board's size -/

section Build

variable {n : Nat} {φ : CNF}

theorem build_B : (build n φ).B = mkHalf (build n φ).N
    (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)) := rfl

theorem build_W : (build n φ).W = mkHalf (build n φ).N
    (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)) := rfl

theorem build_Y0 :
    (build n φ).Y0 = even (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).need := rfl

theorem build_N : (build n φ).N =
    even ((build n φ).Y0 + (planSide 0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).need) := rfl

theorem even_ge (a : Int) : a ≤ even a := by unfold even; omega

/-- The coup de grace's diagonal and the king's corner over the region's bottom. -/
theorem planSide_need_ge {Y0 : Int} {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} :
    (planSide Y0 ctrls terms k).bottom + 71 - Y0 ≤ (planSide Y0 ctrls terms k).need := by
  have h1 := (planSide_kx (Y0 := Y0) (ctrls := ctrls) (terms := terms) (k := k)).1
  have h2 := planSide_top_ge (Y0 := Y0) (ctrls := ctrls) (terms := terms) (k := k)
  have h3 := planSide_ocdg Y0 ctrls terms k
  have e : (planSide Y0 ctrls terms k).need = (planSide Y0 ctrls terms k).kx +
      (planSide Y0 ctrls terms k).ocdg + 3 - Y0 := rfl
  omega

/-- **The seam lies high enough** for White's half under it: its region and king fit. -/
theorem build_Y0_ge (k : Nat) (hk : kOf φ = k) : (ctrlOf k).bottom + 59 ≤ (build n φ).Y0 := by
  subst hk
  have h := planSide_need_ge (Y0 := 0) (ctrls := ctrlsOf n φ .W) (terms := termsOf n φ .W)
    (k := kOf φ)
  rw [planSide_bottom] at h
  have := even_ge (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).need
  rw [build_Y0]
  omega

theorem build_N_ge (k : Nat) (hk : kOf φ = k) :
    (build n φ).Y0 + (ctrlOf k).bottom + 59 ≤ (build n φ).N := by
  subst hk
  have h := planSide_need_ge (Y0 := 0) (ctrls := ctrlsOf n φ .B) (terms := termsOf n φ .B)
    (k := kOf φ)
  rw [planSide_bottom] at h
  have := even_ge ((build n φ).Y0 + (planSide 0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).need)
  rw [build_N]
  omega

theorem termsOf_W_ne : termsOf n φ .W ≠ [] := by
  have e : termsOf n φ .W = (LatticeChess.Race.bLoseJS n).map
      (LatticeChess.Race.pad (kOf φ) (4 * n + 1)) := rfl
  rw [e]
  simp [LatticeChess.Race.bLoseJS]

/-- **The controllers lie well inside the board**: White's half's last clock, and the clause
    files right of it, push White's king, so the seam and the board's top, past them. -/
theorem build_N_cols : 66 * ((4 * n + 1 + 2 * (kOf φ - 2) : Nat) : Int) + 80 ≤ (build n φ).Y0 := by
  have hk3 := LatticeChess.Race.kOf_ge (φ := φ)
  have hi : 4 * n + 2 * (kOf φ - 2) < 4 * n + 1 + 2 * (kOf φ - 2) := by omega
  have hc := List.mem_of_getElem? (ctrlsOf_getElem? n φ .W hi)
  have ho : ownerOf n (kOf φ) (4 * n + 2 * (kOf φ - 2)) = .W :=
    LatticeChess.Race.ownerOf_KW (by omega)
  obtain ⟨cl, hcl, hx⟩ := planSide_clock_of (Y0 := 0) (terms := termsOf n φ .W) (k := kOf φ) hc
    (by simp [ho])
  have hf := planSide_file ((planSide_kx (Y0 := 0) (ctrls := ctrlsOf n φ .W)
    (terms := termsOf n φ .W) (k := kOf φ)).2 (termsOf_W_ne (n := n) (φ := φ)))
  have h1 := hf.2.2.2 cl hcl
  simp only [ho, bne_self_eq_false, Bool.not_false, ↓reduceIte] at hx
  have hz := zxOf_ge (ctrlOf (kOf φ)).NW
  have ez : (ctrlOf (kOf φ)).cornerW.1 = zxOf (ctrlOf (kOf φ)).NW := rfl
  have h2 := planSide_need_ge (Y0 := 0) (ctrls := ctrlsOf n φ .W) (terms := termsOf n φ .W)
    (k := kOf φ)
  have h3 := ctrlOf_bottom (kOf φ)
  rw [planSide_bottom] at h2
  have e : (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).need =
      (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).kx +
      (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).ocdg + 3 - 0 := rfl
  have h4 := planSide_top_ge (Y0 := 0) (ctrls := ctrlsOf n φ .W) (terms := termsOf n φ .W)
    (k := kOf φ)
  have h5 := planSide_ocdg 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)
  rw [planSide_bottom] at h4
  have := even_ge (planSide 0 (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).need
  rw [build_Y0]
  have hNW : (ctrlOf (kOf φ)).NW = 4 * (kOf φ : Int) := rfl
  push_cast at hx ⊢
  omega

end Build

end LatticeChess.Instance

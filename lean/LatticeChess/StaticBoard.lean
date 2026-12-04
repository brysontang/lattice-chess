/-
  Lattice Chess N×N — The static lemma on the board of every QBF
  ==============================================================
  On the board `build` lays out for a QBF with terms of up to four literals, no piece but the
  kings, outside the controllers' windows (`inWindows`), can move at the start
  (`build_stuck`), nor later while the 3 × 3 square around it is as at the start
  (`build_stuck_at`). Each half's frame is stuck from its seam to the top edge (`half_stuckAt`):
  under the region by `low_stuckAt`, over it by `Lay.region_stuckAt`, given the layout `Lay`
  (`lay_exists`). The layout's last condition, the board's top two or three rows over the
  half's king, holds because how high a half needs the board does not depend on where its
  seam lies (`planSide_need_eq`, `build_topB`, `build_topW`). A square stuck in a half's frame
  is stuck on the board (`stuckN_B`, `stuckN_W`): the frames are the board, White's turned
  over with the colours swapped (`frame_B`, `frame_W`, `swap_swap`), and no square of a half
  is the pictures' off-board letter `'#'` (`Half.cell_ne`).
-/
import LatticeChess.StaticRegion

namespace LatticeChess.Instance

open LatticeChess.Race (Side kOf QOK)
open LatticeChess.G3 (CNF)
open LatticeChess.Rules

/-! ## Swapping the colours -/

theorem toNat_toLower (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  unfold Char.toLower
  split
  · rename_i h
    simp only [UInt32.le_iff_toNat_le] at h
    have e1 : ('A' : Char).val.toNat = 65 := rfl
    have e2 : ('Z' : Char).val.toNat = 90 := rfl
    rw [ite_eq_left (by simp only [Char.toNat] at *; omega)]
    simp only [Char.toNat, UInt32.toNat_add]
    have e3 : (('a' : Char).val - ('A' : Char).val).toNat = 32 := rfl
    rw [e3]; omega
  · rename_i h
    simp only [UInt32.le_iff_toNat_le] at h
    have e1 : ('A' : Char).val.toNat = 65 := rfl
    have e2 : ('Z' : Char).val.toNat = 90 := rfl
    rw [ite_eq_right (by simp only [Char.toNat] at *; omega)]

theorem toNat_toUpper (c : Char) :
    c.toUpper.toNat = if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 32 else c.toNat := by
  unfold Char.toUpper
  split
  · rename_i h
    simp only [UInt32.le_iff_toNat_le] at h
    have e1 : ('a' : Char).val.toNat = 97 := rfl
    have e2 : ('z' : Char).val.toNat = 122 := rfl
    rw [ite_eq_left (by simp only [Char.toNat] at *; omega)]
    simp only [Char.toNat, UInt32.toNat_add]
    have e3 : (('A' : Char).val - ('a' : Char).val).toNat = 4294967264 := rfl
    rw [e3]; omega
  · rename_i h
    simp only [UInt32.le_iff_toNat_le] at h
    have e1 : ('a' : Char).val.toNat = 97 := rfl
    have e2 : ('z' : Char).val.toNat = 122 := rfl
    rw [ite_eq_right (by simp only [Char.toNat] at *; omega)]

theorem isUpper_iff (c : Char) : c.isUpper = true ↔ 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  unfold Char.isUpper
  simp only [decide_eq_true_eq, UInt32.le_iff_toNat_le, Char.toNat]
  have e1 : ('A' : Char).val.toNat = 65 := rfl
  have e2 : ('Z' : Char).val.toNat = 90 := rfl
  rw [e1, e2]

/-- **Swapping the colours twice changes nothing**, on every letter. -/
theorem swap_swap (c : Char) : swap (swap c) = c := by
  have hd : ('.' : Char).toNat = 46 := rfl
  have l1 := toNat_toLower c
  have u1 := toNat_toUpper c
  have i1 := isUpper_iff c
  unfold swap
  by_cases h0 : c = '.'
  · subst h0; rfl
  have h0' : c.toNat ≠ 46 := fun h => h0 (Char.toNat_inj.mp (h.trans hd.symm))
  rw [ite_eq_right h0]
  by_cases hu : c.isUpper = true
  · rw [ite_eq_left hu]
    have hr := i1.mp hu
    have hn : c.toLower ≠ '.' := fun h => by
      have := congrArg Char.toNat h; rw [l1] at this; split at this <;> omega
    have hu' : ¬ c.toLower.isUpper = true := by
      rw [isUpper_iff, l1]; split <;> omega
    rw [ite_eq_right hn, ite_eq_right hu']
    apply Char.toNat_inj.mp
    rw [toNat_toUpper, l1]; split <;> split <;> omega
  · rw [ite_eq_right hu]
    by_cases hl : 97 ≤ c.toNat ∧ c.toNat ≤ 122
    · have hn : c.toUpper ≠ '.' := fun h => by
        have := congrArg Char.toNat h; rw [u1] at this; split at this <;> omega
      have hu' : c.toUpper.isUpper = true := by
        rw [isUpper_iff, u1, ite_eq_left hl]; omega
      rw [ite_eq_right hn, ite_eq_left hu']
      apply Char.toNat_inj.mp
      have l2 := toNat_toLower c.toUpper
      rw [u1, ite_eq_left hl] at l2
      rw [l2]
      split <;> omega
    · have e : c.toUpper = c := Char.toNat_inj.mp (by rw [u1, ite_eq_right hl])
      rw [e, ite_eq_right h0, ite_eq_right hu, e]

theorem swap_hash : swap '#' = '#' := by decide

theorem swap_ne_hash {c : Char} (h : c ≠ '#') : swap c ≠ '#' := fun e => by
  apply h; rw [← swap_swap c, e, swap_hash]


/-! ## No square of a half reads as off the board -/

/-- An optional letter other than `'#'`. -/
def NoHash (o : Option Char) : Prop := o ≠ some '#'

theorem NoHash.none' : NoHash none := fun e => by cases e
theorem NoHash.some' {c : Char} (h : c ≠ '#') : NoHash (some c) :=
  fun e => h (Option.some.inj e)
theorem NoHash.orElse' {a b : Option Char} (ha : NoHash a) (hb : NoHash b) :
    NoHash (a <|> b) := by
  cases a with
  | none => exact hb
  | some c => exact ha
theorem NoHash.ite' {p : Prop} [Decidable p] {a b : Option Char} (ha : NoHash a)
    (hb : NoHash b) : NoHash (if p then a else b) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb
theorem NoHash.getD' {o : Option Char} {c : Char} (ho : NoHash o) (hc : c ≠ '#') :
    o.getD c ≠ '#' := by
  cases o with
  | none => exact hc
  | some d => exact fun e => ho (congrArg Option.some e)
theorem NoHash.map_swap {o : Option Char} (h : NoHash o) : NoHash (o.map swap) := by
  cases o with
  | none => exact NoHash.none'
  | some c => exact NoHash.some' (swap_ne_hash fun e => h (congrArg Option.some e))
theorem NoHash.foldl' {α : Type} {g : Option Char → α → Option Char} :
    ∀ {l : List α} {init : Option Char}, (∀ acc, ∀ a ∈ l, NoHash acc → NoHash (g acc a)) →
      NoHash init → NoHash (l.foldl g init)
  | [], _, _, h => h
  | a :: l, init, hg, h => NoHash.foldl' (l := l) (init := g init a)
      (fun acc b hb => hg acc b (List.mem_cons_of_mem _ hb)) (hg init a List.mem_cons_self h)

theorem ne_hash_ite {p : Prop} [Decidable p] {a b : Char} (ha : a ≠ '#') (hb : b ≠ '#') :
    (if p then a else b) ≠ '#' := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

theorem Patch.noHash {p : Patch} (hp : ∀ e ∈ p.cells, e.2.2 ≠ '#') (dx dy : Int) :
    NoHash (p.cell dx dy) := by
  unfold Patch.cell
  split
  · exact NoHash.none'
  · exact NoHash.foldl' (fun acc e he h => NoHash.ite' (NoHash.some' (hp e he)) h) NoHash.none'

theorem Patch.cellAny_noHash {p : Patch} (hp : ∀ e ∈ p.cells, e.2.2 ≠ '#')
    (pts : List (Int × Int)) (x y : Int) : NoHash (p.cellAny pts x y) := by
  unfold Patch.cellAny
  exact NoHash.foldl' (fun acc q _ h => NoHash.orElse' (Patch.noHash hp _ _) h) NoHash.none'

theorem lastWrite_noHash {w : List (Int × Int × Char)} (hw : ∀ e ∈ w, e.2.2 ≠ '#')
    (x y : Int) : NoHash (lastWrite w x y) := by
  unfold lastWrite
  exact NoHash.foldl' (fun acc e he h => NoHash.ite' (NoHash.some' (hw e he)) h) NoHash.none'

theorem islandP_ok : ∀ e ∈ islandP.cells, e.2.2 ≠ '#' := by decide
theorem strictP_ok : ∀ e ∈ strictP.cells, e.2.2 ≠ '#' := by decide
theorem islandGate_ok : ∀ e ∈ islandGate.cells, e.2.2 ≠ '#' := by decide
theorem cdgCorner_ok : ∀ e ∈ cdgCorner.cells, e.2.2 ≠ '#' := by decide
theorem altar3_ok : ∀ e ∈ altar3.cells, e.2.2 ≠ '#' := by decide
theorem altar4_ok : ∀ e ∈ altar4.cells, e.2.2 ≠ '#' := by decide
theorem turnP_ok : ∀ e ∈ turnP.cells, e.2.2 ≠ '#' := by decide
theorem lineEntry0_ok : ∀ e ∈ lineEntry0.cells, e.2.2 ≠ '#' := by decide
theorem lineEntry1_ok : ∀ e ∈ lineEntry1.cells, e.2.2 ≠ '#' := by decide
theorem lineExit_ok : ∀ e ∈ lineExit.cells, e.2.2 ≠ '#' := by decide
theorem clockCorner_ok : ∀ e ∈ clockCorner.cells, e.2.2 ≠ '#' := by decide

theorem getD_mem_or {α : Type} (l : List α) (i : Nat) (d : α) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

theorem vBand_ne (k x : Int) : vBand k x ≠ '#' := by
  unfold vBand
  have h1 : ∀ s ∈ ["pp", "PP", ".p", "BP", ".P", "BP"], ∀ c ∈ s.toList, c ≠ '#' := by decide
  have h2 : ∀ c ∈ "PP".toList, c ≠ '#' := by decide
  generalize hs : ["pp", "PP", ".p", "BP", ".P", "BP"].getD (k - 1).toNat "PP" = s
  have h3 : ∀ c ∈ s.toList, c ≠ '#' := by
    rcases getD_mem_or ["pp", "PP", ".p", "BP", ".P", "BP"] (k - 1).toNat "PP" with h | h
    · rw [hs] at h; exact h1 s h
    · rw [hs] at h; rw [h]; exact h2
  rcases getD_mem_or s.toList (if x % 2 = 1 then 0 else 1) 'P' with h | h
  · exact h3 _ h
  · rw [h]; decide

theorem delayZone_ne (k : Int) : delayZone k ≠ '#' := by
  unfold delayZone
  rcases getD_mem_or ".pP.BP".toList (k - 1).toNat '.' with h | h
  · exact (by decide : ∀ c ∈ ".pP.BP".toList, c ≠ '#') _ h
  · rw [h]; decide

theorem ctrlRows_ok : ∀ r ∈ ctrlRows.toList, ∀ c ∈ r.toList, c ≠ '#' := by decide +kernel

theorem ctrlRow_ne (x y : Int) : ctrlRow x y ≠ '#' := by
  unfold ctrlRow
  cases h1 : ctrlRows[(29 - y).toNat]? with
  | none => simp only [Option.bind_none, Option.getD_none]; decide
  | some r =>
    cases h2 : r[x.toNat]? with
    | none => simp only [Option.bind_some, h2, Option.getD_none]; decide
    | some c =>
      simp only [Option.bind_some, h2, Option.getD_some]
      exact ctrlRows_ok r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h1)) c
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2))


theorem blackRouteAt_noHash (n sb zx top x y : Int) : NoHash (blackRouteAt n sb zx top x y) := by
  unfold blackRouteAt
  dsimp only
  refine NoHash.orElse' (Patch.noHash clockCorner_ok _ _) (NoHash.orElse'
    (NoHash.ite' (NoHash.some' (by decide)) NoHash.none') (NoHash.orElse'
    (Patch.noHash lineExit_ok _ _) (NoHash.orElse' ?_ (NoHash.orElse'
    (NoHash.ite' (NoHash.some' (ne_hash_ite (by decide) (delayZone_ne _))) NoHash.none')
    (NoHash.orElse' (NoHash.ite' (NoHash.some' (by decide)) NoHash.none')
    (NoHash.ite' (NoHash.ite' (NoHash.some' (vBand_ne _ _))
      (NoHash.ite' (NoHash.some' (by decide)) NoHash.none')) NoHash.none'))))))
  split
  · exact Patch.noHash lineEntry0_ok _ _
  · exact Patch.noHash lineEntry1_ok _ _

theorem whiteRouteAt_noHash (n sb zx top x y : Int) : NoHash (whiteRouteAt n sb zx top x y) := by
  unfold whiteRouteAt
  dsimp only
  exact NoHash.ite' (NoHash.some' (ne_hash_ite (by decide) (ne_hash_ite
    (swap_ne_hash (vBand_ne _ _)) (by decide)))) (NoHash.map_swap (blackRouteAt_noHash _ _ _ _ _ _))

theorem ctrlMapAt_noHash (flip constant : Bool) (k : Nat) (clock : Bool) (x y : Int) :
    NoHash (ctrlMapAt flip constant k clock x y) := by
  unfold ctrlMapAt
  dsimp only
  refine NoHash.ite' NoHash.none' (NoHash.orElse' ?_ (NoHash.ite' (NoHash.some'
    (ne_hash_ite (by decide) (ne_hash_ite (by decide) (ne_hash_ite (by decide)
      (ne_hash_ite (by decide) (ctrlRow_ne _ _)))))) NoHash.none'))
  split
  · exact whiteRouteAt_noHash _ _ _ _ _ _
  · exact blackRouteAt_noHash _ _ _ _ _ _

theorem ctrlAt_noHash (P : Plan) (x y : Int) : NoHash (P.ctrlAt x y) := by
  unfold Plan.ctrlAt
  refine NoHash.foldl' (fun acc c _ h => ?_) NoHash.none'
  split
  · rename_i p0 hp0
    have h0 : p0 ≠ '#' := fun e => ctrlMapAt_noHash _ _ _ _ _ _ (hp0.trans (congrArg _ e))
    dsimp only
    exact NoHash.ite' h (NoHash.some' (ne_hash_ite (swap_ne_hash h0) h0))
  · exact h

theorem at0_ne (G : Grid) (x y : Int) : G.at0 x y ≠ '#' := by
  unfold Grid.at0
  dsimp only
  repeat' split
  all_goals decide

theorem base_ne (G : Grid) (x y : Int) : G.base x y ≠ '#' := by
  unfold Grid.base
  repeat' split
  all_goals first | decide | exact at0_ne _ _ _

theorem foldl_inv {α β : Type} (P : β → Prop) {g : β → α → β} (hg : ∀ b a, P b → P (g b a)) :
    ∀ (l : List α) (init : β), P init → P (l.foldl g init)
  | [], _, h => h
  | a :: l, init, h => foldl_inv P hg l (g init a) (hg init a h)

/-- The top edge's fixes are pawns and bishops. -/
theorem fixes_ok (G : Grid) : ∀ e ∈ G.fixes, e.2.2 ≠ '#' := by
  unfold Grid.fixes
  dsimp only
  apply foldl_inv (fun w : List (Int × Int × Char) => ∀ e ∈ w, e.2.2 ≠ '#')
  · intro w o hw
    split
    · exact hw
    · split
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hw e he
        · rw [List.mem_singleton.mp he]; show ('p' : Char) ≠ '#'; decide
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hw e he
        · rw [List.mem_singleton.mp he]; show ('P' : Char) ≠ '#'; decide
  · intro e he
    obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp he
    split at hm
    · rw [← Option.some.inj hm]; show ('b' : Char) ≠ '#'; decide
    · cases hm

theorem gridCell_ne (G : Grid) {fx : List (Int × Int × Char)} (hfx : ∀ e ∈ fx, e.2.2 ≠ '#')
    (x y : Int) : G.cell fx x y ≠ '#' := by
  unfold Grid.cell
  refine ne_hash_ite (by decide) (ne_hash_ite (by decide) (NoHash.getD' ?_ (base_ne _ _ _)))
  exact NoHash.orElse' (Patch.cellAny_noHash strictP_ok _ _ _) (NoHash.orElse'
    (Patch.cellAny_noHash islandP_ok _ _ _) (NoHash.ite' (lastWrite_noHash hfx _ _) NoHash.none'))

theorem capLayer_noHash (caps : List (Route × Int)) (N x y : Int) :
    NoHash (capLayer caps N x y) := by
  unfold capLayer
  exact NoHash.foldl' (fun acc rc _ h => NoHash.orElse' (Patch.noHash islandGate_ok _ _)
    (NoHash.orElse' (NoHash.ite' (NoHash.some' (ne_hash_ite (by decide) (by decide)))
      NoHash.none') h)) NoHash.none'

theorem bandAt_noHash (P : Plan) (G : Grid) (x y : Int) : NoHash (P.bandAt G x y) := by
  unfold Plan.bandAt
  dsimp only
  exact NoHash.ite' (NoHash.ite' (NoHash.some' (by decide))
    (NoHash.ite' (NoHash.some' (by decide)) NoHash.none')) NoHash.none'

theorem altarLayer_noHash (P : Plan) (bs : List (List (Int × Int))) (x y : Int) :
    NoHash (P.altarLayer bs x y) := by
  unfold Plan.altarLayer
  refine NoHash.foldl' (fun acc fb _ h => ?_) NoHash.none'
  dsimp only
  refine NoHash.orElse' (Patch.noHash turnP_ok _ _) (NoHash.orElse'
    (NoHash.ite' (NoHash.some' (by decide)) NoHash.none') (NoHash.orElse' ?_ (NoHash.orElse'
    (NoHash.ite' (NoHash.some' (by decide)) NoHash.none') (NoHash.orElse'
    (NoHash.ite' (NoHash.some' (by decide)) NoHash.none') h))))
  split
  · exact Patch.noHash altar4_ok _ _
  · exact Patch.noHash altar3_ok _ _

theorem kingAt_noHash (P : Plan) (N x y : Int) : NoHash (P.kingAt N x y) := by
  unfold Plan.kingAt
  exact NoHash.orElse' (Patch.noHash cdgCorner_ok _ _) (NoHash.ite' (NoHash.some' (by decide))
    (NoHash.ite' (NoHash.some' (by decide)) (NoHash.ite' (NoHash.some' (by decide))
      NoHash.none')))

/-- **No square of a half is `'#'`**, the off-board letter of the pictures. -/
theorem Half.cell_ne (H : Half) (hfx : ∀ e ∈ H.fixes, e.2.2 ≠ '#') (x y : Int) :
    H.cell x y ≠ '#' := by
  unfold Half.cell Plan.upToBand Plan.upToStairs
  exact NoHash.getD' (NoHash.orElse' (kingAt_noHash _ _ _ _) (altarLayer_noHash _ _ _ _))
    (NoHash.getD' (NoHash.orElse' (bandAt_noHash _ _ _ _) (capLayer_noHash _ _ _ _))
      (ne_hash_ite (by decide) (ne_hash_ite (by decide)
        (NoHash.getD' (ctrlAt_noHash _ _ _) (gridCell_ne _ hfx _ _)))))

theorem mkHalf_ne (N : Int) (P : Plan) (x y : Int) : (mkHalf N P).cell x y ≠ '#' :=
  Half.cell_ne _ (fixes_ok _) x y

/-! ## The board's top over each half's king -/

theorem numbered_fst {α : Type} : ∀ (l : List α) (i : Nat), (numbered l i).map (·.1) = l
  | [], _ => rfl
  | a :: l, i => by
    show (a, i).1 :: (numbered l (i + 1)).map (·.1) = a :: l
    rw [numbered_fst l (i + 1)]

/-- The routes' files, before `planSide` sorts them. -/
def rawXs (ctrls : List Ctrl) : List Int :=
  ctrls.flatMap fun c => (if c.rv then [c.X + 19] else []) ++
    (if c.rnotV then [c.X + 13] else []) ++ (if c.rc then [c.X + 7] else [])

theorem rawRoutes_xs (Y0 : Int) (ctrls : List Ctrl) :
    (rawRoutes Y0 ctrls).map (·.1) = rawXs ctrls := by
  unfold rawRoutes rawXs
  rw [List.map_flatMap]
  congr 1
  funext c
  simp only [List.map_append]
  cases c.rv <;> cases c.rnotV <;> cases c.rc <;> rfl

theorem planSide_routes_x (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool)))
    (k : Nat) : (planSide Y0 ctrls terms k).routes.map (·.x) =
      (rawXs ctrls).mergeSort fun a b => decide (a ≤ b) := by
  rw [planSide_routes_eq, List.map_map]
  have e : ∀ l : List ((Int × Int × (Nat × Bool)) × Nat),
      l.map (fun p => p.1.1) = (l.map (·.1)).map (·.1) := fun l => by rw [List.map_map]; rfl
  refine (e _).trans ?_
  rw [numbered_fst, List.map_mergeSort (s := fun a b => decide (a ≤ b)) (fun _ _ _ _ => rfl),
    rawRoutes_xs]

theorem planSide_clocks_x (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool)))
    (k : Nat) : (planSide Y0 ctrls terms k).clocks.map (·.x) =
      ctrls.filterMap fun c => if c.clock then
        some (c.X + if c.flip then (ctrlOf k).cornerW.1 else (ctrlOf k).cornerB.1) else none := by
  simp only [planSide, List.map_filterMap]
  congr 1
  funext c
  cases c.clock <;> cases c.flip <;> rfl

theorem planSide_file_eq (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool)))
    (k : Nat) : (planSide Y0 ctrls terms k).file = (planSide 0 ctrls terms k).file := by
  have e : ∀ Y0, (planSide Y0 ctrls terms k).file = (List.range terms.length).map
      fun (j : Nat) => nextFile ((((planSide Y0 ctrls terms k).routes.map (·.x)) ++
        (planSide Y0 ctrls terms k).clocks.map (·.x)).foldl max 0 + 12) + 12 * (j : Int) :=
    fun _ => rfl
  rw [e, e, planSide_routes_x, planSide_routes_x, planSide_clocks_x, planSide_clocks_x]

/-- **How high a half needs the board does not depend on where its seam lies.** -/
theorem planSide_need_eq (Y0 : Int) {ctrls : List Ctrl} {terms : List (List (Nat × Bool))}
    {k : Nat} (hR : 1 ≤ (planSide 0 ctrls terms k).routes.length) :
    (planSide Y0 ctrls terms k).need = (planSide 0 ctrls terms k).need := by
  have hl : ∀ Y0, (planSide Y0 ctrls terms k).routes.length = (rawXs ctrls).length := fun Y0 => by
    rw [← List.length_map (f := (·.x)), planSide_routes_x, List.length_mergeSort]
  obtain ⟨R, hR0⟩ : ∃ R : Nat, (planSide 0 ctrls terms k).routes.length = R + 1 :=
    ⟨(planSide 0 ctrls terms k).routes.length - 1, by omega⟩
  have hR1 : (planSide Y0 ctrls terms k).routes.length = R + 1 := by rw [hl, ← hl 0, hR0]
  have t1 := planSide_top Y0 ctrls terms k hR1
  have t0 := planSide_top 0 ctrls terms k hR0
  have o1 := planSide_ocdg Y0 ctrls terms k
  have o0 := planSide_ocdg 0 ctrls terms k
  have b1 := planSide_bottom Y0 ctrls terms k
  have b0 := planSide_bottom 0 ctrls terms k
  have hk : (planSide Y0 ctrls terms k).kx = (planSide 0 ctrls terms k).kx := by
    show ((planSide Y0 ctrls terms k).file.map (· - 6)).getLastD 0 + 4 =
      ((planSide 0 ctrls terms k).file.map (· - 6)).getLastD 0 + 4
    rw [planSide_file_eq]
  show (planSide Y0 ctrls terms k).kx + (planSide Y0 ctrls terms k).ocdg + 3 - Y0 =
    (planSide 0 ctrls terms k).kx + (planSide 0 ctrls terms k).ocdg + 3 - 0
  omega

variable {n : Nat} {φ : CNF}

/-- **The board's top lies two or three rows over White's king**, in Black's half. -/
theorem build_topB (H : QOK n φ) :
    (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).kx +
        (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).ocdg + 3 ≤
        (build n φ).N ∧
      (build n φ).N ≤
        (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).kx +
          (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).ocdg + 4 := by
  have h := planSide_need_eq (build n φ).Y0 (routes_ne H .B 0)
  have e : (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).need =
      (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).kx +
        (planSide (build n φ).Y0 (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ)).ocdg + 3 -
          (build n φ).Y0 := rfl
  rw [build_N]
  unfold even
  omega

/-- **The board's bottom lies two or three rows under Black's king**: in White's half, turned
    over, its top over the king. -/
theorem build_topW (H : QOK n φ) :
    (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).kx +
        (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W)
          (kOf φ)).ocdg + 3 ≤ (build n φ).N ∧
      (build n φ).N ≤
        (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W)
          (kOf φ)).kx +
        (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W)
          (kOf φ)).ocdg + 4 := by
  have h := planSide_need_eq ((build n φ).N - (build n φ).Y0) (routes_ne H .W 0)
  have e : (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W)
      (kOf φ)).need =
      (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ)).kx +
        (planSide ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W)
          (kOf φ)).ocdg + 3 - ((build n φ).N - (build n φ).Y0) := rfl
  have hy := build_Y0 (n := n) (φ := φ)
  unfold even at hy
  omega


/-! ## From a half's frame to the board -/

/-- Black's half's frame is the board, `'#'` off it. -/
theorem frame_B (I : QBFBoard) (a b : Int) :
    frameCell I.N I.Y0 I.B I.W a b =
      if a < 0 ∨ I.N ≤ a ∨ b < 0 ∨ I.N ≤ b then '#' else I.cell a b := by
  unfold frameCell QBFBoard.cell
  by_cases h : a < 0 ∨ I.N ≤ a ∨ b < 0 ∨ I.N ≤ b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hb : b < I.Y0
    · rw [ite_eq_left hb, ite_eq_right (by omega)]
    · rw [ite_eq_right hb, ite_eq_left (by omega)]

/-- White's half's frame is the board turned over, with the colours swapped. -/
theorem frame_W (I : QBFBoard) (a b : Int) :
    frameCell I.N (I.N - I.Y0) I.W I.B a b =
      if a < 0 ∨ I.N ≤ a ∨ b < 0 ∨ I.N ≤ b then '#' else swap (I.cell a (I.N - 1 - b)) := by
  unfold frameCell QBFBoard.cell
  by_cases h : a < 0 ∨ I.N ≤ a ∨ b < 0 ∨ I.N ≤ b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hb : b < I.N - I.Y0
    · rw [ite_eq_left hb, ite_eq_left (by omega)]
    · rw [ite_eq_right hb, ite_eq_right (by omega), swap_swap,
        show I.N - 1 - (I.N - 1 - b) = b by omega]

/-- **A square stuck in Black's half's frame is stuck on the board.** -/
theorem stuckN_B (I : QBFBoard) (hI : ∀ a b, I.cell a b ≠ '#') {x y : Int} {pc : Piece}
    (hx : 0 ≤ x) (hx' : x < I.N) (hy : 0 ≤ y) (hy' : y < I.N)
    (hc : Gadgets.pieceOfChar (I.cell x y) = some pc)
    (h : StuckAt false (frameCell I.N I.Y0 I.B I.W) x y) : stuckN (I.nb x y pc.color) = true := by
  obtain ⟨pic, cx, cy, hst, heq⟩ := h
  rw [← hst]
  apply stuckN_congr
  intro dx dy h1 h2 h3 h4
  have h0 := heq 0 0 (by decide) (by decide) (by decide) (by decide)
  have hd := heq dx dy h1 h2 h3 h4
  simp only [Int.add_zero] at h0
  rw [frame_B, ite_eq_right (by omega)] at h0
  rw [frame_B] at hd
  unfold picNb QBFBoard.nb flipC
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← h0, hc, ← hd]
  simp only [Option.map_some, Option.getD_some]
  by_cases hon : 0 ≤ x + dx ∧ x + dx < I.N ∧ 0 ≤ y + dy ∧ y + dy < I.N
  · rw [ite_eq_left hon, ite_eq_right (by omega)]
    unfold pieceIn; rw [ite_eq_right (hI _ _)]
  · rw [ite_eq_right hon, ite_eq_left (by omega)]
    unfold pieceIn; rw [ite_eq_left rfl]

/-- **A square stuck in White's half's frame is stuck on the board**, turned over. -/
theorem stuckN_W (I : QBFBoard) (hI : ∀ a b, I.cell a b ≠ '#') {x y : Int} {pc : Piece}
    (hx : 0 ≤ x) (hx' : x < I.N) (hy : 0 ≤ y) (hy' : y < I.N)
    (hc : Gadgets.pieceOfChar (I.cell x y) = some pc)
    (h : StuckAt true (frameCell I.N (I.N - I.Y0) I.W I.B) x (I.N - 1 - y)) :
    stuckN (I.nb x y pc.color) = true := by
  obtain ⟨pic, cx, cy, hst, heq⟩ := h
  rw [← hst]
  apply stuckN_congr
  intro dx dy h1 h2 h3 h4
  have h0 := heq 0 0 (by decide) (by decide) (by decide) (by decide)
  have hd := heq dx (-dy) h1 h2 (by omega) (by omega)
  simp only [Int.add_zero] at h0
  rw [frame_W, ite_eq_right (by omega), show I.N - 1 - (I.N - 1 - y) = y by omega] at h0
  rw [frame_W, show I.N - 1 - (I.N - 1 - y + -dy) = y + dy by omega] at hd
  unfold picNb QBFBoard.nb flipC
  simp only [↓reduceIte]
  rw [← h0, swap_swap, hc, ← hd]
  simp only [Option.map_some, Option.getD_some]
  by_cases hon : 0 ≤ x + dx ∧ x + dx < I.N ∧ 0 ≤ y + dy ∧ y + dy < I.N
  · rw [ite_eq_left hon, ite_eq_right (by omega), swap_swap]
    unfold pieceIn; rw [ite_eq_right (hI _ _)]
  · rw [ite_eq_right hon, ite_eq_left (by omega), swap_hash]
    unfold pieceIn; rw [ite_eq_left rfl]

/-! ## Both zones of a half -/

/-- White's king stands on its square. -/
theorem cell_king {P : Plan} {N : Int} (L : Lay P N) :
    (mkHalf N P).cell P.kx (P.kx + P.ocdg) = 'K' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hkx := L.kx
  have hm1 := L.m1; have hc1 := L.c1route; have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  rw [reg_cell L (by omega)]
  unfold Plan.kingAt
  rw [Int.sub_self, Int.sub_self, ite_eq_left ⟨rfl, rfl⟩]
  rfl

section Plan

variable {n : Nat} {φ : CNF} {s s' : Side} {Y0 N : Int}

set_option hygiene false in
local notation "planOf" => planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)
set_option hygiene false in
local notation "planOth" => planSide (N - Y0) (ctrlsOf n φ s') (termsOf n φ s') (kOf φ)

/-- **No piece of a half outside its controllers' windows can move, but its king**: from the
    seam to the board's top, in the half's frame. -/
theorem half_stuckAt (hh : HalfOK n φ s Y0 N) (hh' : HalfOK n φ s' (N - Y0) N)
    (htop : (planOf).kx + (planOf).ocdg + 3 ≤ N ∧ N ≤ (planOf).kx + (planOf).ocdg + 4)
    (f : Bool) {x y : Int} (hx : 0 ≤ x) (hx' : x < N) (hy : Y0 ≤ y) (hy' : y < N)
    (hw : ∀ c ∈ ctrlsOf n φ s, c.X ≤ x → inWin c.flip (x - c.X) (y - (Y0 - 12)) = false)
    (hpc : (mkHalf N planOf).cell x y ≠ '.')
    (hk : ¬ (x = (planOf).kx ∧ y = (planOf).kx + (planOf).ocdg)) :
    StuckAt f (frameCell N Y0 (mkHalf N planOf) (mkHalf N planOth)) x y := by
  by_cases hb : y ≤ (planOf).bottom + 1
  · exact low_stuckAt hh hh' f hx hx' hy hb hw
  · obtain ⟨L⟩ := lay_exists hh htop
    have hr := (planOf_rows (n := n) (φ := φ) (s := s) (Y0 := Y0)).1
    have hc := ctrlOf_bottom (kOf φ)
    exact L.region_stuckAt f Y0 _ (by omega) hx (by omega) (by omega) (by omega) hpc hk

end Plan

/-! ## The static lemma -/

/-- **The controllers' windows on the board of a QBF**: those of Black's half over the seam,
    and those of White's under it, turned over (`inWin`, in each half's frame). -/
def inWindows (n : Nat) (φ : CNF) (x y : Int) : Prop :=
  ((build n φ).Y0 ≤ y ∧ ∃ c ∈ ctrlsOf n φ .B, c.X ≤ x ∧
      inWin c.flip (x - c.X) (y - ((build n φ).Y0 - 12)) = true) ∨
    (y < (build n φ).Y0 ∧ ∃ c ∈ ctrlsOf n φ .W, c.X ≤ x ∧
      inWin c.flip (x - c.X) ((build n φ).N - 1 - y - ((build n φ).N - (build n φ).Y0 - 12)) =
        true)

/-- No square of the board is `'#'`. -/
theorem build_ne (a b : Int) : (build n φ).cell a b ≠ '#' := by
  unfold QBFBoard.cell
  split
  · exact mkHalf_ne _ _ _ _
  · exact swap_ne_hash (mkHalf_ne _ _ _ _)

/-- `stuckN` passes every piece of the board of a QBF but the kings, outside the controllers'
    windows. -/
theorem build_stuckN (H : QOK n φ) (hk : kOf φ ≤ 4) {x y : Int} {pc : Piece}
    (hs : (build n φ).position.board (x, y) = some pc) (hK : pc.kind ≠ .K)
    (hw : ¬ inWindows n φ x y) : stuckN ((build n φ).nb x y pc.color) = true := by
  have hs' : (if 0 ≤ x ∧ x < (build n φ).N ∧ 0 ≤ y ∧ y < (build n φ).N then
      Gadgets.pieceOfChar ((build n φ).cell x y) else none) = some pc := hs
  have hon : 0 ≤ x ∧ x < (build n φ).N ∧ 0 ≤ y ∧ y < (build n φ).N := by
    by_cases h : 0 ≤ x ∧ x < (build n φ).N ∧ 0 ≤ y ∧ y < (build n φ).N
    · exact h
    · rw [ite_eq_right h] at hs'; cases hs'
  rw [ite_eq_left hon] at hs'
  have e0 : Gadgets.pieceOfChar '.' = none := rfl
  by_cases hy : (build n φ).Y0 ≤ y
  · have e : (build n φ).cell x y = (mkHalf (build n φ).N (planSide (build n φ).Y0
        (ctrlsOf n φ .B) (termsOf n φ .B) (kOf φ))).cell x y := by
      unfold QBFBoard.cell; rw [ite_eq_left hy]; rfl
    refine stuckN_B _ build_ne hon.1 hon.2.1 hon.2.2.1 hon.2.2.2 hs'
      (half_stuckAt (build_okB H hk) (build_okW H hk) (build_topB H) false hon.1 hon.2.1 hy
        hon.2.2.2 (fun c hc hcx => ?_) (fun h0 => ?_) (fun ⟨h1, h2⟩ => ?_))
    · cases h : inWin c.flip (x - c.X) (y - ((build n φ).Y0 - 12))
      · rfl
      · exact absurd (Or.inl ⟨hy, c, hc, hcx, h⟩) hw
    · rw [e, h0, e0] at hs'; cases hs'
    · obtain ⟨L⟩ := lay_exists (build_okB H hk) (build_topB H)
      rw [e, h1, h2, cell_king L] at hs'
      have e1 : Gadgets.pieceOfChar 'K' = some ⟨.white, .K⟩ := rfl
      rw [e1] at hs'
      injection hs' with hs'
      subst hs'
      exact hK rfl
  · have e : (build n φ).cell x y = swap ((mkHalf (build n φ).N (planSide
        ((build n φ).N - (build n φ).Y0) (ctrlsOf n φ .W) (termsOf n φ .W) (kOf φ))).cell x
          ((build n φ).N - 1 - y)) := by
      unfold QBFBoard.cell; rw [ite_eq_right hy]; rfl
    have e2 : (build n φ).N - ((build n φ).N - (build n φ).Y0) = (build n φ).Y0 := by omega
    have hh' : HalfOK n φ .B ((build n φ).N - ((build n φ).N - (build n φ).Y0)) (build n φ).N := by
      rw [e2]; exact build_okB H hk
    have hst := half_stuckAt (build_okW H hk) hh' (build_topW H) true hon.1 hon.2.1
      (y := (build n φ).N - 1 - y) (by omega) (by omega) (fun c hc hcx => ?_) (fun h0 => ?_)
      (fun ⟨h1, h2⟩ => ?_)
    · rw [e2] at hst
      exact stuckN_W _ build_ne hon.1 hon.2.1 hon.2.2.1 hon.2.2.2 hs' hst
    · cases h : inWin c.flip (x - c.X)
          ((build n φ).N - 1 - y - ((build n φ).N - (build n φ).Y0 - 12))
      · rfl
      · exact absurd (Or.inr ⟨by omega, c, hc, hcx, h⟩) hw
    · rw [e, h0] at hs'; exact absurd hs' (by rw [show swap '.' = '.' from rfl, e0]; nofun)
    · obtain ⟨L⟩ := lay_exists (build_okW H hk) (build_topW H)
      rw [e, h1, h2, cell_king L] at hs'
      have e1 : Gadgets.pieceOfChar (swap 'K') = some ⟨.black, .K⟩ := rfl
      rw [e1] at hs'
      injection hs' with hs'
      subst hs'
      exact hK rfl

/-- **The static lemma**: on the board of every QBF with terms of up to four literals, no
    piece but the kings, outside the controllers' windows, can move at the start. -/
theorem build_stuck (H : QOK n φ) (hk : kOf φ ≤ 4) (V : Variant)
    (hN : (V.N : Int) = (build n φ).N) {x y : Int} {pc : Piece}
    (hs : (build n φ).position.board (x, y) = some pc) (hK : pc.kind ≠ .K)
    (hw : ¬ inWindows n φ x y) : V.Stuck (build n φ).position (x, y) pc :=
  (build n φ).stuck V hN hs (build_stuckN H hk hs hK hw)

/-- **The static lemma, later in the game**: such a piece stays stuck in any position, nothing
    off the board, that agrees with the start on the 3 × 3 square around it. -/
theorem build_stuck_at (H : QOK n φ) (hk : kOf φ ≤ 4) (V : Variant)
    (hN : (V.N : Int) = (build n φ).N) {P : Position}
    (hoff : ∀ t, V.onBoard t = false → P.board t = none) {x y : Int} {pc : Piece}
    (hs : (build n φ).position.board (x, y) = some pc) (hK : pc.kind ≠ .K)
    (hw : ¬ inWindows n φ x y)
    (hP : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      P.board (x + dx, y + dy) = (build n φ).position.board (x + dx, y + dy)) :
    V.Stuck P (x, y) pc := by
  have h0 : P.board (x, y) = some pc := by
    have := hP 0 0 (by decide) (by decide) (by decide) (by decide)
    simp only [Int.add_zero] at this
    rw [this, hs]
  refine stuck_of_stuckN_edge V hoff h0 ?_
  rw [← build_stuckN H hk hs hK hw]
  apply stuckN_congr
  intro dx dy h1 h2 h3 h4
  unfold edgeNb QBFBoard.nb
  have e : V.onBoard (x + dx, y + dy) = decide (0 ≤ x + dx ∧ x + dx < (build n φ).N ∧
      0 ≤ y + dy ∧ y + dy < (build n φ).N) := by
    unfold Variant.onBoard; rw [hN]
  rw [e, hP dx dy h1 h2 h3 h4]
  by_cases hon : 0 ≤ x + dx ∧ x + dx < (build n φ).N ∧ 0 ≤ y + dy ∧ y + dy < (build n φ).N
  · rw [decide_eq_true hon, ite_eq_left hon]
    show (if 0 ≤ x + dx ∧ x + dx < (build n φ).N ∧ 0 ≤ y + dy ∧ y + dy < (build n φ).N then
      Gadgets.pieceOfChar ((build n φ).cell (x + dx) (y + dy)) else none) = _
    rw [ite_eq_left hon]
  · rw [decide_eq_false hon, ite_eq_right hon]
    rfl

end LatticeChess.Instance

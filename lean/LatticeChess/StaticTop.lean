/-
  Lattice Chess N×N — The static lemma around the altars and White's king
  =======================================================================
  Continuing `StaticIslands.lean` up the region: around each clause file's altar a half is
  `alPic` (`Lay.al_box`), the turn at its corner, the exit with the bishops under it and the two
  files' bands included; around White's king, at the coup de grace's top end, it is `kgPic`
  (`Lay.kg_box`), with the last turn's island and the top edge's fix beyond the coup de grace's
  diagonal. On the way the top edge's fixes (`Grid.fixes`) are unfolded: the bishops over the
  files, then one fix beyond each diagonal's end (`Grid.fixes_split`), a black pawn exactly where
  the column right of the end's is a file (`Lay.fixCond_iff`), else a white pawn.
-/
import LatticeChess.StaticIslands

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- From under the highest route's diagonal up, the coup de grace's 52 over it: the model's. -/
theorem bg_upper_model {lo ocdg d u : Int} {R : Nat} (hocdg : ocdg = lo + 21 * R + 52)
    (hu : 0 ≤ u ∧ u < 6) (hd : -20 ≤ d) :
    bgRegion lo ocdg R u (lo + 21 * R + d) = bgRegion 0 73 1 u (21 + d) := by
  by_cases h : d ≤ 32
  · exact bg_top_model hocdg hu hd h
  · rw [bgRegion_cdg (by omega) (by omega)]
    congr 1
    omega

theorem contains_translate (l : List (Int × Int)) (a b dx dy : Int) :
    (l.map fun q => (a + q.1, b + q.2)).contains (a + dx, b + dy) = l.contains (dx, dy) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Prod.ext_iff]
    constructor
    · intro h; omega
    · intro h; omega

/-- What file `fb.1`'s altar paints at `(x, y)`. -/
def altG (P : Plan) (x y : Int) (fb : Int × List (Int × Int)) : Option Char :=
  turnP.cell (x - (fb.1 - 6)) (y - (fb.1 + P.dA + 6)) <|>
    ((if x = fb.1 - 6 ∧ y = fb.1 + P.dA + 4 then some 'P' else none) <|>
    ((if P.k = 4 then altar4 else altar3).cell (x - fb.1) (y - (fb.1 + P.dA)) <|>
    ((if fb.2.contains (x, y) then some 'B' else none) <|>
    (if 1 ≤ fb.1 - x ∧ fb.1 - x ≤ 6 ∧ y - (fb.1 + P.dA) = fb.1 - x then some '.' else
      none))))

theorem altarLayer_eq_fold (P : Plan) (bs : List (List (Int × Int))) (x y : Int) :
    P.altarLayer bs x y = (P.file.zip bs).foldl (fun acc fb => altG P x y fb <|> acc) none := by
  unfold Plan.altarLayer altG
  congr 1
  funext acc fb
  simp only [orElse_assoc]

theorem altarK_box (P : Plan) : ∀ e ∈ (if P.k = 4 then altar4 else altar3).cells,
    -6 ≤ e.1 ∧ e.1 ≤ 3 ∧ -4 ≤ e.2.1 ∧ e.2.1 ≤ 4 := by
  split
  · exact altar4_box
  · exact altar3_box

theorem alBs_box : ∀ q ∈ alBs, -5 ≤ q.1 ∧ q.1 ≤ -1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 4 := by decide

/-- Where an altar paints nothing: off its patch, its exit with the bishops under it, and its
    turn with the pawn under it. -/
theorem altG_none {P : Plan} {x y f : Int}
    (h1 : f + 3 < x ∨ x < f - 6 ∨ f + P.dA + 4 < y ∨ y < f + P.dA - 4)
    (h2 : f - 1 < x ∨ x < f - 6 ∨ y < f + P.dA ∨ f + P.dA + 6 < y)
    (h3 : f - 3 < x ∨ x < f - 8 ∨ y < f + P.dA + 3 ∨ f + P.dA + 13 < y) :
    altG P x y (f, alBs.map fun q => (f + q.1, f + P.dA + q.2)) = none := by
  have hb : (alBs.map fun q => (f + q.1, f + P.dA + q.2)).contains (x, y) = false := by
    cases hc : (alBs.map fun q => (f + q.1, f + P.dA + q.2)).contains (x, y)
    · rfl
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      have := alBs_box q hq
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
/-- **One altar paints**: near file `fx`'s altar, where every other file's altar is away. -/
theorem altar_one {fx : Int} (hfx : fx ∈ P.file) {dx dy : Int}
    (h : ∀ f ∈ P.file, f ≠ fx →
      (f + 3 < fx + dx ∨ fx + dx < f - 6 ∨ f + P.dA + 4 < fx + P.dA + dy ∨
        fx + P.dA + dy < f + P.dA - 4) ∧
      (f - 1 < fx + dx ∨ fx + dx < f - 6 ∨ fx + P.dA + dy < f + P.dA ∨
        f + P.dA + 6 < fx + P.dA + dy) ∧
      (f - 3 < fx + dx ∨ fx + dx < f - 8 ∨ fx + P.dA + dy < f + P.dA + 3 ∨
        f + P.dA + 13 < fx + P.dA + dy)) :
    P.altarLayer (mkHalf N P).bs (fx + dx) (fx + P.dA + dy) =
      (turnP.cell (dx + 6) (dy - 6) <|> ((if dx = -6 ∧ dy = 4 then some 'P' else none) <|>
        ((if P.k = 4 then altar4 else altar3).cell dx dy <|>
        ((if alBs.contains (dx, dy) then some 'B' else none) <|>
        (if 1 ≤ -dx ∧ -dx ≤ 6 ∧ dy = -dx then some '.' else none))))) := by
  have hz := zip_map_self (fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2)) P.file []
  rw [List.append_nil] at hz
  rw [L.bs_eq, altarLayer_eq_fold, hz,
    foldl_orElse_one (List.mem_map.mpr ⟨fx, hfx, rfl⟩) (fun b hb hne => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      have hf' : f ≠ fx := fun e => hne (by rw [e])
      obtain ⟨h1, h2, h3⟩ := h f hf hf'
      exact altG_none h1 h2 h3)]
  unfold altG
  simp only
  have hp : (if fx + dx = fx - 6 ∧ fx + P.dA + dy = fx + P.dA + 4 then some 'P' else none) =
      (if dx = -6 ∧ dy = 4 then some 'P' else none) := by
    by_cases hc : dx = -6 ∧ dy = 4
    · rw [ite_eq_left (by omega), ite_eq_left hc]
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  rw [hp, contains_translate,
    show fx + dx - (fx - 6) = dx + 6 by omega,
    show fx + P.dA + dy - (fx + P.dA + 6) = dy - 6 by omega,
    show fx + dx - fx = dx by omega,
    show fx + P.dA + dy - (fx + P.dA) = dy by omega,
    show fx - (fx + dx) = -dx by omega]

end Lay

theorem al_assemble (T Pw Al B E FG : Option Char) (c : Char) :
    (none <|> (T <|> (Pw <|> (Al <|> (B <|> E))))).getD ((FG <|> none).getD c) =
      (T <|> (Pw <|> (Al <|> (B <|> (E <|> FG))))).getD c := by
  cases T <;> cases Pw <;> cases Al <;> cases B <;> cases E <;> cases FG <;> rfl

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- **Around an altar** (anchor: A, on clause file `fx`, `dA` over the highest route's
    diagonal), the half is `alPic`: around A, and up the turn's file to its corner and past. -/
theorem al_box {fx : Int} (hfx : fx ∈ P.file) {dx dy : Int} (h1 : -10 ≤ dx) (h2 : dx ≤ 5)
    (h3 : -6 ≤ dy) (h4 : dy ≤ 15) (h5 : dy ≤ 6 ∨ dx ≤ -1) :
    (mkHalf N P).cell (fx + dx) (fx + P.dA + dy) = alPic (decide (P.k = 4)) dx dy := by
  have hf := L.file_mem hfx
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hband : P.bandAt (P.grid N) (fx + dx) (fx + P.dA + dy) =
      ((if dx = 0 ∧ 1 ≤ dy then some 'P' else none) <|>
        (if dx = -6 ∧ dy ≤ 4 then some 'P' else if dx = -6 ∧ dy = 5 then some 'B' else none)) := by
    by_cases hd0 : dx = 0
    · rw [hd0, Int.add_zero, L.bandAt_clause hfx,
        ite_eq_right (show ¬((0 : Int) = -6 ∧ dy ≤ 4) by omega),
        ite_eq_right (show ¬((0 : Int) = -6 ∧ dy = 5) by omega), orElse_none',
        ite_eq_right (show ¬(fx + P.dA + dy = fx + P.ocdg - 14) by omega)]
      by_cases hd1 : 1 ≤ dy
      · rw [ite_eq_left (show fx + P.dA + 1 ≤ fx + P.dA + dy ∧ fx + P.dA + dy ≤ fx + P.ocdg - 15
          by omega), ite_eq_left (show (0 : Int) = 0 ∧ 1 ≤ dy from ⟨rfl, hd1⟩)]
      · rw [ite_eq_right (show ¬(fx + P.dA + 1 ≤ fx + P.dA + dy ∧
          fx + P.dA + dy ≤ fx + P.ocdg - 15) by omega),
          ite_eq_right (show ¬((0 : Int) = 0 ∧ 1 ≤ dy) by omega)]
    · by_cases hd6 : dx = -6
      · have ha : fx - 6 ∈ P.turnFile := by rw [L.turn]; exact List.mem_map.mpr ⟨fx, hfx, rfl⟩
        rw [hd6, show fx + -6 = fx - 6 by omega, L.bandAt_turn ha,
          ite_eq_right (show ¬((-6 : Int) = 0 ∧ 1 ≤ dy) by omega)]
        show _ = (if (-6 : Int) = -6 ∧ dy ≤ 4 then some 'P'
          else if (-6 : Int) = -6 ∧ dy = 5 then some 'B' else none)
        by_cases hd4 : dy ≤ 4
        · rw [ite_eq_left (show fx - 6 + P.top + 4 ≤ fx + P.dA + dy ∧
            fx + P.dA + dy ≤ fx - 6 + P.dA + 10 by omega),
            ite_eq_left (show (-6 : Int) = -6 ∧ dy ≤ 4 from ⟨rfl, hd4⟩)]
        · rw [ite_eq_right (show ¬(fx - 6 + P.top + 4 ≤ fx + P.dA + dy ∧
            fx + P.dA + dy ≤ fx - 6 + P.dA + 10) by omega),
            ite_eq_right (show ¬((-6 : Int) = -6 ∧ dy ≤ 4) by omega)]
          by_cases hd5 : dy = 5
          · rw [ite_eq_left (show fx + P.dA + dy = fx - 6 + P.dA + 11 by omega),
              ite_eq_left (show (-6 : Int) = -6 ∧ dy = 5 from ⟨rfl, hd5⟩)]
          · rw [ite_eq_right (show ¬(fx + P.dA + dy = fx - 6 + P.dA + 11) by omega),
              ite_eq_right (show ¬((-6 : Int) = -6 ∧ dy = 5) by omega)]
      · rw [bandAt_nonfile (isFile_false (by omega)), ite_eq_right (show ¬(dx = 0 ∧ 1 ≤ dy) by
          omega), ite_eq_right (show ¬(dx = -6 ∧ dy ≤ 4) by omega),
          ite_eq_right (show ¬(dx = -6 ∧ dy = 5) by omega)]
        rfl
  rw [reg_cell L (by omega), kingAt_none (by omega) (by omega),
    L.altar_one hfx (fun f hf' hne => by
      have := L.file_mem hf'
      refine ⟨?_, ?_, ?_⟩ <;> omega),
    hband, L.caps_eq,
    L.capLayer_none' (fun j hj => by have := hrR j hj; constructor <;> omega),
    L.stairAt_false (fun j hj h _ _ => by have := hrR j hj; omega),
    Grid.cell_mid (by omega) (by show _ < N - 2; omega),
    L.strict_none' (fun cl hcl j hj => by have := L.c1clock cl hcl; omega),
    L.isl_none
      (fun j hj => by have := hrR j hj; omega)
      (fun f hf' j _ => by have := L.file_mem hf'; omega)
      (fun cl hcl => by have := L.c1clock cl hcl; have := L.clock_mod hcl; omega)
      (fun b hb' => by have := L.file_mem (L.turn_mem hb'); omega),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    show (fx + dx - 1) % 6 = dx % 6 by omega,
    show fx + P.dA + dy - (fx + dx) = P.bottom + 12 + 21 * (L.R : Int) + (16 + dy - dx) by omega,
    bg_upper_model (by omega) (by omega) (by omega),
    show (21 : Int) + (16 + dy - dx) = 37 + dy - dx by omega]
  unfold alPic mbg
  simp only [decide_eq_true_eq]
  exact al_assemble _ _ _ _ _ _ _

end Lay

/-! ## The top edge's fixes -/

namespace Grid

/-- One step of `fixes`: the fix beyond diagonal `o`'s top end. -/
def fixStep (G : Grid) (w : List (Int × Int × Char)) (o : Int) : List (Int × Int × Char) :=
  let xt := G.N - 2 - o
  if xt < 0 ∨ G.N ≤ xt + 2 then w
  else
    let g (x y : Int) : Char := (lastWrite w x y).getD (G.base x y)
    if g (xt + 1) (G.N - 2) ≠ '.' ∧ (g (xt + 2) (G.N - 2) = 'p' ∨ g (xt + 2) (G.N - 2) = '.') then
      w ++ [(xt + 1, G.N - 1, 'p')]
    else w ++ [(xt + 2, G.N - 2, 'P')]

/-- The bishops over the files' top ends. -/
def fixW1 (G : Grid) : List (Int × Int × Char) :=
  (List.range G.nf.toNat).filterMap fun (m : Nat) =>
    let a : Int := 1 + 6 * (m : Int)
    if G.base (a - 1) (G.N - 2) = 'p' ∧ G.base (a + 1) (G.N - 2) = 'p' then
      some (a, G.N - 1, 'b')
    else none

theorem fixes_eq (G : Grid) : G.fixes = G.diags.foldl G.fixStep G.fixW1 := rfl

/-- The fix beyond diagonal `o`, read off the background. -/
def fixOf (G : Grid) (o : Int) : Int × Int × Char :=
  if G.base (G.N - 2 - o + 1) (G.N - 2) ≠ '.' ∧
      (G.base (G.N - 2 - o + 2) (G.N - 2) = 'p' ∨ G.base (G.N - 2 - o + 2) (G.N - 2) = '.') then
    (G.N - 2 - o + 1, G.N - 1, 'p')
  else (G.N - 2 - o + 2, G.N - 2, 'P')

end Grid

theorem lastWrite_none {w : List (Int × Int × Char)} {x y : Int}
    (h : ∀ c ∈ w, ¬ (c.1 = x ∧ c.2.1 = y)) : lastWrite w x y = none := by
  unfold lastWrite
  exact foldl_id fun c hc acc => ite_eq_right (h c hc)

theorem lastWrite_append (w w' : List (Int × Int × Char)) (x y : Int)
    (h : ∀ c ∈ w', ¬ (c.1 = x ∧ c.2.1 = y)) : lastWrite (w ++ w') x y = lastWrite w x y := by
  unfold lastWrite
  rw [List.foldl_append]
  exact foldl_id fun c hc acc => ite_eq_right (h c hc)

theorem lastWrite_eq_fold (w : List (Int × Int × Char)) (x y : Int) :
    lastWrite w x y = w.foldl (fun acc c =>
      (if c.1 = x ∧ c.2.1 = y then some c.2.2 else none) <|> acc) none := by
  unfold lastWrite
  congr 1
  funext acc c
  by_cases h : c.1 = x ∧ c.2.1 = y
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The last write to a square that one write alone reaches. -/
theorem lastWrite_one {w : List (Int × Int × Char)} {c : Int × Int × Char} (hc : c ∈ w)
    {x y : Int} (hxy : c.1 = x ∧ c.2.1 = y)
    (h : ∀ c' ∈ w, c' ≠ c → ¬ (c'.1 = x ∧ c'.2.1 = y)) : lastWrite w x y = some c.2.2 := by
  rw [lastWrite_eq_fold, foldl_orElse_one hc fun b hb hne => ite_eq_right (h b hb hne),
    ite_eq_left hxy]

theorem fixStep_eq (G : Grid) (w : List (Int × Int × Char)) (o : Int) (h0 : 0 ≤ G.N - 2 - o)
    (h1 : G.N - 2 - o + 2 < G.N) (h2 : ∀ c ∈ w, c.2.1 = G.N - 2 → c.1 < G.N - 2 - o + 1) :
    G.fixStep w o = w ++ [G.fixOf o] := by
  have e1 : lastWrite w (G.N - 2 - o + 1) (G.N - 2) = none :=
    lastWrite_none fun c hc ⟨hx, hy⟩ => by have := h2 c hc hy; omega
  have e2 : lastWrite w (G.N - 2 - o + 2) (G.N - 2) = none :=
    lastWrite_none fun c hc ⟨hx, hy⟩ => by have := h2 c hc hy; omega
  unfold Grid.fixStep Grid.fixOf
  simp only
  rw [ite_eq_right (by omega)]
  simp only [e1, e2, Option.getD_none]
  split <;> rfl

theorem fixOf_cases (G : Grid) (o : Int) :
    G.fixOf o = (G.N - 1 - o, G.N - 1, 'p') ∨ G.fixOf o = (G.N - o, G.N - 2, 'P') := by
  unfold Grid.fixOf
  split
  · left; rw [show G.N - 2 - o + 1 = G.N - 1 - o by omega]
  · right; rw [show G.N - 2 - o + 2 = G.N - o by omega]

/-- **The fixes**: the bishops over the files, then one fix beyond each diagonal's top end. -/
theorem fixes_fold (G : Grid) : ∀ (D : List Int) (w : List (Int × Int × Char)),
    (∀ o ∈ D, 0 ≤ G.N - 2 - o ∧ G.N - 2 - o + 2 < G.N) →
    (∀ o ∈ D, ∀ c ∈ w, c.2.1 = G.N - 2 → c.1 < G.N - 2 - o + 1) →
    D.Pairwise (fun a b => b + 2 ≤ a) →
    D.foldl G.fixStep w = w ++ D.map G.fixOf
  | [], w, _, _, _ => by simp
  | o :: D, w, h1, h2, h3 => by
    rw [List.foldl_cons, fixStep_eq G w o (h1 o (List.mem_cons_self ..)).1
      (h1 o (List.mem_cons_self ..)).2 (h2 o (List.mem_cons_self ..))]
    have hp := List.pairwise_cons.mp h3
    rw [fixes_fold G D (w ++ [G.fixOf o]) (fun o' ho' => h1 o' (List.mem_cons_of_mem _ ho'))
      (fun o' ho' c hc hy => ?_) hp.2]
    · simp
    · rcases List.mem_append.mp hc with hc | hc
      · exact h2 o' (List.mem_cons_of_mem _ ho') c hc hy
      · rw [List.mem_singleton] at hc
        subst hc
        have := hp.1 o' ho'
        rcases fixOf_cases G o with he | he <;> rw [he] at hy ⊢ <;> simp only at hy ⊢ <;> omega

/-- The later writes first. -/
theorem lastWrite_append' (w w' : List (Int × Int × Char)) (x y : Int) :
    lastWrite (w ++ w') x y = (lastWrite w' x y <|> lastWrite w x y) := by
  simp only [lastWrite_eq_fold, List.foldl_append, foldl_orElse, orElse_none']

theorem pairwise_two {l : List Int} (h : l.Pairwise (fun a b => b + 2 ≤ a)) {a b : Int}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : b + 2 ≤ a ∨ a + 2 ≤ b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (h.1 b hb')
    · exact Or.inr (h.1 a ha')
    · exact ih h.2 ha' hb'

namespace Grid

/-- Whether the fix beyond diagonal `o` is a black pawn over its end. -/
def fixCond (G : Grid) (o : Int) : Prop :=
  G.base (G.N - 2 - o + 1) (G.N - 2) ≠ '.' ∧
    (G.base (G.N - 2 - o + 2) (G.N - 2) = 'p' ∨ G.base (G.N - 2 - o + 2) (G.N - 2) = '.')

theorem fixOf_pos {G : Grid} {o : Int} (h : G.fixCond o) :
    G.fixOf o = (G.N - 1 - o, G.N - 1, 'p') := by
  unfold fixOf
  unfold fixCond at h
  rw [ite_eq_left h, show G.N - 2 - o + 1 = G.N - 1 - o by omega]

theorem fixOf_neg {G : Grid} {o : Int} (h : ¬ G.fixCond o) :
    G.fixOf o = (G.N - o, G.N - 2, 'P') := by
  unfold fixOf
  unfold fixCond at h
  rw [ite_eq_right h, show G.N - 2 - o + 2 = G.N - o by omega]

theorem fixW1_mem {G : Grid} {c : Int × Int × Char} (hc : c ∈ G.fixW1) :
    c.2.1 = G.N - 1 ∧ c.2.2 = 'b' ∧ ∃ m : Nat, m < G.nf.toNat ∧ c.1 = 1 + 6 * (m : Int) := by
  unfold fixW1 at hc
  obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp hc
  simp only at he
  split at he
  · cases he
    exact ⟨rfl, rfl, m, List.mem_range.mp hm, rfl⟩
  · cases he

/-- Where one diagonal's fix lands, no other's does: the diagonals lie two apart or more. -/
theorem fixes_map_one (G : Grid) (hP : G.diags.Pairwise (fun a b => b + 2 ≤ a)) {o : Int}
    (ho : o ∈ G.diags) {x y : Int}
    (hxy : (G.fixOf o).1 = x ∧ (G.fixOf o).2.1 = y) :
    lastWrite (G.diags.map G.fixOf) x y = some (G.fixOf o).2.2 := by
  refine lastWrite_one (List.mem_map.mpr ⟨o, ho, rfl⟩) hxy fun c hc hne ⟨h1, _⟩ => ?_
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hc
  have hne' : o' ≠ o := fun e => hne (by rw [e])
  have := pairwise_two hP ho' ho hne'
  rcases fixOf_cases G o with e | e <;> rcases fixOf_cases G o' with e' | e' <;>
    rw [e] at hxy <;> rw [e'] at h1 <;> simp only at hxy h1 <;> omega

theorem fixes_map_none (G : Grid) {x y : Int}
    (h : ∀ o ∈ G.diags, ¬ ((G.fixOf o).1 = x ∧ (G.fixOf o).2.1 = y)) :
    lastWrite (G.diags.map G.fixOf) x y = none :=
  lastWrite_none fun c hc => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact h o ho

section

variable (G : Grid) (hD : ∀ o ∈ G.diags, 0 ≤ G.N - 2 - o ∧ G.N - 2 - o + 2 < G.N)
  (hP : G.diags.Pairwise (fun a b => b + 2 ≤ a))
include hD hP

theorem fixes_split : G.fixes = G.fixW1 ++ G.diags.map G.fixOf := by
  rw [fixes_eq]
  exact fixes_fold G G.diags G.fixW1 hD
    (fun o _ c hc hy => by have := (fixW1_mem hc).1; omega) hP

theorem fixes_N2_P {o : Int} (ho : o ∈ G.diags) (hc : ¬ G.fixCond o) :
    lastWrite G.fixes (G.N - o) (G.N - 2) = some 'P' := by
  rw [fixes_split G hD hP, lastWrite_append',
    fixes_map_one G hP ho (by rw [fixOf_neg hc]; exact ⟨rfl, rfl⟩), fixOf_neg hc]
  rfl

theorem fixes_N2_none {x : Int} (h : ∀ o ∈ G.diags, x ≠ G.N - o ∨ G.fixCond o) :
    lastWrite G.fixes x (G.N - 2) = none := by
  rw [fixes_split G hD hP, lastWrite_append',
    fixes_map_none G fun o ho hxy => by
      rcases h o ho with h | h
      · by_cases hc : G.fixCond o
        · rw [fixOf_pos hc] at hxy; simp only at hxy; omega
        · rw [fixOf_neg hc] at hxy; simp only at hxy; omega
      · rw [fixOf_pos h] at hxy; simp only at hxy; omega,
    lastWrite_none fun c hc => by have := (fixW1_mem hc).1; omega]
  rfl

theorem fixes_N1_p {o : Int} (ho : o ∈ G.diags) (hc : G.fixCond o) :
    lastWrite G.fixes (G.N - 1 - o) (G.N - 1) = some 'p' := by
  rw [fixes_split G hD hP, lastWrite_append',
    fixes_map_one G hP ho (by rw [fixOf_pos hc]; exact ⟨rfl, rfl⟩), fixOf_pos hc]
  rfl

theorem fixes_N1_W1 {x : Int} (h : ∀ o ∈ G.diags, x ≠ G.N - 1 - o ∨ ¬ G.fixCond o) :
    lastWrite G.fixes x (G.N - 1) = lastWrite G.fixW1 x (G.N - 1) := by
  rw [fixes_split G hD hP, lastWrite_append',
    fixes_map_none G fun o ho hxy => by
      rcases h o ho with h | h
      · by_cases hc : G.fixCond o
        · rw [fixOf_pos hc] at hxy; simp only at hxy; omega
        · rw [fixOf_neg hc] at hxy; simp only at hxy; omega
      · rw [fixOf_neg h] at hxy; simp only at hxy; omega]
  rfl

end

theorem fixW1_b (G : Grid) {m : Nat} (hm : m < G.nf.toNat)
    (h1 : G.base (1 + 6 * (m : Int) - 1) (G.N - 2) = 'p')
    (h2 : G.base (1 + 6 * (m : Int) + 1) (G.N - 2) = 'p') :
    lastWrite G.fixW1 (1 + 6 * (m : Int)) (G.N - 1) = some 'b' := by
  have hc : ((1 + 6 * (m : Int)), G.N - 1, 'b') ∈ G.fixW1 := by
    unfold fixW1
    refine List.mem_filterMap.mpr ⟨m, List.mem_range.mpr hm, ?_⟩
    simp only
    rw [ite_eq_left (show _ ∧ _ from ⟨h1, h2⟩)]
  refine lastWrite_one hc ⟨rfl, rfl⟩ fun c hc' hne ⟨hx, _⟩ => hne ?_
  obtain ⟨hy, hb, m', -, hx'⟩ := fixW1_mem hc'
  have : m' = m := by omega
  subst this
  obtain ⟨a, b, ch⟩ := c
  simp only at hy hb hx' ⊢
  rw [hx', hy, hb]

theorem fixW1_none (G : Grid) {x : Int}
    (h : ∀ m : Nat, m < G.nf.toNat → x = 1 + 6 * (m : Int) →
      G.base (x - 1) (G.N - 2) ≠ 'p' ∨ G.base (x + 1) (G.N - 2) ≠ 'p') :
    lastWrite G.fixW1 x (G.N - 1) = none := by
  refine lastWrite_none fun c hc ⟨hx, _⟩ => ?_
  unfold fixW1 at hc
  obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp hc
  simp only at he
  split at he
  · rename_i hcond
    cases he
    simp only at hx
    rcases h m (List.mem_range.mp hm) hx.symm with h' | h'
    · exact h' (by rw [← hx]; exact hcond.1)
    · exact h' (by rw [← hx]; exact hcond.2)
  · cases he

end Grid

theorem progr_pw2 (lo : Int) : ∀ R, (progr lo R).Pairwise (fun a b => b + 2 ≤ a)
  | 0 => List.Pairwise.nil
  | R + 1 => by
    rw [progr, List.pairwise_cons]
    exact ⟨fun b hb => by obtain ⟨m, hm, rfl⟩ := mem_progr.mp hb; omega, progr_pw2 lo R⟩

theorem seamPat_20 {u : Int} (hu : 0 ≤ u) : seamPat u 20 = 'p' := by
  unfold seamPat
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem seamPat_19 {u : Int} (hu : 0 ≤ u) : seamPat u 19 = 'P' := by
  unfold seamPat
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- Under a diagonal, one row of `y - x` down: Black's pawns but on the files. -/
theorem bgRegion_under1 {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) {o u : Int}
    (ho : o = ocdg ∨ (lo ≤ o ∧ o ≤ lo + 21 * R ∧ (o - lo) % 21 = 0)) (hu : u ≠ 0)
    (hu' : 0 ≤ u) : bgRegion lo ocdg R u (o - 1) = 'p' := by
  unfold bgRegion
  rw [ite_eq_right hu, ite_eq_right (show ¬ ocdg < o - 1 by omega),
    ite_eq_right (show ¬ o - 1 = ocdg by omega)]
  by_cases hc : lo + 21 * (R : Int) < o - 1
  · rw [ite_eq_left hc, show o - 1 - ocdg + 21 = 20 by omega, seamPat_20 hu']
  rw [ite_eq_right hc, ite_eq_right (show ¬ (lo ≤ o - 1 ∧ (o - 1 - lo) % 21 = 0) by omega)]
  by_cases hl : o - 1 < lo
  · rw [ite_eq_left hl, show o - 1 - lo + 21 = 20 by omega, seamPat_20 hu']
  · rw [ite_eq_right hl, show (o - 1 - lo) % 21 = 20 by omega, seamPat_20 hu']

/-- Two rows down: White's pawns but on the files. -/
theorem bgRegion_under2 {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) {o u : Int}
    (ho : o = ocdg ∨ (lo ≤ o ∧ o ≤ lo + 21 * R ∧ (o - lo) % 21 = 0)) (hu : u ≠ 0)
    (hu' : 0 ≤ u) : bgRegion lo ocdg R u (o - 2) = 'P' := by
  unfold bgRegion
  rw [ite_eq_right hu, ite_eq_right (show ¬ ocdg < o - 2 by omega),
    ite_eq_right (show ¬ o - 2 = ocdg by omega)]
  by_cases hc : lo + 21 * (R : Int) < o - 2
  · rw [ite_eq_left hc, show o - 2 - ocdg + 21 = 19 by omega, seamPat_19 hu']
  rw [ite_eq_right hc, ite_eq_right (show ¬ (lo ≤ o - 2 ∧ (o - 2 - lo) % 21 = 0) by omega)]
  by_cases hl : o - 2 < lo
  · rw [ite_eq_left hl, show o - 2 - lo + 21 = 19 by omega, seamPat_19 hu']
  · rw [ite_eq_right hl, show (o - 2 - lo) % 21 = 19 by omega, seamPat_19 hu']

theorem kg_assemble (Cd Kd I F : Option Char) (c : Char) :
    ((Cd <|> Kd) <|> none).getD ((none <|> none).getD ((none <|> (I <|> F)).getD c)) =
      (Cd <|> (Kd <|> I)).getD (F.getD c) := by
  cases Cd <;> cases Kd <;> cases I <;> cases F <;> rfl

/-- The region off its corners: the strict crossings, the islands and the top edge's fixes over
    the background. -/
theorem Grid.cell_eq {G : Grid} {fx : List (Int × Int × Char)} {x y : Int} (h0 : 0 < y)
    (hx : 0 < x) :
    G.cell fx x y = (strictP.cellAny G.strict x y <|> (islandP.cellAny G.islands x y <|>
      (if G.N - 2 ≤ y then lastWrite fx x y else none))).getD (G.base x y) := by
  unfold Grid.cell
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
theorem diags_range {o : Int} (ho : o ∈ (P.grid N).diags) :
    o = P.ocdg ∨ (P.bottom + 12 ≤ o ∧ o ≤ P.top ∧ (o - (P.bottom + 12)) % 21 = 0) := by
  rw [L.shape.diags, List.mem_cons] at ho
  have htop := L.top
  rcases ho with h | h
  · exact Or.inl h
  · obtain ⟨m, hm, rfl⟩ := mem_progr.mp h
    exact Or.inr ⟨by omega, by omega, by omega⟩

include L in
theorem diags_pw : (P.grid N).diags.Pairwise (fun a b => b + 2 ≤ a) := by
  rw [L.shape.diags, List.pairwise_cons]
  have hsh := L.shape.ocdg
  exact ⟨fun b hb => by obtain ⟨m, hm, rfl⟩ := mem_progr.mp hb; omega, progr_pw2 _ _⟩

include L in
theorem diags_D : ∀ o ∈ (P.grid N).diags,
    0 ≤ (P.grid N).N - 2 - o ∧ (P.grid N).N - 2 - o + 2 < (P.grid N).N := by
  intro o ho
  have hr := L.diags_range ho
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  show 0 ≤ N - 2 - o ∧ N - 2 - o + 2 < N
  omega

include L in
/-- **The fix beyond a diagonal's top end** is a black pawn exactly where the column right of
    the end's is a file. -/
theorem fixCond_iff {o : Int} (ho : o ∈ (P.grid N).diags) :
    (P.grid N).fixCond o ↔ (N - 1 - o) % 6 = 0 := by
  have hr := L.diags_range ho
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hsh := L.shape.ocdg
  have ho' : o = P.ocdg ∨ (P.bottom + 12 ≤ o ∧ o ≤ P.bottom + 12 + 21 * (L.R : Int) ∧
      (o - (P.bottom + 12)) % 21 = 0) := by omega
  have e1 : (P.grid N).base (N - 2 - o + 1) (N - 2) =
      if (N - 2 - o) % 6 = 0 then '.' else 'p' := by
    rw [L.base_bg (by omega) (by omega) (by omega) (by omega),
      show N - 2 - (N - 2 - o + 1) = o - 1 by omega,
      show (N - 2 - o + 1 - 1) % 6 = (N - 2 - o) % 6 by omega]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; exact bgRegion_under1 hsh ho' h (by omega)
  have e2 : (P.grid N).base (N - 2 - o + 2) (N - 2) =
      if (N - 1 - o) % 6 = 0 then '.' else 'P' := by
    rw [L.base_bg (by omega) (by omega) (by omega) (by omega),
      show N - 2 - (N - 2 - o + 2) = o - 2 by omega,
      show (N - 2 - o + 2 - 1) % 6 = (N - 1 - o) % 6 by omega]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; exact bgRegion_under2 hsh ho' h (by omega)
  show (P.grid N).base (N - 2 - o + 1) (N - 2) ≠ '.' ∧
    ((P.grid N).base (N - 2 - o + 2) (N - 2) = 'p' ∨
      (P.grid N).base (N - 2 - o + 2) (N - 2) = '.') ↔ _
  rw [e1, e2]
  constructor
  · rintro ⟨-, h2⟩
    by_cases h : (N - 1 - o) % 6 = 0
    · exact h
    · rw [ite_eq_right h] at h2
      rcases h2 with h2 | h2 <;> exact absurd h2 (by decide)
  · intro h
    rw [ite_eq_left h, ite_eq_right (by omega)]
    exact ⟨by decide, Or.inr rfl⟩

include L in
/-- **Around White's king**, the half is `kgPic`, where no clock's island reaches. -/
theorem kg_box {dx dy : Int} (h1 : -9 ≤ dx) (h2 : dx ≤ 6) (h3 : -9 ≤ dy)
    (h4 : P.kx + P.ocdg + dy ≤ N - 1)
    (hfar : ∀ cl ∈ P.clocks, 2 < (P.kx + dx - cl.x).natAbs ∨
      2 < (P.kx + P.ocdg + dy - (cl.x + P.ocdg)).natAbs) :
    (mkHalf N P).cell (P.kx + dx) (P.kx + P.ocdg + dy) =
      kgPic (N - 1 - (P.kx + P.ocdg)) dx dy := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hsh := L.shape.ocdg; have hyb := L.shape.yb
  have hGN : (P.grid N).N = N := rfl
  have hGb : (P.grid N).bottom = P.bottom := rfl
  have hrR : ∀ j, j ≤ L.R → L.rx j ≤ L.rx L.R := fun j hj => L.rx_mono hj (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hk5 : P.kx % 6 = 5 := by have := L.c1mod; omega
  have hlast := L.last_file
  have hturn : P.kx - 4 ∈ P.turnFile := by
    rw [L.turn]; exact List.mem_map.mpr ⟨P.kx + 2, hlast, by omega⟩
  have hking : P.kingAt N (P.kx + dx) (P.kx + P.ocdg + dy) = (cdgCorner.cell dx dy <|>
      (if dx = 0 ∧ dy = 0 then some 'K'
       else if 0 ≤ dx ∧ dy = dx ∧ (dx + 4) % 6 ≠ 0 then some 'P' else none)) := by
    unfold Plan.kingAt
    rw [show P.kx + dx - P.kx = dx by omega,
      show P.kx + P.ocdg + dy - (P.kx + P.ocdg) = dy by omega]
    have hf : ((!isFile N (P.kx + dx)) = true) ↔ (dx + 4) % 6 ≠ 0 := by
      unfold isFile
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      constructor <;> intro h <;> omega
    by_cases h0 : dx = 0 ∧ dy = 0
    · rw [ite_eq_left (by omega), ite_eq_left h0]
    rw [ite_eq_right (by omega), ite_eq_right h0,
      ite_eq_right (show ¬ (P.kx + dx = 0 ∧ P.kx + P.ocdg + dy = N - 1) by omega)]
    by_cases hd : 0 ≤ dx ∧ dy = dx ∧ (dx + 4) % 6 ≠ 0
    · rw [ite_eq_left hd, ite_eq_left ⟨by omega, by omega, by omega, hf.mpr hd.2.2⟩]
    · rw [ite_eq_right hd, ite_eq_right (fun ⟨e1, e2, _, e4⟩ =>
        hd ⟨by omega, by omega, hf.mp e4⟩)]
  have hband : P.bandAt (P.grid N) (P.kx + dx) (P.kx + P.ocdg + dy) = none := by
    by_cases hd2 : dx = 2
    · rw [hd2, L.bandAt_clause hlast, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hd4 : dx = -4
    · rw [hd4, show P.kx + -4 = P.kx - 4 by omega, L.bandAt_turn hturn, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    exact bandAt_nonfile (isFile_false (by omega))
  have hbase : P.kx + P.ocdg + dy ≤ N - 2 → (P.grid N).base (P.kx + dx) (P.kx + P.ocdg + dy) =
      mbg (dx + 4) (73 + dy - dx) := by
    intro hy
    rw [L.base_bg (by omega) (by omega) (by omega) hy,
      show (P.kx + dx - 1) % 6 = (dx + 4) % 6 by omega,
      show P.kx + P.ocdg + dy - (P.kx + dx) = P.ocdg + (dy - dx) by omega,
      bgRegion_cdg hsh (by omega), show P.ocdg + (dy - dx) - P.ocdg + 73 = 73 + dy - dx by omega]
    rfl
  have hD := L.diags_D
  have hP := L.diags_pw
  have hocm : P.ocdg ∈ (P.grid N).diags := by rw [L.shape.diags]; exact List.mem_cons_self
  have hfix : (if (P.grid N).N - 2 ≤ P.kx + P.ocdg + dy then
        lastWrite (P.grid N).fixes (P.kx + dx) (P.kx + P.ocdg + dy) else none).getD
        ((P.grid N).base (P.kx + dx) (P.kx + P.ocdg + dy)) =
      (if dy = N - 1 - (P.kx + P.ocdg) then 'P'
       else if dy = N - 1 - (P.kx + P.ocdg) - 1 ∧ dx = N - 1 - (P.kx + P.ocdg) + 1 then 'P'
       else mbg (dx + 4) (73 + dy - dx)) := by
    rw [hGN]
    by_cases hy1 : dy = N - 1 - (P.kx + P.ocdg)
    · rw [ite_eq_left (by omega), ite_eq_left hy1,
        show P.kx + P.ocdg + dy = (P.grid N).N - 1 by omega,
        Grid.fixes_N1_W1 _ hD hP (fun o ho => by
          rcases L.diags_range ho with h | h
          · right; rw [L.fixCond_iff ho]; omega
          · left; omega),
        Grid.fixW1_none _ (fun m _ hx => by
          left
          rw [L.base_bg (by omega) (by omega) (by omega) (by omega)]
          unfold bgRegion
          rw [ite_eq_right (by omega)]
          split
          · decide
          · rw [ite_eq_left (by omega)]; decide)]
      unfold Grid.base
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      rfl
    rw [ite_eq_right hy1]
    by_cases hy2 : dy = N - 1 - (P.kx + P.ocdg) - 1
    · rw [ite_eq_left (by omega), show P.kx + P.ocdg + dy = (P.grid N).N - 2 by omega]
      by_cases hx2 : dx = N - 1 - (P.kx + P.ocdg) + 1
      · have hc : ¬ (P.grid N).fixCond P.ocdg := by rw [L.fixCond_iff hocm]; omega
        rw [ite_eq_left ⟨hy2, hx2⟩, show P.kx + dx = (P.grid N).N - P.ocdg by omega,
          Grid.fixes_N2_P _ hD hP hocm hc]
        rfl
      · rw [ite_eq_right (fun h => hx2 h.2),
          Grid.fixes_N2_none _ hD hP (fun o ho => by
            left
            rcases L.diags_range ho with h | h
            · omega
            · omega)]
        show (P.grid N).base (P.kx + dx) ((P.grid N).N - 2) = _
        rw [show (P.grid N).N - 2 = P.kx + P.ocdg + dy by omega, hbase (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (fun h => hy2 h.1)]
      exact hbase (by omega)
  unfold kgPic
  rw [ite_eq_right (show ¬ (N - 1 - (P.kx + P.ocdg) < dy) by omega), ← hfix,
    reg_cell L (by omega), hking,
    L.altar_none (fun f hf' => by have := L.file_mem hf'; omega), hband, L.caps_eq,
    L.capLayer_none' (fun j hj => by have := hrR j hj; constructor <;> omega),
    L.stairAt_false (fun j hj h5 _ _ => by have := hrR j hj; omega),
    Grid.cell_eq (by omega) (by omega),
    L.strict_none' (fun cl hcl j hj => by have := L.c1clock cl hcl; omega),
    L.isl_near (turn_isl hturn)
      (fun j hj _ => by have := hrR j hj; omega)
      (fun f hf' j _ _ => by have := L.file_mem hf'; omega)
      (fun cl hcl _ => by
        rcases hfar cl hcl with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
      (fun b hb' hne => by
        have := L.file_mem (L.turn_mem hb')
        have : b ≠ P.kx - 4 := fun h => hne (by rw [h])
        omega)]
  simp only
  rw [show P.kx + dx - (P.kx - 4) = dx + 4 by omega,
    show P.kx + P.ocdg + dy - (P.kx - 4 + P.ocdg) = dy + 4 by omega]
  exact kg_assemble _ _ _ _ _

end Lay

end LatticeChess.Instance

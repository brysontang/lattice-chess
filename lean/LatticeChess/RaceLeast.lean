/-
  Lattice Chess N×N — The race game: the fewest moves a side can still need
  ========================================================================
  `least` in gamerace.mjs, the count at the heart of item 9's argument (docs/PSPACE-PLAN.md): the
  fewest moves side `s` can still need to mate, while the other side never pushes. Its clock (`L`
  moves if none runs), or a term with each literal filled: by its own queen, arrived, on her way,
  or at home, or by another queen that crosses over to it (`Queen.across`; only the loser's do in
  the game), each queen once (`fill`). Here it is a predicate, `NeedsGE S s free m` (side `s`
  needs at least `m` moves), with `∞` as `none`.

  The main lemma, `needs_step`: each move of the side to move lowers its count by at most one,
  unless it stops a queen on an exit the other side's pawn guards (`Guarded`). A move changes one
  queen's costs, each by at most one, and a filling uses each queen once (`fill_dropK`).
-/
import LatticeChess.RaceMoves

namespace LatticeChess.Race

/-- `a` is at most `k` less than `b`, counting `none` as infinite: if `a` is finite, so is `b`,
    and `b ≤ a + k`. -/
def DropK (k : Nat) (a b : Option Nat) : Prop := ∀ y, a = some y → ∃ x, b = some x ∧ x ≤ y + k

abbrev Drop1 (a b : Option Nat) : Prop := DropK 1 a b
abbrev Drop0 (a b : Option Nat) : Prop := DropK 0 a b

theorem dropK_refl (k : Nat) (a : Option Nat) : DropK k a a :=
  fun y h => ⟨y, h, Nat.le_add_right _ _⟩

theorem dropK_none (k : Nat) (b : Option Nat) : DropK k none b := fun _ h => by cases h

theorem Drop0.drop1 {a b : Option Nat} (h : Drop0 a b) : Drop1 a b := by
  intro y hy; obtain ⟨x, hx, hle⟩ := h y hy; exact ⟨x, hx, by omega⟩

theorem drop0_refl (a : Option Nat) : Drop0 a a := dropK_refl 0 a

theorem drop0_none (b : Option Nat) : Drop0 none b := dropK_none 0 b

theorem Drop1.of_eq {a b : Option Nat} (h : a = b) : Drop1 a b := by subst h; exact dropK_refl 1 a

/-- The smaller of two costs. -/
def omin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The least of a list of costs. -/
def ominList : List (Option Nat) → Option Nat
  | [] => none
  | a :: as => omin a (ominList as)

/-- The sum of two costs. -/
def oadd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

theorem omin_eq_some {a b : Option Nat} {y : Nat} (h : omin a b = some y) :
    a = some y ∨ b = some y := by
  cases a <;> cases b <;> simp only [omin, Option.some.injEq, reduceCtorEq] at h ⊢
  · exact Or.inr h
  · exact Or.inl h
  · rw [← h]; exact (Nat.min_def ..).symm ▸ (by split <;> simp)

theorem omin_le_left {a b : Option Nat} {x : Nat} (h : a = some x) :
    ∃ y, omin a b = some y ∧ y ≤ x := by
  subst h; cases b <;> simp [omin, Nat.min_le_left]

theorem omin_le_right {a b : Option Nat} {x : Nat} (h : b = some x) :
    ∃ y, omin a b = some y ∧ y ≤ x := by
  subst h; cases a <;> simp [omin, Nat.min_le_right]

theorem omin_zero_left (b : Option Nat) : omin (some 0) b = some 0 := by cases b <;> simp [omin]

theorem omin_zero_right (a : Option Nat) : omin a (some 0) = some 0 := by cases a <;> simp [omin]

theorem DropK.omin {k : Nat} {a a' b b' : Option Nat} (ha : DropK k a' a) (hb : DropK k b' b) :
    DropK k (omin a' b') (omin a b) := by
  intro y hy
  rcases omin_eq_some hy with h | h
  · obtain ⟨x, hx, hle⟩ := ha y h
    obtain ⟨z, hz, hle'⟩ := omin_le_left (b := b) hx
    exact ⟨z, hz, by omega⟩
  · obtain ⟨x, hx, hle⟩ := hb y h
    obtain ⟨z, hz, hle'⟩ := omin_le_right (a := a) hx
    exact ⟨z, hz, by omega⟩

theorem oadd_eq_some {a b : Option Nat} {y : Nat} (h : oadd a b = some y) :
    ∃ x z, a = some x ∧ b = some z ∧ y = x + z := by
  cases a <;> cases b <;> simp only [oadd, Option.some.injEq, reduceCtorEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem DropK.oadd_left {k : Nat} {a a' : Option Nat} (b : Option Nat) (h : DropK k a' a) :
    DropK k (oadd a' b) (oadd a b) := by
  intro y hy
  obtain ⟨x, z, rfl, rfl, rfl⟩ := oadd_eq_some hy
  obtain ⟨x0, hx0, hle⟩ := h x rfl
  exact ⟨x0 + z, by rw [hx0]; rfl, by omega⟩

theorem DropK.oadd_right {k : Nat} {b b' : Option Nat} (a : Option Nat) (h : DropK k b' b) :
    DropK k (oadd a b') (oadd a b) := by
  intro y hy
  obtain ⟨x, z, rfl, rfl, rfl⟩ := oadd_eq_some hy
  obtain ⟨z0, hz0, hle⟩ := h z rfl
  exact ⟨x + z0, by rw [hz0]; rfl, by omega⟩

theorem DropK.oadd0 {a a' b b' : Option Nat} (ha : Drop0 a' a) (hb : Drop0 b' b) :
    Drop0 (oadd a' b') (oadd a b) := by
  intro y hy
  obtain ⟨x, z, rfl, rfl, rfl⟩ := oadd_eq_some hy
  obtain ⟨x0, hx0, hle⟩ := ha x rfl
  obtain ⟨z0, hz0, hle'⟩ := hb z rfl
  exact ⟨x0 + z0, by rw [hx0, hz0]; rfl, by omega⟩

theorem DropK.map_add {k : Nat} {a a' : Option Nat} (p : Nat) (h : DropK k a' a) :
    DropK k (a'.map (p + ·)) (a.map (p + ·)) := by
  intro y hy
  simp only [Option.map_eq_some_iff] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨x, hx, hle⟩ := h b hb
  exact ⟨p + x, by simp [hx], by omega⟩

theorem DropK.map_succ {k : Nat} {a a' : Option Nat} (h : DropK k a' a) :
    DropK k (a'.map (· + 1)) (a.map (· + 1)) := by
  intro y hy
  simp only [Option.map_eq_some_iff] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨x, hx, hle⟩ := h b hb
  exact ⟨x + 1, by simp [hx], by omega⟩

theorem DropK.ominList {k : Nat} {α : Type} (f f' : α → Option Nat) :
    ∀ xs : List α, (∀ x ∈ xs, DropK k (f' x) (f x)) →
      DropK k (ominList (xs.map f')) (ominList (xs.map f))
  | [], _ => dropK_refl _ _
  | x :: xs, h => by
    simp only [List.map_cons]
    exact DropK.omin (h x (List.mem_cons_self ..))
      (DropK.ominList f f' xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem ominList_eq_some {α : Type} (f : α → Option Nat) :
    ∀ (xs : List α) (y : Nat), ominList (xs.map f) = some y → ∃ x ∈ xs, f x = some y
  | [], y, h => by simp [ominList] at h
  | x :: xs, y, h => by
    simp only [List.map_cons, ominList] at h
    rcases omin_eq_some h with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨x', hx', h'⟩ := ominList_eq_some f xs y h
      exact ⟨x', List.mem_cons_of_mem _ hx', h'⟩

theorem ominList_zero {α : Type} (f : α → Option Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x = some 0 → ominList (xs.map f) = some 0
  | [], _, hx, _ => by cases hx
  | y :: xs, x, hx, h => by
    simp only [List.map_cons, ominList]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h]; exact omin_zero_left _
    · rw [ominList_zero f xs x hx h]; exact omin_zero_right _

/-- The fewest moves to fill the literals `ls`: each by its own queen (costs `c`) or by another
    queen of `qs` across (costs `w`), each queen once and none of `used`. -/
def fill (c : Nat × Bool → Option Nat) (w : Nat → Option Nat) (qs : List Nat) :
    List (Nat × Bool) → List Nat → Option Nat
  | [], _ => some 0
  | l :: ls, used =>
    omin (if l.1 ∈ used then none else oadd (c l) (fill c w qs ls (l.1 :: used)))
      (ominList (qs.map fun i =>
        if i ∈ used then none else oadd (w i) (fill c w qs ls (i :: used))))

theorem fill_congr_used {c c' : Nat × Bool → Option Nat} {w w' : Nat → Option Nat}
    {qs : List Nat} {i : Nat} (hc : ∀ l, l.1 ≠ i → c' l = c l) (hw : ∀ i', i' ≠ i → w' i' = w i') :
    ∀ ls used, i ∈ used → fill c' w' qs ls used = fill c w qs ls used
  | [], _, _ => rfl
  | l :: ls, used, hi => by
    simp only [fill]
    congr 1
    · by_cases hl : l.1 ∈ used
      · rw [ite_eq_left hl, ite_eq_left hl]
      · have hli : l.1 ≠ i := fun h => hl (h ▸ hi)
        rw [ite_eq_right hl, ite_eq_right hl, hc l hli,
          fill_congr_used hc hw ls (l.1 :: used) (List.mem_cons_of_mem _ hi)]
    · congr 1
      apply List.map_congr_left
      intro i' _
      by_cases h' : i' ∈ used
      · rw [ite_eq_left h', ite_eq_left h']
      · have hii : i' ≠ i := fun h => h' (h ▸ hi)
        rw [ite_eq_right h', ite_eq_right h', hw i' hii,
          fill_congr_used hc hw ls (i' :: used) (List.mem_cons_of_mem _ hi)]

theorem fill_congr {c c' : Nat × Bool → Option Nat} {w w' : Nat → Option Nat} {qs : List Nat}
    (hc : ∀ l, c' l = c l) (hw : ∀ i, w' i = w i) :
    ∀ ls used, fill c' w' qs ls used = fill c w qs ls used := by
  have hc' : c' = c := funext hc
  have hw' : w' = w := funext hw
  subst hc' hw'
  intro ls used; rfl

/-- **Only queen `i`'s costs change, each by at most `k`: so does the filling's**, since it uses
    her once. -/
theorem fill_dropK {k : Nat} {c c' : Nat × Bool → Option Nat} {w w' : Nat → Option Nat}
    {qs : List Nat} {i : Nat} (hc : ∀ l, l.1 ≠ i → c' l = c l)
    (hci : ∀ l, l.1 = i → DropK k (c' l) (c l))
    (hw : ∀ i', i' ≠ i → w' i' = w i') (hwi : DropK k (w' i) (w i)) :
    ∀ ls used, DropK k (fill c' w' qs ls used) (fill c w qs ls used)
  | [], _ => dropK_refl _ _
  | l :: ls, used => by
    by_cases hiu : i ∈ used
    · rw [fill_congr_used hc hw _ _ hiu]; exact dropK_refl _ _
    simp only [fill]
    refine DropK.omin ?_ (DropK.ominList _ _ qs fun i' _ => ?_)
    · by_cases hl : l.1 ∈ used
      · rw [ite_eq_left hl, ite_eq_left hl]; exact dropK_refl _ _
      · rw [ite_eq_right hl, ite_eq_right hl]
        by_cases hli : l.1 = i
        · rw [fill_congr_used hc hw ls (l.1 :: used) (by rw [hli]; exact List.mem_cons_self ..)]
          exact DropK.oadd_left _ (hci l hli)
        · rw [hc l hli]
          exact DropK.oadd_right _ (fill_dropK hc hci hw hwi ls (l.1 :: used))
    · by_cases h' : i' ∈ used
      · rw [ite_eq_left h', ite_eq_left h']; exact dropK_refl _ _
      · rw [ite_eq_right h', ite_eq_right h']
        by_cases hii : i' = i
        · rw [fill_congr_used hc hw ls (i' :: used) (by rw [hii]; exact List.mem_cons_self ..), hii]
          exact DropK.oadd_left _ hwi
        · rw [hw i' hii]
          exact DropK.oadd_right _ (fill_dropK hc hci hw hwi ls (i' :: used))

/-- No cost smaller, no filling smaller. -/
theorem fill_mono0 {c c' : Nat × Bool → Option Nat} {w w' : Nat → Option Nat} {qs : List Nat}
    (hc : ∀ l, Drop0 (c' l) (c l)) (hw : ∀ i, Drop0 (w' i) (w i)) :
    ∀ ls used, Drop0 (fill c' w' qs ls used) (fill c w qs ls used)
  | [], _ => dropK_refl _ _
  | l :: ls, used => by
    simp only [fill]
    refine DropK.omin ?_ (DropK.ominList _ _ qs fun i' _ => ?_)
    · by_cases hl : l.1 ∈ used
      · rw [ite_eq_left hl, ite_eq_left hl]; exact dropK_refl _ _
      · rw [ite_eq_right hl, ite_eq_right hl]; exact DropK.oadd0 (hc l) (fill_mono0 hc hw ls _)
    · by_cases h' : i' ∈ used
      · rw [ite_eq_left h', ite_eq_left h']; exact dropK_refl _ _
      · rw [ite_eq_right h', ite_eq_right h']; exact DropK.oadd0 (hw i') (fill_mono0 hc hw ls _)

/-- Literal costs of `t` or more each, one more for each literal failing `P`, and as much for any
    queen across: the filling is the length times `t`, plus one if some literal fails. -/
theorem fill_ge {c : Nat × Bool → Option Nat} {w : Nat → Option Nat} {qs : List Nat}
    (t : Nat) (P : Nat × Bool → Bool) :
    ∀ ls used x, (∀ l ∈ ls, ∀ a, c l = some a → t ≤ a ∧ (P l = false → t + 1 ≤ a)) →
      (∀ l ∈ ls, ∀ i ∈ qs, ∀ a, w i = some a → t ≤ a ∧ (P l = false → t + 1 ≤ a)) →
      fill c w qs ls used = some x → ls.length * t ≤ x ∧ (ls.all P = false → ls.length * t + 1 ≤ x)
  | [], _, x, _, _, _ => by simp
  | l :: ls, used, x, hc, hw, h => by
    simp only [fill] at h
    have hc' : ∀ l' ∈ ls, ∀ a, c l' = some a → t ≤ a ∧ (P l' = false → t + 1 ≤ a) :=
      fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')
    have hw' : ∀ l' ∈ ls, ∀ i ∈ qs, ∀ a, w i = some a → t ≤ a ∧ (P l' = false → t + 1 ≤ a) :=
      fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    have key : ∀ a b, t ≤ a ∧ (P l = false → t + 1 ≤ a) →
        ls.length * t ≤ b ∧ (ls.all P = false → ls.length * t + 1 ≤ b) →
        (l :: ls).length * t ≤ a + b ∧
          ((l :: ls).all P = false → (l :: ls).length * t + 1 ≤ a + b) := by
      intro a b ⟨h1, h2⟩ ⟨ih1, ih2⟩
      simp only [List.length_cons, Nat.succ_mul, List.all_cons, Bool.and_eq_false_iff]
      refine ⟨by omega, fun hf => ?_⟩
      rcases hf with hf | hf
      · have := h2 hf; omega
      · have := ih2 hf; omega
    rcases omin_eq_some h with h | h
    · split at h
      · cases h
      · obtain ⟨a, b, ha, hb, rfl⟩ := oadd_eq_some h
        exact key a b (hc l (List.mem_cons_self ..) a ha) (fill_ge t P ls _ b hc' hw' hb)
    · obtain ⟨i, hi, h⟩ := ominList_eq_some _ qs x h
      split at h
      · cases h
      · obtain ⟨a, b, ha, hb, rfl⟩ := oadd_eq_some h
        exact key a b (hw l (List.mem_cons_self ..) i hi a ha) (fill_ge t P ls _ b hc' hw' hb)

/-- **A filling of no moves**: the literals passing `P` each by its own queen at no cost, the
    rest by queens across at no cost (`av`), each once. -/
theorem fill_zero {c : Nat × Bool → Option Nat} {w : Nat → Option Nat} {qs : List Nat}
    (P : Nat × Bool → Bool) :
    ∀ (ls : List (Nat × Bool)) (used av : List Nat), (ls.map Prod.fst).Nodup → av.Nodup →
      (∀ i ∈ av, i ∈ qs ∧ w i = some 0 ∧ i ∉ used) →
      (∀ l ∈ ls, P l = true → c l = some 0 ∧ l.1 ∉ used ∧ l.1 ∉ av) →
      (ls.filter fun l => !P l).length ≤ av.length →
      fill c w qs ls used = some 0
  | [], _, _, _, _, _, _, _ => rfl
  | l :: ls, used, av, hnd, hav, hA, hP, hlen => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [fill]
    cases hp : P l
    · -- `l` is filled by the first queen across
      simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, List.length_cons] at hlen
      cases av with
      | nil => simp at hlen
      | cons a av' =>
        simp only [List.nodup_cons] at hav
        obtain ⟨haq, haw, hau⟩ := hA a (List.mem_cons_self ..)
        have hrest : fill c w qs ls (a :: used) = some 0 := by
          refine fill_zero P ls (a :: used) av' hnd.2 hav.2 (fun i hi => ?_) (fun l' hl' hpl' => ?_)
            (by simp only [List.length_cons] at hlen; omega)
          · obtain ⟨h1, h2, h3⟩ := hA i (List.mem_cons_of_mem _ hi)
            refine ⟨h1, h2, ?_⟩
            simp only [List.mem_cons, not_or]
            exact ⟨fun h => hav.1 (h ▸ hi), h3⟩
          · obtain ⟨h1, h2, h3⟩ := hP l' (List.mem_cons_of_mem _ hl') hpl'
            refine ⟨h1, ?_, fun h => h3 (List.mem_cons_of_mem _ h)⟩
            simp only [List.mem_cons, not_or]
            exact ⟨fun h => h3 (h ▸ List.mem_cons_self ..), h2⟩
        have hmin : ominList (qs.map fun i => if i ∈ used then none
            else oadd (w i) (fill c w qs ls (i :: used))) = some 0 :=
          ominList_zero _ qs a haq (by simp only [ite_eq_right hau, haw, hrest]; rfl)
        rw [hmin, omin_zero_right]
    · -- `l` is filled by its own queen
      obtain ⟨h1, h2, h3⟩ := hP l (List.mem_cons_self ..) hp
      have hrest : fill c w qs ls (l.1 :: used) = some 0 := by
        refine fill_zero P ls (l.1 :: used) av hnd.2 hav (fun i hi => ?_) (fun l' hl' hpl' => ?_)
          (by simp only [List.filter_cons, hp, Bool.not_true] at hlen; simpa using hlen)
        · obtain ⟨g1, g2, g3⟩ := hA i hi
          refine ⟨g1, g2, ?_⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => h3 (h ▸ hi), g3⟩
        · obtain ⟨g1, g2, g3⟩ := hP l' (List.mem_cons_of_mem _ hl') hpl'
          refine ⟨g1, ?_, g3⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hnd.1 ⟨l', hl', h⟩, g2⟩
      rw [ite_eq_right h2, h1, hrest]
      exact omin_zero_left _

/-- The sum of a term's literal costs, `none` if one of them is. -/
def costSum (c : Nat × Bool → Option Nat) : List (Nat × Bool) → Option Nat
  | [] => some 0
  | l :: ls =>
    match c l, costSum c ls with
    | some a, some b => some (a + b)
    | _, _ => none

theorem costSum_congr (c0 c1 : Nat × Bool → Option Nat) :
    ∀ ls : List (Nat × Bool), (∀ l ∈ ls, c1 l = c0 l) → costSum c1 ls = costSum c0 ls
  | [], _ => rfl
  | l :: ls, h => by
    simp only [costSum]
    rw [h l (List.mem_cons_self ..), costSum_congr c0 c1 ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]

/-- A queen's cost for a literal with sign `g` of term `j`, given what it needs from home. -/
def qCost (q : Queen) (fh : Option Nat) (j : Nat) (g : Bool) : Option Nat :=
  match q with
  | .home => fh
  | .route _ g' p n jj =>
    if p = n then (if (jj = some j ∨ jj = none) ∧ g' = g then some 0 else none)
    else if g' = g then some (n - p)
    else fh.map (p + ·)
  | _ => none

theorem qCost_mono {q : Queen} {fh fh' : Option Nat} {j : Nat} {g : Bool} (h : Drop1 fh' fh) :
    Drop1 (qCost q fh' j g) (qCost q fh j g) := by
  intro y hy
  cases q with
  | home => exact h y hy
  | route x g' p n jj =>
    simp only [qCost] at hy ⊢
    split at hy
    · exact ⟨y, by simp_all, by omega⟩
    · split at hy
      · exact ⟨y, by simp_all, by omega⟩
      · simp only [Option.map_eq_some_iff] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, hle⟩ := h a ha
        refine ⟨p + b, ?_, by omega⟩
        simp_all
  | dead => cases hy
  | onE => cases hy
  | across => cases hy

theorem qCost_on {x : Exit} {g' : Bool} {p n : Nat} {jj : Option Nat} {fh : Option Nat} {j : Nat}
    {g : Bool} (hp : p + 1 < n) :
    Drop1 (qCost (.route x g' (p + 1) n jj) fh j g) (qCost (.route x g' p n jj) fh j g) := by
  intro y hy
  simp only [qCost, show p + 1 ≠ n by omega, show p ≠ n by omega, ite_false] at hy ⊢
  split at hy
  · simp only [Option.some.injEq] at hy; subst hy; simp_all; omega
  · simp only [Option.map_eq_some_iff] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    simp_all; omega

theorem qCost_arrive {x : Exit} {g' : Bool} {p n : Nat} {jj jj' : Option Nat} {fh : Option Nat}
    {j : Nat} {g : Bool} (hp : p < n) (hp' : n ≤ p + 1) :
    Drop1 (qCost (.route x g' n n jj') fh j g) (qCost (.route x g' p n jj) fh j g) := by
  intro y hy
  simp only [qCost, ite_true, show p ≠ n by omega, ite_false] at hy ⊢
  split at hy
  · next hc =>
    simp only [Option.some.injEq] at hy; subst hy
    simp [hc.2]; omega
  · cases hy

theorem qCost_back {x : Exit} {g' : Bool} {p n : Nat} {jj : Option Nat} {fh : Option Nat} {j : Nat}
    {g : Bool} (hp : p < n) (hfh : ∀ y, fh = some y → n ≤ y + 2) :
    Drop1 (qCost (if p = 1 then .home else .route x g' (p - 1) n jj) fh j g)
      (qCost (.route x g' p n jj) fh j g) := by
  intro y hy
  by_cases h1 : p = 1
  · subst h1
    simp only [ite_true, qCost] at hy
    simp only [qCost, show 1 ≠ n by omega, ite_false]
    split
    · have := hfh y hy; exact ⟨_, rfl, by omega⟩
    · exact ⟨1 + y, by simp [hy], by omega⟩
  · simp only [h1, ite_false, qCost, show p - 1 ≠ n by omega, show p ≠ n by omega] at hy ⊢
    split at hy
    · simp only [Option.some.injEq] at hy; subst hy; simp_all; omega
    · simp only [Option.map_eq_some_iff] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      simp_all; omega

theorem qCost_launch {x : Exit} {g' : Bool} {need : Nat} {fh : Option Nat} {j : Nat} {g : Bool}
    (hfh : g' = g → fh = some need) :
    Drop1 (qCost (.route x g' 1 need none) fh j g) (qCost .home fh j g) := by
  intro y hy
  simp only [qCost] at hy ⊢
  split at hy
  · next h1 =>
    split at hy
    · next hc => simp only [Option.some.injEq] at hy; subst hy; rw [hfh hc.2]; exact ⟨_, rfl, by omega⟩
    · cases hy
  · next h1 =>
    split at hy
    · next hg => simp only [Option.some.injEq] at hy; subst hy; rw [hfh hg]; exact ⟨_, rfl, by omega⟩
    · simp only [Option.map_eq_some_iff] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, ha, by omega⟩

theorem qCost_gone {fh : Option Nat} {j : Nat} {g : Bool} (q : Queen) (hq : q = .dead ∨ q = .onE)
    (q0 : Queen) (fh0 : Option Nat) : Drop0 (qCost q fh j g) (qCost q0 fh0 j g) := by
  rcases hq with rfl | rfl <;> exact drop0_none _

/-- A queen's moves to cross over, given what she needs from home to (`oc`) and which signs no
    term has (`e`): none once across, one once arrived for every clause, what is left of her route
    and one more, or (her sign in no term) back home first. -/
def qAcross (q : Queen) (oc : Option Nat) (e : Bool → Bool) : Option Nat :=
  match q with
  | .home => oc
  | .across => some 0
  | .route _ g p n jj =>
    if p = n then (if jj = none then some 1 else none)
    else if e g then oc.map (p + ·) else some (n - p + 1)
  | _ => none

theorem qAcross_mono {k : Nat} (q : Queen) {oc oc' : Option Nat} (e : Bool → Bool)
    (h : DropK k oc' oc) : DropK k (qAcross q oc' e) (qAcross q oc e) := by
  cases q with
  | home => exact h
  | route x g p n jj =>
    simp only [qAcross]
    by_cases hpn : p = n
    · rw [ite_eq_left hpn, ite_eq_left hpn]; exact dropK_refl _ _
    · rw [ite_eq_right hpn, ite_eq_right hpn]
      cases e g
      · exact dropK_refl _ _
      · exact DropK.map_add p h
  | dead => exact dropK_refl _ _
  | onE => exact dropK_refl _ _
  | across => exact dropK_refl _ _

theorem qAcross_on {x : Exit} {g : Bool} {p n : Nat} {jj : Option Nat} {oc : Option Nat}
    {e : Bool → Bool} (hp : p + 1 < n) :
    Drop1 (qAcross (.route x g (p + 1) n jj) oc e) (qAcross (.route x g p n jj) oc e) := by
  intro y hy
  simp only [qAcross, ite_eq_right (show p + 1 ≠ n by omega), ite_eq_right (show p ≠ n by omega)]
    at hy ⊢
  cases he : e g <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hy ⊢
  · simp only [Option.some.injEq] at hy; exact ⟨_, rfl, by omega⟩
  · simp only [Option.map_eq_some_iff] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨p + a, by simp [ha], by omega⟩

theorem qAcross_arrive {x : Exit} {g : Bool} {p n : Nat} {jj jj' : Option Nat} {oc : Option Nat}
    {e : Bool → Bool} (hp : p < n) (hp' : n ≤ p + 1) (he : e g = false) :
    Drop1 (qAcross (.route x g n n jj') oc e) (qAcross (.route x g p n jj) oc e) := by
  intro y hy
  simp only [qAcross, ite_eq_right (show p ≠ n by omega), he, Bool.false_eq_true, ↓reduceIte]
    at hy ⊢
  split at hy
  · simp only [Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, by omega⟩
  · cases hy

theorem qAcross_launch {x : Exit} {g : Bool} {need : Nat} {oc : Option Nat} {e : Bool → Bool}
    (hn : 1 < need) (hoc : e g = false → ∃ z, oc = some z ∧ z ≤ need + 1) :
    Drop1 (qAcross (.route x g 1 need none) oc e) (qAcross .home oc e) := by
  intro y hy
  simp only [qAcross, ite_eq_right (show (1 : Nat) ≠ need by omega)] at hy ⊢
  cases he : e g <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hy
  · obtain ⟨z, hz, hle⟩ := hoc he
    simp only [Option.some.injEq] at hy
    exact ⟨z, hz, by omega⟩
  · simp only [Option.map_eq_some_iff] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, ha, by omega⟩

theorem qAcross_back {x : Exit} {g : Bool} {p n : Nat} {jj : Option Nat} {oc : Option Nat}
    {e : Bool → Bool} (hp : p < n) (hoc : ∀ z, oc = some z → n ≤ z + 1) :
    Drop1 (qAcross (if p = 1 then .home else .route x g (p - 1) n jj) oc e)
      (qAcross (.route x g p n jj) oc e) := by
  intro y hy
  by_cases h1 : p = 1
  · subst h1
    simp only [ite_true, qAcross] at hy
    simp only [qAcross, ite_eq_right (show 1 ≠ n by omega)]
    cases he : e g <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨_, rfl, by have := hoc y hy; omega⟩
    · exact ⟨1 + y, by simp [hy], by omega⟩
  · simp only [h1, ite_false, qAcross, ite_eq_right (show p - 1 ≠ n by omega),
      ite_eq_right (show p ≠ n by omega)] at hy ⊢
    cases he : e g <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    · simp only [Option.some.injEq] at hy; exact ⟨_, rfl, by omega⟩
    · simp only [Option.map_eq_some_iff] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨p + a, by simp [ha], by omega⟩

theorem qAcross_cross {x : Exit} {g : Bool} {n : Nat} {oc : Option Nat} {e : Bool → Bool} :
    Drop1 (qAcross .across oc e) (qAcross (.route x g n n none) oc e) := by
  intro y hy
  simp only [qAcross, Option.some.injEq] at hy
  subst hy
  exact ⟨1, by simp [qAcross], by omega⟩

namespace Spec

variable (sp : Spec)

/-- The moves side `s` needs to bring its queen of controller `v` out with sign `g` from home, or
    `none` if it never can (a constant's pawn, or the other side's pawn still unset). With
    `free v`, the push of its own unset pawn costs no move. -/
def fromHome (S : State) (s : Side) (free : Nat → Bool) (v : Nat) (g : Bool) : Option Nat :=
  if sp.owner v = s then
    if g then
      if 1 ≤ S.f v then some sp.t
      else if sp.pushable v then some (if free v then sp.t else sp.t + 1)
      else none
    else none
  else if g then (if 1 ≤ S.f v then some sp.t else none)
  else if S.f v = 0 then some sp.t else some (sp.t + 1)

/-- The moves side `s`'s queen needs for literal `l` of its term `j`: none once arrived there with
    its sign, what is left of its route with its sign, back home and out again with the other. -/
def litCost (S : State) (s : Side) (free : Nat → Bool) (j : Nat) (l : Nat × Bool) : Option Nat :=
  qCost (S.q l.1 s) (sp.fromHome S s free l.1 l.2) j l.2

/-- The moves side `s`'s queen of controller `i` needs from home to cross over: out with a sign
    some term of `s`'s has, to her clause island, and across. -/
def outCost (S : State) (s : Side) (free : Nat → Bool) (i : Nat) : Option Nat :=
  omin (if (sp.termsOf s i false).isEmpty then none else (sp.fromHome S s free i false).map (· + 1))
    (if (sp.termsOf s i true).isEmpty then none else (sp.fromHome S s free i true).map (· + 1))

/-- The moves side `s`'s queen of controller `i` needs to cross over, after which she fills any
    one literal of any term. -/
def acrossCost (S : State) (s : Side) (free : Nat → Bool) (i : Nat) : Option Nat :=
  qAcross (S.q i s) (sp.outCost S s free i) fun g => (sp.termsOf s i g).isEmpty

/-- The fewest moves to fill term `j` of side `s`'s: each literal by its own queen or by another
    across, each queen once. -/
def fillOf (S : State) (s : Side) (free : Nat → Bool) (j : Nat) : Option Nat :=
  fill (sp.litCost S s free j) (sp.acrossCost S s free) sp.ctrls (sp.termAt s j) []

/-- The fewest moves term `j` of side `s` can still need. -/
def termCost (S : State) (s : Side) (free : Nat → Bool) (j : Nat) : Option Nat :=
  (sp.fillOf S s free j).map (S.tl s + ·)

/-- The moves side `s`'s clock needs: what it has left, or `L` if it has none running. -/
def clockLeast (S : State) (s : Side) : Nat :=
  match S.R s with
  | some r => r
  | none => sp.L

/-- Side `s` needs at least `m` moves to mate, by its clock or any of its terms. -/
def NeedsGE (S : State) (s : Side) (free : Nat → Bool) (m : Nat) : Prop :=
  m ≤ sp.clockLeast S s ∧
    ∀ j, j < (sp.terms s).length → ∀ c, sp.termCost S s free j = some c → m ≤ c

theorem fromHome_congr {S S' : State} {s : Side} {free : Nat → Bool} {v : Nat} {g : Bool}
    (hf : S'.f v = S.f v) : sp.fromHome S' s free v g = sp.fromHome S s free v g := by
  simp [fromHome, hf]

theorem litCost_congr {S S' : State} {s : Side} {free : Nat → Bool} {j : Nat} {l : Nat × Bool}
    (hq : S'.q l.1 s = S.q l.1 s) (hf : S'.f l.1 = S.f l.1) :
    sp.litCost S' s free j l = sp.litCost S s free j l := by
  unfold litCost; rw [hq, sp.fromHome_congr hf]

theorem outCost_congr {S S' : State} {s : Side} {free : Nat → Bool} {i : Nat}
    (hf : S'.f i = S.f i) : sp.outCost S' s free i = sp.outCost S s free i := by
  unfold outCost; rw [sp.fromHome_congr hf, sp.fromHome_congr hf]

theorem acrossCost_congr {S S' : State} {s : Side} {free : Nat → Bool} {i : Nat}
    (hq : S'.q i s = S.q i s) (hf : S'.f i = S.f i) :
    sp.acrossCost S' s free i = sp.acrossCost S s free i := by
  unfold acrossCost; rw [hq, sp.outCost_congr hf]

/-- The filling looks at side `s`'s queens and what each needs from home. -/
theorem fillOf_congr_fh {S S' : State} {s : Side} {free : Nat → Bool} (j : Nat)
    (hq : ∀ v, S'.q v s = S.q v s)
    (hfh : ∀ v g, sp.fromHome S' s free v g = sp.fromHome S s free v g) :
    sp.fillOf S' s free j = sp.fillOf S s free j := by
  unfold fillOf
  apply fill_congr
  · intro l; simp only [litCost, hq, hfh]
  · intro i; simp only [acrossCost, outCost, hq, hfh]

theorem fillOf_congr {S S' : State} {s : Side} {free : Nat → Bool} (j : Nat)
    (hq : ∀ v, S'.q v s = S.q v s) (hf : ∀ v, S'.f v = S.f v) :
    sp.fillOf S' s free j = sp.fillOf S s free j :=
  sp.fillOf_congr_fh j hq (fun v _ => sp.fromHome_congr (hf v))

theorem termCost_congr {S S' : State} {s : Side} {free : Nat → Bool} (j : Nat)
    (hq : ∀ v, S'.q v s = S.q v s) (hf : ∀ v, S'.f v = S.f v) (htl : S'.tl s = S.tl s) :
    sp.termCost S' s free j = sp.termCost S s free j := by
  unfold termCost; rw [htl, sp.fillOf_congr j hq hf]

theorem needs_of_drop {S S' : State} {s : Side} {free : Nat → Bool} {m : Nat}
    (hc : sp.clockLeast S s ≤ sp.clockLeast S' s + 1)
    (ht : ∀ j, Drop1 (sp.termCost S' s free j) (sp.termCost S s free j))
    (h : sp.NeedsGE S s free (m + 1)) : sp.NeedsGE S' s free m := by
  refine ⟨by have := h.1; omega, fun j hj c hc' => ?_⟩
  obtain ⟨x, hx, hle⟩ := ht j c hc'
  have := h.2 j hj x hx; omega

theorem needs_of_drop0 {S S' : State} {s : Side} {free : Nat → Bool} {m : Nat}
    (hc : sp.clockLeast S s ≤ sp.clockLeast S' s)
    (ht : ∀ j, Drop0 (sp.termCost S' s free j) (sp.termCost S s free j))
    (h : sp.NeedsGE S s free m) : sp.NeedsGE S' s free m := by
  refine ⟨by have := h.1; omega, fun j hj c hc' => ?_⟩
  obtain ⟨x, hx, hle⟩ := ht j c hc'
  have := h.2 j hj x hx; omega

/-- **A term's count when only controller `i` changed for side `s`**: by at most `k`, if each of
    her costs did (`fill_dropK`). -/
theorem termCost_dropK {S S' : State} {s : Side} {free : Nat → Bool} {k : Nat} (i j : Nat)
    (htl : S.tl s ≤ S'.tl s)
    (hq : ∀ v, v ≠ i → S'.q v s = S.q v s) (hf : ∀ v, v ≠ i → S'.f v = S.f v)
    (hi : ∀ g, DropK k (sp.litCost S' s free j (i, g)) (sp.litCost S s free j (i, g)))
    (hw : DropK k (sp.acrossCost S' s free i) (sp.acrossCost S s free i)) :
    DropK k (sp.termCost S' s free j) (sp.termCost S s free j) := by
  have hs := fill_dropK (qs := sp.ctrls) (i := i)
    (fun l hl => sp.litCost_congr (hq l.1 hl) (hf l.1 hl))
    (fun l hl => by obtain ⟨v, g⟩ := l; simp only at hl; subst hl; exact hi g)
    (fun i' hi' => sp.acrossCost_congr (hq i' hi') (hf i' hi')) hw (sp.termAt s j) []
  intro y hy
  simp only [termCost, fillOf, Option.map_eq_some_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, hle⟩ := hs a ha
  refine ⟨S.tl s + b, ?_, by omega⟩
  simp [termCost, fillOf, hb]

/-- A term's count when only controller `i` changed for side `s`, by at most one there. -/
theorem termCost_drop1 {S S' : State} {s : Side} {free : Nat → Bool} (i j : Nat)
    (htl : S'.tl s = S.tl s)
    (hq : ∀ v, v ≠ i → S'.q v s = S.q v s) (hf : ∀ v, v ≠ i → S'.f v = S.f v)
    (hi : ∀ g, Drop1 (sp.litCost S' s free j (i, g)) (sp.litCost S s free j (i, g)))
    (hw : Drop1 (sp.acrossCost S' s free i) (sp.acrossCost S s free i)) :
    Drop1 (sp.termCost S' s free j) (sp.termCost S s free j) :=
  sp.termCost_dropK i j (by rw [htl]; exact Nat.le_refl _) hq hf hi hw

/-- The same when nothing of side `s`'s changed at controller `i` either. -/
theorem termCost_drop0 {S S' : State} {s : Side} {free : Nat → Bool} (i j : Nat)
    (htl : S.tl s ≤ S'.tl s)
    (hq : ∀ v, v ≠ i → S'.q v s = S.q v s) (hf : ∀ v, v ≠ i → S'.f v = S.f v)
    (hi : ∀ g, Drop0 (sp.litCost S' s free j (i, g)) (sp.litCost S s free j (i, g)))
    (hw : Drop0 (sp.acrossCost S' s free i) (sp.acrossCost S s free i)) :
    Drop0 (sp.termCost S' s free j) (sp.termCost S s free j) :=
  sp.termCost_dropK i j htl hq hf hi hw

theorem fromHome_ge {S : State} {s : Side} {free : Nat → Bool} {v : Nat} {g : Bool} {y : Nat}
    (h : sp.fromHome S s free v g = some y) : sp.t ≤ y := by
  unfold fromHome at h
  cases g <;> cases hf : free v <;> cases hp : sp.pushable v <;> by_cases h1 : sp.owner v = s <;>
    by_cases h3 : 1 ≤ S.f v <;> by_cases h6 : S.f v = 0 <;> simp_all <;> omega

theorem fromHome_launch {S : State} {s : Side} {free : Nat → Bool} {i : Nat} {x : Exit} {g : Bool}
    {need : Nat} (hx : sp.ExitOK s i (S.f i) x g need) (hg : ¬ sp.Guarded s i (S.f i) x g) :
    sp.fromHome S s free i g = some need := by
  unfold ExitOK at hx; unfold Guarded at hg; unfold fromHome
  rcases hx with ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ |
    ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ <;> simp_all

theorem need_ge {s : Side} {i f : Nat} {x : Exit} {g : Bool} {need : Nat}
    (hx : sp.ExitOK s i f x g need) : sp.t ≤ need ∧ need ≤ sp.t + 1 := by
  unfold ExitOK at hx
  rcases hx with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ |
    ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> omega

/-- Crossing over from home takes the way out and one move more. -/
theorem outCost_ge {S : State} {s : Side} {free : Nat → Bool} {i : Nat} {y : Nat}
    (h : sp.outCost S s free i = some y) : sp.t + 1 ≤ y := by
  unfold outCost at h
  have key : ∀ g, (if (sp.termsOf s i g).isEmpty then none
      else (sp.fromHome S s free i g).map (· + 1)) = some y → sp.t + 1 ≤ y := by
    intro g hg
    split at hg
    · cases hg
    · simp only [Option.map_eq_some_iff] at hg
      obtain ⟨a, ha, rfl⟩ := hg
      have := sp.fromHome_ge ha; omega
  rcases omin_eq_some h with h | h
  · exact key false h
  · exact key true h

theorem outCost_le {S : State} {s : Side} {free : Nat → Bool} {i : Nat} {g : Bool} {a : Nat}
    (he : (sp.termsOf s i g).isEmpty = false) (h : sp.fromHome S s free i g = some a) :
    ∃ z, sp.outCost S s free i = some z ∧ z ≤ a + 1 := by
  unfold outCost
  cases g
  · exact omin_le_left (x := a + 1) (by simp [he, h])
  · exact omin_le_right (x := a + 1) (by simp [he, h])

theorem outCost_mono {k : Nat} {S S' : State} {s : Side} {free free' : Nat → Bool} {i : Nat}
    (h : ∀ g, DropK k (sp.fromHome S' s free' i g) (sp.fromHome S s free i g)) :
    DropK k (sp.outCost S' s free' i) (sp.outCost S s free i) := by
  unfold outCost
  have key : ∀ g, DropK k (if (sp.termsOf s i g).isEmpty then none
      else (sp.fromHome S' s free' i g).map (· + 1))
      (if (sp.termsOf s i g).isEmpty then none else (sp.fromHome S s free i g).map (· + 1)) := by
    intro g
    by_cases he : (sp.termsOf s i g).isEmpty = true
    · rw [ite_eq_left he, ite_eq_left he]; exact dropK_refl _ _
    · rw [ite_eq_right he, ite_eq_right he]; exact DropK.map_succ (h g)
  exact DropK.omin (key false) (key true)

/-- A queen at home or taken needs `t + 1` moves or more to cross over. -/
theorem acrossCost_home {S : State} {s : Side} {free : Nat → Bool} {i : Nat} {a : Nat}
    (hq : S.q i s = .home ∨ S.q i s = .dead) (h : sp.acrossCost S s free i = some a) :
    sp.t + 1 ≤ a := by
  unfold acrossCost at h
  rcases hq with hq | hq <;> rw [hq] at h
  · exact sp.outCost_ge h
  · simp [qAcross] at h

/-- A launch off an unguarded exit lowers each of the mover's terms' counts by at most one. -/
theorem termCost_launch {S S1 : State} {i : Nat} {x : Exit} {g : Bool} {free : Nat → Bool}
    (ht : 2 ≤ sp.t) (hm : sp.Mv S (.launch i x g, S1)) (hg : ¬ sp.Guarded S.turn i (S.f i) x g)
    (j : Nat) : Drop1 (sp.termCost S1 S.turn free j) (sp.termCost S S.turn free j) := by
  cases hm with
  | launch _ _ _ need hi hq hs hx hw =>
    have hfh := sp.fromHome_launch (free := free) hx hg
    have hn := sp.need_ge hx
    refine sp.termCost_drop1 i j rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g' => ?_) ?_
    · simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.fromHome_congr (S := S) rfl, hq]
      apply qCost_launch
      intro hgg; subst hgg; exact hfh
    · simp only [acrossCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.outCost_congr (S := S) rfl, hq]
      exact qAcross_launch (by omega) (fun he => sp.outCost_le he hfh)

/-- A queen on her way needs `t` moves or more to cross over, if what is left of her route and
    one more is `t` or more. -/
theorem acrossCost_route_ge {S : State} {s : Side} {free : Nat → Bool} {i : Nat} {x : Exit}
    {g : Bool} {p n : Nat} {jj : Option Nat} (hq : S.q i s = .route x g p n jj) (hpn : p < n)
    (hn : sp.t ≤ n - p + 1) {a : Nat} (h : sp.acrossCost S s free i = some a) : sp.t ≤ a := by
  unfold acrossCost at h
  rw [hq] at h
  simp only [qAcross, ite_eq_right (show p ≠ n by omega)] at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    have := sp.outCost_ge hb; omega
  · simp only [Option.some.injEq] at h; omega

/-- **Each move of the side to move lowers each of its terms' counts by at most one**, unless it
    stops a queen on an exit the other side's pawn guards. It needs three facts about the position:
    routes are two moves long or more, no queen's route is longer than the detour, and none of the
    other side's queens left by eT before its pawn was set. -/
theorem termCost_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (ht : 2 ≤ sp.t)
    (hroute : ∀ i x g p n j, S.q i S.turn = .route x g p n j → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n j, S.q i S.turn.opp = .route x g p n j → x = .T → 1 ≤ S.f i)
    (hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g)
    {free : Nat → Bool} (j : Nat) :
    Drop1 (sp.termCost S' S.turn free j) (sp.termCost S S.turn free j) := by
  cases hm with
  | tick r hR hr =>
    rw [sp.termCost_congr j (fun _ => rfl) (fun _ => rfl) rfl]; exact dropK_refl _ _
  | altar htl hc =>
    have hcs : sp.fillOf (S.next.setTl S.turn (S.tl S.turn - 1)) S.turn free j =
        sp.fillOf S S.turn free j := sp.fillOf_congr j (fun _ => rfl) (fun _ => rfl)
    intro y hy
    simp only [termCost, hcs, Option.map_eq_some_iff] at hy ⊢
    obtain ⟨a, ha, hy⟩ := hy
    refine ⟨S.tl S.turn + a, ⟨a, ha, rfl⟩, ?_⟩
    simp at hy; omega
  | on i x g' p n jj hi hq hp =>
    refine sp.termCost_drop1 i j rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_) ?_
    · simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.fromHome_congr (S := S) rfl, hq]
      exact qCost_on hp
    · simp only [acrossCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.outCost_congr (S := S) rfl, hq]
      exact qAcross_on hp
  | arrive i x g' p n jj jj' hi hq hp hp' hl hw hne =>
    refine sp.termCost_drop1 i j rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_) ?_
    · simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.fromHome_congr (S := S) rfl, hq]
      exact qCost_arrive hp hp'
    · simp only [acrossCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.outCost_congr (S := S) rfl, hq]
      exact qAcross_arrive hp hp' (by simpa using hne)
  | pxQ i hi ho he =>
    have hf0 : S.f i ≠ 0 := by
      intro hf
      unfold exposed at he
      rw [ho] at he
      split at he
      · next x g p n j hq =>
        have := hxT i x g p n j hq
        cases x <;> simp_all
      · cases he
    simp only [hf0, ite_false]
    exact Drop1.of_eq (sp.termCost_congr j (fun v => by simp) (fun _ => rfl) rfl)
  | qxE i hi he hR hq =>
    have key : ∀ (S'' : State), (∀ v, S''.q v S.turn = if v = i then .onE else S.q v S.turn) →
        (∀ v, S''.f v = S.f v) → S''.tl S.turn = S.tl S.turn →
        Drop1 (sp.termCost S'' S.turn free j) (sp.termCost S S.turn free j) := by
      intro S'' hq'' hf'' htl''
      apply Drop0.drop1
      refine sp.termCost_drop0 i j (by rw [htl'']; exact Nat.le_refl _)
        (fun v hv => by rw [hq'']; simp [hv]) (fun v _ => hf'' v) (fun g => ?_) ?_
      · have : sp.litCost S'' S.turn free j (i, g) = none := by simp [litCost, hq'', qCost]
        rw [this]; exact drop0_none _
      · have : sp.acrossCost S'' S.turn free i = none := by simp [acrossCost, hq'', qAcross]
        rw [this]; exact drop0_none _
    split
    · apply key
      · intro v; by_cases hv : v = i <;> simp [hv]
      · intro v; rfl
      · rfl
    · apply key
      · intro v; by_cases hv : v = i <;> simp [hv]
      · intro v; rfl
      · rfl
  | clock i hi hq hR hc he =>
    apply Drop0.drop1
    refine sp.termCost_drop0 i j ?_ ?_ ?_ ?_ ?_
    · simp
    · intro v hv; simp [hv]
    · intro v _; rfl
    · intro g
      have : sp.litCost ((S.next.setQ i S.turn .onE).setR S.turn (some (sp.L - 1))) S.turn free j
          (i, g) = none := by simp [litCost, qCost]
      rw [this]; exact drop0_none _
    · have : sp.acrossCost ((S.next.setQ i S.turn .onE).setR S.turn (some (sp.L - 1))) S.turn
          free i = none := by simp [acrossCost, qAcross]
      rw [this]; exact drop0_none _
  | launch i x g' need hi hq hs hx hw =>
    exact sp.termCost_launch ht (.launch i x g' need hi hq hs hx hw) (hstop i x g' rfl) j
  | set i hi ho hp hf =>
    have hfh : ∀ g, Drop1 (sp.fromHome (S.next.setF i 1) S.turn free i g)
        (sp.fromHome S S.turn free i g) := by
      intro g y hy
      have hS' : sp.fromHome (S.next.setF i 1) S.turn free i g = if g then some sp.t else none := by
        simp [fromHome, ho]
      have hS : sp.fromHome S S.turn free i g =
          if g then some (if free i then sp.t else sp.t + 1) else none := by
        simp [fromHome, ho, hf, hp]
      rw [hS'] at hy; rw [hS]
      cases g
      · simp at hy
      · simp only [ite_true, Option.some.injEq] at hy; subst hy
        exact ⟨if free i then sp.t else sp.t + 1, by simp, by split <;> omega⟩
    refine sp.termCost_drop1 i j rfl (fun _ _ => rfl) (fun v hv => by simp [hv]) (fun g => ?_) ?_
    · simp only [litCost]
      exact qCost_mono (hfh g)
    · simp only [acrossCost, State.setF_q, State.next_q]
      exact qAcross_mono _ _ (sp.outCost_mono hfh)
  | back i x g' p n jj hi hq hp hl =>
    refine sp.termCost_drop1 i j rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_) ?_
    · simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.fromHome_congr (S := S) rfl, hq]
      apply qCost_back hp
      intro y hy
      have := sp.fromHome_ge hy
      have := hroute i x g' p n jj hq
      omega
    · simp only [acrossCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.outCost_congr (S := S) rfl, hq]
      apply qAcross_back hp
      intro z hz
      have := sp.outCost_ge hz
      have := hroute i x g' p n jj hq
      omega
  | wait hl ho =>
    rw [sp.termCost_congr j (fun _ => rfl) (fun _ => rfl) rfl]; exact dropK_refl _ _
  | cross i x g' n hi hq hl =>
    refine sp.termCost_drop1 i j rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_) ?_
    · simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
      exact dropK_none _ _
    · simp only [acrossCost, State.setQ_q, and_self, ite_true, State.next_q]
      rw [sp.outCost_congr (S := S) rfl, hq]
      exact qAcross_cross

/-- Its clock's count too drops by at most one a move. -/
theorem clockLeast_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) :
    sp.clockLeast S S.turn ≤ sp.clockLeast S' S.turn + 1 := by
  cases hm with
  | tick r hR hr => simp [clockLeast, hR]; omega
  | qxE i hi he hR hq => split <;> simp_all [clockLeast] <;> omega
  | clock i hi hq hR hc he => simp [clockLeast, hR]; omega
  | pxQ i hi ho he => split <;> simp [clockLeast]
  | _ => simp [clockLeast]

/-- **Each move of the side to move lowers its count by at most one**, unless it stops a queen on
    an exit the other side's pawn guards (`termCost_step`, `clockLeast_step`). -/
theorem needs_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (ht : 2 ≤ sp.t)
    (hroute : ∀ i x g p n j, S.q i S.turn = .route x g p n j → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n j, S.q i S.turn.opp = .route x g p n j → x = .T → 1 ≤ S.f i)
    (hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g)
    {free : Nat → Bool} {m : Nat} (h : sp.NeedsGE S S.turn free (m + 1)) :
    sp.NeedsGE S' S.turn free m :=
  sp.needs_of_drop (sp.clockLeast_step hm) (sp.termCost_step hm ht hroute hxT hstop) h

theorem NeedsGE.mono {S : State} {s : Side} {free : Nat → Bool} {m m' : Nat}
    (h : sp.NeedsGE S s free m) (hm : m' ≤ m) : sp.NeedsGE S s free m' :=
  ⟨Nat.le_trans hm h.1, fun j hj c hc => Nat.le_trans hm (h.2 j hj c hc)⟩

/-- The count looks only at side `s`'s queens, the pawns, its altar and its clock. -/
theorem needs_congr {S S2 : State} {s : Side} {free : Nat → Bool} {m : Nat}
    (hq : ∀ v, S2.q v s = S.q v s) (hf : ∀ v, S2.f v = S.f v) (htl : S2.tl s = S.tl s)
    (hR : S2.R s = S.R s) (h : sp.NeedsGE S s free m) : sp.NeedsGE S2 s free m :=
  sp.needs_of_drop0 (by simp [clockLeast, hR])
    (fun j => by rw [sp.termCost_congr j hq hf htl]; exact drop0_refl _) h

/-- Taking a queen of side `s`'s never lowers a term's count. -/
theorem termCost_kill {S S2 : State} {s : Side} {free : Nat → Bool} (i : Nat)
    (hq : ∀ v, v ≠ i → S2.q v s = S.q v s) (hqi : S2.q i s = .dead)
    (hf : ∀ v, v ≠ i → S2.f v = S.f v) (htl : S2.tl s = S.tl s) (j : Nat) :
    Drop0 (sp.termCost S2 s free j) (sp.termCost S s free j) := by
  refine sp.termCost_drop0 i j (by rw [htl]; exact Nat.le_refl _) hq hf (fun g => ?_) ?_
  · have : sp.litCost S2 s free j (i, g) = none := by simp [litCost, hqi, qCost]
    rw [this]; exact drop0_none _
  · have : sp.acrossCost S2 s free i = none := by simp [acrossCost, hqi, qAcross]
    rw [this]; exact drop0_none _

/-- Taking a queen of side `s`'s never lowers its count. -/
theorem needs_kill {S S2 : State} {s : Side} {free : Nat → Bool} {m : Nat} (i : Nat)
    (hq : ∀ v, v ≠ i → S2.q v s = S.q v s) (hqi : S2.q i s = .dead)
    (hf : ∀ v, v ≠ i → S2.f v = S.f v) (htl : S2.tl s = S.tl s) (hR : S2.R s = S.R s)
    (h : sp.NeedsGE S s free m) : sp.NeedsGE S2 s free m :=
  sp.needs_of_drop0 (by simp [clockLeast, hR]) (fun j => sp.termCost_kill i hq hqi hf htl j) h

/-- **A lower bound on a term's count**: each literal costs `t` or more by its own queen and by
    any queen across, one more where `P` fails. -/
theorem termCost_ge {S : State} {s : Side} {free : Nat → Bool} {j : Nat} (P : Nat × Bool → Bool)
    (hl : ∀ l ∈ sp.termAt s j, ∀ a, sp.litCost S s free j l = some a →
      sp.t ≤ a ∧ (P l = false → sp.t + 1 ≤ a))
    (hw : ∀ l ∈ sp.termAt s j, ∀ i, ∀ a, sp.acrossCost S s free i = some a →
      sp.t ≤ a ∧ (P l = false → sp.t + 1 ≤ a)) :
    ∀ c, sp.termCost S s free j = some c →
      S.tl s + (sp.termAt s j).length * sp.t ≤ c ∧
        ((sp.termAt s j).all P = false → S.tl s + (sp.termAt s j).length * sp.t + 1 ≤ c) := by
  intro c hc
  simp only [termCost, fillOf, Option.map_eq_some_iff] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  have h := fill_ge sp.t P (sp.termAt s j) [] b hl (fun l hl' i _ => hw l hl' i) hb
  exact ⟨by have := h.1; omega, fun hf => by have := h.2 hf; omega⟩

/-- **A complete term costs only what is left of the altar**: its literals whose queens arrived
    each by her, the rest by queens across. -/
theorem complete_cost {S : State} {s : Side} {free : Nat → Bool}
    (hnd : ∀ j, ((sp.termAt s j).map Prod.fst).Nodup) (hc : sp.complete S s = true) :
    ∃ j, j < (sp.terms s).length ∧ sp.termCost S s free j = some (S.tl s) := by
  have key : ∀ j, j < (sp.terms s).length → (sp.missing S s j).length ≤ sp.acrossCount S s →
      ∃ j, j < (sp.terms s).length ∧ sp.termCost S s free j = some (S.tl s) := by
    intro j hj hm
    refine ⟨j, hj, ?_⟩
    have h0 : sp.fillOf S s free j = some 0 := by
      refine fill_zero (fun l => arrivedAt (S.q l.1 s) j l.2) (sp.termAt s j) []
        (sp.ctrls.filter fun i => S.q i s == .across) (hnd j)
        (List.Nodup.sublist List.filter_sublist List.nodup_range)
        (fun i hi => ?_) (fun l hl hP => ?_) hm
      · simp only [ctrls, List.mem_filter, List.mem_range, beq_iff_eq] at hi
        exact ⟨by simp [ctrls, hi.1], by simp [acrossCost, hi.2, qAcross], List.not_mem_nil⟩
      · obtain ⟨v, g⟩ := l
        simp only at hP ⊢
        unfold arrivedAt at hP
        split at hP
        · next x g' p n jj hq =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hP
          obtain ⟨⟨hpn, hjj⟩, hg⟩ := hP
          refine ⟨by simp [litCost, hq, qCost, hpn, hg, hjj], List.not_mem_nil, ?_⟩
          simp [ctrls, List.mem_filter, hq]
        · cases hP
    simp [termCost, h0]
  unfold complete at hc
  simp only [Bool.or_eq_true, List.any_eq_true, termIdx, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨j, hj, hall⟩ | ⟨-, j, hj, hm⟩
  · refine key j hj ?_
    have : sp.missing S s j = [] := by
      unfold missing
      rw [List.filter_eq_nil_iff]
      intro l hl
      have := hall l hl
      obtain ⟨v, g⟩ := l
      simpa using this
    rw [this]; exact Nat.zero_le _
  · exact key j hj hm

/-- A move of a side that needs two moves or more does not mate, and leaves it its altar. -/
theorem mv_not_mated {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    (hnd : ∀ j, ((sp.termAt S.turn j).map Prod.fst).Nodup) {free : Nat → Bool}
    (h : sp.NeedsGE S S.turn free 2) (htl : 0 < S.tl S.turn) :
    mated S' = false ∧ 0 < S'.tl S.turn := by
  have hR0 : ∀ r, S.R S.turn = some r → 2 ≤ r := fun r hr => by
    have := h.1; simp [clockLeast, hr] at this; omega
  have hturn : S'.turn.opp = S.turn := by rw [sp.mv_turn hm]; simp
  have hRS : S'.R S.turn ≠ some 0 ∧ 0 < S'.tl S.turn := by
    cases hm with
    | tick r hR hr => have := hR0 r hR; simp; omega
    | altar htl' hc =>
      obtain ⟨j, hj, hcost⟩ := sp.complete_cost (free := free) hnd hc
      have := h.2 j hj _ hcost
      refine ⟨?_, by simp; omega⟩
      intro h'; simp at h'; have := hR0 0 h'; omega
    | qxE i hi he hR hq =>
      split
      · have := h.1; simp [clockLeast, *] at this; simp; omega
      · refine ⟨?_, by simpa using htl⟩
        simp [Side.ne_opp]; intro h'; have := hR0 0 h'; omega
    | clock i hi hq hR =>
      have := h.1; simp [clockLeast, hR] at this; simp; omega
    | pxQ i =>
      split <;> refine ⟨?_, by simpa using htl⟩ <;> (simp; intro h'; have := hR0 0 h'; omega)
    | _ => refine ⟨?_, by simpa using htl⟩; simp; intro h'; have := hR0 0 h'; omega
  refine ⟨?_, hRS.2⟩
  simp only [mated, hturn, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨hRS.1, by have := hRS.2; omega⟩

end Spec

end LatticeChess.Race

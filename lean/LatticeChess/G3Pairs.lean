import LatticeChess.G3

/-!
# Setting a variable both ways can be ruled out

In `encode`'s games, `a_i` and `b_i` stand for "x_i was set true" and "x_i was set false", and
`c_i`, `d_i` for the same with `y_i`. W-LOSE holds the two-literal term `a_i ∧ b_i` (White set
x_i both ways), and B-LOSE the term `c_i ∧ d_i`. Those are the only terms with fewer than three
literals, apart from clause terms of one-literal clauses.

In the chess construction a player's choice for x_i could be one piece with two moves, so that
setting x_i the second way is impossible rather than losing. This file plays the set-only game
with those moves taken away (`wWinsP`, `wLosesP`) on `encode` with the pair terms dropped
(`encodeP`), and proves it has exactly the value of the set-only game (`wWinsP_eq`,
`wLosesP_eq`), hence the QBF's value (`encodeP_correct`). Every term of `encodeP` has at least
three literals once every clause has two (`encodeP_terms_long`): an altar that takes three queens
or more can then stand for any term (docs/PSPACE-PLAN.md, "Altars").
-/

namespace LatticeChess.G3

/-! ## The paired game -/

/-- The move `v` would set the partner of a variable already set at `α`. -/
def pairClash (n : Nat) (α : Nat → Bool) (v : Nat) : Bool :=
  (List.range n).any fun i =>
    (v == va i && α (vb i)) || (v == vb i && α (va i)) ||
      (v == vc i && α (vd i)) || (v == vd i && α (vc i))

/-- `wWinsS` without the moves that set a variable's partner. -/
def wWinsP (G : Game) (n : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, α => G.wVars.any fun v =>
      !pairClash n α v && !α v && !holds G.wLose (flip α v) &&
        G.bVars.all fun u =>
          pairClash n (flip α v) u || flip α v u || holds G.bLose (flip (flip α v) u) ||
            wWinsP G n k (flip (flip α v) u)

/-- `wLosesS` without the moves that set a variable's partner. -/
def wLosesP (G : Game) (n : Nat) : Nat → (Nat → Bool) → Bool
  | 0, α => G.wVars.all fun v => pairClash n α v || α v || holds G.wLose (flip α v)
  | k + 1, α => G.wVars.all fun v =>
      pairClash n α v || α v || holds G.wLose (flip α v) ||
        G.bVars.any fun u =>
          !pairClash n (flip α v) u && !flip α v u && !holds G.bLose (flip (flip α v) u) &&
            wLosesP G n k (flip (flip α v) u)

/-- `wFixed` without the terms `a_i ∧ b_i`. -/
def wFixedP (n : Nat) : DNF :=
  (List.range n).flatMap (fun i =>
      [[(vc i, true), (va i, false), (vb i, false)],
       [(vd i, true), (va i, false), (vb i, false)]]) ++
    (List.range (n - 1)).flatMap (fun i =>
      [[(va (i + 1), true), (va i, false), (vb i, false)],
       [(vb (i + 1), true), (va i, false), (vb i, false)]]) ++
    [[(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)]]

/-- `bFixed` without the terms `c_i ∧ d_i`. -/
def bFixedP (n : Nat) : DNF :=
  (List.range (n - 1)).flatMap (fun i =>
      [[(vc (i + 1), true), (vc i, false), (vd i, false)],
       [(vd (i + 1), true), (vc i, false), (vd i, false)],
       [(va (i + 1), true), (vc i, false), (vd i, false)],
       [(vb (i + 1), true), (vc i, false), (vd i, false)]]) ++
    [[(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)]]

/-- `encode` without the pair terms. -/
def encodeP (n : Nat) (φ : CNF) : Game where
  wVars := (encode n φ).wVars
  bVars := (encode n φ).bVars
  wLose := wFixedP n ++ φ.map (clauseTerm n)
  bLose := bFixedP n

/-- No variable is set both ways. -/
def NoPair (n : Nat) (α : Nat → Bool) : Prop :=
  ∀ i < n, (α (va i) && α (vb i)) = false ∧ (α (vc i) && α (vd i)) = false

/-! ## The pair terms split off -/

theorem any_or {β : Type} (l : List β) (a b : β → Bool) :
    (l.any fun x => a x || b x) = (l.any a || l.any b) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, ih]
    cases a x <;> cases b x <;> simp

variable {n : Nat} {φ : CNF}

theorem holds_append (f g : DNF) (α : Nat → Bool) : holds (f ++ g) α = (holds f α || holds g α) := by
  simp [holds, List.any_append]

/-- W-LOSE is W-LOSE without the pair terms, or some pair `a_i ∧ b_i`. -/
theorem holds_wLose_split (α : Nat → Bool) :
    holds (encode n φ).wLose α =
      (holds (encodeP n φ).wLose α || (List.range n).any fun i => α (va i) && α (vb i)) := by
  simp only [encode, encodeP, wFixed, wFixedP, holds_append]
  simp only [holds, List.any_flatMap, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
    beq_true, Bool.and_true, Bool.or_false]
  rw [any_or (List.range n) (fun i => α (va i) && α (vb i))]
  cases (List.range n).any (fun i => α (va i) && α (vb i)) <;>
    cases (List.range n).any (fun i =>
      (α (vc i) && (α (va i) == false) && (α (vb i) == false)) ||
        (α (vd i) && (α (va i) == false) && (α (vb i) == false))) <;> simp

/-- B-LOSE is B-LOSE without the pair terms, or some pair `c_i ∧ d_i`. -/
theorem holds_bLose_split (α : Nat → Bool) :
    holds (encode n φ).bLose α =
      (holds (encodeP n φ).bLose α || (List.range n).any fun i => α (vc i) && α (vd i)) := by
  simp only [encode, encodeP, bFixed, bFixedP, holds_append]
  simp only [holds, List.any_map, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
    beq_true, Bool.and_true, Bool.or_false, Function.comp_def]
  cases (List.range n).any (fun i => α (vc i) && α (vd i)) <;> simp [Bool.or_comm]

theorem pairs_false {α : Nat → Bool} (h : NoPair n α) :
    ((List.range n).any fun i => α (va i) && α (vb i)) = false ∧
      ((List.range n).any fun i => α (vc i) && α (vd i)) = false := by
  constructor
  · cases hb : (List.range n).any fun i => α (va i) && α (vb i)
    · rfl
    · obtain ⟨i, hi, hab⟩ := List.any_eq_true.mp hb
      rw [(h i (List.mem_range.mp hi)).1] at hab
      cases hab
  · cases hb : (List.range n).any fun i => α (vc i) && α (vd i)
    · rfl
    · obtain ⟨i, hi, hcd⟩ := List.any_eq_true.mp hb
      rw [(h i (List.mem_range.mp hi)).2] at hcd
      cases hcd

theorem holds_wLose_eq {α : Nat → Bool} (h : NoPair n α) :
    holds (encode n φ).wLose α = holds (encodeP n φ).wLose α := by
  rw [holds_wLose_split, (pairs_false h).1, Bool.or_false]

theorem holds_bLose_eq {α : Nat → Bool} (h : NoPair n α) :
    holds (encode n φ).bLose α = holds (encodeP n φ).bLose α := by
  rw [holds_bLose_split, (pairs_false h).2, Bool.or_false]

/-! ## Moves that clash, and moves that do not -/

/-- A move that does not clash keeps every pair unset both ways. -/
theorem noPair_flip {α : Nat → Bool} {v : Nat} (h : NoPair n α) (hv : α v = false)
    (hc : pairClash n α v = false) : NoPair n (flip α v) := by
  intro i hi
  have hci : ((v == va i && α (vb i)) || (v == vb i && α (va i)) ||
      (v == vc i && α (vd i)) || (v == vd i && α (vc i))) = false := by
    cases hb : ((v == va i && α (vb i)) || (v == vb i && α (va i)) ||
        (v == vc i && α (vd i)) || (v == vd i && α (vc i)))
    · rfl
    · have : pairClash n α v = true := List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hb⟩
      rw [hc] at this
      cases this
  obtain ⟨hab, hcd⟩ := h i hi
  simp only [flip_apply]
  constructor
  · by_cases ha : va i = v
    · subst ha
      have : α (vb i) = false := by simpa using hci
      simp [this]
    · by_cases hb : vb i = v
      · subst hb
        have : α (va i) = false := by simpa using hci
        simp [this]
      · simpa [ha, hb] using hab
  · by_cases hc' : vc i = v
    · subst hc'
      have : α (vd i) = false := by simpa using hci
      simp [this]
    · by_cases hd : vd i = v
      · subst hd
        have : α (vc i) = false := by simpa using hci
        simp [this]
      · simpa [hc', hd] using hcd

/-- White's variables are `a_i`, `b_i` and the end marker. -/
theorem wVar_cases {v : Nat} (hv : v ∈ (encode n φ).wVars) :
    (∃ i < n, v = va i ∨ v = vb i) ∨ v = 4 * n := by
  simp only [encode, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false] at hv
  rcases hv with ⟨i, hi, h⟩ | h
  · exact Or.inl ⟨i, hi, h⟩
  · exact Or.inr h

/-- Black's variables are `c_i` and `d_i`. -/
theorem bVar_cases {u : Nat} (hu : u ∈ (encode n φ).bVars) : ∃ i < n, u = vc i ∨ u = vd i := by
  simp only [encode, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff,
    or_false] at hu
  exact hu

/-- A White move that clashes sets some `a_i` and `b_i` both: W-LOSE holds. -/
theorem wLose_of_clash {α : Nat → Bool} {v : Nat} (hv : v ∈ (encode n φ).wVars) (hav : α v = false)
    (hc : pairClash n α v = true) : holds (encode n φ).wLose (flip α v) = true := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp hc
  have hi' := List.mem_range.mp hi
  rw [holds_wLose_split]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  refine ⟨i, hi, ?_⟩
  rcases wVar_cases hv with ⟨k, hk, hvk | hvk⟩ | hvz
  · subst hvk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, va_inj, va_vb, va_vc, va_vd,
      false_and, or_false] at hb
    obtain ⟨rfl, hb'⟩ := hb
    simp [flip_apply, hb', hav]
  · subst hvk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, vb_inj, vb_va, vb_vc, vb_vd,
      false_and, or_false, false_or] at hb
    obtain ⟨rfl, hb'⟩ := hb
    simp [flip_apply, hb', hav]
  · subst hvz
    have h1 := z_ne_va (n := n) hi'
    have h2 := z_ne_vb (n := n) hi'
    have h3 := z_ne_vc (n := n) hi'
    have h4 := z_ne_vd (n := n) hi'
    simp [h1, h2, h3, h4] at hb

/-- A Black move that clashes sets some `c_i` and `d_i` both: B-LOSE holds. -/
theorem bLose_of_clash {β : Nat → Bool} {u : Nat} (hu : u ∈ (encode n φ).bVars) (hbu : β u = false)
    (hc : pairClash n β u = true) : holds (encode n φ).bLose (flip β u) = true := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp hc
  rw [holds_bLose_split]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  refine ⟨i, hi, ?_⟩
  obtain ⟨k, _, huk | huk⟩ := bVar_cases hu
  · subst huk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, vc_inj, vc_va, vc_vb, vc_vd,
      false_and, or_false, false_or] at hb
    obtain ⟨rfl, hb'⟩ := hb
    simp [flip_apply, hb', hbu]
  · subst huk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, vd_inj, vd_va, vd_vb, vd_vc,
      false_and, or_false, false_or] at hb
    obtain ⟨rfl, hb'⟩ := hb
    simp [flip_apply, hb', hbu]

/-! ## The two games agree -/

theorem any_congr' {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem all_congr' {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **The paired game is the set-only game**, from every position where no variable is set both
    ways. -/
theorem wWinsP_eq : ∀ (k : Nat) (α : Nat → Bool), NoPair n α →
    wWinsP (encodeP n φ) n k α = wWinsS (encode n φ) k α
  | 0, _, _ => rfl
  | k + 1, α, h => by
    simp only [wWinsP, wWinsS]
    apply any_congr'
    intro v hv
    cases hav : α v
    · cases hcl : pairClash n α v
      · have h' := noPair_flip h hav hcl
        rw [holds_wLose_eq h']
        simp only [Bool.not_false, Bool.true_and]
        congr 1
        apply all_congr'
        intro u hu
        cases hbu : flip α v u
        · cases hcu : pairClash n (flip α v) u
          · rw [holds_bLose_eq (noPair_flip h' hbu hcu), wWinsP_eq k _ (noPair_flip h' hbu hcu)]
            rfl
          · rw [bLose_of_clash hu hbu hcu]
            simp
        · simp
      · rw [wLose_of_clash hv hav hcl]
        simp
    · simp

/-- **The paired game is the set-only game**, for losing too. -/
theorem wLosesP_eq : ∀ (k : Nat) (α : Nat → Bool), NoPair n α →
    wLosesP (encodeP n φ) n k α = wLosesS (encode n φ) k α
  | 0, α, h => by
    simp only [wLosesP, wLosesS]
    apply all_congr'
    intro v hv
    cases hav : α v
    · cases hcl : pairClash n α v
      · rw [holds_wLose_eq (noPair_flip h hav hcl)]
        rfl
      · rw [wLose_of_clash hv hav hcl]
        simp
    · simp
  | k + 1, α, h => by
    simp only [wLosesP, wLosesS]
    apply all_congr'
    intro v hv
    cases hav : α v
    · cases hcl : pairClash n α v
      · have h' := noPair_flip h hav hcl
        rw [holds_wLose_eq h']
        simp only [Bool.false_or]
        congr 1
        apply any_congr'
        intro u hu
        cases hbu : flip α v u
        · cases hcu : pairClash n (flip α v) u
          · rw [holds_bLose_eq (noPair_flip h' hbu hcu), wLosesP_eq k _ (noPair_flip h' hbu hcu)]
            rfl
          · rw [bLose_of_clash hu hbu hcu]
            simp
        · simp
      · rw [wLose_of_clash hv hav hcl]
        simp
    · simp

theorem noPair_init : NoPair n (fun _ => false) := fun _ _ => ⟨rfl, rfl⟩

/-- **The paired game is the QBF**: with the moves that set a variable both ways taken away and
    the pair terms dropped, `encode`'s games keep exactly the QBF's value. -/
theorem encodeP_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWinsP (encodeP n φ) n (n + 1) (fun _ => false) = qbf φ n := by
  rw [wWinsP_eq (n + 1) _ noPair_init]
  exact encodeS_correct hn hwf

/-- False QBF: Black forces White's loss in the paired game within `n + 1` White turns. -/
theorem encodeP_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLosesP (encodeP n φ) n n (fun _ => false) = true := by
  rw [wLosesP_eq n _ noPair_init]
  exact encodeS_loses hn hwf h

/-- Every term of `encodeP` has at least three literals, once every clause has two. -/
theorem encodeP_terms_long (hcl : ∀ cl ∈ φ, 2 ≤ cl.length) :
    ∀ t ∈ (encodeP n φ).wLose ++ (encodeP n φ).bLose, 3 ≤ t.length := by
  intro t ht
  simp only [encodeP, wFixedP, bFixedP, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at ht
  rcases ht with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | rfl) | ⟨cl, hcl', rfl⟩) |
      ⟨_, _, rfl | rfl | rfl | rfl⟩ | rfl)
  all_goals simp [clauseTerm]
  have := hcl cl hcl'
  omega

end LatticeChess.G3

import LatticeChess.G3Neg

/-!
# At most one literal of Black's variables a clause

`G3Neg.lean` brings every term down to two set variables once each clause has at most one
literal of Black's (universal) variables. A standard rewrite gives every QBF that form. Each
universal `y_i` gets an existential copy chosen right after it, two clauses force the copy to
equal `y_i`, and the copy replaces `y_i` everywhere else. A dummy universal after each copy keeps
the quantifiers alternating. With `x_{2i}` for `x_i`, `y_{2i}` for `y_i`, `x_{2i+1}` for the copy
and `y_{2i+1}` for the dummy, the rewritten formula `copyCNF n φ` has `2n` rounds and the same
value (`qbf_copy`). Its clauses from φ have no literal of Black's variables, and each copy clause
has one (`copyCNF_oneY`).

So every QBF has a G₃ encoding whose value is the QBF's, in the set-only game too, and whose
every term needs at most two set variables (`encodeCopy_correct`, `encodeCopy_loses`,
`encodeCopy_set_le_two`). docs/PSPACE-PLAN.md, "Blocking", says why the chess construction needs
that.
-/

namespace LatticeChess.G3

/-- `x_i` becomes `x_{2i}`, and `y_i` its copy `x_{2i+1}`. -/
def QLit.copy (l : QLit) : QLit :=
  if l.isY then ⟨false, 2 * l.idx + 1, l.pos⟩ else ⟨false, 2 * l.idx, l.pos⟩

/-- The clauses `x_{2i+1} ∨ ¬y_{2i}` and `¬x_{2i+1} ∨ y_{2i}`: the copy equals `y_{2i}`. -/
def copyPair (i : Nat) : CNF :=
  [[⟨false, 2 * i + 1, true⟩, ⟨true, 2 * i, false⟩],
   [⟨false, 2 * i + 1, false⟩, ⟨true, 2 * i, true⟩]]

/-- φ with each `y_i` replaced by its copy, and the copy clauses. -/
def copyCNF (n : Nat) (φ : CNF) : CNF :=
  φ.map (·.map QLit.copy) ++ (List.range n).flatMap copyPair

section Copy

variable {n : Nat} {φ : CNF}

/-- Below round `j` the new assignment carries the old one, and every copy its variable's
    value. -/
def CopyRel (j : Nat) (xs ys xs' ys' : Nat → Bool) : Prop :=
  ∀ i < j, xs' (2 * i) = xs i ∧ ys' (2 * i) = ys i ∧ xs' (2 * i + 1) = ys i

theorem copy_val {j : Nat} {xs ys xs' ys' : Nat → Bool} (h : CopyRel j xs ys xs' ys') {l : QLit}
    (hl : l.idx < j) : l.copy.val xs' ys' = l.val xs ys := by
  obtain ⟨y, i, p⟩ := l
  obtain ⟨h1, _, h3⟩ := h i hl
  cases y <;> simp [QLit.copy, QLit.val, h1, h3]

theorem copyPair_val {j : Nat} {xs ys xs' ys' : Nat → Bool} (h : CopyRel j xs ys xs' ys')
    {i : Nat} (hi : i < j) : CNF.val (copyPair i) xs' ys' = true := by
  obtain ⟨_, h2, h3⟩ := h i hi
  simp only [CNF.val, copyPair, QLit.val, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.and_true, h2, h3]
  cases ys i <;> rfl

/-- At the end, the rewritten formula is φ. -/
theorem copyCNF_val (hwf : WF φ n) {xs ys xs' ys' : Nat → Bool} (h : CopyRel n xs ys xs' ys') :
    (copyCNF n φ).val xs' ys' = φ.val xs ys := by
  have hp : ((List.range n).flatMap copyPair).all (fun cl => cl.any (QLit.val xs' ys')) = true := by
    rw [List.all_flatMap]
    exact List.all_eq_true.mpr fun i hi => copyPair_val h (List.mem_range.mp hi)
  simp only [copyCNF, CNF.val, List.all_append, hp, Bool.and_true, List.all_map,
    Function.comp_def, List.any_map]
  exact all_congr' fun cl hcl => any_congr' fun l hl => copy_val h (hwf cl hcl l hl)

/-- A clause that is false and names only variables already chosen keeps the formula false. -/
theorem qval_false {ψ : CNF} {cl : List QLit} (hcl : cl ∈ ψ) :
    ∀ (m j : Nat) (xs ys : Nat → Bool), (∀ l ∈ cl, l.idx < j) →
      cl.any (QLit.val xs ys) = false → qval ψ m j xs ys = false
  | 0, j, xs, ys, _, hf => by
    simp only [qval, CNF.val]
    cases h : ψ.all fun c => c.any (QLit.val xs ys)
    · rfl
    · have := List.all_eq_true.mp h cl hcl
      rw [hf] at this
      cases this
  | m + 1, j, xs, ys, hlow, hf => by
    have key : ∀ x y, qval ψ m (j + 1) (upd xs j x) (upd ys j y) = false := by
      intro x y
      apply qval_false hcl m (j + 1)
      · intro l hl
        have := hlow l hl
        omega
      · rw [← hf]
        apply any_congr'
        intro l hl
        have := hlow l hl
        simp [QLit.val, upd, Nat.ne_of_lt this]
    simp [qval, key]

theorem copyPair_mem {i : Nat} (hi : i < n) {cl : List QLit} (hcl : cl ∈ copyPair i) :
    cl ∈ copyCNF n φ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hcl⟩)

/-- **The rewritten formula has φ's value**, round for round: two rounds of it (y_j's copy and
    the dummy after it) are one round of φ. -/
theorem qval_copy (hwf : WF φ n) : ∀ (m j : Nat) (xs ys xs' ys' : Nat → Bool), j + m = n →
    CopyRel j xs ys xs' ys' → qval (copyCNF n φ) (2 * m) (2 * j) xs' ys' = qval φ m j xs ys
  | 0, j, xs, ys, xs', ys', hj, h => by
    simp only [qval]
    rw [show j = n by omega] at h
    exact copyCNF_val hwf h
  | m + 1, j, xs, ys, xs', ys', hj, h => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [qval]
    apply any_congr'
    intro x _
    apply all_congr'
    intro y _
    -- the copy chosen right: two rounds later the relation holds one round on
    have hgood : ∀ d, qval (copyCNF n φ) (2 * m) (2 * j + 1 + 1)
        (upd (upd xs' (2 * j) x) (2 * j + 1) y) (upd (upd ys' (2 * j) y) (2 * j + 1) d) =
          qval φ m (j + 1) (upd xs j x) (upd ys j y) := by
      intro d
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      apply qval_copy hwf m (j + 1) _ _ _ _ (by omega)
      intro i hi
      by_cases hij : i = j
      · subst hij
        simp [upd]
      · obtain ⟨h1, h2, h3⟩ := h i (by omega)
        simp [upd, hij, h1, h2, h3, show 2 * i ≠ 2 * j by omega, show 2 * i ≠ 2 * j + 1 by omega,
          show 2 * i + 1 ≠ 2 * j by omega]
    -- the copy chosen wrong: one of y_j's copy clauses is false for good
    have hbad : ∀ d, qval (copyCNF n φ) (2 * m) (2 * j + 1 + 1)
        (upd (upd xs' (2 * j) x) (2 * j + 1) (!y)) (upd (upd ys' (2 * j) y) (2 * j + 1) d) =
          false := by
      intro d
      cases y
      · apply qval_false (copyPair_mem (i := j) (by omega) (cl := [⟨false, 2 * j + 1, false⟩,
          ⟨true, 2 * j, true⟩]) (by simp [copyPair]))
        · intro l hl
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl <;> simp <;> omega
        · simp [QLit.val, upd]
      · apply qval_false (copyPair_mem (i := j) (by omega) (cl := [⟨false, 2 * j + 1, true⟩,
          ⟨true, 2 * j, false⟩]) (by simp [copyPair]))
        · intro l hl
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl <;> simp <;> omega
        · simp [QLit.val, upd]
    cases y
    · have hb := hbad
      simp only [Bool.not_false] at hb
      simp only [List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false,
        Bool.and_true, hb, hgood, Bool.false_or, Bool.and_self]
    · have hb := hbad
      simp only [Bool.not_true] at hb
      simp only [List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false,
        Bool.and_true, hb, hgood, Bool.and_self]

/-- **The copy rewrite keeps the QBF's value.** -/
theorem qbf_copy (hwf : WF φ n) : qbf (copyCNF n φ) (2 * n) = qbf φ n := by
  unfold qbf
  have := qval_copy hwf n 0 (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
    (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i))
  simpa using this

theorem copyCNF_wf (hwf : WF φ n) : WF (copyCNF n φ) (2 * n) := by
  intro cl hcl l hl
  simp only [copyCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with ⟨c, hc, rfl⟩ | ⟨i, hi, hci⟩
  · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    have := hwf c hc l0 hl0
    unfold QLit.copy
    split <;> simp <;> omega
  · simp only [copyPair, List.mem_cons, List.mem_nil_iff, or_false] at hci
    rcases hci with rfl | rfl <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
      rcases hl with rfl | rfl <;> simp <;> omega

/-- **Each clause of the rewritten formula has at most one literal of Black's variables.** -/
theorem copyCNF_oneY : ∀ cl ∈ copyCNF n φ, (cl.filter (·.isY)).length ≤ 1 := by
  intro cl hcl
  simp only [copyCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with ⟨c, _, rfl⟩ | ⟨i, _, hci⟩
  · have : (c.map QLit.copy).filter (·.isY) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl
      obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hl
      unfold QLit.copy
      split <;> simp
    simp [this]
  · simp only [copyPair, List.mem_cons, List.mem_nil_iff, or_false] at hci
    rcases hci with rfl | rfl <;> simp

/-- The copy clauses have two literals, so every clause keeps two if φ's have. -/
theorem copyCNF_len (hcl : ∀ cl ∈ φ, 2 ≤ cl.length) : ∀ cl ∈ copyCNF n φ, 2 ≤ cl.length := by
  intro cl hc
  simp only [copyCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨c, hc, rfl⟩ | ⟨i, _, hci⟩
  · simpa using hcl c hc
  · simp only [copyPair, List.mem_cons, List.mem_nil_iff, or_false] at hci
    rcases hci with rfl | rfl <;> simp

/-! ## Every QBF, with two set variables a term -/

/-- **The set-only game of the rewritten formula, with White's falsifiers negative, is the
    QBF.** -/
theorem encodeCopy_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWinsS (encodeN (2 * n) (copyCNF n φ)) (2 * n + 1) (fun _ => false) = qbf φ n := by
  rw [encodeNS_correct (by omega) (copyCNF_wf hwf), qbf_copy hwf]

/-- False QBF: Black forces White's loss within `2n + 1` White turns. -/
theorem encodeCopy_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLosesS (encodeN (2 * n) (copyCNF n φ)) (2 * n) (fun _ => false) = true :=
  encodeNS_loses (by omega) (copyCNF_wf hwf) (by rw [qbf_copy hwf]; exact h)

/-- **Every term needs at most two set variables.** -/
theorem encodeCopy_set_le_two :
    ∀ t ∈ (encodeN (2 * n) (copyCNF n φ)).wLose ++ (encodeN (2 * n) (copyCNF n φ)).bLose,
      setCount t ≤ 2 :=
  encodeN_set_le_two copyCNF_oneY

end Copy

end LatticeChess.G3

import LatticeChess.G3Pairs

/-!
# Clause terms that need at most two set variables

In the chess construction each literal of a term is a queen that leaves its variable's
controller, by one exit if the variable is set and by another if it is unset. A set variable's
two queens share a diagonal, so a defender whose queen stands on its exit first shuts the
attacker's queen in with one move (docs/PSPACE-PLAN.md, "Blocking"). The races come out right
only if no term needs more than two set variables.

`encode`'s clause terms name every literal's falsifier as a set variable: the literal `x_i` is
false when `b_i` is set. Once White has ended (`4n` set) without a fixed W-LOSE term holding,
every `x_i` is decided exactly one way (`decided`), so "`b_i` set" and "`a_i` unset" say the same
thing. `encodeN` names White's falsifiers negatively (`QLit.falsifierN`). Its W-LOSE is the same
function as `encode`'s (`holds_wLoseN`), so all four games (`wWins`, `wLoses` and their set-only
versions) have exactly `encode`'s values (`encodeN_correct`, `encodeNS_correct`,
`encodeN_loses`, `encodeNS_loses`). Each of its terms needs at most two set variables once every
clause has at most one literal of Black's variables (`encodeN_set_le_two`).
-/

namespace LatticeChess.G3

/-- The literal's falsifier with White's variables named negatively: `x_i` is false when `a_i`
    is unset, `¬x_i` when `b_i` is unset. Black's literals keep `QLit.falsifier`'s. -/
def QLit.falsifierN (l : QLit) : Nat × Bool :=
  if l.isY then ((if l.pos then vd l.idx else vc l.idx), true)
  else ((if l.pos then va l.idx else vb l.idx), false)

/-- White loses if it ends while the clause `cl` is false, with White's falsifiers negative. -/
def clauseTermN (n : Nat) (cl : List QLit) : List (Nat × Bool) :=
  (4 * n, true) :: cl.map QLit.falsifierN

/-- `encode` with `clauseTermN` for its clause terms. -/
def encodeN (n : Nat) (φ : CNF) : Game where
  wVars := (encode n φ).wVars
  bVars := (encode n φ).bVars
  wLose := wFixed n ++ φ.map (clauseTermN n)
  bLose := (encode n φ).bLose

/-! ## Games that agree on W-LOSE -/

section Congr

variable {G H : Game}

/-- Games with the same players' variables and B-LOSE, and W-LOSE the same function, have the
    same values. -/
theorem wWins_congr (hv : G.wVars = H.wVars) (hb : G.bVars = H.bVars) (hbl : G.bLose = H.bLose)
    (hw : ∀ α, holds G.wLose α = holds H.wLose α) : ∀ k α, wWins G k α = wWins H k α
  | 0, _ => rfl
  | k + 1, α => by simp only [wWins, hv, hb, hbl, hw, wWins_congr hv hb hbl hw k]

theorem wLoses_congr (hv : G.wVars = H.wVars) (hb : G.bVars = H.bVars) (hbl : G.bLose = H.bLose)
    (hw : ∀ α, holds G.wLose α = holds H.wLose α) : ∀ k α, wLoses G k α = wLoses H k α
  | 0, α => by simp only [wLoses, hv, hw]
  | k + 1, α => by simp only [wLoses, hv, hb, hbl, hw, wLoses_congr hv hb hbl hw k]

theorem wWinsS_congr (hv : G.wVars = H.wVars) (hb : G.bVars = H.bVars) (hbl : G.bLose = H.bLose)
    (hw : ∀ α, holds G.wLose α = holds H.wLose α) : ∀ k α, wWinsS G k α = wWinsS H k α
  | 0, _ => rfl
  | k + 1, α => by simp only [wWinsS, hv, hb, hbl, hw, wWinsS_congr hv hb hbl hw k]

theorem wLosesS_congr (hv : G.wVars = H.wVars) (hb : G.bVars = H.bVars) (hbl : G.bLose = H.bLose)
    (hw : ∀ α, holds G.wLose α = holds H.wLose α) : ∀ k α, wLosesS G k α = wLosesS H k α
  | 0, α => by simp only [wLosesS, hv, hw]
  | k + 1, α => by simp only [wLosesS, hv, hb, hbl, hw, wLosesS_congr hv hb hbl hw k]

end Congr

/-! ## W-LOSE is the same function -/

section Neg

variable {n : Nat} {φ : CNF} {α : Nat → Bool}

theorem fixed_false {t : List (Nat × Bool)} (hw : holds (wFixed n) α = false) (ht : t ∈ wFixed n) :
    (t.all fun l => α l.1 == l.2) = false := by
  cases h : t.all fun l => α l.1 == l.2
  · rfl
  · rw [holds_of_mem ht h] at hw
    cases hw

theorem fixed_pair {i : Nat} (hi : i < n) : [(va i, true), (vb i, true)] ∈ wFixed n :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

theorem fixed_next_a {i : Nat} (hi : i + 1 < n) :
    [(va (i + 1), true), (va i, false), (vb i, false)] ∈ wFixed n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem fixed_next_b {i : Nat} (hi : i + 1 < n) :
    [(vb (i + 1), true), (va i, false), (vb i, false)] ∈ wFixed n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem fixed_end : [(4 * n, true), (va (n - 1), false), (vb (n - 1), false)] ∈ wFixed n :=
  List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- With White ended and no fixed W-LOSE term true, every `x_i` is decided some way: the end
    term decides `x_{n-1}`, and the terms "`x_{i+1}` before `x_i`" carry it down. -/
theorem decided_some (hz : α (4 * n) = true) (hw : holds (wFixed n) α = false) :
    ∀ k i, i + k + 1 = n → (α (va i) || α (vb i)) = true := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have h := fixed_false hw (fixed_end (n := n))
    rw [show n - 1 = i by omega] at h
    simp only [List.all_cons, List.all_nil, Bool.and_true, hz] at h
    cases h1 : α (va i) <;> cases h2 : α (vb i) <;> simp_all
  | succ k ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have ha := fixed_false hw (fixed_next_a (i := i) (n := n) (by omega))
    have hb := fixed_false hw (fixed_next_b (i := i) (n := n) (by omega))
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ha hb
    clear ih hw
    cases h3 : α (va (i + 1)) <;> cases h4 : α (vb (i + 1)) <;> cases h5 : α (va i) <;>
      cases h6 : α (vb i) <;> simp_all

/-- With White ended and no fixed W-LOSE term true, every `x_i` is decided exactly one way. -/
theorem decided (hz : α (4 * n) = true) (hw : holds (wFixed n) α = false) {i : Nat} (hi : i < n) :
    α (vb i) = !α (va i) := by
  have h1 := decided_some hz hw (n - 1 - i) i (by omega)
  have h2 := fixed_false hw (fixed_pair hi)
  simp only [List.all_cons, List.all_nil, Bool.and_true] at h2
  clear hw
  cases h3 : α (va i) <;> cases h4 : α (vb i) <;> simp_all

/-- Where every `x_i` is decided one way, the two falsifiers agree. -/
theorem falsifierN_eq (hd : ∀ i, i < n → α (vb i) = !α (va i)) {l : QLit} (hl : l.idx < n) :
    (α l.falsifierN.1 == l.falsifierN.2) = (α l.falsifier.1 == l.falsifier.2) := by
  obtain ⟨y, i, p⟩ := l
  have h := hd i hl
  cases y <;> cases p <;> simp [QLit.falsifierN, QLit.falsifier, h] <;> cases α (va i) <;> rfl

/-- **W-LOSE is the same function** with White's falsifiers named negatively. -/
theorem holds_wLoseN (hwf : WF φ n) (α : Nat → Bool) :
    holds (encodeN n φ).wLose α = holds (encode n φ).wLose α := by
  simp only [encodeN, encode, holds_append]
  cases hw : holds (wFixed n) α
  · simp only [Bool.false_or, holds, List.any_map, Function.comp_def]
    apply any_congr'
    intro cl hcl
    simp only [clauseTermN, clauseTerm, List.all_cons, List.all_map, Function.comp_def]
    cases hz : α (4 * n)
    · rfl
    · simp only [beq_self_eq_true, Bool.true_and]
      exact all_congr' fun l hl => falsifierN_eq (fun i hi => decided hz hw hi) (hwf cl hcl l hl)
  · rfl

/-! ## The games keep their values -/

theorem wWinsN_eq (hwf : WF φ n) (k : Nat) (α : Nat → Bool) :
    wWins (encodeN n φ) k α = wWins (encode n φ) k α :=
  wWins_congr (G := encodeN n φ) (H := encode n φ) rfl rfl rfl (holds_wLoseN hwf) k α

theorem wLosesN_eq (hwf : WF φ n) (k : Nat) (α : Nat → Bool) :
    wLoses (encodeN n φ) k α = wLoses (encode n φ) k α :=
  wLoses_congr (G := encodeN n φ) (H := encode n φ) rfl rfl rfl (holds_wLoseN hwf) k α

theorem wWinsNS_eq (hwf : WF φ n) (k : Nat) (α : Nat → Bool) :
    wWinsS (encodeN n φ) k α = wWinsS (encode n φ) k α :=
  wWinsS_congr (G := encodeN n φ) (H := encode n φ) rfl rfl rfl (holds_wLoseN hwf) k α

theorem wLosesNS_eq (hwf : WF φ n) (k : Nat) (α : Nat → Bool) :
    wLosesS (encodeN n φ) k α = wLosesS (encode n φ) k α :=
  wLosesS_congr (G := encodeN n φ) (H := encode n φ) rfl rfl rfl (holds_wLoseN hwf) k α

/-- **The game is the QBF**, with White's falsifiers negative. -/
theorem encodeN_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWins (encodeN n φ) (n + 1) (fun _ => false) = qbf φ n := by
  rw [wWinsN_eq hwf]
  exact encode_correct hn hwf

/-- False QBF: Black forces White's loss within `n + 1` White turns. -/
theorem encodeN_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLoses (encodeN n φ) n (fun _ => false) = true := by
  rw [wLosesN_eq hwf]
  exact encode_loses hn hwf h

/-- **The set-only game is the QBF**, with White's falsifiers negative. -/
theorem encodeNS_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWinsS (encodeN n φ) (n + 1) (fun _ => false) = qbf φ n := by
  rw [wWinsNS_eq hwf]
  exact encodeS_correct hn hwf

/-- False QBF: Black forces White's loss in the set-only game within `n + 1` White turns. -/
theorem encodeNS_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLosesS (encodeN n φ) n (fun _ => false) = true := by
  rw [wLosesNS_eq hwf]
  exact encodeS_loses hn hwf h

/-! ## At most two set variables a term -/

/-- How many variables a term needs set. -/
def setCount (t : List (Nat × Bool)) : Nat := (t.filter (·.2)).length

theorem falsifierN_snd (l : QLit) : l.falsifierN.2 = l.isY := by
  unfold QLit.falsifierN
  cases l.isY <;> rfl

theorem setCount_clauseTermN (cl : List QLit) :
    setCount (clauseTermN n cl) = (cl.filter (·.isY)).length + 1 := by
  simp only [setCount, clauseTermN, List.filter_cons_of_pos, List.length_cons, List.filter_map,
    List.length_map, Function.comp_def, falsifierN_snd]

/-- **Every term of `encodeN` needs at most two set variables**, once every clause has at most
    one literal of Black's variables. `encode`'s own clause terms need one for each literal and
    one for the end marker. -/
theorem encodeN_set_le_two (hcl : ∀ cl ∈ φ, (cl.filter (·.isY)).length ≤ 1) :
    ∀ t ∈ (encodeN n φ).wLose ++ (encodeN n φ).bLose, setCount t ≤ 2 := by
  intro t ht
  simp only [encodeN, encode, List.mem_append, List.mem_map] at ht
  rcases ht with (ht | ⟨cl, hcl', rfl⟩) | ht
  · simp only [wFixed, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false] at ht
    rcases ht with ((⟨_, _, rfl | rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | rfl) <;> simp [setCount]
  · rw [setCount_clauseTermN]
    have := hcl cl hcl'
    omega
  · simp only [bFixed, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with ((⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl | rfl | rfl⟩) | rfl) <;> simp [setCount]

end Neg

end LatticeChess.G3

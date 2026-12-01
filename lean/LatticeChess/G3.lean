/-
  Lattice Chess N×N — QBF as a Short G₃ Game (Theorem D, Step 1)
  ===============================================================
  Stockmeyer and Chandra's game G₃, as used by Fraenkel and Lichtenstein: White and Black
  take turns flipping exactly one of their own Boolean variables; a player loses if their
  own DNF formula (W-LOSE or B-LOSE) is true right after their move.

  `encode n φ` turns the QBF  ∃x₀ ∀y₀ … ∃xₙ₋₁ ∀yₙ₋₁ φ  (φ in CNF) into a G₃ instance in
  which every flip other than the intended one loses on the spot. Main results:

  * `encode_wins`: if the QBF is true, White forces a win within `n + 1` of its turns;
  * `encode_loses`: if it is false, Black forces White's loss within `n + 1` White turns;
  * `encode_never_wins`: if it is false, White has no forced win at any depth;
  * `encode_correct`: the depth-`(n + 1)` value of the game is exactly the QBF's value;
  * `encodeS_correct` (and `encodeS_wins`, `encodeS_loses`, `encodeS_never_wins`): the same holds
    for the set-only game, where a move may only set a variable from false to true. This is the
    game that pawns pushing once can simulate in chess (docs/PSPACE-PLAN.md).

  So TQBF (PSPACE-complete) reduces to G₃ restricted to games that end within `2n + 2`
  moves. This file is self-contained: it does not use the chess rules.
-/

namespace LatticeChess.G3

/-! ## The game G₃ -/

/-- A DNF formula: a list of terms, each a list of (variable, required value). -/
abbrev DNF := List (List (Nat × Bool))

def holds (f : DNF) (α : Nat → Bool) : Bool :=
  f.any fun t => t.all fun l => α l.1 == l.2

structure Game where
  wVars : List Nat
  bVars : List Nat
  wLose : DNF
  bLose : DNF

def flip (α : Nat → Bool) (v : Nat) : Nat → Bool := fun u => if u = v then !α u else α u

/-- White, to move at `α`, can force a win within `k` of its turns: some flip leaves W-LOSE
    false, and after every Black reply either B-LOSE is true or White can still win. -/
def wWins (G : Game) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, α => G.wVars.any fun v =>
      !holds G.wLose (flip α v) &&
        G.bVars.all fun u =>
          holds G.bLose (flip (flip α v) u) || wWins G k (flip (flip α v) u)

/-- White, to move at `α`, loses within `k` more turns whatever it does: every flip makes
    W-LOSE true, or Black has a reply that keeps B-LOSE false and keeps White losing. -/
def wLoses (G : Game) : Nat → (Nat → Bool) → Bool
  | 0, α => G.wVars.all fun v => holds G.wLose (flip α v)
  | k + 1, α => G.wVars.all fun v =>
      holds G.wLose (flip α v) ||
        G.bVars.any fun u =>
          !holds G.bLose (flip (flip α v) u) && wLoses G k (flip (flip α v) u)

/-! ## Quantified Boolean formulas -/

/-- A literal over `x_idx` (`isY = false`) or `y_idx` (`isY = true`), positive if `pos`. -/
structure QLit where
  isY : Bool
  idx : Nat
  pos : Bool

abbrev CNF := List (List QLit)

def QLit.val (xs ys : Nat → Bool) (l : QLit) : Bool :=
  (if l.isY then ys l.idx else xs l.idx) == l.pos

def CNF.val (φ : CNF) (xs ys : Nat → Bool) : Bool := φ.all fun cl => cl.any (QLit.val xs ys)

def upd (f : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool := fun j => if j = i then b else f j

/-- `qval φ m j xs ys` is the value of ∃x_j ∀y_j … ∃x_{j+m-1} ∀y_{j+m-1} φ, with the earlier
    variables fixed by `xs` and `ys`. -/
def qval (φ : CNF) : Nat → Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, xs, ys => φ.val xs ys
  | m + 1, j, xs, ys => [true, false].any fun x => [true, false].all fun y =>
      qval φ m (j + 1) (upd xs j x) (upd ys j y)

/-- Every literal of `φ` mentions a variable below `n`. -/
def WF (φ : CNF) (n : Nat) : Prop := ∀ cl ∈ φ, ∀ l ∈ cl, l.idx < n

/-! ## The encoding -/

/-- Variable numbers: `a_i` (x_i true), `b_i` (x_i false), `c_i` (y_i true), `d_i` (y_i false);
    the end marker is `4n`. White owns `a`, `b` and the marker; Black owns `c`, `d`. -/
def va (i : Nat) : Nat := 4 * i
def vb (i : Nat) : Nat := 4 * i + 1
def vc (i : Nat) : Nat := 4 * i + 2
def vd (i : Nat) : Nat := 4 * i + 3

/-- The variable that is set exactly when the literal is false. -/
def QLit.falsifier (l : QLit) : Nat × Bool :=
  (if l.isY then (if l.pos then vd l.idx else vc l.idx)
   else (if l.pos then vb l.idx else va l.idx), true)

/-- W-LOSE terms that do not depend on φ: setting `x_i` both ways, unsetting it after
    `y_i`, setting `x_{i+1}` before `x_i`, ending before White's own last choice. The last
    term names `x_{n-1}` rather than Black's `y_{n-1}`: White only moves right after Black
    has chosen, so the two differ only after a move that already lost. In chess, Black's
    attack can carry literals of White's variables either way, but its own only positively
    (docs/PSPACE-PLAN.md, "Which exits `encode` needs"). -/
def wFixed (n : Nat) : DNF :=
  (List.range n).flatMap (fun i =>
      [[(va i, true), (vb i, true)],
       [(vc i, true), (va i, false), (vb i, false)],
       [(vd i, true), (va i, false), (vb i, false)]]) ++
    (List.range (n - 1)).flatMap (fun i =>
      [[(va (i + 1), true), (va i, false), (vb i, false)],
       [(vb (i + 1), true), (va i, false), (vb i, false)]]) ++
    [[(4 * n, true), (va (n - 1), false), (vb (n - 1), false)]]

/-- White loses if it ends while the clause `cl` is false. -/
def clauseTerm (n : Nat) (cl : List QLit) : List (Nat × Bool) :=
  (4 * n, true) :: cl.map QLit.falsifier

/-- B-LOSE: setting `y_i` both ways, setting `y_{i+1}` before `y_i`, unsetting `y_i` after
    White set `x_{i+1}`, unsetting `y_{n-1}` after White ended. -/
def bFixed (n : Nat) : DNF :=
  (List.range n).map (fun i => [(vc i, true), (vd i, true)]) ++
    (List.range (n - 1)).flatMap (fun i =>
      [[(vc (i + 1), true), (vc i, false), (vd i, false)],
       [(vd (i + 1), true), (vc i, false), (vd i, false)],
       [(va (i + 1), true), (vc i, false), (vd i, false)],
       [(vb (i + 1), true), (vc i, false), (vd i, false)]]) ++
    [[(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)]]

def encode (n : Nat) (φ : CNF) : Game where
  wVars := (List.range n).flatMap (fun i => [va i, vb i]) ++ [4 * n]
  bVars := (List.range n).flatMap (fun i => [vc i, vd i])
  wLose := wFixed n ++ φ.map (clauseTerm n)
  bLose := bFixed n

/-! ## Bookkeeping lemmas -/

section Lemmas

variable {n j : Nat} {φ : CNF} {xs ys : Nat → Bool} {α β : Nat → Bool}

theorem flip_apply (α : Nat → Bool) (v u : Nat) :
    flip α v u = if u = v then !α u else α u := rfl

theorem flip_self (γ : Nat → Bool) (v : Nat) : flip γ v v = !γ v := by simp [flip_apply]

theorem flip_other (γ : Nat → Bool) {v w : Nat} (h : w ≠ v) : flip γ v w = γ w := by
  simp [flip_apply, h]

@[simp] theorem va_inj {i k : Nat} : va i = va k ↔ i = k := by unfold va; omega
@[simp] theorem vb_inj {i k : Nat} : vb i = vb k ↔ i = k := by unfold vb; omega
@[simp] theorem vc_inj {i k : Nat} : vc i = vc k ↔ i = k := by unfold vc; omega
@[simp] theorem vd_inj {i k : Nat} : vd i = vd k ↔ i = k := by unfold vd; omega
@[simp] theorem va_vb {i k : Nat} : va i = vb k ↔ False :=
  ⟨fun h => by unfold va vb at h; omega, False.elim⟩
@[simp] theorem va_vc {i k : Nat} : va i = vc k ↔ False :=
  ⟨fun h => by unfold va vc at h; omega, False.elim⟩
@[simp] theorem va_vd {i k : Nat} : va i = vd k ↔ False :=
  ⟨fun h => by unfold va vd at h; omega, False.elim⟩
@[simp] theorem vb_va {i k : Nat} : vb i = va k ↔ False :=
  ⟨fun h => by unfold vb va at h; omega, False.elim⟩
@[simp] theorem vb_vc {i k : Nat} : vb i = vc k ↔ False :=
  ⟨fun h => by unfold vb vc at h; omega, False.elim⟩
@[simp] theorem vb_vd {i k : Nat} : vb i = vd k ↔ False :=
  ⟨fun h => by unfold vb vd at h; omega, False.elim⟩
@[simp] theorem vc_va {i k : Nat} : vc i = va k ↔ False :=
  ⟨fun h => by unfold vc va at h; omega, False.elim⟩
@[simp] theorem vc_vb {i k : Nat} : vc i = vb k ↔ False :=
  ⟨fun h => by unfold vc vb at h; omega, False.elim⟩
@[simp] theorem vc_vd {i k : Nat} : vc i = vd k ↔ False :=
  ⟨fun h => by unfold vc vd at h; omega, False.elim⟩
@[simp] theorem vd_va {i k : Nat} : vd i = va k ↔ False :=
  ⟨fun h => by unfold vd va at h; omega, False.elim⟩
@[simp] theorem vd_vb {i k : Nat} : vd i = vb k ↔ False :=
  ⟨fun h => by unfold vd vb at h; omega, False.elim⟩
@[simp] theorem vd_vc {i k : Nat} : vd i = vc k ↔ False :=
  ⟨fun h => by unfold vd vc at h; omega, False.elim⟩

theorem va_ne_z {i : Nat} (_h : i < n) : va i ≠ 4 * n := by unfold va; omega
theorem vb_ne_z {i : Nat} (_h : i < n) : vb i ≠ 4 * n := by unfold vb; omega
theorem vc_ne_z {i : Nat} (_h : i < n) : vc i ≠ 4 * n := by unfold vc; omega
theorem vd_ne_z {i : Nat} (_h : i < n) : vd i ≠ 4 * n := by unfold vd; omega
theorem z_ne_va {i : Nat} (h : i < n) : 4 * n ≠ va i := fun e => va_ne_z h e.symm
theorem z_ne_vb {i : Nat} (h : i < n) : 4 * n ≠ vb i := fun e => vb_ne_z h e.symm
theorem z_ne_vc {i : Nat} (h : i < n) : 4 * n ≠ vc i := fun e => vc_ne_z h e.symm
theorem z_ne_vd {i : Nat} (h : i < n) : 4 * n ≠ vd i := fun e => vd_ne_z h e.symm

theorem holds_of_mem {f : DNF} {t : List (Nat × Bool)} (ht : t ∈ f)
    (h : (t.all fun l => α l.1 == l.2) = true) : holds f α = true :=
  List.any_eq_true.mpr ⟨t, ht, h⟩

theorem holds_eq_false {f : DNF} (h : ∀ t ∈ f, (t.all fun l => α l.1 == l.2) = false) :
    holds f α = false := by
  cases hb : holds f α
  · rfl
  · obtain ⟨t, ht, hev⟩ := List.any_eq_true.mp hb
    rw [h t ht] at hev
    cases hev

/-! ### Which terms are where -/

theorem mem_w1 {i : Nat} (hi : i < n) : [(va i, true), (vb i, true)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩)))

theorem mem_w4c {i : Nat} (hi : i < n) :
    [(vc i, true), (va i, false), (vb i, false)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩)))

theorem mem_w4d {i : Nat} (hi : i < n) :
    [(vd i, true), (va i, false), (vb i, false)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩)))

theorem mem_w2a {i : Nat} (hi : i + 1 < n) :
    [(va (i + 1), true), (va i, false), (vb i, false)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩)))

theorem mem_w2b {i : Nat} (hi : i + 1 < n) :
    [(vb (i + 1), true), (va i, false), (vb i, false)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩)))

theorem mem_w5 : [(4 * n, true), (va (n - 1), false), (vb (n - 1), false)] ∈ (encode n φ).wLose := by
  simp only [encode, wFixed]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem mem_b1 {i : Nat} (hi : i < n) : [(vc i, true), (vd i, true)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_b2c {i : Nat} (hi : i + 1 < n) :
    [(vc (i + 1), true), (vc i, false), (vd i, false)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem mem_b2d {i : Nat} (hi : i + 1 < n) :
    [(vd (i + 1), true), (vc i, false), (vd i, false)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem mem_b4a {i : Nat} (hi : i + 1 < n) :
    [(va (i + 1), true), (vc i, false), (vd i, false)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem mem_b4b {i : Nat} (hi : i + 1 < n) :
    [(vb (i + 1), true), (vc i, false), (vd i, false)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp⟩))

theorem mem_b6 : [(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)] ∈ (encode n φ).bLose := by
  simp only [encode, bFixed]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem mem_wFixed {t : List (Nat × Bool)} (ht : t ∈ wFixed n) :
    (∃ i, i < n ∧ (t = [(va i, true), (vb i, true)] ∨
        t = [(vc i, true), (va i, false), (vb i, false)] ∨
        t = [(vd i, true), (va i, false), (vb i, false)])) ∨
    (∃ i, i + 1 < n ∧ (t = [(va (i + 1), true), (va i, false), (vb i, false)] ∨
        t = [(vb (i + 1), true), (va i, false), (vb i, false)])) ∨
    t = [(4 * n, true), (va (n - 1), false), (vb (n - 1), false)] := by
  simp only [wFixed] at ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
      exact Or.inl ⟨i, List.mem_range.mp hi, by simpa using hm⟩
    · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
      have := List.mem_range.mp hi
      exact Or.inr (Or.inl ⟨i, by omega, by simpa using hm⟩)
  · exact Or.inr (Or.inr (List.mem_singleton.mp h))

theorem mem_bLose {t : List (Nat × Bool)} (ht : t ∈ (encode n φ).bLose) :
    (∃ i, i < n ∧ t = [(vc i, true), (vd i, true)]) ∨
    (∃ i, i + 1 < n ∧ (t = [(vc (i + 1), true), (vc i, false), (vd i, false)] ∨
        t = [(vd (i + 1), true), (vc i, false), (vd i, false)] ∨
        t = [(va (i + 1), true), (vc i, false), (vd i, false)] ∨
        t = [(vb (i + 1), true), (vc i, false), (vd i, false)])) ∨
    t = [(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)] := by
  simp only [encode, bFixed] at ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨i, List.mem_range.mp hi, rfl⟩
    · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
      have := List.mem_range.mp hi
      exact Or.inr (Or.inl ⟨i, by omega, by simpa using hm⟩)
  · exact Or.inr (Or.inr (List.mem_singleton.mp h))

theorem mem_wVars {v : Nat} (hv : v ∈ (encode n φ).wVars) :
    (∃ i, i < n ∧ (v = va i ∨ v = vb i)) ∨ v = 4 * n := by
  simp only [encode] at hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
    exact Or.inl ⟨i, List.mem_range.mp hi, by simpa using hm⟩
  · exact Or.inr (List.mem_singleton.mp h)

theorem mem_bVars {u : Nat} (hu : u ∈ (encode n φ).bVars) :
    ∃ i, i < n ∧ (u = vc i ∨ u = vd i) := by
  simp only [encode] at hu
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hu
  exact ⟨i, List.mem_range.mp hi, by simpa using hm⟩

theorem x_mem_wVars (hj : j < n) (x : Bool) :
    (if x then va j else vb j) ∈ (encode n φ).wVars := by
  simp only [encode]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by cases x <;> simp⟩)

theorem z_mem_wVars : 4 * n ∈ (encode n φ).wVars := by
  simp only [encode]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-! ### Canonical states -/

/-- `α` is the state after rounds `0 … j-1`, in which `x_i = xs i` and `y_i = ys i`. -/
structure Cons (n j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool) : Prop where
  a_lt : ∀ i, i < j → α (va i) = xs i
  b_lt : ∀ i, i < j → α (vb i) = !xs i
  c_lt : ∀ i, i < j → α (vc i) = ys i
  d_lt : ∀ i, i < j → α (vd i) = !ys i
  a_ge : ∀ i, j ≤ i → i < n → α (va i) = false
  b_ge : ∀ i, j ≤ i → i < n → α (vb i) = false
  c_ge : ∀ i, j ≤ i → i < n → α (vc i) = false
  d_ge : ∀ i, j ≤ i → i < n → α (vd i) = false
  z : α (4 * n) = false

/-- `β` is the state in round `j` after White chose `x_j = xs j`. -/
structure Half (n j : Nat) (xs ys : Nat → Bool) (β : Nat → Bool) : Prop where
  a_le : ∀ i, i ≤ j → β (va i) = xs i
  b_le : ∀ i, i ≤ j → β (vb i) = !xs i
  c_lt : ∀ i, i < j → β (vc i) = ys i
  d_lt : ∀ i, i < j → β (vd i) = !ys i
  a_gt : ∀ i, j < i → i < n → β (va i) = false
  b_gt : ∀ i, j < i → i < n → β (vb i) = false
  c_ge : ∀ i, j ≤ i → i < n → β (vc i) = false
  d_ge : ∀ i, j ≤ i → i < n → β (vd i) = false
  z : β (4 * n) = false

theorem cons_init : Cons n 0 xs ys (fun _ => false) :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

/-- White's intended move in round `j` leads to the half state. -/
theorem half_of_cons (hj : j < n) (hc : Cons n j xs ys α) (x : Bool) :
    Half n j (upd xs j x) ys (flip α (if x then va j else vb j)) where
  a_le i hi := by
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · cases x <;> simp [flip_apply, upd, hc.a_lt i h, Nat.ne_of_lt h]
    · cases x <;> simp [flip_apply, upd, hc.a_ge i (Nat.le_refl _) hj]
  b_le i hi := by
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · cases x <;> simp [flip_apply, upd, hc.b_lt i h, Nat.ne_of_lt h]
    · cases x <;> simp [flip_apply, upd, hc.b_ge i (Nat.le_refl _) hj]
  c_lt i hi := by cases x <;> simp [flip_apply, hc.c_lt i hi]
  d_lt i hi := by cases x <;> simp [flip_apply, hc.d_lt i hi]
  a_gt i hi hn := by
    cases x <;> simp [flip_apply, hc.a_ge i (Nat.le_of_lt hi) hn, Nat.ne_of_gt hi]
  b_gt i hi hn := by
    cases x <;> simp [flip_apply, hc.b_ge i (Nat.le_of_lt hi) hn, Nat.ne_of_gt hi]
  c_ge i hi hn := by cases x <;> simp [flip_apply, hc.c_ge i hi hn]
  d_ge i hi hn := by cases x <;> simp [flip_apply, hc.d_ge i hi hn]
  z := by cases x <;> simp [flip_apply, hc.z, z_ne_va hj, z_ne_vb hj]

/-- Black's intended reply in round `j` leads to the next canonical state. -/
theorem cons_of_half (hj : j < n) (hh : Half n j xs ys β) (y : Bool) :
    Cons n (j + 1) xs (upd ys j y) (flip β (if y then vc j else vd j)) where
  a_lt i hi := by cases y <;> simp [flip_apply, hh.a_le i (by omega)]
  b_lt i hi := by cases y <;> simp [flip_apply, hh.b_le i (by omega)]
  c_lt i hi := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · cases y <;> simp [flip_apply, upd, hh.c_lt i h, Nat.ne_of_lt h]
    · cases y <;> simp [flip_apply, upd, hh.c_ge i (Nat.le_refl _) hj]
  d_lt i hi := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · cases y <;> simp [flip_apply, upd, hh.d_lt i h, Nat.ne_of_lt h]
    · cases y <;> simp [flip_apply, upd, hh.d_ge i (Nat.le_refl _) hj]
  a_ge i hi hn := by cases y <;> simp [flip_apply, hh.a_gt i (by omega) hn]
  b_ge i hi hn := by cases y <;> simp [flip_apply, hh.b_gt i (by omega) hn]
  c_ge i hi hn := by
    have : i ≠ j := by omega
    cases y <;> simp [flip_apply, hh.c_ge i (by omega) hn, this]
  d_ge i hi hn := by
    have : i ≠ j := by omega
    cases y <;> simp [flip_apply, hh.d_ge i (by omega) hn, this]
  z := by cases y <;> simp [flip_apply, hh.z, z_ne_vc hj, z_ne_vd hj]

/-! ### Which flips lose on the spot -/

/-- Re-flipping a decided `x_i` loses: it sets `x_i` both ways or unsets it after `y_i`. -/
theorem w_decided_loses {i : Nat} (hi : i < n) (hij : i < j) (hc : Cons n j xs ys α)
    (v : Nat) (hv : v = va i ∨ v = vb i) : holds (encode n φ).wLose (flip α v) = true := by
  rcases hv with rfl | rfl
  · cases hx : xs i
    · exact holds_of_mem (mem_w1 hi) (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hx])
    · cases hy : ys i
      · exact holds_of_mem (mem_w4d hi)
          (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hc.d_lt i hij, hx, hy])
      · exact holds_of_mem (mem_w4c hi)
          (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hc.c_lt i hij, hx, hy])
  · cases hx : xs i
    · cases hy : ys i
      · exact holds_of_mem (mem_w4d hi)
          (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hc.d_lt i hij, hx, hy])
      · exact holds_of_mem (mem_w4c hi)
          (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hc.c_lt i hij, hx, hy])
    · exact holds_of_mem (mem_w1 hi) (by simp [flip_apply, hc.a_lt i hij, hc.b_lt i hij, hx])

/-- In round `j < n`, every White flip except `a_j` and `b_j` loses on the spot. -/
theorem w_mid_loses (hn : 1 ≤ n) (hj : j < n) (hc : Cons n j xs ys α) {v : Nat}
    (hv : v ∈ (encode n φ).wVars) (h1 : v ≠ va j) (h2 : v ≠ vb j) :
    holds (encode n φ).wLose (flip α v) = true := by
  rcases mem_wVars hv with ⟨i, hi, hvi⟩ | rfl
  · have hij : i ≠ j := by
      rintro rfl
      rcases hvi with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact w_decided_loses hi hlt hc v hvi
    · -- `x_i` set before `x_{i-1}`
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rcases hvi with rfl | rfl
      · exact holds_of_mem (mem_w2a hi) (by
          simp [flip_apply, hc.a_ge (k + 1) (by omega) hi, hc.a_ge k (by omega) (by omega),
            hc.b_ge k (by omega) (by omega)])
      · exact holds_of_mem (mem_w2b hi) (by
          simp [flip_apply, hc.b_ge (k + 1) (by omega) hi, hc.a_ge k (by omega) (by omega),
            hc.b_ge k (by omega) (by omega)])
  · -- ending early
    exact holds_of_mem mem_w5 (by
      simp [flip_apply, hc.z, va_ne_z (by omega : n - 1 < n), vb_ne_z (by omega : n - 1 < n),
        hc.a_ge (n - 1) (by omega) (by omega), hc.b_ge (n - 1) (by omega) (by omega)])

/-- White's intended move in round `j < n` is safe. -/
theorem w_mid_safe (hj : j < n) (hh : Half n j xs ys β) :
    holds (encode n φ).wLose β = false := by
  apply holds_eq_false
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases mem_wFixed ht with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ | rfl
    · by_cases h : i ≤ j
      · cases hx : xs i <;> simp [hh.a_le i h, hh.b_le i h, hx]
      · simp [hh.a_gt i (by omega) hi]
    · by_cases h : i < j
      · cases hx : xs i <;> simp [hh.a_le i (by omega), hh.b_le i (by omega), hx]
      · simp [hh.c_ge i (by omega) hi]
    · by_cases h : i < j
      · cases hx : xs i <;> simp [hh.a_le i (by omega), hh.b_le i (by omega), hx]
      · simp [hh.d_ge i (by omega) hi]
    · by_cases h : i + 1 ≤ j
      · cases hx : xs i <;> simp [hh.a_le i (by omega), hh.b_le i (by omega), hx]
      · simp [hh.a_gt (i + 1) (by omega) hi]
    · by_cases h : i + 1 ≤ j
      · cases hx : xs i <;> simp [hh.a_le i (by omega), hh.b_le i (by omega), hx]
      · simp [hh.b_gt (i + 1) (by omega) hi]
    · simp [hh.z]
  · obtain ⟨cl, _, rfl⟩ := List.mem_map.mp ht
    simp [clauseTerm, hh.z]

/-- Unsetting a decided `y_i` (with `i < j`) loses: a later choice has already been made. -/
theorem b_unset_loses {i : Nat} (hlt : i < j) (hj : j < n) (hh : Half n j xs ys β)
    {u : Nat} (hui : u = vc i ∨ u = vd i)
    (hc0 : flip β u (vc i) = false) (hd0 : flip β u (vd i) = false) :
    holds (encode n φ).bLose (flip β u) = true := by
  have keep : ∀ w, (w = vc (i + 1) ∨ w = vd (i + 1) ∨ w = va (i + 1) ∨ w = vb (i + 1)) →
      flip β u w = β w := by
    intro w hw
    rcases hui with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> simp [flip_apply]
  by_cases hnext : i + 1 < j
  · cases hy : ys (i + 1)
    · exact holds_of_mem (mem_b2d (i := i) (by omega)) (by
        simp [keep (vd (i + 1)) (by simp), hh.d_lt (i + 1) hnext, hy, hc0, hd0])
    · exact holds_of_mem (mem_b2c (i := i) (by omega)) (by
        simp [keep (vc (i + 1)) (by simp), hh.c_lt (i + 1) hnext, hy, hc0, hd0])
  · cases hx : xs (i + 1)
    · exact holds_of_mem (mem_b4b (i := i) (by omega)) (by
        simp [keep (vb (i + 1)) (by simp), hh.b_le (i + 1) (by omega), hx, hc0, hd0])
    · exact holds_of_mem (mem_b4a (i := i) (by omega)) (by
        simp [keep (va (i + 1)) (by simp), hh.a_le (i + 1) (by omega), hx, hc0, hd0])

/-- In round `j < n` (after White chose `x_j`), every Black flip except `c_j`, `d_j` loses. -/
theorem b_mid_loses (hj : j < n) (hh : Half n j xs ys β) {u : Nat}
    (hu : u ∈ (encode n φ).bVars) (h1 : u ≠ vc j) (h2 : u ≠ vd j) :
    holds (encode n φ).bLose (flip β u) = true := by
  obtain ⟨i, hi, hui⟩ := mem_bVars hu
  have hij : i ≠ j := by
    rintro rfl
    rcases hui with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · -- re-flipping a decided `y_i`: set both ways, or unset it after progress
    rcases hui with rfl | rfl
    · cases hy : ys i
      · exact holds_of_mem (mem_b1 hi) (by simp [flip_apply, hh.c_lt i hlt, hh.d_lt i hlt, hy])
      · exact b_unset_loses hlt hj hh (Or.inl rfl) (by simp [flip_apply, hh.c_lt i hlt, hy])
          (by simp [flip_apply, hh.d_lt i hlt, hy])
    · cases hy : ys i
      · exact b_unset_loses hlt hj hh (Or.inr rfl) (by simp [flip_apply, hh.c_lt i hlt, hy])
          (by simp [flip_apply, hh.d_lt i hlt, hy])
      · exact holds_of_mem (mem_b1 hi) (by simp [flip_apply, hh.c_lt i hlt, hh.d_lt i hlt, hy])
  · -- setting `y_i` before `y_{i-1}`
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rcases hui with rfl | rfl
    · exact holds_of_mem (mem_b2c hi) (by
        simp [flip_apply, hh.c_ge (k + 1) (by omega) hi, hh.c_ge k (by omega) (by omega),
          hh.d_ge k (by omega) (by omega)])
    · exact holds_of_mem (mem_b2d hi) (by
        simp [flip_apply, hh.d_ge (k + 1) (by omega) hi, hh.c_ge k (by omega) (by omega),
          hh.d_ge k (by omega) (by omega)])

/-- In a canonical state, B-LOSE is false (in particular after Black's intended reply). -/
theorem b_safe (hc : Cons n j xs ys α) : holds (encode n φ).bLose α = false := by
  apply holds_eq_false
  intro t ht
  rcases mem_bLose ht with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl⟩ | rfl
  · by_cases h : i < j
    · cases hy : ys i <;> simp [hc.c_lt i h, hc.d_lt i h, hy]
    · simp [hc.c_ge i (by omega) hi]
  · by_cases h : i + 1 < j
    · cases hy : ys i <;> simp [hc.c_lt i (by omega), hc.d_lt i (by omega), hy]
    · simp [hc.c_ge (i + 1) (by omega) hi]
  · by_cases h : i + 1 < j
    · cases hy : ys i <;> simp [hc.c_lt i (by omega), hc.d_lt i (by omega), hy]
    · simp [hc.d_ge (i + 1) (by omega) hi]
  · by_cases h : i + 1 < j
    · cases hy : ys i <;> simp [hc.c_lt i (by omega), hc.d_lt i (by omega), hy]
    · simp [hc.a_ge (i + 1) (by omega) hi]
  · by_cases h : i + 1 < j
    · cases hy : ys i <;> simp [hc.c_lt i (by omega), hc.d_lt i (by omega), hy]
    · simp [hc.b_ge (i + 1) (by omega) hi]
  · simp [hc.z]

/-! ### The last round -/

theorem any_all_not (φ : CNF) (p : QLit → Bool) :
    (φ.any fun cl => cl.all fun l => !p l) = !(φ.all fun cl => cl.any p) := by
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    have hcl : (cl.all fun l => !p l) = !(cl.any p) := by
      induction cl with
      | nil => rfl
      | cons l cl ih' => simp only [List.all_cons, List.any_cons, ih', Bool.not_or]
    simp only [List.any_cons, List.all_cons, ih, hcl, Bool.not_and]

theorem all_falsifiers (β : Nat → Bool) (cl : List QLit)
    (hcl : ∀ l ∈ cl, (β l.falsifier.1 == l.falsifier.2) = !QLit.val xs ys l) :
    (cl.all fun l => β l.falsifier.1 == l.falsifier.2) = !(cl.any (QLit.val xs ys)) := by
  induction cl with
  | nil => rfl
  | cons l cl ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_or]
    rw [hcl l (List.mem_cons_self ..), ih (fun l' hl' => hcl l' (List.mem_cons_of_mem _ hl'))]

/-- With the end marker set, the clause terms hold exactly when φ is false. -/
theorem clauses_val {β : Nat → Bool} (hz : β (4 * n) = true)
    (hlit : ∀ l : QLit, l.idx < n → (β l.falsifier.1 == l.falsifier.2) = !QLit.val xs ys l) :
    ∀ ψ : CNF, (∀ cl ∈ ψ, ∀ l ∈ cl, l.idx < n) →
      holds (ψ.map (clauseTerm n)) β = !ψ.val xs ys := by
  intro ψ hψ
  induction ψ with
  | nil => rfl
  | cons cl ψ ih =>
    have h1 : ((clauseTerm n cl).all fun l => β l.1 == l.2) = !(cl.any (QLit.val xs ys)) := by
      simp only [clauseTerm, List.all_cons, hz, beq_self_eq_true, Bool.true_and, List.all_map,
        Function.comp_def]
      exact all_falsifiers β cl (fun l hl => hlit l (hψ cl (List.mem_cons_self ..) l hl))
    have h2 := ih (fun c hc l hl => hψ c (List.mem_cons_of_mem _ hc) l hl)
    simp only [holds, CNF.val, List.map_cons, List.any_cons, List.all_cons] at h2 ⊢
    rw [h1, h2, Bool.not_and]

/-- After all `n` rounds, ending (flipping `4n`) loses exactly when φ is false. -/
theorem w_end_z (hn : 1 ≤ n) (hwf : WF φ n) (hc : Cons n n xs ys α) :
    holds (encode n φ).wLose (flip α (4 * n)) = !φ.val xs ys := by
  have hz : flip α (4 * n) (4 * n) = true := by simp [flip_apply, hc.z]
  have ha : ∀ i, i < n → flip α (4 * n) (va i) = xs i := fun i hi => by
    simp [flip_apply, va_ne_z hi, hc.a_lt i hi]
  have hb : ∀ i, i < n → flip α (4 * n) (vb i) = !xs i := fun i hi => by
    simp [flip_apply, vb_ne_z hi, hc.b_lt i hi]
  have hcc : ∀ i, i < n → flip α (4 * n) (vc i) = ys i := fun i hi => by
    simp [flip_apply, vc_ne_z hi, hc.c_lt i hi]
  have hd : ∀ i, i < n → flip α (4 * n) (vd i) = !ys i := fun i hi => by
    simp [flip_apply, vd_ne_z hi, hc.d_lt i hi]
  have hfixed : holds (wFixed n) (flip α (4 * n)) = false := by
    apply holds_eq_false
    intro t ht
    rcases mem_wFixed ht with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ | rfl
    · cases hx : xs i <;> simp [ha i hi, hb i hi, hx]
    · cases hx : xs i <;> simp [ha i hi, hb i hi, hx]
    · cases hx : xs i <;> simp [ha i hi, hb i hi, hx]
    · cases hx : xs i <;> simp [ha i (by omega), hb i (by omega), hx]
    · cases hx : xs i <;> simp [ha i (by omega), hb i (by omega), hx]
    · cases hx : xs (n - 1) <;> simp [hz, ha (n - 1) (by omega), hb (n - 1) (by omega), hx]
  have hlit : ∀ l : QLit, l.idx < n →
      (flip α (4 * n) l.falsifier.1 == l.falsifier.2) = !QLit.val xs ys l := by
    intro l hl
    rcases l with ⟨isY, idx, pos⟩
    cases isY <;> cases pos <;>
      simp [QLit.falsifier, QLit.val, ha idx hl, hb idx hl, hcc idx hl, hd idx hl]
  have hclauses := clauses_val hz hlit φ hwf
  simp only [encode, holds, List.any_append] at hfixed hclauses ⊢
  rw [hfixed, hclauses, Bool.false_or]

/-- After all `n` rounds, every White flip other than ending loses. -/
theorem w_end_loses (hc : Cons n n xs ys α) {v : Nat} (hv : v ∈ (encode n φ).wVars)
    (hvz : v ≠ 4 * n) : holds (encode n φ).wLose (flip α v) = true := by
  rcases mem_wVars hv with ⟨i, hi, hvi⟩ | rfl
  · exact w_decided_loses hi hi hc v hvi
  · exact absurd rfl hvz

/-- Once White has ended, every Black flip loses. -/
theorem b_end_loses (hn : 1 ≤ n) (hc : Cons n n xs ys α) {u : Nat}
    (hu : u ∈ (encode n φ).bVars) : holds (encode n φ).bLose (flip (flip α (4 * n)) u) = true := by
  obtain ⟨i, hi, hui⟩ := mem_bVars hu
  have gz : flip α (4 * n) (4 * n) = true := by simp [flip_apply, hc.z]
  have gc : ∀ k, k < n → flip α (4 * n) (vc k) = ys k := fun k hk => by
    simp [flip_apply, vc_ne_z hk, hc.c_lt k hk]
  have gd : ∀ k, k < n → flip α (4 * n) (vd k) = !ys k := fun k hk => by
    simp [flip_apply, vd_ne_z hk, hc.d_lt k hk]
  -- after flipping `y_i` back, it is unset: a later `y` or the end marker is already set
  have unset : flip (flip α (4 * n)) u (vc i) = false → flip (flip α (4 * n)) u (vd i) = false →
      holds (encode n φ).bLose (flip (flip α (4 * n)) u) = true := by
    intro hc0 hd0
    by_cases hlast : i + 1 < n
    · have keep : ∀ w, (w = vc (i + 1) ∨ w = vd (i + 1)) →
          flip (flip α (4 * n)) u w = flip α (4 * n) w := by
        intro w hw
        rcases hui with rfl | rfl <;> rcases hw with rfl | rfl <;> exact flip_other _ (by simp)
      cases hy' : ys (i + 1)
      · exact holds_of_mem (mem_b2d (i := i) hlast) (by
          simp [keep (vd (i + 1)) (by simp), gd (i + 1) hlast, hy', hc0, hd0])
      · exact holds_of_mem (mem_b2c (i := i) hlast) (by
          simp [keep (vc (i + 1)) (by simp), gc (i + 1) hlast, hy', hc0, hd0])
    · have hin : i = n - 1 := by omega
      have hz' : flip (flip α (4 * n)) u (4 * n) = true := by
        rcases hui with rfl | rfl
        · rw [flip_other _ (z_ne_vc hi), gz]
        · rw [flip_other _ (z_ne_vd hi), gz]
      rw [hin] at hc0 hd0
      exact holds_of_mem mem_b6 (by simp [hz', hc0, hd0])
  rcases hui with rfl | rfl
  · cases hy : ys i
    · exact holds_of_mem (mem_b1 hi) (by
        simp [flip_self, flip_other _ (show vd i ≠ vc i by simp), gc i hi, gd i hi, hy])
    · exact unset (by simp [flip_self, gc i hi, hy])
        (by simp [flip_other _ (show vd i ≠ vc i by simp), gd i hi, hy])
  · cases hy : ys i
    · exact unset (by simp [flip_other _ (show vc i ≠ vd i by simp), gc i hi, hy])
        (by simp [flip_self, gd i hi, hy])
    · exact holds_of_mem (mem_b1 hi) (by
        simp [flip_self, flip_other _ (show vc i ≠ vd i by simp), gc i hi, gd i hi, hy])

end Lemmas

/-! ## The game is exactly the QBF -/

section Main

variable {n : Nat} {φ : CNF}

theorem qval_succ (m j : Nat) (xs ys : Nat → Bool) :
    qval φ (m + 1) j xs ys = true ↔
      ∃ x : Bool, ∀ y : Bool, qval φ m (j + 1) (upd xs j x) (upd ys j y) = true := by
  simp only [qval, List.any_cons, List.all_cons, List.any_nil, List.all_nil, Bool.and_true,
    Bool.or_false, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨true, fun y => by cases y <;> assumption⟩
    · exact ⟨false, fun y => by cases y <;> assumption⟩
  · rintro ⟨x, hx⟩
    cases x
    · exact Or.inr ⟨hx true, hx false⟩
    · exact Or.inl ⟨hx true, hx false⟩

/-- If the remaining QBF is true, White wins within `m + 1` turns. -/
theorem complete (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool), j + m = n → Cons n j xs ys α →
      qval φ m j xs ys = true → wWins (encode n φ) (m + 1) α = true
  | 0, j, xs, ys, α, hjm, hc, hq => by
    have hj : j = n := by omega
    subst hj
    simp only [wWins, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨4 * j, z_mem_wVars, ?_, fun u hu => Or.inl (b_end_loses hn hc hu)⟩
    rw [w_end_z hn hwf hc]
    simp only [qval] at hq
    simp [hq]
  | m + 1, j, xs, ys, α, hjm, hc, hq => by
    have hj : j < n := by omega
    obtain ⟨x, hx⟩ := (qval_succ m j xs ys).mp hq
    have hh := half_of_cons hj hc x
    rw [wWins]
    apply List.any_eq_true.mpr
    refine ⟨if x then va j else vb j, x_mem_wVars hj x, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨w_mid_safe hj hh, List.all_eq_true.mpr fun u hu => ?_⟩
    rw [Bool.or_eq_true]
    by_cases hcj : u = vc j
    · subst hcj
      have hc' := cons_of_half hj hh true
      simp only [ite_true] at hc'
      exact Or.inr (complete hn hwf m (j + 1) _ _ _ (by omega) hc' (hx true))
    · by_cases hdj : u = vd j
      · subst hdj
        have hc' := cons_of_half hj hh false
        simp only [Bool.false_eq_true, ite_false] at hc'
        exact Or.inr (complete hn hwf m (j + 1) _ _ _ (by omega) hc' (hx false))
      · exact Or.inl (b_mid_loses hj hh hu hcj hdj)

/-- A forced White win at any depth means the remaining QBF is true. -/
theorem sound (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool) (k : Nat), j + m = n →
      Cons n j xs ys α → wWins (encode n φ) k α = true → qval φ m j xs ys = true
  | _, _, _, _, _, 0, _, _, hw => by simp [wWins] at hw
  | 0, j, xs, ys, α, k + 1, hjm, hc, hw => by
    have hj : j = n := by omega
    subst hj
    simp only [wWins, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨v, hv, hsafe, _⟩ := hw
    by_cases hvz : v = 4 * j
    · subst hvz
      rw [w_end_z hn hwf hc] at hsafe
      simp only [qval]
      simpa using hsafe
    · rw [w_end_loses hc hv hvz] at hsafe
      cases hsafe
  | m + 1, j, xs, ys, α, k + 1, hjm, hc, hw => by
    have hj : j < n := by omega
    simp only [wWins, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true] at hw
    obtain ⟨v, hv, hsafe, hall⟩ := hw
    -- White's flip must be the intended one
    obtain ⟨x, rfl⟩ : ∃ x : Bool, v = if x then va j else vb j := by
      by_cases h1 : v = va j
      · exact ⟨true, by simp [h1]⟩
      · by_cases h2 : v = vb j
        · exact ⟨false, by simp [h2]⟩
        · rw [w_mid_loses hn hj hc hv h1 h2] at hsafe
          cases hsafe
    have hh := half_of_cons hj hc x
    refine (qval_succ m j xs ys).mpr ⟨x, fun y => ?_⟩
    have hc' := cons_of_half hj hh y
    have hu : (if y then vc j else vd j) ∈ (encode n φ).bVars := by
      simp only [encode]
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by cases y <;> simp⟩
    rcases hall _ hu with hb | hb
    · rw [b_safe hc'] at hb
      cases hb
    · exact sound hn hwf m (j + 1) _ _ _ k (by omega) hc' hb

/-- If the remaining QBF is false, White loses within `m` more turns. -/
theorem loses (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool), j + m = n → Cons n j xs ys α →
      qval φ m j xs ys = false → wLoses (encode n φ) m α = true
  | 0, j, xs, ys, α, hjm, hc, hq => by
    have hj : j = n := by omega
    subst hj
    simp only [wLoses, List.all_eq_true]
    intro v hv
    by_cases hvz : v = 4 * j
    · subst hvz
      rw [w_end_z hn hwf hc]
      simp only [qval] at hq
      simp [hq]
    · exact w_end_loses hc hv hvz
  | m + 1, j, xs, ys, α, hjm, hc, hq => by
    have hj : j < n := by omega
    simp only [wLoses, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true']
    intro v hv
    by_cases h1 : v = va j
    · subst h1
      right
      have hh := half_of_cons hj hc true
      simp only [ite_true] at hh
      have hnot : ¬ ∀ y : Bool, qval φ m (j + 1) (upd xs j true) (upd ys j y) = true := by
        intro hall
        have := (qval_succ m j xs ys).mpr ⟨true, hall⟩
        rw [hq] at this
        cases this
      obtain ⟨y, hy⟩ : ∃ y : Bool, qval φ m (j + 1) (upd xs j true) (upd ys j y) = false := by
        cases h0 : qval φ m (j + 1) (upd xs j true) (upd ys j true)
        · exact ⟨true, h0⟩
        · cases h1 : qval φ m (j + 1) (upd xs j true) (upd ys j false)
          · exact ⟨false, h1⟩
          · exact absurd (fun y => by cases y <;> assumption) hnot
      have hc' := cons_of_half hj hh y
      refine ⟨if y then vc j else vd j, ?_, b_safe hc', loses hn hwf m (j + 1) _ _ _ (by omega)
        hc' hy⟩
      simp only [encode]
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by cases y <;> simp⟩
    · by_cases h2 : v = vb j
      · subst h2
        right
        have hh := half_of_cons hj hc false
        simp only [Bool.false_eq_true, ite_false] at hh
        have hnot : ¬ ∀ y : Bool, qval φ m (j + 1) (upd xs j false) (upd ys j y) = true := by
          intro hall
          have := (qval_succ m j xs ys).mpr ⟨false, hall⟩
          rw [hq] at this
          cases this
        obtain ⟨y, hy⟩ : ∃ y : Bool, qval φ m (j + 1) (upd xs j false) (upd ys j y) = false := by
          cases h0 : qval φ m (j + 1) (upd xs j false) (upd ys j true)
          · exact ⟨true, h0⟩
          · cases h1 : qval φ m (j + 1) (upd xs j false) (upd ys j false)
            · exact ⟨false, h1⟩
            · exact absurd (fun y => by cases y <;> assumption) hnot
        have hc' := cons_of_half hj hh y
        refine ⟨if y then vc j else vd j, ?_, b_safe hc', loses hn hwf m (j + 1) _ _ _ (by omega)
          hc' hy⟩
        simp only [encode]
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by cases y <;> simp⟩
      · left
        exact w_mid_loses hn hj hc hv h1 h2

/-! ### The headline statements -/

/-- The QBF's value, with every variable initially unset. -/
def qbf (φ : CNF) (n : Nat) : Bool := qval φ n 0 (fun _ => false) (fun _ => false)

/-- **True QBF ⇒ White forces a win within `n + 1` turns.** -/
theorem encode_wins (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = true) :
    wWins (encode n φ) (n + 1) (fun _ => false) = true :=
  complete hn hwf n 0 _ _ _ (by omega) cons_init h

/-- **False QBF ⇒ Black forces White's loss within `n + 1` White turns.** -/
theorem encode_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLoses (encode n φ) n (fun _ => false) = true :=
  loses hn hwf n 0 _ _ _ (by omega) cons_init h

/-- **False QBF ⇒ White has no forced win at any depth.** -/
theorem encode_never_wins (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) (k : Nat) :
    wWins (encode n φ) k (fun _ => false) = false := by
  cases hw : wWins (encode n φ) k (fun _ => false)
  · rfl
  · have := sound hn hwf n 0 (fun _ => false) (fun _ => false) _ k (by omega) cons_init hw
    unfold qbf at h
    rw [h] at this
    cases this

/-- **The game is the QBF:** its depth-`(n + 1)` value is exactly the QBF's value. -/
theorem encode_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWins (encode n φ) (n + 1) (fun _ => false) = qbf φ n := by
  cases h : qbf φ n
  · exact encode_never_wins hn hwf h (n + 1)
  · exact encode_wins hn hwf h

end Main

/-! ## The set-only game

In the chess construction a variable is a pawn that may push once, so a move can only set a
variable from false to true. The set-only game below has exactly the same value on `encode`'s
instances: the intended moves only ever set variables, and in the canonical states every other
move loses on the spot in both games. -/

/-- `wWins` for the set-only game: White may only flip a variable that is still false, and so
    may Black (a player with nothing left to set has lost). -/
def wWinsS (G : Game) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, α => G.wVars.any fun v =>
      !α v && !holds G.wLose (flip α v) &&
        G.bVars.all fun u =>
          flip α v u || holds G.bLose (flip (flip α v) u) || wWinsS G k (flip (flip α v) u)

/-- `wLoses` for the set-only game. -/
def wLosesS (G : Game) : Nat → (Nat → Bool) → Bool
  | 0, α => G.wVars.all fun v => α v || holds G.wLose (flip α v)
  | k + 1, α => G.wVars.all fun v =>
      α v || holds G.wLose (flip α v) ||
        G.bVars.any fun u =>
          !flip α v u && !holds G.bLose (flip (flip α v) u) && wLosesS G k (flip (flip α v) u)

section SetOnly

variable {n : Nat} {φ : CNF}

/-- White's intended move in round `j` sets a variable that is still false. -/
theorem x_free {j : Nat} {xs ys α : Nat → Bool} (hj : j < n) (hc : Cons n j xs ys α)
    (x : Bool) : α (if x then va j else vb j) = false := by
  cases x
  · simpa using hc.b_ge j (Nat.le_refl _) hj
  · simpa using hc.a_ge j (Nat.le_refl _) hj

/-- Black's intended reply in round `j` sets a variable that is still false. -/
theorem y_free {j : Nat} {xs ys β : Nat → Bool} (hj : j < n) (hh : Half n j xs ys β)
    (y : Bool) : β (if y then vc j else vd j) = false := by
  cases y
  · simpa using hh.d_ge j (Nat.le_refl _) hj
  · simpa using hh.c_ge j (Nat.le_refl _) hj

theorem y_mem {j : Nat} (hj : j < n) (y : Bool) :
    (if y then vc j else vd j) ∈ (encode n φ).bVars := by
  simp only [encode]
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by cases y <;> simp⟩

/-- If the remaining QBF is true, White wins the set-only game within `m + 1` turns. -/
theorem completeS (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool), j + m = n → Cons n j xs ys α →
      qval φ m j xs ys = true → wWinsS (encode n φ) (m + 1) α = true
  | 0, j, xs, ys, α, hjm, hc, hq => by
    have hj : j = n := by omega
    subst hj
    simp only [wWinsS, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨4 * j, z_mem_wVars, ⟨hc.z, ?_⟩, fun u hu => Or.inl (Or.inr (b_end_loses hn hc hu))⟩
    rw [w_end_z hn hwf hc]
    simp only [qval] at hq
    simp [hq]
  | m + 1, j, xs, ys, α, hjm, hc, hq => by
    have hj : j < n := by omega
    obtain ⟨x, hx⟩ := (qval_succ m j xs ys).mp hq
    have hh := half_of_cons hj hc x
    rw [wWinsS]
    apply List.any_eq_true.mpr
    refine ⟨if x then va j else vb j, x_mem_wVars hj x, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    refine ⟨⟨x_free hj hc x, w_mid_safe hj hh⟩, List.all_eq_true.mpr fun u hu => ?_⟩
    rw [Bool.or_eq_true, Bool.or_eq_true]
    by_cases hcj : u = vc j
    · subst hcj
      have hc' := cons_of_half hj hh true
      simp only [ite_true] at hc'
      exact Or.inr (completeS hn hwf m (j + 1) _ _ _ (by omega) hc' (hx true))
    · by_cases hdj : u = vd j
      · subst hdj
        have hc' := cons_of_half hj hh false
        simp only [Bool.false_eq_true, ite_false] at hc'
        exact Or.inr (completeS hn hwf m (j + 1) _ _ _ (by omega) hc' (hx false))
      · exact Or.inl (Or.inr (b_mid_loses hj hh hu hcj hdj))

/-- A forced White win in the set-only game, at any depth, means the remaining QBF is true. -/
theorem soundS (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool) (k : Nat), j + m = n →
      Cons n j xs ys α → wWinsS (encode n φ) k α = true → qval φ m j xs ys = true
  | _, _, _, _, _, 0, _, _, hw => by simp [wWinsS] at hw
  | 0, j, xs, ys, α, k + 1, hjm, hc, hw => by
    have hj : j = n := by omega
    subst hj
    simp only [wWinsS, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨v, hv, ⟨_, hsafe⟩, _⟩ := hw
    by_cases hvz : v = 4 * j
    · subst hvz
      rw [w_end_z hn hwf hc] at hsafe
      simp only [qval]
      simpa using hsafe
    · rw [w_end_loses hc hv hvz] at hsafe
      cases hsafe
  | m + 1, j, xs, ys, α, k + 1, hjm, hc, hw => by
    have hj : j < n := by omega
    simp only [wWinsS, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true] at hw
    obtain ⟨v, hv, ⟨_, hsafe⟩, hall⟩ := hw
    obtain ⟨x, rfl⟩ : ∃ x : Bool, v = if x then va j else vb j := by
      by_cases h1 : v = va j
      · exact ⟨true, by simp [h1]⟩
      · by_cases h2 : v = vb j
        · exact ⟨false, by simp [h2]⟩
        · rw [w_mid_loses hn hj hc hv h1 h2] at hsafe
          cases hsafe
    have hh := half_of_cons hj hc x
    refine (qval_succ m j xs ys).mpr ⟨x, fun y => ?_⟩
    have hc' := cons_of_half hj hh y
    rcases hall _ (y_mem hj y) with (hset | hb) | hw'
    · rw [y_free hj hh y] at hset
      cases hset
    · rw [b_safe hc'] at hb
      cases hb
    · exact soundS hn hwf m (j + 1) _ _ _ k (by omega) hc' hw'

/-- If the remaining QBF is false, White loses the set-only game within `m` more turns. -/
theorem losesS (hn : 1 ≤ n) (hwf : WF φ n) :
    ∀ (m j : Nat) (xs ys : Nat → Bool) (α : Nat → Bool), j + m = n → Cons n j xs ys α →
      qval φ m j xs ys = false → wLosesS (encode n φ) m α = true
  | 0, j, xs, ys, α, hjm, hc, hq => by
    have hj : j = n := by omega
    subst hj
    simp only [wLosesS, List.all_eq_true, Bool.or_eq_true]
    intro v hv
    by_cases hvz : v = 4 * j
    · subst hvz
      right
      rw [w_end_z hn hwf hc]
      simp only [qval] at hq
      simp [hq]
    · exact Or.inr (w_end_loses hc hv hvz)
  | m + 1, j, xs, ys, α, hjm, hc, hq => by
    have hj : j < n := by omega
    simp only [wLosesS, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true']
    intro v hv
    have intended : ∀ x : Bool, v = (if x then va j else vb j) →
        ∃ u ∈ (encode n φ).bVars, (flip α v u = false ∧
          holds (encode n φ).bLose (flip (flip α v) u) = false) ∧
          wLosesS (encode n φ) m (flip (flip α v) u) = true := by
      intro x hvx
      subst hvx
      have hh := half_of_cons hj hc x
      have hnot : ¬ ∀ y : Bool, qval φ m (j + 1) (upd xs j x) (upd ys j y) = true := by
        intro hall
        have := (qval_succ m j xs ys).mpr ⟨x, hall⟩
        rw [hq] at this
        cases this
      obtain ⟨y, hy⟩ : ∃ y : Bool, qval φ m (j + 1) (upd xs j x) (upd ys j y) = false := by
        cases h0 : qval φ m (j + 1) (upd xs j x) (upd ys j true)
        · exact ⟨true, h0⟩
        · cases h1 : qval φ m (j + 1) (upd xs j x) (upd ys j false)
          · exact ⟨false, h1⟩
          · exact absurd (fun y => by cases y <;> assumption) hnot
      have hc' := cons_of_half hj hh y
      exact ⟨if y then vc j else vd j, y_mem hj y, ⟨y_free hj hh y, b_safe hc'⟩,
        losesS hn hwf m (j + 1) _ _ _ (by omega) hc' hy⟩
    by_cases h1 : v = va j
    · exact Or.inr (intended true (by simp [h1]))
    · by_cases h2 : v = vb j
      · exact Or.inr (intended false (by simp [h2]))
      · exact Or.inl (Or.inr (w_mid_loses hn hj hc hv h1 h2))

/-- **True QBF ⇒ White wins the set-only game within `n + 1` turns.** -/
theorem encodeS_wins (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = true) :
    wWinsS (encode n φ) (n + 1) (fun _ => false) = true :=
  completeS hn hwf n 0 _ _ _ (by omega) cons_init h

/-- **False QBF ⇒ Black forces White's loss in the set-only game within `n + 1` White turns.** -/
theorem encodeS_loses (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) :
    wLosesS (encode n φ) n (fun _ => false) = true :=
  losesS hn hwf n 0 _ _ _ (by omega) cons_init h

/-- **False QBF ⇒ White has no forced win in the set-only game, at any depth.** -/
theorem encodeS_never_wins (hn : 1 ≤ n) (hwf : WF φ n) (h : qbf φ n = false) (k : Nat) :
    wWinsS (encode n φ) k (fun _ => false) = false := by
  cases hw : wWinsS (encode n φ) k (fun _ => false)
  · rfl
  · have := soundS hn hwf n 0 (fun _ => false) (fun _ => false) _ k (by omega) cons_init hw
    unfold qbf at h
    rw [h] at this
    cases this

/-- **The set-only game is the QBF too**, so pawns that push once can carry `encode`'s
    variables: its depth-`(n + 1)` value is exactly the QBF's value. -/
theorem encodeS_correct (hn : 1 ≤ n) (hwf : WF φ n) :
    wWinsS (encode n φ) (n + 1) (fun _ => false) = qbf φ n := by
  cases h : qbf φ n
  · exact encodeS_never_wins hn hwf h (n + 1)
  · exact encodeS_wins hn hwf h

end SetOnly

end LatticeChess.G3

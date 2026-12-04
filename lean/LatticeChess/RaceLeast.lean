/-
  Lattice Chess N×N — The race game: the fewest moves a side can still need
  ========================================================================
  `least` in gamerace.mjs, the count at the heart of item 9's argument (docs/PSPACE-PLAN.md): the
  fewest moves side `s` can still need to mate, while the other side never pushes. Its clock (`L`
  moves if none runs), or a term with each literal's queen arrived, on its way, or at home. Here it
  is a predicate, `NeedsGE S s free m` (side `s` needs at least `m` moves), with `∞` as `none`.

  The main lemma, `needs_step`: each move of the side to move lowers its count by at most one,
  unless it stops a queen on an exit the other side's pawn guards (`Guarded`).
-/
import LatticeChess.RaceMoves

namespace LatticeChess.Race

/-- `a` is at most one less than `b`, counting `none` as infinite: if `a` is finite, so is `b`,
    and `b ≤ a + 1`. -/
def Drop1 (a b : Option Nat) : Prop := ∀ y, a = some y → ∃ x, b = some x ∧ x ≤ y + 1

/-- `a` is no less than `b`. -/
def Drop0 (a b : Option Nat) : Prop := ∀ y, a = some y → ∃ x, b = some x ∧ x ≤ y

theorem Drop0.drop1 {a b : Option Nat} (h : Drop0 a b) : Drop1 a b := by
  intro y hy; obtain ⟨x, hx, hle⟩ := h y hy; exact ⟨x, hx, by omega⟩

theorem drop0_refl (a : Option Nat) : Drop0 a a := fun y h => ⟨y, h, Nat.le_refl _⟩

theorem drop0_none (b : Option Nat) : Drop0 none b := fun _ h => by cases h

theorem Drop1.of_eq {a b : Option Nat} (h : a = b) : Drop1 a b := h ▸ (drop0_refl a).drop1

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

theorem costSum_drop0 (c0 c1 : Nat × Bool → Option Nat) :
    ∀ ls : List (Nat × Bool), (∀ l ∈ ls, Drop0 (c1 l) (c0 l)) → Drop0 (costSum c1 ls) (costSum c0 ls)
  | [], _ => drop0_refl _
  | l :: ls, h => by
    have ih := costSum_drop0 c0 c1 ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    have hl := h l (List.mem_cons_self ..)
    intro y hy
    simp only [costSum] at hy ⊢
    split at hy
    · next a b ha hb =>
      obtain ⟨a0, ha0, hle⟩ := hl a ha
      obtain ⟨b0, hb0, hle'⟩ := ih b hb
      rw [ha0, hb0]; simp only [Option.some.injEq] at hy ⊢; exact ⟨_, rfl, by omega⟩
    · cases hy

theorem costSum_drop1 (c0 c1 : Nat × Bool → Option Nat) (i : Nat) :
    ∀ ls : List (Nat × Bool), (ls.map Prod.fst).Nodup →
    (∀ l ∈ ls, l.1 ≠ i → c1 l = c0 l) → (∀ l ∈ ls, l.1 = i → Drop1 (c1 l) (c0 l)) →
    Drop1 (costSum c1 ls) (costSum c0 ls)
  | [], _, _, _ => (drop0_refl _).drop1
  | l :: ls, hnd, hs, hi => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro y hy
    simp only [costSum] at hy ⊢
    split at hy
    · next a b ha hb =>
      simp only [Option.some.injEq] at hy
      by_cases hli : l.1 = i
      · have htail : costSum c1 ls = costSum c0 ls := by
          apply costSum_congr
          intro l' hl'
          apply hs l' (List.mem_cons_of_mem _ hl')
          intro h'; exact hnd.1 ⟨l', hl', by rw [h', hli]⟩
        obtain ⟨a0, ha0, hle⟩ := hi l (List.mem_cons_self ..) hli a ha
        rw [ha0, ← htail, hb]; exact ⟨_, rfl, by omega⟩
      · have ih := costSum_drop1 c0 c1 i ls hnd.2 (fun l' hl' => hs l' (List.mem_cons_of_mem _ hl'))
          (fun l' hl' => hi l' (List.mem_cons_of_mem _ hl'))
        obtain ⟨b0, hb0, hle⟩ := ih b hb
        rw [← hs l (List.mem_cons_self ..) hli, ha, hb0]; exact ⟨_, rfl, by omega⟩
    · cases hy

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

/-- The fewest moves term `j` of side `s` can still need. -/
def termCost (S : State) (s : Side) (free : Nat → Bool) (j : Nat) : Option Nat :=
  (costSum (sp.litCost S s free j) (sp.termAt s j)).map (S.tl s + ·)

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

/-- A term's cost when only controller `i` changed for side `s`, by at most one there. -/
theorem termCost_drop1 {S S' : State} {s : Side} {free : Nat → Bool} (i j : Nat)
    (hnd : ((sp.termAt s j).map Prod.fst).Nodup)
    (htl : S'.tl s = S.tl s)
    (hq : ∀ v, v ≠ i → S'.q v s = S.q v s) (hf : ∀ v, v ≠ i → S'.f v = S.f v)
    (hi : ∀ g, Drop1 (sp.litCost S' s free j (i, g)) (sp.litCost S s free j (i, g))) :
    Drop1 (sp.termCost S' s free j) (sp.termCost S s free j) := by
  have hs := costSum_drop1 (sp.litCost S s free j) (sp.litCost S' s free j) i (sp.termAt s j) hnd
    (fun l _ hl => sp.litCost_congr (hq l.1 hl) (hf l.1 hl))
    (fun l _ hl => by obtain ⟨v, g⟩ := l; simp only at hl; subst hl; exact hi g)
  intro y hy
  simp only [termCost, Option.map_eq_some_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, hle⟩ := hs a ha
  refine ⟨S.tl s + b, ?_, by rw [htl]; omega⟩
  simp [termCost, hb]

/-- The same when nothing of side `s`'s changed at controller `i` either. -/
theorem termCost_drop0 {S S' : State} {s : Side} {free : Nat → Bool} (i j : Nat)
    (htl : S.tl s ≤ S'.tl s)
    (hq : ∀ v, v ≠ i → S'.q v s = S.q v s) (hf : ∀ v, v ≠ i → S'.f v = S.f v)
    (hi : ∀ g, Drop0 (sp.litCost S' s free j (i, g)) (sp.litCost S s free j (i, g))) :
    Drop0 (sp.termCost S' s free j) (sp.termCost S s free j) := by
  have hs := costSum_drop0 (sp.litCost S s free j) (sp.litCost S' s free j) (sp.termAt s j)
    (fun l _ => by
      obtain ⟨v, g⟩ := l
      by_cases hv : v = i
      · subst hv; exact hi g
      · rw [sp.litCost_congr (hq v hv) (hf v hv)]; exact drop0_refl _)
  intro y hy
  simp only [termCost, Option.map_eq_some_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, hle⟩ := hs a ha
  refine ⟨S.tl s + b, ?_, by omega⟩
  simp [termCost, hb]

theorem termCost_congr {S S' : State} {s : Side} {free : Nat → Bool} (j : Nat)
    (hq : ∀ v, S'.q v s = S.q v s) (hf : ∀ v, S'.f v = S.f v) (htl : S'.tl s = S.tl s) :
    sp.termCost S' s free j = sp.termCost S s free j := by
  unfold termCost
  rw [htl, costSum_congr (sp.litCost S s free j) (sp.litCost S' s free j) _
    (fun l _ => sp.litCost_congr (hq l.1) (hf l.1))]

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

/-- **Each move of the side to move lowers each of its terms' counts by at most one**, unless it
    stops a queen on an exit the other side's pawn guards. It needs three facts about the position:
    the terms name each controller at most once, no queen's route is longer than the detour, and
    none of the other side's queens left by eT before its pawn was set. -/
theorem termCost_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    (hnd : ∀ j, ((sp.termAt S.turn j).map Prod.fst).Nodup)
    (hroute : ∀ i x g p n j, S.q i S.turn = .route x g p n j → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n j, S.q i S.turn.opp = .route x g p n j → x = .T → 1 ≤ S.f i)
    (hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g)
    {free : Nat → Bool} (j : Nat) :
    Drop1 (sp.termCost S' S.turn free j) (sp.termCost S S.turn free j) := by
  cases hm with
  | tick r hR hr =>
    rw [sp.termCost_congr j (fun _ => rfl) (fun _ => rfl) rfl]; exact (drop0_refl _).drop1
  | altar htl hc =>
    have hcs : costSum (sp.litCost (S.next.setTl S.turn (S.tl S.turn - 1)) S.turn free j)
        (sp.termAt S.turn j) = costSum (sp.litCost S S.turn free j) (sp.termAt S.turn j) :=
      costSum_congr _ _ _ (fun l _ => sp.litCost_congr rfl rfl)
    intro y hy
    simp only [termCost, hcs, Option.map_eq_some_iff] at hy ⊢
    obtain ⟨a, ha, hy⟩ := hy
    refine ⟨S.tl S.turn + a, ⟨a, ha, rfl⟩, ?_⟩
    simp at hy; omega
  | on i x g' p n jj hi hq hp =>
    refine sp.termCost_drop1 i j (hnd j) rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_)
    simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
    rw [sp.fromHome_congr (S := S) rfl, hq]
    exact qCost_on hp
  | arrive i x g' p n jj jj' hi hq hp hp' hl hw hne =>
    refine sp.termCost_drop1 i j (hnd j) rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_)
    simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
    rw [sp.fromHome_congr (S := S) rfl, hq]
    exact qCost_arrive hp hp'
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
      apply sp.termCost_drop0 i j (by rw [htl'']; exact Nat.le_refl _)
        (fun v hv => by rw [hq'']; simp [hv]) (fun v _ => hf'' v)
      intro g
      have : sp.litCost S'' S.turn free j (i, g) = none := by simp [litCost, hq'', qCost]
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
    refine sp.termCost_drop0 i j ?_ ?_ ?_ ?_
    · simp
    · intro v hv; simp [hv]
    · intro v _; rfl
    · intro g
      have : sp.litCost ((S.next.setQ i S.turn .onE).setR S.turn (some (sp.L - 1))) S.turn free j
          (i, g) = none := by simp [litCost, qCost]
      rw [this]; exact drop0_none _
  | launch i x g' need hi hq hs hx hw =>
    have hg := hstop i x g' rfl
    refine sp.termCost_drop1 i j (hnd j) rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_)
    simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
    rw [sp.fromHome_congr (S := S) rfl, hq]
    apply qCost_launch
    intro hgg; subst hgg; exact sp.fromHome_launch hx hg
  | set i hi ho hp hf =>
    refine sp.termCost_drop1 i j (hnd j) rfl (fun _ _ => rfl) (fun v hv => by simp [hv]) (fun g => ?_)
    simp only [litCost]
    apply qCost_mono
    intro y hy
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
  | back i x g' p n jj hi hq hp hl =>
    refine sp.termCost_drop1 i j (hnd j) rfl (fun v hv => by simp [hv]) (fun _ _ => rfl) (fun g => ?_)
    simp only [litCost, State.setQ_q, and_self, ite_true, State.next_q]
    rw [sp.fromHome_congr (S := S) rfl, hq]
    apply qCost_back hp
    intro y hy
    have := sp.fromHome_ge hy
    have := hroute i x g' p n jj hq
    omega
  | wait hl ho =>
    rw [sp.termCost_congr j (fun _ => rfl) (fun _ => rfl) rfl]; exact (drop0_refl _).drop1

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
theorem needs_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    (hnd : ∀ j, ((sp.termAt S.turn j).map Prod.fst).Nodup)
    (hroute : ∀ i x g p n j, S.q i S.turn = .route x g p n j → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n j, S.q i S.turn.opp = .route x g p n j → x = .T → 1 ≤ S.f i)
    (hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g)
    {free : Nat → Bool} {m : Nat} (h : sp.NeedsGE S S.turn free (m + 1)) :
    sp.NeedsGE S' S.turn free m :=
  sp.needs_of_drop (sp.clockLeast_step hm) (sp.termCost_step hm hnd hroute hxT hstop) h

theorem NeedsGE.mono {S : State} {s : Side} {free : Nat → Bool} {m m' : Nat}
    (h : sp.NeedsGE S s free m) (hm : m' ≤ m) : sp.NeedsGE S s free m' :=
  ⟨Nat.le_trans hm h.1, fun j hj c hc => Nat.le_trans hm (h.2 j hj c hc)⟩

/-- The count looks only at side `s`'s queens, the pawns, its altar and its clock. -/
theorem needs_congr {S S2 : State} {s : Side} {free : Nat → Bool} {m : Nat}
    (hq : ∀ v, S2.q v s = S.q v s) (hf : ∀ v, S2.f v = S.f v) (htl : S2.tl s = S.tl s)
    (hR : S2.R s = S.R s) (h : sp.NeedsGE S s free m) : sp.NeedsGE S2 s free m :=
  sp.needs_of_drop0 (by simp [clockLeast, hR])
    (fun j => by rw [sp.termCost_congr j hq hf htl]; exact drop0_refl _) h

/-- Taking a queen of side `s`'s never lowers its count. -/
theorem needs_kill {S S2 : State} {s : Side} {free : Nat → Bool} {m : Nat} (i : Nat)
    (hq : ∀ v, v ≠ i → S2.q v s = S.q v s) (hqi : S2.q i s = .dead)
    (hf : ∀ v, v ≠ i → S2.f v = S.f v) (htl : S2.tl s = S.tl s) (hR : S2.R s = S.R s)
    (h : sp.NeedsGE S s free m) : sp.NeedsGE S2 s free m := by
  refine sp.needs_of_drop0 (by simp [clockLeast, hR]) (fun j => ?_) h
  refine sp.termCost_drop0 i j (by rw [htl]; exact Nat.le_refl _) hq hf (fun g => ?_)
  have : sp.litCost S2 s free j (i, g) = none := by simp [litCost, hqi, qCost]
  rw [this]; exact drop0_none _

theorem costSum_zero (c : Nat × Bool → Option Nat) :
    ∀ ls : List (Nat × Bool), (∀ l ∈ ls, c l = some 0) → costSum c ls = some 0
  | [], _ => rfl
  | l :: ls, h => by
    simp only [costSum, h l (List.mem_cons_self ..),
      costSum_zero c ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]

/-- A complete term costs only what is left of the altar. -/
theorem complete_cost {S : State} {s : Side} {free : Nat → Bool} (hc : sp.complete S s = true) :
    ∃ j, j < (sp.terms s).length ∧ sp.termCost S s free j = some (S.tl s) := by
  unfold complete at hc
  simp only [List.any_eq_true, termIdx, List.mem_range, List.all_eq_true] at hc
  obtain ⟨j, hj, hall⟩ := hc
  refine ⟨j, hj, ?_⟩
  have : costSum (sp.litCost S s free j) (sp.termAt s j) = some 0 := by
    apply costSum_zero
    intro ⟨v, g⟩ hl
    have h := hall (v, g) hl
    simp only [litCost]
    unfold arrivedAt at h
    split at h
    · next x g' p n jj hq =>
      rw [hq]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      obtain ⟨⟨hpn, hjj⟩, hg⟩ := h
      simp [qCost, hpn, hg, hjj]
    · cases h
  simp [termCost, this]

/-- A move of a side that needs two moves or more does not mate, and leaves it its altar. -/
theorem mv_not_mated {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) {free : Nat → Bool}
    (h : sp.NeedsGE S S.turn free 2) (htl : 0 < S.tl S.turn) :
    mated S' = false ∧ 0 < S'.tl S.turn := by
  have hR0 : ∀ r, S.R S.turn = some r → 2 ≤ r := fun r hr => by
    have := h.1; simp [clockLeast, hr] at this; omega
  have hturn : S'.turn.opp = S.turn := by rw [sp.mv_turn hm]; simp
  have hRS : S'.R S.turn ≠ some 0 ∧ 0 < S'.tl S.turn := by
    cases hm with
    | tick r hR hr => have := hR0 r hR; simp; omega
    | altar htl' hc =>
      obtain ⟨j, hj, hcost⟩ := sp.complete_cost (free := free) hc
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

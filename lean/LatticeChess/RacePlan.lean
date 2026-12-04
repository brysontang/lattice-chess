/-
  Lattice Chess N×N — The race game: the winner's attack, move by move
  ====================================================================
  `termPlan` (Race.lean) counts the moves the winner's target term still needs and lists its
  literals at home and its queens on their way. Here it is put in closed form (`termPlan_eq`), so
  that the proof that the strategy wins (docs/PSPACE-PLAN.md, item 9) can follow one queen's move
  at a time: what each list holds (`mem_home`, `mem_away`), what the plan depends on
  (`termPlan_congr`), how one queen's move changes the count (`plan_change`), and the strategy's
  next move along its target (`pick_next`) and its other choices (`sigma_target`, `sigma_altar`).
-/
import LatticeChess.RaceClock

namespace LatticeChess.Race

/-- The queen on her way that `termPlan` lists. -/
def awayEntry (S : State) (s : Side) (l : Nat × Bool) : Option Nat :=
  match S.q l.1 s with
  | .route _ _ p n _ => if p < n then some l.1 else none
  | _ => none

namespace Spec

variable (sp : Spec)

/-- The exit a queen of side `s`'s at home leaves by to carry `(v, g)`, as `termPlan` picks it:
    `none` if it is shut in or no exit carries that sign now. -/
def homeExit (S : State) (s : Side) (v : Nat) (g : Bool) : Option Exit :=
  if shut S v s then none
  else if sp.owner v = s then (if g && decide (S.f v ≥ 1) then some .P else none)
  else if !g && S.f v == 0 then some .F
  else if S.f v == 1 then some .T
  else none

/-- The moves a route by exit `x` with sign `g` takes: one more by the detour. -/
def exitCost (x : Exit) (g : Bool) : Nat := if !g && x == Exit.T then sp.t + 1 else sp.t

/-- What literal `l` of term `j` adds to side `s`'s attack (`termPlan`'s count). -/
def planLit (S : State) (s : Side) (j : Nat) (l : Nat × Bool) : Option Nat :=
  match S.q l.1 s with
  | .route _ g' p n jj => if g' != l.2 || (p == n && jj != some j) then none else some (n - p)
  | .home => (sp.homeExit S s l.1 l.2).map (sp.exitCost · l.2)
  | _ => none

/-- The literal at home that `termPlan` lists. -/
def homeEntry (S : State) (s : Side) (l : Nat × Bool) : Option Home :=
  match S.q l.1 s with
  | .home => (sp.homeExit S s l.1 l.2).map (Home.mk l.1 l.2)
  | _ => none

theorem foldlM_plan (S : State) (s : Side) (j : Nat) (F : Plan → Nat × Bool → Option Plan)
    (hF : ∀ pl l, F pl l = (sp.planLit S s j l).map fun c =>
      { pl with r := pl.r + c, home := pl.home ++ (sp.homeEntry S s l).toList,
                away := pl.away ++ (awayEntry S s l).toList }) :
    ∀ (ls : List (Nat × Bool)) (pl : Plan), ls.foldlM F pl =
      (costSum (sp.planLit S s j) ls).map fun c =>
        { pl with r := pl.r + c, home := pl.home ++ ls.filterMap (sp.homeEntry S s),
                  away := pl.away ++ ls.filterMap (awayEntry S s) }
  | [], pl => by simp [costSum]
  | l :: ls, pl => by
    simp only [List.foldlM_cons, hF, costSum]
    cases hl : sp.planLit S s j l with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [foldlM_plan S s j F hF ls]
      cases hc : costSum (sp.planLit S s j) ls with
      | none => simp
      | some b =>
        simp only [Option.map_some, Option.some.injEq, List.filterMap_cons]
        cases hh : sp.homeEntry S s l <;> cases ha : awayEntry S s l <;>
          simp [Nat.add_assoc]

/-- **`termPlan` in closed form**: the count is the altar's moves plus each literal's
    `planLit`, the literals at home and the queens on their way in the term's order. -/
theorem termPlan_eq (S : State) (s : Side) (j : Nat) :
    sp.termPlan S s j = (costSum (sp.planLit S s j) (sp.termAt s j)).map fun c =>
      { j, r := S.tl s + c, home := (sp.termAt s j).filterMap (sp.homeEntry S s),
        away := (sp.termAt s j).filterMap (awayEntry S s) } := by
  unfold termPlan
  rw [sp.foldlM_plan S s j _ ?_ (sp.termAt s j)]
  · simp
  · intro pl ⟨v, g⟩
    obtain ⟨j0, r0, h0, a0⟩ := pl
    cases hq : S.q v s with
    | route x g' p n jj =>
      simp only [hq, planLit, homeEntry, awayEntry]
      split
      · simp
      · split <;> simp
    | home =>
      simp only [hq, planLit, homeEntry, awayEntry, homeExit]
      by_cases hs : shut S v s = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ite_false]
        repeat' split
        all_goals simp_all [exitCost]
    | dead => simp [hq, planLit, homeEntry, awayEntry]
    | onE => simp [hq, planLit, homeEntry, awayEntry]
    | across => simp [hq, planLit, homeEntry, awayEntry]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem costSum_le (c : Nat × Bool → Option Nat) :
    ∀ (ls : List (Nat × Bool)) (b : Nat), costSum c ls = some b → ∀ l ∈ ls, ∃ a, c l = some a ∧ a ≤ b
  | [], _, _, l, hl => by cases hl
  | l0 :: ls, b, h, l, hl => by
    simp only [costSum] at h
    split at h
    · next a b' ha hb =>
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨a, ha, by omega⟩
      · obtain ⟨a', ha', hle⟩ := costSum_le c ls b' hb l hl
        exact ⟨a', ha', by omega⟩
    · cases h

theorem costSum_isSome (c : Nat × Bool → Option Nat) :
    ∀ (ls : List (Nat × Bool)), (∀ l ∈ ls, (c l).isSome) → (costSum c ls).isSome
  | [], _ => rfl
  | l :: ls, h => by
    have ih := costSum_isSome c ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h l (List.mem_cons_self ..))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ih
    simp [costSum, ha, hb]

/-- Changing one literal's cost from `a` to `a'` changes the sum by as much. -/
theorem costSum_swap (c0 c1 : Nat × Bool → Option Nat) (l0 : Nat × Bool) (a a' : Nat)
    (h0 : c0 l0 = some a) (h1 : c1 l0 = some a') :
    ∀ (ls : List (Nat × Bool)), (ls.map Prod.fst).Nodup → l0 ∈ ls →
      (∀ l ∈ ls, l.1 ≠ l0.1 → c1 l = c0 l) →
      ∀ B, costSum c0 ls = some B → a ≤ B ∧ costSum c1 ls = some (B - a + a')
  | [], _, hl, _, _, _ => by cases hl
  | l :: ls, hnd, hl, hs, B, hB => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [costSum] at hB ⊢
    split at hB
    · next x y hx hy =>
      simp only [Option.some.injEq] at hB; subst hB
      by_cases hll : l.1 = l0.1
      · have hl0 : l0 = l := by
          rcases List.mem_cons.mp hl with h | h
          · exact h
          · exact absurd ⟨l0, h, hll.symm⟩ hnd.1
        subst hl0
        have htail : costSum c1 ls = costSum c0 ls := by
          apply costSum_congr
          intro l' hl'
          apply hs l' (List.mem_cons_of_mem _ hl')
          intro h'; exact hnd.1 ⟨l', hl', h'⟩
        rw [h0] at hx; cases hx
        rw [h1, htail, hy]
        exact ⟨by omega, by simp; omega⟩
      · have hl' : l0 ∈ ls := by
          rcases List.mem_cons.mp hl with h | h
          · exact absurd (by rw [h]) hll
          · exact h
        obtain ⟨hle, ih⟩ := costSum_swap c0 c1 l0 a a' h0 h1 ls hnd.2 hl'
          (fun l' hl'' => hs l' (List.mem_cons_of_mem _ hl'')) y hy
        rw [hs l (List.mem_cons_self ..) hll, hx, ih]
        exact ⟨by omega, by simp; omega⟩
    · cases hB

theorem termPlan_some {S : State} {s : Side} {j : Nat} {pl : Plan} (h : sp.termPlan S s j = some pl) :
    ∃ c, costSum (sp.planLit S s j) (sp.termAt s j) = some c ∧ pl.j = j ∧ pl.r = S.tl s + c ∧
      pl.home = (sp.termAt s j).filterMap (sp.homeEntry S s) ∧
      pl.away = (sp.termAt s j).filterMap (awayEntry S s) := by
  rw [termPlan_eq, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, rfl, rfl, rfl, rfl⟩

theorem homeEntry_eq_some {S : State} {s : Side} {l : Nat × Bool} {h : Home} :
    sp.homeEntry S s l = some h ↔
      S.q l.1 s = .home ∧ sp.homeExit S s l.1 l.2 = some h.x ∧ h.v = l.1 ∧ h.g = l.2 := by
  unfold homeEntry
  cases hq : S.q l.1 s <;> simp
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl, rfl⟩
  · rintro ⟨hx, h1, h2⟩; exact ⟨h.x, hx, by cases h; simp_all⟩

theorem awayEntry_eq_some {S : State} {s : Side} {l : Nat × Bool} {v : Nat} :
    awayEntry S s l = some v ↔
      v = l.1 ∧ ∃ x g p n jj, S.q l.1 s = .route x g p n jj ∧ p < n := by
  unfold awayEntry
  constructor
  · intro h
    cases hq : S.q l.1 s with
    | route x g p n jj =>
      rw [hq] at h; simp only at h
      split at h
      · simp only [Option.some.injEq] at h; exact ⟨h.symm, x, g, p, n, jj, rfl, by assumption⟩
      · cases h
    | _ => rw [hq] at h; cases h
  · rintro ⟨rfl, x, g, p, n, jj, hq, hp⟩
    rw [hq]; simp [hp]

/-- A literal at home in the plan: its queen is home, and leaves by the plan's exit. -/
theorem mem_home {S : State} {s : Side} {j : Nat} {pl : Plan} (hpl : sp.termPlan S s j = some pl)
    {h : Home} : h ∈ pl.home ↔
      (h.v, h.g) ∈ sp.termAt s j ∧ S.q h.v s = .home ∧ sp.homeExit S s h.v h.g = some h.x := by
  obtain ⟨c, -, -, -, hh, -⟩ := sp.termPlan_some hpl
  rw [hh, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨hq, hx, hv, hg⟩ := sp.homeEntry_eq_some.mp he
    rw [hv, hg]; exact ⟨hl, hq, hx⟩
  · rintro ⟨hl, hq, hx⟩
    exact ⟨_, hl, sp.homeEntry_eq_some.mpr ⟨hq, hx, rfl, rfl⟩⟩

/-- A queen on her way in the plan. -/
theorem mem_away {S : State} {s : Side} {j : Nat} {pl : Plan} (hpl : sp.termPlan S s j = some pl)
    {v : Nat} : v ∈ pl.away ↔
      ∃ g, (v, g) ∈ sp.termAt s j ∧ ∃ x g' p n jj, S.q v s = .route x g' p n jj ∧ p < n := by
  obtain ⟨c, -, -, -, -, ha⟩ := sp.termPlan_some hpl
  rw [ha, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨rfl, hr⟩ := awayEntry_eq_some.mp he
    exact ⟨l.2, hl, hr⟩
  · rintro ⟨g, hl, hr⟩
    exact ⟨_, hl, awayEntry_eq_some.mpr ⟨rfl, hr⟩⟩

/-- Every literal of a plan has a finite cost there. -/
theorem planLit_of_plan {S : State} {s : Side} {j : Nat} {pl : Plan}
    (hpl : sp.termPlan S s j = some pl) {l : Nat × Bool} (hl : l ∈ sp.termAt s j) :
    ∃ a, sp.planLit S s j l = some a := by
  obtain ⟨c, hc, -⟩ := sp.termPlan_some hpl
  obtain ⟨a, ha, -⟩ := costSum_le _ _ c hc l hl
  exact ⟨a, ha⟩

/-- **The plan sees only the side's own queens of the term and how they can leave home.** -/
theorem termPlan_congr {S S' : State} {s : Side} {j : Nat}
    (hq : ∀ l ∈ sp.termAt s j, S'.q l.1 s = S.q l.1 s)
    (hx : ∀ l ∈ sp.termAt s j, S.q l.1 s = .home → sp.homeExit S' s l.1 l.2 = sp.homeExit S s l.1 l.2)
    (htl : S'.tl s = S.tl s) : sp.termPlan S' s j = sp.termPlan S s j := by
  have hlit : ∀ l ∈ sp.termAt s j, sp.planLit S' s j l = sp.planLit S s j l := by
    intro l hl
    unfold planLit; rw [hq l hl]
    cases h : S.q l.1 s with
    | home => simp [hx l hl h]
    | _ => simp
  have hhome : (sp.termAt s j).filterMap (sp.homeEntry S' s) =
      (sp.termAt s j).filterMap (sp.homeEntry S s) := by
    apply filterMap_congr'
    intro l hl
    unfold homeEntry; rw [hq l hl]
    cases h : S.q l.1 s with
    | home => simp [hx l hl h]
    | _ => simp
  have haway : (sp.termAt s j).filterMap (awayEntry S' s) =
      (sp.termAt s j).filterMap (awayEntry S s) := by
    apply filterMap_congr'
    intro l hl
    unfold awayEntry; rw [hq l hl]
  rw [termPlan_eq, termPlan_eq, costSum_congr _ _ _ hlit, hhome, haway, htl]

/-! ## The literal sent out first -/

theorem foldl_min {α : Type} (rk : α → Nat) (F : Option α → α → Option α)
    (hF : ∀ init h, ∃ b', F init h = some b' ∧ rk b' ≤ rk h ∧ (∀ b, init = some b → rk b' ≤ rk b) ∧
      (b' = h ∨ init = some b')) :
    ∀ (xs : List α) (init : Option α) (l : α), xs.foldl F init = some l →
      (l ∈ xs ∨ init = some l) ∧ (∀ l' ∈ xs, rk l ≤ rk l') ∧ (∀ b, init = some b → rk l ≤ rk b)
  | [], init, l, h => by
    simp only [List.foldl_nil] at h; subst h
    exact ⟨Or.inr rfl, (fun _ h => by cases h), (fun b hb => by cases hb; exact Nat.le_refl _)⟩
  | x :: xs, init, l, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨b', hb', hx, hinit, hor⟩ := hF init x
    rw [hb'] at h
    obtain ⟨hmem, hle, hle'⟩ := foldl_min rk F hF xs (some b') l h
    have hlb := hle' b' rfl
    refine ⟨?_, ?_, ?_⟩
    · rcases hmem with hm | hm
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · cases hm
        rcases hor with rfl | hor
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hor
    · intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · omega
      · exact hle l' hl'
    · intro b hb; have := hinit b hb; omega

theorem foldl_isSome {α : Type} (F : Option α → α → Option α) (hF : ∀ init h, (F init h).isSome) :
    ∀ (xs : List α) (init : Option α), xs ≠ [] → (xs.foldl F init).isSome
  | [], _, h => absurd rfl h
  | [x], init, _ => by simp [hF]
  | x :: y :: xs, init, _ => by
    simp only [List.foldl_cons]
    exact foldl_isSome F hF (y :: xs) _ (by simp)

/-- `firstHome`'s step. -/
def firstHomeF (S : State) (s : Side) (best : Option Home) (l : Home) : Option Home :=
  match best with
  | none => some l
  | some b =>
    if sp.rank S s l < sp.rank S s b || (sp.rank S s l == sp.rank S s b && l.v < b.v) then some l
    else some b

theorem firstHome_eq (S : State) (s : Side) (home : List Home) :
    sp.firstHome S s home = home.foldl (sp.firstHomeF S s) none := rfl

theorem firstHome_step (S : State) (s : Side) (init : Option Home) (h : Home) :
    ∃ b', sp.firstHomeF S s init h = some b' ∧ sp.rank S s b' ≤ sp.rank S s h ∧
      (∀ b, init = some b → sp.rank S s b' ≤ sp.rank S s b) ∧ (b' = h ∨ init = some b') := by
  cases init with
  | none => exact ⟨h, rfl, Nat.le_refl _, (fun _ hb => by cases hb), Or.inl rfl⟩
  | some b =>
    by_cases hc : (sp.rank S s h < sp.rank S s b || (sp.rank S s h == sp.rank S s b && h.v < b.v)) = true
    · refine ⟨h, by simp only [firstHomeF, hc, ite_true], Nat.le_refl _, fun b0 hb0 => ?_, Or.inl rfl⟩
      cases hb0
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
      omega
    · refine ⟨b, by simp only [firstHomeF, hc]; rfl, ?_, (fun b0 hb0 => by cases hb0; exact Nat.le_refl _), Or.inr rfl⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
        not_and] at hc
      omega

/-- The literal sent out first is one of least rank. -/
theorem firstHome_spec {S : State} {s : Side} {home : List Home} {l : Home}
    (h : sp.firstHome S s home = some l) :
    l ∈ home ∧ ∀ l' ∈ home, sp.rank S s l ≤ sp.rank S s l' := by
  rw [firstHome_eq] at h
  obtain ⟨hm, hle, -⟩ := foldl_min (sp.rank S s) _ (sp.firstHome_step S s) home none l h
  exact ⟨hm.resolve_right (by simp), hle⟩

theorem firstHome_isSome {S : State} {s : Side} {home : List Home} (h : home ≠ []) :
    (sp.firstHome S s home).isSome := by
  rw [firstHome_eq]
  apply foldl_isSome _ _ home none h
  intro init x
  obtain ⟨b', hb', -⟩ := sp.firstHome_step S s init x
  rw [hb']; rfl

theorem rank_le_one {S : State} {s : Side} {l : Home} :
    sp.rank S s l ≤ 1 ↔ blockable S s l = true := by
  unfold rank danger
  cases hb : blockable S s l <;> simp
  split <;> omega

/-! ## The winner's moves along its attack -/

theorem on_mem {S : State} {i : Nat} {x : Exit} {g : Bool} {p n : Nat} {jj : Option Nat}
    (hi : i < sp.nc) (hq : S.q i S.turn = .route x g p n jj) (hp : p + 1 < n) :
    (Kind.on i, S.next.setQ i S.turn (.route x g (p + 1) n jj)) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))
  simp [hq, hp, show p < n by omega]

theorem arrive_mem {S : State} {i : Nat} {x : Exit} {g : Bool} {p n : Nat} {jj : Option Nat}
    {j : Nat} (hi : i < sp.nc) (hT : S.turn = sp.winner) (hq : S.q i S.turn = .route x g p n jj)
    (hp : p < n) (hp' : ¬ p + 1 < n) (hj : j ∈ sp.termsOf S.turn i g) :
    (Kind.arrive i (some j), S.next.setQ i S.turn (.route x g n n (some j))) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))
  have hl : S.turn ≠ sp.loser := by rw [hT]; simp [loser]
  simp only [hq, hp, hp', ite_true, ite_false, hl]
  exact List.mem_map.mpr ⟨j, hj, rfl⟩

theorem launch_mem {S : State} {i : Nat} {x : Exit} {g : Bool} {need : Nat} (hi : i < sp.nc)
    (hT : S.turn = sp.winner) (hq : S.q i S.turn = .home) (hs : shut S i S.turn = false)
    (hx : sp.ExitOK S.turn i (S.f i) x g need) (hg : ¬ sp.Guarded S.turn i (S.f i) x g)
    (hu : sp.termsOf S.turn i g ≠ []) :
    (Kind.launch i x g, S.next.setQ i S.turn (.route x g 1 need none)) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
  have hu' : (sp.termsOf S.turn i g).isEmpty = false := by
    cases h : sp.termsOf S.turn i g with
    | nil => exact absurd h hu
    | cons => rfl
  unfold ExitOK at hx; unfold Guarded at hg
  rcases hx with ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ |
    ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩
  · rw [hT] at hq hs ho hu; simp [hq, hs, ho, hf, hT, hu, loser]
  · rw [hT] at hq hs ho hu; simp [hq, hs, ho, hf, hT, hu, loser]
  · exact absurd ⟨ho, Or.inl ⟨hf, rfl, rfl⟩⟩ hg
  · rw [hT] at hq hs ho hu; simp [hq, hs, ho, hf, hT, hu, loser]
  · rw [hT] at hq hs ho hu; simp [hq, hs, ho, hf, hT, hu, loser]
  · exact absurd ⟨ho, Or.inr ⟨hf, rfl, rfl⟩⟩ hg

/-! ## The strategy along its target -/

/-- The strategy's clock move, when it starts one (`clock` in `sigma`). -/
def clockOpt (S : State) : Option (Kind × State) :=
  if S.R S.turn = none then
    match (sp.moves S).find? (fun m => isQxE m.1) with
    | some m => some m
    | none =>
      match (sp.ctrls.filter fun i => S.q i S.turn == .home && sp.clockOK i S.turn &&
          S.q i S.turn.opp != .home && S.q i S.turn.opp != .onE).head? with
      | some i => (sp.moves S).find? (fun m => m.1 == .clock i)
      | none => none
  else none

theorem sigma_target {S : State} {j : Nat} (hR : S.R S.turn = none)
    (hc : sp.complete S S.turn = false)
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = none) (htg : S.tg = some j) :
    sp.sigma S = match sp.termPlan S S.turn j with
      | some pl =>
        if decide (pl.r < sp.L) || (sp.clockOpt S).isNone then
          match (sp.moves S).find? (fun m => sp.nextKind S S.turn pl m.1) with
          | some m => some m
          | none => sp.clockOpt S
        else sp.clockOpt S
      | none => sp.clockOpt S := by
  unfold sigma clockOpt
  simp only [hR, hc, hp, htg, reduceCtorEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem sigma_altar {S : State} (hR : S.R S.turn = none) (htl : 1 < S.tl S.turn)
    (hc : sp.complete S S.turn = true)
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = none) :
    sp.sigma S = (sp.moves S).find? (fun m => m.1 == .altar) := by
  unfold sigma
  simp [hR, hc, hp, show S.tl S.turn ≠ 1 by omega, show 0 < S.tl S.turn by omega]

/-! ## The winner's next move along its target -/

/-- A queen at home with an exit in the plan can leave by it, at the plan's cost. -/
theorem homeExit_ok {S : State} {s : Side} {v : Nat} {g : Bool} {x : Exit}
    (h : sp.homeExit S s v g = some x) :
    shut S v s = false ∧ sp.ExitOK s v (S.f v) x g (sp.exitCost x g) ∧
      ¬ sp.Guarded s v (S.f v) x g := by
  unfold homeExit at h
  by_cases hs : shut S v s = true
  · simp [hs] at h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨by simpa using hs, ?_⟩
    unfold ExitOK Guarded exitCost
    by_cases ho : sp.owner v = s
    · simp only [ho, ↓reduceIte] at h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hf⟩ := hg
        cases h
        simp [ho, hf]
      · cases h
    · simp only [ho, ↓reduceIte] at h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
        obtain ⟨rfl, hf⟩ := hg
        cases h
        simp [ho, hf]
      · split at h
        · next hg hf =>
          simp only [beq_iff_eq] at hf
          cases h
          cases g <;> simp [ho, hf]
        · cases h

theorem exitOK_need {s : Side} {i f : Nat} {x : Exit} {g : Bool} {need : Nat}
    (h : sp.ExitOK s i f x g need) : need = sp.exitCost x g := by
  unfold ExitOK at h; unfold exitCost
  rcases h with ⟨-, -, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩ |
    ⟨-, -, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩ <;> simp

theorem mem_termsOf {s : Side} {j v : Nat} {g : Bool} (hj : j < (sp.terms s).length)
    (h : (v, g) ∈ sp.termAt s j) : j ∈ sp.termsOf s v g := by
  simp only [termsOf, termIdx, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨hj, by simpa using h⟩

/-- The move that takes a queen of the plan on its way one stop further, as `nextKind` names it. -/
theorem pick_onward {S : State} {j : Nat} {pl : Plan} (hT : S.turn = sp.winner)
    (hpl : sp.termPlan S S.turn j = some pl) (hj : j < (sp.terms S.turn).length)
    (hnc : ∀ l ∈ sp.termAt S.turn j, l.1 < sp.nc) {v : Nat} (hv : v ∈ pl.away) :
    ∃ x g p n jj, S.q v S.turn = .route x g p n jj ∧ (v, g) ∈ sp.termAt S.turn j ∧ p < n ∧
      ∃ m, (sp.moves S).find?
          (fun m => (if p + 1 < n then (· == Kind.on v) else (· == Kind.arrive v (some j))) m.1) =
            some m ∧
        m.2 = S.next.setQ v S.turn (.route x g (p + 1) n (if p + 1 < n then jj else some j)) := by
  obtain ⟨g, hvg, x, g', p, n, jj, hq, hp⟩ := (sp.mem_away hpl).mp hv
  obtain ⟨a, ha⟩ := sp.planLit_of_plan hpl hvg
  have hg : g' = g := by
    unfold planLit at ha; simp only [hq] at ha
    split at ha
    · cases ha
    · next h => simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h
                exact Classical.byContradiction fun h' => h (Or.inl h')
  subst hg
  have hi := hnc _ hvg
  refine ⟨x, g', p, n, jj, hq, hvg, hp, ?_⟩
  by_cases hpn : p + 1 < n
  · have hmem := sp.on_mem hi hq hpn
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
      (sp.find_moves_isSome (p := fun k => (if p + 1 < n then (· == Kind.on v) else
        (· == Kind.arrive v (some j))) k) hmem (by simp [hpn]))
    refine ⟨m, hm, ?_⟩
    obtain ⟨hmv, hk⟩ := sp.find_moves hm
    obtain ⟨k, S'⟩ := m
    simp only [hpn, ↓reduceIte, beq_iff_eq] at hk; subst hk
    cases hmv with
    | on i x' g'' p' n' j' hi' hq' hp' => rw [hq] at hq'; cases hq'; simp [hpn]
  · have hmem := sp.arrive_mem hi hT hq hp hpn (sp.mem_termsOf hj hvg)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
      (sp.find_moves_isSome (p := fun k => (if p + 1 < n then (· == Kind.on v) else
        (· == Kind.arrive v (some j))) k) hmem (by simp [hpn]))
    refine ⟨m, hm, ?_⟩
    obtain ⟨hmv, hk⟩ := sp.find_moves hm
    obtain ⟨k, S'⟩ := m
    simp only [hpn, ↓reduceIte, beq_iff_eq] at hk; subst hk
    cases hmv with
    | arrive i x' g'' p' n' j' jj' hi' hq' hp' hp'' =>
      rw [hq] at hq'; cases hq'
      simp only [hpn, ↓reduceIte]
      congr 3
      omega

/-- **The winner's next move along its target**: it exists, and either sends out a literal at
    home of least rank (with no queen of the plan on a guarded exit), or takes a queen of the plan
    one stop further (one on a guarded exit, if there is one). -/
theorem pick_next {S : State} {j : Nat} {pl : Plan} (hT : S.turn = sp.winner)
    (hpl : sp.termPlan S S.turn j = some pl) (hj : j < (sp.terms S.turn).length)
    (hnc : ∀ l ∈ sp.termAt S.turn j, l.1 < sp.nc) (hne : pl.home ≠ [] ∨ pl.away ≠ []) :
    ∃ m, (sp.moves S).find? (fun m => sp.nextKind S S.turn pl m.1) = some m ∧
      ((∃ l ∈ pl.home, (∀ v ∈ pl.away, sp.owner v ≠ S.turn → sp.exposed S v = false) ∧
          (∀ l' ∈ pl.home, sp.rank S S.turn l ≤ sp.rank S S.turn l') ∧
          m = (.launch l.v l.x l.g,
            S.next.setQ l.v S.turn (.route l.x l.g 1 (sp.exitCost l.x l.g) none))) ∨
       (∃ v ∈ pl.away, ∃ x g p n jj, S.q v S.turn = .route x g p n jj ∧
          (v, g) ∈ sp.termAt S.turn j ∧ p < n ∧
          ((∃ u ∈ pl.away, sp.owner u ≠ S.turn ∧ sp.exposed S u = true) →
            sp.owner v ≠ S.turn ∧ sp.exposed S v = true) ∧
          (pl.home = [] ∨ ∃ u ∈ pl.away, sp.owner u ≠ S.turn ∧ sp.exposed S u = true) ∧
          m.2 = S.next.setQ v S.turn (.route x g (p + 1) n (if p + 1 < n then jj else some j)))) := by
  obtain ⟨c, -, hjj, -, -, -⟩ := sp.termPlan_some hpl
  -- the onward move, for a queen of the plan's on her way
  have hon : ∀ v ∈ pl.away,
      ((∃ u ∈ pl.away, sp.owner u ≠ S.turn ∧ sp.exposed S u = true) →
        sp.owner v ≠ S.turn ∧ sp.exposed S v = true) →
      ∃ m, (sp.moves S).find? (fun m => (match S.q v S.turn with
          | .route _ _ p n _ => if p + 1 < n then (· == Kind.on v) else (· == Kind.arrive v (some pl.j))
          | _ => fun _ => false) m.1) = some m ∧
        ∃ x g p n jj, S.q v S.turn = .route x g p n jj ∧ (v, g) ∈ sp.termAt S.turn j ∧ p < n ∧
          ((∃ u ∈ pl.away, sp.owner u ≠ S.turn ∧ sp.exposed S u = true) →
            sp.owner v ≠ S.turn ∧ sp.exposed S v = true) ∧
          m.2 = S.next.setQ v S.turn (.route x g (p + 1) n (if p + 1 < n then jj else some j)) := by
    intro v hv hex
    obtain ⟨x, g, p, n, jj, hq, hvg, hp, m, hm, hm2⟩ := sp.pick_onward hT hpl hj hnc hv
    refine ⟨m, ?_, x, g, p, n, jj, hq, hvg, hp, hex, hm2⟩
    rw [hq, hjj]; exact hm
  unfold nextKind
  -- the queens of the plan on a guarded exit
  generalize hE : pl.away.filter (fun v => sp.owner v != S.turn && sp.exposed S v) = E
  have hEmem : ∀ v, v ∈ E ↔ v ∈ pl.away ∧ sp.owner v ≠ S.turn ∧ sp.exposed S v = true := by
    intro v; rw [← hE]; simp [List.mem_filter]
  have honE : ∀ v, (E.head? <|> pl.away.head?) = some v →
      v ∈ pl.away ∧ ((∃ u ∈ pl.away, sp.owner u ≠ S.turn ∧ sp.exposed S u = true) →
        sp.owner v ≠ S.turn ∧ sp.exposed S v = true) := by
    intro v hv
    cases hEh : E.head? with
    | some w =>
      rw [hEh] at hv; have hv' : w = v := Option.some.inj hv; subst hv'
      have := (hEmem _).mp (List.mem_of_mem_head? hEh)
      exact ⟨this.1, fun _ => this.2⟩
    | none =>
      rw [hEh] at hv
      have hv' : pl.away.head? = some v := hv
      refine ⟨List.mem_of_mem_head? hv', fun ⟨u, hu, ho, he⟩ => ?_⟩
      have : u ∈ E := (hEmem u).mpr ⟨hu, ho, he⟩
      rw [List.head?_eq_none_iff] at hEh; subst hEh; cases this
  have hsomeE : (E.head? <|> pl.away.head?).isSome ∨ pl.away = [] := by
    cases ha : pl.away with
    | nil => exact Or.inr rfl
    | cons w ws => left; cases E.head? <;> simp
  cases hf : sp.firstHome S S.turn pl.home with
  | some l =>
    obtain ⟨hl, hmin⟩ := sp.firstHome_spec hf
    simp only
    by_cases hEe : E.isEmpty = true
    · -- send out the literal of least rank
      simp only [hEe, ↓reduceIte]
      obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hpl).mp hl
      obtain ⟨hs, hok, hng⟩ := sp.homeExit_ok hlx
      have hmem := sp.launch_mem (hnc _ hlt) hT hlq hs hok hng
        (by intro h; have := sp.mem_termsOf hj hlt; rw [h] at this; cases this)
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
        (sp.find_moves_isSome (p := (· == Kind.launch l.v l.x l.g)) hmem (by simp))
      refine ⟨m, hm, Or.inl ⟨l, hl, ?_, hmin, ?_⟩⟩
      · intro v hv ho
        cases he : sp.exposed S v
        · rfl
        · have : v ∈ E := (hEmem v).mpr ⟨hv, ho, he⟩
          rw [List.isEmpty_iff] at hEe; subst hEe; cases this
      · obtain ⟨hmv, hk⟩ := sp.find_moves (p := (· == Kind.launch l.v l.x l.g)) hm
        obtain ⟨k, S'⟩ := m
        simp only [beq_iff_eq] at hk; subst hk
        cases hmv with
        | launch i x g need hi hq hs' hx hw => rw [sp.exitOK_need hx]
    · simp only [hEe, Bool.false_eq_true, ↓reduceIte]
      have hEne : E ≠ [] := by intro h; rw [h] at hEe; exact hEe rfl
      obtain ⟨w, hw⟩ : ∃ w, (E.head? <|> pl.away.head?) = some w := by
        cases hEh : E.head? with
        | none => rw [List.head?_eq_none_iff] at hEh; exact absurd hEh hEne
        | some w => exact ⟨w, by simp⟩
      obtain ⟨hwa, hwex⟩ := honE w hw
      obtain ⟨m, hm, x, g, p, n, jj, hq, hvg, hp, hex, hm2⟩ := hon w hwa hwex
      obtain ⟨u, hu⟩ : ∃ u, u ∈ E := by
        cases hE' : E with
        | nil => exact absurd hE' hEne
        | cons u us => exact ⟨u, List.mem_cons_self ..⟩
      refine ⟨m, ?_, Or.inr ⟨w, hwa, x, g, p, n, jj, hq, hvg, hp, hex,
        Or.inr ⟨u, ((hEmem u).mp hu).1, ((hEmem u).mp hu).2⟩, hm2⟩⟩
      rw [hw]; exact hm
  | none =>
    simp only
    have hhome : pl.home = [] := by
      cases hh : pl.home with
      | nil => rfl
      | cons l ls =>
        have := sp.firstHome_isSome (S := S) (s := S.turn) (home := pl.home) (by rw [hh]; simp)
        rw [hf] at this; cases this
    have haway : pl.away ≠ [] := hne.resolve_left (by rw [hhome]; simp)
    obtain ⟨w, hw⟩ : ∃ w, (E.head? <|> pl.away.head?) = some w := by
      rcases hsomeE with h | h
      · exact Option.isSome_iff_exists.mp h
      · exact absurd h haway
    obtain ⟨hwa, hwex⟩ := honE w hw
    obtain ⟨m, hm, x, g, p, n, jj, hq, hvg, hp, hex, hm2⟩ := hon w hwa hwex
    refine ⟨m, ?_, Or.inr ⟨w, hwa, x, g, p, n, jj, hq, hvg, hp, hex, Or.inl hhome, hm2⟩⟩
    rw [hw]; exact hm

/-! ## How the plan changes -/

theorem homeExit_congr {S S' : State} {s : Side} {v : Nat} {g : Bool}
    (hs : shut S' v s = shut S v s) (hf : S'.f v = S.f v) :
    sp.homeExit S' s v g = sp.homeExit S s v g := by
  unfold homeExit; rw [hs, hf]

theorem shut_congr {S S' : State} {v : Nat} {s : Side}
    (hq : S'.q v s.opp = S.q v s.opp) (hf : S'.f v = S.f v) : shut S' v s = shut S v s := by
  unfold shut; rw [hq, hf]

theorem planLit_congr {S S' : State} {s : Side} {j : Nat} {l : Nat × Bool}
    (hq : S'.q l.1 s = S.q l.1 s)
    (hx : S.q l.1 s = .home → sp.homeExit S' s l.1 l.2 = sp.homeExit S s l.1 l.2) :
    sp.planLit S' s j l = sp.planLit S s j l := by
  unfold planLit; rw [hq]
  cases h : S.q l.1 s with
  | home => simp [hx h]
  | _ => rfl

theorem planLit_route {S : State} {s : Side} {j v : Nat} {g : Bool} {x : Exit} {g' : Bool}
    {p n : Nat} {jj : Option Nat} (hq : S.q v s = .route x g' p n jj) {a : Nat}
    (h : sp.planLit S s j (v, g) = some a) : g' = g ∧ (p = n → jj = some j) ∧ a = n - p := by
  unfold planLit at h; simp only [hq] at h
  split at h
  · cases h
  · next hc =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq, not_or,
      not_and, Decidable.not_not] at hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2, h.symm⟩

theorem planLit_home {S : State} {s : Side} {j v : Nat} {g : Bool} (hq : S.q v s = .home)
    {a : Nat} (h : sp.planLit S s j (v, g) = some a) :
    ∃ x, sp.homeExit S s v g = some x ∧ a = sp.exitCost x g := by
  unfold planLit at h; simp only [hq, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

/-- **One literal's cost changes from `a` to `a'`, and the plan's count with it.** -/
theorem plan_change {S S2 : State} {s : Side} {j : Nat} {pl : Plan} {v : Nat} {g : Bool}
    {a a' : Nat} (hpl : sp.termPlan S s j = some pl)
    (hnd : ((sp.termAt s j).map Prod.fst).Nodup) (hv : (v, g) ∈ sp.termAt s j)
    (hlit : ∀ l ∈ sp.termAt s j, l.1 ≠ v → sp.planLit S2 s j l = sp.planLit S s j l)
    (ha : sp.planLit S s j (v, g) = some a) (ha' : sp.planLit S2 s j (v, g) = some a')
    (htl : S2.tl s = S.tl s) :
    ∃ pl2, sp.termPlan S2 s j = some pl2 ∧ pl2.r + a = pl.r + a' := by
  obtain ⟨c, hc, -, hr, -, -⟩ := sp.termPlan_some hpl
  obtain ⟨hle, hc2⟩ := costSum_swap (sp.planLit S s j) (sp.planLit S2 s j) (v, g) a a' ha ha'
    (sp.termAt s j) hnd hv (fun l hl hne => hlit l hl hne) c hc
  rw [termPlan_eq, hc2]
  refine ⟨_, rfl, ?_⟩
  simp only [htl]; omega

/-- The same when only the altar's count changes. -/
theorem plan_tl {S S2 : State} {s : Side} {j : Nat} {pl : Plan}
    (hpl : sp.termPlan S s j = some pl)
    (hlit : ∀ l ∈ sp.termAt s j, sp.planLit S2 s j l = sp.planLit S s j l)
    (htl : S2.tl s + 1 = S.tl s) :
    ∃ pl2, sp.termPlan S2 s j = some pl2 ∧ pl2.r + 1 = pl.r := by
  obtain ⟨c, hc, -, hr, -, -⟩ := sp.termPlan_some hpl
  have hc2 : costSum (sp.planLit S2 s j) (sp.termAt s j) = some c := by
    rw [costSum_congr _ _ _ hlit]; exact hc
  rw [termPlan_eq, hc2]
  exact ⟨_, rfl, by simp only; omega⟩

end Spec

end LatticeChess.Race

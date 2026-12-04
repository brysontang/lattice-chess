/-
  Lattice Chess N×N — The race game: the push and stopped phases
  ==============================================================
  The phases of item 9's argument (docs/PSPACE-PLAN.md) before the winner's attack. At the loser's
  turn, every queen stands at home but those of the loser's the winner took, no clock runs, both
  altars are untouched, and each term of the loser's needs `L + 1` moves or more (`HomeInv`,
  `TermsGE`: `NeedsGE` without the clock, whose count is `L` here).

  * **The push phase** (`PushInv`): no queen has moved, the sides play the G₃ game on the pawns, no
    term of the loser's holds, and each push of the loser's leaves a term of the winner's holding or
    the winner winning the G₃ game. The strategy answers a push by attacking the first term of its
    own that holds, whose plan then needs `L - 1` moves (the attack's invariant, RaceAttack.lean),
    or else by the G₃ game's good push (`push_reply`); a stop on a guarded exit by taking the queen
    (`capture_home`), which ends the push phase; any other launch by a clock at her controller; and
    a clock by taking the queen on `E` (`qxE_reply`). It mates within twice `L` moves plus the
    unset pawns plus the controllers (`push_wins`).
  * **The stopped phase** (`StopInv`): the winner has taken a queen of the loser's and has a clock
    at her controller. The strategy takes each queen stopped on a guarded exit, takes the queen on
    `E`, and answers anything else by that clock (`clock_reply_home`, which wins by `clock_wins`,
    RaceClock.lean). It mates within `L` moves plus the loser's queens on the board
    (`stopped_wins`).

  `HypP` is what the phases need of the spec besides `Hyp`. Two facts are hypotheses of
  `push_wins`, left to the spec's encoding (RaceSpec.lean): a property `Reach` of the pawns that
  each round of the G₃ game keeps (`hreach`), and, at the pawns where the loser's push makes a term
  of the winner's hold, that at most one other queen of the term can be shut in, and harmlessly
  (`StartOK`, `hstart`), from which the attack starts with `BlockOK` (`blockOK_start`).
-/
import LatticeChess.RaceAttack

namespace LatticeChess.Race

theorem aliveN_le_k (S : State) (s : Side) : ∀ k, aliveN S s k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := aliveN_le_k S s k; simp only [aliveN]; split <;> omega

/-- Costs of `t` or more each, one more for each literal failing `P`, add up to the length times
    `t`, plus one if some literal fails. -/
theorem costSum_ge (c : Nat × Bool → Option Nat) (t : Nat) (P : Nat × Bool → Bool) :
    ∀ ls : List (Nat × Bool), (∀ l ∈ ls, ∀ a, c l = some a → t ≤ a ∧ (P l = false → t + 1 ≤ a)) →
    ∀ x, costSum c ls = some x → ls.length * t ≤ x ∧ (ls.all P = false → ls.length * t + 1 ≤ x)
  | [], _, x, h => by simp [costSum] at h; subst h; simp
  | l :: ls, hc, x, h => by
    simp only [costSum] at h
    split at h
    · next a b ha hb =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ih1, ih2⟩ := costSum_ge c t P ls (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')) b hb
      obtain ⟨h1, h2⟩ := hc l (List.mem_cons_self ..) a ha
      simp only [List.length_cons, Nat.succ_mul, List.all_cons, Bool.and_eq_false_iff]
      refine ⟨by omega, fun hf => ?_⟩
      rcases hf with hf | hf
      · have := h2 hf; omega
      · have := ih2 hf; omega
    · cases h

/-- Costs of exactly `t` each add up to the length times `t`. -/
theorem costSum_eq (c : Nat × Bool → Option Nat) (t : Nat) :
    ∀ ls : List (Nat × Bool), (∀ l ∈ ls, c l = some t) → costSum c ls = some (ls.length * t)
  | [], _ => by simp [costSum]
  | l :: ls, hc => by
    simp only [costSum, hc l (List.mem_cons_self ..),
      costSum_eq c t ls (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')), List.length_cons,
      Nat.succ_mul, Option.some.injEq]
    omega

namespace Spec

variable (sp : Spec)

/-- What the push and stopped phases need of the spec besides `Hyp`: an altar of one move or more,
    terms of exactly `k` literals, the winner's terms name its own controllers only positively, and
    the winner has a clock at each of its controllers. -/
structure HypP : Prop where
  c1 : 1 ≤ sp.c
  len : ∀ s j, j < (sp.terms s).length → (sp.termAt s j).length = sp.k
  ownNeg : ∀ j v, (v, false) ∈ sp.termAt sp.winner j → sp.owner v ≠ sp.winner
  clockX : ∀ i, sp.owner i = sp.winner → sp.clockOK i sp.winner = true

/-- Each of side `s`'s terms needs at least `m` moves (`NeedsGE` without the clock). -/
def TermsGE (S : State) (s : Side) (free : Nat → Bool) (m : Nat) : Prop :=
  ∀ j, j < (sp.terms s).length → ∀ c, sp.termCost S s free j = some c → m ≤ c

theorem terms_step {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (ht : 2 ≤ sp.t)
    (hroute : ∀ i x g p n j, S.q i S.turn = .route x g p n j → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n j, S.q i S.turn.opp = .route x g p n j → x = .T → 1 ≤ S.f i)
    (hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g)
    {free : Nat → Bool} {m : Nat} (h : sp.TermsGE S S.turn free (m + 1)) :
    sp.TermsGE S' S.turn free m := by
  intro j hj c hc
  obtain ⟨x, hx, hle⟩ := sp.termCost_step hm ht hroute hxT hstop j c hc
  have := h j hj x hx; omega

/-- A literal false at the pawns costs the detour or more from home, when no push is free. -/
theorem fromHome_false {S : State} {s : Side} {v : Nat} {g : Bool} {c : Nat}
    (h : sp.fromHome S s (fun _ => false) v g = some c)
    (hg : (g == decide (S.f v ≥ 1)) = false) : sp.t + 1 ≤ c := by
  unfold fromHome at h
  cases g <;> by_cases ho : sp.owner v = s <;> by_cases h1 : 1 ≤ S.f v <;>
    by_cases h0 : S.f v = 0 <;> cases hp : sp.pushable v <;> simp_all <;> omega

theorem litCost_home {S : State} {s : Side} {free : Nat → Bool} {j : Nat} {l : Nat × Bool}
    {a : Nat} (hq : S.q l.1 s = .home ∨ S.q l.1 s = .dead) (h : sp.litCost S s free j l = some a) :
    S.q l.1 s = .home ∧ sp.fromHome S s free l.1 l.2 = some a := by
  unfold litCost at h
  rcases hq with hq | hq <;> rw [hq] at h
  · exact ⟨hq, h⟩
  · simp [qCost] at h

/-- **A term of a side whose queens are all at home (or taken), with its altar untouched, needs
    `L` moves or more**, and `L + 1` or more if it does not hold and no push is free: each literal
    costs `t` moves or more (the detour if false), by its own queen or by any crossing over. -/
theorem termCost_home {S : State} {s : Side} {free : Nat → Bool} {j : Nat}
    (hlen : (sp.termAt s j).length = sp.k) (htl : S.tl s = sp.c)
    (hq : ∀ v, S.q v s = .home ∨ S.q v s = .dead) :
    ∀ c, sp.termCost S s free j = some c →
      sp.L ≤ c ∧ (free = (fun _ => false) →
        (sp.termAt s j).all (fun l => l.2 == decide (S.f l.1 ≥ 1)) = false → sp.L + 1 ≤ c) := by
  intro c hc
  have h1 := (sp.termCost_ge (fun _ => true)
    (fun l _ a ha => ⟨sp.fromHome_ge (sp.litCost_home (hq l.1) ha).2, by simp⟩)
    (fun _ _ v a ha => ⟨by have := sp.acrossCost_home (hq v) ha; omega, by simp⟩) c hc).1
  rw [hlen, htl] at h1
  unfold L
  refine ⟨by omega, fun hfree hno => ?_⟩
  subst hfree
  have h2 := (sp.termCost_ge (fun l => l.2 == decide (S.f l.1 ≥ 1))
    (fun l _ a ha => by
      have hh := sp.litCost_home (hq l.1) ha
      exact ⟨sp.fromHome_ge hh.2, fun hf => sp.fromHome_false hh.2 hf⟩)
    (fun _ _ v a ha => by
      have := sp.acrossCost_home (hq v) ha
      exact ⟨by omega, fun _ => this⟩) c hc).2 hno
  rw [hlen, htl] at h2
  omega

theorem termAt_eq {s : Side} {j : Nat} (hj : j < (sp.terms s).length) :
    sp.termAt s j = (sp.terms s)[j] := by
  simp [termAt, hj]

/-- A term of side `s` at index `j` as `holdsAt` sees it. -/
theorem holdsAt_iff {f : Nat → Nat} {s : Side} :
    sp.holdsAt f s = true ↔ ∃ j, j < (sp.terms s).length ∧
      (sp.termAt s j).all (fun l => l.2 == decide (f l.1 ≥ 1)) = true := by
  unfold holdsAt
  rw [List.any_eq_true]
  constructor
  · rintro ⟨tm, htm, hall⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htm
    refine ⟨j, hj, ?_⟩
    rw [sp.termAt_eq hj, ← hall]
  · rintro ⟨j, hj, hall⟩
    rw [sp.termAt_eq hj] at hall
    exact ⟨_, List.getElem_mem hj, by rw [← hall]⟩

theorem not_holds {f : Nat → Nat} {s : Side} (h : sp.holdsAt f s = false) {j : Nat}
    (hj : j < (sp.terms s).length) :
    (sp.termAt s j).all (fun l => l.2 == decide (f l.1 ≥ 1)) = false := by
  cases hh : (sp.termAt s j).all (fun l => l.2 == decide (f l.1 ≥ 1))
  · rfl
  · have := (sp.holdsAt_iff (f := f) (s := s)).mpr ⟨j, hj, hh⟩
    rw [h] at this; cases this

/-! ## The winner's terms at home -/

/-- A literal of the winner's at home costs `t` or more, and one more if it is false. -/
theorem planLit_home_cost {S : State} {j v : Nat} {g : Bool} {a : Nat}
    (hq : S.q v sp.winner = .home) (h : sp.planLit S sp.winner j (v, g) = some a) :
    sp.t ≤ a ∧ ((g == decide (S.f v ≥ 1)) = false → sp.t + 1 ≤ a) := by
  obtain ⟨x, hx, rfl⟩ := sp.planLit_home hq h
  unfold homeExit at hx
  unfold exitCost
  by_cases hs : shut S v sp.winner = true
  · simp [hs] at hx
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases ho : sp.owner v = sp.winner
    · simp only [ho, ↓reduceIte] at hx
      cases g <;> by_cases h1 : 1 ≤ S.f v <;> simp_all
    · simp only [ho, ↓reduceIte] at hx
      cases g <;> by_cases h0 : S.f v = 0 <;> by_cases h1 : S.f v = 1 <;> simp_all <;>
        (try subst hx) <;> simp_all <;> omega

/-- A true literal of the winner's at home, free to leave, costs `t`. -/
theorem planLit_true (H : sp.HypP) {S : State} {j v : Nat} {g : Bool}
    (hv : (v, g) ∈ sp.termAt sp.winner j) (hq : S.q v sp.winner = .home)
    (hs : shut S v sp.winner = false) (hf : S.f v ≤ 1) (ht : (g == decide (S.f v ≥ 1)) = true) :
    sp.planLit S sp.winner j (v, g) = some sp.t := by
  unfold planLit homeExit exitCost
  simp only [hq, hs, Bool.false_eq_true, ↓reduceIte]
  by_cases ho : sp.owner v = sp.winner
  · have hg : g = true := by
      cases g
      · exact absurd ho (H.ownNeg j v hv)
      · rfl
    subst hg
    simp only [ho, ↓reduceIte]
    simp at ht
    simp [ht]
  · simp only [ho, ↓reduceIte]
    cases g <;> by_cases h0 : S.f v = 0 <;> simp_all <;> omega

/-- **At home, the winner's term needs exactly `L` moves if it holds, and more if not.** -/
theorem termPlan_home (H : sp.HypP) {S : State} {j : Nat} (hj : j < (sp.terms sp.winner).length)
    (hq : ∀ v, S.q v sp.winner = .home) (hs : ∀ v, shut S v sp.winner = false)
    (hf : ∀ v, S.f v ≤ 1) (htl : S.tl sp.winner = sp.c) :
    ((sp.termAt sp.winner j).all (fun l => l.2 == decide (S.f l.1 ≥ 1)) = true →
      ∃ pl, sp.termPlan S sp.winner j = some pl ∧ pl.r = sp.L) ∧
    (∀ pl, sp.termPlan S sp.winner j = some pl →
      (sp.termAt sp.winner j).all (fun l => l.2 == decide (S.f l.1 ≥ 1)) = false → sp.L + 1 ≤ pl.r) := by
  have hlen := H.len _ j hj
  refine ⟨fun hall => ?_, fun pl hpl hno => ?_⟩
  · have hc := costSum_eq (sp.planLit S sp.winner j) sp.t (sp.termAt sp.winner j) (fun l hl => by
      obtain ⟨v, g⟩ := l
      have := List.all_eq_true.mp hall _ hl
      exact sp.planLit_true H hl (hq v) (hs v) (hf v) this)
    rw [termPlan_eq, hc]
    refine ⟨_, rfl, ?_⟩
    simp only [htl, hlen, L]; omega
  · obtain ⟨c, hc, -, hr, -, -⟩ := sp.termPlan_some hpl
    have := (costSum_ge (sp.planLit S sp.winner j) sp.t (fun l => l.2 == decide (S.f l.1 ≥ 1)) _
      (fun l hl a ha => by
        obtain ⟨v, g⟩ := l
        exact sp.planLit_home_cost (hq v) ha) c hc).2 hno
    rw [hlen] at this
    rw [hr, htl]; unfold L; omega

/-! ## The G₃ game -/

theorem g3wins_succ : ∀ n (f : Nat → Nat) (s : Side), sp.g3wins n f s = true →
    sp.g3wins (n + 1) f s = true
  | 0, f, s, h => by simp [g3wins] at h
  | n + 1, f, s, h => by
    rw [g3wins.eq_2] at h ⊢
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨v, hv, h1, h2⟩ := h
    exact ⟨v, hv, h1, fun u hu => (h2 u hu).imp_right (g3wins_succ n _ s)⟩

/-- A side that wins the G₃ game has a good push. -/
theorem g3wins_good {f : Nat → Nat} {s : Side} (h : sp.g3wins sp.nc f s = true) :
    ∃ v ∈ sp.pushes f s, sp.goodPush f s v = true := by
  unfold goodPush
  cases hn : sp.nc with
  | zero => rw [hn] at h; simp [g3wins] at h
  | succ n =>
    rw [hn, g3wins.eq_2] at h
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨v, hv, h1, h2⟩ := h
    exact ⟨v, hv, h1, fun u hu => (h2 u hu).imp_right (sp.g3wins_succ n _ s)⟩

theorem mem_pushes {f : Nat → Nat} {s : Side} {v : Nat} :
    v ∈ sp.pushes f s ↔ v < sp.nc ∧ sp.owner v = s ∧ sp.pushable v = true ∧ f v = 0 := by
  simp [pushes, ctrls, and_assoc]

theorem upd_f (S : State) (u : Nat) : (S.next.setF u 1).f = upd S.f u := by
  funext i; simp [upd]

/-! ## The strategy with nothing out -/

theorem set_mem {S : State} {v : Nat} (hv : v < sp.nc) (ho : sp.owner v = S.turn)
    (hp : sp.pushable v = true) (hf : S.f v = 0) :
    (Kind.set v, S.next.setF v 1) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨v, hv, ?_⟩)
  refine Or.inl (Or.inl (Or.inr ?_))
  simp [ho, hp, hf]

theorem find_pxQ_none {S : State} (h : ∀ i, sp.owner i = S.turn → sp.exposed S i = false) :
    (sp.moves S).find? (fun m => isPxQ m.1) = none := by
  cases hf : (sp.moves S).find? (fun m => isPxQ m.1) with
  | none => rfl
  | some m =>
    obtain ⟨hmv, hk⟩ := sp.find_moves (p := isPxQ) hf
    obtain ⟨k, S'⟩ := m
    cases hmv with
    | pxQ i hi ho he => rw [h i ho] at he; cases he
    | _ => simp [isPxQ] at hk

theorem out_false {S : State} (h : ∀ v s, S.q v s = .home) : sp.out S = false := by
  unfold out
  rw [List.any_eq_false]
  intro i _; simp [h]

theorem out_true {S : State} {i : Nat} {s : Side} (hi : i < sp.nc) (h : S.q i s ≠ .home) :
    sp.out S = true := by
  unfold out
  rw [List.any_eq_true]
  refine ⟨i, by simp [ctrls, hi], ?_⟩
  cases s <;> simp [h]

/-- Nothing of the winner's on a route completes no term of its, if its terms are not empty. -/
theorem complete_false {S : State} {s : Side} (hs : s = sp.winner)
    (hne : ∀ j, j < (sp.terms s).length → sp.termAt s j ≠ [])
    (hq : ∀ v x g p n jj, S.q v s ≠ .route x g p n jj) : sp.complete S s = false := by
  subst hs
  rw [sp.complete_winner, List.any_eq_false]
  intro j hj
  simp only [termIdx, List.mem_range] at hj
  rw [List.all_eq_true]
  intro hall
  obtain ⟨⟨v, g⟩, hl⟩ := List.exists_mem_of_ne_nil _ (hne j hj)
  have := hall (v, g) hl
  simp only at this
  cases hql : S.q v sp.winner with
  | route x g' p n jj => exact hq _ _ _ _ _ _ hql
  | _ => simp [arrivedAt, hql] at this

theorem sigma_out {S : State} (hR : S.R S.turn = none) (hc : sp.complete S S.turn = false)
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = none) (htg : S.tg = none)
    (ho : sp.out S = true) : sp.sigma S = sp.clockOpt S := by
  unfold sigma clockOpt
  simp only [hR, hc, hp, htg, ho, reduceCtorEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- With everything at home and nothing to take, the strategy attacks the first term that needs
    exactly `L` moves, or else makes its first good push. -/
theorem sigma_home {S : State} (hR : S.R S.turn = none) (hc : sp.complete S S.turn = false)
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = none) (htg : S.tg = none)
    (ho : sp.out S = false) :
    sp.sigma S =
      match (match (sp.termIdx S.turn).find?
          (fun jj => (sp.termPlan S S.turn jj).map (·.r) == some sp.L) with
        | some j =>
          match sp.termPlan S S.turn j with
          | some pl => ((sp.moves S).find? (fun m => sp.nextKind S S.turn pl m.1)).map
              fun (m : Kind × State) => (m.1, { m.2 with tg := some j })
          | none => none
        | none => none) with
      | some m => some m
      | none =>
        match (sp.pushes S.f S.turn).find? (sp.goodPush S.f S.turn) with
        | some v => (sp.moves S).find? (fun (m : Kind × State) => m.1 == Kind.set v)
        | none => none := by
  unfold sigma
  simp only [hR, hc, hp, htg, ho, reduceCtorEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## Everything at home -/

/-- **Everything at home but the loser's queens the winner took**, at the loser's turn (the push
    and stopped phases): no clock runs, no target, both altars untouched, and each term of the
    loser's needs `L + 1` moves or more. -/
structure HomeInv (S : State) : Prop where
  turn : S.turn = sp.loser
  qX : ∀ v, S.q v sp.winner = .home
  qY : ∀ v, S.q v sp.loser = .home ∨ S.q v sp.loser = .dead
  RX : S.R sp.winner = none
  RY : S.R sp.loser = none
  tlY : S.tl sp.loser = sp.c
  tg : S.tg = none
  terms : sp.TermsGE S sp.loser (fun _ => false) (sp.L + 1)

theorem exposed_false {S : State} {v : Nat}
    (h : S.q v (sp.owner v).opp = .home ∨ S.q v (sp.owner v).opp = .dead ∨
      S.q v (sp.owner v).opp = .onE) : sp.exposed S v = false := by
  unfold exposed; rcases h with h | h | h <;> rw [h]

theorem home_needs2 (H : sp.Hyp) {S : State} (hI : sp.HomeInv S) :
    sp.NeedsGE S S.turn (fun _ => false) 2 := by
  rw [hI.turn]
  have := H.L2
  refine ⟨by simp [clockLeast, hI.RY]; omega, fun j hj c hc => ?_⟩
  have := hI.terms j hj c hc; omega

/-- At home the loser can push, send a queen out, run a clock, or wait. -/
theorem home_moves (H : sp.Hyp) {S S1 : State} {k : Kind} (hI : sp.HomeInv S)
    (hmv : sp.Mv S (k, S1)) :
    (∃ u, k = .set u) ∨ (∃ i x g, k = .launch i x g) ∨ (∃ i, k = .clock i) ∨ k = .wait := by
  have hnr : ∀ i x g p n jj, S.q i S.turn ≠ .route x g p n jj := by
    intro i x g p n jj h; rw [hI.turn] at h; rcases hI.qY i with h' | h' <;> rw [h'] at h <;> cases h
  cases hmv with
  | tick r hR hr => rw [hI.turn, hI.RY] at hR; cases hR
  | altar htl hc =>
    exfalso
    obtain ⟨j, hj, hcost⟩ :=
      sp.complete_cost (free := fun _ => false) (by rw [hI.turn]; exact H.ndY) hc
    rw [hI.turn] at hj hcost
    have := hI.terms j hj _ hcost
    rw [hI.tlY] at this; unfold L at this; omega
  | on i x g p n jj hi hq hp => exact absurd hq (hnr _ _ _ _ _ _)
  | arrive i x g p n jj jj' hi hq => exact absurd hq (hnr _ _ _ _ _ _)
  | back i x g p n jj hi hq => exact absurd hq (hnr _ _ _ _ _ _)
  | cross i x g n hi hq => exact absurd hq (hnr _ _ _ _ _ _)
  | pxQ i hi ho he =>
    exfalso
    rw [sp.exposed_false (Or.inl (by rw [ho, hI.turn, loser_opp]; exact hI.qX i))] at he; cases he
  | qxE i hi he => rw [hI.turn, loser_opp, hI.qX] at he; cases he
  | clock i => exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  | launch i x g => exact Or.inr (Or.inl ⟨i, x, g, rfl⟩)
  | set u => exact Or.inl ⟨u, rfl⟩
  | wait => exact Or.inr (Or.inr (Or.inr rfl))

/-- **After a move of the loser's, with a clock to run**: the winner's queens at home, no clock,
    and a controller with a clock for the winner whose queen of the loser's has left home. The
    strategy runs a clock where nothing can take it, and wins. -/
theorem clock_reply (H : sp.Hyp) {S1 : State} {n : Nat}
    (hT : S1.turn = sp.winner) (hRX : S1.R sp.winner = none) (hRY : S1.R sp.loser = none)
    (hqX : ∀ v, S1.q v sp.winner = .home)
    (hnoExp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    (htg : S1.tg = none) (htlY : 0 < S1.tl sp.loser)
    (hroutes : ∀ i s x g p n jj, S1.q i s = .route x g p n jj → n ≤ sp.t + 1)
    (hterms : sp.TermsGE S1 sp.loser (fun _ => false) sp.L)
    (hsafe : ∃ i, i < sp.nc ∧ S1.q i sp.loser ≠ .home ∧ S1.q i sp.loser ≠ .onE ∧
      sp.clockOK i sp.winner = true)
    (hn : sp.L - 1 + aliveN S1 sp.loser sp.nc ≤ n) : sp.WinsIn (n + 1) S1 := by
  obtain ⟨i, hi, hYh, hYE, hc⟩ := hsafe
  have hTo : S1.turn.opp = sp.loser := by rw [hT]; rfl
  have hRT : S1.R S1.turn = none := by rw [hT]; exact hRX
  have hnoR : ∀ v x g p n jj, S1.q v S1.turn ≠ .route x g p n jj := by
    intro v x g p n jj h; rw [hT, hqX] at h; cases h
  have hsig : sp.sigma S1 = sp.clockOpt S1 :=
    sp.sigma_out hRT (sp.complete_false hT (by rw [hT]; exact H.ne) hnoR)
      (sp.find_pxQ_none (by rw [hT]; exact hnoExp)) htg (sp.out_true hi hYh)
  obtain ⟨m2, hm2⟩ := sp.clockOpt_some hi hRT (by rw [hT]; exact hqX i) (by rw [hT]; exact hc)
    (by rw [hTo]; exact hYh) (by rw [hTo]; exact hYE)
  obtain ⟨hCI, hal⟩ := sp.clockOpt_inv hT hRX (fun v => by rw [hqX]; simp)
    ⟨by simp [clockLeast, hRY], hterms⟩ htlY hnoExp hroutes
    (fun v x g p n jj h => by rw [hqX] at h; cases h) H.L2 hm2
  refine ⟨m2, by rw [hsig, hm2], Or.inr ?_⟩
  exact sp.clock_wins H.ndY H.t2 n m2.2 (sp.L - 1) hCI (by rw [hal]; exact hn)

theorem qxE_mem {S : State} {i : Nat} (hi : i < sp.nc) (he : S.q i S.turn.opp = .onE)
    (hR : S.R S.turn.opp = some (sp.L - 1)) (hq : S.q i S.turn = .home) :
    (Kind.qxE i, if S.R S.turn = none then
        ((((S.next.setQ i S.turn.opp .dead).setR S.turn.opp none).setQ i S.turn .onE).setR S.turn
          (some (sp.L - 1)))
      else (((S.next.setQ i S.turn.opp .dead).setR S.turn.opp none).setQ i S.turn .onE)) ∈
      sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
  simp [he, hR, hq]

/-- **The loser runs a clock from home**: the winner takes its queen on E and runs its own clock
    there, where nothing can take it, and wins. -/
theorem qxE_reply (H : sp.Hyp) (HP : sp.HypP) {S S1 : State} {i n : Nat} (hI : sp.HomeInv S)
    (hmv : sp.Mv S (.clock i, S1)) (hn : sp.L + aliveN S sp.loser sp.nc ≤ n + 1) :
    sp.WinsIn (n + 1) S1 := by
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hYX : sp.loser ≠ sp.winner := fun h => hXY h.symm
  have hL := H.L2
  cases hmv with
  | clock _ hi hq hR hc he =>
  rw [hT] at hq hR hc he ⊢
  rw [loser_opp] at he
  generalize hS1 : (S.next.setQ i sp.loser .onE).setR sp.loser (some (sp.L - 1)) = S1
  have hT1 : S1.turn = sp.winner := by rw [← hS1]; simp [hT, loser_opp]
  have hq1 : ∀ v s, S1.q v s = if v = i ∧ s = sp.loser then .onE else S.q v s := by
    intro v s; rw [← hS1]; simp
  have hR1 : ∀ s, S1.R s = if s = sp.loser then some (sp.L - 1) else S.R s := by
    intro s; rw [← hS1]; simp
  have hRX1 : S1.R sp.winner = none := by rw [hR1]; simp [hXY, hI.RX]
  have hRT : S1.R S1.turn = none := by rw [hT1]; exact hRX1
  have hqX1 : ∀ v, S1.q v sp.winner = .home := by intro v; rw [hq1]; simp [hXY, hI.qX]
  have hnoR : ∀ v x g p n jj, S1.q v S1.turn ≠ .route x g p n jj := by
    intro v x g p n jj h; rw [hT1, hqX1] at h; cases h
  have hnoExp1 : ∀ v, sp.owner v = S1.turn → sp.exposed S1 v = false := by
    intro v hv
    apply sp.exposed_false
    rw [hv, hT1, show sp.winner.opp = sp.loser from rfl, hq1]
    by_cases hvi : v = i
    · subst hvi; simp
    · simp only [hvi, false_and, ↓reduceIte]
      rcases hI.qY v with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hsig : sp.sigma S1 = sp.clockOpt S1 :=
    sp.sigma_out hRT (sp.complete_false hT1 (by rw [hT1]; exact H.ne) hnoR)
      (sp.find_pxQ_none hnoExp1) (by rw [← hS1]; simpa using hI.tg)
      (sp.out_true (s := sp.loser) hi (by rw [hq1]; simp))
  -- the winner takes the queen on E
  have hmem := sp.qxE_mem (S := S1) hi (by rw [hT1, show sp.winner.opp = sp.loser from rfl, hq1]; simp)
    (by rw [hT1, show sp.winner.opp = sp.loser from rfl, hR1]; simp)
    (by rw [hT1]; exact hqX1 i)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (sp.find_moves_isSome (p := isQxE) hmem rfl)
  have hco : sp.clockOpt S1 = some m := by
    unfold clockOpt; rw [hRT]; simp only [↓reduceIte, hm]
  obtain ⟨hmv2, hk2⟩ := sp.find_moves (p := isQxE) hm
  obtain ⟨k2, S2⟩ := m
  cases hmv2 with
  | qxE i' hi' he' hR' hq' =>
    have hii : i' = i := by
      rw [hT1, show sp.winner.opp = sp.loser from rfl, hq1] at he'
      by_cases hvi : i' = i
      · exact hvi
      · simp only [hvi, false_and, ↓reduceIte] at he'
        rcases hI.qY i' with h | h <;> rw [h] at he' <;> cases he'
    subst hii
    rw [hRT] at hco
    simp only [↓reduceIte] at hco
    rw [hT1, show sp.winner.opp = sp.loser from rfl] at hco
    refine ⟨_, by rw [hsig, hco], Or.inr ?_⟩
    dsimp only
    generalize hS2 : ((((S1.next.setQ i' sp.loser .dead).setR sp.loser none).setQ i' sp.winner .onE).setR
      sp.winner (some (sp.L - 1))) = S2
    have hq2 : ∀ v s, S2.q v s = if v = i' then (if s = sp.winner then .onE else
        if s = sp.loser then .dead else S.q v s) else S.q v s := by
      intro v s; rw [← hS2]
      simp only [State.setR_q, State.setQ_q, State.next_q, hq1]
      by_cases hv : v = i' <;> by_cases hs : s = sp.winner <;> by_cases hs' : s = sp.loser <;>
        simp_all
    have hqY2 : ∀ v, v ≠ i' → S2.q v sp.loser = S.q v sp.loser := by
      intro v hv; rw [hq2]; simp [hv]
    have hqi2 : S2.q i' sp.loser = .dead := by rw [hq2]; simp [hYX]
    have hal : aliveN S2 sp.loser sp.nc + 1 = aliveN S sp.loser sp.nc :=
      aliveN_kill (fun v hv => by rw [hqY2 v hv]) hqi2 (by rw [hq]; simp) _ hi
    have hCI : sp.ClockInv S2 (sp.L - 1) := by
      refine ⟨by rw [← hS2]; simp [hT1]; rfl, by rw [← hS2]; simp, by omega, by omega, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · intro _ v hv
        rw [hq2] at hv
        by_cases hvi : v = i'
        · subst hvi; rw [hqi2]; simp
        · simp only [hvi, ↓reduceIte, hI.qX] at hv; cases hv
      · refine ⟨by simp [clockLeast, ← hS2, hYX]; omega, fun j hj c hc => ?_⟩
        have hd := sp.termCost_kill (S := S) (S2 := S2) (free := fun _ => false) i' hqY2 hqi2
          (fun v _ => by rw [← hS2, ← hS1]; simp) (by rw [← hS2, ← hS1]; simp) j
        have := ge_of_drop0 hd (hI.terms j hj) c hc
        omega
      · rw [← hS2, ← hS1]; simp [hI.tlY]; exact HP.c1
      · intro v hv
        apply sp.exposed_false
        rw [hv, show sp.winner.opp = sp.loser from rfl, hq2]
        by_cases hvi : v = i'
        · simp [hvi, hYX]
        · simp only [hvi, ↓reduceIte]
          rcases hI.qY v with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · intro v s x g p n jj hv
        rw [hq2] at hv
        rcases sp.side_cases s with rfl | rfl
        · by_cases hvi : v = i' <;> simp [hvi, hI.qX] at hv
        · by_cases hvi : v = i'
          · simp [hvi, hYX] at hv
          · simp only [hvi, ↓reduceIte] at hv
            rcases hI.qY v with h | h <;> rw [h] at hv <;> cases hv
      · intro v x g p n jj hv
        rw [hq2] at hv
        by_cases hvi : v = i' <;> simp [hvi, hI.qX] at hv
    exact sp.clock_wins H.ndY H.t2 n S2 (sp.L - 1) hCI (by omega)
  | _ => simp [isQxE] at hk2

/-! ## The stopped phase -/

/-- **The stopped phase**, at the loser's turn: everything at home but queens of the loser's the
    winner took on guarded exits, and the winner has a clock where it took one. -/
structure StopInv (S : State) : Prop where
  home : sp.HomeInv S
  dead : ∃ i, i < sp.nc ∧ S.q i sp.loser = .dead ∧ sp.clockOK i sp.winner = true

/-- **The loser stops a queen on a guarded exit**: the winner takes her, and the game is in the
    stopped phase, with one queen of the loser's fewer. -/
theorem capture_home (H : sp.Hyp) (HP : sp.HypP) {S S1 : State} {i : Nat} {x : Exit} {g : Bool}
    (hI : sp.HomeInv S) (hmv : sp.Mv S (.launch i x g, S1))
    (hg : sp.Guarded S.turn i (S.f i) x g) :
    ∃ m, sp.sigma S1 = some m ∧ sp.StopInv m.2 ∧
      aliveN m.2 sp.loser sp.nc + 1 = aliveN S sp.loser sp.nc := by
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hYX : sp.loser ≠ sp.winner := fun h => hXY h.symm
  have hWo : sp.winner.opp = sp.loser := rfl
  obtain ⟨need, rfl, hx, hq, hi⟩ := sp.launch_inv hmv
  rw [hT] at hx hq hg
  have ho : sp.owner i = sp.winner := (sp.side_cases _).resolve_right hg.1
  generalize hS1 : S.next.setQ i S.turn (.route x g 1 need none) = S1
  have hT1 : S1.turn = sp.winner := by rw [← hS1]; simp [hT, loser_opp]
  have hq1 : ∀ v s, S1.q v s = if v = i ∧ s = sp.loser then .route x g 1 need none else S.q v s := by
    intro v s; rw [← hS1]; simp [hT]
  have hf1 : S1.f = S.f := by rw [← hS1]; rfl
  have hR1 : S1.R = S.R := by rw [← hS1]; rfl
  have htl1 : S1.tl = S.tl := by rw [← hS1]; rfl
  have htg1 : S1.tg = S.tg := by rw [← hS1]; rfl
  have hqX1 : ∀ v, S1.q v sp.winner = .home := by intro v; rw [hq1]; simp [hXY, hI.qX]
  have he : sp.exposed S1 i = true := by
    unfold exposed
    rw [ho, hWo, hq1, hf1]
    simp only [and_self, ↓reduceIte]
    unfold Guarded at hg
    rcases hg.2 with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩ <;> simp [hf]
  have hmem := sp.pxQ_mem hi (by rw [hT1]; exact ho) he
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (sp.find_moves_isSome (p := isPxQ) hmem rfl)
  have hcX : sp.complete S1 S1.turn = false :=
    sp.complete_false hT1 (by rw [hT1]; exact H.ne)
      (fun v x g p n jj h' => by rw [hT1, hqX1] at h'; cases h')
  have hsig : sp.sigma S1 = some m :=
    sp.sigma_pxq (by rw [hT1, hR1, hI.RX]; simp) (by rw [hcX]; simp) hm
  obtain ⟨hmv2, hk2⟩ := sp.find_moves (p := isPxQ) hm
  obtain ⟨k2, S2⟩ := m
  cases hmv2 with
  | pxQ i' hi' ho' he' =>
    have hii : i' = i := by
      refine Classical.byContradiction fun hne => ?_
      rw [sp.exposed_false] at he'
      · cases he'
      · rw [ho', hT1, hWo, hq1]
        simp only [hne, false_and, ↓reduceIte]
        rcases hI.qY i' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    subst hii
    have key : ∀ S2 : State, S2 = (if S1.f i' = 0 then (S1.next.setQ i' S1.turn.opp .dead).setF i' 2
        else S1.next.setQ i' S1.turn.opp .dead) →
        sp.StopInv S2 ∧ aliveN S2 sp.loser sp.nc + 1 = aliveN S sp.loser sp.nc := by
      intro S2 hS2
      have hq2 : ∀ v s, S2.q v s = if v = i' ∧ s = sp.loser then .dead else S.q v s := by
        intro v s; rw [hS2]
        split <;> simp only [State.setF_q, State.setQ_q, State.next_q, hT1, hWo, hq1] <;>
          by_cases hv : v = i' <;> by_cases hs : s = sp.loser <;> simp_all
      have hf2 : ∀ v, v ≠ i' → S2.f v = S.f v := by
        intro v hv; rw [hS2]; split <;> simp [hv, hf1]
      have hR2 : S2.R = S.R := by rw [hS2]; split <;> simp [hR1]
      have htl2 : S2.tl = S.tl := by rw [hS2]; split <;> simp [htl1]
      have htg2 : S2.tg = S.tg := by rw [hS2]; split <;> simp [htg1]
      have hT2 : S2.turn = sp.loser := by rw [hS2]; split <;> simp [hT1] <;> rfl
      have hqY2 : ∀ v, v ≠ i' → S2.q v sp.loser = S.q v sp.loser := by
        intro v hv; rw [hq2]; simp [hv]
      have hqi2 : S2.q i' sp.loser = .dead := by rw [hq2]; simp
      refine ⟨⟨⟨hT2, fun v => by rw [hq2]; simp [hXY, hI.qX], fun v => ?_, by rw [hR2]; exact hI.RX,
        by rw [hR2]; exact hI.RY, by rw [htl2]; exact hI.tlY, by rw [htg2]; exact hI.tg, ?_⟩,
        ⟨i', hi, hqi2, HP.clockX i' ho⟩⟩, ?_⟩
      · by_cases hv : v = i'
        · subst hv; exact Or.inr hqi2
        · rw [hqY2 v hv]; exact hI.qY v
      · intro j hj c hc
        have hd := sp.termCost_kill (S := S) (S2 := S2) (free := fun _ => false) i' hqY2 hqi2 hf2
          (by rw [htl2]) j
        exact ge_of_drop0 hd (hI.terms j hj) c hc
      · exact aliveN_kill (fun v hv => by rw [hqY2 v hv]) hqi2 (by rw [hq]; simp) _ hi
    exact ⟨_, hsig, key _ rfl⟩
  | _ => simp [isPxQ] at hk2

/-- No queen of the loser's on a guarded exit, while none is out. -/
theorem noExp_home {S S1 : State} (hI : sp.HomeInv S)
    (hq : ∀ v, S1.q v sp.loser = S.q v sp.loser) :
    ∀ v, sp.owner v = sp.winner → sp.exposed S1 v = false := by
  intro v hv
  apply sp.exposed_false
  rw [hv, show sp.winner.opp = sp.loser from rfl, hq]
  rcases hI.qY v with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **A push, a wait, or a launch off any guarded exit, from home**, with a clock for the winner
    where a queen of the loser's has left home: the strategy runs a clock there, and wins. -/
theorem clock_reply_home (H : sp.Hyp) (HP : sp.HypP) {S S1 : State} {k : Kind} {n : Nat}
    (hI : sp.HomeInv S) (hmv : sp.Mv S (k, S1))
    (hk : (∃ u, k = .set u) ∨
      (∃ i x g, k = .launch i x g ∧ ¬ sp.Guarded S.turn i (S.f i) x g) ∨ k = .wait)
    (hsafe : ∃ i, i < sp.nc ∧ S1.q i sp.loser ≠ .home ∧ S1.q i sp.loser ≠ .onE ∧
      sp.clockOK i sp.winner = true)
    (hn : sp.L + aliveN S sp.loser sp.nc ≤ n + 1) : sp.WinsIn (n + 1) S1 := by
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hYX : sp.loser ≠ sp.winner := fun h => hXY h.symm
  have hT1 : S1.turn = sp.winner := by rw [sp.mv_turn hmv, hT, loser_opp]
  have hal1 : aliveN S1 sp.loser sp.nc = aliveN S sp.loser sp.nc :=
    aliveN_congr _ (fun v _ => by rw [← hT]; exact sp.mv_dead_own hmv v)
  have hstop : ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g := by
    intro i x g hk'
    subst hk'
    rcases hk with ⟨u, hu⟩ | ⟨i', x', g', hk'', hg⟩ | hw
    · cases hu
    · cases hk''; exact hg
    · cases hw
  have hnoR : ∀ i s x g p n jj, S.q i s ≠ .route x g p n jj := by
    intro i s x g p n jj h
    rcases sp.side_cases s with rfl | rfl
    · rw [hI.qX] at h; cases h
    · rcases hI.qY i with h' | h' <;> rw [h'] at h <;> cases h
  have hterms1 : sp.TermsGE S1 sp.loser (fun _ => false) sp.L := by
    have := sp.terms_step hmv H.t2
      (fun i x g p n jj h => absurd h (hnoR _ _ _ _ _ _ _))
      (fun i x g p n jj h => absurd h (hnoR _ _ _ _ _ _ _)) hstop (m := sp.L)
      (by rw [hT]; exact hI.terms)
    rwa [hT] at this
  have hroutes1 := sp.mv_routes hmv (fun i s x g p n jj h => absurd h (hnoR _ _ _ _ _ _ _))
  have hc1 := HP.c1
  have hL2 := H.L2
  have hn' : sp.L - 1 + aliveN S1 sp.loser sp.nc ≤ n := by rw [hal1]; omega
  rcases hk with ⟨u, rfl⟩ | ⟨i, x, g, rfl, hg⟩ | rfl
  · obtain ⟨rfl, -, -, -, -⟩ := sp.set_inv hmv
    exact sp.clock_reply H hT1 (by simp [hI.RX]) (by simp [hI.RY]) (fun v => by simp [hI.qX])
      (sp.noExp_home hI (fun v => by simp)) (by simp [hI.tg]) (by simp [hI.tlY]; omega) hroutes1
      hterms1 hsafe hn'
  · obtain ⟨need, rfl, hx, hq, hi⟩ := sp.launch_inv hmv
    rw [hT] at hx hq hg
    refine sp.clock_reply H hT1 (by simp [hI.RX]) (by simp [hI.RY])
      (fun v => by simp [hT, hXY, hI.qX]) (fun v hv => ?_) (by simp [hI.tg])
      (by simp [hI.tlY]; omega) hroutes1 hterms1 hsafe hn'
    by_cases hvi : v = i
    · subst hvi
      rw [hT]
      exact sp.exposed_launch (by rw [hv]; rfl) hx hg
    · apply sp.exposed_false
      rw [hv, show sp.winner.opp = sp.loser from rfl]
      simp only [State.setQ_q, State.next_q, hvi, false_and, ↓reduceIte]
      rcases hI.qY v with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · cases hmv
    exact sp.clock_reply H hT1 (by simp [hI.RX]) (by simp [hI.RY]) (fun v => by simp [hI.qX])
      (sp.noExp_home hI (fun v => by simp)) (by simp [hI.tg]) (by simp [hI.tlY]; omega) hroutes1
      hterms1 hsafe hn'

/-- **The stopped phase wins**: the loser has no mate, and the strategy mates within `L` moves plus
    one for each queen of the loser's on the board. -/
theorem stopped_wins (H : sp.Hyp) (HP : sp.HypP) : ∀ n (S : State), sp.StopInv S →
    sp.L + aliveN S sp.loser sp.nc ≤ n →
    ∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2 := by
  intro n
  induction n with
  | zero => intro S _ hn; have := H.L2; omega
  | succ n ih =>
    intro S hS hn m hm
    obtain ⟨k, S1⟩ := m
    have hmv := sp.mem_moves hm
    have hI := hS.home
    have hT := hI.turn
    refine ⟨(sp.mv_not_mated hmv (by rw [hT]; exact H.ndY) (sp.home_needs2 H hI)
      (by rw [hT, hI.tlY]; exact HP.c1)).1, ?_⟩
    obtain ⟨i0, hi0, hd0, hc0⟩ := hS.dead
    rcases sp.home_moves H hI hmv with ⟨u, rfl⟩ | ⟨i, x, g, rfl⟩ | ⟨i, rfl⟩ | rfl
    · obtain ⟨rfl, -, -, -, -⟩ := sp.set_inv hmv
      exact sp.clock_reply_home H HP hI hmv (Or.inl ⟨u, rfl⟩)
        ⟨i0, hi0, by simp [hd0], by simp [hd0], hc0⟩ hn
    · by_cases hg : sp.Guarded S.turn i (S.f i) x g
      · obtain ⟨m2, hsig, hS2, hal⟩ := sp.capture_home H HP hI hmv hg
        exact ⟨m2, hsig, Or.inr (ih m2.2 hS2 (by omega))⟩
      · have hsafe : ∃ i', i' < sp.nc ∧ S1.q i' sp.loser ≠ .home ∧ S1.q i' sp.loser ≠ .onE ∧
            sp.clockOK i' sp.winner = true := by
          obtain ⟨need, rfl, -, -, -⟩ := sp.launch_inv hmv
          refine ⟨i0, hi0, ?_, ?_, hc0⟩ <;>
            (rw [hT]; by_cases h : i0 = i <;> simp [h, hd0])
        exact sp.clock_reply_home H HP hI hmv (Or.inr (Or.inl ⟨i, x, g, rfl, hg⟩)) hsafe hn
    · exact sp.qxE_reply H HP hI hmv hn
    · have : S1 = S.next := by cases hmv; rfl
      subst this
      exact sp.clock_reply_home H HP hI hmv (Or.inr (Or.inr rfl))
        ⟨i0, hi0, by simp [hd0], by simp [hd0], hc0⟩ hn

/-! ## The push phase -/

/-- **The push phase**, at the loser's turn: everything at home, each pawn unset or pushed, no term
    of the loser's holds, and each push of the loser's leaves a term of the winner's holding or the
    winner winning the G₃ game. `Reach` is what the spec's encoding keeps of the pawns. -/
structure PushInv (Reach : (Nat → Nat) → Prop) (S : State) : Prop where
  home : sp.HomeInv S
  qY : ∀ v, S.q v sp.loser = .home
  tlX : S.tl sp.winner = sp.c
  f1 : ∀ v, S.f v ≠ 0 → S.f v = 1 ∧ sp.pushable v = true
  noY : sp.holdsAt S.f sp.loser = false
  g3 : ∀ u ∈ sp.pushes S.f sp.loser, sp.holdsAt (upd S.f u) sp.winner = true ∨
    sp.g3wins sp.nc (upd S.f u) sp.winner = true
  reach : Reach S.f

/-- With the loser's queens at home and no term of its holding, each needs `L + 1` moves. -/
theorem home_terms (HP : sp.HypP) {S : State} (hq : ∀ v, S.q v sp.loser = .home)
    (htl : S.tl sp.loser = sp.c) (hno : sp.holdsAt S.f sp.loser = false) :
    sp.TermsGE S sp.loser (fun _ => false) (sp.L + 1) := by
  intro j hj c hc
  exact (sp.termCost_home (HP.len _ j hj) htl (fun v => Or.inl (hq v)) c hc).2 rfl
    (sp.not_holds hno hj)

/-! ## What the encoding gives at the start of an attack -/

/-- Term `j` of side `s` holds at the pawns `f`. -/
def termHolds (f : Nat → Nat) (s : Side) (j : Nat) : Bool :=
  (sp.termAt s j).all fun l => l.2 == decide (f l.1 ≥ 1)

/-- A term of the loser's that holds at the pawns `f` needs the queen of `v`. -/
def Danger (f : Nat → Nat) (v : Nat) : Prop :=
  ∃ jY, jY < (sp.terms sp.loser).length ∧ (v, true) ∈ sp.termAt sp.loser jY ∧
    sp.termHolds f sp.loser jY = true

/-- The blocking argument's two cases at the pawns `f`, for the winner's target `j` and the
    queen of its pushed controller `w`: (a) no push of the loser's would cost the target a detour,
    and no term of the loser's with `w` holds; or (b) each term of the loser's has a false literal
    of a controller of the winner's. -/
def BlockP (f : Nat → Nat) (j w : Nat) : Prop :=
  ((∀ v, (v, false) ∈ sp.termAt sp.winner j → sp.owner v = sp.loser → sp.pushable v = true →
      f v ≠ 0) ∧
    ∀ jY g, jY < (sp.terms sp.loser).length → (w, g) ∈ sp.termAt sp.loser jY →
      sp.termHolds f sp.loser jY = false) ∨
  (∀ jY, jY < (sp.terms sp.loser).length → ∃ v g, (v, g) ∈ sp.termAt sp.loser jY ∧
    sp.owner v ≠ sp.loser ∧ (g == decide (f v ≥ 1)) = false)

/-- **What the encoding must give when the winner starts an attack** on its term `j` at the
    pawns `f`, sending the queen of `v0` out first: at most one other queen of a pushed controller
    of the term, `w`, can be shut in, and harmlessly (`BlockP`), provided the queen sent out first
    is one that a term of the loser's that holds needs whenever `w`'s is (the strategy's rank). -/
def StartOK (f : Nat → Nat) (j v0 : Nat) : Prop :=
  ∀ w, (w, true) ∈ sp.termAt sp.winner j → w ≠ v0 → 1 ≤ f w → (sp.Danger f w → sp.Danger f v0) →
    (∀ w', (w', true) ∈ sp.termAt sp.winner j → w' ≠ v0 → 1 ≤ f w' → w' = w) ∧ sp.BlockP f j w

theorem find?_range_lt {p : Nat → Bool} : ∀ {m j : Nat}, (List.range m).find? p = some j →
    ∀ i, i < j → p i = false
  | 0, j, h => by simp at h
  | m + 1, j, h => by
    rw [List.range_succ, List.find?_append] at h
    cases hm : (List.range m).find? p with
    | some j' =>
      rw [hm] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      exact find?_range_lt hm
    | none =>
      rw [hm] at h
      intro i hi
      have hj : j = m := by
        simp only [Option.none_or, List.find?_cons, List.find?_nil] at h
        split at h <;> simp_all
      subst hj
      have := List.find?_eq_none.mp hm i (List.mem_range.mpr hi)
      simpa using this

/-- With every queen at home, a term is live just when it holds. -/
theorem live_home {S : State} {s : Side} (hq : ∀ v s', S.q v s' = .home) (j : Nat) :
    sp.live S s j = sp.termHolds S.f s j := by
  unfold live termHolds
  apply List.all_congr rfl
  intro l
  obtain ⟨v, g⟩ := l
  simp [carried, hq, truth, shut]

theorem danger_home {S : State} (hq : ∀ v s', S.q v s' = .home) {l : Home} :
    sp.danger S sp.winner l = true ↔ 1 ≤ S.f l.v ∧ sp.Danger S.f l.v := by
  unfold danger blockable Danger
  simp only [hq, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true,
    List.any_eq_true, termIdx, List.mem_range, List.contains_iff_mem, sp.live_home hq,
    show sp.winner.opp = sp.loser from rfl]
  constructor
  · rintro ⟨h1, jY, hj, hh, hm⟩; exact ⟨h1, jY, hj, hm, hh⟩
  · rintro ⟨h1, jY, hj, hm, hh⟩; exact ⟨h1, jY, hj, hh, hm⟩

/-- A literal of the other side's controller that is false costs the detour or more from home,
    whatever pushes are free. -/
theorem fromHome_other {S : State} {s : Side} {free : Nat → Bool} {v : Nat} {g : Bool} {c : Nat}
    (h : sp.fromHome S s free v g = some c) (ho : sp.owner v ≠ s)
    (hg : (g == decide (S.f v ≥ 1)) = false) : sp.t + 1 ≤ c := by
  unfold fromHome at h
  simp only [ho, ↓reduceIte] at h
  cases g <;> by_cases h1 : 1 ≤ S.f v <;> by_cases h0 : S.f v = 0 <;> simp_all <;> omega

/-- At home, a term with a false literal of the other side's controllers needs `L + 1` moves or
    more, whatever pushes are free. -/
theorem termCost_home_other {S : State} {s : Side} {free : Nat → Bool} {j : Nat}
    (hlen : (sp.termAt s j).length = sp.k) (htl : S.tl s = sp.c)
    (hq : ∀ v, S.q v s = .home ∨ S.q v s = .dead)
    {v : Nat} {g : Bool} (hv : (v, g) ∈ sp.termAt s j) (ho : sp.owner v ≠ s)
    (hf : (g == decide (S.f v ≥ 1)) = false) :
    ∀ c, sp.termCost S s free j = some c → sp.L + 1 ≤ c := by
  intro c hc
  have h2 := (sp.termCost_ge
    (fun l => decide (sp.owner l.1 = s) || (l.2 == decide (S.f l.1 ≥ 1)))
    (fun l _ a ha => by
      have hh := sp.litCost_home (hq l.1) ha
      refine ⟨sp.fromHome_ge hh.2, fun hP => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hP
      exact sp.fromHome_other hh.2 hP.1 hP.2)
    (fun _ _ u a ha => by
      have := sp.acrossCost_home (hq u) ha
      exact ⟨by omega, fun _ => this⟩) c hc).2 (by
        rw [List.all_eq_false]
        exact ⟨(v, g), hv, by simp [ho, hf]⟩)
  rw [hlen, htl] at h2
  unfold L; omega

theorem homeExit_true_ne_F {S : State} {s : Side} {v : Nat} {x : Exit}
    (h : sp.homeExit S s v true = some x) : x ≠ .F := by
  unfold homeExit at h
  intro hx; subst hx
  by_cases hs : shut S v s = true <;> by_cases ho : sp.owner v = s <;>
    by_cases h1 : S.f v = 1 <;> simp_all

/-- **`BlockOK` at the start of an attack**, from what the encoding gives (`StartOK`): from a
    position with every queen at home where its target `j` holds, the winner has sent out a queen
    `l` of least rank. -/
theorem blockOK_start (H : sp.Hyp) (HP : sp.HypP) {S1 S2 : State} {j : Nat} {pl pl2 : Plan}
    {l : Home} {Q : Queen} (hq1 : ∀ v s, S1.q v s = .home) (htlY : S1.tl sp.loser = sp.c)
    (hRY : S1.R sp.loser = none) (hpush : ∀ v, 1 ≤ S1.f v → sp.pushable v = true)
    (hpl : sp.termPlan S1 sp.winner j = some pl) (hhold : sp.termHolds S1.f sp.winner j = true)
    (hl : l ∈ pl.home) (hrank : ∀ l' ∈ pl.home, sp.rank S1 sp.winner l ≤ sp.rank S1 sp.winner l')
    (hst : (l.v, true) ∈ sp.termAt sp.winner j → 1 ≤ S1.f l.v → sp.StartOK S1.f j l.v)
    (hQ : ∃ g p n jj, Q = .route l.x g p n jj)
    (hq2 : ∀ v s, S2.q v s = if v = l.v ∧ s = sp.winner then Q else .home)
    (hf2 : S2.f = S1.f) (hR2 : S2.R = S1.R) (htl2 : S2.tl = S1.tl)
    (hpl2 : sp.termPlan S2 sp.winner j = some pl2) : sp.BlockOK S2 j pl2 := by
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hYX : sp.loser ≠ sp.winner := fun h => hXY h.symm
  obtain ⟨gQ, pQ, nQ, jQ, rfl⟩ := hQ
  have hpos : ∀ v g, (v, g) ∈ sp.termAt sp.winner j → 1 ≤ S1.f v → g = true := by
    intro v g hv hf
    have := List.all_eq_true.mp hhold (v, g) hv
    cases g
    · simp at this; omega
    · rfl
  -- a queen at home in the plan after the launch, that can be shut in
  have key : ∀ l' ∈ pl2.home, blockable S2 sp.winner l' = true →
      (l'.v, true) ∈ sp.termAt sp.winner j ∧ l'.v ≠ l.v ∧ 1 ≤ S1.f l'.v ∧ l' ∈ pl.home ∧
      blockable S1 sp.winner l' = true := by
    intro l' hl' hb'
    obtain ⟨hlt', hlq', hlx'⟩ := (sp.mem_home hpl2).mp hl'
    have hne : l'.v ≠ l.v := by
      intro h; rw [hq2] at hlq'; simp [h] at hlq'
    have hf' : 1 ≤ S1.f l'.v := by
      unfold blockable at hb'; rw [hf2] at hb'; simp at hb'; exact hb'.1
    refine ⟨hpos _ _ hlt' hf' ▸ hlt', hne, hf', (sp.mem_home hpl).mpr ⟨hlt', hq1 _ _, ?_⟩, ?_⟩
    · rw [← hlx']
      exact (sp.homeExit_congr (shut_congr (by rw [hq2, hq1]; simp) (by rw [hf2]))
        (by rw [hf2])).symm
    · simp [blockable, hf', hq1]
  intro l' hl' hb'
  obtain ⟨hlt', hne', hf', hl'1, hb1'⟩ := key l' hl' hb'
  -- the first queen out could be shut in too, and is in danger if this one is
  have hrk := hrank l' hl'1
  have hr1 : sp.rank S1 sp.winner l' ≤ 1 := by
    simp only [rank, hb1', ↓reduceIte]; split <;> omega
  have hbl : blockable S1 sp.winner l = true := by
    cases hb : blockable S1 sp.winner l
    · have : sp.rank S1 sp.winner l = 2 := by simp [rank, danger, hb]
      omega
    · rfl
  have hfl : 1 ≤ S1.f l.v := by simp [blockable] at hbl; exact hbl.1
  obtain ⟨hlt, -, hlx⟩ := (sp.mem_home hpl).mp hl
  have hgl := hpos _ _ hlt hfl
  have hdang : sp.Danger S1.f l'.v → sp.Danger S1.f l.v := by
    intro hD
    have h0 : sp.danger S1 sp.winner l' = true := (sp.danger_home hq1).mpr ⟨hf', hD⟩
    have hr0 : sp.rank S1 sp.winner l' = 0 := by simp [rank, h0]
    have hdl : sp.danger S1 sp.winner l = true := by
      cases hd : sp.danger S1 sp.winner l
      · have : 1 ≤ sp.rank S1 sp.winner l := by
          simp only [rank, hd, Bool.false_eq_true, ↓reduceIte]; split <;> omega
        omega
      · rfl
    exact ((sp.danger_home hq1).mp hdl).2
  obtain ⟨huniq, hbp⟩ := hst (hgl ▸ hlt) hfl l'.v hlt' hne' hf' hdang
  refine ⟨⟨H.clock _ (hpush _ hf'), fun v x g p n jj hv => ?_, by rw [hR2]; exact hRY, ?_⟩,
    fun l'' hl'' hb'' => huniq l''.v (key l'' hl'' hb'').1 (key l'' hl'' hb'').2.1
      (key l'' hl'' hb'').2.2.1⟩
  · -- the only queen of the winner's out is the first, by her exit, which is not eF
    rw [hq2] at hv
    split at hv
    · cases hv
      rw [hgl] at hlx
      exact sp.homeExit_true_ne_F hlx
    · cases hv
  · rcases hbp with ⟨h1, h2⟩ | hb
    · refine Or.inl ⟨fun v hv ho hp => ?_, fun jY hjY c hc => ?_, fun jY g hg hjY c hc => ?_,
        fun v => Or.inl (by rw [hq2]; simp [hYX]), by rw [htl2]; exact htlY⟩
      · unfold freeT at hv
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hv
        rw [hf2]; exact h1 v hv.1 ho hp
      · exact (sp.termCost_home (HP.len _ jY hjY) (by rw [htl2]; exact htlY)
          (fun v => Or.inl (by rw [hq2]; simp [hYX])) c hc).1
      · exact (sp.termCost_home (HP.len _ jY hjY) (by rw [htl2]; exact htlY)
          (fun v => Or.inl (by rw [hq2]; simp [hYX])) c hc).2 rfl
          (by rw [hf2]; exact h2 jY g hjY hg)
    · refine Or.inr (fun jY hjY c hc => ?_)
      obtain ⟨v, g, hv, ho, hfv⟩ := hb jY hjY
      exact sp.termCost_home_other (HP.len _ jY hjY) (by rw [htl2]; exact htlY)
        (fun v => Or.inl (by rw [hq2]; simp [hYX])) hv ho (by rw [hf2]; exact hfv) c hc

/-- **The winner's good push**: at its turn, every queen at home, no term of its holding and its
    G₃ game won, the strategy pushes a pawn that wins the G₃ game, and the push phase goes on. -/
theorem winner_push (H : sp.Hyp) (HP : sp.HypP) {Reach : (Nat → Nat) → Prop} {S1 : State}
    (hT1 : S1.turn = sp.winner) (hq1 : ∀ v s, S1.q v s = .home) (hR1 : ∀ s, S1.R s = none)
    (htlX1 : S1.tl sp.winner = sp.c) (htlY1 : S1.tl sp.loser = sp.c) (htg1 : S1.tg = none)
    (hf1 : ∀ v, S1.f v ≠ 0 → S1.f v = 1 ∧ sp.pushable v = true)
    (hX : sp.holdsAt S1.f sp.winner = false) (hg3 : sp.g3wins sp.nc S1.f sp.winner = true)
    (hreach : ∀ v, v ∈ sp.pushes S1.f sp.winner → sp.goodPush S1.f sp.winner v = true →
      Reach (upd S1.f v)) :
    ∃ m, sp.sigma S1 = some m ∧ sp.PushInv Reach m.2 ∧ zerosN m.2 sp.nc + 1 ≤ zerosN S1 sp.nc := by
  have hWo : sp.winner.opp = sp.loser := rfl
  have hfle1 : ∀ v, S1.f v ≤ 1 := by
    intro v
    by_cases h0 : S1.f v = 0
    · omega
    · exact Nat.le_of_eq (hf1 v h0).1
  have hshut1 : ∀ v s, shut S1 v s = false :=
    fun v s => shut_of_not_route (fun x g p n jj h => by rw [hq1] at h; cases h)
  have hnoR1 : ∀ v x g p n jj, S1.q v S1.turn ≠ .route x g p n jj := by
    intro v x g p n jj h; rw [hq1] at h; cases h
  have hsig := sp.sigma_home (S := S1) (by rw [hR1])
    (sp.complete_false hT1 (by rw [hT1]; exact H.ne) hnoR1)
    (sp.find_pxQ_none (fun i _ => sp.exposed_false (Or.inl (hq1 _ _)))) htg1 (sp.out_false hq1)
  rw [hT1] at hsig
  have hnone : (sp.termIdx sp.winner).find?
      (fun jj => (sp.termPlan S1 sp.winner jj).map (·.r) == some sp.L) = none := by
    rw [List.find?_eq_none]
    intro jj hjj
    simp only [termIdx, List.mem_range] at hjj
    cases hpl : sp.termPlan S1 sp.winner jj with
    | none => simp
    | some pl =>
      have := (sp.termPlan_home HP hjj (fun v => hq1 v _) (fun v => hshut1 v _) hfle1 htlX1).2 pl
        hpl (sp.not_holds hX hjj)
      simp; omega
  rw [hnone] at hsig
  simp only at hsig
  obtain ⟨v, hv, hgood⟩ := sp.g3wins_good hg3
  obtain ⟨v', hv'⟩ : ∃ v', (sp.pushes S1.f sp.winner).find? (sp.goodPush S1.f sp.winner) = some v' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨v, hv, hgood⟩)
  have hv'mem := List.mem_of_find?_eq_some hv'
  have hv'good := List.find?_some hv'
  rw [hv'] at hsig
  obtain ⟨hv'nc, hv'o, hv'p, hv'f⟩ := sp.mem_pushes.mp hv'mem
  have hmem := sp.set_mem hv'nc (by rw [hT1]; exact hv'o) hv'p hv'f
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    (sp.find_moves_isSome (p := fun k => k == Kind.set v') hmem (by simp))
  obtain ⟨hmv2, hk2⟩ := sp.find_moves (p := fun k => k == Kind.set v') hm
  obtain ⟨k2, S2⟩ := m
  simp only [beq_iff_eq] at hk2; subst hk2
  have hmono2 : ∀ w, S1.f w ≤ S2.f w := sp.mv_f_mono hmv2
  obtain ⟨rfl, -, -, -, -⟩ := sp.set_inv hmv2
  refine ⟨_, hsig.trans hm, ?_, ?_⟩
  · have hf2 : (S1.next.setF v' 1).f = upd S1.f v' := upd_f S1 v'
    have hgood' := hv'good
    unfold goodPush at hgood'
    rw [hWo] at hgood'
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hgood'
    have hnoY2 : sp.holdsAt (S1.next.setF v' 1).f sp.loser = false := by rw [hf2]; exact hgood'.1
    refine ⟨⟨by simp [hT1]; rfl, fun w => by simp [hq1], fun w => Or.inl (by simp [hq1]),
      by simp [hR1], by simp [hR1], by simp [htlY1], by simp [htg1],
      sp.home_terms HP (fun w => by simp [hq1]) (by simp [htlY1]) hnoY2⟩,
      fun w => by simp [hq1], by simp [htlX1], fun w hw => ?_, hnoY2, ?_, ?_⟩
    · rw [hf2] at hw ⊢
      unfold upd at hw ⊢
      by_cases h1 : w = v'
      · subst h1; simp [hv'p]
      · simp only [h1, ↓reduceIte] at hw ⊢; exact hf1 w hw
    · rw [hf2]
      intro w hw
      have := List.all_eq_true.mp hgood'.2 w hw
      simpa using this
    · rw [hf2]
      exact hreach v' hv'mem hv'good
  · have := zerosN_push hmono2 hv'f (by simp) _ hv'nc
    dsimp only
    omega

/-- **The loser pushes in the push phase.** If that makes a term of the winner's hold, the
    strategy attacks the first such term, whose plan then needs `L - 1` moves (the attack's
    invariant, with `BlockOK` from the encoding's `StartOK`); otherwise it makes a good push, and
    the push phase goes on. -/
theorem push_reply (H : sp.Hyp) (HP : sp.HypP) {Reach : (Nat → Nat) → Prop}
    (hreach : ∀ f u v, Reach f → u ∈ sp.pushes f sp.loser →
      sp.holdsAt (upd f u) sp.winner = false → v ∈ sp.pushes (upd f u) sp.winner →
      sp.goodPush (upd f u) sp.winner v = true → Reach (upd (upd f u) v))
    (hstart : ∀ f u j v0, Reach f → sp.holdsAt f sp.loser = false → u ∈ sp.pushes f sp.loser →
      j < (sp.terms sp.winner).length → sp.termHolds (upd f u) sp.winner j = true →
      (∀ j', j' < j → sp.termHolds (upd f u) sp.winner j' = false) →
      (v0, true) ∈ sp.termAt sp.winner j → 1 ≤ upd f u v0 → sp.StartOK (upd f u) j v0)
    {S S1 : State} {u : Nat} (hP : sp.PushInv Reach S) (hmv : sp.Mv S (.set u, S1)) :
    ∃ m, sp.sigma S1 = some m ∧
      ((sp.PushInv Reach m.2 ∧ zerosN m.2 sp.nc + 2 ≤ zerosN S sp.nc) ∨
       (∃ j pl, m.2.tg = some j ∧ sp.termPlan m.2 sp.winner j = some pl ∧
         sp.AttackInv m.2 j pl ∧ pl.r + 1 = sp.L ∧
         zerosN m.2 sp.nc + 1 ≤ zerosN S sp.nc ∧
         aliveN m.2 sp.loser sp.nc = aliveN S sp.loser sp.nc)) := by
  have hI := hP.home
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hYX : sp.loser ≠ sp.winner := fun h => hXY h.symm
  have hWo : sp.winner.opp = sp.loser := rfl
  have hL := H.L2
  have ht := H.t2
  obtain ⟨rfl, hu, ho, hp, hf⟩ := sp.set_inv hmv
  rw [hT] at ho
  have hupush : u ∈ sp.pushes S.f sp.loser := sp.mem_pushes.mpr ⟨hu, ho, hp, hf⟩
  have hmono1 : ∀ v, S.f v ≤ (S.next.setF u 1).f v := sp.mv_f_mono hmv
  generalize hS1 : S.next.setF u 1 = S1 at hmono1
  have hT1 : S1.turn = sp.winner := by rw [← hS1]; simp [hT, loser_opp]
  have hq1 : ∀ v s, S1.q v s = .home := by
    intro v s; rw [← hS1]; simp only [State.setF_q, State.next_q]
    rcases sp.side_cases s with rfl | rfl
    · exact hI.qX v
    · exact hP.qY v
  have hf1 : S1.f = upd S.f u := by rw [← hS1]; exact upd_f S u
  have hR1 : ∀ s, S1.R s = none := by
    intro s; rw [← hS1]; simp only [State.setF_R, State.next_R]
    rcases sp.side_cases s with rfl | rfl
    · exact hI.RX
    · exact hI.RY
  have htlX1 : S1.tl sp.winner = sp.c := by rw [← hS1]; simpa using hP.tlX
  have htlY1 : S1.tl sp.loser = sp.c := by rw [← hS1]; simpa using hI.tlY
  have htg1 : S1.tg = none := by rw [← hS1]; simpa using hI.tg
  have hfle1 : ∀ v, S1.f v ≤ 1 := by
    intro v; rw [hf1]; unfold upd
    split
    · exact Nat.le_refl _
    · by_cases h0 : S.f v = 0
      · omega
      · exact Nat.le_of_eq (hP.f1 v h0).1
  have hshut1 : ∀ v s, shut S1 v s = false :=
    fun v s => shut_of_not_route (fun x g p n jj h => by rw [hq1] at h; cases h)
  have hnoR1 : ∀ v x g p n jj, S1.q v S1.turn ≠ .route x g p n jj := by
    intro v x g p n jj h; rw [hq1] at h; cases h
  have hsig := sp.sigma_home (S := S1) (by rw [hR1])
    (sp.complete_false hT1 (by rw [hT1]; exact H.ne) hnoR1)
    (sp.find_pxQ_none (fun i _ => sp.exposed_false (Or.inl (hq1 _ _)))) htg1 (sp.out_false hq1)
  rw [hT1] at hsig
  have hzu : zerosN S1 sp.nc + 1 ≤ zerosN S sp.nc :=
    zerosN_push hmono1 hf (by rw [hf1]; simp [upd]) _ hu
  cases hX : sp.holdsAt S1.f sp.winner with
  | false =>
    -- no term of the winner's holds: it makes a good push
    have hg3 : sp.g3wins sp.nc S1.f sp.winner = true := by
      rcases hP.g3 u hupush with h | h
      · rw [hf1, h] at hX; cases hX
      · rw [hf1]; exact h
    have hf1' : ∀ v, S1.f v ≠ 0 → S1.f v = 1 ∧ sp.pushable v = true := by
      intro v hv
      rw [hf1] at hv ⊢
      unfold upd at hv ⊢
      by_cases h1 : v = u
      · subst h1; simp [hp]
      · simp only [h1, ↓reduceIte] at hv ⊢; exact hP.f1 v hv
    obtain ⟨m, hm, hP2, hz2⟩ := sp.winner_push H HP hT1 hq1 hR1 htlX1 htlY1 htg1 hf1' hX hg3
      (fun v hv hgood => by
        rw [hf1] at hv hgood ⊢
        exact hreach S.f u v hP.reach hupush (by rw [← hf1]; exact hX) hv hgood)
    exact ⟨m, hm, Or.inl ⟨hP2, by omega⟩⟩
  | true =>
    -- a term of the winner's holds: it attacks the first one that needs exactly `L` moves
    obtain ⟨j0, hj0, hall⟩ := sp.holdsAt_iff.mp hX
    obtain ⟨pl0, hpl0, hr0⟩ :=
      (sp.termPlan_home HP hj0 (fun v => hq1 v _) (fun v => hshut1 v _) hfle1 htlX1).1 hall
    obtain ⟨j, hj⟩ : ∃ j, (sp.termIdx sp.winner).find?
        (fun jj => (sp.termPlan S1 sp.winner jj).map (·.r) == some sp.L) = some j :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨j0, by simp [termIdx, hj0], by simp [hpl0, hr0]⟩)
    have hjlt : j < (sp.terms sp.winner).length := by
      have := List.mem_of_find?_eq_some hj; simpa [termIdx] using this
    have hjp := List.find?_some hj
    obtain ⟨pl, hpl, hr⟩ : ∃ pl, sp.termPlan S1 sp.winner j = some pl ∧ pl.r = sp.L := by
      cases h : sp.termPlan S1 sp.winner j with
      | none => rw [h] at hjp; simp at hjp
      | some pl => rw [h] at hjp; simp at hjp; exact ⟨pl, rfl, hjp⟩
    rw [hj] at hsig
    simp only [hpl] at hsig
    have hne : pl.home ≠ [] := by
      obtain ⟨⟨v0, g0⟩, hl0⟩ := List.exists_mem_of_ne_nil _ (H.ne j hjlt)
      obtain ⟨a, ha⟩ := sp.planLit_of_plan hpl hl0
      obtain ⟨x0, hx0, -⟩ := sp.planLit_home (hq1 v0 _) ha
      intro h
      have := (sp.mem_home hpl (h := Home.mk v0 g0 x0)).mpr ⟨hl0, hq1 v0 _, hx0⟩
      rw [h] at this; cases this
    obtain ⟨m0, hm0, hcase⟩ := sp.pick_next hT1 (by rw [hT1]; exact hpl) (by rw [hT1]; exact hjlt)
      (by rw [hT1]; exact H.nc _ j) (Or.inl hne)
    rw [hT1] at hm0
    rw [hm0] at hsig
    simp only [Option.map_some] at hsig
    obtain ⟨l, hl, -, hrank, rfl⟩ := hcase.resolve_right
      (fun ⟨v, _, x, g, p, n, jj, hqv, _⟩ => by rw [hq1] at hqv; cases hqv)
    rw [hT1] at hrank
    obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hpl).mp hl
    obtain ⟨-, hok, hng⟩ := sp.homeExit_ok hlx
    have hc0 : sp.t ≤ sp.exitCost l.x l.g ∧ sp.exitCost l.x l.g ≤ sp.t + 1 := by
      unfold exitCost; split <;> omega
    have hsig' : sp.sigma S1 = some (Kind.launch l.v l.x l.g,
        ({ S1.next.setQ l.v sp.winner (.route l.x l.g 1 (sp.exitCost l.x l.g) none)
          with tg := some j } : State)) := by
      rw [hsig, hT1]
    clear hsig
    generalize hS2 : ({ S1.next.setQ l.v sp.winner (.route l.x l.g 1 (sp.exitCost l.x l.g) none)
      with tg := some j } : State) = S2 at hsig'
    have hq2 : ∀ v s, S2.q v s =
        if v = l.v ∧ s = sp.winner then .route l.x l.g 1 (sp.exitCost l.x l.g) none else .home := by
      intro v s; rw [← hS2]; simp [hq1]
    have hf2 : S2.f = S1.f := by rw [← hS2]; rfl
    have hR2 : S2.R = S1.R := by rw [← hS2]; rfl
    have htl2 : S2.tl = S1.tl := by rw [← hS2]; rfl
    have htg2 : S2.tg = some j := by rw [← hS2]
    have hT2 : S2.turn = sp.loser := by rw [← hS2]; simp [hT1]; rfl
    -- the plan, one move on
    have ha : sp.planLit S1 sp.winner j (l.v, l.g) = some (sp.exitCost l.x l.g) := by
      simp [planLit, hq1, hlx]
    have ha' : sp.planLit S2 sp.winner j (l.v, l.g) = some (sp.exitCost l.x l.g - 1) := by
      simp only [planLit, hq2, and_self, ↓reduceIte, bne_self_eq_false, Bool.false_or]
      have : (1 == sp.exitCost l.x l.g) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp [this]
    have hlit : ∀ l' ∈ sp.termAt sp.winner j, l'.1 ≠ l.v →
        sp.planLit S2 sp.winner j l' = sp.planLit S1 sp.winner j l' := by
      intro l' _ hne'
      refine sp.planLit_congr (by rw [hq2, hq1]; simp [hne']) (fun _ => ?_)
      exact sp.homeExit_congr (shut_congr (by rw [hq2, hq1]; simp) (by rw [hf2]))
        (by rw [hf2])
    obtain ⟨pl2, hpl2, hr2⟩ := sp.plan_change hpl (H.ndX j) hlt hlit ha ha' (by rw [htl2])
    have hr2' : pl2.r + 1 = sp.L := by omega
    -- the target holds, and no term before it does
    have hhold : sp.termHolds S1.f sp.winner j = true := by
      cases hh : sp.termHolds S1.f sp.winner j
      · have := (sp.termPlan_home HP hjlt (fun v => hq1 v _) (fun v => hshut1 v _) hfle1
          htlX1).2 pl hpl hh
        omega
      · rfl
    have hfirst : ∀ j', j' < j → sp.termHolds S1.f sp.winner j' = false := by
      intro j' hj'
      have hp' := find?_range_lt hj j' hj'
      cases hh : sp.termHolds S1.f sp.winner j'
      · rfl
      · obtain ⟨pl', hpl', hr'⟩ := (sp.termPlan_home HP (by omega) (fun v => hq1 v _)
          (fun v => hshut1 v _) hfle1 htlX1).1 hh
        simp [hpl', hr'] at hp'
    have hpush1 : ∀ v, 1 ≤ S1.f v → sp.pushable v = true := by
      intro v hv
      rw [hf1] at hv; unfold upd at hv
      by_cases hvu : v = u
      · subst hvu; exact hp
      · simp only [hvu, ↓reduceIte] at hv; exact (hP.f1 v (by omega)).2
    have hst : (l.v, true) ∈ sp.termAt sp.winner j → 1 ≤ S1.f l.v → sp.StartOK S1.f j l.v := by
      intro h1 h2
      rw [hf1] at h2 hhold hfirst ⊢
      exact hstart S.f u j l.v hP.reach hP.noY hupush hjlt hhold hfirst h1 h2
    have hblk : sp.BlockOK S2 j pl2 := sp.blockOK_start H HP hq1 htlY1 (hR1 _) hpush1 hpl hhold hl
      hrank hst ⟨l.g, 1, sp.exitCost l.x l.g, none, rfl⟩ hq2 hf2 hR2 htl2 hpl2
    refine ⟨_, hsig', Or.inr ⟨j, pl2, htg2, hpl2, ?_, hr2', ?_, ?_⟩⟩
    · dsimp only
      refine ⟨hT2, htg2, hjlt, by rw [hR2]; exact hR1 _, hpl2, by omega, ?_, by rw [htl2, htlX1]; exact HP.c1,
        by rw [htl2, htlY1]; exact HP.c1, fun i hiX => sp.exposed_false (Or.inl ?_), fun i hi => ?_,
        fun v hv => ?_, fun i s x g p n jj h => ?_, fun i x g p n jj h hx => ?_,
        fun l' _ x g p n jj => ?_, hblk⟩
      · rw [hr2']
        refine ⟨by simp [clockLeast, hR2, hR1], fun jY hjY c hc => ?_⟩
        exact (sp.termCost_home (HP.len _ jY hjY) (by rw [htl2, htlY1])
          (fun v => Or.inl (by rw [hq2]; simp [hYX])) c hc).1
      · rw [hiX, hWo, hq2]; simp [hYX]
      · by_cases hil : i = l.v
        · subst hil
          have := sp.exposed_launch (S := S1) (by rw [hi, loser_opp]) hok hng
          exact (sp.exposed_congr (S' := S2)
            (S := S1.next.setQ l.v sp.winner (.route l.x l.g 1 (sp.exitCost l.x l.g) none))
            (by rw [← hS2]) (by rw [← hS2])).trans this
        · apply sp.exposed_false
          rw [hi, show sp.loser.opp = sp.winner from loser_opp sp, hq2]
          simp [hil]
      · rw [hq2]
        have : v ≠ l.v := fun h => hv l.g (h ▸ hlt)
        simp [this]
      · rw [hq2] at h
        split at h
        · cases h; omega
        · cases h
      · rw [hq2] at h
        split at h
        · next hh =>
          obtain ⟨rfl, -⟩ := hh
          cases h
          rw [hf2]
          exact sp.launch_T hok hng hx
        · cases h
      · rw [hq2]; simp [hYX]
    · have := zerosN_congr (S := S1) (S' := S2) (fun v => by rw [hf2]) sp.nc
      dsimp only
      omega
    · exact aliveN_congr _ (fun v _ => by dsimp only; rw [hq2]; simp [hYX, hP.qY])

/-- **The push phase wins.** From the push phase, the loser has no mate, and the strategy mates
    within twice `L` moves plus the unset pawns plus the controllers. Two facts come from the
    spec's encoding: `Reach` holds of the pawns after each round of the G₃ game the strategy plays
    (`hreach`), and `StartOK` where a push of the loser's makes a term of the winner's hold
    (`hstart`). -/
theorem push_wins (H : sp.Hyp) (HP : sp.HypP) {Reach : (Nat → Nat) → Prop}
    (hreach : ∀ f u v, Reach f → u ∈ sp.pushes f sp.loser →
      sp.holdsAt (upd f u) sp.winner = false → v ∈ sp.pushes (upd f u) sp.winner →
      sp.goodPush (upd f u) sp.winner v = true → Reach (upd (upd f u) v))
    (hstart : ∀ f u j v0, Reach f → sp.holdsAt f sp.loser = false → u ∈ sp.pushes f sp.loser →
      j < (sp.terms sp.winner).length → sp.termHolds (upd f u) sp.winner j = true →
      (∀ j', j' < j → sp.termHolds (upd f u) sp.winner j' = false) →
      (v0, true) ∈ sp.termAt sp.winner j → 1 ≤ upd f u v0 → sp.StartOK (upd f u) j v0) :
    ∀ n (S : State), sp.PushInv Reach S → zerosN S sp.nc + 2 * sp.L + sp.nc ≤ n →
      ∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2 := by
  intro n
  induction n with
  | zero => intro S _ hn; have := H.L2; omega
  | succ n ih =>
    intro S hP hn m hm
    obtain ⟨k, S1⟩ := m
    have hmv := sp.mem_moves hm
    have hI := hP.home
    have hT := hI.turn
    have hL := H.L2
    refine ⟨(sp.mv_not_mated hmv (by rw [hT]; exact H.ndY) (sp.home_needs2 H hI)
      (by rw [hT, hI.tlY]; exact HP.c1)).1, ?_⟩
    have halN : aliveN S sp.loser sp.nc ≤ sp.nc := aliveN_le_k _ _ _
    rcases sp.home_moves H hI hmv with ⟨u, rfl⟩ | ⟨i, x, g, rfl⟩ | ⟨i, rfl⟩ | rfl
    · obtain ⟨hS1, hu, ho, hp, hf⟩ := sp.set_inv hmv
      have hupush : u ∈ sp.pushes S.f sp.loser := sp.mem_pushes.mpr ⟨hu, by rw [ho, hT], hp, hf⟩
      obtain ⟨m2, hsig, hcase⟩ := sp.push_reply H HP hreach hstart hP hmv
      refine ⟨m2, hsig, Or.inr ?_⟩
      rcases hcase with ⟨hP2, hz⟩ | ⟨j, pl, htg, hpl, hAI, hr, hz, hal⟩
      · exact ih m2.2 hP2 (by omega)
      · exact sp.attack_wins H n m2.2 j pl hAI (by omega)
    · by_cases hg : sp.Guarded S.turn i (S.f i) x g
      · obtain ⟨m2, hsig, hS2, hal⟩ := sp.capture_home H HP hI hmv hg
        exact ⟨m2, hsig, Or.inr (sp.stopped_wins H HP n m2.2 hS2 (by omega))⟩
      · obtain ⟨need, hS1, hx, hq, hi⟩ := sp.launch_inv hmv
        have hc : sp.clockOK i sp.winner = true := by
          rcases sp.side_cases (sp.owner i) with h | h
          · exact HP.clockX i h
          · apply H.clock
            rw [hT] at hx
            have h1 : 1 ≤ S.f i := by
              unfold ExitOK at hx
              rcases hx with ⟨_, hf, -⟩ | ⟨ho', -⟩ | ⟨ho', -⟩ | ⟨ho', -⟩ | ⟨ho', -⟩ | ⟨ho', -⟩
              · exact hf
              all_goals exact absurd h ho'
            exact (hP.f1 i (by omega)).2
        refine sp.clock_reply_home H HP hI hmv (Or.inr (Or.inl ⟨i, x, g, rfl, hg⟩))
          ⟨i, hi, ?_, ?_, hc⟩ (by omega)
        all_goals (rw [hS1, hT]; simp)
    · exact sp.qxE_reply H HP hI hmv (by omega)
    · cases hmv with
      | wait _ ho =>
        rw [sp.out_false (fun v s => by
          rcases sp.side_cases s with rfl | rfl
          · exact hI.qX v
          · exact hP.qY v)] at ho
        cases ho

end Spec

end LatticeChess.Race

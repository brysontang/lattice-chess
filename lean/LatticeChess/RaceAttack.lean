/-
  Lattice Chess N×N — The race game: the winner's attack wins
  ===========================================================
  The attack phase of item 9's argument (docs/PSPACE-PLAN.md). At the loser's turn (`AttackInv`),
  the winner attacks one term `j` of its own, whose plan (`termPlan`, RacePlan.lean) needs
  `pl.r < L` more moves, and the loser needs more than that, a push that makes a queen of the
  target take the detour counting as free (`freeT`). No queen stands on a guarded exit, the
  winner's queens off the target are at home, and at most one queen of the target at home can be
  shut in, harmlessly (`BlockOK`, `BlockData`: the winner has a clock there, and the loser needs
  `L` moves or more once it has shut her in, by case (a) or (b) of the blocking argument).

  The winner's strategy answers each move of the loser's (`attack_wins`):
  * a stop on a guarded exit, by taking the queen (`capture_reply`);
  * shutting in a queen of the target, by the clock it falls back on there, which then wins by
    `clock_wins` (RaceClock.lean) (`block_reply`);
  * any other move (`loser_mid`, by `mid_keep` and `mid_push`), by the altar or the target's next
    move, or a clock if the target needs all `L` moves (`mid_reply`).
  Each answer lowers the plan's count plus the loser's unpushed pawns plus its queens on the board,
  so the winner mates within that many moves and `L` (`Cont`).

  `Hyp` is what the proof needs of the spec: terms name each controller once and only controllers
  that exist, routes take two moves or more, each pushable controller has a clock for the winner,
  and no term of the winner's is empty.
-/
import LatticeChess.RacePlan

namespace LatticeChess.Race

/-- The pawns still unset among controllers `0 … k - 1`. -/
def zerosN (S : State) : Nat → Nat
  | 0 => 0
  | k + 1 => zerosN S k + (if S.f k = 0 then 1 else 0)

theorem zerosN_mono {S S' : State} (h : ∀ v, S.f v ≤ S'.f v) : ∀ k, zerosN S' k ≤ zerosN S k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := zerosN_mono h k
    have := h k
    simp only [zerosN]
    split <;> split <;> omega

theorem zerosN_push {S S' : State} {u : Nat} (h : ∀ v, S.f v ≤ S'.f v) (hu : S.f u = 0)
    (hu' : S'.f u ≠ 0) : ∀ k, u < k → zerosN S' k + 1 ≤ zerosN S k
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, hk => by
    simp only [zerosN]
    by_cases hku : k = u
    · subst hku
      have := zerosN_mono h k
      simp [hu, hu']; omega
    · have ih := zerosN_push h hu hu' k (by omega)
      have := h k
      split <;> split <;> omega

theorem aliveN_le {S S' : State} {s : Side} (h : ∀ v, S.q v s = .dead → S'.q v s = .dead) :
    ∀ k, aliveN S' s k ≤ aliveN S s k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := aliveN_le h k
    simp only [aliveN]
    by_cases hk : S.q k s = .dead
    · simp [h k hk]; omega
    · simp only [hk, ↓reduceIte]; split <;> omega

namespace Spec

variable (sp : Spec)

/-- What the proof that the winner's strategy wins needs of the spec: terms name each controller
    once and only controllers that exist, routes are at least two moves long, each pushable
    controller has a clock for the winner, the winner's terms are not empty, and the loser's have
    `k` literals each. -/
structure Hyp : Prop where
  ndX : ∀ j, ((sp.termAt sp.winner j).map Prod.fst).Nodup
  ndY : ∀ j, ((sp.termAt sp.loser j).map Prod.fst).Nodup
  nc : ∀ s j, ∀ l ∈ sp.termAt s j, l.1 < sp.nc
  t2 : 2 ≤ sp.t
  L2 : 2 ≤ sp.L
  clock : ∀ v, sp.pushable v = true → sp.clockOK v sp.winner = true
  ne : ∀ j, j < (sp.terms sp.winner).length → sp.termAt sp.winner j ≠ []
  lenY : ∀ j, j < (sp.terms sp.loser).length → (sp.termAt sp.loser j).length = sp.k

/-- The loser's pushes that its count gets for free: they make the winner's target take the
    detour, which costs the winner the same move. -/
def freeT (S : State) (j : Nat) (v : Nat) : Bool :=
  (sp.termAt sp.winner j).contains (v, false) && S.q v sp.winner == .home

/-- Why a queen of the target that the loser can shut in does no harm (item 9): the winner has a
    clock there, no queen of its out by eF, the loser no clock, and either (a) no free push, each
    term of the loser's needs `L` moves and `L + 1` if it names the controller, and the loser's
    queens are at home or taken with its altar untouched (so that a queen it sends out, crossing
    over, saves no term a move), or (b) each needs `L + 1` even with every push free. -/
def BlockData (S : State) (j : Nat) (i : Nat) : Prop :=
  sp.clockOK i sp.winner = true ∧
  (∀ v x g p n jj, S.q v sp.winner = .route x g p n jj → x ≠ .F) ∧
  S.R sp.loser = none ∧
  (((∀ v, sp.freeT S j v = true → sp.owner v = sp.loser → sp.pushable v = true → S.f v ≠ 0) ∧
     (∀ jY, jY < (sp.terms sp.loser).length → ∀ c,
       sp.termCost S sp.loser (fun _ => false) jY = some c → sp.L ≤ c) ∧
     (∀ jY g, (i, g) ∈ sp.termAt sp.loser jY → jY < (sp.terms sp.loser).length → ∀ c,
       sp.termCost S sp.loser (fun _ => false) jY = some c → sp.L + 1 ≤ c) ∧
     (∀ v, S.q v sp.loser = .home ∨ S.q v sp.loser = .dead) ∧ S.tl sp.loser = sp.c) ∨
   (∀ jY, jY < (sp.terms sp.loser).length → ∀ c,
       sp.termCost S sp.loser (fun _ => true) jY = some c → sp.L + 1 ≤ c))

/-- At most one literal of the target at home can be shut in, and then harmlessly. -/
def BlockOK (S : State) (j : Nat) (pl : Plan) : Prop :=
  ∀ l ∈ pl.home, blockable S sp.winner l = true →
    sp.BlockData S j l.v ∧ ∀ l' ∈ pl.home, blockable S sp.winner l' = true → l'.v = l.v

/-- **The attack phase, at the loser's turn** (item 9): the winner attacks term `j`, which still
    needs `pl.r < L` moves, the loser needs more, no queen stands on a guarded exit, and at most one
    queen of the target at home can be shut in, harmlessly. -/
structure AttackInv (S : State) (j : Nat) (pl : Plan) : Prop where
  turn : S.turn = sp.loser
  tg : S.tg = some j
  hj : j < (sp.terms sp.winner).length
  hRX : S.R sp.winner = none
  plan : sp.termPlan S sp.winner j = some pl
  lt : pl.r < sp.L
  needs : sp.NeedsGE S sp.loser (sp.freeT S j) (pl.r + 1)
  tlX : 0 < S.tl sp.winner
  tlY : 0 < S.tl sp.loser
  noExpY : ∀ i, sp.owner i = sp.winner → sp.exposed S i = false
  noExpX : ∀ i, sp.owner i = sp.loser → sp.exposed S i = false
  others : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home
  routes : ∀ i s x g p n jj, S.q i s = .route x g p n jj → sp.t ≤ n ∧ n ≤ sp.t + 1 ∧ 1 ≤ p ∧ p ≤ n
  xT : ∀ i x g p n jj, S.q i sp.winner = .route x g p n jj → x = .T → 1 ≤ S.f i
  homeY : ∀ l ∈ pl.home, ∀ x g p n jj, S.q l.v sp.loser ≠ .route x g p n jj
  blk : sp.BlockOK S j pl

/-! ## The count, term by term -/

theorem fromHome_free_mono {S : State} {s : Side} {free free' : Nat → Bool}
    (h : ∀ v, free' v = true → free v = true) (v : Nat) (g : Bool) :
    Drop0 (sp.fromHome S s free' v g) (sp.fromHome S s free v g) := by
  intro y hy
  unfold fromHome at hy ⊢
  by_cases ho : sp.owner v = s
  · simp only [ho, ↓reduceIte] at hy ⊢
    cases g
    · simp at hy
    · simp only [↓reduceIte] at hy ⊢
      by_cases hf : 1 ≤ S.f v
      · simp only [hf, ↓reduceIte] at hy ⊢; exact ⟨y, hy, Nat.le_refl _⟩
      · simp only [hf, ↓reduceIte] at hy ⊢
        cases hp : sp.pushable v
        · simp [hp] at hy
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hy ⊢
          refine ⟨_, rfl, ?_⟩
          cases hf' : free' v
          · simp only [hf', Bool.false_eq_true, ↓reduceIte] at hy; subst hy; split <;> omega
          · simp only [hf', ↓reduceIte] at hy; subst hy; simp [h v hf']
  · simp only [ho, ↓reduceIte] at hy ⊢; exact ⟨y, hy, Nat.le_refl _⟩

theorem qCost_mono0 {q : Queen} {fh fh' : Option Nat} {j : Nat} {g : Bool} (h : Drop0 fh' fh) :
    Drop0 (qCost q fh' j g) (qCost q fh j g) := by
  intro y hy
  cases q with
  | home => exact h y hy
  | route x g' p n jj =>
    simp only [qCost] at hy ⊢
    split at hy
    · exact ⟨y, by simp_all, Nat.le_refl _⟩
    · split at hy
      · exact ⟨y, by simp_all, Nat.le_refl _⟩
      · simp only [Option.map_eq_some_iff] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, hle⟩ := h a ha
        refine ⟨p + b, ?_, by omega⟩
        simp_all
  | dead => cases hy
  | onE => cases hy
  | across => cases hy

/-- Fewer free pushes, no smaller a count. -/
theorem termCost_free_mono {S : State} {s : Side} {free free' : Nat → Bool}
    (h : ∀ v, free' v = true → free v = true) (j : Nat) :
    Drop0 (sp.termCost S s free' j) (sp.termCost S s free j) := by
  have hs := fill_mono0 (qs := sp.ctrls) (c := sp.litCost S s free j) (c' := sp.litCost S s free' j)
    (w := sp.acrossCost S s free) (w' := sp.acrossCost S s free')
    (fun l => qCost_mono0 (sp.fromHome_free_mono h l.1 l.2))
    (fun i => qAcross_mono _ _ (sp.outCost_mono (fun g => sp.fromHome_free_mono h i g)))
    (sp.termAt s j) []
  intro y hy
  simp only [termCost, fillOf, Option.map_eq_some_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, hle⟩ := hs a ha
  exact ⟨S.tl s + b, by simp [termCost, fillOf, hb], by omega⟩

theorem needs_free_mono {S : State} {s : Side} {free free' : Nat → Bool} {m : Nat}
    (h : ∀ v, free' v = true → free v = true) (hn : sp.NeedsGE S s free m) :
    sp.NeedsGE S s free' m := by
  refine ⟨hn.1, fun j hj c hc => ?_⟩
  obtain ⟨x, hx, hle⟩ := sp.termCost_free_mono h j c hc
  have := hn.2 j hj x hx; omega

/-- A push that counts as free leaves every term's count as it was. -/
theorem termCost_push_free {S S1 : State} {u : Nat} {free : Nat → Bool}
    (hm : sp.Mv S (.set u, S1)) (hfree : free u = true) (j : Nat) :
    sp.termCost S1 S.turn free j = sp.termCost S S.turn free j := by
  cases hm with
  | set i hi ho hp hf =>
    have hfh : ∀ v g, sp.fromHome (S.next.setF u 1) S.turn free v g =
        sp.fromHome S S.turn free v g := by
      intro v g
      by_cases hv : v = u
      · subst hv; simp [fromHome, ho, hf, hp, hfree]
      · exact sp.fromHome_congr (by simp [hv])
    unfold termCost
    rw [sp.fillOf_congr_fh (S' := S.next.setF u 1) (S := S) j (fun _ => rfl) hfh]
    rfl

theorem needs_push_free {S S1 : State} {u : Nat} {free : Nat → Bool} {m : Nat}
    (hm : sp.Mv S (.set u, S1)) (hfree : free u = true) (hn : sp.NeedsGE S S.turn free m) :
    sp.NeedsGE S1 S.turn free m := by
  have hR : S1.R S.turn = S.R S.turn := by cases hm; rfl
  refine sp.needs_of_drop0 (by simp [clockLeast, hR]) (fun j => ?_) hn
  rw [sp.termCost_push_free hm hfree j]; exact drop0_refl _

theorem ge_of_drop0 {a b : Option Nat} {m : Nat} (h : Drop0 a b) (hb : ∀ c, b = some c → m ≤ c) :
    ∀ c, a = some c → m ≤ c := by
  intro c hc; obtain ⟨x, hx, hle⟩ := h c hc; have := hb x hx; omega

theorem ge_of_drop1 {a b : Option Nat} {m : Nat} (h : Drop1 a b)
    (hb : ∀ c, b = some c → m + 1 ≤ c) : ∀ c, a = some c → m ≤ c := by
  intro c hc; obtain ⟨x, hx, hle⟩ := h c hc; have := hb x hx; omega

/-! ## Facts about moves and plans -/

theorem mv_tg {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) : S'.tg = S.tg := by
  cases hm <;> (try split) <;> simp

/-- Routes keep their length between `t` and the detour's `t + 1`, and no queen goes past the end
    of hers. -/
theorem mv_routes2 (ht : 1 ≤ sp.t) {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    (h : ∀ i s x g p n j, S.q i s = .route x g p n j → sp.t ≤ n ∧ n ≤ sp.t + 1 ∧ 1 ≤ p ∧ p ≤ n) :
    ∀ i s x g p n j, S'.q i s = .route x g p n j → sp.t ≤ n ∧ n ≤ sp.t + 1 ∧ 1 ≤ p ∧ p ≤ n := by
  intro i s x g p n j hq
  cases hm with
  | on u x' g' p' n' j' hi hq' hp =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, rfl, rfl, -⟩ := hq
      have := h _ _ _ _ _ _ _ hq'; exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | arrive u x' g' p' n' j' jj hi hq' =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, rfl, rfl, -⟩ := hq
      have := h _ _ _ _ _ _ _ hq'; exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | back u x' g' p' n' j' hi hq' hp =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; split at hq
      · cases hq
      · simp at hq; obtain ⟨-, -, rfl, rfl, -⟩ := hq
        have := h _ _ _ _ _ _ _ hq'; exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | launch u x' g' need hi hq' hs hx =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, rfl, rfl, -⟩ := hq
      unfold ExitOK at hx; exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | clock u =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | cross u x' g' n' hi hq' hl =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | qxE u hi he hR hq0 =>
    apply h i s x g p n j
    split at hq <;> simp only [State.setR_q, State.setQ_q, State.next_q] at hq <;> split at hq <;>
      (try split at hq) <;> simp_all
  | pxQ u hi ho he =>
    apply h i s x g p n j
    split at hq <;> simp only [State.setF_q, State.setQ_q, State.next_q] at hq <;> split at hq <;>
      simp_all
  | tick => simp only [State.setR_q, State.next_q] at hq; exact h _ _ _ _ _ _ _ hq
  | altar => simp only [State.setTl_q, State.next_q] at hq; exact h _ _ _ _ _ _ _ hq
  | set => simp only [State.setF_q, State.next_q] at hq; exact h _ _ _ _ _ _ _ hq
  | wait => simp only [State.next_q] at hq; exact h _ _ _ _ _ _ _ hq

/-- In the attack, each of the winner's queens is at home or on its way. -/
theorem xq_cases {S : State} {j : Nat} {pl : Plan} (hpl : sp.termPlan S sp.winner j = some pl)
    (hoth : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home) (v : Nat) :
    S.q v sp.winner = .home ∨ ∃ x g p n jj, S.q v sp.winner = .route x g p n jj := by
  by_cases hv : ∃ g, (v, g) ∈ sp.termAt sp.winner j
  · obtain ⟨g, hg⟩ := hv
    obtain ⟨a, ha⟩ := sp.planLit_of_plan hpl hg
    simp only [planLit] at ha
    split at ha
    · next x g' p n jj hq => exact Or.inr ⟨x, g', p, n, jj, hq⟩
    · next hq => exact Or.inl hq
    · cases ha
  · exact Or.inl (hoth v (fun g hg => hv ⟨g, hg⟩))

theorem x_noE {S : State} {j : Nat} {pl : Plan} (hpl : sp.termPlan S sp.winner j = some pl)
    (hoth : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home) (v : Nat) :
    S.q v sp.winner ≠ .onE ∧ S.q v sp.winner ≠ .dead := by
  rcases sp.xq_cases hpl hoth v with h | ⟨x, g, p, n, jj, h⟩ <;> rw [h] <;> simp

theorem complete_congr {S S' : State} {s : Side} (hq : ∀ v, S'.q v s = S.q v s) :
    sp.complete S' s = sp.complete S s := by
  unfold complete missing acrossCount; simp only [hq]

/-- The winner's queens never cross over: a term of its is complete only with each queen arrived. -/
theorem complete_winner (S : State) : sp.complete S sp.winner =
    (sp.termIdx sp.winner).any (fun j => (sp.termAt sp.winner j).all fun (v, g) =>
      arrivedAt (S.q v sp.winner) j g) := by
  have h : (sp.winner == sp.loser) = false := by simp [loser]
  unfold complete; rw [h, Bool.false_and, Bool.or_false]

/-- In the attack, the only term of the winner's that can be complete is its target. -/
theorem complete_target (H : sp.Hyp) {S : State} {j : Nat} {pl : Plan}
    (hpl : sp.termPlan S sp.winner j = some pl)
    (hoth : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home)
    (hc : sp.complete S sp.winner = true) :
    ∀ l ∈ sp.termAt sp.winner j, arrivedAt (S.q l.1 sp.winner) j l.2 = true := by
  rw [sp.complete_winner] at hc
  simp only [List.any_eq_true, termIdx, List.mem_range, List.all_eq_true] at hc
  obtain ⟨j', hj', hall⟩ := hc
  obtain ⟨⟨v0, g0⟩, hl0⟩ : ∃ l0, l0 ∈ sp.termAt sp.winner j' := by
    cases h : sp.termAt sp.winner j' with
    | nil => exact absurd h (H.ne j' hj')
    | cons l ls => exact ⟨l, List.mem_cons_self ..⟩
  have h0 := hall _ hl0
  simp only at h0
  unfold arrivedAt at h0
  split at h0
  · next x g' p n jj hq =>
    have hv : ∃ g, (v0, g) ∈ sp.termAt sp.winner j := by
      refine Classical.byContradiction fun hn => ?_
      have := hoth v0 (fun g hg => hn ⟨g, hg⟩)
      rw [hq] at this; cases this
    obtain ⟨g, hg⟩ := hv
    obtain ⟨a, ha⟩ := sp.planLit_of_plan hpl hg
    obtain ⟨-, hjj, -⟩ := sp.planLit_route hq ha
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h0
    obtain ⟨⟨hpn, hjj'⟩, -⟩ := h0
    rw [hjj hpn] at hjj'
    have hjeq : j = j' := by
      rcases hjj' with h | h
      · exact Option.some.inj h
      · cases h
    subst hjeq
    intro ⟨v, g⟩ hl
    exact hall _ hl
  · cases h0

/-- A term whose queens have all arrived has nothing left at home or on its way. -/
theorem plan_done {S : State} {s : Side} {j : Nat} {pl : Plan} (hpl : sp.termPlan S s j = some pl)
    (hall : ∀ l ∈ sp.termAt s j, arrivedAt (S.q l.1 s) j l.2 = true) :
    pl.home = [] ∧ pl.away = [] := by
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun h hh => ?_,
    List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_⟩
  · obtain ⟨hmem, hq, -⟩ := (sp.mem_home hpl).mp hh
    have := hall _ hmem
    simp [hq, arrivedAt] at this
  · obtain ⟨g, hmem, x, g', p, n, jj, hq, hp⟩ := (sp.mem_away hpl).mp hv
    have := hall _ hmem
    simp [hq, arrivedAt] at this
    omega

/-- ... and conversely, such a term is complete. -/
theorem complete_of_done {S : State} {s : Side} {j : Nat} {pl : Plan}
    (hpl : sp.termPlan S s j = some pl) (hj : j < (sp.terms s).length)
    (hroutes : ∀ i x g p n jj, S.q i s = .route x g p n jj → p ≤ n)
    (hh : pl.home = []) (ha : pl.away = []) : sp.complete S s = true := by
  unfold complete
  rw [Bool.or_eq_true]; left
  simp only [List.any_eq_true, termIdx, List.mem_range, List.all_eq_true]
  refine ⟨j, hj, fun ⟨v, g⟩ hl => ?_⟩
  show arrivedAt (S.q v s) j g = true
  obtain ⟨a, hpa⟩ := sp.planLit_of_plan hpl hl
  cases hq : S.q v s with
  | home =>
    obtain ⟨x, hx, -⟩ := sp.planLit_home hq hpa
    have : Home.mk v g x ∈ pl.home := (sp.mem_home hpl).mpr ⟨hl, hq, hx⟩
    rw [hh] at this; cases this
  | route x g' p n jj =>
    obtain ⟨hg, hjj, -⟩ := sp.planLit_route hq hpa
    have hpn := hroutes v x g' p n jj hq
    by_cases hp : p < n
    · have : v ∈ pl.away := (sp.mem_away hpl).mpr ⟨g, hl, x, g', p, n, jj, hq, hp⟩
      rw [ha] at this; cases this
    · have hpn' : p = n := by omega
      simp [arrivedAt, hpn', hjj hpn', hg]
  | dead => simp [planLit, hq] at hpa
  | onE => simp [planLit, hq] at hpa
  | across => simp [planLit, hq] at hpa

/-- The winner's plan stays as it was while its queens, and what shuts in those at home, do. -/
theorem plan_keep {S S1 : State} {j : Nat} {pl : Plan} (hpl : sp.termPlan S sp.winner j = some pl)
    (hq : ∀ v, S1.q v sp.winner = S.q v sp.winner)
    (hsh : ∀ l ∈ pl.home, shut S1 l.v sp.winner = shut S l.v sp.winner ∧ S1.f l.v = S.f l.v)
    (htl : S1.tl sp.winner = S.tl sp.winner) : sp.termPlan S1 sp.winner j = some pl := by
  rw [sp.termPlan_congr (fun l _ => hq l.1) (fun l hl hhome => ?_) htl, hpl]
  obtain ⟨v, g⟩ := l
  obtain ⟨a, ha⟩ := sp.planLit_of_plan hpl hl
  obtain ⟨x, hx, -⟩ := sp.planLit_home hhome ha
  have hmem : Home.mk v g x ∈ pl.home := (sp.mem_home hpl).mpr ⟨hl, hhome, hx⟩
  exact sp.homeExit_congr (hsh _ hmem).1 (hsh _ hmem).2

/-! ## The clock to fall back on -/

theorem clock_mem {S : State} {i : Nat} (hi : i < sp.nc) (hq : S.q i S.turn = .home)
    (hR : S.R S.turn = none) (hc : sp.clockOK i S.turn = true) (he : S.q i S.turn.opp ≠ .onE) :
    (Kind.clock i, (S.next.setQ i S.turn .onE).setR S.turn (some (sp.L - 1))) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
  simp [hq, hR, hc, he]

/-- A controller whose queen the winner can bring to its clock square, where the loser's queen has
    left home and is not on it, gives the strategy a clock. -/
theorem clockOpt_some {S : State} {i : Nat} (hi : i < sp.nc) (hR : S.R S.turn = none)
    (hq : S.q i S.turn = .home) (hc : sp.clockOK i S.turn = true)
    (hY : S.q i S.turn.opp ≠ .home) (hE : S.q i S.turn.opp ≠ .onE) :
    ∃ m2, sp.clockOpt S = some m2 := by
  unfold clockOpt
  rw [hR]; simp only [↓reduceIte]
  cases hq' : (sp.moves S).find? (fun m => isQxE m.1) with
  | some m => exact ⟨m, rfl⟩
  | none =>
    simp only
    split
    · next i0 hh =>
      have hmem := List.mem_of_mem_head? hh
      simp only [List.mem_filter, ctrls, List.mem_range, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        ne_eq] at hmem
      obtain ⟨hi0, ⟨⟨hq0, hc0⟩, -⟩, hE0⟩ := hmem
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (sp.find_moves_isSome (p := (· == .clock i0))
        (sp.clock_mem hi0 hq0 hR hc0 hE0) (by simp))
      exact ⟨m, hm⟩
    · next hh =>
      have hnil := List.head?_eq_none_iff.mp hh
      have : i ∈ sp.ctrls.filter (fun i => S.q i S.turn == .home && sp.clockOK i S.turn &&
          S.q i S.turn.opp != .home && S.q i S.turn.opp != .onE) :=
        List.mem_filter.mpr ⟨by simp [ctrls, hi], by simp [hq, hc, hY, hE]⟩
      rw [hnil] at this; cases this

/-- **The clock the strategy falls back on wins**, when the loser needs `L` moves or more: it is one
    where nothing can take it. -/
theorem clockOpt_inv {S1 : State} {m2 : Kind × State} (hT : S1.turn = sp.winner)
    (hRX : S1.R sp.winner = none) (hnoE : ∀ i, S1.q i sp.winner ≠ .onE)
    (hneeds : sp.NeedsGE S1 sp.loser (fun _ => false) sp.L) (htlY : 0 < S1.tl sp.loser)
    (hnoExp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    (hroutes : ∀ i s x g p n jj, S1.q i s = .route x g p n jj → n ≤ sp.t + 1)
    (hxT : ∀ i x g p n jj, S1.q i sp.winner = .route x g p n jj → x = .T → 1 ≤ S1.f i)
    (hL : 2 ≤ sp.L) (hc : sp.clockOpt S1 = some m2) :
    sp.ClockInv m2.2 (sp.L - 1) ∧ aliveN m2.2 sp.loser sp.nc = aliveN S1 sp.loser sp.nc := by
  have hTo : S1.turn.opp = sp.loser := by rw [hT]; rfl
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  unfold clockOpt at hc
  rw [hT, hRX] at hc
  simp only [↓reduceIte] at hc
  cases hq : (sp.moves S1).find? (fun m => isQxE m.1) with
  | some m =>
    exfalso
    obtain ⟨hmv, hk⟩ := sp.find_moves (p := isQxE) hq
    obtain ⟨k, S'⟩ := m
    cases hmv with
    | qxE i hi he hR hq' =>
      rw [hTo] at hR
      have := hneeds.1
      simp [clockLeast, hR] at this
      omega
    | _ => simp [isQxE] at hk
  | none =>
    rw [hq] at hc
    simp only at hc
    split at hc
    · next i hi =>
      have hmem := List.mem_of_mem_head? hi
      simp only [List.mem_filter, ctrls, List.mem_range, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        ne_eq] at hmem
      obtain ⟨hin, ⟨⟨hqh, hck⟩, hYh⟩, hYE⟩ := hmem
      obtain ⟨hmv, hk⟩ := sp.find_moves (p := (· == .clock i)) hc
      obtain ⟨k, S2⟩ := m2
      simp only [beq_iff_eq] at hk; subst hk
      cases hmv with
      | clock _ hi' hq'' hR'' hc'' he'' =>
        dsimp only
        have hq2 : ∀ v s, ((S1.next.setQ i S1.turn .onE).setR S1.turn (some (sp.L - 1))).q v s =
            if v = i ∧ s = sp.winner then .onE else S1.q v s := by
          intro v s; simp [hT]
        refine ⟨⟨by simp [hT, loser], by simp [hT], by omega, by omega, ?_, ?_, by simpa using htlY,
          ?_, ?_, ?_⟩, ?_⟩
        · intro _ v hv
          rw [hq2] at hv ⊢
          by_cases hvi : v = i
          · subst hvi; simp [hXY.symm]; exact hYh
          · simp [hvi] at hv; exact absurd hv (hnoE v)
        · have : sp.L - 1 + 1 = sp.L := by omega
          rw [this]
          exact sp.needs_congr (S := S1) (fun v => by rw [hq2]; simp [hXY.symm]) (fun _ => rfl)
            (by simp) (by simp [hT, hXY.symm]) hneeds
        · intro v hv
          rw [sp.exposed_congr (S := S1) (by rw [hq2, hv]; simp) (by simp)]
          exact hnoExp v hv
        · intro v s x g p n jj hqv
          rw [hq2] at hqv
          split at hqv
          · cases hqv
          · exact hroutes _ _ _ _ _ _ _ hqv
        · intro v x g p n jj hqv hx
          rw [hq2] at hqv
          split at hqv
          · cases hqv
          · simpa using hxT _ _ _ _ _ _ hqv hx
        · exact aliveN_congr _ (fun v _ => by rw [hq2]; simp [hXY.symm])
    · cases hc

/-! ## Small facts -/

theorem zerosN_congr {S S' : State} (hf : ∀ v, S'.f v = S.f v) (k : Nat) :
    zerosN S' k = zerosN S k :=
  Nat.le_antisymm (zerosN_mono (fun v => Nat.le_of_eq (hf v).symm) k)
    (zerosN_mono (fun v => Nat.le_of_eq (hf v)) k)

/-- A launch that does not stop on a guarded exit leaves the queen where it cannot be taken. -/
theorem exposed_launch {S : State} {i : Nat} {x : Exit} {g : Bool} {need : Nat} {s : Side}
    (hs : (sp.owner i).opp = s)
    (hx : sp.ExitOK s i (S.f i) x g need) (hg : ¬ sp.Guarded s i (S.f i) x g) :
    sp.exposed (S.next.setQ i s (.route x g 1 need none)) i = false := by
  unfold exposed; rw [hs]
  simp only [State.setQ_q, and_self, ↓reduceIte, State.setQ_f, State.next_f]
  unfold ExitOK at hx; unfold Guarded at hg
  rcases hx with ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ |
    ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ <;> simp_all

theorem launch_T {s : Side} {i f : Nat} {x : Exit} {g : Bool} {need : Nat}
    (hx : sp.ExitOK s i f x g need) (hg : ¬ sp.Guarded s i f x g) (hT : x = .T) : 1 ≤ f := by
  unfold ExitOK at hx; unfold Guarded at hg
  rcases hx with ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ |
    ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ <;> simp_all

/-- Once the pawn is set, no queen at home leaves by eF. -/
theorem homeExit_notF {S : State} {s : Side} {v : Nat} {g : Bool} {x : Exit}
    (h : sp.homeExit S s v g = some x) (hf : 1 ≤ S.f v) : x ≠ .F := by
  have h0 : S.f v ≠ 0 := by omega
  unfold homeExit at h
  by_cases hs : shut S v s <;> by_cases ho : sp.owner v = s <;> cases g <;>
    by_cases h1 : S.f v = 1 <;> simp_all <;> (subst h; decide)

/-- The owner's queen leaves only past its pushed pawn. -/
theorem homeExit_own {S : State} {s : Side} {v : Nat} {g : Bool} {x : Exit}
    (ho : sp.owner v = s) (h : sp.homeExit S s v g = some x) : 1 ≤ S.f v ∧ g = true ∧ x = .P := by
  unfold homeExit at h
  by_cases hs : shut S v s <;> cases g <;> by_cases hf : 1 ≤ S.f v <;> simp_all

theorem blockable_congr {S S' : State} {s : Side} {l : Home} (hf : S'.f l.v = S.f l.v)
    (hq : S'.q l.v s.opp = S.q l.v s.opp) : blockable S' s l = blockable S s l := by
  unfold blockable; rw [hf, hq]

theorem shut_of_not_route {S : State} {v : Nat} {s : Side}
    (h : ∀ x g p n jj, S.q v s.opp ≠ .route x g p n jj) : shut S v s = false := by
  unfold shut
  split
  · next x g p n jj hq => exact absurd hq (h x g p n jj)
  · simp

theorem costSum_none (c : Nat × Bool → Option Nat) :
    ∀ (ls : List (Nat × Bool)) (l : Nat × Bool), l ∈ ls → c l = none → costSum c ls = none
  | [], l, hl, _ => by cases hl
  | l0 :: ls, l, hl, hc => by
    simp only [costSum]
    rcases List.mem_cons.mp hl with rfl | hl'
    · rw [hc]
    · rw [costSum_none c ls l hl' hc]; cases c l0 <;> rfl

theorem plan_r_pos {S : State} {s : Side} {j : Nat} {pl : Plan} (hpl : sp.termPlan S s j = some pl)
    (htl : 0 < S.tl s) : 1 ≤ pl.r := by
  obtain ⟨c, -, -, hr, -, -⟩ := sp.termPlan_some hpl
  omega

/-- What the attack's facts at the loser's turn need of a later position, for a queen of the
    target's that the loser could shut in. -/
theorem blockData_mono {S S' : State} {j i : Nat} (h : sp.BlockData S j i)
    (hf : ∀ v, S.f v ≤ S'.f v) (hR : S'.R sp.loser = S.R sp.loser)
    (hF : (∀ v x g p n jj, S.q v sp.winner = .route x g p n jj → x ≠ .F) →
      ∀ v x g p n jj, S'.q v sp.winner = .route x g p n jj → x ≠ .F)
    (hfree : ∀ v, sp.freeT S' j v = true → sp.freeT S j v = true)
    (h0 : ∀ jY, Drop0 (sp.termCost S' sp.loser (fun _ => false) jY)
      (sp.termCost S sp.loser (fun _ => false) jY))
    (h1 : ∀ jY, Drop0 (sp.termCost S' sp.loser (fun _ => true) jY)
      (sp.termCost S sp.loser (fun _ => true) jY))
    (hqY : ∀ v, S'.q v sp.loser = S.q v sp.loser ∨ S'.q v sp.loser = .dead)
    (htlY : S'.tl sp.loser = S.tl sp.loser) :
    sp.BlockData S' j i := by
  obtain ⟨hc, hnF, hRY, hbc⟩ := h
  refine ⟨hc, hF hnF, by rw [hR]; exact hRY, ?_⟩
  rcases hbc with ⟨ha1, ha2, ha3, ha4, ha5⟩ | hb
  · refine Or.inl ⟨fun v hv ho hp => ?_, fun jY hj => ge_of_drop0 (h0 jY) (ha2 jY hj),
      fun jY g hg hj => ge_of_drop0 (h0 jY) (ha3 jY g hg hj), fun v => ?_, by rw [htlY]; exact ha5⟩
    · have := ha1 v (hfree v hv) ho hp
      have := hf v
      omega
    · rcases hqY v with h | h
      · rw [h]; exact ha4 v
      · exact Or.inr h
  · exact Or.inr fun jY hj => ge_of_drop0 (h1 jY) (hb jY hj)

/-- A queen of the winner's on a guarded exit is one of the plan's on its way. -/
theorem exposedX_away (H : sp.Hyp) {S : State} {j : Nat} {pl : Plan}
    (hpl : sp.termPlan S sp.winner j = some pl)
    (hoth : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home)
    (hroutes : ∀ i s x g p n jj, S.q i s = .route x g p n jj →
      sp.t ≤ n ∧ n ≤ sp.t + 1 ∧ 1 ≤ p ∧ p ≤ n)
    {i : Nat} (ho : sp.owner i = sp.loser) (he : sp.exposed S i = true) : i ∈ pl.away := by
  unfold exposed at he
  rw [ho, sp.loser_opp] at he
  split at he
  · next x g p n jj hq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    have hv : ∃ g', (i, g') ∈ sp.termAt sp.winner j := by
      refine Classical.byContradiction fun hn => ?_
      have := hoth i (fun g hg => hn ⟨g, hg⟩)
      rw [hq] at this; cases this
    obtain ⟨g', hg'⟩ := hv
    have := hroutes _ _ _ _ _ _ _ hq
    have ht := H.t2
    exact (sp.mem_away hpl).mpr ⟨g', hg', x, g, p, n, jj, hq, by omega⟩
  · cases he

/-- The loser's moves in the attack: it cannot take a queen, leaves the winner's queens, clock and
    altar alone, and passes the turn. -/
theorem loser_moves {S S1 : State} {j : Nat} {pl : Plan} {k : Kind} (hI : sp.AttackInv S j pl)
    (hmv : sp.Mv S (k, S1)) :
    (∀ i, k ≠ .pxQ i) ∧ (∀ i, k ≠ .qxE i) ∧ (∀ v, S1.q v sp.winner = S.q v sp.winner) ∧
      S1.R sp.winner = S.R sp.winner ∧ S1.tl sp.winner = S.tl sp.winner ∧
      S1.turn = sp.winner ∧ S1.tg = S.tg := by
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hTo : S.turn.opp = sp.winner := by rw [hT, sp.loser_opp]
  have hnp : ∀ i, k ≠ .pxQ i := by
    rintro i rfl
    cases hmv with
    | pxQ _ hi ho he => rw [hI.noExpX i (by rw [ho, hT])] at he; cases he
  have hnq : ∀ i, k ≠ .qxE i := by
    rintro i rfl
    cases hmv with
    | qxE _ hi he hR hq =>
      rw [hTo] at he
      exact (sp.x_noE hI.plan hI.others i).1 he
  refine ⟨hnp, hnq, fun v => ?_, by rw [← hTo, sp.mv_R_opp hmv hnq], by rw [← hTo, sp.mv_tl_opp hmv],
    by rw [sp.mv_turn hmv, hTo], sp.mv_tg hmv⟩
  cases hmv with
  | pxQ i => exact absurd rfl (hnp i)
  | qxE i => exact absurd rfl (hnq i)
  | _ => simp [hT, hXY]

/-! ## The attack, at the winner's turn -/

/-- **The attack phase, at the winner's turn**, after the loser's move: the loser needs `pl.r`
    moves or more; at most one queen of the winner's stands on a guarded exit, and then none of the
    target's queens at home can be shut in; once the winner sends out one queen that can be shut
    in, those left are as at the loser's turn. -/
structure MidInv (S : State) (j : Nat) (pl : Plan) : Prop where
  turn : S.turn = sp.winner
  tg : S.tg = some j
  hj : j < (sp.terms sp.winner).length
  hRX : S.R sp.winner = none
  plan : sp.termPlan S sp.winner j = some pl
  le : pl.r ≤ sp.L
  needs : sp.NeedsGE S sp.loser (sp.freeT S j) pl.r
  tlX : 0 < S.tl sp.winner
  tlY : 0 < S.tl sp.loser
  noExpY : ∀ i, sp.owner i = sp.winner → sp.exposed S i = false
  expX : ∀ i i', sp.owner i = sp.loser → sp.owner i' = sp.loser → sp.exposed S i = true →
    sp.exposed S i' = true → i = i'
  expB : ∀ i, sp.owner i = sp.loser → sp.exposed S i = true →
    ∀ l ∈ pl.home, blockable S sp.winner l = false
  others : ∀ v, (∀ g, (v, g) ∉ sp.termAt sp.winner j) → S.q v sp.winner = .home
  routes : ∀ i s x g p n jj, S.q i s = .route x g p n jj → sp.t ≤ n ∧ n ≤ sp.t + 1 ∧ 1 ≤ p ∧ p ≤ n
  xT : ∀ i x g p n jj, S.q i sp.winner = .route x g p n jj → x = .T → 1 ≤ S.f i
  homeY : ∀ l ∈ pl.home, ∀ x g p n jj, S.q l.v sp.loser ≠ .route x g p n jj
  blk : ∀ l0 ∈ pl.home, blockable S sp.winner l0 = true → ∀ l ∈ pl.home, l.v ≠ l0.v →
    blockable S sp.winner l = true → sp.BlockData S j l.v ∧
      ∀ l' ∈ pl.home, l'.v ≠ l0.v → blockable S sp.winner l' = true → l'.v = l.v

/-- Where the winner's move leads: mate, or the attack or a clock that wins within `n` moves. -/
def Cont (S : State) (n : Nat) : Prop :=
  mated S = true ∨
    (∃ j pl, sp.AttackInv S j pl ∧ pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc + sp.L ≤ n) ∨
    (∃ r, sp.ClockInv S r ∧ r + aliveN S sp.loser sp.nc ≤ n)

/-- **One step of the attack**: the winner moves a queen of its target `w`, which lowers the plan's
    count by one; the rest of the attack's facts follow from those its move needs. -/
theorem mid_step (H : sp.Hyp) {S1 S2 : State} {j : Nat} {pl1 : Plan} {k : Kind}
    (hM : sp.MidInv S1 j pl1) {w : Nat} {gw : Bool} (hwg : (w, gw) ∈ sp.termAt sp.winner j)
    {qw : Queen} (hqw : qw ≠ .home) (hS2 : S2 = S1.next.setQ w sp.winner qw)
    (hmv : sp.Mv S1 (k, S2)) {a : Nat} (ha : sp.planLit S1 sp.winner j (w, gw) = some a)
    (ha' : sp.planLit S2 sp.winner j (w, gw) = some (a - 1)) (ha1 : 1 ≤ a)
    (hnoX : ∀ i, sp.owner i = sp.loser → sp.exposed S2 i = false)
    (hxT2 : ∀ i x g p n jj, S2.q i sp.winner = .route x g p n jj → x = .T → 1 ≤ S2.f i)
    (hblk1 : ∀ l ∈ pl1.home, l.v ≠ w → blockable S1 sp.winner l = true → sp.BlockData S2 j l.v ∧
      ∀ l' ∈ pl1.home, l'.v ≠ w → blockable S1 sp.winner l' = true → l'.v = l.v) :
    ∃ pl2, sp.AttackInv S2 j pl2 ∧ pl2.r + 1 = pl1.r ∧ zerosN S2 sp.nc = zerosN S1 sp.nc ∧
      aliveN S2 sp.loser sp.nc = aliveN S1 sp.loser sp.nc := by
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hT := hM.turn
  have hle := hM.le
  subst hS2
  have hqY : ∀ v, (S1.next.setQ w sp.winner qw).q v sp.loser = S1.q v sp.loser := by
    intro v; simp [hXY.symm]
  have hqX : ∀ v, v ≠ w → (S1.next.setQ w sp.winner qw).q v sp.winner = S1.q v sp.winner := by
    intro v hv; simp [hv]
  have hlit : ∀ l ∈ sp.termAt sp.winner j, l.1 ≠ w →
      sp.planLit (S1.next.setQ w sp.winner qw) sp.winner j l = sp.planLit S1 sp.winner j l := by
    intro l _ hl
    exact sp.planLit_congr (hqX _ hl) (fun _ => sp.homeExit_congr (shut_congr (by simp) rfl) rfl)
  obtain ⟨pl2, hpl2, hr2⟩ := sp.plan_change hM.plan (H.ndX j) hwg hlit ha ha' (by simp)
  have hhome2 : ∀ l ∈ pl2.home, l ∈ pl1.home ∧ l.v ≠ w := by
    intro l hl
    obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hpl2).mp hl
    have hlw : l.v ≠ w := by
      intro h; rw [h] at hlq; simp at hlq; exact hqw hlq
    refine ⟨(sp.mem_home hM.plan).mpr ⟨hlt, ?_, ?_⟩, hlw⟩
    · rw [← hqX _ hlw]; exact hlq
    · rw [← hlx]
      exact (sp.homeExit_congr (S := S1) (S' := S1.next.setQ w sp.winner qw)
        (shut_congr (by simp) rfl) rfl).symm
  have hfree : ∀ v, sp.freeT (S1.next.setQ w sp.winner qw) j v = true → sp.freeT S1 j v = true := by
    intro v hv
    simp only [freeT, Bool.and_eq_true, beq_iff_eq] at hv ⊢
    refine ⟨hv.1, ?_⟩
    by_cases hvw : v = w
    · subst hvw; have := hv.2; simp at this; exact absurd this hqw
    · rw [← hqX _ hvw]; exact hv.2
  refine ⟨pl2, ⟨by simp [hT, loser], by simp [hM.tg], hM.hj, by simp [hM.hRX], hpl2, by omega, ?_,
    by simpa using hM.tlX, by simpa using hM.tlY, ?_, hnoX, ?_,
    sp.mv_routes2 (by have := H.t2; omega) hmv hM.routes, hxT2, ?_, ?_⟩, by omega,
    zerosN_congr (S := S1) (S' := S1.next.setQ w sp.winner qw) (fun _ => rfl) _,
    aliveN_congr _ (fun v _ => by rw [hqY])⟩
  · rw [show pl2.r + 1 = pl1.r by omega]
    exact sp.needs_free_mono hfree
      (sp.needs_congr (S := S1) hqY (fun _ => rfl) (by simp) (by simp) hM.needs)
  · intro i hi
    rw [sp.exposed_congr (S := S1) (by rw [hi]; exact hqY i) (by simp)]
    exact hM.noExpY i hi
  · intro v hv
    have hvw : v ≠ w := fun h => hv gw (h ▸ hwg)
    rw [hqX _ hvw]; exact hM.others v hv
  · intro l hl x g p n jj
    rw [hqY]; exact hM.homeY l (hhome2 l hl).1 x g p n jj
  · intro l hl hb
    obtain ⟨hl1, hlw⟩ := hhome2 l hl
    have hbc : ∀ l', blockable (S1.next.setQ w sp.winner qw) sp.winner l' =
        blockable S1 sp.winner l' := fun l' => blockable_congr rfl (by simp)
    obtain ⟨hbd, huniq⟩ := hblk1 l hl1 hlw (by rw [← hbc]; exact hb)
    refine ⟨hbd, fun l' hl' hb' => ?_⟩
    obtain ⟨hl1', hlw'⟩ := hhome2 l' hl'
    exact huniq l' hl1' hlw' (by rw [← hbc]; exact hb')

/-- The winner sends out the literal at home of least rank. -/
theorem mid_launch (H : sp.Hyp) {S1 : State} {j : Nat} {pl1 : Plan} (hM : sp.MidInv S1 j pl1)
    {l : Home} (hl : l ∈ pl1.home)
    (hnoexp : ∀ v ∈ pl1.away, sp.owner v ≠ S1.turn → sp.exposed S1 v = false)
    (hmin : ∀ l' ∈ pl1.home, sp.rank S1 S1.turn l ≤ sp.rank S1 S1.turn l') :
    ∃ pl2, sp.AttackInv (S1.next.setQ l.v S1.turn
        (.route l.x l.g 1 (sp.exitCost l.x l.g) none)) j pl2 ∧ pl2.r + 1 = pl1.r ∧
      zerosN (S1.next.setQ l.v S1.turn (.route l.x l.g 1 (sp.exitCost l.x l.g) none)) sp.nc =
        zerosN S1 sp.nc ∧
      aliveN (S1.next.setQ l.v S1.turn (.route l.x l.g 1 (sp.exitCost l.x l.g) none)) sp.loser
        sp.nc = aliveN S1 sp.loser sp.nc := by
  have hT := hM.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  rw [hT] at hnoexp hmin ⊢
  obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hM.plan).mp hl
  obtain ⟨hs, hok, hng⟩ := sp.homeExit_ok hlx
  have hi := H.nc _ _ _ hlt
  have hec : 2 ≤ sp.exitCost l.x l.g := by unfold exitCost; have := H.t2; split <;> omega
  have hmem := sp.launch_mem (S := S1) hi hT (by rw [hT]; exact hlq) (by rw [hT]; exact hs)
    (by rw [hT]; exact hok) (by rw [hT]; exact hng)
    (by intro h; have := sp.mem_termsOf hM.hj hlt; rw [hT] at h; rw [h] at this; cases this)
  have hmv := sp.mem_moves hmem
  rw [hT] at hmv
  refine sp.mid_step H hM hlt (qw := .route l.x l.g 1 (sp.exitCost l.x l.g) none) (by simp) rfl hmv
    (a := sp.exitCost l.x l.g) (by simp [planLit, hlq, hlx]) ?_ (by omega) ?_ ?_ ?_
  · have hne1 : (1 == sp.exitCost l.x l.g) = false := by simp; omega
    simp [planLit, hne1]
  · intro i hi'
    by_cases hiv : i = l.v
    · subst hiv
      exact sp.exposed_launch (by rw [hi', sp.loser_opp]) hok hng
    · rw [sp.exposed_congr (S := S1) (by rw [hi', sp.loser_opp]; simp [hiv]) (by simp)]
      cases he : sp.exposed S1 i
      · rfl
      · have := hnoexp i (sp.exposedX_away H hM.plan hM.others hM.routes hi' he)
          (by rw [hi']; simp [loser])
        rw [he] at this; cases this
  · intro i x g p n jj hq hx
    by_cases hiv : i = l.v
    · subst hiv; simp at hq; obtain ⟨rfl, -⟩ := hq; simpa using sp.launch_T hok hng hx
    · simp [hiv] at hq; simpa using hM.xT _ _ _ _ _ _ hq hx
  · intro l' hl' hlv hb'
    by_cases hbl : blockable S1 sp.winner l = true
    · obtain ⟨hbd, huniq⟩ := hM.blk l hl hbl l' hl' hlv hb'
      have hf1 : 1 ≤ S1.f l.v := by
        unfold blockable at hbl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbl; exact hbl.1
      have hcost : ∀ (fr : Nat → Bool) jY, Drop0
          (sp.termCost (S1.next.setQ l.v sp.winner (.route l.x l.g 1 (sp.exitCost l.x l.g) none))
            sp.loser fr jY) (sp.termCost S1 sp.loser fr jY) := by
        intro fr jY
        have hc := sp.termCost_congr (S := S1) (s := sp.loser) (free := fr)
          (S' := S1.next.setQ l.v sp.winner (.route l.x l.g 1 (sp.exitCost l.x l.g) none)) jY
          (fun v => by simp [hXY.symm]) (fun _ => rfl) (by simp)
        rw [hc]; exact drop0_refl _
      refine ⟨sp.blockData_mono hbd (fun _ => by simp) (by simp) (fun hF v x g p n jj hq => ?_)
        (fun v hv => ?_) (hcost _) (hcost _) (fun v => Or.inl (by simp [hXY.symm])) (by simp),
        huniq⟩
      · by_cases hvl : v = l.v
        · subst hvl; simp at hq; obtain ⟨rfl, -⟩ := hq
          exact sp.homeExit_notF hlx hf1
        · simp [hvl] at hq; exact hF v x g p n jj hq
      · simp only [freeT, Bool.and_eq_true, beq_iff_eq] at hv ⊢
        refine ⟨hv.1, ?_⟩
        by_cases hvl : v = l.v
        · subst hvl; have := hv.2; simp at this
        · have := hv.2; simp [hvl] at this; exact this
    · exfalso
      have h1 : ¬ sp.rank S1 sp.winner l ≤ 1 := fun h => hbl ((sp.rank_le_one).mp h)
      exact h1 (Nat.le_trans (hmin l' hl') ((sp.rank_le_one).mpr hb'))

/-- The winner moves on a queen of its target. -/
theorem mid_onward (H : sp.Hyp) {S1 : State} {j : Nat} {pl1 : Plan} (hM : sp.MidInv S1 j pl1)
    {m : Kind × State} (hmv : sp.Mv S1 m) {v : Nat} (hv : v ∈ pl1.away) {x : Exit} {g : Bool}
    {p n : Nat} {jj : Option Nat} (hq : S1.q v S1.turn = .route x g p n jj)
    (hvg : (v, g) ∈ sp.termAt S1.turn j) (hp : p < n)
    (hex : (∃ u ∈ pl1.away, sp.owner u ≠ S1.turn ∧ sp.exposed S1 u = true) →
      sp.owner v ≠ S1.turn ∧ sp.exposed S1 v = true)
    (hhb : pl1.home = [] ∨ ∃ u ∈ pl1.away, sp.owner u ≠ S1.turn ∧ sp.exposed S1 u = true)
    (hm2 : m.2 = S1.next.setQ v S1.turn (.route x g (p + 1) n (if p + 1 < n then jj else some j))) :
    ∃ pl2, sp.AttackInv m.2 j pl2 ∧ pl2.r + 1 = pl1.r ∧ zerosN m.2 sp.nc = zerosN S1 sp.nc ∧
      aliveN m.2 sp.loser sp.nc = aliveN S1 sp.loser sp.nc := by
  have hT := hM.turn
  rw [hT] at hq hvg hex hhb hm2
  obtain ⟨k, S2⟩ := m
  simp only at hm2 ⊢
  obtain ⟨a, ha⟩ := sp.planLit_of_plan hM.plan hvg
  obtain ⟨-, -, rfl⟩ := sp.planLit_route hq ha
  have hrt := hM.routes _ _ _ _ _ _ _ hq
  refine sp.mid_step H hM hvg (qw := .route x g (p + 1) n (if p + 1 < n then jj else some j))
    (by simp) hm2 hmv ha ?_ (by omega) ?_ ?_ ?_
  · subst hm2
    by_cases hpn : p + 1 < n
    · have h1 : p + 1 ≠ n := by omega
      simp [planLit, hpn, h1]; (try omega)
    · simp [planLit, hpn]; (try omega)
  · intro i hi
    subst hm2
    by_cases hiv : i = v
    · subst hiv
      unfold exposed; rw [hi, sp.loser_opp]
      have h0 : p ≠ 0 := by omega
      simp [h0]
    · rw [sp.exposed_congr (S := S1) (by rw [hi, sp.loser_opp]; simp [hiv]) (by simp)]
      cases he : sp.exposed S1 i
      · rfl
      · exfalso
        have hia := sp.exposedX_away H hM.plan hM.others hM.routes hi he
        obtain ⟨hov, hev⟩ := hex ⟨i, hia, by rw [hi]; simp [loser], he⟩
        have hov' : sp.owner v = sp.loser := (sp.side_cases _).resolve_left hov
        exact hiv (hM.expX i v hi hov' he hev)
  · intro i x' g' p' n' jj' hq' hx'
    subst hm2
    by_cases hiv : i = v
    · subst hiv; simp at hq'; obtain ⟨rfl, -⟩ := hq'
      simpa using hM.xT _ _ _ _ _ _ hq hx'
    · simp [hiv] at hq'; simpa using hM.xT _ _ _ _ _ _ hq' hx'
  · intro l hl _ hb
    rcases hhb with hh | ⟨u, hu, hou, heu⟩
    · rw [hh] at hl; cases hl
    · have hou' : sp.owner u = sp.loser := (sp.side_cases _).resolve_left hou
      rw [hM.expB u hou' heu l hl] at hb; cases hb

/-- **The winner's move in the attack**: mate by its altar, the altar's next move, the next move
    of its target, or a clock when the target needs `L` moves; each continues as it should. -/
theorem mid_reply (H : sp.Hyp) {S1 : State} {j : Nat} {pl1 : Plan} {n : Nat}
    (hM : sp.MidInv S1 j pl1)
    (hn : pl1.r + zerosN S1 sp.nc + aliveN S1 sp.loser sp.nc + sp.L ≤ n + 1) :
    ∃ m2, sp.sigma S1 = some m2 ∧ sp.Cont m2.2 n := by
  have hT := hM.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hRX : S1.R S1.turn = none := by rw [hT]; exact hM.hRX
  have hR1 : S1.R S1.turn ≠ some 1 := by rw [hRX]; simp
  have hle := hM.le
  have hL2 := H.L2
  have h0 : 0 < S1.tl S1.turn := by rw [hT]; exact hM.tlX
  by_cases hc1 : S1.tl S1.turn = 1 ∧ sp.complete S1 S1.turn = true
  · refine ⟨_, by rw [sp.sigma_altar1 hR1 hc1.1 hc1.2, sp.pick_altar (by omega) hc1.2], Or.inl ?_⟩
    simp [mated, hc1.1]
  have hp : (sp.moves S1).find? (fun m => isPxQ m.1) = none := by
    cases h : (sp.moves S1).find? (fun m => isPxQ m.1) with
    | none => rfl
    | some m =>
      exfalso
      obtain ⟨hmv, hk⟩ := sp.find_moves (p := isPxQ) h
      obtain ⟨k, S'⟩ := m
      cases hmv with
      | pxQ i hi ho he => rw [hM.noExpY i (by rw [ho, hT])] at he; cases he
      | _ => simp [isPxQ] at hk
  by_cases hcomp : sp.complete S1 S1.turn = true
  · -- the altar's next move
    have htl : 1 < S1.tl S1.turn := by
      rcases Nat.lt_or_ge 1 (S1.tl S1.turn) with h | h
      · exact h
      · exact absurd ⟨by omega, hcomp⟩ hc1
    rw [sp.sigma_altar hRX htl hcomp hp, sp.pick_altar (by omega) hcomp]
    refine ⟨_, rfl, Or.inr (Or.inl ?_)⟩
    dsimp only
    rw [hT] at htl hcomp ⊢
    have hall := sp.complete_target H hM.plan hM.others hcomp
    obtain ⟨pl2, hpl2, hr2⟩ := sp.plan_tl hM.plan (S2 := S1.next.setTl sp.winner (S1.tl sp.winner - 1))
      (fun l _ => sp.planLit_congr rfl (fun _ => sp.homeExit_congr (shut_congr rfl rfl) rfl))
      (by simp; omega)
    have hdone1 := sp.plan_done hM.plan hall
    have hdone2 := sp.plan_done hpl2 (fun l hl => hall l hl)
    refine ⟨j, pl2, ⟨by simp [hT, loser], by simp [hM.tg], hM.hj, by simp [hM.hRX], hpl2, by omega,
      ?_, by simp; omega, by simpa [hXY.symm] using hM.tlY, fun i hi => hM.noExpY i hi, ?_,
      fun v hv => hM.others v hv, hM.routes, hM.xT, ?_, ?_⟩, ?_⟩
    · rw [show pl2.r + 1 = pl1.r by omega]
      exact sp.needs_free_mono (fun _ h => h)
        (sp.needs_congr (S := S1) (fun _ => rfl) (fun _ => rfl) (by simp [hXY.symm]) rfl hM.needs)
    · intro i hi
      cases he : sp.exposed S1 i
      · exact he
      · have := sp.exposedX_away H hM.plan hM.others hM.routes hi he
        rw [hdone1.2] at this; cases this
    · intro l hl; rw [hdone2.1] at hl; cases hl
    · intro l hl; rw [hdone2.1] at hl; cases hl
    · have hz : zerosN (S1.next.setTl sp.winner (S1.tl sp.winner - 1)) sp.nc = zerosN S1 sp.nc :=
        zerosN_congr (S := S1) (S' := S1.next.setTl sp.winner (S1.tl sp.winner - 1)) (fun _ => rfl) _
      have hal : aliveN (S1.next.setTl sp.winner (S1.tl sp.winner - 1)) sp.loser sp.nc =
          aliveN S1 sp.loser sp.nc := aliveN_congr _ (fun _ _ => Iff.rfl)
      omega
  · -- the target
    have hc' : sp.complete S1 S1.turn = false := by simpa using hcomp
    rw [sp.sigma_target hRX hc' hp hM.tg]
    have hpl : sp.termPlan S1 S1.turn j = some pl1 := by rw [hT]; exact hM.plan
    rw [hpl]
    simp only
    have hne : pl1.home ≠ [] ∨ pl1.away ≠ [] := by
      cases hh : pl1.home with
      | cons _ _ => exact Or.inl (by simp)
      | nil =>
        cases ha : pl1.away with
        | cons _ _ => exact Or.inr (by simp)
        | nil =>
          exfalso
          apply hcomp
          rw [hT]
          exact sp.complete_of_done hM.plan hM.hj
            (fun i x g p n jj hq => (hM.routes _ _ _ _ _ _ _ hq).2.2.2) hh ha
    obtain ⟨m, hm, hdesc⟩ := sp.pick_next hT hpl (by rw [hT]; exact hM.hj)
      (by rw [hT]; exact H.nc _ j) hne
    have hcont : sp.Cont m.2 n := by
      obtain ⟨hmv, -⟩ := sp.find_moves hm
      rcases hdesc with ⟨l, hl, hnoexp, hmin, rfl⟩ |
        ⟨v, hv, x, g, p, n', jj, hq, hvg, hp', hex, hhb, hm2⟩
      · obtain ⟨pl2, hI2, hr2, hz, hal⟩ := sp.mid_launch H hM hl hnoexp hmin
        exact Or.inr (Or.inl ⟨j, pl2, hI2, by dsimp only; omega⟩)
      · obtain ⟨pl2, hI2, hr2, hz, hal⟩ := sp.mid_onward H hM hmv hv hq hvg hp' hex hhb hm2
        exact Or.inr (Or.inl ⟨j, pl2, hI2, by omega⟩)
    by_cases hlt : pl1.r < sp.L
    · simp only [hlt, decide_true, Bool.true_or, ↓reduceIte, hm]
      exact ⟨m, rfl, hcont⟩
    · have hL : pl1.r = sp.L := by omega
      cases hco : sp.clockOpt S1 with
      | none =>
        simp only [hlt, decide_false, Bool.false_or, Option.isNone_none, ↓reduceIte, hm]
        exact ⟨m, rfl, hcont⟩
      | some m2 =>
        simp only [hlt, decide_false, Bool.false_or, Option.isNone_some, Bool.false_eq_true,
          ↓reduceIte]
        refine ⟨m2, rfl, Or.inr (Or.inr ⟨sp.L - 1, ?_⟩)⟩
        obtain ⟨hC, hal⟩ := sp.clockOpt_inv hT hM.hRX (fun i => (sp.x_noE hM.plan hM.others i).1)
          (sp.needs_free_mono (fun _ h => by simp at h) (by rw [← hL]; exact hM.needs)) hM.tlY
          hM.noExpY (fun i s x g p n jj hq => (hM.routes _ _ _ _ _ _ _ hq).2.1) hM.xT H.L2 hco
        exact ⟨hC, by omega⟩

/-! ## The loser's moves that the winner answers at once -/

/-- After the winner takes a queen of the loser's, the attack goes on with the same plan and one
    queen fewer. -/
theorem attackInv_capture {S S2 : State} {j : Nat} {pl : Plan} {i : Nat}
    (hI : sp.AttackInv S j pl) (hi : i < sp.nc) (ho : sp.owner i = sp.winner)
    (hqi : S.q i sp.loser ≠ .dead) (hturn : S2.turn = sp.loser) (htg : S2.tg = S.tg)
    (hqX : ∀ v, S2.q v sp.winner = S.q v sp.winner)
    (hqY : ∀ v, v ≠ i → S2.q v sp.loser = S.q v sp.loser) (hqYi : S2.q i sp.loser = .dead)
    (hf : ∀ v, v ≠ i → S2.f v = S.f v) (hfi : S.f i ≠ 0 → S2.f i = S.f i)
    (hfi' : S.f i ≤ S2.f i) (hR : ∀ s, S2.R s = S.R s) (htl : ∀ s, S2.tl s = S.tl s) :
    sp.AttackInv S2 j pl ∧ aliveN S2 sp.loser sp.nc + 1 = aliveN S sp.loser sp.nc ∧
      zerosN S2 sp.nc ≤ zerosN S sp.nc := by
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hfm : ∀ v, S.f v ≤ S2.f v := fun v => by
    by_cases hv : v = i
    · subst hv; exact hfi'
    · rw [hf v hv]; exact Nat.le_refl _
  have hfree : ∀ v, sp.freeT S2 j v = sp.freeT S j v := fun v => by simp [freeT, hqX]
  have hsh2 : shut S2 i sp.winner = false := by
    apply shut_of_not_route; intro x g p n jj h
    have : S2.q i sp.loser = .route x g p n jj := h
    rw [hqYi] at this; cases this
  have hplan : sp.termPlan S2 sp.winner j = some pl := by
    rw [sp.termPlan_congr (fun l _ => hqX l.1) (fun l hl hhome => ?_) (htl _), hI.plan]
    obtain ⟨v, g⟩ := l
    obtain ⟨a, ha⟩ := sp.planLit_of_plan hI.plan hl
    obtain ⟨x, hx, -⟩ := sp.planLit_home hhome ha
    by_cases hv : v = i
    · subst hv
      have hown := sp.homeExit_own ho hx
      have hsh : shut S v sp.winner = false := by
        cases hs : shut S v sp.winner
        · rfl
        · simp [homeExit, hs] at hx
      exact sp.homeExit_congr (by rw [hsh2, hsh]) (hfi (by omega))
    · exact sp.homeExit_congr (shut_congr (hqY v hv) (hf v hv)) (hf v hv)
  have hblk2 : ∀ l ∈ pl.home, blockable S2 sp.winner l = true →
      l.v ≠ i ∧ blockable S sp.winner l = true := by
    intro l _ hb
    have hli : l.v ≠ i := by
      intro hli
      unfold blockable at hb
      rw [hli] at hb
      have : S2.q i sp.winner.opp = .dead := hqYi
      rw [this] at hb; simp at hb
    refine ⟨hli, ?_⟩
    rwa [blockable_congr (s := sp.winner) (hf l.v hli) (hqY l.v hli)] at hb
  refine ⟨⟨hturn, by rw [htg]; exact hI.tg, hI.hj, by rw [hR]; exact hI.hRX, hplan, hI.lt, ?_,
    by rw [htl]; exact hI.tlX, by rw [htl]; exact hI.tlY, ?_, ?_,
    fun v hv => by rw [hqX]; exact hI.others v hv, ?_, ?_, ?_, ?_⟩,
    aliveN_kill (fun v hv => by rw [hqY v hv]) hqYi hqi _ hi, zerosN_mono hfm _⟩
  · exact sp.needs_free_mono (fun v h => by rwa [hfree] at h)
      (sp.needs_kill i hqY hqYi hf (htl _) (hR _) hI.needs)
  · intro v hv
    by_cases hvi : v = i
    · subst hvi
      unfold exposed; rw [hv]
      have : S2.q v sp.winner.opp = .dead := hqYi
      rw [this]
    · rw [sp.exposed_congr (S := S) (by rw [hv]; exact hqY v hvi) (hf v hvi)]
      exact hI.noExpY v hv
  · intro v hv
    have hvi : v ≠ i := by rintro rfl; rw [ho] at hv; exact hXY hv
    rw [sp.exposed_congr (S := S) (by rw [hv, sp.loser_opp]; exact hqX v) (hf v hvi)]
    exact hI.noExpX v hv
  · intro v s x g p n jj hq
    rcases sp.side_cases s with rfl | rfl
    · rw [hqX] at hq; exact hI.routes _ _ _ _ _ _ _ hq
    · by_cases hvi : v = i
      · subst hvi; rw [hqYi] at hq; cases hq
      · rw [hqY v hvi] at hq; exact hI.routes _ _ _ _ _ _ _ hq
  · intro v x g p n jj hq hx
    rw [hqX] at hq
    exact Nat.le_trans (hI.xT v x g p n jj hq hx) (hfm v)
  · intro l hl x g p n jj hq
    by_cases hli : l.v = i
    · rw [hli, hqYi] at hq; cases hq
    · rw [hqY _ hli] at hq; exact hI.homeY l hl x g p n jj hq
  · intro l hl hb
    obtain ⟨-, hbS⟩ := hblk2 l hl hb
    obtain ⟨hbd, huniq⟩ := hI.blk l hl hbS
    refine ⟨sp.blockData_mono hbd hfm (hR _)
      (fun hF v x g p n jj hq => hF v x g p n jj (by rw [← hqX]; exact hq))
      (fun v h => by rwa [hfree] at h)
      (fun jY => sp.termCost_kill i hqY hqYi hf (htl _) jY)
      (fun jY => sp.termCost_kill i hqY hqYi hf (htl _) jY)
      (fun v => by
        by_cases hvi : v = i
        · rw [hvi]; exact Or.inr hqYi
        · exact Or.inl (hqY v hvi))
      (htl _),
      fun l' hl' hb' => huniq l' hl' (hblk2 l' hl' hb').2⟩

/-- **The winner takes a queen of the loser's** that the loser's move left on a guarded exit. -/
theorem capture_reply {S S1 : State} {j : Nat} {pl : Plan} {n : Nat} {k : Kind}
    (hI : sp.AttackInv S j pl)
    (hn : pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc + sp.L ≤ n + 1)
    (hmv : sp.Mv S (k, S1)) {w : Nat} (hw : sp.owner w = sp.winner)
    (hwe : sp.exposed S1 w = true) :
    ∃ m2, sp.sigma S1 = some m2 ∧ sp.Cont m2.2 n := by
  have hT := hI.turn
  obtain ⟨-, -, hqX, hRX1, -, hturn1, htg1⟩ := sp.loser_moves hI hmv
  have hR1 : S1.R S1.turn ≠ some 1 := by rw [hturn1, hRX1, hI.hRX]; simp
  by_cases hc : S1.tl S1.turn = 1 ∧ sp.complete S1 S1.turn = true
  · refine ⟨_, by rw [sp.sigma_altar1 hR1 hc.1 hc.2, sp.pick_altar (by omega) hc.2], Or.inl ?_⟩
    simp [mated, hc.1]
  have how : (sp.owner w).opp = S.turn := by rw [hw, hT]; rfl
  obtain ⟨-, -, -, hwnc⟩ := sp.exposed_source hmv how hwe (hI.noExpY w hw)
  have hmem := sp.pxQ_mem hwnc (by rw [hw, hturn1]) hwe
  have hsome := sp.find_moves_isSome (p := isPxQ) hmem rfl
  cases hp : (sp.moves S1).find? (fun m => isPxQ m.1) with
  | none => rw [hp] at hsome; cases hsome
  | some m2 =>
    refine ⟨m2, sp.sigma_pxq hR1 hc hp, Or.inr (Or.inl ?_)⟩
    obtain ⟨hmv2, hk2⟩ := sp.find_moves (p := isPxQ) hp
    obtain ⟨k2, S2⟩ := m2
    cases hmv2 with
    | pxQ i hi ho he =>
      dsimp only
      have ho' : (sp.owner i).opp = S.turn := by rw [ho, hturn1, hT]; rfl
      obtain ⟨q, hS1, hqi, -⟩ := sp.exposed_source hmv ho' he (hI.noExpY i (by rw [ho, hturn1]))
      have hT1o : S1.turn.opp = sp.loser := by rw [hturn1]; rfl
      obtain ⟨hI2, hal, hz⟩ := sp.attackInv_capture (S2 := if S1.f i = 0 then
          (S1.next.setQ i S1.turn.opp .dead).setF i 2 else S1.next.setQ i S1.turn.opp .dead)
        hI hi (by rw [ho, hturn1]) (by rw [← hT]; exact hqi)
        (by split <;> simp [hturn1, loser])
        (by split <;> simp [hS1])
        (fun v => by split <;> simp [hS1, hT, loser])
        (fun v hv => by split <;> simp [hS1, hT, hv])
        (by split <;> simp [hT1o])
        (fun v hv => by split <;> simp [hS1, hv])
        (fun h0 => by split <;> rename_i h <;> simp [hS1] at h ⊢ <;> omega)
        (by split <;> rename_i h <;> simp [hS1] at h ⊢ <;> omega)
        (fun s => by split <;> simp [hS1])
        (fun s => by split <;> simp [hS1])
      exact ⟨j, pl, hI2, by omega⟩
    | _ => simp [isPxQ] at hk2

theorem launch_inv {S S1 : State} {w : Nat} {x : Exit} {g : Bool}
    (hm : sp.Mv S (.launch w x g, S1)) :
    ∃ need, S1 = S.next.setQ w S.turn (.route x g 1 need none) ∧
      sp.ExitOK S.turn w (S.f w) x g need ∧ S.q w S.turn = .home ∧ w < sp.nc := by
  cases hm with
  | launch _ _ _ need hi hq hs hx hw => exact ⟨need, rfl, hx, hq, hi⟩

/-- A launch off no guarded exit, where the other side's queen could leave too: past a pushed
    pawn, by the owner's exit or eT. -/
theorem launch_unguarded {s : Side} {i f : Nat} {x : Exit} {g : Bool} {need : Nat}
    (hx : sp.ExitOK s i f x g need) (hg : ¬ sp.Guarded s i f x g)
    (hown : sp.owner i ≠ s → 1 ≤ f) : 1 ≤ f ∧ (x = .P ∨ x = .T) := by
  unfold ExitOK at hx; unfold Guarded at hg
  rcases hx with ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ |
    ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩ | ⟨ho, hf, rfl, rfl, rfl⟩
  · exact ⟨hf, Or.inl rfl⟩
  · have := hown ho; omega
  · exact absurd ⟨ho, Or.inl ⟨hf, rfl, rfl⟩⟩ hg
  · exact ⟨by omega, Or.inr rfl⟩
  · exact ⟨by omega, Or.inr rfl⟩
  · exact absurd ⟨ho, Or.inr ⟨hf, rfl, rfl⟩⟩ hg

/-- After the loser shuts in a queen of the target that has its block data, it needs `L` moves
    or more, with no push free: by (b), or by (a), where a term that names the queen's controller
    needed a move more, and in any other, each literal still costs `t` moves or more, by its own
    queen at home or by any queen crossing over, the one just sent out too. -/
theorem needs_block (H : sp.Hyp) {S S1 : State} {j i : Nat} {x : Exit} {g : Bool}
    (hT : S.turn = sp.loser) (hm : sp.Mv S (.launch i x g, S1))
    (hg : ¬ sp.Guarded S.turn i (S.f i) x g) (hb : sp.BlockData S j i) :
    sp.NeedsGE S1 sp.loser (fun _ => false) sp.L := by
  obtain ⟨-, -, hRY, hbc⟩ := hb
  obtain ⟨need, hS1, hx, -⟩ := sp.launch_inv hm
  have hR1 : S1.R sp.loser = none := by rw [hS1]; simpa using hRY
  refine ⟨by simp [clockLeast, hR1], fun jY hjY c hc => ?_⟩
  rcases hbc with ⟨-, -, ha3, hhome, htlc⟩ | hbb
  · by_cases hin : ∃ g', (i, g') ∈ sp.termAt sp.loser jY
    · obtain ⟨g', hg'⟩ := hin
      have hd := sp.termCost_launch (free := fun _ => false) H.t2 hm hg jY
      rw [hT] at hd
      exact ge_of_drop1 hd (ha3 jY g' hg' hjY) c hc
    · have hn := sp.need_ge hx
      have ht := H.t2
      have hq1 : ∀ v, v ≠ i → S1.q v sp.loser = S.q v sp.loser := fun v hv => by
        rw [hS1]; simp [hv]
      have hf1 : ∀ v, S1.f v = S.f v := fun v => by rw [hS1]; rfl
      have hqi : S1.q i sp.loser = .route x g 1 need none := by rw [hS1, ← hT]; simp
      have hlit : ∀ l ∈ sp.termAt sp.loser jY, ∀ a,
          sp.litCost S1 sp.loser (fun _ => false) jY l = some a →
          sp.t ≤ a ∧ ((fun _ => true) l = false → sp.t + 1 ≤ a) := by
        intro l hl a ha
        refine ⟨?_, by simp⟩
        have hli : l.1 ≠ i := fun h => hin ⟨l.2, by rw [← h]; exact hl⟩
        have hql := hhome l.1
        rw [← hq1 l.1 hli] at hql
        unfold litCost at ha
        rcases hql with h | h <;> rw [h] at ha
        · simp only [qCost] at ha; exact sp.fromHome_ge ha
        · simp [qCost] at ha
      have hacr : ∀ l ∈ sp.termAt sp.loser jY, ∀ v a,
          sp.acrossCost S1 sp.loser (fun _ => false) v = some a →
          sp.t ≤ a ∧ ((fun _ => true) l = false → sp.t + 1 ≤ a) := by
        intro l _ v a ha
        refine ⟨?_, by simp⟩
        by_cases hvi : v = i
        · rw [hvi] at ha
          exact sp.acrossCost_route_ge hqi (by omega) (by omega) ha
        · have hqv := hhome v
          rw [← hq1 v hvi] at hqv
          have := sp.acrossCost_home hqv ha
          omega
      obtain ⟨h1, -⟩ := sp.termCost_ge (fun _ => true) hlit hacr c hc
      rw [H.lenY jY hjY] at h1
      have : S1.tl sp.loser = sp.c := by rw [hS1, ← htlc]; rfl
      unfold L; omega
  · have hd := sp.termCost_launch (free := fun _ => true) H.t2 hm hg jY
    rw [hT] at hd
    exact ge_of_drop0 (sp.termCost_free_mono (S := S1) (s := sp.loser) (free' := fun _ => false)
      (free := fun _ => true) (fun _ _ => rfl) jY) (ge_of_drop1 hd (hbb jY hjY)) c hc

/-- **The loser shuts in a queen of the target** that has its block data: the winner's plan is
    gone, and the clock it falls back on wins. -/
theorem block_reply (H : sp.Hyp) {S S1 : State} {j : Nat} {pl : Plan} {n : Nat}
    (hI : sp.AttackInv S j pl)
    (hn : pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc + sp.L ≤ n + 1)
    {w : Nat} {x : Exit} {g : Bool} (hmv : sp.Mv S (.launch w x g, S1))
    (hnoexp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    {l : Home} (hl : l ∈ pl.home) (hlw : l.v = w) :
    ∃ m2, sp.sigma S1 = some m2 ∧ sp.Cont m2.2 n := by
  have hT := hI.turn
  obtain ⟨-, -, hqX, hRX1, -, hturn1, htg1⟩ := sp.loser_moves hI hmv
  have hstop := sp.noStop_after hmv hT hnoexp w x g rfl
  obtain ⟨need, hS1, hx, hqw, hw⟩ := sp.launch_inv hmv
  obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hI.plan).mp hl
  subst hlw
  obtain ⟨hf1, hxPT⟩ := sp.launch_unguarded hx hstop (fun ho => by
    have ho' : sp.owner l.v = sp.winner := by
      rcases sp.side_cases (sp.owner l.v) with h | h
      · exact h
      · rw [hT] at ho; exact absurd h ho
    exact (sp.homeExit_own ho' hlx).1)
  have hqY : S.q l.v sp.loser = .home := by rw [← hT]; exact hqw
  have hblS : blockable S sp.winner l = true := by
    unfold blockable
    have : S.q l.v sp.winner.opp = .home := hqY
    simp [this, hf1]
  obtain ⟨hbd, -⟩ := hI.blk l hl hblS
  -- the winner's queen there is shut in, so its plan is gone
  have hshut : shut S1 l.v sp.winner = true := by
    have hf0 : S.f l.v ≠ 0 := by omega
    rw [hS1]
    rcases hxPT with rfl | rfl <;> cases g <;> simp [shut, hT, loser, hf0]
  have hq1 : S1.q l.v sp.winner = .home := by rw [hqX]; exact hlq
  have hplan1 : sp.termPlan S1 sp.winner j = none := by
    have hlit : sp.planLit S1 sp.winner j (l.v, l.g) = none := by
      simp [planLit, hq1, homeExit, hshut]
    rw [sp.termPlan_eq, costSum_none _ _ _ hlt hlit]; rfl
  have hcS : sp.complete S sp.winner = false := by
    cases hc : sp.complete S sp.winner
    · rfl
    · have := sp.complete_target H hI.plan hI.others hc _ hlt
      simp [hlq, arrivedAt] at this
  have hc1 : sp.complete S1 S1.turn = false := by
    rw [hturn1, sp.complete_congr hqX]; exact hcS
  have hp : (sp.moves S1).find? (fun m => isPxQ m.1) = none := by
    cases h : (sp.moves S1).find? (fun m => isPxQ m.1) with
    | none => rfl
    | some m =>
      exfalso
      obtain ⟨hmv2, hk⟩ := sp.find_moves (p := isPxQ) h
      obtain ⟨k, S'⟩ := m
      cases hmv2 with
      | pxQ i hi ho he => rw [hnoexp i (by rw [ho, hturn1])] at he; cases he
      | _ => simp [isPxQ] at hk
  have hRX : S1.R S1.turn = none := by rw [hturn1, hRX1]; exact hI.hRX
  rw [sp.sigma_target hRX hc1 hp (by rw [htg1]; exact hI.tg)]
  have hpl1 : sp.termPlan S1 S1.turn j = none := by rw [hturn1]; exact hplan1
  rw [hpl1]
  simp only
  have hq1Y : S1.q l.v sp.loser = .route x g 1 need none := by rw [hS1]; simp [hT]
  obtain ⟨m2, hco⟩ := sp.clockOpt_some (i := l.v) hw hRX (by rw [hturn1]; exact hq1)
    (by rw [hturn1]; exact hbd.1)
    (by rw [hturn1]; show S1.q l.v sp.loser ≠ _; rw [hq1Y]; simp)
    (by rw [hturn1]; show S1.q l.v sp.loser ≠ _; rw [hq1Y]; simp)
  rw [hco]
  refine ⟨m2, rfl, Or.inr (Or.inr ⟨sp.L - 1, ?_⟩)⟩
  have ht1 : 1 ≤ sp.t := by have := H.t2; omega
  obtain ⟨hC, hal⟩ := sp.clockOpt_inv hturn1 (by rw [hRX1]; exact hI.hRX)
    (fun i => by rw [hqX]; exact (sp.x_noE hI.plan hI.others i).1)
    (sp.needs_block H hT hmv hstop hbd) (by rw [hS1]; simpa using hI.tlY) hnoexp
    (fun i s x g p n jj hq => (sp.mv_routes2 ht1 hmv hI.routes _ _ _ _ _ _ _ hq).2.1)
    (fun i x g p n jj hq hx => by
      rw [hqX] at hq
      have := hI.xT i x g p n jj hq hx
      rw [hS1]; simpa using this)
    H.L2 hco
  have hal1 : aliveN S1 sp.loser sp.nc = aliveN S sp.loser sp.nc :=
    aliveN_congr _ (fun v _ => by rw [← hT]; exact sp.mv_dead_own hmv v)
  have hr := sp.plan_r_pos hI.plan hI.tlX
  exact ⟨hC, by omega⟩

/-! ## The loser's other moves -/

/-- A move of the loser's that leaves the pawns as they were, and each queen of its on a controller
    of the target at home where it was or on its clock square: the attack's facts carry over to
    the winner's turn. -/
theorem mid_keep (H : sp.Hyp) {S S1 : State} {j : Nat} {pl : Plan} {k : Kind}
    (hI : sp.AttackInv S j pl) (hmv : sp.Mv S (k, S1))
    (hnoexp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    (htlY1 : 0 < S1.tl sp.loser) (hf : ∀ v, S1.f v = S.f v)
    (hY : ∀ l ∈ pl.home, S1.q l.v sp.loser = S.q l.v sp.loser ∨ S1.q l.v sp.loser = .onE) :
    sp.MidInv S1 j pl ∧ zerosN S1 sp.nc = zerosN S sp.nc ∧
      aliveN S1 sp.loser sp.nc = aliveN S sp.loser sp.nc := by
  have hT := hI.turn
  have hTo : S.turn.opp = sp.winner := by rw [hT, sp.loser_opp]
  obtain ⟨-, -, hqX, hRX1, htlX1, hturn1, htg1⟩ := sp.loser_moves hI hmv
  have hstop := sp.noStop_after hmv hT hnoexp
  have ht1 : 1 ≤ sp.t := by have := H.t2; omega
  have hfree : ∀ v, sp.freeT S1 j v = sp.freeT S j v := fun v => by simp [freeT, hqX]
  have hnoX : ∀ i, sp.owner i = sp.loser → sp.exposed S1 i = false := fun i hi => by
    rw [sp.exposed_congr (S := S) (by rw [hi, sp.loser_opp]; exact hqX i) (hf i)]
    exact hI.noExpX i hi
  have hbl : ∀ l ∈ pl.home, blockable S1 sp.winner l = true → blockable S sp.winner l = true := by
    intro l hl hb
    rcases hY l hl with h | h
    · rwa [blockable_congr (s := sp.winner) (hf l.v) h] at hb
    · unfold blockable at hb
      have : S1.q l.v sp.winner.opp = .onE := h
      rw [this] at hb; simp at hb
  refine ⟨⟨hturn1, by rw [htg1]; exact hI.tg, hI.hj, by rw [hRX1]; exact hI.hRX, ?_,
    Nat.le_of_lt hI.lt, ?_, by rw [htlX1]; exact hI.tlX, htlY1, hnoexp,
    fun i _ hi _ he _ => absurd ((hnoX i hi).symm.trans he) Bool.false_ne_true,
    fun i hi he => absurd ((hnoX i hi).symm.trans he) Bool.false_ne_true,
    fun v hv => by rw [hqX]; exact hI.others v hv,
    sp.mv_routes2 ht1 hmv hI.routes, ?_, ?_, ?_⟩,
    zerosN_congr (S := S) (S' := S1) hf _,
    aliveN_congr _ (fun v _ => by rw [← hT]; exact sp.mv_dead_own hmv v)⟩
  · refine sp.plan_keep hI.plan hqX (fun l hl => ⟨?_, hf l.v⟩) htlX1
    rcases hY l hl with h | h
    · exact shut_congr h (hf l.v)
    · rw [shut_of_not_route (S := S1) (v := l.v) (s := sp.winner) (fun x g p n jj h' => by
          have : S1.q l.v sp.loser = .route x g p n jj := h'
          rw [h] at this; cases this),
        shut_of_not_route (S := S) (v := l.v) (s := sp.winner)
          (fun x g p n jj h' => hI.homeY l hl x g p n jj h')]
  · have := sp.needs_step hmv H.t2
      (fun i x g p n jj hq => (hI.routes _ _ _ _ _ _ _ hq).2.1)
      (fun i x g p n jj hq hx => by rw [hTo] at hq; exact hI.xT i x g p n jj hq hx)
      hstop (by rw [hT]; exact hI.needs)
    rw [hT] at this
    exact sp.needs_free_mono (fun v h => by rwa [hfree] at h) this
  · intro i x g p n jj hq hx
    rw [hqX] at hq; rw [hf]; exact hI.xT i x g p n jj hq hx
  · intro l hl x g p n jj hq
    rcases hY l hl with h | h
    · rw [h] at hq; exact hI.homeY l hl x g p n jj hq
    · rw [h] at hq; cases hq
  · intro l0 hl0 hb0 l hl hne hb
    exact absurd ((hI.blk l0 hl0 (hbl l0 hl0 hb0)).2 l hl (hbl l hl hb)) hne

theorem set_inv {S S1 : State} {u : Nat} (hm : sp.Mv S (.set u, S1)) :
    S1 = S.next.setF u 1 ∧ u < sp.nc ∧ sp.owner u = S.turn ∧ sp.pushable u = true ∧
      S.f u = 0 := by
  cases hm with
  | set _ hi ho hp hf => exact ⟨rfl, hi, ho, hp, hf⟩

/-- **The loser pushes a pawn.** A push the count gets for free makes the target's queen there take
    the detour, one move more; any other keeps the plan and lowers the count of unpushed pawns. -/
theorem mid_push (H : sp.Hyp) {S S1 : State} {j : Nat} {pl : Plan} {u : Nat}
    (hI : sp.AttackInv S j pl) (hmv : sp.Mv S (.set u, S1))
    (hnoexp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    (htlY1 : 0 < S1.tl sp.loser) :
    ∃ pl1, sp.MidInv S1 j pl1 ∧ pl1.r + zerosN S1 sp.nc ≤ pl.r + zerosN S sp.nc ∧
      aliveN S1 sp.loser sp.nc = aliveN S sp.loser sp.nc := by
  have hT := hI.turn
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  have hTo : S.turn.opp = sp.winner := by rw [hT, sp.loser_opp]
  obtain ⟨-, -, hqX, hRX1, htlX1, hturn1, htg1⟩ := sp.loser_moves hI hmv
  obtain ⟨hS1, hu, hou, hpu, hfu⟩ := sp.set_inv hmv
  rw [hT] at hou
  have hon : sp.owner u ≠ sp.winner := by rw [hou]; exact hXY.symm
  have hstop := sp.noStop_after hmv hT hnoexp
  have ht1 : 1 ≤ sp.t := by have := H.t2; omega
  have hqY : ∀ v, S1.q v sp.loser = S.q v sp.loser := fun v => by rw [hS1]; simp
  have hf1 : ∀ v, v ≠ u → S1.f v = S.f v := fun v hv => by rw [hS1]; simp [hv]
  have hfu1 : S1.f u = 1 := by rw [hS1]; simp
  have hfm : ∀ v, S.f v ≤ S1.f v := fun v => by
    by_cases hv : v = u
    · rw [hv, hfu1, hfu]; omega
    · rw [hf1 v hv]; exact Nat.le_refl _
  have hfree : ∀ v, sp.freeT S1 j v = sp.freeT S j v := fun v => by simp [freeT, hqX]
  have hz : zerosN S1 sp.nc + 1 ≤ zerosN S sp.nc :=
    zerosN_push hfm hfu (by rw [hfu1]; omega) _ hu
  have hal : aliveN S1 sp.loser sp.nc = aliveN S sp.loser sp.nc :=
    aliveN_congr _ (fun v _ => by rw [hqY])
  have hbl : ∀ l : Home, l.v ≠ u → blockable S1 sp.winner l = blockable S sp.winner l :=
    fun l hl => blockable_congr (s := sp.winner) (hf1 _ hl) (hqY _)
  have hnoX : ∀ i, sp.owner i = sp.loser → i ≠ u → sp.exposed S1 i = false := fun i hi hiu => by
    rw [sp.exposed_congr (S := S) (by rw [hi, sp.loser_opp]; exact hqX i) (hf1 i hiu)]
    exact hI.noExpX i hi
  have hxT1 : ∀ i x g p n jj, S1.q i sp.winner = .route x g p n jj → x = .T → 1 ≤ S1.f i :=
    fun i x g p n jj hq hx => by
      rw [hqX] at hq; exact Nat.le_trans (hI.xT i x g p n jj hq hx) (hfm i)
  by_cases hfr : sp.freeT S j u = true
  · -- a free push: the target's queen at `u` now takes the detour
    have hfr' := hfr
    simp only [freeT, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hfr'
    obtain ⟨hut, hqXu⟩ := hfr'
    have hex0 : sp.homeExit S sp.winner u false = some .F := by
      have hsh : shut S u sp.winner = false := by simp [shut, hfu]
      simp [homeExit, hsh, hon, hfu]
    have hmemF : Home.mk u false .F ∈ pl.home := (sp.mem_home hI.plan).mpr ⟨hut, hqXu, hex0⟩
    have hnr : ∀ x g p n jj, S.q u sp.loser ≠ .route x g p n jj := hI.homeY _ hmemF
    have hex1 : sp.homeExit S1 sp.winner u false = some .T := by
      have hsh : shut S1 u sp.winner = false :=
        shut_of_not_route (fun x g p n jj h => hnr x g p n jj (by rw [← hqY]; exact h))
      simp [homeExit, hsh, hon, hfu1]
    have hlit : ∀ l ∈ sp.termAt sp.winner j, l.1 ≠ u →
        sp.planLit S1 sp.winner j l = sp.planLit S sp.winner j l :=
      fun l _ hl => sp.planLit_congr (hqX _)
        (fun _ => sp.homeExit_congr (shut_congr (hqY _) (hf1 _ hl)) (hf1 _ hl))
    have ha : sp.planLit S sp.winner j (u, false) = some sp.t := by
      simp [planLit, hqXu, hex0, exitCost]
    have ha' : sp.planLit S1 sp.winner j (u, false) = some (sp.t + 1) := by
      simp [planLit, hqX, hqXu, hex1, exitCost]
    obtain ⟨pl1, hpl1, hr1⟩ := sp.plan_change hI.plan (H.ndX j) hut hlit ha ha' htlX1
    have hhome1 : ∀ l ∈ pl1.home, l.v ≠ u → l ∈ pl.home := by
      intro l hl hlu
      obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hpl1).mp hl
      refine (sp.mem_home hI.plan).mpr ⟨hlt, by rw [← hqX]; exact hlq, ?_⟩
      rw [← hlx]
      exact (sp.homeExit_congr (shut_congr (hqY _) (hf1 _ hlu)) (hf1 _ hlu)).symm
    -- with a free push left, block data stands only by (b), which the push keeps
    have hBCb : ∀ i0, sp.BlockData S j i0 → ∀ i, sp.clockOK i sp.winner = true →
        sp.BlockData S1 j i := by
      intro i0 hb i hci
      obtain ⟨-, hnF, hRY, hbc⟩ := hb
      have hbb : ∀ jY, jY < (sp.terms sp.loser).length → ∀ c,
          sp.termCost S sp.loser (fun _ => true) jY = some c → sp.L + 1 ≤ c := by
        rcases hbc with ⟨ha1, -, -⟩ | hbb
        · exact absurd hfu (ha1 u hfr hou hpu)
        · exact hbb
      refine ⟨hci, fun v x g p n jj hq => hnF v x g p n jj (by rw [← hqX]; exact hq),
        by rw [hS1]; simpa using hRY, Or.inr fun jY hjY c hc => ?_⟩
      have := sp.termCost_push_free (free := fun _ => true) hmv rfl jY
      rw [hT] at this
      rw [this] at hc
      exact hbb jY hjY c hc
    refine ⟨pl1, ⟨hturn1, by rw [htg1]; exact hI.tg, hI.hj, by rw [hRX1]; exact hI.hRX, hpl1,
      by have := hI.lt; omega, ?_, by rw [htlX1]; exact hI.tlX, htlY1, hnoexp, ?_, ?_,
      fun v hv => by rw [hqX]; exact hI.others v hv, sp.mv_routes2 ht1 hmv hI.routes, hxT1,
      ?_, ?_⟩, by omega, hal⟩
    · have := sp.needs_push_free hmv hfr (by rw [hT]; exact hI.needs)
      rw [hT] at this
      rw [show pl1.r = pl.r + 1 by omega]
      exact sp.needs_free_mono (fun v h => by rwa [hfree] at h) this
    · intro i i' hi _ he _
      exfalso
      by_cases hiu : i = u
      · rw [hiu] at he
        unfold exposed at he
        rw [hou, sp.loser_opp, hqX, hqXu] at he
        cases he
      · rw [hnoX i hi hiu] at he; cases he
    · intro i hi he
      exfalso
      by_cases hiu : i = u
      · rw [hiu] at he
        unfold exposed at he
        rw [hou, sp.loser_opp, hqX, hqXu] at he
        cases he
      · rw [hnoX i hi hiu] at he; cases he
    · intro l hl x g p n jj hq
      rw [hqY] at hq
      by_cases hlu : l.v = u
      · rw [hlu] at hq; exact hnr x g p n jj hq
      · exact hI.homeY l (hhome1 l hl hlu) x g p n jj hq
    · intro l0 hl0 hb0 l hl hne hb
      by_cases hlu : l.v = u
      · have hl0u : l0.v ≠ u := fun h => hne (by rw [hlu, h])
        have hb0' : blockable S sp.winner l0 = true := by rw [← hbl l0 hl0u]; exact hb0
        obtain ⟨hbd0, huniq0⟩ := hI.blk l0 (hhome1 l0 hl0 hl0u) hb0'
        refine ⟨by rw [hlu]; exact hBCb _ hbd0 u (H.clock u hpu), fun l' hl' hne' hb' => ?_⟩
        by_cases hl'u : l'.v = u
        · rw [hl'u, hlu]
        · exact absurd (huniq0 l' (hhome1 l' hl' hl'u) (by rw [← hbl l' hl'u]; exact hb')) hne'
      · have hbS : blockable S sp.winner l = true := by rw [← hbl l hlu]; exact hb
        obtain ⟨hbd, huniq⟩ := hI.blk l (hhome1 l hl hlu) hbS
        refine ⟨hBCb _ hbd _ hbd.1, fun l' hl' hne' hb' => ?_⟩
        by_cases hl'u : l'.v = u
        · exfalso
          have hl0u : l0.v ≠ u := fun h => hne' (by rw [hl'u, h])
          exact hne (huniq l0 (hhome1 l0 hl0 hl0u) (by rw [← hbl l0 hl0u]; exact hb0)).symm
        · exact huniq l' (hhome1 l' hl' hl'u) (by rw [← hbl l' hl'u]; exact hb')
  · -- any other push: the plan stays
    have hneeds1 : sp.NeedsGE S1 sp.loser (sp.freeT S j) pl.r := by
      have := sp.needs_step hmv H.t2
        (fun i x g p n jj hq => (hI.routes _ _ _ _ _ _ _ hq).2.1)
        (fun i x g p n jj hq hx => by rw [hTo] at hq; exact hI.xT i x g p n jj hq hx)
        hstop (by rw [hT]; exact hI.needs)
      rwa [hT] at this
    have hnu : ∀ l ∈ pl.home, l.v ≠ u := by
      intro l hl hlu
      obtain ⟨hlt, hlq, hlx⟩ := (sp.mem_home hI.plan).mp hl
      rw [hlu] at hlt hlq hlx
      cases hg : l.g
      · rw [hg] at hlt
        exact hfr (by simp [freeT, hlt, hlq])
      · rw [hg] at hlx
        simp [homeExit, hon, hfu, shut] at hlx
    have hpl1 : sp.termPlan S1 sp.winner j = some pl :=
      sp.plan_keep hI.plan hqX (fun l hl => ⟨shut_congr (hqY _) (hf1 _ (hnu l hl)),
        hf1 _ (hnu l hl)⟩) htlX1
    refine ⟨pl, ⟨hturn1, by rw [htg1]; exact hI.tg, hI.hj, by rw [hRX1]; exact hI.hRX, hpl1,
      Nat.le_of_lt hI.lt, sp.needs_free_mono (fun v h => by rwa [hfree] at h) hneeds1,
      by rw [htlX1]; exact hI.tlX, htlY1, hnoexp, ?_, ?_,
      fun v hv => by rw [hqX]; exact hI.others v hv, sp.mv_routes2 ht1 hmv hI.routes, hxT1,
      fun l hl x g p n jj hq => by rw [hqY] at hq; exact hI.homeY l hl x g p n jj hq, ?_⟩,
      by omega, hal⟩
    · intro i i' hi hi' he he'
      by_cases hiu : i = u
      · by_cases hiu' : i' = u
        · rw [hiu, hiu']
        · rw [hnoX i' hi' hiu'] at he'; cases he'
      · rw [hnoX i hi hiu] at he; cases he
    · intro i hi he l hl
      by_cases hiu : i = u
      · rw [hiu] at he
        cases hb : blockable S1 sp.winner l
        · rfl
        · exfalso
          have hbS : blockable S sp.winner l = true := by rw [← hbl l (hnu l hl)]; exact hb
          obtain ⟨⟨-, hnF, -⟩, -⟩ := hI.blk l hl hbS
          unfold exposed at he
          rw [hou, sp.loser_opp] at he
          split at he
          · next x g p n jj hq =>
            have hxF : x = .F := by
              rw [hfu1] at he
              cases x <;> simp at he ⊢
            exact hnF u x g p n jj (by rw [← hqX]; exact hq) hxF
          · cases he
      · rw [hnoX i hi hiu] at he; cases he
    · intro l0 hl0 hb0 l hl hne hb
      have h0 : blockable S sp.winner l0 = true := by rw [← hbl l0 (hnu l0 hl0)]; exact hb0
      have h1 : blockable S sp.winner l = true := by rw [← hbl l (hnu l hl)]; exact hb
      exact absurd ((hI.blk l0 hl0 h0).2 l hl h1) hne

/-- **The loser's move, when the winner has nothing to take and no queen of the target is shut
    in**: the attack's facts hold at the winner's turn, with no larger count. -/
theorem loser_mid (H : sp.Hyp) {S S1 : State} {j : Nat} {pl : Plan} {k : Kind}
    (hI : sp.AttackInv S j pl) (hmv : sp.Mv S (k, S1))
    (hnoexp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false)
    (hnb : ∀ w x g, k = .launch w x g → ∀ l ∈ pl.home, l.v ≠ w)
    (htlY1 : 0 < S1.tl sp.loser) :
    ∃ pl1, sp.MidInv S1 j pl1 ∧ pl1.r + zerosN S1 sp.nc + aliveN S1 sp.loser sp.nc ≤
      pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc := by
  have hT := hI.turn
  have hroute : ∀ l ∈ pl.home, ∀ i x g p n jj, S.q i S.turn = .route x g p n jj → l.v ≠ i :=
    fun l hl i x g p n jj hq h => hI.homeY l hl x g p n jj (by rw [h, ← hT]; exact hq)
  have keep : (∀ v, S1.f v = S.f v) →
      (∀ l ∈ pl.home, S1.q l.v sp.loser = S.q l.v sp.loser ∨ S1.q l.v sp.loser = .onE) →
      ∃ pl1, sp.MidInv S1 j pl1 ∧ pl1.r + zerosN S1 sp.nc + aliveN S1 sp.loser sp.nc ≤
        pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc := fun hf hY => by
    obtain ⟨hM, hz, hal⟩ := sp.mid_keep H hI hmv hnoexp htlY1 hf hY
    exact ⟨pl, hM, by omega⟩
  have hmv' := hmv
  cases hmv with
  | set u =>
    obtain ⟨pl1, hM, hr, hal⟩ := sp.mid_push H hI hmv' hnoexp htlY1
    exact ⟨pl1, hM, by omega⟩
  | pxQ i => exact absurd rfl ((sp.loser_moves hI hmv').1 i)
  | qxE i => exact absurd rfl ((sp.loser_moves hI hmv').2.1 i)
  | tick r => exact keep (fun v => by simp) (fun l _ => Or.inl (by simp))
  | altar => exact keep (fun v => by simp) (fun l _ => Or.inl (by simp))
  | on i x g p n jj hi hq =>
    exact keep (fun v => by simp) (fun l hl => Or.inl (by simp [hroute l hl i x g p n jj hq]))
  | arrive i x g p n jj jj' hi hq =>
    exact keep (fun v => by simp) (fun l hl => Or.inl (by simp [hroute l hl i x g p n jj hq]))
  | back i x g p n jj hi hq =>
    exact keep (fun v => by simp) (fun l hl => Or.inl (by simp [hroute l hl i x g p n jj hq]))
  | clock i hi hq =>
    exact keep (fun v => by simp) (fun l hl => by
      by_cases h : l.v = i
      · right; rw [h]; simp [hT]
      · left; simp [h])
  | launch w x g need hi hq =>
    exact keep (fun v => by simp) (fun l hl => Or.inl (by simp [hnb w x g rfl l hl]))
  | cross i x g n hi hq =>
    exact keep (fun v => by simp) (fun l hl => Or.inl (by simp [hroute l hl i x g n n none hq]))
  | wait => exact keep (fun v => by simp) (fun l _ => Or.inl (by simp))

/-! ## The attack wins -/

/-- **The attack phase wins** (item 9): from it, at the loser's turn, no move of the loser's mates,
    and after each the winner mates within the count's moves playing `sigma`, whatever the loser
    does. -/
theorem attack_wins (H : sp.Hyp) : ∀ n (S : State) (j : Nat) (pl : Plan), sp.AttackInv S j pl →
    pl.r + zerosN S sp.nc + aliveN S sp.loser sp.nc + sp.L ≤ n →
    ∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2 := by
  intro n
  induction n with
  | zero => intro S j pl hI hn; have := H.L2; omega
  | succ n ih =>
    intro S j pl hI hn m hm
    obtain ⟨k, S1⟩ := m
    have hmv := sp.mem_moves hm
    have hT := hI.turn
    have hr := sp.plan_r_pos hI.plan hI.tlX
    have hneeds2 : sp.NeedsGE S S.turn (sp.freeT S j) 2 := by
      rw [hT]; exact NeedsGE.mono sp hI.needs (by omega)
    obtain ⟨hnm, htl1⟩ :=
      sp.mv_not_mated hmv (by rw [hT]; exact H.ndY) hneeds2 (by rw [hT]; exact hI.tlY)
    rw [hT] at htl1
    refine ⟨hnm, ?_⟩
    simp only [WinsIn]
    have hcont : ∃ m2, sp.sigma S1 = some m2 ∧ sp.Cont m2.2 n := by
      by_cases hcap : ∃ w, sp.owner w = sp.winner ∧ sp.exposed S1 w = true
      · obtain ⟨w, hw, hwe⟩ := hcap
        exact sp.capture_reply hI hn hmv hw hwe
      · have hnoexp : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false := fun i hi => by
          cases he : sp.exposed S1 i
          · rfl
          · exact absurd ⟨i, hi, he⟩ hcap
        by_cases hblk : ∃ w x g, k = .launch w x g ∧ ∃ l ∈ pl.home, l.v = w
        · obtain ⟨w, x, g, rfl, l, hl, hlw⟩ := hblk
          exact sp.block_reply H hI hn hmv hnoexp hl hlw
        · obtain ⟨pl1, hM, hle⟩ := sp.loser_mid H hI hmv hnoexp
            (fun w x g hk l hl hlw => hblk ⟨w, x, g, hk, l, hl, hlw⟩) htl1
          exact sp.mid_reply H hM (by omega)
    obtain ⟨m2, hs, hc⟩ := hcont
    refine ⟨m2, hs, ?_⟩
    rcases hc with hmt | ⟨j2, pl2, hI2, hn2⟩ | ⟨r, hC, hn2⟩
    · exact Or.inl hmt
    · exact Or.inr (ih _ j2 pl2 hI2 hn2)
    · exact Or.inr (sp.clock_wins H.ndY H.t2 n _ r hC hn2)

end Spec

end LatticeChess.Race

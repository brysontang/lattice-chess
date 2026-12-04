/-
  Lattice Chess N×N — The race game's moves, characterized
  ========================================================
  `Spec.moves` (Race.lean) lists every move of the side to move, as the script does. Here each
  move is described by what it changes (`Mv`), so that the proof that the winner's strategy wins
  (docs/PSPACE-PLAN.md, item 9) can reason about one move at a time.
-/
import LatticeChess.Race

namespace LatticeChess.Race

namespace State

variable (S : State)

@[simp] theorem setQ_q (i : Nat) (s : Side) (x : Queen) (i' : Nat) (s' : Side) :
    (S.setQ i s x).q i' s' = if i' = i ∧ s' = s then x else S.q i' s' := rfl
@[simp] theorem setQ_f (i s x) : (S.setQ i s x).f = S.f := rfl
@[simp] theorem setQ_R (i s x) : (S.setQ i s x).R = S.R := rfl
@[simp] theorem setQ_tl (i s x) : (S.setQ i s x).tl = S.tl := rfl
@[simp] theorem setQ_tg (i s x) : (S.setQ i s x).tg = S.tg := rfl
@[simp] theorem setQ_turn (i s x) : (S.setQ i s x).turn = S.turn := rfl

@[simp] theorem setF_f (i v i' : Nat) : (S.setF i v).f i' = if i' = i then v else S.f i' := rfl
@[simp] theorem setF_q (i v) : (S.setF i v).q = S.q := rfl
@[simp] theorem setF_R (i v) : (S.setF i v).R = S.R := rfl
@[simp] theorem setF_tl (i v) : (S.setF i v).tl = S.tl := rfl
@[simp] theorem setF_tg (i v) : (S.setF i v).tg = S.tg := rfl
@[simp] theorem setF_turn (i v) : (S.setF i v).turn = S.turn := rfl

@[simp] theorem setR_R (s : Side) (r : Option Nat) (s' : Side) :
    (S.setR s r).R s' = if s' = s then r else S.R s' := rfl
@[simp] theorem setR_q (s r) : (S.setR s r).q = S.q := rfl
@[simp] theorem setR_f (s r) : (S.setR s r).f = S.f := rfl
@[simp] theorem setR_tl (s r) : (S.setR s r).tl = S.tl := rfl
@[simp] theorem setR_tg (s r) : (S.setR s r).tg = S.tg := rfl
@[simp] theorem setR_turn (s r) : (S.setR s r).turn = S.turn := rfl

@[simp] theorem setTl_tl (s : Side) (v : Nat) (s' : Side) :
    (S.setTl s v).tl s' = if s' = s then v else S.tl s' := rfl
@[simp] theorem setTl_q (s v) : (S.setTl s v).q = S.q := rfl
@[simp] theorem setTl_f (s v) : (S.setTl s v).f = S.f := rfl
@[simp] theorem setTl_R (s v) : (S.setTl s v).R = S.R := rfl
@[simp] theorem setTl_tg (s v) : (S.setTl s v).tg = S.tg := rfl
@[simp] theorem setTl_turn (s v) : (S.setTl s v).turn = S.turn := rfl

@[simp] theorem next_turn : S.next.turn = S.turn.opp := rfl
@[simp] theorem next_q : S.next.q = S.q := rfl
@[simp] theorem next_f : S.next.f = S.f := rfl
@[simp] theorem next_R : S.next.R = S.R := rfl
@[simp] theorem next_tl : S.next.tl = S.tl := rfl
@[simp] theorem next_tg : S.next.tg = S.tg := rfl

end State

namespace Spec

variable (sp : Spec)

/-- A launch's exit, sign and length, by whose controller it is and how its pawn stands. -/
def ExitOK (s : Side) (i : Nat) (f : Nat) (x : Exit) (g : Bool) (need : Nat) : Prop :=
  (sp.owner i = s ∧ 1 ≤ f ∧ x = .P ∧ g = true ∧ need = sp.t) ∨
  (sp.owner i ≠ s ∧ f = 0 ∧ x = .F ∧ g = false ∧ need = sp.t) ∨
  (sp.owner i ≠ s ∧ f = 0 ∧ x = .T ∧ g = true ∧ need = sp.t) ∨
  (sp.owner i ≠ s ∧ f = 1 ∧ x = .T ∧ g = true ∧ need = sp.t) ∨
  (sp.owner i ≠ s ∧ f = 1 ∧ x = .T ∧ g = false ∧ need = sp.t + 1) ∨
  (sp.owner i ≠ s ∧ f = 1 ∧ x = .F ∧ g = false ∧ need = sp.t)

/-- A stop on the exit the flip pawn guards: eT while unset, eF once set. -/
def Guarded (s : Side) (i : Nat) (f : Nat) (x : Exit) (g : Bool) : Prop :=
  sp.owner i ≠ s ∧ ((f = 0 ∧ x = .T ∧ g = true) ∨ (f = 1 ∧ x = .F ∧ g = false))

/-- What each move of the side to move does. -/
inductive Mv (S : State) : Kind × State → Prop
  | tick (r : Nat) (h : S.R S.turn = some r) (hr : 0 < r) :
      Mv S (.tick, S.next.setR S.turn (some (r - 1)))
  | altar (h : 0 < S.tl S.turn) (hc : sp.complete S S.turn = true) :
      Mv S (.altar, S.next.setTl S.turn (S.tl S.turn - 1))
  | on (i : Nat) (x : Exit) (g : Bool) (p n : Nat) (j : Option Nat) (hi : i < sp.nc)
      (hq : S.q i S.turn = .route x g p n j) (hp : p + 1 < n) :
      Mv S (.on i, S.next.setQ i S.turn (.route x g (p + 1) n j))
  | arrive (i : Nat) (x : Exit) (g : Bool) (p n : Nat) (j jj : Option Nat) (hi : i < sp.nc)
      (hq : S.q i S.turn = .route x g p n j) (hp : p < n) (hp' : n ≤ p + 1)
      (hl : S.turn = sp.loser → jj = none)
      (hw : S.turn ≠ sp.loser → ∃ j', jj = some j' ∧ j' ∈ sp.termsOf S.turn i g)
      (hne : sp.termsOf S.turn i g ≠ []) :
      Mv S (.arrive i jj, S.next.setQ i S.turn (.route x g n n jj))
  | pxQ (i : Nat) (hi : i < sp.nc) (ho : sp.owner i = S.turn) (he : sp.exposed S i = true) :
      Mv S (.pxQ i, if S.f i = 0 then (S.next.setQ i S.turn.opp .dead).setF i 2
        else S.next.setQ i S.turn.opp .dead)
  | qxE (i : Nat) (hi : i < sp.nc) (he : S.q i S.turn.opp = .onE)
      (hR : S.R S.turn.opp = some (sp.L - 1)) (hq : S.q i S.turn = .home) :
      Mv S (.qxE i,
        if S.R S.turn = none then
          ((((S.next.setQ i S.turn.opp .dead).setR S.turn.opp none).setQ i S.turn .onE).setR S.turn
            (some (sp.L - 1)))
        else (((S.next.setQ i S.turn.opp .dead).setR S.turn.opp none).setQ i S.turn .onE))
  | clock (i : Nat) (hi : i < sp.nc) (hq : S.q i S.turn = .home) (hR : S.R S.turn = none)
      (hc : sp.clockOK i S.turn = true) (he : S.q i S.turn.opp ≠ .onE) :
      Mv S (.clock i, (S.next.setQ i S.turn .onE).setR S.turn (some (sp.L - 1)))
  | launch (i : Nat) (x : Exit) (g : Bool) (need : Nat) (hi : i < sp.nc)
      (hq : S.q i S.turn = .home) (hs : shut S i S.turn = false)
      (hx : sp.ExitOK S.turn i (S.f i) x g need)
      (hw : S.turn = sp.winner → ¬ sp.Guarded S.turn i (S.f i) x g) :
      Mv S (.launch i x g, S.next.setQ i S.turn (.route x g 1 need none))
  | set (i : Nat) (hi : i < sp.nc) (ho : sp.owner i = S.turn) (hp : sp.pushable i = true)
      (hf : S.f i = 0) :
      Mv S (.set i, S.next.setF i 1)
  | back (i : Nat) (x : Exit) (g : Bool) (p n : Nat) (j : Option Nat) (hi : i < sp.nc)
      (hq : S.q i S.turn = .route x g p n j) (hp : p < n) (hl : S.turn = sp.loser) :
      Mv S (.back i, S.next.setQ i S.turn (if p = 1 then .home else .route x g (p - 1) n j))
  | wait (hl : S.turn = sp.loser) (ho : sp.out S = true) : Mv S (.wait, S.next)
  | cross (i : Nat) (x : Exit) (g : Bool) (n : Nat) (hi : i < sp.nc)
      (hq : S.q i S.turn = .route x g n n none) (hl : S.turn = sp.loser) :
      Mv S (.cross i, S.next.setQ i S.turn .across)

/-- Every move `moves` lists is one of `Mv`'s. -/
theorem mem_moves {S : State} {m : Kind × State} (h : m ∈ sp.moves S) : sp.Mv S m := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range] at h
  rcases h with ((h | h) | ⟨i, hi, h⟩) | h
  · split at h
    · next r hR =>
      split at h
      · next hr => simp only [List.mem_singleton] at h; subst h; exact .tick r hR hr
      · simp at h
    · simp at h
  · split at h
    · next hc =>
      simp only [List.mem_singleton] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .altar hc.1 hc.2
    · simp at h
  · rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · split at h
      · next x g p n j hq =>
        split at h
        · next hp =>
          split at h
          · next hp1 => simp only [List.mem_singleton] at h; subst h; exact .on i x g p n j hi hq hp1
          · next hp1 =>
            split at h
            · next hl =>
              split at h
              · simp at h
              · next hemp =>
                simp only [List.mem_singleton] at h; subst h
                exact .arrive i x g p n j none hi hq hp (by omega) (fun _ => rfl)
                  (fun h' => absurd hl h') (by simpa using hemp)
            · next hl =>
              simp only [List.mem_map] at h
              obtain ⟨jj, hjj, rfl⟩ := h
              exact .arrive i x g p n j (some jj) hi hq hp (by omega) (fun h' => absurd h' hl)
                (fun _ => ⟨jj, rfl, hjj⟩) (List.ne_nil_of_mem hjj)
        · simp at h
      · simp at h
    · split at h
      · next hc =>
        simp only [List.mem_singleton] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .pxQ i hi hc.1 hc.2
      · simp at h
    · split at h
      · next hc =>
        simp only [List.mem_singleton] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .qxE i hi hc.1.1 hc.1.2 hc.2
      · simp at h
    · split at h
      · next hc =>
        simp only [List.mem_singleton] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        exact .clock i hi hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
      · simp at h
    · split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨hq, hs⟩ := hc
        split at h
        · next ho =>
          split at h
          · next hf =>
            split at h
            · simp at h
            · simp only [List.mem_singleton] at h; subst h
              exact .launch i .P true sp.t hi hq hs (Or.inl ⟨ho, hf, rfl, rfl, rfl⟩)
                (fun _ hg => hg.1 ho)
          · simp at h
        · next ho =>
          split at h
          · next hf =>
            simp only [List.mem_append] at h
            rcases h with h | h
            · split at h
              · simp at h
              · simp only [List.mem_singleton] at h; subst h
                refine .launch i .F false sp.t hi hq hs (Or.inr (Or.inl ⟨ho, hf, rfl, rfl, rfl⟩)) ?_
                intro _ hg; simp [Guarded] at hg <;> omega
            · split at h
              · simp at h
              · next hsk =>
                simp only [List.mem_singleton] at h; subst h
                refine .launch i .T true sp.t hi hq hs (Or.inr (Or.inr (Or.inl ⟨ho, hf, rfl, rfl, rfl⟩))) ?_
                intro hw; simp [hw] at hsk
          · next hf0 =>
            split at h
            · next hf =>
              simp only [List.mem_append] at h
              rcases h with (h | h) | h
              · split at h
                · simp at h
                · simp only [List.mem_singleton] at h; subst h
                  refine .launch i .T true sp.t hi hq hs
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨ho, hf, rfl, rfl, rfl⟩)))) ?_
                  intro _ hg; simp [Guarded] at hg <;> omega
              · split at h
                · simp at h
                · simp only [List.mem_singleton] at h; subst h
                  refine .launch i .T false (sp.t + 1) hi hq hs
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ho, hf, rfl, rfl, rfl⟩))))) ?_
                  intro _ hg; simp [Guarded] at hg <;> omega
              · split at h
                · simp at h
                · next hsk =>
                  simp only [List.mem_singleton] at h; subst h
                  refine .launch i .F false sp.t hi hq hs
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ho, hf, rfl, rfl, rfl⟩))))) ?_
                  intro hw; simp [hw] at hsk
            · simp at h
      · simp at h
    · split at h
      · next hc =>
        simp only [List.mem_singleton] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .set i hi hc.1.1 hc.1.2 hc.2
      · simp at h
    · split at h
      · next x g p n j hq =>
        split at h
        · next hc =>
          simp only [List.mem_singleton] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact .back i x g p n j hi hq hc.2 hc.1
        · simp at h
      · simp at h
    · split at h
      · next x g p n hq =>
        split at h
        · next hc =>
          simp only [List.mem_singleton] at h; subst h
          obtain ⟨hl, rfl⟩ := hc
          exact .cross i x g p hi hq hl
        · simp at h
      · simp at h
  · split at h
    · next hc =>
      simp only [List.mem_singleton] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .wait hc.1 hc.2
    · simp at h

/-- A move the strategy picks is one of the moves, and has the kind asked for. -/
theorem find_moves {S : State} {p : Kind → Bool} {m : Kind × State}
    (h : (sp.moves S).find? (fun m => p m.1) = some m) : sp.Mv S m ∧ p m.1 = true :=
  ⟨sp.mem_moves (List.mem_of_find?_eq_some h), by
    have := List.find?_some h
    simpa using this⟩

/-- If some move has the kind asked for, the strategy's `pick` finds one. -/
theorem find_moves_isSome {S : State} {p : Kind → Bool} {m : Kind × State}
    (hm : m ∈ sp.moves S) (hp : p m.1 = true) : ((sp.moves S).find? (fun m => p m.1)).isSome := by
  rw [List.find?_isSome]; exact ⟨m, hm, hp⟩

theorem tick_mem {S : State} {r : Nat} (h : S.R S.turn = some r) (hr : 0 < r) :
    (Kind.tick, S.next.setR S.turn (some (r - 1))) ∈ sp.moves S := by
  simp [moves, h, hr]

theorem altar_mem {S : State} (h : 0 < S.tl S.turn) (hc : sp.complete S S.turn = true) :
    (Kind.altar, S.next.setTl S.turn (S.tl S.turn - 1)) ∈ sp.moves S := by
  simp [moves, h, hc]

theorem mv_turn {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) : S'.turn = S.turn.opp := by
  cases hm <;> (try split) <;> simp

/-- A move never takes or restores a queen of the side that makes it. -/
theorem mv_dead_own {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (v : Nat) :
    S'.q v S.turn = .dead ↔ S.q v S.turn = .dead := by
  cases hm with
  | pxQ i hi ho he => split <;> simp
  | qxE i hi he hR hq =>
    split <;> (by_cases hv : v = i <;> simp [hv, hq])
  | on i x g p n j hi hq hp => by_cases hv : v = i <;> simp [hv, hq]
  | arrive i x g p n j jj hi hq => by_cases hv : v = i <;> simp [hv, hq]
  | clock i hi hq => by_cases hv : v = i <;> simp [hv, hq]
  | launch i x g need hi hq => by_cases hv : v = i <;> simp [hv, hq]
  | back i x g p n j hi hq hp => by_cases hv : v = i <;> (try split) <;> simp [hv, hq]
  | cross i x g n hi hq => by_cases hv : v = i <;> simp [hv, hq]
  | _ => simp

/-- The other side's queens are untouched, or taken. -/
theorem mv_q_opp {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (v : Nat) :
    S'.q v S.turn.opp = S.q v S.turn.opp ∨ S'.q v S.turn.opp = .dead := by
  cases hm with
  | pxQ i hi ho he => by_cases hv : v = i <;> split <;> simp [hv]
  | qxE i hi he hR hq => by_cases hv : v = i <;> split <;> simp [hv]
  | on i => left; simp
  | arrive i => left; simp
  | clock i => left; simp
  | launch i => left; simp
  | back i => left; simp
  | tick => left; simp
  | altar => left; simp
  | set => left; simp
  | wait => left; simp
  | cross i => left; simp

/-- Pawns only go forward. -/
theorem mv_f_mono {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (v : Nat) : S.f v ≤ S'.f v := by
  cases hm with
  | pxQ i hi ho he => split <;> (try by_cases hv : v = i) <;> simp_all
  | set i hi ho hp hf => by_cases hv : v = i <;> simp_all
  | qxE i => split <;> simp
  | _ => exact Nat.le_refl _

/-- The side that did not move keeps its altar. -/
theorem mv_tl_opp {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) : S'.tl S.turn.opp = S.tl S.turn.opp := by
  cases hm <;> (try split) <;> simp [Side.opp_ne]

/-- ... and its clock, unless its queen on E is taken. -/
theorem mv_R_opp {S S' : State} {k : Kind} (hm : sp.Mv S (k, S')) (hk : ∀ i, k ≠ .qxE i) :
    S'.R S.turn.opp = S.R S.turn.opp := by
  cases hm with
  | qxE i => exact absurd rfl (hk i)
  | pxQ i => split <;> simp
  | _ => simp [Side.opp_ne]

/-- Routes stay no longer than the detour. -/
theorem mv_routes {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    (h : ∀ i s x g p n j, S.q i s = .route x g p n j → n ≤ sp.t + 1) :
    ∀ i s x g p n j, S'.q i s = .route x g p n j → n ≤ sp.t + 1 := by
  intro i s x g p n j hq
  cases hm with
  | on u x' g' p' n' j' hi hq' hp =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, -, rfl, -⟩ := hq; exact h _ _ _ _ _ _ _ hq'
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | arrive u x' g' p' n' j' jj hi hq' =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, -, rfl, -⟩ := hq; exact h _ _ _ _ _ _ _ hq'
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | back u x' g' p' n' j' hi hq' =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; split at hq
      · cases hq
      · simp at hq; obtain ⟨-, -, -, rfl, -⟩ := hq; exact h _ _ _ _ _ _ _ hq'
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | launch u x' g' need hi hq' hs hx =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq; obtain ⟨-, -, -, rfl, -⟩ := hq
      unfold ExitOK at hx; omega
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq
  | clock u =>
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
  | cross u x' g' n' hi hq' =>
    by_cases hv : i = u ∧ s = S.turn
    · obtain ⟨rfl, rfl⟩ := hv; simp at hq
    · simp [hv] at hq; exact h _ _ _ _ _ _ _ hq

theorem exposed_congr {S S' : State} {i : Nat}
    (hq : S'.q i (sp.owner i).opp = S.q i (sp.owner i).opp) (hf : S'.f i = S.f i) :
    sp.exposed S' i = sp.exposed S i := by
  unfold exposed; rw [hq, hf]

/-- After a move, a queen of the mover's that stands on a guarded exit, where none did before, is
    the one it moved, and the move changed nothing else. -/
theorem exposed_source {S S' : State} {k : Kind} (hm : sp.Mv S (k, S'))
    {i : Nat} (ho : (sp.owner i).opp = S.turn) (he : sp.exposed S' i = true)
    (hno : sp.exposed S i = false) :
    ∃ q, S' = S.next.setQ i S.turn q ∧ S.q i S.turn ≠ .dead ∧ i < sp.nc := by
  have key : ∀ S'' : State, sp.exposed S'' i = true → S''.q i S.turn = S.q i S.turn →
      S''.f i = S.f i → False := fun S'' he' hq hf => by
    rw [sp.exposed_congr (by rw [ho]; exact hq) hf, hno] at he'; cases he'
  have hne : ∀ u, sp.owner u = S.turn → u ≠ i := by
    intro u hu hui; subst hui; rw [hu] at ho; exact Side.opp_ne _ ho
  cases hm with
  | on u x g p n j hi hq hp =>
    by_cases hui : u = i
    · subst hui; exact ⟨_, rfl, by simp [hq], hi⟩
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | arrive u x g p n j jj hi hq =>
    by_cases hui : u = i
    · subst hui; exact ⟨_, rfl, by simp [hq], hi⟩
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | launch u x g need hi hq =>
    by_cases hui : u = i
    · subst hui; exact ⟨_, rfl, by simp [hq], hi⟩
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | back u x g p n j hi hq =>
    by_cases hui : u = i
    · subst hui; exact ⟨_, rfl, by simp [hq], hi⟩
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | clock u hi hq =>
    by_cases hui : u = i
    · subst hui; unfold exposed at he; rw [ho] at he; simp at he
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | qxE u hi he' hR hq =>
    by_cases hui : u = i
    · subst hui
      split at he <;> (unfold exposed at he; rw [ho] at he; simp at he)
    · split at he <;> exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | pxQ u hi hu =>
    have := hne u hu
    split at he <;> exact (key _ he (by simp) (by simp [Ne.symm this])).elim
  | cross u x g n hi hq =>
    by_cases hui : u = i
    · subst hui; unfold exposed at he; rw [ho] at he; simp at he
    · exact (key _ he (by simp [Ne.symm hui]) rfl).elim
  | set u hi hu =>
    have := hne u hu
    exact (key _ he rfl (by simp [Ne.symm this])).elim
  | tick => exact (key _ he rfl rfl).elim
  | altar => exact (key _ he rfl rfl).elim
  | wait => exact (key _ he rfl rfl).elim

theorem sigma_tick1 {S : State} (h : S.R S.turn = some 1) :
    sp.sigma S = (sp.moves S).find? (fun m => m.1 == .tick) := by
  unfold sigma; simp [h]

theorem sigma_altar1 {S : State} (h : S.R S.turn ≠ some 1) (htl : S.tl S.turn = 1)
    (hc : sp.complete S S.turn = true) :
    sp.sigma S = (sp.moves S).find? (fun m => m.1 == .altar) := by
  unfold sigma; simp [h, htl, hc]

theorem sigma_pxq {S : State} {m : Kind × State} (h : S.R S.turn ≠ some 1)
    (hc : ¬ (S.tl S.turn = 1 ∧ sp.complete S S.turn = true))
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = some m) : sp.sigma S = some m := by
  have hc' : (decide (S.tl S.turn = 1) && sp.complete S S.turn) = false := by
    cases h' : sp.complete S S.turn <;> simp_all
  unfold sigma
  simp [h, hc', hp]

theorem sigma_tick {S : State} {r : Nat} (hR : S.R S.turn = some r) (h1 : r ≠ 1) (h0 : 0 < r)
    (hc : ¬ (S.tl S.turn = 1 ∧ sp.complete S S.turn = true))
    (hp : (sp.moves S).find? (fun m => isPxQ m.1) = none) :
    sp.sigma S = (sp.moves S).find? (fun m => m.1 == .tick) := by
  have hc' : (decide (S.tl S.turn = 1) && sp.complete S S.turn) = false := by
    cases h' : sp.complete S S.turn <;> simp_all
  unfold sigma
  simp [hR, h1, hc', hp, h0]

/-- The clock's next tick is the move `pick` finds. -/
theorem pick_tick {S : State} {r : Nat} (h : S.R S.turn = some r) (hr : 0 < r) :
    (sp.moves S).find? (fun m => m.1 == .tick) = some (.tick, S.next.setR S.turn (some (r - 1))) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    (sp.find_moves_isSome (p := (· == .tick)) (sp.tick_mem h hr) (by simp))
  rw [hm]
  obtain ⟨hmv, hk⟩ := sp.find_moves (p := (· == .tick)) hm
  obtain ⟨k, S'⟩ := m
  simp only [beq_iff_eq] at hk; subst hk
  cases hmv with
  | tick r' hR' hr' => rw [h] at hR'; cases hR'; rfl

/-- So is the altar's next move. -/
theorem pick_altar {S : State} (h : 0 < S.tl S.turn) (hc : sp.complete S S.turn = true) :
    (sp.moves S).find? (fun m => m.1 == .altar) =
      some (.altar, S.next.setTl S.turn (S.tl S.turn - 1)) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    (sp.find_moves_isSome (p := (· == .altar)) (sp.altar_mem h hc) (by simp))
  rw [hm]
  obtain ⟨hmv, hk⟩ := sp.find_moves (p := (· == .altar)) hm
  obtain ⟨k, S'⟩ := m
  simp only [beq_iff_eq] at hk; subst hk
  cases hmv with
  | altar => rfl

/-- A queen on a guarded exit can be taken. -/
theorem pxQ_mem {S : State} {i : Nat} (hi : i < sp.nc) (ho : sp.owner i = S.turn)
    (he : sp.exposed S i = true) :
    (Kind.pxQ i, if S.f i = 0 then (S.next.setQ i S.turn.opp .dead).setF i 2
      else S.next.setQ i S.turn.opp .dead) ∈ sp.moves S := by
  simp only [moves, List.mem_append, List.mem_flatMap, ctrls, List.mem_range]
  refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
  simp [ho, he]

end Spec

end LatticeChess.Race

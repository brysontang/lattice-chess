/-
  Lattice Chess N×N — The race game: a clock that nothing can take wins
  =====================================================================
  The last phase of item 9's argument (docs/PSPACE-PLAN.md): the winner's clock runs where
  nothing can take it, and the loser needs more moves than it has left (`ClockInv`). Then the
  winner's strategy (`Spec.sigma`) mates, whatever the loser does (`clock_wins`): it ticks, and
  takes each queen the loser stops on a guarded exit, which costs the loser more than the tick.

  `WinsIn n S`: the winner, to move at `S`, mates within `n` of its moves playing `sigma`.
-/
import LatticeChess.RaceLeast

namespace LatticeChess.Race

/-- Side `s`'s queens still on the board among controllers `0 … k - 1`. -/
def aliveN (S : State) (s : Side) : Nat → Nat
  | 0 => 0
  | k + 1 => aliveN S s k + (if S.q k s = .dead then 0 else 1)

theorem aliveN_congr {S S' : State} {s : Side} :
    ∀ k, (∀ v, v < k → (S'.q v s = .dead ↔ S.q v s = .dead)) → aliveN S' s k = aliveN S s k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [aliveN, aliveN_congr k (fun v hv => h v (by omega))]
    by_cases hk : S.q k s = .dead
    · simp [hk, (h k (by omega)).2 hk]
    · have : S'.q k s ≠ .dead := fun h' => hk ((h k (by omega)).1 h')
      simp [hk, this]

theorem aliveN_kill {S S' : State} {s : Side} {i : Nat}
    (h : ∀ v, v ≠ i → (S'.q v s = .dead ↔ S.q v s = .dead)) (hi' : S'.q i s = .dead)
    (hi : S.q i s ≠ .dead) : ∀ k, i < k → aliveN S' s k + 1 = aliveN S s k
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, hk => by
    simp only [aliveN]
    by_cases hki : k = i
    · subst hki
      have hc : aliveN S' s k = aliveN S s k :=
        aliveN_congr k (fun v hv => h v (by omega))
      simp [hi', hi, hc]
    · have ih := aliveN_kill h hi' hi k (by omega)
      by_cases hk : S.q k s = .dead
      · simp [hk, (h k hki).2 hk]; omega
      · have : S'.q k s ≠ .dead := fun h' => hk ((h k hki).1 h')
        simp [hk, this]; omega


namespace Spec

variable (sp : Spec)

/-- The winner, to move at `S`, mates within `n` of its moves playing `sigma`, whatever the loser
    does: the strategy has a move, and it mates, or no reply mates and after each the winner still
    mates within `n - 1`. A loser left without a move has lost. -/
def WinsIn : Nat → State → Prop
  | 0, _ => False
  | n + 1, S => ∃ m, sp.sigma S = some m ∧
      (mated m.2 = true ∨ ∀ m' ∈ sp.moves m.2, mated m'.2 = false ∧ WinsIn n m'.2)

theorem loser_opp : sp.loser.opp = sp.winner := by simp [loser]

theorem side_cases (s : Side) : s = sp.winner ∨ s = sp.loser := by
  unfold loser; cases s <;> cases sp.winner <;> simp [Side.opp]

/-- The clock phase, at the loser's turn: the winner's clock runs, `r` moves from mate, where
    nothing can take it, and the loser needs more. Besides: no queen of the loser's stands on a
    guarded exit (the winner takes each at once), no route is longer than the detour, and no queen
    of the winner's left by eT before its pawn was set. -/
structure ClockInv (S : State) (r : Nat) : Prop where
  turn : S.turn = sp.loser
  hR : S.R sp.winner = some r
  pos : 0 < r
  le : r + 1 ≤ sp.L
  safe : r + 1 = sp.L → ∀ i, S.q i sp.winner = .onE → S.q i sp.loser ≠ .home
  needs : sp.NeedsGE S sp.loser (fun _ => false) (r + 1)
  tlY : 0 < S.tl sp.loser
  noExp : ∀ i, sp.owner i = sp.winner → sp.exposed S i = false
  routes : ∀ i s x g p n j, S.q i s = .route x g p n j → n ≤ sp.t + 1
  xT : ∀ i x g p n j, S.q i sp.winner = .route x g p n j → x = .T → 1 ≤ S.f i

/-- After the winner takes the queen of controller `i`, the clock phase goes on, with one queen
    fewer. -/
theorem clockInv_capture {S S2 : State} {r i : Nat} (hI : sp.ClockInv S r) (hi : i < sp.nc)
    (hqi : S.q i sp.loser ≠ .dead) (hturn : S2.turn = sp.loser)
    (hqX : ∀ v, S2.q v sp.winner = S.q v sp.winner)
    (hqY : ∀ v, v ≠ i → S2.q v sp.loser = S.q v sp.loser) (hqYi : S2.q i sp.loser = .dead)
    (hf : ∀ v, v ≠ i → S2.f v = S.f v) (hfi : S.f i ≤ S2.f i)
    (hR : ∀ s, S2.R s = S.R s) (htl : ∀ s, S2.tl s = S.tl s) :
    sp.ClockInv S2 r ∧ aliveN S2 sp.loser sp.nc + 1 = aliveN S sp.loser sp.nc := by
  have hXY : sp.winner ≠ sp.loser := by simp [loser]
  refine ⟨⟨hturn, by rw [hR]; exact hI.hR, hI.pos, hI.le, ?_, ?_, by rw [htl]; exact hI.tlY, ?_, ?_, ?_⟩, ?_⟩
  · intro hL v hv
    rw [hqX] at hv
    by_cases hvi : v = i
    · subst hvi; rw [hqYi]; simp
    · rw [hqY v hvi]; exact hI.safe hL v hv
  · exact sp.needs_kill i hqY hqYi hf (htl _) (hR _) hI.needs
  · intro v hv
    by_cases hvi : v = i
    · subst hvi
      unfold exposed
      rw [hv]
      have : S2.q v sp.winner.opp = .dead := hqYi
      rw [this]
    · rw [sp.exposed_congr (S := S) (by rw [hv]; exact hqY v hvi) (hf v hvi)]
      exact hI.noExp v hv
  · intro v s x g p n j hq
    by_cases hs : s = sp.winner
    · subst hs; rw [hqX] at hq; exact hI.routes _ _ _ _ _ _ _ hq
    · have hs' : s = sp.loser := (sp.side_cases s).resolve_left hs
      subst hs'
      by_cases hvi : v = i
      · subst hvi; rw [hqYi] at hq; cases hq
      · rw [hqY v hvi] at hq; exact hI.routes _ _ _ _ _ _ _ hq
  · intro v x g p n j hq hx
    rw [hqX] at hq
    have := hI.xT v x g p n j hq hx
    by_cases hvi : v = i
    · subst hvi; omega
    · rw [hf v hvi]; exact this
  · exact aliveN_kill (fun v hv => by rw [hqY v hv]) hqYi hqi _ hi

/-- After a move of the loser's, a queen of its on a guarded exit can only be the one it moved;
    if the winner cannot take one, none stands there. -/
theorem noExp_after {S S1 : State} {k : Kind} (hm : sp.Mv S (k, S1)) (hT : S.turn = sp.loser)
    (hno : ∀ i, sp.owner i = sp.winner → sp.exposed S i = false)
    (hp : (sp.moves S1).find? (fun m => isPxQ m.1) = none) :
    ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false := by
  intro i hi
  cases he : sp.exposed S1 i
  · rfl
  · exfalso
    have ho' : (sp.owner i).opp = S.turn := by rw [hi, hT]; rfl
    obtain ⟨q, -, -, hin⟩ := sp.exposed_source hm ho' he (hno i hi)
    have hturn1 : S1.turn = sp.winner := by rw [sp.mv_turn hm, hT, loser_opp]
    have hmem := sp.pxQ_mem hin (by rw [hi, hturn1]) he
    have := sp.find_moves_isSome (p := isPxQ) hmem rfl
    rw [hp] at this; cases this

/-- So the loser's move stopped no queen on a guarded exit. -/
theorem noStop_after {S S1 : State} {k : Kind} (hm : sp.Mv S (k, S1)) (hT : S.turn = sp.loser)
    (hno1 : ∀ i, sp.owner i = sp.winner → sp.exposed S1 i = false) :
    ∀ i x g, k = .launch i x g → ¬ sp.Guarded S.turn i (S.f i) x g := by
  intro i x g hk hg
  subst hk
  cases hm with
  | launch _ _ _ need hi hq hs hx hw =>
    have hoi : sp.owner i = sp.winner := by
      have := hg.1; rw [hT] at this
      exact (sp.side_cases _).resolve_right this
    have := hno1 i hoi
    unfold exposed at this
    rw [hoi] at this
    have hq1 : (S.next.setQ i S.turn (.route x g 1 need none)).q i sp.winner.opp =
        .route x g 1 need none := by simp [hT, loser]
    rw [hq1] at this
    unfold Guarded at hg
    rcases hg.2 with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩ <;> simp_all

/-- **A clock that nothing can take wins.** In the clock phase, whatever the loser does, it does not
    mate, and the winner's strategy mates within `r` moves, plus one for each queen of the loser's
    still on the board (each it stops on a guarded exit costs the winner a move to take). -/
theorem clock_wins (hnd : ∀ j, ((sp.termAt sp.loser j).map Prod.fst).Nodup) (ht : 2 ≤ sp.t) :
    ∀ n (S : State) (r : Nat), sp.ClockInv S r → r + aliveN S sp.loser sp.nc ≤ n →
      ∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2 := by
  intro n
  induction n with
  | zero => intro S r hI hn; have := hI.pos; omega
  | succ n ih =>
    intro S r hI hn m hm
    obtain ⟨k, S1⟩ := m
    have hmv := sp.mem_moves hm
    have hT := hI.turn
    have hpos := hI.pos
    have hle := hI.le
    have hTo : S.turn.opp = sp.winner := by rw [hT, loser_opp]
    -- the loser cannot take the winner's clock queen
    have hk : ∀ i, k ≠ .qxE i := by
      rintro i rfl
      cases hmv with
      | qxE _ hi he hR hq =>
        rw [hTo] at he hR
        rw [hI.hR] at hR
        simp only [Option.some.injEq] at hR
        have := hI.safe (by have := hI.pos; omega) i he
        rw [hT] at hq; exact this hq
    have hR1 : S1.R sp.winner = some r := by rw [← hTo, sp.mv_R_opp hmv hk, hTo]; exact hI.hR
    have hturn1 : S1.turn = sp.winner := by rw [sp.mv_turn hmv, hTo]
    have hneeds2 : sp.NeedsGE S S.turn (fun _ => false) 2 := by
      rw [hT]; exact NeedsGE.mono sp hI.needs (by have := hI.pos; omega)
    obtain ⟨hnm, htl1⟩ :=
      sp.mv_not_mated hmv (by rw [hT]; exact hnd) hneeds2 (by rw [hT]; exact hI.tlY)
    rw [hT] at htl1
    refine ⟨hnm, ?_⟩
    have hroutes1 := sp.mv_routes hmv hI.routes
    have hxT1 : ∀ i x g p n j, S1.q i sp.winner = .route x g p n j → x = .T → 1 ≤ S1.f i := by
      intro i x g p n j hq hx
      rcases sp.mv_q_opp hmv i with h | h
      · rw [hTo] at h; rw [h] at hq
        exact Nat.le_trans (hI.xT i x g p n j hq hx) (sp.mv_f_mono hmv i)
      · rw [hTo] at h; rw [h] at hq; cases hq
    have hR1' : S1.R S1.turn = some r := by rw [hturn1]; exact hR1
    simp only [WinsIn]
    by_cases hr1 : r = 1
    · subst hr1
      refine ⟨_, by rw [sp.sigma_tick1 hR1', sp.pick_tick hR1' (by omega)], Or.inl ?_⟩
      simp [mated]
    · have hR1n : S1.R S1.turn ≠ some 1 := by rw [hR1']; simpa using hr1
      by_cases hc : S1.tl S1.turn = 1 ∧ sp.complete S1 S1.turn = true
      · refine ⟨_, by rw [sp.sigma_altar1 hR1n hc.1 hc.2, sp.pick_altar (by omega) hc.2], Or.inl ?_⟩
        simp [mated, hc.1]
      · cases hp : (sp.moves S1).find? (fun m => isPxQ m.1) with
        | some m2 =>
          refine ⟨m2, sp.sigma_pxq hR1n hc hp, Or.inr ?_⟩
          obtain ⟨hmv2, hk2⟩ := sp.find_moves (p := isPxQ) hp
          obtain ⟨k2, S2⟩ := m2
          cases hmv2 with
          | pxQ i hi ho he =>
            dsimp only
            have ho' : (sp.owner i).opp = S.turn := by rw [ho, hturn1, hT]; rfl
            obtain ⟨q, hS1, hqi, hi'⟩ := sp.exposed_source hmv ho' he (hI.noExp i (by rw [ho, hturn1]))
            have hT1o : S1.turn.opp = sp.loser := by rw [hturn1]; rfl
            obtain ⟨hI2, hal⟩ := sp.clockInv_capture (S := S) (S2 := if S1.f i = 0 then
                (S1.next.setQ i S1.turn.opp .dead).setF i 2 else S1.next.setQ i S1.turn.opp .dead)
              hI hi (by rw [← hT]; exact hqi)
              (by split <;> simp [hturn1, loser])
              (fun v => by split <;> simp [hS1, hT, loser])
              (fun v hv => by split <;> simp [hS1, hT, hv])
              (by split <;> simp [hT1o])
              (fun v hv => by split <;> simp [hS1, hv])
              (by split <;> rename_i h <;> simp [hS1] at h ⊢ <;> omega)
              (fun s => by split <;> simp [hS1])
              (fun s => by split <;> simp [hS1])
            exact ih _ r hI2 (by omega)
          | _ => simp [isPxQ] at hk2
        | none =>
          refine ⟨_, by rw [sp.sigma_tick hR1' hr1 hI.pos hc hp, sp.pick_tick hR1' hI.pos], Or.inr ?_⟩
          dsimp only
          have hno1 := sp.noExp_after hmv hT hI.noExp hp
          have hneeds1 : sp.NeedsGE S1 S.turn (fun _ => false) r := by
            refine sp.needs_step hmv ht
              (fun i x g p n j hq => hI.routes _ _ _ _ _ _ _ hq)
              (fun i x g p n j hq hx => by rw [hTo] at hq; exact hI.xT i x g p n j hq hx)
              (sp.noStop_after hmv hT hno1) ?_
            rw [hT]; exact hI.needs
          rw [hT] at hneeds1
          have hal : aliveN (S1.next.setR S1.turn (some (r - 1))) sp.loser sp.nc =
              aliveN S sp.loser sp.nc :=
            aliveN_congr _ (fun v _ => by rw [← hT]; simpa using sp.mv_dead_own hmv v)
          refine ih _ (r - 1) ⟨by simp [hturn1]; rfl, by simp [hturn1], by omega, by omega,
            fun h => by omega, ?_, by simpa using htl1, ?_, ?_, ?_⟩ (by omega)
          · have : r - 1 + 1 = r := by omega
            rw [this]
            exact sp.needs_congr (S := S1) (fun _ => rfl) (fun _ => rfl) (by simp) (by simp [hturn1, loser]) hneeds1
          · intro v hv
            exact (sp.exposed_congr (S' := S1.next.setR S1.turn (some (r - 1))) (S := S1) rfl rfl).trans
              (hno1 v hv)
          · intro v s x g p n j hq; exact hroutes1 v s x g p n j hq
          · intro v x g p n j hq hx; exact hxT1 v x g p n j hq hx

end Spec

end LatticeChess.Race

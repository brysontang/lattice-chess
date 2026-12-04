/-
  Lattice Chess N×N — From the Races to the Board
  ===============================================
  `RaceQBF.lean` proves that the QBF's side wins the race game of every QBF (`race_wins`). This
  file carries that win over to a board: to a position under the real rules (`Rules.lean`) that
  realizes the race game (docs/PSPACE-PLAN.md, "A tiny instance", item 11).

  A board realizes the race game (`Spec.Realizes`) when a relation `Rep` between race positions
  and board positions, and a count `D` of the moves the loser may still throw away, have three
  properties: each move of the strategy is a legal move on the board, to a related position or to
  a mate (a mate whenever the race's move mates); the loser, to move, has a legal move; and each
  legal move of the loser's is a race move, to a related position, or a deviation that the winner
  answers at once, by mating or by going back to a position related to the same race position,
  with `D` lower. `D` counts what the loser can throw away on the board but not in the race: a
  queen that leaves its corridor, which the winner takes at once, or a capture on the winner's
  altar, which the winner takes back.

  Main results:
  * `board_wins`, `board_loses`: where the strategy mates within `n` moves in the race, the winner
    forces mate within `n + D` moves on the board (`winsWithin`), whatever the loser plays;
  * `board_wins_qbf`: a QBF's board that realizes both race games of the QBF from its start is
    won by White if and only if the QBF is true: White forces mate if it is true, and has no
    forced win at all if it is false;
  * `board_wins_qbf50`: the same under the fifty-move rule, given room on the clock for the
    race's count plus `D`.

  What is left of step 2 is a board for every QBF that realizes its race games.
-/
import LatticeChess.RaceQBF
import LatticeChess.ForcedWins

namespace LatticeChess.Race

/-- The side to move at `P` is checkmated. -/
def Mate (V : Rules.Variant) (P : Rules.Position) : Prop :=
  V.legalMoves P = [] ∧ V.inCheck P.board P.turn = true

namespace Spec

variable (sp : Spec)

/-! ## The strategy's move hands the turn over

The strategy picks one of the moves (`find?`), or, when it starts an attack, one with the target
recorded; either way the other side is to move after it. -/

/-- A move, if there is one, hands the turn over. -/
def TurnOK (S : State) (o : Option (Kind × State)) : Prop := ∀ m, o = some m → m.2.turn = S.turn.opp

theorem turnOK_find (S : State) (q : Kind × State → Bool) : TurnOK S ((sp.moves S).find? q) :=
  fun m hm => sp.mv_turn (S' := m.2) (k := m.1) (sp.mem_moves (List.mem_of_find?_eq_some hm))

theorem turnOK_some {S : State} {q : Kind × State → Bool} {m0 : Kind × State}
    (h : (sp.moves S).find? q = some m0) : TurnOK S (some m0) :=
  fun m hm => by cases hm; exact sp.turnOK_find S q _ h

theorem turnOK_none (S : State) : TurnOK S none := fun _ h => by cases h

theorem turnOK_of_eq {S : State} {o : Option (Kind × State)} {m0 : Kind × State}
    (ho : TurnOK S o) (h : o = some m0) : TurnOK S (some m0) :=
  fun m hm => by cases hm; exact ho _ h

theorem turnOK_ite {S : State} {c : Prop} [Decidable c] {a b : Option (Kind × State)}
    (ha : TurnOK S a) (hb : TurnOK S b) : TurnOK S (if c then a else b) := by
  split <;> assumption

theorem turnOK_tg {S : State} {a : Option (Kind × State)} (j : Nat) (ha : TurnOK S a) :
    TurnOK S (a.map fun m => (m.1, { m.2 with tg := some j })) := by
  intro m hm
  obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ha m0 hm0

theorem sigma_turnOK (S : State) : TurnOK S (sp.sigma S) := by
  unfold sigma
  simp only []
  repeat' first
    | exact sp.turnOK_find S _
    | exact turnOK_none S
    | exact sp.turnOK_some (by assumption)
    | refine turnOK_of_eq ?_ (by assumption)
    | apply turnOK_ite
    | apply turnOK_tg
    | split

theorem sigma_turn {S : State} {m : Kind × State} (h : sp.sigma S = some m) :
    m.2.turn = S.turn.opp := sp.sigma_turnOK S m h


/-! ## The transfer -/

/-- **A board realizes the race game** when a relation `Rep` between race positions and board
    positions, and a count `D` of the moves the loser may still throw away, have three properties:
    * `win`: each move of the strategy is a legal move on the board, to a position that `Rep`
      relates to the race's, without raising `D`, or one that mates; and it mates when the race's
      move mates;
    * `live`: the loser, to move and not yet mated, has a legal move;
    * `lose`: each legal move of the loser's is a race move, to a position `Rep` relates to the
      race's, without raising `D`; or a deviation, which the winner answers at once by mating or
      by going back to a position `Rep` relates to the same race position, with `D` lower. -/
structure Realizes (V : Rules.Variant) (Rep : State → Rules.Position → Prop)
    (D : Rules.Position → Nat) : Prop where
  win : ∀ S P m, Rep S P → S.turn = sp.winner → sp.sigma S = some m →
    ∃ mv ∈ V.legalMoves P, Mate V (V.play P mv) ∨
      (mated m.2 = false ∧ Rep m.2 (V.play P mv) ∧ D (V.play P mv) ≤ D P)
  live : ∀ S P, Rep S P → S.turn = sp.loser → mated S = false → V.legalMoves P ≠ []
  lose : ∀ S P mv, Rep S P → S.turn = sp.loser → mated S = false → mv ∈ V.legalMoves P →
    (∃ m ∈ sp.moves S, Rep m.2 (V.play P mv) ∧ D (V.play P mv) ≤ D P) ∨
    (0 < D P ∧ ∃ r ∈ V.legalMoves (V.play P mv), Mate V (V.play (V.play P mv) r) ∨
      (Rep S (V.play (V.play P mv) r) ∧ D (V.play (V.play P mv) r) < D P))

variable {sp} {V : Rules.Variant} {Rep : State → Rules.Position → Prop} {D : Rules.Position → Nat}

/-- The loser's side of the transfer, for one `n`, given the winner's side for that `n`: at the
    loser's turn, every legal move leaves the winner a forced win within `n` plus `D`. -/
theorem board_loses_of (R : sp.Realizes V Rep D) {n : Nat}
    (hw : ∀ S P, sp.WinsIn n S → S.turn = sp.winner → Rep S P → V.winsWithin (n + D P) P = true) :
    ∀ d S P, D P ≤ d → S.turn = sp.loser → mated S = false →
      (∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2) → Rep S P →
      V.legalMoves P ≠ [] ∧ ∀ mv ∈ V.legalMoves P, V.winsWithin (n + D P) (V.play P mv) = true := by
  intro d
  induction d with
  | zero =>
    intro S P hd hT hm hall hR
    refine ⟨R.live S P hR hT hm, fun mv hmv => ?_⟩
    rcases R.lose S P mv hR hT hm hmv with ⟨m, hmm, hR', hD⟩ | ⟨hpos, -⟩
    · have hT' : m.2.turn = sp.winner := by
        rw [sp.mv_turn (S' := m.2) (k := m.1) (sp.mem_moves hmm), hT]; exact sp.loser_opp
      exact V.winsWithin_mono _ _ _ (by omega) (hw m.2 _ (hall m hmm).2 hT' hR')
    · omega
  | succ d ih =>
    intro S P hd hT hm hall hR
    refine ⟨R.live S P hR hT hm, fun mv hmv => ?_⟩
    rcases R.lose S P mv hR hT hm hmv with ⟨m, hmm, hR', hD⟩ | ⟨hpos, r, hr, hmate | ⟨hR'', hD''⟩⟩
    · have hT' : m.2.turn = sp.winner := by
        rw [sp.mv_turn (S' := m.2) (k := m.1) (sp.mem_moves hmm), hT]; exact sp.loser_opp
      exact V.winsWithin_mono _ _ _ (by omega) (hw m.2 _ (hall m hmm).2 hT' hR')
    · rw [show n + D P = (n + D P - 1) + 1 by omega]
      exact V.winsWithin_of_mate hr hmate.1 hmate.2
    · obtain ⟨hne, hall'⟩ := ih S _ (by omega) hT hm hall hR''
      rw [show n + D P = (n + D P - 1) + 1 by omega]
      refine V.winsWithin_of_replies hr hne ?_ fun x hx => V.winsWithin_mono _ _ _ (by omega) (hall' x hx)
      intro h0
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hx' := hall' x hx
      rw [show n + D (V.play (V.play P mv) r) = 0 by omega] at hx'
      simp [Rules.Variant.winsWithin] at hx'

/-- **The race's winner wins on the board**: where the strategy mates within `n` moves in the race,
    the winner mates within `n` plus `D` moves on a board that realizes the race. -/
theorem board_wins (R : sp.Realizes V Rep D) :
    ∀ n S P, sp.WinsIn n S → S.turn = sp.winner → Rep S P → V.winsWithin (n + D P) P = true
  | 0, _, _, h, _, _ => h.elim
  | n + 1, S, P, h, hT, hR => by
    obtain ⟨m, hm, hwin⟩ := h
    obtain ⟨mv, hmv, hmate | ⟨hnm, hR', hD⟩⟩ := R.win S P m hR hT hm
    · rw [show n + 1 + D P = (n + D P) + 1 by omega]
      exact V.winsWithin_of_mate hmv hmate.1 hmate.2
    · rcases hwin with hm' | hall
      · rw [hnm] at hm'; cases hm'
      · have hT' : m.2.turn = sp.loser := by rw [sp.sigma_turn hm, hT]; rfl
        obtain ⟨hne, hall'⟩ := board_loses_of R (board_wins R n) (D (V.play P mv)) m.2 _ (Nat.le_refl _)
          hT' hnm hall hR'
        rw [show n + 1 + D P = (n + D P) + 1 by omega]
        refine V.winsWithin_of_replies hmv hne ?_ fun r hr => V.winsWithin_mono _ _ _ (by omega) (hall' r hr)
        intro h0
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
        have hr' := hall' r hr
        rw [show n + D (V.play P mv) = 0 by omega] at hr'
        simp [Rules.Variant.winsWithin] at hr'

/-- **The race's loser loses on the board**: where every move of the loser's leaves the strategy
    a mate within `n` in the race, every legal move on the board leaves the winner a forced mate
    within `n` plus `D`. -/
theorem board_loses (R : sp.Realizes V Rep D) {n : Nat} {S : State} {P : Rules.Position}
    (hT : S.turn = sp.loser) (hm : mated S = false)
    (hall : ∀ m ∈ sp.moves S, mated m.2 = false ∧ sp.WinsIn n m.2) (hR : Rep S P) :
    V.legalMoves P ≠ [] ∧ ∀ mv ∈ V.legalMoves P, V.winsWithin (n + D P) (V.play P mv) = true :=
  board_loses_of R (board_wins R n) _ S P (Nat.le_refl _) hT hm hall hR

end Spec

/-! ## The board of a QBF -/

section Main

variable {n : Nat} {φ : G3.CNF} {t c : Nat}

/-- Nobody has mated at the start. -/
theorem start_mated {sp : Spec} (hc : 1 ≤ sp.c) : Spec.mated sp.start = false := by
  obtain ⟨c', hc'⟩ : ∃ c', sp.c = c' + 1 := ⟨sp.c - 1, by omega⟩
  simp [Spec.mated, Spec.start, hc']

/-- **The board of a QBF is won by the QBF's side**, if it realizes both race games of the QBF
    (with each side as the winner) from its start: White forces mate if the QBF is true, and has
    no forced win at all if it is false. -/
theorem board_wins_qbf (hn : 1 ≤ n) (hwf : G3.WF φ n) (hlen : ∀ cl ∈ φ, 1 ≤ cl.length)
    (hnd : ∀ cl ∈ φ, cl.Nodup) (ht : 2 ≤ t) (hc : 1 ≤ c) {V : Rules.Variant} {P0 : Rules.Position}
    {RepW RepB : State → Rules.Position → Prop} {DW DB : Rules.Position → Nat}
    (RW : (specOf (2 * n) (G3.copyCNF n φ) t c .W).Realizes V RepW DW)
    (h0W : RepW (specOf (2 * n) (G3.copyCNF n φ) t c .W).start P0)
    (RB : (specOf (2 * n) (G3.copyCNF n φ) t c .B).Realizes V RepB DB)
    (h0B : RepB (specOf (2 * n) (G3.copyCNF n φ) t c .B).start P0) :
    (G3.qbf φ n = true → ∃ k, V.winsWithin k P0 = true) ∧
    (G3.qbf φ n = false → ∀ k, V.winsWithin k P0 = false) := by
  obtain ⟨hT, hF⟩ := race_wins hn hwf hlen hnd ht hc
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · obtain ⟨N, hN⟩ := hT h
    exact ⟨_, Spec.board_wins RW N _ P0 hN rfl h0W⟩
  · obtain ⟨N, hN⟩ := hF h
    obtain ⟨-, hall⟩ := Spec.board_loses RB rfl (start_mated hc) hN h0B
    exact V.winsWithin_false_of_loses k _ P0 hall

/-- **The same under the fifty-move rule, with the race's count.** If the clock has room for the
    race's `2·nc + 2L + 1` moves plus `D`, White's forced mate on a true QBF's board stands under
    the rule; and a false QBF's board leaves White no forced win under the rule either. -/
theorem board_wins_qbf50 (hn : 1 ≤ n) (hwf : G3.WF φ n) (hlen : ∀ cl ∈ φ, 1 ≤ cl.length)
    (hnd : ∀ cl ∈ φ, cl.Nodup) (ht : 2 ≤ t) (hc : 1 ≤ c) {V : Rules.Variant} {P0 : Rules.Position}
    {RepW RepB : State → Rules.Position → Prop} {DW DB : Rules.Position → Nat}
    (RW : (specOf (2 * n) (G3.copyCNF n φ) t c .W).Realizes V RepW DW)
    (h0W : RepW (specOf (2 * n) (G3.copyCNF n φ) t c .W).start P0)
    (RB : (specOf (2 * n) (G3.copyCNF n φ) t c .B).Realizes V RepB DB)
    (h0B : RepB (specOf (2 * n) (G3.copyCNF n φ) t c .B).start P0)
    (hroom : P0.halfmove + 2 * (2 * (specOf (2 * n) (G3.copyCNF n φ) t c .W).nc +
      2 * (specOf (2 * n) (G3.copyCNF n φ) t c .W).L + 1 + DW P0) ≤
      2 * Complexity.fiftyMoveLimit V.N) :
    (G3.qbf φ n = true → V.winsWithin50 (2 * (specOf (2 * n) (G3.copyCNF n φ) t c .W).nc +
      2 * (specOf (2 * n) (G3.copyCNF n φ) t c .W).L + 1 + DW P0) P0 = true) ∧
    (G3.qbf φ n = false → ∀ k, V.winsWithin50 k P0 = false) := by
  have H := qok_copy hn hwf hlen hnd
  have hq := G3.qbf_copy (φ := φ) hwf
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · exact V.winsWithin50_of_room _ P0 hroom
      (Spec.board_wins RW _ _ P0 (race_true H ht hc (hq.trans h)) rfl h0W)
  · cases h50 : V.winsWithin50 k P0 with
    | false => rfl
    | true =>
      have := V.winsWithin50_imp k P0 h50
      rw [(board_wins_qbf hn hwf hlen hnd ht hc RW h0W RB h0B).2 h k] at this
      cases this

end Main

end LatticeChess.Race

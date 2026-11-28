/-
  Lattice Chess N×N — Complexity Lemmas (Lean 4, no external dependencies)
  =========================================================================
  Machine-checked pieces of the complexity analysis in docs/COMPLEXITY.md.

  §1  Potential–clock lemma: a run in which every ply either strictly lowers a
      potential Φ (and resets the clock) or keeps Φ and ticks the clock, and in
      which no ply is played once the clock reaches L, has length ≤ (Φ₀ + 1)·L.
  §2  Material model of lattice chess: every irreversible ply (pawn move or
      capture — exactly the plies that reset `halfmoveClock` in
      src/engine/board.js) strictly lowers Φ = Σ_pawns (dist + 2) + #officers.
  §3  Headline bound: with the scaled fifty-move rule, every game on an N×N
      board lasts at most (N²(N+1) + 1) · 2 · (7N + 50) plies — polynomial in N,
      which is the key fact behind "lattice chess is in PSPACE".
  §4  Repetition-freeness of rank-decreasing plays, the key fact behind
      "the threefold-repetition draw does not change the game value", used for
      EXPTIME membership of the variant without the fifty-move rule.

  What is *not* formalized: the encoding of positions, Turing-machine resource
  bounds, and the hardness reductions. Those are argued on paper in
  docs/COMPLEXITY.md.
-/

namespace LatticeChess.Complexity

/-! ## §1. Abstract potential–clock lemma -/

/-- A run of `n` plies from state `s`, for a game over states `σ` with a potential `phi`,
    a reversible-move clock `clock`, and draw threshold `L`. A ply is only played while
    `clock s < L`; it is either *irreversible* (potential strictly drops, clock resets to 0)
    or *reversible* (potential unchanged, clock ticks by one). -/
inductive Run {σ : Type} (phi clock : σ → Nat) (L : Nat) (step : σ → σ → Prop) :
    σ → Nat → Prop
  | nil (s : σ) : Run phi clock L step s 0
  | cons {s t : σ} {n : Nat} :
      clock s < L → step s t →
      ((phi t < phi s ∧ clock t = 0) ∨ (phi t = phi s ∧ clock t = clock s + 1)) →
      Run phi clock L step t n → Run phi clock L step s (n + 1)

/-- **Potential–clock lemma.** Starting with clock `c ≤ L` and potential `p`,
    any run has `n + c ≤ (p + 1) · L`. -/
theorem run_length_bound {σ : Type} {phi clock : σ → Nat} {L : Nat} {step : σ → σ → Prop}
    {s : σ} {n : Nat} (h : Run phi clock L step s n) :
    clock s ≤ L → n + clock s ≤ (phi s + 1) * L := by
  induction h with
  | nil s =>
    intro hc
    have : L ≤ (phi s + 1) * L := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _
    omega
  | @cons s t n hlt _ hkind _ ih =>
    intro _
    rcases hkind with ⟨hphi, hclk⟩ | ⟨hphi, hclk⟩
    · have ih' := ih (by omega)
      rw [hclk] at ih'
      have hmono : (phi t + 1) * L ≤ phi s * L := Nat.mul_le_mul_right _ hphi
      have hexp : (phi s + 1) * L = phi s * L + L := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · have ih' := ih (by omega)
      rw [hclk, hphi] at ih'
      omega

/-- Corollary with a fresh clock: every run from `s` has at most `(phi s + 1) · L` plies. -/
theorem run_length_le {σ : Type} {phi clock : σ → Nat} {L : Nat} {step : σ → σ → Prop}
    {s : σ} {n : Nat} (h : Run phi clock L step s n) (hc : clock s = 0) :
    n ≤ (phi s + 1) * L := by
  have := run_length_bound h (by omega)
  omega

/-! ## §2. Material model of lattice chess -/

/-- Material-level view of a lattice-chess position: `pawns` lists, for every pawn on the
    board (either colour), its remaining distance to its promotion rank; `officers` counts
    every non-pawn man (kings included). -/
structure Material where
  pawns : List Nat
  officers : Nat

/-- Sum of `d + 2` over a list of pawn distances. -/
def pawnWeight : List Nat → Nat
  | [] => 0
  | d :: ds => (d + 2) + pawnWeight ds

theorem pawnWeight_append (a b : List Nat) :
    pawnWeight (a ++ b) = pawnWeight a + pawnWeight b := by
  induction a with
  | nil => simp [pawnWeight]
  | cons d ds ih => simp [pawnWeight, ih]; omega

/-- The potential Φ = Σ_pawns (dist + 2) + #officers. -/
def Material.phi (m : Material) : Nat := pawnWeight m.pawns + m.officers

/-- The primitive material events of an irreversible ply. Every lattice-chess pawn move or
    capture is a nonempty sequence of these (mover effect, then victim removal):
    * a pawn advances (any push length, diagonal capture step, or en passant step);
    * a pawn promotes into an officer;
    * a captured officer leaves the board;
    * a captured pawn leaves the board (ordinary capture or en passant). -/
inductive Event : Material → Material → Prop
  | advance (a b : List Nat) (d d' o : Nat) :
      d' < d → Event ⟨a ++ d :: b, o⟩ ⟨a ++ d' :: b, o⟩
  | promote (a b : List Nat) (d o : Nat) :
      Event ⟨a ++ d :: b, o⟩ ⟨a ++ b, o + 1⟩
  | captureOfficer (ps : List Nat) (o : Nat) :
      Event ⟨ps, o + 1⟩ ⟨ps, o⟩
  | capturePawn (a b : List Nat) (d o : Nat) :
      Event ⟨a ++ d :: b, o⟩ ⟨a ++ b, o⟩

/-- An irreversible ply: a nonempty sequence of primitive events. -/
inductive Irreversible : Material → Material → Prop
  | single {m m' : Material} : Event m m' → Irreversible m m'
  | seq {m m' m'' : Material} : Event m m' → Irreversible m' m'' → Irreversible m m''

theorem event_phi_lt {m m' : Material} (h : Event m m') : m'.phi < m.phi := by
  cases h <;> simp [Material.phi, pawnWeight_append, pawnWeight] <;> omega

/-- **Every pawn move or capture strictly lowers Φ.** -/
theorem irreversible_phi_lt {m m' : Material} (h : Irreversible m m') : m'.phi < m.phi := by
  induction h with
  | single e => exact event_phi_lt e
  | seq e _ ih => exact Nat.lt_trans ih (event_phi_lt e)

/-- A position on an N×N board: at most N² men, every pawn within N − 1 of promotion. -/
def Material.OnBoard (N : Nat) (m : Material) : Prop :=
  m.pawns.length + m.officers ≤ N * N ∧ ∀ d ∈ m.pawns, d + 1 ≤ N

theorem pawnWeight_le (N : Nat) :
    ∀ ps : List Nat, (∀ d ∈ ps, d + 1 ≤ N) → pawnWeight ps ≤ ps.length * (N + 1)
  | [], _ => by simp [pawnWeight]
  | d :: ds, h => by
    have hd := h d (List.mem_cons_self ..)
    have ih := pawnWeight_le N ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [pawnWeight, List.length_cons, Nat.succ_mul]
    omega

/-- **Φ is at most N²(N + 1)** on an N×N board. -/
theorem phi_le_of_onBoard {N : Nat} {m : Material} (h : m.OnBoard N) :
    m.phi ≤ N * N * (N + 1) := by
  obtain ⟨hcount, hdist⟩ := h
  have hw := pawnWeight_le N m.pawns hdist
  have hle : m.pawns.length * (N + 1) + m.officers * (N + 1) ≤ N * N * (N + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hcount
  have hoff : m.officers ≤ m.officers * (N + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_left _ _
  unfold Material.phi
  omega

/-! ## §3. Headline bound: polynomial game length under the fifty-move rule -/

/-- The scaled fifty-move limit, `Math.max(50, Math.round(50 * (N / 8)))` in
    src/engine/setup.js. For naturals, `round(25N/4) = ⌊(25N + 2)/4⌋`. -/
def fiftyMoveLimit (N : Nat) : Nat := max 50 ((25 * N + 2) / 4)

/-- Spot-check against the engine: N = 8 → 50 (FIDE), N = 10 → 63 (round(62.5)), N = 16 → 100. -/
theorem fiftyMoveLimit_values :
    fiftyMoveLimit 8 = 50 ∧ fiftyMoveLimit 10 = 63 ∧ fiftyMoveLimit 16 = 100 ∧
    fiftyMoveLimit 24 = 150 ∧ fiftyMoveLimit 5 = 50 := by decide

theorem fiftyMoveLimit_le (N : Nat) : fiftyMoveLimit N ≤ 7 * N + 50 := by
  unfold fiftyMoveLimit
  have : (25 * N + 2) / 4 ≤ 7 * N + 50 := by omega
  omega

/-- Game state seen by the length argument: material plus the half-move clock. -/
structure GameState where
  mat : Material
  clock : Nat

/-- One lattice-chess ply at material level. Pawn moves and captures are irreversible and
    reset the clock; every other ply (piece move, castling) leaves material unchanged and
    ticks the clock — exactly the `halfmoveClock` update in `ChessGame.makeMove`. -/
inductive Ply (N : Nat) : GameState → GameState → Prop
  | irreversible {m m' : Material} {c : Nat} :
      Irreversible m m' → Ply N ⟨m, c⟩ ⟨m', 0⟩
  | reversible {m : Material} {c : Nat} : Ply N ⟨m, c⟩ ⟨m, c + 1⟩

/-- A game of `n` plies under the fifty-move rule: a ply is only played while the
    half-move clock is below `2 · fiftyMoveLimit N`. -/
abbrev Game (N : Nat) : GameState → Nat → Prop :=
  Run (fun g => g.mat.phi) (fun g => g.clock) (2 * fiftyMoveLimit N) (Ply N)

/-- Every `Ply` satisfies the side condition of `Run`: irreversible plies lower Φ and reset
    the clock, reversible plies keep Φ and tick it. -/
theorem ply_kind {N : Nat} {g g' : GameState} (h : Ply N g g') :
    (g'.mat.phi < g.mat.phi ∧ g'.clock = 0) ∨
    (g'.mat.phi = g.mat.phi ∧ g'.clock = g.clock + 1) := by
  cases h with
  | irreversible hirr => exact Or.inl ⟨irreversible_phi_lt hirr, rfl⟩
  | reversible => exact Or.inr ⟨rfl, rfl⟩

/-- **Polynomial game length.** Every lattice-chess game on an N×N board, played from any
    legal position with a fresh half-move clock under the scaled fifty-move rule, lasts at most
    `(N²(N + 1) + 1) · 2 · fiftyMoveLimit N` plies. -/
theorem game_length_le {N n : Nat} {g : GameState} (hg : Game N g n)
    (hboard : g.mat.OnBoard N) (hclock : g.clock = 0) :
    n ≤ (N * N * (N + 1) + 1) * (2 * fiftyMoveLimit N) := by
  have h1 := run_length_le hg hclock
  have h2 := phi_le_of_onBoard hboard
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ h2))

/-- The same bound in closed form: at most `(N²(N + 1) + 1) · (14N + 100)` plies — O(N⁴). -/
theorem game_length_poly {N n : Nat} {g : GameState} (hg : Game N g n)
    (hboard : g.mat.OnBoard N) (hclock : g.clock = 0) :
    n ≤ (N * N * (N + 1) + 1) * (14 * N + 100) := by
  have h := game_length_le hg hboard hclock
  have hL : 2 * fiftyMoveLimit N ≤ 14 * N + 100 := by
    have := fiftyMoveLimit_le N; omega
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hL)

/-- At N = 8 the bound is 57 700 plies. -/
theorem game_length_8 {n : Nat} {g : GameState} (hg : Game 8 g n)
    (hboard : g.mat.OnBoard 8) (hclock : g.clock = 0) : n ≤ 57700 := by
  have := game_length_le hg hboard hclock
  have h50 : fiftyMoveLimit 8 = 50 := by decide
  rw [h50] at this
  exact this

/-! ## §4. Rank-decreasing plays never repeat a position -/

/-- A sequence of positions whose rank strictly decreases at every ply. -/
inductive StrictDecr {α : Type} (r : α → Nat) : List α → Prop
  | nil : StrictDecr r []
  | single (x : α) : StrictDecr r [x]
  | cons {x y : α} {l : List α} : r y < r x → StrictDecr r (y :: l) → StrictDecr r (x :: y :: l)

theorem StrictDecr.tail {α : Type} {r : α → Nat} {x : α} {l : List α}
    (h : StrictDecr r (x :: l)) : StrictDecr r l := by
  cases h with
  | single => exact StrictDecr.nil
  | cons _ h' => exact h'

theorem StrictDecr.lt_head {α : Type} {r : α → Nat} :
    ∀ {x : α} {l : List α}, StrictDecr r (x :: l) → ∀ z ∈ l, r z < r x
  | _, [], _, z, hz => by cases hz
  | _, _ :: _, StrictDecr.cons hxy hrest, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxy
    · exact Nat.lt_trans (StrictDecr.lt_head hrest z hz') hxy

/-- **No repetitions.** If a play strictly decreases some rank function at every ply —
    as every play does that follows a retrograde-analysis (attractor) winning strategy —
    then no position occurs twice, so a threefold-repetition rule can never interrupt it. -/
theorem StrictDecr.nodup {α : Type} {r : α → Nat} :
    ∀ {l : List α}, StrictDecr r l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨?_, StrictDecr.nodup h.tail⟩
    intro hx
    exact Nat.lt_irrefl _ (StrictDecr.lt_head h x hx)

/-- …and such a play lasts at most `r x₀` plies after its first position. -/
theorem StrictDecr.length_le {α : Type} {r : α → Nat} :
    ∀ {x : α} {l : List α}, StrictDecr r (x :: l) → l.length ≤ r x
  | _, [], _ => Nat.zero_le _
  | _, _ :: _, StrictDecr.cons hxy hrest => by
    have := StrictDecr.length_le hrest
    simp only [List.length_cons]
    omega

end LatticeChess.Complexity

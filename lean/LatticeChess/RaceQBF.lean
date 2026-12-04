/-
  Lattice Chess N×N — The race game of a QBF is won by the QBF's side
  ====================================================================
  The end of item 9's argument (docs/PSPACE-PLAN.md): in the race game of a QBF (`specOf`,
  RaceSpec.lean) the QBF's side wins with its strategy, mating within twice `L` moves plus twice
  the controllers (`race_true`, `race_false`), and so for every QBF once `copyCNF` has given each
  clause one literal of Black's at most (`race_wins`).

  * **The spec meets the race's hypotheses** (`specOf_hyp`, `specOf_hypP`) for a QBF of a round or
    more whose clauses name distinct literals, one or more, one of Black's at most (`QOK`).
  * **The G₃ game on the pawns is G3.lean's set-only game on `encodeN`** (`holdsAt_W`,
    `holdsAt_B`, `pushes_W`, `pushes_B`), so the QBF's side wins it from the start
    (`g3_start_true`, `g3_start_false`).
  * **`Reach`**: at the loser's turn the pawns are a canonical state of G3.lean's game (`ReachW`:
    `G3.Half`, or White has ended; `ReachB`: `G3.Cons`), which each round keeps, by G3.lean's
    lemmas that every other push loses on the spot (`reachW_step`, `reachB_step`).
  * **`StartOK`** where the loser's push makes a term of the winner's hold (`startOK_W`,
    `startOK_B`). A target names two controllers positively at most. If both are the loser's
    (`[c_i, d_i]`, `[a_i, b_i]`), no term of the loser's that names the second queen's controller
    holds, as it would have held before the push or with the first's (`startOK_pair`). A clause
    term that names Black's `y` is the first term of Black's to hold only once White has ended
    after all rounds, and then each term of White's has a false literal of Black's
    (`startOK_cover`). Any other target names one controller positively (`startOK_one`).
  * **The end**: `push_wins` (RacePush.lean) from the push phase, which the start is when Black
    wins, and which White's first push reaches when White wins (`winner_push`).
-/
import LatticeChess.RaceSpec

namespace LatticeChess.Race

open LatticeChess.G3 (QLit CNF DNF va vb vc vd clauseTermN wFixed bFixed encodeN)

/-- What the race needs of the QBF: a round or more, literals of those rounds, and clauses of
    distinct literals, one or more, one of Black's at most (`copyCNF` gives any QBF that form,
    `qok_copy`). -/
structure QOK (n : Nat) (φ : CNF) : Prop where
  n1 : 1 ≤ n
  wf : G3.WF φ n
  len : ∀ cl ∈ φ, 1 ≤ cl.length
  nd : ∀ cl ∈ φ, cl.Nodup
  oneY : ∀ cl ∈ φ, (cl.filter (·.isY)).length ≤ 1

theorem bLoseJS_cases {n : Nat} {tm : List (Nat × Bool)} (h : tm ∈ bLoseJS n) :
    (∃ i, i < n ∧ tm = [(vc i, true), (vd i, true)]) ∨
    (∃ i, i + 1 < n ∧ (tm = [(vc (i + 1), true), (vc i, false), (vd i, false)] ∨
      tm = [(vd (i + 1), true), (vc i, false), (vd i, false)] ∨
      tm = [(va (i + 1), true), (vc i, false), (vd i, false)] ∨
      tm = [(vb (i + 1), true), (vc i, false), (vd i, false)])) ∨
    tm = [(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)] := by
  simp only [bLoseJS, bRound, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨i, hi, h | h⟩ | h
  · exact Or.inl ⟨i, hi, h⟩
  · split at h
    · next hi1 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inl ⟨i, hi1, h⟩)
    · simp at h
  · exact Or.inr (Or.inr h)

theorem wLoseJS_cases {n : Nat} {φ : CNF} {tm : List (Nat × Bool)} (h : tm ∈ wLoseJS n φ) :
    (∃ i, i < n ∧ (tm = [(va i, true), (vb i, true)] ∨
      tm = [(vc i, true), (va i, false), (vb i, false)] ∨
      tm = [(vd i, true), (va i, false), (vb i, false)])) ∨
    (∃ i, i + 1 < n ∧ (tm = [(va (i + 1), true), (va i, false), (vb i, false)] ∨
      tm = [(vb (i + 1), true), (va i, false), (vb i, false)])) ∨
    tm = [(4 * n, true), (va (n - 1), false), (vb (n - 1), false)] ∨
    (∃ cl ∈ φ, tm = clauseTermN n cl) := by
  simp only [wLoseJS, wRound, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at h
  rcases h with (⟨i, hi, h | h⟩ | h) | ⟨cl, hcl, h⟩
  · exact Or.inl ⟨i, hi, h⟩
  · split at h
    · next hi1 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inl ⟨i, hi1, h⟩)
    · simp at h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨cl, hcl, h.symm⟩))

/-! ### The falsifiers -/

theorem falsifierN_fst_lt {n : Nat} {l : QLit} (h : l.idx < n) : (QLit.falsifierN l).1 < 4 * n := by
  unfold QLit.falsifierN va vb vc vd
  split <;> split <;> simp <;> omega

theorem falsifierN_fst_inj : Function.Injective fun l : QLit => (QLit.falsifierN l).1 := by
  intro l l' h
  obtain ⟨y, i, p⟩ := l
  obtain ⟨y', i', p'⟩ := l'
  simp only [QLit.falsifierN, va, vb, vc, vd] at h
  cases y <;> cases y' <;> cases p <;> cases p' <;> simp at h <;>
    first | omega | (obtain rfl : i = i' := by omega); rfl

theorem falsifierN_neg {l : QLit} (h : (QLit.falsifierN l).2 = false) :
    (QLit.falsifierN l).1 % 4 < 2 := by
  obtain ⟨y, i, p⟩ := l
  cases y <;> cases p <;> simp [QLit.falsifierN, va, vb, vc, vd] at h ⊢ <;> omega

theorem falsifierN_pos {l : QLit} (h : (QLit.falsifierN l).2 = true) :
    2 ≤ (QLit.falsifierN l).1 % 4 ∧ l.isY = true := by
  obtain ⟨y, i, p⟩ := l
  cases y <;> cases p <;> simp [QLit.falsifierN, va, vb, vc, vd] at h ⊢ <;> omega

/-! ### Each term's literals -/

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab he => hab (hf a b he)) h

theorem le_maxLen {φ : CNF} {cl : List QLit} (h : cl ∈ φ) : cl.length ≤ maxLen φ := by
  induction φ with
  | nil => cases h
  | cons cl' φ ih =>
    simp only [maxLen]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem ownerOf_W {n k v : Nat} (h : v ≤ 4 * n) (h2 : v = 4 * n ∨ v % 4 < 2) : ownerOf n k v = .W := by
  unfold ownerOf; simp [h, h2]

theorem ownerOf_B {n k v : Nat} (h : v < 4 * n) (h2 : 2 ≤ v % 4) : ownerOf n k v = .B := by
  unfold ownerOf
  simp only [show v ≤ 4 * n by omega, show ¬(v = 4 * n ∨ v % 4 < 2) by omega, ↓reduceIte]

theorem ownerOf_KB {n k v : Nat} (h : 4 * n < v) (h2 : v ≤ 4 * n + (k - 2)) : ownerOf n k v = .B := by
  unfold ownerOf
  simp only [show ¬v ≤ 4 * n by omega, h2, ↓reduceIte]

theorem ownerOf_KW {n k v : Nat} (h : 4 * n + (k - 2) < v) : ownerOf n k v = .W := by
  unfold ownerOf; split
  · omega
  · split
    · omega
    · rfl

section Terms

variable {n : Nat} {φ : CNF}

/-- The facts about a term that the race needs: its variables are distinct, none past the end
    marker, its negative literals are the other side's, one literal is positive, and it has two to
    `k` literals. -/
structure TermOK (n k : Nat) (neg : Nat → Prop) (tm : List (Nat × Bool)) : Prop where
  le : ∀ l ∈ tm, l.1 ≤ 4 * n
  neg : ∀ v, (v, false) ∈ tm → neg v
  pos : ∃ v, (v, true) ∈ tm
  nd : (tm.map Prod.fst).Nodup
  len2 : 2 ≤ tm.length
  lenk : tm.length ≤ k

theorem bLoseJS_ok (h1 : 1 ≤ n) {k : Nat} (hk : 3 ≤ k) {tm : List (Nat × Bool)}
    (h : tm ∈ bLoseJS n) :
    TermOK n k (fun v => v < 4 * n ∧ 2 ≤ v % 4) tm := by
  rcases bLoseJS_cases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl⟩ | rfl <;>
    refine ⟨?_, ?_, ⟨_, List.mem_cons_self ..⟩, ?_, ?_, ?_⟩ <;>
    simp [va, vb, vc, vd] <;> omega

theorem wLoseJS_ok (H : QOK n φ) {tm : List (Nat × Bool)} (h : tm ∈ wLoseJS n φ) :
    TermOK n (kOf φ) (fun v => v < 4 * n ∧ v % 4 < 2) tm := by
  have h1 := H.n1
  have hk : 3 ≤ kOf φ := Nat.le_max_left _ _
  rcases wLoseJS_cases h with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ | rfl | ⟨cl, hcl, rfl⟩
  all_goals try (refine ⟨?_, ?_, ⟨_, List.mem_cons_self ..⟩, ?_, ?_, ?_⟩ <;>
    simp [va, vb, vc, vd] <;> omega)
  -- a clause term
  have hwf : ∀ l ∈ cl, l.idx < n := fun l hl => H.wf cl hcl l hl
  have hlen := H.len cl hcl
  have hmax : cl.length ≤ maxLen φ := le_maxLen hcl
  refine ⟨?_, ?_, ⟨_, List.mem_cons_self ..⟩, ?_, ?_, ?_⟩
  · intro l hl
    simp only [clauseTermN, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨q, hq, rfl⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (falsifierN_fst_lt (hwf q hq))
  · intro v hv
    simp only [clauseTermN, List.mem_cons, List.mem_map, Prod.mk.injEq] at hv
    rcases hv with ⟨-, h⟩ | ⟨q, hq, he⟩
    · cases h
    · have := falsifierN_neg (l := q) (by rw [he])
      have := falsifierN_fst_lt (hwf q hq)
      rw [he] at *; exact ⟨by assumption, by assumption⟩
  · simp only [clauseTermN, List.map_cons, List.map_map]
    refine List.nodup_cons.mpr ⟨fun hz => ?_, nodup_map_inj (fun a b h => falsifierN_fst_inj h) (H.nd cl hcl)⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hz
    have := falsifierN_fst_lt (hwf q hq)
    simp only [Function.comp] at he
    omega
  · simp [clauseTermN]; omega
  · simp only [clauseTermN, List.length_cons, List.length_map, kOf]; omega

end Terms

/-! ### The spec's terms -/

theorem getD_cases {β : Type} (L : List (List β)) (j : Nat) : L.getD j [] = [] ∨ L.getD j [] ∈ L := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[j]? with
  | none => simp
  | some x => exact Or.inr (by simpa using List.mem_of_getElem? h)

theorem getD_mem {β : Type} {L : List (List β)} {j : Nat} (h : j < L.length) : L.getD j [] ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem pad_mem {k base : Nat} {tm : List (Nat × Bool)} {l : Nat × Bool} (h : l ∈ pad k base tm) :
    l ∈ tm ∨ ∃ m, m < k - tm.length ∧ l = (base + m, false) := by
  simp only [pad, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨m, hm, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, rfl⟩

theorem pad_length {k base : Nat} {tm : List (Nat × Bool)} (h : tm.length ≤ k) :
    (pad k base tm).length = k := by
  simp [pad]; omega

theorem pad_nd {k base n : Nat} {tm : List (Nat × Bool)} (hnd : (tm.map Prod.fst).Nodup)
    (hle : ∀ l ∈ tm, l.1 ≤ 4 * n) (hb : 4 * n < base) : ((pad k base tm).map Prod.fst).Nodup := by
  simp only [pad, List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨hnd, nodup_map_inj (fun a b h => by simp at h; omega) List.nodup_range, ?_⟩
  intro a ha b hb' hab
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hb'
  have := hle l hl
  simp only [Function.comp] at hab
  omega

section SpecOf

variable {n : Nat} {φ : CNF} {t c : Nat} {w : Side}

theorem specOf_terms_W : (specOf n φ t c w).terms .W = (bLoseJS n).map (pad (kOf φ) (4 * n + 1)) := rfl
theorem specOf_terms_B :
    (specOf n φ t c w).terms .B = (wLoseJS n φ).map (pad (kOf φ) (4 * n + 1 + (kOf φ - 2))) := rfl

theorem kOf_ge : 3 ≤ kOf φ := Nat.le_max_left _ _

/-- Every term of either side, with its constants: what `TermOK` says, the constants past the
    variables and the other side's. -/
theorem specOf_term (H : QOK n φ) (s : Side) {tm : List (Nat × Bool)}
    (h : tm ∈ (specOf n φ t c w).terms s) :
    ∃ tm0, TermOK n (kOf φ) (fun v => (specOf n φ t c w).owner v ≠ s) tm0 ∧
      tm = pad (kOf φ) (if s = .W then 4 * n + 1 else 4 * n + 1 + (kOf φ - 2)) tm0 ∧
      ∀ m, m < kOf φ - tm0.length →
        (specOf n φ t c w).owner ((if s = .W then 4 * n + 1 else 4 * n + 1 + (kOf φ - 2)) + m) ≠ s ∧
        (specOf n φ t c w).pushable ((if s = .W then 4 * n + 1 else 4 * n + 1 + (kOf φ - 2)) + m) = false ∧
        (if s = .W then 4 * n + 1 else 4 * n + 1 + (kOf φ - 2)) + m < (specOf n φ t c w).nc := by
  have hk := kOf_ge (φ := φ)
  cases s with
  | W =>
    rw [specOf_terms_W, List.mem_map] at h
    obtain ⟨tm0, h0, rfl⟩ := h
    have ok := bLoseJS_ok H.n1 hk h0
    refine ⟨tm0, ⟨ok.le, fun v hv => ?_, ok.pos, ok.nd, ok.len2, ok.lenk⟩, by simp, fun m hm => ?_⟩
    · obtain ⟨h1, h2⟩ := ok.neg v hv
      simp only [specOf]; rw [ownerOf_B h1 h2]; simp
    · have := ok.len2
      simp only [specOf, ↓reduceIte]
      refine ⟨?_, by simp; omega, by omega⟩
      rw [ownerOf_KB (by omega) (by omega)]; simp
  | B =>
    rw [specOf_terms_B, List.mem_map] at h
    obtain ⟨tm0, h0, rfl⟩ := h
    have ok := wLoseJS_ok H h0
    refine ⟨tm0, ⟨ok.le, fun v hv => ?_, ok.pos, ok.nd, ok.len2, ok.lenk⟩, by simp, fun m hm => ?_⟩
    · obtain ⟨h1, h2⟩ := ok.neg v hv
      simp only [specOf]; rw [ownerOf_W (by omega) (Or.inr h2)]; simp
    · have := ok.len2
      simp only [specOf, reduceCtorEq, ↓reduceIte]
      refine ⟨?_, by simp; omega, by omega⟩
      rw [ownerOf_KW (by omega)]; simp

/-- **The spec of a QBF meets `Hyp`.** -/
theorem specOf_hyp (H : QOK n φ) (ht : 2 ≤ t) : (specOf n φ t c w).Hyp := by
  have hk := kOf_ge (φ := φ)
  have nd : ∀ s j, (((specOf n φ t c w).termAt s j).map Prod.fst).Nodup := by
    intro s j
    rcases getD_cases ((specOf n φ t c w).terms s) j with h | h
    · simp only [Spec.termAt, h, List.map_nil]; exact List.nodup_nil
    · obtain ⟨tm0, ok, he, -⟩ := specOf_term H s h
      simp only [Spec.termAt]; rw [he]
      exact pad_nd ok.nd ok.le (by split <;> omega)
  refine ⟨nd _, nd _, fun s j l hl => ?_, ht, ?_, fun v hv => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · rcases getD_cases ((specOf n φ t c w).terms s) j with h | h
    · simp only [Spec.termAt, h] at hl; cases hl
    · obtain ⟨tm0, ok, he, hm⟩ := specOf_term H s h
      simp only [Spec.termAt] at hl; rw [he] at hl
      rcases pad_mem hl with hl | ⟨m, hm', rfl⟩
      · have := ok.le l hl; simp only [specOf]; omega
      · exact (hm m hm').2.2
  · simp only [Spec.L, specOf]
    have : 3 * 2 ≤ kOf φ * t := Nat.mul_le_mul hk ht
    omega
  · simp only [specOf] at hv ⊢; simp [hv]
  · obtain ⟨tm0, ok, he, -⟩ := specOf_term H (specOf n φ t c w).winner (getD_mem hj)
    simp only [Spec.termAt]; rw [he]
    intro h0
    have := congrArg List.length h0
    rw [pad_length ok.lenk] at this
    simp at this; omega
  · obtain ⟨tm0, ok, he, -⟩ := specOf_term H _ (getD_mem hj)
    simp only [Spec.termAt]; rw [he, pad_length ok.lenk]; rfl

/-- **The spec of a QBF meets `HypP`.** -/
theorem specOf_hypP (H : QOK n φ) (hc : 1 ≤ c) : (specOf n φ t c w).HypP := by
  refine ⟨hc, fun s j hj => ?_, fun j v hv => ?_, fun i hi => ?_⟩
  · obtain ⟨tm0, ok, he, -⟩ := specOf_term H s (getD_mem hj)
    simp only [Spec.termAt]; rw [he, pad_length ok.lenk]; rfl
  · rcases getD_cases ((specOf n φ t c w).terms (specOf n φ t c w).winner) j with h | h
    · simp only [Spec.termAt, h] at hv; cases hv
    · obtain ⟨tm0, ok, he, hm⟩ := specOf_term H _ h
      simp only [Spec.termAt] at hv; rw [he] at hv
      rcases pad_mem hv with hv | ⟨m, hm', he'⟩
      · exact ok.neg v hv
      · rw [Prod.mk.injEq] at he'; rw [he'.1]; exact (hm m hm').1
  · simp only [specOf] at hi ⊢; simp [hi]

end SpecOf

/-! ### The G₃ game on the pawns is `G3.lean`'s set-only game -/

open Spec (upd)

/-- The pawns as `G3.lean`'s assignment: a variable is set once its pawn is pushed. -/
def asg (f : Nat → Nat) : Nat → Bool := fun v => decide (f v ≥ 1)

theorem asg_upd {f : Nat → Nat} {v : Nat} (h : f v = 0) : asg (upd f v) = G3.flip (asg f) v := by
  funext x
  unfold asg upd G3.flip
  by_cases hx : x = v
  · subst hx; simp [h]
  · simp [hx]

theorem any_congr_mem {α : Type} {L1 L2 : List α} (hm : ∀ x, x ∈ L1 ↔ x ∈ L2) (p q : α → Bool)
    (hpq : ∀ x ∈ L1, p x = q x) : L1.any p = L2.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, (hm x).mp hx, (hpq x hx) ▸ h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, (hm x).mpr hx, (hpq x ((hm x).mpr hx)).symm ▸ h⟩

theorem pad_all {k base : Nat} {tm : List (Nat × Bool)} (P : Nat × Bool → Bool)
    (hP : ∀ m, m < k - tm.length → P (base + m, false) = true) : (pad k base tm).all P = tm.all P := by
  simp only [pad, List.all_append, Bool.and_eq_left_iff_imp]
  intro _
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp]
  exact hP

section Bridge

variable {n : Nat} {φ : CNF} {t c : Nat} {w : Side}

/-- The term's literals hold at the pawns as at `G3.lean`'s assignment. -/
theorem lit_eq (f : Nat → Nat) (l : Nat × Bool) :
    (match l with | (v, g) => g == decide (f v ≥ 1)) = (asg f l.1 == l.2) := by
  obtain ⟨v, g⟩ := l
  cases g <;> simp [asg]

theorem holdsAt_W (H : QOK n φ) {f : Nat → Nat} (hf : ∀ v, 4 * n < v → f v = 0) :
    (specOf n φ t c w).holdsAt f .W = G3.holds (encodeN n φ).bLose (asg f) := by
  have hk := kOf_ge (φ := φ)
  unfold Spec.holdsAt G3.holds
  rw [specOf_terms_W, List.any_map]
  refine any_congr_mem (fun x => mem_bLoseJS) _ _ (fun tm h => ?_)
  have ok := bLoseJS_ok H.n1 hk h
  simp only [Function.comp]
  rw [pad_all _ (fun m hm => by rw [hf _ (by omega)]; rfl)]
  exact List.all_congr rfl (fun l => lit_eq f l)

theorem holdsAt_B (H : QOK n φ) {f : Nat → Nat} (hf : ∀ v, 4 * n < v → f v = 0) :
    (specOf n φ t c w).holdsAt f .B = G3.holds (encodeN n φ).wLose (asg f) := by
  unfold Spec.holdsAt G3.holds
  rw [specOf_terms_B, List.any_map]
  refine any_congr_mem (fun x => mem_wLoseJS) _ _ (fun tm h => ?_)
  have ok := wLoseJS_ok H h
  simp only [Function.comp]
  rw [pad_all _ (fun m hm => by rw [hf _ (by omega)]; rfl)]
  exact List.all_congr rfl (fun l => lit_eq f l)

theorem pushes_W {f : Nat → Nat} {v : Nat} :
    v ∈ (specOf n φ t c w).pushes f .W ↔ v ∈ (encodeN n φ).wVars ∧ f v = 0 := by
  rw [Spec.mem_pushes]
  simp only [specOf, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ho, hp, hf⟩
    refine ⟨?_, hf⟩
    unfold ownerOf at ho
    simp only [hp, ↓reduceIte] at ho
    by_cases hz : v = 4 * n
    · subst hz; exact G3.z_mem_wVars (φ := φ)
    · have : v % 4 < 2 := by
        split at ho
        · next h => omega
        · cases ho
      have hv : v = (if v % 4 = 0 then va (v / 4) else vb (v / 4)) := by
        split <;> simp [va, vb] <;> omega
      rw [hv, show (if v % 4 = 0 then va (v / 4) else vb (v / 4)) =
        (if decide (v % 4 = 0) then va (v / 4) else vb (v / 4)) by simp]
      exact G3.x_mem_wVars (n := n) (φ := φ) (by omega) _
  · rintro ⟨hv, hf⟩
    rcases G3.mem_wVars (φ := φ) hv with ⟨i, hi, rfl | rfl⟩ | rfl
    · refine ⟨by simp [va] <;> omega, ownerOf_W (by simp [va] <;> omega) (Or.inr (by simp [va] <;> omega)),
        by simp [va] <;> omega, hf⟩
    · refine ⟨by simp [vb] <;> omega, ownerOf_W (by simp [vb] <;> omega) (Or.inr (by simp [vb] <;> omega)),
        by simp [vb] <;> omega, hf⟩
    · exact ⟨by omega, ownerOf_W (Nat.le_refl _) (Or.inl rfl), Nat.le_refl _, hf⟩

theorem pushes_B {f : Nat → Nat} {v : Nat} :
    v ∈ (specOf n φ t c w).pushes f .B ↔ v ∈ (encodeN n φ).bVars ∧ f v = 0 := by
  rw [Spec.mem_pushes]
  simp only [specOf, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ho, hp, hf⟩
    refine ⟨?_, hf⟩
    unfold ownerOf at ho
    simp only [hp, ↓reduceIte] at ho
    have h2 : v ≠ 4 * n ∧ 2 ≤ v % 4 := by
      split at ho
      · cases ho
      · next h => omega
    simp only [encodeN, G3.encode, List.mem_flatMap, List.mem_range]
    refine ⟨v / 4, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, vc, vd]
    omega
  · rintro ⟨hv, hf⟩
    obtain ⟨i, hi, rfl | rfl⟩ := G3.mem_bVars (φ := φ) hv
    · exact ⟨by simp [vc] <;> omega, ownerOf_B (by simp [vc] <;> omega) (by simp [vc] <;> omega),
        by simp [vc] <;> omega, hf⟩
    · exact ⟨by simp [vd] <;> omega, ownerOf_B (by simp [vd] <;> omega) (by simp [vd] <;> omega),
        by simp [vd] <;> omega, hf⟩

theorem pushes_le {f : Nat → Nat} {s : Side} {v : Nat} (h : v ∈ (specOf n φ t c w).pushes f s) :
    v ≤ 4 * n := by
  have := ((Spec.mem_pushes _).mp h).2.2.1
  simpa [specOf] using this

theorem upd_cst {f : Nat → Nat} {v : Nat} (hf : ∀ x, 4 * n < x → f x = 0) (hv : v ≤ 4 * n) :
    ∀ x, 4 * n < x → upd f v x = 0 := by
  intro x hx; unfold upd; simp only [show x ≠ v by omega, ↓reduceIte]; exact hf x hx

/-- **White winning `G3.lean`'s set-only game wins the race's G₃ game.** -/
theorem g3wins_of_wWinsS (H : QOK n φ) : ∀ k (f : Nat → Nat), (∀ v, 4 * n < v → f v = 0) →
    G3.wWinsS (encodeN n φ) k (asg f) = true → (specOf n φ t c w).g3wins k f .W = true
  | 0, _, _, h => by simp [G3.wWinsS] at h
  | k + 1, f, hf, h => by
    simp only [G3.wWinsS, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨v, hv, ⟨hav, hwl⟩, hall⟩ := h
    have hfv : f v = 0 := by simpa [asg] using hav
    have hvp : v ∈ (specOf n φ t c w).pushes f .W := pushes_W.mpr ⟨hv, hfv⟩
    have hf1 := upd_cst hf (pushes_le hvp)
    rw [Spec.g3wins.eq_2]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨v, hvp, ?_, fun u hu => ?_⟩
    · show (specOf n φ t c w).holdsAt (upd f v) .B = false
      rw [holdsAt_B H hf1, asg_upd hfv]; exact hwl
    · obtain ⟨hub, hfu⟩ := pushes_B.mp hu
      have hf2 := upd_cst hf1 (pushes_le hu)
      have hfu' : G3.flip (asg f) v u = false := by rw [← asg_upd hfv]; simp [asg, hfu]
      rcases hall u hub with (h1 | h1) | h1
      · rw [hfu'] at h1; cases h1
      · left; rw [holdsAt_W H hf2, asg_upd hfu, asg_upd hfv]; exact h1
      · right
        exact g3wins_of_wWinsS H k _ hf2 (by rw [asg_upd hfu, asg_upd hfv]; exact h1)

/-- **White losing `G3.lean`'s set-only game**: every push of White's leaves W-LOSE holding or
    Black winning the race's G₃ game. -/
theorem g3_of_wLosesS (H : QOK n φ) : ∀ k (f : Nat → Nat), (∀ v, 4 * n < v → f v = 0) →
    G3.wLosesS (encodeN n φ) k (asg f) = true → ∀ v ∈ (specOf n φ t c w).pushes f .W,
      (specOf n φ t c w).holdsAt (upd f v) .B = true ∨ (specOf n φ t c w).g3wins k (upd f v) .B = true
  | 0, f, hf, h, v, hv => by
    obtain ⟨hvw, hfv⟩ := pushes_W.mp hv
    simp only [G3.wLosesS, List.all_eq_true, Bool.or_eq_true] at h
    left
    rw [holdsAt_B H (upd_cst hf (pushes_le hv)), asg_upd hfv]
    rcases h v hvw with h | h
    · simp [asg, hfv] at h
    · exact h
  | k + 1, f, hf, h, v, hv => by
    obtain ⟨hvw, hfv⟩ := pushes_W.mp hv
    have hf1 := upd_cst hf (pushes_le hv)
    simp only [G3.wLosesS, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rcases h v hvw with (h | h) | ⟨u, hub, ⟨hfu, hbl⟩, hlose⟩
    · simp [asg, hfv] at h
    · left; rw [holdsAt_B H hf1, asg_upd hfv]; exact h
    · right
      have hfu' : upd f v u = 0 := by
        have : asg (upd f v) u = false := by rw [asg_upd hfv]; exact hfu
        simpa [asg] using this
      have hup : u ∈ (specOf n φ t c w).pushes (upd f v) .B := pushes_B.mpr ⟨hub, hfu'⟩
      have hf2 := upd_cst hf1 (pushes_le hup)
      rw [Spec.g3wins.eq_2]
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.all_eq_true, Bool.or_eq_true]
      refine ⟨u, hup, ?_, fun x hx => ?_⟩
      · show (specOf n φ t c w).holdsAt (upd (upd f v) u) .W = false
        rw [holdsAt_W H hf2, asg_upd hfu', asg_upd hfv]; exact hbl
      · exact g3_of_wLosesS H k _ hf2 (by rw [asg_upd hfu', asg_upd hfv]; exact hlose) x hx

theorem g3wins_mono (sp : Spec) {k m : Nat} (h : k ≤ m) {f : Nat → Nat} {s : Side}
    (hw : sp.g3wins k f s = true) : sp.g3wins m f s = true := by
  induction h with
  | refl => exact hw
  | step _ ih => exact sp.g3wins_succ _ f s ih

theorem asg_zero : asg (fun _ => 0) = fun _ => false := by funext v; simp [asg]

/-- **A true QBF: White wins the race's G₃ game from the start.** -/
theorem g3_start_true (H : QOK n φ) (h : G3.qbf φ n = true) :
    (specOf n φ t c w).g3wins (specOf n φ t c w).nc (fun _ => 0) .W = true := by
  have := G3.encodeNS_correct H.n1 H.wf
  rw [h, ← asg_zero] at this
  refine g3wins_mono _ ?_ (g3wins_of_wWinsS H (n + 1) _ (fun _ _ => rfl) this)
  simp only [specOf]; omega

/-- **A false QBF: each first push of White's leaves W-LOSE holding or Black winning.** -/
theorem g3_start_false (H : QOK n φ) (h : G3.qbf φ n = false) :
    ∀ v ∈ (specOf n φ t c w).pushes (fun _ => 0) .W,
      (specOf n φ t c w).holdsAt (upd (fun _ => 0) v) .B = true ∨
      (specOf n φ t c w).g3wins (specOf n φ t c w).nc (upd (fun _ => 0) v) .B = true := by
  intro v hv
  have := G3.encodeNS_loses H.n1 H.wf h
  rw [← asg_zero] at this
  exact (g3_of_wLosesS H n _ (fun _ _ => rfl) this v hv).imp_right
    (g3wins_mono _ (by simp only [specOf]; omega))

end Bridge

/-! ### `StartOK` from the shape of the target -/

namespace Spec

variable (sp : Spec)

theorem termHolds_upd {f : Nat → Nat} {u : Nat} {s : Side} {j : Nat}
    (h : ∀ g, (u, g) ∉ sp.termAt s j) : sp.termHolds (upd f u) s j = sp.termHolds f s j := by
  have key : ∀ l ∈ sp.termAt s j, upd f u l.1 = f l.1 := by
    intro l hl
    have : l.1 ≠ u := fun he => h l.2 (by rw [← he]; exact hl)
    simp [upd, this]
  apply Bool.eq_iff_iff.mpr
  simp only [termHolds, List.all_eq_true]
  constructor
  · intro hh l hl; rw [← key l hl]; exact hh l hl
  · intro hh l hl; rw [key l hl]; exact hh l hl

theorem holdsAt_of_termHolds {f : Nat → Nat} {s : Side} {j : Nat}
    (hj : j < (sp.terms s).length) (h : sp.termHolds f s j = true) : sp.holdsAt f s = true :=
  sp.holdsAt_iff.mpr ⟨j, hj, h⟩

/-- A term of the loser's that holds after its push `u`, without naming `u`, held before. -/
theorem danger_not {f : Nat → Nat} {u x : Nat} (hnoY : sp.holdsAt f sp.loser = false)
    (hone : ∀ jY, jY < (sp.terms sp.loser).length → (x, true) ∈ sp.termAt sp.loser jY →
      ∀ g, (u, g) ∉ sp.termAt sp.loser jY) : ¬ sp.Danger (upd f u) x := by
  rintro ⟨jY, hjY, hx, hh⟩
  rw [sp.termHolds_upd (hone jY hjY hx)] at hh
  have := sp.holdsAt_of_termHolds hjY hh
  rw [hnoY] at this; cases this

/-- Two values at most. -/
theorem uniq_of_two {p v0 : Nat} {P Q : Nat → Prop} (hP : ∀ x, P x → x = p ∨ Q x)
    (hQ : ∀ x y, Q x → Q y → x = y) (hv0 : P v0) :
    ∀ w w', P w → P w' → w ≠ v0 → w' ≠ v0 → w' = w := by
  intro w w' hw hw' h1 h2
  rcases hP w hw with h | h <;> rcases hP w' hw' with h' | h' <;> rcases hP v0 hv0 with h0 | h0
  all_goals first
    | omega
    | (have := hQ _ _ h h'; omega)
    | (have := hQ _ _ h h0; omega)
    | (have := hQ _ _ h' h0; omega)

/-- **`StartOK` when the target names one controller positively.** -/
theorem startOK_one {f : Nat → Nat} {j v0 : Nat}
    (h : ∀ w, (w, true) ∈ sp.termAt sp.winner j → w = v0) : sp.StartOK f j v0 :=
  fun w hw hwv _ _ => absurd (h w hw) hwv

/-- **`StartOK` when each term of the loser's has a false literal of the winner's**, and the
    target names two controllers positively at most. -/
theorem startOK_cover {f : Nat → Nat} {j v0 : Nat}
    (huniq : ∀ w w', (w, true) ∈ sp.termAt sp.winner j → (w', true) ∈ sp.termAt sp.winner j →
      w ≠ v0 → w' ≠ v0 → w' = w)
    (hcover : ∀ jY, jY < (sp.terms sp.loser).length → ∃ v g, (v, g) ∈ sp.termAt sp.loser jY ∧
      sp.owner v ≠ sp.loser ∧ (g == decide (f v ≥ 1)) = false) : sp.StartOK f j v0 :=
  fun w hw hwv _ _ => ⟨fun w' hw' hw'v _ => huniq w w' hw hw' hwv hw'v, Or.inr hcover⟩

/-- **`StartOK` for a target that names two pushable controllers of the loser's positively and
    nothing pushable negatively**, when the loser names its own controllers only positively, one
    a term at most: a term of the loser's that the second queen's controller made hold would have
    held before the loser's push `u`, or else the first queen's would. -/
theorem startOK_pair {f : Nat → Nat} {u j v0 : Nat} (hnoY : sp.holdsAt f sp.loser = false)
    (hu : u ∈ sp.pushes f sp.loser) (hv0 : (v0, true) ∈ sp.termAt sp.winner j)
    (huniq : ∀ w w', (w, true) ∈ sp.termAt sp.winner j → (w', true) ∈ sp.termAt sp.winner j →
      w ≠ v0 → w' ≠ v0 → w' = w)
    (hown : ∀ x, (x, true) ∈ sp.termAt sp.winner j → sp.owner x = sp.loser ∧ sp.pushable x = true)
    (hneg : ∀ v, (v, false) ∈ sp.termAt sp.winner j → sp.pushable v = false)
    (hlneg : ∀ jY v, (v, false) ∈ sp.termAt sp.loser jY → sp.owner v ≠ sp.loser)
    (hlone : ∀ jY a ga b gb, (a, ga) ∈ sp.termAt sp.loser jY → (b, gb) ∈ sp.termAt sp.loser jY →
      sp.owner a = sp.loser → sp.owner b = sp.loser → sp.pushable a = true → sp.pushable b = true →
      a = b) :
    sp.StartOK (upd f u) j v0 := by
  obtain ⟨-, huo, hup, -⟩ := sp.mem_pushes.mp hu
  have hone : ∀ x, (x, true) ∈ sp.termAt sp.winner j → x ≠ u → ∀ jY, jY < (sp.terms sp.loser).length →
      (x, true) ∈ sp.termAt sp.loser jY → ∀ g, (u, g) ∉ sp.termAt sp.loser jY := by
    intro x hx hxu jY _ hxY g hug
    obtain ⟨hxo, hxp⟩ := hown x hx
    exact hxu (hlone jY x true u g hxY hug hxo huo hxp hup)
  intro w hw hwv _ hD
  refine ⟨fun w' hw' hw'v _ => huniq w w' hw hw' hwv hw'v,
    Or.inl ⟨fun v hv _ hp => ?_, fun jY g hjY hg => ?_⟩⟩
  · rw [hneg v hv] at hp; cases hp
  · have hgt : g = true := by
      cases g
      · exact absurd (hown w hw).1 (hlneg jY w hg)
      · rfl
    subst hgt
    cases hh : sp.termHolds (upd f u) sp.loser jY
    · rfl
    · exfalso
      have hDw : sp.Danger (upd f u) w := ⟨jY, hjY, hg, hh⟩
      by_cases hwu : w = u
      · subst hwu
        exact sp.danger_not hnoY (hone v0 hv0 (Ne.symm hwv)) (hD hDw)
      · exact sp.danger_not hnoY (hone w hw hwu) hDw

end Spec

/-! ### The rounds of the G₃ game on the pawns (`Reach`) -/

section Reach

variable {n : Nat} {φ : CNF} {t c : Nat}

/-- The pawns at Black's turn when White wins: Black to choose in round `j < n`, White having
    chosen (`G3.Half`), or White has ended after all `n` rounds; no constant pushed. -/
def ReachW (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ v, 4 * n < v → f v = 0) ∧
  ((∃ j xs ys, j < n ∧ G3.Half n j xs ys (asg f)) ∨
   (∃ xs ys α, G3.Cons n n xs ys α ∧ asg f = G3.flip α (4 * n)))

/-- The pawns at White's turn when Black wins: White to choose in round `j ≤ n` (`G3.Cons`); no
    constant pushed. -/
def ReachB (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ v, 4 * n < v → f v = 0) ∧ ∃ j xs ys, j ≤ n ∧ G3.Cons n j xs ys (asg f)

theorem goodPush_no {sp : Spec} {f : Nat → Nat} {s : Side} {v : Nat}
    (h : sp.goodPush f s v = true) : sp.holdsAt (upd f v) s.opp = false := by
  unfold Spec.goodPush at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h.1

/-- **Each round of the G₃ game keeps `ReachW`**: Black's push that makes no term of White's hold
    chooses `y_j`, and White's good push chooses `x_{j+1}`, or ends. -/
theorem reachW_step (H : QOK n φ) {f : Nat → Nat} {u v : Nat} (hR : ReachW n f)
    (hu : u ∈ (specOf n φ t c .W).pushes f .B)
    (hX : (specOf n φ t c .W).holdsAt (upd f u) .W = false)
    (hv : v ∈ (specOf n φ t c .W).pushes (upd f u) .W)
    (hgood : (specOf n φ t c .W).goodPush (upd f u) .W v = true) : ReachW n (upd (upd f u) v) := by
  obtain ⟨hcst, hR⟩ := hR
  obtain ⟨hub, hfu⟩ := pushes_B.mp hu
  obtain ⟨hvw, hfv⟩ := pushes_W.mp hv
  have hf1 := upd_cst hcst (pushes_le hu)
  have hf2 := upd_cst hf1 (pushes_le hv)
  refine ⟨hf2, ?_⟩
  have hY := goodPush_no hgood
  rw [show Side.W.opp = Side.B from rfl, holdsAt_B H hf2, asg_upd hfv, asg_upd hfu,
    G3.holds_wLoseN H.wf] at hY
  rw [holdsAt_W H hf1, asg_upd hfu] at hX
  rw [asg_upd hfv, asg_upd hfu]
  rcases hR with ⟨j, xs, ys, hj, hh⟩ | ⟨xs, ys, α, hc, hα⟩
  · -- Black's choice of `y_j`
    have hcons : ∃ ys', G3.Cons n (j + 1) xs ys' (G3.flip (asg f) u) := by
      by_cases h1 : u = vc j
      · subst h1; exact ⟨G3.upd ys j true, by simpa using G3.cons_of_half hj hh true⟩
      · by_cases h2 : u = vd j
        · subst h2; exact ⟨G3.upd ys j false, by simpa using G3.cons_of_half hj hh false⟩
        · have := G3.b_mid_loses (φ := φ) hj hh hub h1 h2
          change G3.holds (encodeN n φ).bLose _ = true at this
          rw [hX] at this; cases this
    obtain ⟨ys', hc⟩ := hcons
    -- White's choice of `x_{j+1}`, or its end
    by_cases hj1 : j + 1 < n
    · left
      by_cases h1 : v = va (j + 1)
      · subst h1
        exact ⟨j + 1, G3.upd xs (j + 1) true, ys', hj1, by simpa using G3.half_of_cons hj1 hc true⟩
      · by_cases h2 : v = vb (j + 1)
        · subst h2
          exact ⟨j + 1, G3.upd xs (j + 1) false, ys', hj1,
            by simpa using G3.half_of_cons hj1 hc false⟩
        · have := G3.w_mid_loses (φ := φ) H.n1 hj1 hc hvw h1 h2
          rw [hY] at this; cases this
    · right
      have hjn : j + 1 = n := by omega
      rw [hjn] at hc
      by_cases hz : v = 4 * n
      · subst hz; exact ⟨xs, ys', _, hc, rfl⟩
      · have := G3.w_end_loses (φ := φ) hc hvw hz
        rw [hY] at this; cases this
  · -- White has ended: each push of Black's makes a term of White's hold
    exfalso
    rw [hα] at hX
    have := G3.b_end_loses (φ := φ) H.n1 hc hub
    change G3.holds (encodeN n φ).bLose _ = true at this
    rw [hX] at this; cases this

/-- **Each round of the G₃ game keeps `ReachB`**: White's push that makes no term of Black's hold
    chooses `x_j` (after all rounds it ends, and each push of Black's then loses), and Black's good
    push chooses `y_j`. -/
theorem reachB_step (H : QOK n φ) {f : Nat → Nat} {u v : Nat} (hR : ReachB n f)
    (hu : u ∈ (specOf n φ t c .B).pushes f .W)
    (hX : (specOf n φ t c .B).holdsAt (upd f u) .B = false)
    (hv : v ∈ (specOf n φ t c .B).pushes (upd f u) .B)
    (hgood : (specOf n φ t c .B).goodPush (upd f u) .B v = true) : ReachB n (upd (upd f u) v) := by
  obtain ⟨hcst, j, xs, ys, hj, hc⟩ := hR
  obtain ⟨huw, hfu⟩ := pushes_W.mp hu
  obtain ⟨hvb, hfv⟩ := pushes_B.mp hv
  have hf1 := upd_cst hcst (pushes_le hu)
  have hf2 := upd_cst hf1 (pushes_le hv)
  refine ⟨hf2, ?_⟩
  have hW := goodPush_no hgood
  rw [show Side.B.opp = Side.W from rfl, holdsAt_W H hf2, asg_upd hfv, asg_upd hfu] at hW
  rw [holdsAt_B H hf1, asg_upd hfu, G3.holds_wLoseN H.wf] at hX
  rw [asg_upd hfv, asg_upd hfu]
  rcases Nat.lt_or_ge j n with hjn | hjn
  · -- White's choice of `x_j`
    have hhalf : ∃ xs', G3.Half n j xs' ys (G3.flip (asg f) u) := by
      by_cases h1 : u = va j
      · subst h1; exact ⟨G3.upd xs j true, by simpa using G3.half_of_cons hjn hc true⟩
      · by_cases h2 : u = vb j
        · subst h2; exact ⟨G3.upd xs j false, by simpa using G3.half_of_cons hjn hc false⟩
        · have := G3.w_mid_loses (φ := φ) H.n1 hjn hc huw h1 h2
          rw [hX] at this; cases this
    obtain ⟨xs', hh⟩ := hhalf
    -- Black's choice of `y_j`
    by_cases h1 : v = vc j
    · subst h1
      exact ⟨j + 1, xs', G3.upd ys j true, hjn, by simpa using G3.cons_of_half hjn hh true⟩
    · by_cases h2 : v = vd j
      · subst h2
        exact ⟨j + 1, xs', G3.upd ys j false, hjn, by simpa using G3.cons_of_half hjn hh false⟩
      · have := G3.b_mid_loses (φ := φ) hjn hh hvb h1 h2
        change G3.holds (encodeN n φ).bLose _ = true at this
        rw [hW] at this; cases this
  · -- after all rounds White can only end, and then each push of Black's loses
    exfalso
    have hjn' : j = n := by omega
    rw [hjn'] at hc
    by_cases hz : u = 4 * n
    · subst hz
      have := G3.b_end_loses (φ := φ) H.n1 hc hvb
      change G3.holds (encodeN n φ).bLose _ = true at this
      rw [hW] at this; cases this
    · have := G3.w_end_loses (φ := φ) hc huw hz
      rw [hX] at this; cases this

theorem reachB_start : ReachB n (fun _ => 0) :=
  ⟨fun _ _ => rfl, 0, fun _ => false, fun _ => false, Nat.zero_le _, by rw [asg_zero]; exact G3.cons_init⟩

/-- White's good first push chooses `x_0`. -/
theorem reachW_start (H : QOK n φ) {v : Nat} (hv : v ∈ (specOf n φ t c .W).pushes (fun _ => 0) .W)
    (hgood : (specOf n φ t c .W).goodPush (fun _ => 0) .W v = true) :
    ReachW n (upd (fun _ => 0) v) := by
  obtain ⟨hvw, hfv⟩ := pushes_W.mp hv
  have hf1 := upd_cst (f := fun _ => 0) (fun _ _ => rfl) (pushes_le hv)
  refine ⟨hf1, Or.inl ?_⟩
  have hY := goodPush_no hgood
  rw [show Side.W.opp = Side.B from rfl, holdsAt_B H hf1, asg_upd hfv, asg_zero,
    G3.holds_wLoseN H.wf] at hY
  rw [asg_upd hfv, asg_zero]
  have hc : G3.Cons n 0 (fun _ => false) (fun _ => false) (fun _ => false) := G3.cons_init
  have hn := H.n1
  by_cases h1 : v = va 0
  · subst h1
    exact ⟨0, _, _, hn, by simpa using G3.half_of_cons hn hc true⟩
  · by_cases h2 : v = vb 0
    · subst h2
      exact ⟨0, _, _, hn, by simpa using G3.half_of_cons hn hc false⟩
    · have := G3.w_mid_loses (φ := φ) hn hn hc hvw h1 h2
      rw [hY] at this; cases this

end Reach

/-! ### Which controllers a term names -/

section Names

variable {n : Nat} {φ : CNF} {t c : Nat} {w : Side}

theorem filter_le_one {α : Type} {p : α → Bool} : ∀ {l : List α}, (l.filter p).length ≤ 1 →
    ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b
  | [], _, a, ha, _, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, hpa, hpb => by
    rw [List.filter_cons] at h
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte, List.length_cons] at h
      have h0 : ∀ y ∈ l, p y = false := by
        intro y hy
        cases hpy : p y
        · rfl
        · have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hy, hpy⟩)
          omega
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · rw [h0 b hb'] at hpb; cases hpb
      · rw [h0 a ha'] at hpa; cases hpa
      · rw [h0 a ha'] at hpa; cases hpa
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd hpa hx
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hpb hx
      exact filter_le_one h a ha' b hb' hpa hpb

theorem falsifierN_isY {q : QLit} (h : 2 ≤ (QLit.falsifierN q).1 % 4) : q.isY = true := by
  obtain ⟨y, i, p⟩ := q
  cases y <;> cases p <;> simp [QLit.falsifierN, va, vb, vc, vd] at h ⊢ <;> omega

/-- A clause names one of Black's variables at most. -/
theorem clause_oneY (H : QOK n φ) {cl : List QLit} (hcl : cl ∈ φ) {a b : Nat} {ga gb : Bool}
    (ha : (a, ga) ∈ cl.map QLit.falsifierN) (hb : (b, gb) ∈ cl.map QLit.falsifierN)
    (ha2 : 2 ≤ a % 4) (hb2 : 2 ≤ b % 4) : a = b := by
  obtain ⟨q, hq, hqa⟩ := List.mem_map.mp ha
  obtain ⟨q', hq', hqb⟩ := List.mem_map.mp hb
  have hy : q.isY = true := falsifierN_isY (by rw [hqa]; exact ha2)
  have hy' : q'.isY = true := falsifierN_isY (by rw [hqb]; exact hb2)
  have := filter_le_one (H.oneY cl hcl) q hq q' hq' hy hy'
  subst this
  rw [hqa] at hqb
  exact (Prod.mk.inj hqb).1

/-- Each term of Black's names one controller of Black's at most. -/
theorem wLoseJS_one (H : QOK n φ) {tm : List (Nat × Bool)} (h : tm ∈ wLoseJS n φ)
    {a b : Nat} {ga gb : Bool} (ha : (a, ga) ∈ tm) (hb : (b, gb) ∈ tm)
    (ha' : a < 4 * n ∧ 2 ≤ a % 4) (hb' : b < 4 * n ∧ 2 ≤ b % 4) : a = b := by
  have ha1 : a ∈ tm.map Prod.fst := List.mem_map_of_mem ha
  have hb1 : b ∈ tm.map Prod.fst := List.mem_map_of_mem hb
  rcases wLoseJS_cases h with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ | rfl | ⟨cl, hcl, rfl⟩
  all_goals try (simp [va, vb, vc, vd] at ha1 hb1; omega)
  simp only [clauseTermN, List.mem_cons, Prod.mk.injEq] at ha hb
  rcases ha with ⟨rfl, -⟩ | ha
  · omega
  rcases hb with ⟨rfl, -⟩ | hb
  · omega
  exact clause_oneY H hcl ha hb ha'.2 hb'.2

/-- Each term of White's names one controller of White's at most. -/
theorem bLoseJS_one {tm : List (Nat × Bool)} (h : tm ∈ bLoseJS n)
    {a b : Nat} {ga gb : Bool} (ha : (a, ga) ∈ tm) (hb : (b, gb) ∈ tm)
    (ha' : a = 4 * n ∨ a % 4 < 2) (hb' : b = 4 * n ∨ b % 4 < 2) : a = b := by
  have ha1 : a ∈ tm.map Prod.fst := List.mem_map_of_mem ha
  have hb1 : b ∈ tm.map Prod.fst := List.mem_map_of_mem hb
  rcases bLoseJS_cases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl⟩ | rfl <;>
    simp [va, vb, vc, vd] at ha1 hb1 <;> omega

theorem ownerOf_le_W {n k v : Nat} (hv : v ≤ 4 * n) (h : ownerOf n k v = .W) :
    v = 4 * n ∨ v % 4 < 2 := by
  unfold ownerOf at h
  simp only [hv, ↓reduceIte] at h
  split at h
  · assumption
  · cases h

theorem ownerOf_le_B {n k v : Nat} (hv : v ≤ 4 * n) (h : ownerOf n k v = .B) :
    v < 4 * n ∧ 2 ≤ v % 4 := by
  unfold ownerOf at h
  simp only [hv, ↓reduceIte] at h
  split at h
  · cases h
  · omega

theorem pad_lt {k base : Nat} {tm : List (Nat × Bool)} {x : Nat} {g : Bool}
    (h : (x, g) ∈ pad k base tm) (hx : x < base) : (x, g) ∈ tm := by
  rcases pad_mem h with h | ⟨m, -, he⟩
  · exact h
  · rw [Prod.mk.injEq] at he; omega

theorem pad_pos {k base : Nat} {tm : List (Nat × Bool)} {x : Nat}
    (h : (x, true) ∈ pad k base tm) : (x, true) ∈ tm := by
  rcases pad_mem h with h | ⟨m, -, he⟩
  · exact h
  · simp at he

theorem mem_pad {k base : Nat} {tm : List (Nat × Bool)} {l : Nat × Bool} (h : l ∈ tm) :
    l ∈ pad k base tm :=
  List.mem_append_left _ h

/-- Each side names its own controllers only positively. -/
theorem specOf_neg (H : QOK n φ) {s : Side} {jY v : Nat}
    (h : (v, false) ∈ (specOf n φ t c w).termAt s jY) : (specOf n φ t c w).owner v ≠ s := by
  rcases getD_cases ((specOf n φ t c w).terms s) jY with h0 | h0
  · simp only [Spec.termAt, h0] at h; cases h
  · obtain ⟨tm0, ok, he, hm⟩ := specOf_term H s h0
    simp only [Spec.termAt] at h; rw [he] at h
    rcases pad_mem h with h | ⟨m, hm', he'⟩
    · exact ok.neg v h
    · rw [Prod.mk.injEq] at he'; rw [he'.1]; exact (hm m hm').1

/-- Each term names one pushable controller of its own side's at most. -/
theorem specOf_one (H : QOK n φ) {s : Side} {jY a b : Nat} {ga gb : Bool}
    (ha : (a, ga) ∈ (specOf n φ t c w).termAt s jY) (hb : (b, gb) ∈ (specOf n φ t c w).termAt s jY)
    (hao : (specOf n φ t c w).owner a = s) (hbo : (specOf n φ t c w).owner b = s)
    (hap : (specOf n φ t c w).pushable a = true) (hbp : (specOf n φ t c w).pushable b = true) :
    a = b := by
  have hak : a ≤ 4 * n := by simpa [specOf] using hap
  have hbk : b ≤ 4 * n := by simpa [specOf] using hbp
  have hk := kOf_ge (φ := φ)
  rcases getD_cases ((specOf n φ t c w).terms s) jY with h0 | h0
  · simp only [Spec.termAt, h0] at ha; cases ha
  · simp only [Spec.termAt] at ha hb
    cases s with
    | W =>
      rw [specOf_terms_W, List.mem_map] at h0
      obtain ⟨tm0, hm, he⟩ := h0
      rw [specOf_terms_W, ← he] at ha hb
      exact bLoseJS_one hm (pad_lt ha (by omega)) (pad_lt hb (by omega))
        (ownerOf_le_W hak hao) (ownerOf_le_W hbk hbo)
    | B =>
      rw [specOf_terms_B, List.mem_map] at h0
      obtain ⟨tm0, hm, he⟩ := h0
      rw [specOf_terms_B, ← he] at ha hb
      exact wLoseJS_one H hm (pad_lt ha (by omega)) (pad_lt hb (by omega))
        (ownerOf_le_B hak hao) (ownerOf_le_B hbk hbo)

end Names

/-! ### `StartOK` for the spec of a QBF -/

section Start

variable {n : Nat} {φ : CNF} {t c : Nat} {w : Side}

theorem getD_map_lt {α β : Type} {L : List α} {g : α → List β} {d : α} {j : Nat}
    (hj : j < L.length) : (L.map g).getD j [] = g (L.getD j d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

theorem termAt_W {j : Nat} (hj : j < (bLoseJS n).length) :
    (specOf n φ t c w).termAt .W j = pad (kOf φ) (4 * n + 1) ((bLoseJS n).getD j []) := by
  simp only [Spec.termAt, specOf_terms_W]
  exact getD_map_lt hj

theorem termAt_B {j : Nat} (hj : j < (wLoseJS n φ).length) :
    (specOf n φ t c w).termAt .B j =
      pad (kOf φ) (4 * n + 1 + (kOf φ - 2)) ((wLoseJS n φ).getD j []) := by
  simp only [Spec.termAt, specOf_terms_B]
  exact getD_map_lt hj

/-- **`StartOK` when White wins**: the only target of White's that names two controllers
    positively is `[c_i, d_i]`, Black's controllers. -/
theorem startOK_W (H : QOK n φ) {f : Nat → Nat} {u j v0 : Nat}
    (hnoY : (specOf n φ t c .W).holdsAt f .B = false) (hu : u ∈ (specOf n φ t c .W).pushes f .B)
    (hj : j < ((specOf n φ t c .W).terms .W).length)
    (hv0 : (v0, true) ∈ (specOf n φ t c .W).termAt .W j) :
    (specOf n φ t c .W).StartOK (upd f u) j v0 := by
  have hk := kOf_ge (φ := φ)
  have hjl : j < (bLoseJS n).length := by rw [specOf_terms_W, List.length_map] at hj; exact hj
  have hT := termAt_W (φ := φ) (t := t) (c := c) (w := .W) hjl
  have hmem : (bLoseJS n).getD j [] ∈ bLoseJS n := getD_mem hjl
  generalize (bLoseJS n).getD j [] = tm0 at hT hmem
  have hpos : ∀ x, (x, true) ∈ (specOf n φ t c .W).termAt .W j → (x, true) ∈ tm0 := by
    intro x hx; rw [hT] at hx; exact pad_pos hx
  have hv0' := hpos v0 hv0
  rcases bLoseJS_cases hmem with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl⟩ | rfl
  · -- `[c_i, d_i]`: both are Black's controllers
    refine (specOf n φ t c .W).startOK_pair hnoY hu hv0 ?_ ?_ ?_ (fun jY v h => specOf_neg H h)
      (fun jY a ga b gb ha hb hao hbo hap hbp => specOf_one H ha hb hao hbo hap hbp)
    · intro w w' hw hw' h1 h2
      have h3 := hpos w hw
      have h4 := hpos w' hw'
      simp [vc, vd] at h3 h4 hv0'
      omega
    · intro x hx
      have h3 := hpos x hx
      simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at h3
      have : x < 4 * n ∧ 2 ≤ x % 4 := by rcases h3 with rfl | rfl <;> simp [vc, vd] <;> omega
      exact ⟨ownerOf_B (k := kOf φ) this.1 this.2,
        by simp only [specOf, decide_eq_true_eq]; omega⟩
    · intro v hv
      change (v, false) ∈ (specOf n φ t c .W).termAt .W j at hv
      rw [hT] at hv
      rcases pad_mem hv with hv | ⟨m, -, he⟩
      · simp at hv
      · rw [Prod.mk.injEq] at he
        rw [he.1]; simp only [specOf, decide_eq_false_iff_not]; omega
  -- the other targets name one controller positively
  all_goals
    refine (specOf n φ t c .W).startOK_one (fun x hx => ?_)
    have h3 := hpos x hx
    simp at h3 hv0'
    exact h3.trans hv0'.symm

/-- Black's terms of the rounds, before its end term. -/
def wRounds (n : Nat) : DNF := (List.range n).flatMap (wRound n)

/-- Black's end term: White ended before choosing `x_{n-1}`. -/
def wEnd (n : Nat) : List (Nat × Bool) := [(4 * n, true), (va (n - 1), false), (vb (n - 1), false)]

theorem wLoseJS_eq : wLoseJS n φ = wRounds n ++ wEnd n :: φ.map (clauseTermN n) := by
  simp [wLoseJS, wRounds, wEnd]

theorem wRound_lt {i : Nat} (hi : i < n) {tm : List (Nat × Bool)} (h : tm ∈ wRound n i) :
    ∀ l ∈ tm, l.1 < 4 * n := by
  intro l hl
  have hl1 : l.1 ∈ tm.map Prod.fst := List.mem_map_of_mem hl
  unfold wRound at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl) | h
  · simp [va, vb] at hl1; omega
  · simp [va, vb, vc] at hl1; omega
  · simp [va, vb, vd] at hl1; omega
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [va, vb] at hl1 <;> omega
    · cases h

theorem wRounds_lt {tm : List (Nat × Bool)} (h : tm ∈ wRounds n) : ∀ l ∈ tm, l.1 < 4 * n := by
  simp only [wRounds, List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, h⟩ := h
  exact wRound_lt hi h

theorem getD_wRounds {j : Nat} (h : j < (wRounds n).length) :
    (wLoseJS n φ).getD j [] = (wRounds n).getD j [] := by
  rw [wLoseJS_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left h]

theorem getD_wEnd : (wLoseJS n φ).getD (wRounds n).length [] = wEnd n := by
  rw [wLoseJS_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem wEnd_lt_length : (wRounds n).length < (wLoseJS n φ).length := by
  rw [wLoseJS_eq]; simp

/-- After all rounds, with White's end pushed, each term of White's has a false literal of a
    controller of Black's: `c_i` or `d_i`, of which Black pushed one. -/
theorem cover_end (H : QOK n φ) {f : Nat → Nat} {xs ys : Nat → Bool}
    (hc : G3.Cons n n xs ys (asg f)) {u : Nat} (hu : u = 4 * n) :
    ∀ jY, jY < ((specOf n φ t c .B).terms .W).length → ∃ v g,
      (v, g) ∈ (specOf n φ t c .B).termAt .W jY ∧ (specOf n φ t c .B).owner v ≠ .W ∧
      (g == decide (upd f u v ≥ 1)) = false := by
  have hfx : ∀ i, i < n → ∀ v, (v = vc i ∨ v = vd i) → upd f u v = f v := by
    intro i hi v hv; subst hu; unfold upd
    have : v ≠ 4 * n := by rcases hv with rfl | rfl <;> simp [vc, vd] <;> omega
    simp [this]
  have hset : ∀ i, i < n → ∃ v, (v = vc i ∨ v = vd i) ∧ 1 ≤ upd f u v := by
    intro i hi
    have h1 := hc.c_lt i hi
    have h2 := hc.d_lt i hi
    cases hy : ys i
    · refine ⟨vd i, Or.inr rfl, ?_⟩
      rw [hfx i hi _ (Or.inr rfl)]
      rw [hy] at h2; simpa [asg] using h2
    · refine ⟨vc i, Or.inl rfl, ?_⟩
      rw [hfx i hi _ (Or.inl rfl)]
      rw [hy] at h1; simpa [asg] using h1
  have hunset : ∀ i, i < n → ∃ v, (v = vc i ∨ v = vd i) ∧ upd f u v = 0 := by
    intro i hi
    have h1 := hc.c_lt i hi
    have h2 := hc.d_lt i hi
    cases hy : ys i
    · refine ⟨vc i, Or.inl rfl, ?_⟩
      rw [hfx i hi _ (Or.inl rfl)]
      rw [hy] at h1; simpa [asg] using h1
    · refine ⟨vd i, Or.inr rfl, ?_⟩
      rw [hfx i hi _ (Or.inr rfl)]
      rw [hy] at h2; simpa [asg] using h2
  have hown : ∀ i, i < n → ∀ v, (v = vc i ∨ v = vd i) → (specOf n φ t c .B).owner v ≠ .W := by
    intro i hi v hv
    have : v < 4 * n ∧ 2 ≤ v % 4 := by rcases hv with rfl | rfl <;> simp [vc, vd] <;> omega
    simp only [specOf]; rw [ownerOf_B this.1 this.2]; simp
  intro jY hjY
  have hjl : jY < (bLoseJS n).length := by rw [specOf_terms_W, List.length_map] at hjY; exact hjY
  rw [termAt_W hjl]
  have hm := getD_mem hjl
  generalize (bLoseJS n).getD jY [] = tm at hm
  have hn := H.n1
  rcases bLoseJS_cases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl⟩ | rfl
  · obtain ⟨v, hv, h0⟩ := hunset i hi
    refine ⟨v, true, mem_pad ?_, hown i hi v hv, by simp [h0]⟩
    rcases hv with rfl | rfl <;> simp
  all_goals first
    | (obtain ⟨v, hv, h1⟩ := hset i (by omega)
       refine ⟨v, false, mem_pad ?_, hown i (by omega) v hv, by simp; omega⟩
       rcases hv with rfl | rfl <;> simp)
    | (obtain ⟨v, hv, h1⟩ := hset (n - 1) (by omega)
       refine ⟨v, false, mem_pad ?_, hown (n - 1) (by omega) v hv, by simp; omega⟩
       rcases hv with rfl | rfl <;> simp)

/-- **`StartOK` when Black wins**: a target of Black's that names two controllers positively is
    `[a_i, b_i]`, White's controllers, or a clause term that names Black's `y`. Such a clause term
    is the first term of Black's that holds only once White has ended after all rounds (else Black's
    end term holds, which comes first), and then each term of White's has a false literal of a
    controller of Black's. -/
theorem startOK_B (H : QOK n φ) {f : Nat → Nat} {u j v0 : Nat} (hR : ReachB n f)
    (hnoY : (specOf n φ t c .B).holdsAt f .W = false) (hu : u ∈ (specOf n φ t c .B).pushes f .W)
    (hj : j < ((specOf n φ t c .B).terms .B).length)
    (hhold : (specOf n φ t c .B).termHolds (upd f u) .B j = true)
    (hfirst : ∀ j', j' < j → (specOf n φ t c .B).termHolds (upd f u) .B j' = false)
    (hv0 : (v0, true) ∈ (specOf n φ t c .B).termAt .B j) :
    (specOf n φ t c .B).StartOK (upd f u) j v0 := by
  have hk := kOf_ge (φ := φ)
  have hn := H.n1
  have hjl : j < (wLoseJS n φ).length := by rw [specOf_terms_B, List.length_map] at hj; exact hj
  have hT := termAt_B (φ := φ) (t := t) (c := c) (w := .B) hjl
  have hmem : (wLoseJS n φ).getD j [] ∈ wLoseJS n φ := getD_mem hjl
  generalize hget : (wLoseJS n φ).getD j [] = tm0 at hT hmem
  have hpos : ∀ x, (x, true) ∈ (specOf n φ t c .B).termAt .B j → (x, true) ∈ tm0 := by
    intro x hx; rw [hT] at hx; exact pad_pos hx
  have hv0' := hpos v0 hv0
  obtain ⟨hcst, jr, xs, ys, hjr, hc⟩ := hR
  have hf1 := upd_cst hcst (pushes_le hu)
  rcases wLoseJS_cases hmem with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩ | rfl | ⟨cl, hcl, rfl⟩
  · -- `[a_i, b_i]`: both are White's controllers
    refine (specOf n φ t c .B).startOK_pair hnoY hu hv0 ?_ ?_ ?_ (fun jY v h => specOf_neg H h)
      (fun jY a ga b gb ha hb hao hbo hap hbp => specOf_one H ha hb hao hbo hap hbp)
    · intro w w' hw hw' h1 h2
      have h3 := hpos w hw
      have h4 := hpos w' hw'
      simp [va, vb] at h3 h4 hv0'
      omega
    · intro x hx
      have h3 := hpos x hx
      simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at h3
      have : x ≤ 4 * n ∧ (x = 4 * n ∨ x % 4 < 2) := by
        rcases h3 with rfl | rfl <;> simp [va, vb] <;> omega
      exact ⟨ownerOf_W (k := kOf φ) this.1 this.2,
        by simp only [specOf, decide_eq_true_eq]; omega⟩
    · intro v hv
      change (v, false) ∈ (specOf n φ t c .B).termAt .B j at hv
      rw [hT] at hv
      rcases pad_mem hv with hv | ⟨m, -, he⟩
      · simp at hv
      · rw [Prod.mk.injEq] at he
        rw [he.1]; simp only [specOf, decide_eq_false_iff_not]; omega
  -- the targets that name one controller positively
  all_goals first
    | (refine (specOf n φ t c .B).startOK_one (fun x hx => ?_)
       have h3 := hpos x hx
       simp at h3 hv0'
       exact h3.trans hv0'.symm)
    | skip
  -- a clause term
  have hlt : ∀ z, (z, true) ∈ cl.map QLit.falsifierN → z < 4 * n := by
    intro z hz
    obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hz
    have := falsifierN_fst_lt (H.wf cl hcl q hq)
    rw [hqz] at this; exact this
  have hP : ∀ x, (x, true) ∈ (specOf n φ t c .B).termAt .B j →
      x = 4 * n ∨ (x, true) ∈ cl.map QLit.falsifierN := by
    intro x hx
    have := hpos x hx
    simp only [clauseTermN, List.mem_cons, Prod.mk.injEq, and_true] at this
    exact this
  have hQ : ∀ x y, (x, true) ∈ cl.map QLit.falsifierN → (y, true) ∈ cl.map QLit.falsifierN →
      x = y := by
    have h2 : ∀ z, (z, true) ∈ cl.map QLit.falsifierN → 2 ≤ z % 4 := by
      intro z hz
      obtain ⟨q, -, hq⟩ := List.mem_map.mp hz
      have := falsifierN_pos (l := q) (by rw [hq])
      rw [hq] at this; exact this.1
    intro x y hx hy
    exact clause_oneY H hcl hx hy (h2 x hx) (h2 y hy)
  have huniq := Spec.uniq_of_two hP hQ hv0
  intro w hw hwv hfw hD
  -- it names Black's `y`
  obtain ⟨y, hy⟩ : ∃ y, (y, true) ∈ cl.map QLit.falsifierN := by
    rcases hP w hw with h | h
    · rcases hP v0 hv0 with h' | h'
      · exact absurd (h.trans h'.symm) hwv
      · exact ⟨v0, h'⟩
    · exact ⟨w, h⟩
  have hylt := hlt y hy
  -- so the target comes after Black's end term
  have hA : (wRounds n).length < j := by
    rcases Nat.lt_trichotomy j (wRounds n).length with h | h | h
    · exfalso
      have hm := getD_mem h
      rw [← getD_wRounds (φ := φ) h, hget] at hm
      have := wRounds_lt hm (4 * n, true) (List.mem_cons_self ..)
      exact Nat.lt_irrefl _ this
    · exfalso
      have he := getD_wEnd (n := n) (φ := φ)
      rw [← h, hget] at he
      have hy' : (y, true) ∈ clauseTermN n cl := List.mem_cons_of_mem _ hy
      rw [he] at hy'
      simp [wEnd] at hy'
      omega
    · exact h
  -- which does not hold, though the target does: White ended after choosing `x_{n-1}`
  have hzt := hfirst _ hA
  have hTz := termAt_B (φ := φ) (t := t) (c := c) (w := .B) (wEnd_lt_length (n := n) (φ := φ))
  rw [getD_wEnd] at hTz
  unfold Spec.termHolds at hzt hhold
  rw [hTz, pad_all _ (fun m _ => by rw [hf1 _ (by omega)]; rfl)] at hzt
  rw [hT, pad_all _ (fun m _ => by rw [hf1 _ (by omega)]; rfl)] at hhold
  have hz1 : 1 ≤ upd f u (4 * n) := by
    have := List.all_eq_true.mp hhold (4 * n, true) (List.mem_cons_self ..)
    simpa using this
  have hab : 1 ≤ upd f u (va (n - 1)) ∨ 1 ≤ upd f u (vb (n - 1)) := by
    simp [wEnd] at hzt
    omega
  have hfz : f (4 * n) = 0 := by have := hc.z; simpa [asg] using this
  have huz : u = 4 * n := by
    by_cases hne : u = 4 * n
    · exact hne
    · exfalso
      have : upd f u (4 * n) = f (4 * n) := by simp [upd, Ne.symm hne]
      omega
  have hupd : ∀ v, v < 4 * n → upd f u v = f v := by
    intro v hv; rw [huz]; simp only [upd]; split <;> omega
  have hva : va (n - 1) < 4 * n := by simp [va]; omega
  have hvb : vb (n - 1) < 4 * n := by simp [vb]; omega
  rw [hupd _ hva, hupd _ hvb] at hab
  have hjrn : jr = n := by
    by_cases hlt : jr < n
    · exfalso
      have ha := hc.a_ge (n - 1) (by omega) (by omega)
      have hb := hc.b_ge (n - 1) (by omega) (by omega)
      simp [asg] at ha hb
      omega
    · omega
  rw [hjrn] at hc
  exact (specOf n φ t c .B).startOK_cover huniq (cover_end H hc huz) w hw hwv hfw hD

end Start

/-! ## The QBF's side wins the race -/

section Main

variable {n : Nat} {φ : CNF} {t c : Nat}

theorem zerosN_le (S : State) : ∀ k, zerosN S k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := zerosN_le S k; simp only [zerosN]; split <;> omega

/-- At the start no term of White's holds: each names a variable positively. -/
theorem start_noW (H : QOK n φ) {w : Side} :
    (specOf n φ t c w).holdsAt (fun _ => 0) .W = false := by
  rw [holdsAt_W H (fun _ _ => rfl), asg_zero]
  exact G3.b_safe (φ := φ) (G3.cons_init (xs := fun _ => false) (ys := fun _ => false))

/-- **A true QBF: White's strategy wins the race.** It pushes a pawn that wins the G₃ game, and
    then mates within twice `L` moves plus twice the controllers, whatever Black plays. -/
theorem race_true (H : QOK n φ) (ht : 2 ≤ t) (hc : 1 ≤ c) (h : G3.qbf φ n = true) :
    (specOf n φ t c .W).WinsIn (2 * (specOf n φ t c .W).nc + 2 * (specOf n φ t c .W).L + 1)
      (specOf n φ t c .W).start := by
  have HH := specOf_hyp (c := c) (w := .W) H ht
  have HP := specOf_hypP (t := t) (w := .W) H hc
  obtain ⟨m, hm, hP, -⟩ := (specOf n φ t c .W).winner_push HH HP (Reach := ReachW n)
    (S1 := (specOf n φ t c .W).start) rfl (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl
    (fun _ h => absurd rfl h) (start_noW H) (g3_start_true H h)
    (fun _ hv hgood => reachW_start H hv hgood)
  refine ⟨m, hm, Or.inr ?_⟩
  exact (specOf n φ t c .W).push_wins HH HP (Reach := ReachW n)
    (fun _ _ _ hR hu hX hv hgood => reachW_step H hR hu hX hv hgood)
    (fun _ _ _ _ _ hnoY hu hj _ _ hv0 _ => startOK_W H hnoY hu hj hv0)
    _ m.2 hP (by have := zerosN_le m.2 (specOf n φ t c .W).nc; omega)

/-- **A false QBF: whatever White plays first, Black's strategy wins the race**, mating within
    twice `L` moves plus twice the controllers, and White never mates first. -/
theorem race_false (H : QOK n φ) (ht : 2 ≤ t) (hc : 1 ≤ c) (h : G3.qbf φ n = false) :
    ∀ m ∈ (specOf n φ t c .B).moves (specOf n φ t c .B).start, Spec.mated m.2 = false ∧
      (specOf n φ t c .B).WinsIn (2 * (specOf n φ t c .B).nc + 2 * (specOf n φ t c .B).L)
        m.2 := by
  have HH := specOf_hyp (c := c) (w := .B) H ht
  have HP := specOf_hypP (t := t) (w := .B) H hc
  have hnoY := start_noW (t := t) (c := c) (w := .B) H
  have hP : (specOf n φ t c .B).PushInv (ReachB n) (specOf n φ t c .B).start :=
    ⟨⟨rfl, fun _ => rfl, fun _ => Or.inl rfl, rfl, rfl, rfl, rfl,
      (specOf n φ t c .B).home_terms HP (fun _ => rfl) rfl hnoY⟩,
     fun _ => rfl, rfl, fun _ h => absurd rfl h, hnoY, g3_start_false H h, reachB_start⟩
  exact (specOf n φ t c .B).push_wins HH HP (Reach := ReachB n)
    (fun _ _ _ hR hu hX hv hgood => reachB_step H hR hu hX hv hgood)
    (fun _ _ _ _ hR hnoY hu hj hhold hfirst hv0 _ => startOK_B H hR hnoY hu hj hhold hfirst hv0)
    _ _ hP (by have := zerosN_le (specOf n φ t c .B).start (specOf n φ t c .B).nc; omega)

theorem copy_inj {a b : QLit} (h : a.copy = b.copy) : a = b := by
  obtain ⟨ya, ia, pa⟩ := a
  obtain ⟨yb, ib, pb⟩ := b
  cases ya <;> cases yb <;> simp [G3.QLit.copy] at h ⊢ <;> obtain ⟨h1, h2⟩ := h
  all_goals first | omega | exact ⟨by omega, h2⟩

/-- **`copyCNF` gives any QBF the form the race needs.** -/
theorem qok_copy (hn : 1 ≤ n) (hwf : G3.WF φ n) (hlen : ∀ cl ∈ φ, 1 ≤ cl.length)
    (hnd : ∀ cl ∈ φ, cl.Nodup) : QOK (2 * n) (G3.copyCNF n φ) where
  n1 := by omega
  wf := G3.copyCNF_wf hwf
  len := by
    intro cl hcl
    simp only [G3.copyCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hcl
    rcases hcl with ⟨cl0, h0, rfl⟩ | ⟨i, -, hi⟩
    · simpa using hlen cl0 h0
    · simp only [G3.copyPair, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp
  nd := by
    intro cl hcl
    simp only [G3.copyCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hcl
    rcases hcl with ⟨cl0, h0, rfl⟩ | ⟨i, -, hi⟩
    · exact nodup_map_inj (fun a b h => copy_inj h) (hnd cl0 h0)
    · simp only [G3.copyPair, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp
  oneY := G3.copyCNF_oneY

/-- **The race game of every QBF is won by the QBF's side** (item 9). The QBF is first rewritten
    so that each clause names one of Black's variables at most (`copyCNF`, which keeps its value);
    then, with routes of two moves or more and an altar of one move or more, White's strategy wins
    from the start if the QBF is true, and Black's wins after any first move of White's if it is
    false. -/
theorem race_wins (hn : 1 ≤ n) (hwf : G3.WF φ n) (hlen : ∀ cl ∈ φ, 1 ≤ cl.length)
    (hnd : ∀ cl ∈ φ, cl.Nodup) (ht : 2 ≤ t) (hc : 1 ≤ c) :
    (G3.qbf φ n = true → ∃ N, (specOf (2 * n) (G3.copyCNF n φ) t c .W).WinsIn N
        (specOf (2 * n) (G3.copyCNF n φ) t c .W).start) ∧
    (G3.qbf φ n = false → ∃ N, ∀ m ∈ (specOf (2 * n) (G3.copyCNF n φ) t c .B).moves
        (specOf (2 * n) (G3.copyCNF n φ) t c .B).start,
      Spec.mated m.2 = false ∧ (specOf (2 * n) (G3.copyCNF n φ) t c .B).WinsIn N m.2) := by
  have H := qok_copy hn hwf hlen hnd
  have hq := G3.qbf_copy (φ := φ) hwf
  exact ⟨fun h => ⟨_, race_true H ht hc (hq.trans h)⟩, fun h => ⟨_, race_false H ht hc (hq.trans h)⟩⟩

end Main

end LatticeChess.Race

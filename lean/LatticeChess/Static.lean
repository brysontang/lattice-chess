/-
  Lattice Chess N×N — The static lemma
  ====================================
  In the start position of a QBF's board (`Instance.lean`), every piece outside the
  controllers' windows, kings excepted, cannot move (`checkStatic` in instance.mjs).

  A piece cannot move if `stuckN` passes on the 3 × 3 square around it (`Region.lean`), with
  the squares off the board read as its own pieces (`stuck_of_stuckN_edge`). The board is
  painted in layers (`Half.cell`), each a fold over the places it paints (its anchors), so the
  proof reads each square's 3 × 3 square off the layers whose anchors are near it: a fold that
  only one anchor reaches gives that anchor's patch (`foldl_orElse_one`), and one that none
  reaches leaves the square to the layers under it (`foldl_orElse_none`).
-/
import LatticeChess.Region

namespace LatticeChess.Rules

/-- `stuckN` at the board's edge: a square off the board counts as one of the piece's own. -/
def edgeNb (V : Variant) (p : Position) (s : Sq) (c : Color) (dx dy : Int) : Option Piece :=
  if V.onBoard (s.1 + dx, s.2 + dy) then p.board (s.1 + dx, s.2 + dy) else some ⟨c, .P⟩

/-- **`stuckN` is sound at the edge too**: where nothing stands off the board, a piece that
    `stuckN` passes, with the squares off the board read as its own pieces, is stuck. -/
theorem stuck_of_stuckN_edge (V : Variant) {p : Position} {s : Sq} {pc : Piece}
    (hoff : ∀ t, V.onBoard t = false → p.board t = none)
    (hs : p.board s = some pc) (h : stuckN (edgeNb V p s pc.color) = true) :
    V.Stuck p s pc := by
  have hon : V.onBoard s = true := by
    cases hb : V.onBoard s
    · rw [hoff s hb] at hs; cases hs
    · rfl
  let p' : Position :=
    { p with board := fun t => if V.onBoard t then p.board t else some ⟨pc.color, .P⟩ }
  have hs' : p'.board s = some pc := by simp [p', hon, hs]
  have h' : stuckN (fun dx dy => p'.board (s.1 + dx, s.2 + dy)) = true := h
  have hst := stuck_of_stuckN V hs' h'
  unfold Variant.Stuck at hst ⊢
  rcases pc with ⟨c, k⟩
  by_cases hk : k = .P
  · subst hk
    simp only [↓reduceIte] at hst ⊢
    refine ⟨fun hb hn => hst.1 hb (by simpa [p', hb] using hn), fun dx hdx q hq => ?_⟩
    have hb : V.onBoard (s.1 + dx, s.2 + pawnDir c) = true := by
      cases hb : V.onBoard (s.1 + dx, s.2 + pawnDir c)
      · rw [hoff _ hb] at hq; cases hq
      · rfl
    exact hst.2 dx hdx q (by simpa [p', hb] using hq)
  · simp only [hk, ↓reduceIte] at hst ⊢
    intro a b cap hm v hv hb
    obtain ⟨q, hq, hc⟩ := hst a b cap hm v hv hb
    exact ⟨q, by simpa [p', hb] using hq, hc⟩

end LatticeChess.Rules

namespace LatticeChess.Instance

open LatticeChess.Rules

/-! ## The board's squares as `stuckN` reads them -/

/-- The 3 × 3 square around `(x, y)` on the board of a QBF, as `stuckN` reads it for a piece of
    colour `c`: squares off the board read as its own pawns. -/
def QBFBoard.nb (I : QBFBoard) (x y : Int) (c : Color) (dx dy : Int) : Option Piece :=
  if 0 ≤ x + dx ∧ x + dx < I.N ∧ 0 ≤ y + dy ∧ y + dy < I.N then
    Gadgets.pieceOfChar (I.cell (x + dx) (y + dy))
  else some ⟨c, .P⟩

/-- **A piece of the board that `stuckN` passes cannot move**, on the N × N board. -/
theorem QBFBoard.stuck (I : QBFBoard) (V : Variant) (hN : (V.N : Int) = I.N) {x y : Int}
    {pc : Piece} (hs : I.position.board (x, y) = some pc)
    (h : stuckN (I.nb x y pc.color) = true) : V.Stuck I.position (x, y) pc := by
  have hon (t : Sq) : V.onBoard t = decide (0 ≤ t.1 ∧ t.1 < I.N ∧ 0 ≤ t.2 ∧ t.2 < I.N) := by
    unfold Variant.onBoard; rw [hN]
  refine stuck_of_stuckN_edge V (fun t ht => ?_) hs ?_
  · rw [hon] at ht
    unfold QBFBoard.position
    simp only [decide_eq_false_iff_not] at ht
    simp only [ht, ↓reduceIte]
  · have e : edgeNb V I.position (x, y) pc.color = I.nb x y pc.color := by
      funext dx dy
      unfold edgeNb QBFBoard.nb QBFBoard.position
      rw [hon]
      by_cases hc : 0 ≤ x + dx ∧ x + dx < I.N ∧ 0 ≤ y + dy ∧ y + dy < I.N
      · simp [hc]
      · simp [hc]
    rw [e]; exact h

/-! ## Folds that paint -/

theorem orElse_assoc {α : Type} (a b c : Option α) : ((a <|> b) <|> c) = (a <|> (b <|> c)) := by
  cases a <;> rfl

/-- A fold that lets each element paint over what came before: the last element that paints. -/
theorem foldl_orElse {α β : Type} (g : α → Option β) : ∀ (l : List α) (init : Option β),
    l.foldl (fun acc a => g a <|> acc) init = (l.reverse.findSome? g <|> init)
  | [], init => by simp
  | a :: l, init => by
    rw [List.foldl_cons, foldl_orElse g l, List.reverse_cons, List.findSome?_append]
    simp only [List.findSome?_cons, List.findSome?_nil]
    cases l.reverse.findSome? g <;> cases g a <;> simp

/-- Nothing paints: the fold leaves what was there. -/
theorem foldl_orElse_none {α β : Type} {g : α → Option β} {l : List α} {init : Option β}
    (h : ∀ a ∈ l, g a = none) : l.foldl (fun acc a => g a <|> acc) init = init := by
  rw [foldl_orElse]
  rw [List.findSome?_eq_none_iff.mpr (fun a ha => h a (List.mem_reverse.mp ha))]
  rfl

theorem findSome?_one {α β : Type} {g : α → Option β} {a : α} :
    ∀ {l : List α}, a ∈ l → (∀ b ∈ l, b ≠ a → g b = none) → l.findSome? g = g a
  | [], ha, _ => by cases ha
  | b :: l, ha, h => by
    rw [List.findSome?_cons]
    by_cases hb : b = a
    · subst hb
      cases hg : g b with
      | some v => rfl
      | none =>
        simp only
        rw [List.findSome?_eq_none_iff]
        intro c hc
        by_cases hcb : c = b
        · rw [hcb, hg]
        · exact h c (List.mem_cons_of_mem _ hc) hcb
    · rw [h b (List.mem_cons_self ..) hb]
      exact findSome?_one ((List.mem_cons.mp ha).resolve_left (Ne.symm hb))
        (fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- One element paints at most: the fold gives what it paints. -/
theorem foldl_orElse_one {α β : Type} {g : α → Option β} {l : List α} {a : α} (ha : a ∈ l)
    (h : ∀ b ∈ l, b ≠ a → g b = none) : l.foldl (fun acc a => g a <|> acc) none = g a := by
  rw [foldl_orElse, findSome?_one (List.mem_reverse.mpr ha)
    (fun b hb => h b (List.mem_reverse.mp hb))]
  cases g a <;> rfl

/-! ## Patches -/

theorem Patch.cell_far {p : Patch} {dx dy : Int} (h : p.r < dx.natAbs ∨ p.r < dy.natAbs) :
    p.cell dx dy = none := by
  unfold Patch.cell; rw [ite_eq_left h]

theorem islandP_r : islandP.r = 2 := by decide
theorem strictP_r : strictP.r = 3 := by decide
theorem islandGate_r : islandGate.r = 3 := by decide
theorem cdgCorner_r : cdgCorner.r = 3 := by decide

/-- A patch pasted at points none of which is near: nothing. -/
theorem Patch.cellAny_far {p : Patch} {pts : List (Int × Int)} {x y : Int}
    (h : ∀ q ∈ pts, p.r < (x - q.1).natAbs ∨ p.r < (y - q.2).natAbs) :
    p.cellAny pts x y = none := by
  unfold Patch.cellAny
  exact foldl_orElse_none fun q hq => Patch.cell_far (h q hq)

/-- …and pasted at points only one of which is near: that one's square. -/
theorem Patch.cellAny_one {p : Patch} {pts : List (Int × Int)} {x y : Int} {a : Int × Int}
    (ha : a ∈ pts) (h : ∀ q ∈ pts, q ≠ a → p.r < (x - q.1).natAbs ∨ p.r < (y - q.2).natAbs) :
    p.cellAny pts x y = p.cell (x - a.1) (y - a.2) := by
  unfold Patch.cellAny
  exact foldl_orElse_one (g := fun q => p.cell (x - q.1) (y - q.2)) ha
    fun q hq hne => Patch.cell_far (h q hq hne)

end LatticeChess.Instance

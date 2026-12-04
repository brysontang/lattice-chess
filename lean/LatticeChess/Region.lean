/-
  Lattice Chess N×N — The Crossing Region's Background
  ====================================================
  The region of each half (`Instance.Grid`, `buildGrid` in instance.mjs) is, away from its edges
  and its gadgets, one pattern repeated: files every six columns, diagonals y = x + o every 21
  rows of `y - x`, Black's checkerboard under each diagonal down to a seam of bishops, and White's
  wall under that. This file proves it for the region of every half `planSide` lays out, whatever
  the QBF, and checks once, in the kernel, that no piece of the pattern can move.

  Main results:
  * `Grid.base_periodic`: on a region of the shape `planSide` gives it (`Grid.Shape`,
    `planSide_shape`), the square `(x, y)` between the first and last files, from the region's
    bottom up to the row under the top, and from 20 under the lowest route's diagonal up to the
    highest's, is `bg ((x - 1) % 6) ((y - x - lo) % 21)`;
  * `Rules.stuckN`, `Rules.stuck_of_stuckN`: a piece that cannot move (`Variant.Stuck`), read off
    the 3 × 3 square around it, on any board size;
  * `bg_stuck`, `bg_stuck_flip`: every square of the pattern passes `stuckN`, as Black's half
    shows it and as White's (turned over, colours swapped); so a piece whose 3 × 3 square follows
    the pattern is stuck (`stuck_of_bg`, `stuck_of_bg_flip`).
-/
import LatticeChess.Instance
import LatticeChess.Locality

namespace LatticeChess.Rules

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

/-! ## A piece that cannot move, read off its neighbourhood -/

/-- **The piece in the middle of a neighbourhood cannot move** (`Variant.Stuck`), read off the
    squares around it (`g dx dy`, the square `dx, dy` away): a pawn blocked with no enemy piece
    to take, an officer of chess (K, Q, R, B) with its own pieces all around it where it moves.
    Anything else is not claimed. -/
def stuckN (g : Int → Int → Option Piece) : Bool :=
  match g 0 0 with
  | none => true
  | some pc =>
    let own (dx dy : Int) : Bool := (g dx dy).any (·.color == pc.color)
    let notEnemy (dx dy : Int) : Bool := (g dx dy).all (·.color == pc.color)
    match pc.kind with
    | .P => (g 0 (pawnDir pc.color)).isSome && notEnemy (-1) (pawnDir pc.color) &&
        notEnemy 1 (pawnDir pc.color)
    | .B => own 1 1 && own 1 (-1) && own (-1) 1 && own (-1) (-1)
    | .R => own 0 1 && own 0 (-1) && own 1 0 && own (-1) 0
    | .K | .Q => own 1 1 && own 1 (-1) && own (-1) 1 && own (-1) (-1) &&
        own 0 1 && own 0 (-1) && own 1 0 && own (-1) 0
    | _ => false

theorem pawnDir_cases (c : Color) : pawnDir c = 1 ∨ pawnDir c = -1 := by
  cases c <;> simp [pawnDir]

/-- `stuckN` reads the 3 × 3 square around the piece only. -/
theorem stuckN_congr {g g' : Int → Int → Option Piece}
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → g dx dy = g' dx dy) :
    stuckN g = stuckN g' := by
  have hd : ∀ c : Color, ∀ dx : Int, -1 ≤ dx → dx ≤ 1 → g dx (pawnDir c) = g' dx (pawnDir c) :=
    fun c dx h1 h2 => h dx _ h1 h2 (by rcases pawnDir_cases c with e | e <;> rw [e] <;> decide)
      (by rcases pawnDir_cases c with e | e <;> rw [e] <;> decide)
  unfold stuckN
  rw [h 0 0 (by decide) (by decide) (by decide) (by decide)]
  rcases g' 0 0 with _ | pc
  · rfl
  · simp only
    rw [hd pc.color 0 (by decide) (by decide), hd pc.color (-1) (by decide) (by decide),
      hd pc.color 1 (by decide) (by decide)]
    rw [h 1 1 (by decide) (by decide) (by decide) (by decide),
      h 1 (-1) (by decide) (by decide) (by decide) (by decide),
      h (-1) 1 (by decide) (by decide) (by decide) (by decide),
      h (-1) (-1) (by decide) (by decide) (by decide) (by decide),
      h 0 1 (by decide) (by decide) (by decide) (by decide),
      h 0 (-1) (by decide) (by decide) (by decide) (by decide),
      h 1 0 (by decide) (by decide) (by decide) (by decide),
      h (-1) 0 (by decide) (by decide) (by decide) (by decide)]

/-- **`stuckN` is sound**: the piece it passes is stuck (`Variant.Stuck`), on any board size. -/
theorem stuck_of_stuckN (V : Variant) {p : Position} {s : Sq} {pc : Piece}
    (hs : p.board s = some pc) (h : stuckN (fun dx dy => p.board (s.1 + dx, s.2 + dy)) = true) :
    V.Stuck p s pc := by
  unfold stuckN at h
  dsimp only at h
  rw [show ((s.1 + 0, s.2 + 0) : Sq) = s by simp, hs] at h
  dsimp only at h
  have own : ∀ v : Sq, (p.board (s.1 + v.1, s.2 + v.2)).any (·.color == pc.color) = true →
      ∃ q, p.board (s.1 + v.1, s.2 + v.2) = some q ∧ q.color = pc.color := by
    intro v hv
    rcases hq : p.board (s.1 + v.1, s.2 + v.2) with _ | q
    · rw [hq] at hv; cases hv
    · rw [hq] at hv
      exact ⟨q, rfl, by simpa using hv⟩
  unfold Variant.Stuck
  rcases pc with ⟨c, k⟩
  cases k with
  | P =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hf, hl⟩, hr⟩ := h
    simp only [↓reduceIte]
    refine ⟨fun _ hn => ?_, fun dx hdx q hq => ?_⟩
    · rw [Int.add_zero, hn] at hf
      cases hf
    · rcases hdx with rfl | rfl
      · rw [hq] at hl; simpa using hl
      · rw [hq] at hr; simpa using hr
  | B =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [reduceCtorEq, ↓reduceIte, Variant.atoms, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro a b cap ⟨rfl, rfl, -⟩ v hv -
    rw [mem_d4Orbit_iff] at hv
    simp only [d4Raw, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact own _ h1 | exact own _ h2 | exact own _ h3 | exact own _ h4
  | R =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [reduceCtorEq, ↓reduceIte, Variant.atoms, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro a b cap ⟨rfl, rfl, -⟩ v hv -
    rw [mem_d4Orbit_iff] at hv
    simp only [d4Raw, List.mem_cons, List.not_mem_nil, or_false, Int.natCast_zero,
      Int.natCast_one, Int.neg_zero] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact own _ h1 | exact own _ h2 | exact own _ h3 | exact own _ h4
  | K | Q =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    simp only [reduceCtorEq, ↓reduceIte, Variant.atoms, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro a b cap (⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩) v hv - <;>
    · rw [mem_d4Orbit_iff] at hv
      simp only [d4Raw, List.mem_cons, List.not_mem_nil, or_false, Int.natCast_zero,
        Int.natCast_one, Int.neg_zero] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact own _ h1 | exact own _ h2 | exact own _ h3 | exact own _ h4 |
          exact own _ h5 | exact own _ h6 | exact own _ h7 | exact own _ h8
  | _ => cases h

/-- A square whose piece, if it is the side to move's, is stuck gives no move. -/
theorem pieceMoves_eq_nil_of_stuck (V : Variant) {p : Position} (hep : p.ep = none)
    (hcas : p.castling = ⟨false, false, false, false⟩) {s : Sq}
    (h : ∀ pc, p.board s = some pc → pc.color = p.turn → V.Stuck p s pc) :
    V.pieceMoves p s = [] := by
  unfold Variant.pieceMoves
  split
  · rename_i pc hpc
    split
    · rename_i hcol
      have hst := h pc hpc hcol
      unfold Variant.Stuck at hst
      split
      · rename_i hk
        rw [ite_eq_left hk] at hst
        exact V.pawnMoves_eq_nil hep hst.1 hst.2
      · rename_i hk
        rw [ite_eq_right (by rw [hk]; decide)] at hst
        rw [V.officerMoves_eq_nil hst, V.castleMoves_eq_nil hcas]
        rfl
      · rename_i hnP hnK
        rw [ite_eq_right hnP] at hst
        exact V.officerMoves_eq_nil hst
    · rfl
  · rfl

end LatticeChess.Rules

namespace LatticeChess.Instance

/-! ## The diagonals -/

/-- The routes' diagonals, highest first: `lo + 21(R - 1), …, lo + 21, lo`. -/
def progr (lo : Int) : Nat → List Int
  | 0 => []
  | R + 1 => (lo + 21 * R) :: progr lo R

theorem progr_length (lo : Int) : ∀ R, (progr lo R).length = R
  | 0 => rfl
  | R + 1 => by simp [progr, progr_length lo R]

theorem progr_getElem? (lo : Int) : ∀ (R i : Nat), (progr lo R)[i]? =
    if i < R then some (lo + 21 * ((R : Int) - 1 - i)) else none
  | 0, i => by simp [progr]
  | R + 1, 0 => by simp only [progr, List.getElem?_cons_zero]; simp only [Nat.zero_lt_succ, ↓reduceIte, Option.some.injEq]; omega
  | R + 1, i + 1 => by
    simp only [progr, List.getElem?_cons_succ, progr_getElem? lo R i]
    by_cases h : i < R
    · simp only [h, ↓reduceIte, show i + 1 < R + 1 by omega, Option.some.injEq]; omega
    · simp only [h, ↓reduceIte, show ¬ (i + 1 < R + 1) by omega]

theorem mem_progr {lo t : Int} : ∀ {R : Nat}, t ∈ progr lo R ↔ ∃ m : Nat, m < R ∧ t = lo + 21 * m
  | 0 => by simp [progr]
  | R + 1 => by
    rw [progr, List.mem_cons, mem_progr]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨R, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨m, hm, h⟩
      by_cases hmR : m = R
      · subst hmR; exact Or.inl h
      · exact Or.inr ⟨m, by omega, h⟩

/-- **The strip of `t` among the routes' diagonals**: the diagonal `lo + 21m` just above it. -/
theorem stripOf_progr (lo : Int) : ∀ (R : Nat) (j0 m : Nat) (t : Int), m ≤ R → t < lo + 21 * m →
    (m = 0 ∨ lo + 21 * ((m : Int) - 1) < t) →
    stripOf (progr lo (R + 1)) t j0 = some (j0 + (R - m), lo + 21 * m)
  | 0, j0, m, t, hm, ht, ht' => by
    obtain rfl : m = 0 := by omega
    simp only [progr, stripOf, Int.natCast_zero, Int.mul_zero, Int.add_zero] at ht ⊢
    simp [ht]
  | R + 1, j0, m, t, hm, ht, ht' => by
    simp only [progr] at *
    rw [stripOf]
    by_cases hmR : m = R + 1
    · subst hmR
      rw [ite_eq_left (by constructor <;> omega)]
      simp only [Nat.sub_self, Nat.add_zero]
    · rw [ite_eq_right (by omega)]
      have := stripOf_progr lo R (j0 + 1) m t (by omega) ht ht'
      simp only [progr] at this
      rw [this]
      congr 2
      omega


theorem getLastD_progr (lo : Int) : ∀ (R : Nat) (a : Int), (a :: progr lo (R + 1)).getLastD 0 = lo
  | 0, a => by simp [progr, List.getLastD, List.getLast]
  | R + 1, a => by
    have := getLastD_progr lo R (lo + 21 * ((R + 1 : Nat) : Int))
    simp only [progr] at this ⊢
    simpa [List.getLastD, List.getLast] using this

/-- The strip of `t` among the coup de grace's diagonal over the routes' diagonals, for `t`
    on none of them and not above the highest route's. -/
theorem stripOf_cdg {lo ocdg t : Int} {R m : Nat} (hm : m ≤ R)
    (ht : t < lo + 21 * m) (ht' : m = 0 ∨ lo + 21 * ((m : Int) - 1) < t) :
    stripOf (ocdg :: progr lo (R + 1)) t 0 = some (1 + (R - m), lo + 21 * m) := by
  have h := stripOf_progr lo R 1 m t hm ht ht'
  simp only [progr] at h ⊢
  rw [stripOf, ite_eq_right (by omega), h]

/-- The diagonal under the `j`-th (`seamRow`'s `below`) is 21 lower, for every route's. -/
theorem below_cdg {lo ocdg : Int} {R m : Nat} (hm : m ≤ R) :
    (ocdg :: progr lo (R + 1)).getD (1 + (R - m) + 1)
      ((ocdg :: progr lo (R + 1)).getLastD 0 - 21) = lo + 21 * (m : Int) - 21 := by
  rw [getLastD_progr, List.getD_eq_getElem?_getD,
    show 1 + (R - m) + 1 = (1 + (R - m)) + 1 by rfl, List.getElem?_cons_succ, progr_getElem?]
  by_cases h0 : m = 0
  · subst h0
    rw [ite_eq_right (by omega)]
    simp
  · rw [ite_eq_left (by omega)]
    simp only [Option.getD_some]
    omega

/-! ## The background -/

/-- **The region's background, one period of it**: at `u = (x - 1) % 6` columns right of a file
    and `v = (y - x - lo) % 21` rows of `y - x` above a diagonal. The files and diagonals are
    empty; under each diagonal Black's checkerboard (black pawns where `v` is even), down to
    the seam `v + u = 14`, its empty squares on the black ones and a bishop under each; White's
    wall below. -/
def bg (u v : Int) : Char :=
  if u = 0 then '.' else if v = 0 then '.'
  else if 15 ≤ v + u then (if v % 2 = 0 then 'p' else 'P')
  else if v + u = 14 then (if v % 2 = 0 then '.' else 'P')
  else if v + u = 13 then (if v % 2 = 1 then 'B' else 'P')
  else 'P'

namespace Grid

/-- The shape of a half's region (`Plan.grid`): the coup de grace's diagonal over `R + 1`
    routes' diagonals 21 apart from `lo` up, and the region's bottom above Black's wall and at
    least six rows under `lo`. -/
structure Shape (G : Grid) (lo : Int) (R : Nat) : Prop where
  diags : ∃ ocdg, lo + 21 * R < ocdg ∧ G.diags = ocdg :: progr lo (R + 1)
  yb : G.yb + 3 ≤ G.bottom
  lo : G.bottom + 6 ≤ lo

/-- The seam in a strip between two files: halfway between the strip's diagonal and the next
    one down (21 under it), with no parity fix-up. -/
theorem seamRow_interior {G : Grid} {lo : Int} {R : Nat} (hG : G.Shape lo R) {x : Int} {m : Nat}
    (hm : m ≤ R) (hx : 1 ≤ x) (hx' : x ≤ 6 * (G.nf - 1) + 1) (hu : (x - 1) % 6 ≠ 0) :
    G.seamRow x (1 + (R - m)) (lo + 21 * m) = x + (lo + 21 * m) - (x - 1) % 6 - 7 := by
  obtain ⟨ocdg, -, hdiags⟩ := hG.diags
  have hnf : 6 * G.nf ≤ G.N + 2 := by unfold nf; omega
  have hs : G.strip x = (x - 1) / 6 + 1 := by unfold strip; omega
  unfold seamRow
  simp only [hdiags, hs]
  rw [below_cdg hm]
  have h1 : ¬ ((x - 1) / 6 + 1 = 0) := by omega
  have h2 : (x - 1) / 6 + 1 + 1 ≤ G.nf := by omega
  simp only [h1, h2, ↓reduceIte]
  have h3 : isFile G.N (1 + 6 * ((x - 1) / 6 + 1 - 1) + 1 - 1) = true := by
    unfold isFile; simp only [decide_eq_true_eq]; omega
  simp only [h3, ↓reduceIte]
  split <;> omega

/-- **The region is periodic** between its first and last files, from its bottom up to the
    row under the top, and from 20 under the lowest route's diagonal up to the highest's. -/
theorem base_periodic {G : Grid} {lo : Int} {R : Nat} (hG : G.Shape lo R) {x y : Int}
    (hx : 1 ≤ x) (hx' : x ≤ 6 * (G.nf - 1) + 1) (hy : G.bottom ≤ y) (hy' : y ≤ G.N - 2)
    (ht : lo - 20 ≤ y - x) (ht' : y - x ≤ lo + 21 * R) :
    G.base x y = bg ((x - 1) % 6) ((y - x - lo) % 21) := by
  obtain ⟨ocdg, hocdg, hdiags⟩ := hG.diags
  have hyb := hG.yb
  have hlo := hG.lo
  have hnf : 6 * G.nf ≤ G.N + 2 := by unfold nf; omega
  unfold base
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hu : (x - 1) % 6 = 0
  · -- a file
    have hf : isFile G.N x = true := by unfold isFile; simp only [decide_eq_true_eq]; omega
    rw [hf, ite_eq_left rfl, ite_eq_left (by omega)]
    unfold bg
    rw [ite_eq_left hu]
  have hf : isFile G.N x = false := by unfold isFile; simp only [decide_eq_false_iff_not]; omega
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold at0
  simp only [hdiags]
  by_cases hv : (y - x - lo) % 21 = 0
  · -- a diagonal
    have hc : (ocdg :: progr lo (R + 1)).contains (y - x) = true := by
      rw [List.contains_iff_mem, List.mem_cons, mem_progr]
      exact Or.inr ⟨((y - x - lo) / 21).toNat, by omega, by omega⟩
    rw [ite_eq_left ⟨hc, by omega⟩]
    unfold bg
    rw [ite_eq_right hu, ite_eq_left hv]
  have hc : (ocdg :: progr lo (R + 1)).contains (y - x) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.contains_iff_mem, List.mem_cons, mem_progr] at h
    omega
  rw [hc]
  have hlt : ¬ (ocdg < y - x) := by omega
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, List.headD_cons, hlt]
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = (y - x - lo) / 21 + 1 := ⟨((y - x - lo) / 21 + 1).toNat, by omega⟩
  rw [stripOf_cdg (m := m) (by omega) (by omega) (by omega)]
  simp only
  rw [seamRow_interior hG (by omega) hx hx' hu]
  unfold bg
  rw [ite_eq_right hu, ite_eq_right hv]
  rw [ite_eq_right (by omega)]
  by_cases h15 : 15 ≤ (y - x - lo) % 21 + (x - 1) % 6
  · rw [ite_eq_left (by omega), ite_eq_left h15]
    by_cases he : (y - x - lo) % 21 % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h15]
  by_cases h14 : (y - x - lo) % 21 + (x - 1) % 6 = 14
  · rw [ite_eq_left (by omega), ite_eq_left h14]
    by_cases he : (y - x - lo) % 21 % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h14]
  by_cases h13 : (y - x - lo) % 21 + (x - 1) % 6 = 13
  · rw [ite_eq_left (by omega), ite_eq_left h13]
    by_cases he : (y - x - lo) % 21 % 2 = 1
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h13]

end Grid


/-! ## The regions `planSide` lays out -/

theorem numbered_o {α : Type} (lo : Int) (R : Nat) : ∀ (l : List α) (i : Nat), i + l.length = R →
    (numbered l i).map (fun p => lo + 21 * ((R : Int) - 1 - (p.2 : Int))) = progr lo l.length
  | [], _, _ => rfl
  | a :: l, i, h => by
    simp only [numbered, List.map_cons, List.length_cons, progr]
    rw [numbered_o lo R l (i + 1) (by simp at h; omega)]
    congr 1
    simp at h
    omega

theorem zxOf_ge (n : Int) : 34 + n ≤ zxOf n := by
  unfold zxOf nextFile sbOf; omega

theorem numbered_length {α : Type} : ∀ (l : List α) (i : Nat), (numbered l i).length = l.length
  | [], _ => rfl
  | _ :: l, i => by simp [numbered, numbered_length l (i + 1)]

theorem routes_o_aux (lo : Int) (l : List (Int × Int × (Nat × Bool))) :
    ((numbered l 0).map (fun (p : (Int × Int × (Nat × Bool)) × Nat) =>
      ({ x := p.1.1, stopY := p.1.2.1, lit := p.1.2.2, o := lo + 21 * ((l.length : Int) - 1 - (p.2 : Int)) } : Route))).map (·.o) =
      progr lo l.length := by
  rw [List.map_map, ← numbered_o lo l.length l 0 (by simp)]
  congr 1

/-- The routes' diagonals of a half (`planSide`): 21 apart, from 12 over the region's bottom up. -/
theorem planSide_routes_o (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat) :
    (planSide Y0 ctrls terms k).routes.map (·.o) =
      progr ((planSide Y0 ctrls terms k).bottom + 12) (planSide Y0 ctrls terms k).routes.length := by
  simp only [planSide, List.length_map, numbered_length]
  exact routes_o_aux _ _

/-- The highest route's diagonal, `top`. -/
theorem planSide_top (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat)
    {R : Nat} (hR : (planSide Y0 ctrls terms k).routes.length = R + 1) :
    (planSide Y0 ctrls terms k).top = (planSide Y0 ctrls terms k).bottom + 12 + 21 * R := by
  have ho := planSide_routes_o Y0 ctrls terms k
  rw [hR] at ho
  have e : (planSide Y0 ctrls terms k).top = ((planSide Y0 ctrls terms k).routes.head?.map (·.o)).getD
      ((planSide Y0 ctrls terms k).bottom + 12) := rfl
  rw [e, ← List.head?_map, ho]
  rfl

/-- The coup de grace's diagonal: 52 over the highest route's. -/
theorem planSide_ocdg (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat) :
    (planSide Y0 ctrls terms k).ocdg = (planSide Y0 ctrls terms k).top + 52 := by
  have e : (planSide Y0 ctrls terms k).ocdg = (planSide Y0 ctrls terms k).top + 16 + 36 := rfl
  rw [e]; omega

theorem planSide_bottom (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat) :
    (planSide Y0 ctrls terms k).bottom = Y0 - 12 + (ctrlOf k).bottom := by
  simp only [planSide]

theorem ctrlOf_bottom (k : Nat) : 41 ≤ (ctrlOf k).bottom := by
  have := zxOf_ge (4 * k)
  simp only [ctrlOf]; omega


/-- **Every half's region has the shape**: the region of a half with `R + 1` routes. -/
theorem planSide_shape (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat)
    (N : Int) {R : Nat} (hR : (planSide Y0 ctrls terms k).routes.length = R + 1) :
    ((planSide Y0 ctrls terms k).grid N).Shape ((planSide Y0 ctrls terms k).bottom + 12) R := by
  have ho := planSide_routes_o Y0 ctrls terms k
  rw [hR] at ho
  have htop := planSide_top Y0 ctrls terms k hR
  have hoc := planSide_ocdg Y0 ctrls terms k
  have hb := planSide_bottom Y0 ctrls terms k
  have hc := ctrlOf_bottom k
  refine ⟨⟨(planSide Y0 ctrls terms k).ocdg, by omega, ?_⟩, ?_, ?_⟩
  · show (planSide Y0 ctrls terms k).ocdg :: (planSide Y0 ctrls terms k).routes.map (·.o) = _
    rw [ho]
  · show (planSide Y0 ctrls terms k).Y0 - 1 + 3 ≤ (planSide Y0 ctrls terms k).bottom
    have : (planSide Y0 ctrls terms k).Y0 = Y0 := rfl
    omega
  · show (planSide Y0 ctrls terms k).bottom + 6 ≤ _
    omega

/-! ## No piece of the background can move -/

open Rules

/-- The background's piece at `(u, v)` of the pattern, `u` and `v` taken mod 6 and 21. -/
def bgPiece (u v : Int) : Option Piece := Gadgets.pieceOfChar (bg (u % 6) (v % 21))

/-- The same in White's half: turned over, the colours swapped. -/
def bgPieceFlip (u v : Int) : Option Piece := Gadgets.pieceOfChar (swap (bg (u % 6) (v % 21)))

set_option maxRecDepth 10000 in
/-- **No piece of the pattern can move** where the pattern goes on around it: the kernel checks
    each of its 126 squares. -/
theorem bg_stuck : ∀ u : Fin 6, ∀ v : Fin 21,
    stuckN (fun dx dy => bgPiece (((u : Nat) : Int) + dx) (((v : Nat) : Int) + dy - dx)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- …and turned over, with the colours swapped, as in White's half. -/
theorem bg_stuck_flip : ∀ u : Fin 6, ∀ v : Fin 21,
    stuckN (fun dx dy => bgPieceFlip (((u : Nat) : Int) + dx) (((v : Nat) : Int) - dy - dx)) = true := by
  decide +kernel

/-- **A piece of the background is stuck** where the 3 × 3 square around it follows the pattern
    (Black's half: the square `(x, y)` shows the pattern at `(x - 1, y - x - lo)`). -/
theorem stuck_of_bg (V : Variant) {p : Position} {s : Sq} {lo : Int}
    (hb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      p.board (s.1 + dx, s.2 + dy) = bgPiece (s.1 + dx - 1) (s.2 + dy - (s.1 + dx) - lo))
    {pc : Piece} (hs : p.board s = some pc) : V.Stuck p s pc := by
  apply stuck_of_stuckN V hs
  have h := bg_stuck ⟨((s.1 - 1) % 6).toNat, by omega⟩ ⟨((s.2 - s.1 - lo) % 21).toNat, by omega⟩
  rw [stuckN_congr (fun dx dy h1 h2 h3 h4 => hb dx dy h1 h2 h3 h4)]
  refine Eq.trans (stuckN_congr fun dx dy _ _ _ _ => ?_) h
  unfold bgPiece
  congr 2 <;> simp only [] <;> omega

/-- …and in White's half, turned over (the square `(x, y)` shows the pattern at
    `(x - 1, n - y - x - lo)`, `n` the board's size less one), with the colours swapped. -/
theorem stuck_of_bg_flip (V : Variant) {p : Position} {s : Sq} {lo n : Int}
    (hb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      p.board (s.1 + dx, s.2 + dy) = bgPieceFlip (s.1 + dx - 1) (n - (s.2 + dy) - (s.1 + dx) - lo))
    {pc : Piece} (hs : p.board s = some pc) : V.Stuck p s pc := by
  apply stuck_of_stuckN V hs
  have h := bg_stuck_flip ⟨((s.1 - 1) % 6).toNat, by omega⟩
    ⟨((n - s.2 - s.1 - lo) % 21).toNat, by omega⟩
  rw [stuckN_congr (fun dx dy h1 h2 h3 h4 => hb dx dy h1 h2 h3 h4)]
  refine Eq.trans (stuckN_congr fun dx dy _ _ _ _ => ?_) h
  unfold bgPieceFlip
  congr 3 <;> simp only [] <;> omega

end LatticeChess.Instance

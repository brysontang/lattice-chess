/-
  Lattice Chess N×N — The Crossing Region's Background
  ====================================================
  The region of each half (`Instance.Grid`, `buildGrid` in instance.mjs) is, away from its edges
  and its gadgets, one pattern repeated: files every six columns, diagonals y = x + o every 21
  rows of `y - x`, Black's checkerboard under each diagonal down to a seam of bishops, and White's
  wall under that. This file proves it for the region of every half `planSide` lays out, whatever
  the QBF, and checks once, in the kernel, that no piece of the pattern can move.

  Main results:
  * `Grid.base_eq`: on a region of the shape `planSide` gives it (`Grid.Shape`, `planSide_shape`),
    the square `(x, y)` between the first and last files, from the region's bottom up to the row
    under the top, is `bgRegion` of `(x - 1) % 6` and `y - x`: White's wall above the coup de
    grace's diagonal, that diagonal and its strip, the routes' diagonals 21 apart and their strips,
    and White's wall below them; between the lowest route's diagonal and the highest it is one
    6 × 21 pattern repeated (`bg`, `Grid.base_periodic`);
  * `Rules.stuckN`, `Rules.stuck_of_stuckN`: a piece that cannot move (`Variant.Stuck`), read off
    the 3 × 3 square around it, on any board size;
  * `stuck_of_region`, `stuck_of_base`: a piece whose 3 × 3 square shows the region's background
    is stuck, in Black's half and in White's (turned over, colours swapped), for every QBF. The
    kernel checks the pattern's period (`bg_stuck`), two small regions near the edges of the
    background in `y - x` (`regionCheck1`, `regionCheck0`) and White's wall (`solidCheck`).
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

/-- **A strip of the region**, `v` rows of `y - x` above the diagonal under it (21 under the
    strip's own) and `u` columns right of a file: Black's checkerboard from the seam
    `v + u = 14` up (black pawns where `v` is even), the seam's empty squares on its black squares
    with a bishop under each, and White's wall below. -/
def seamPat (u v : Int) : Char :=
  if 15 ≤ v + u then (if v % 2 = 0 then 'p' else 'P')
  else if v + u = 14 then (if v % 2 = 0 then '.' else 'P')
  else if v + u = 13 then (if v % 2 = 1 then 'B' else 'P')
  else 'P'

/-- **The region's background, one period of it**: at `u = (x - 1) % 6` columns right of a file
    and `v = (y - x - lo) % 21` rows of `y - x` above a diagonal. The files and diagonals are
    empty; between them the strips (`seamPat`). -/
def bg (u v : Int) : Char :=
  if u = 0 then '.' else if v = 0 then '.' else seamPat u v

/-- **The whole region's background** between its first and last files, on every row from its
    bottom up to the row under the top, at `u` columns right of a file and `t = y - x`: White's
    wall above the coup de grace's diagonal `ocdg`, that diagonal, its strip (with nothing but
    White's wall from the highest route's diagonal up to 21 under it), the routes' diagonals from
    `lo` 21 apart, their strips, and below the lowest one's strip White's wall. -/
def bgRegion (lo ocdg : Int) (R : Nat) (u t : Int) : Char :=
  if u = 0 then '.'
  else if ocdg < t then 'P'
  else if t = ocdg then '.'
  else if lo + 21 * R < t then seamPat u (t - ocdg + 21)
  else if lo ≤ t ∧ (t - lo) % 21 = 0 then '.'
  else if t < lo then seamPat u (t - lo + 21)
  else seamPat u ((t - lo) % 21)

namespace Grid

/-- The shape of a half's region (`Plan.grid`): the coup de grace's diagonal `ocdg` at least 52
    over the highest of `R + 1` routes' diagonals, which lie 21 apart from `lo` up, and the
    region's bottom above Black's wall and at least six rows under `lo`. -/
structure Shape (G : Grid) (lo ocdg : Int) (R : Nat) : Prop where
  diags : G.diags = ocdg :: progr lo (R + 1)
  ocdg : lo + 21 * R + 52 ≤ ocdg
  yb : G.yb + 3 ≤ G.bottom
  lo : G.bottom + 6 ≤ lo

/-- The seam in a strip between two files, where the diagonal under the strip's lies 21 under
    it: halfway between them, with no parity fix-up. -/
theorem seamRow_eq {G : Grid} {x : Int} {j : Nat} {o : Int}
    (hb : (if j = 0 then o - 21 else G.diags.getD (j + 1) (G.diags.getLastD 0 - 21)) = o - 21)
    (hx : 1 ≤ x) (hx' : x ≤ 6 * (G.nf - 1) + 1) (hu : (x - 1) % 6 ≠ 0) :
    G.seamRow x j o = x + o - (x - 1) % 6 - 7 := by
  have hnf : 6 * G.nf ≤ G.N + 2 := by unfold nf; omega
  have hs : G.strip x = (x - 1) / 6 + 1 := by unfold strip; omega
  unfold seamRow
  simp only [hs]
  rw [hb]
  have h1 : ¬ ((x - 1) / 6 + 1 = 0) := by omega
  have h2 : (x - 1) / 6 + 1 + 1 ≤ G.nf := by omega
  simp only [h1, h2, ↓reduceIte]
  have h3 : isFile G.N (1 + 6 * ((x - 1) / 6 + 1 - 1) + 1 - 1) = true := by
    unfold isFile; simp only [decide_eq_true_eq]; omega
  simp only [h3, ↓reduceIte]
  split <;> omega

/-- A square of a strip, off the files and the diagonals: the strip's pattern (`seamPat`). -/
theorem at0_strip {G : Grid} {x y : Int} {j : Nat} {o : Int}
    (hd : ¬ (G.diags.contains (y - x) = true ∧ G.yb + 3 ≤ y))
    (hh : ¬ (G.diags.headD 0 < y - x))
    (hs : stripOf G.diags (y - x) 0 = some (j, o))
    (hr : G.seamRow x j o = x + o - (x - 1) % 6 - 7)
    (hyb : G.yb + 3 ≤ x + o - (x - 1) % 6 - 7) :
    G.at0 x y = seamPat ((x - 1) % 6) (y - x - o + 21) := by
  unfold at0
  simp only [hd, hh, hs, ↓reduceIte]
  rw [hr]
  unfold seamPat
  rw [ite_eq_right (by omega)]
  by_cases h15 : 15 ≤ y - x - o + 21 + (x - 1) % 6
  · rw [ite_eq_left (by omega), ite_eq_left h15]
    by_cases he : (y - x - o + 21) % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h15]
  by_cases h14 : y - x - o + 21 + (x - 1) % 6 = 14
  · rw [ite_eq_left (by omega), ite_eq_left h14]
    by_cases he : (y - x - o + 21) % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h14]
  by_cases h13 : y - x - o + 21 + (x - 1) % 6 = 13
  · rw [ite_eq_left (by omega), ite_eq_left h13]
    by_cases he : (y - x - o + 21) % 2 = 1
    · rw [ite_eq_left (by omega), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he]
  rw [ite_eq_right (by omega), ite_eq_right h13]

/-- **The region's background, on every row** between its first and last files, from its bottom
    up to the row under the top (`bgRegion`). -/
theorem base_eq {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) {x y : Int}
    (hx : 1 ≤ x) (hx' : x ≤ 6 * (G.nf - 1) + 1) (hy : G.bottom ≤ y) (hy' : y ≤ G.N - 2) :
    G.base x y = bgRegion lo ocdg R ((x - 1) % 6) (y - x) := by
  have hdiags := hG.diags
  have hocdg := hG.ocdg
  have hyb := hG.yb
  have hlo := hG.lo
  have hnf : 6 * G.nf ≤ G.N + 2 := by unfold nf; omega
  unfold base
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold bgRegion
  by_cases hu : (x - 1) % 6 = 0
  · -- a file
    have hf : isFile G.N x = true := by unfold isFile; simp only [decide_eq_true_eq]; omega
    rw [hf, ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left hu]
  have hf : isFile G.N x = false := by unfold isFile; simp only [decide_eq_false_iff_not]; omega
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte, hu]
  have hmem : (ocdg :: progr lo (R + 1)).contains (y - x) = true ↔
      (y - x = ocdg ∨ (lo ≤ y - x ∧ y - x ≤ lo + 21 * R ∧ (y - x - lo) % 21 = 0)) := by
    rw [List.contains_iff_mem, List.mem_cons, mem_progr]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega, by omega⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨((y - x - lo) / 21).toNat, by omega, by omega⟩
  by_cases hab : ocdg < y - x
  · -- above the coup de grace's diagonal
    have hc : ¬ ((ocdg :: progr lo (R + 1)).contains (y - x) = true ∧ G.yb + 3 ≤ y) := by
      rw [hmem]; omega
    unfold at0
    simp only [hdiags, hc, ↓reduceIte, List.headD_cons, hab]
  rw [ite_eq_right hab]
  by_cases hon : y - x = ocdg
  · -- on it
    unfold at0
    rw [ite_eq_left ⟨by rw [hdiags, hmem]; omega, by omega⟩, ite_eq_left hon]
  rw [ite_eq_right hon]
  by_cases hcdg : lo + 21 * R < y - x
  · -- in its strip
    rw [ite_eq_left hcdg]
    have hs : stripOf G.diags (y - x) 0 = some (0, ocdg) := by
      rw [hdiags]; simp only [progr]; rw [stripOf, ite_eq_left (by omega)]
    rw [at0_strip (by rw [hdiags, hmem]; omega) (by rw [hdiags]; simp; omega) hs
      (seamRow_eq (by simp) hx hx' hu) (by omega)]
  rw [ite_eq_right hcdg]
  by_cases hdi : lo ≤ y - x ∧ (y - x - lo) % 21 = 0
  · -- on a route's diagonal
    unfold at0
    rw [ite_eq_left ⟨by rw [hdiags, hmem]; omega, by omega⟩, ite_eq_left hdi]
  rw [ite_eq_right hdi]
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = max 0 ((y - x - lo) / 21 + 1) :=
    ⟨(max 0 ((y - x - lo) / 21 + 1)).toNat, by omega⟩
  have hs : stripOf G.diags (y - x) 0 = some (1 + (R - m), lo + 21 * m) := by
    rw [hdiags]; exact stripOf_cdg (by omega) (by omega) (by omega)
  have hb := below_cdg (ocdg := ocdg) (lo := lo) (hm := (by omega : m ≤ R))
  rw [← hdiags] at hb
  rw [at0_strip (by rw [hdiags, hmem]; omega) (by rw [hdiags]; simp; omega) hs
    (seamRow_eq (by rw [ite_eq_right (by omega)]; exact hb) hx hx' hu)
    (by omega)]
  by_cases hlow : y - x < lo
  · rw [ite_eq_left hlow]
    congr 1
    omega
  · rw [ite_eq_right hlow]
    congr 1
    omega

/-- **The region is periodic** between its first and last files, from its bottom up to the
    row under the top, and from 20 under the lowest route's diagonal up to the highest's. -/
theorem base_periodic {G : Grid} {lo ocdg : Int} {R : Nat} (hG : G.Shape lo ocdg R) {x y : Int}
    (hx : 1 ≤ x) (hx' : x ≤ 6 * (G.nf - 1) + 1) (hy : G.bottom ≤ y) (hy' : y ≤ G.N - 2)
    (ht : lo - 20 ≤ y - x) (ht' : y - x ≤ lo + 21 * R) :
    G.base x y = bg ((x - 1) % 6) ((y - x - lo) % 21) := by
  have hocdg := hG.ocdg
  rw [base_eq hG hx hx' hy hy']
  unfold bgRegion bg
  by_cases hu : (x - 1) % 6 = 0
  · rw [ite_eq_left hu, ite_eq_left hu]
  rw [ite_eq_right hu, ite_eq_right hu, ite_eq_right (show ¬ ocdg < y - x by omega),
    ite_eq_right (show ¬ y - x = ocdg by omega),
    ite_eq_right (show ¬ lo + 21 * (R : Int) < y - x by omega)]
  by_cases hd : lo ≤ y - x ∧ (y - x - lo) % 21 = 0
  · rw [ite_eq_left hd, ite_eq_left hd.2]
  rw [ite_eq_right hd, ite_eq_right (show ¬ (y - x - lo) % 21 = 0 by omega)]
  by_cases hlow : y - x < lo
  · rw [ite_eq_left hlow]; congr 1; omega
  · rw [ite_eq_right hlow]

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
    ((planSide Y0 ctrls terms k).grid N).Shape ((planSide Y0 ctrls terms k).bottom + 12)
      (planSide Y0 ctrls terms k).ocdg R := by
  have ho := planSide_routes_o Y0 ctrls terms k
  rw [hR] at ho
  have htop := planSide_top Y0 ctrls terms k hR
  have hoc := planSide_ocdg Y0 ctrls terms k
  have hb := planSide_bottom Y0 ctrls terms k
  have hc := ctrlOf_bottom k
  refine ⟨?_, by omega, ?_, ?_⟩
  · show (planSide Y0 ctrls terms k).ocdg :: (planSide Y0 ctrls terms k).routes.map (·.o) = _
    rw [ho]
  · show (planSide Y0 ctrls terms k).Y0 - 1 + 3 ≤ (planSide Y0 ctrls terms k).bottom
    have : (planSide Y0 ctrls terms k).Y0 = Y0 := rfl
    omega
  · show (planSide Y0 ctrls terms k).bottom + 6 ≤ _
    omega

/-! ## No piece of the region's background can move

The kernel checks every square of the background near its edges in `y - x`, on two small regions
(`regionCheck1`, `regionCheck0`), the pattern's one period (`bg_stuck`), and White's wall with its
files (`solidCheck`), each as Black's half shows it and turned over with the colours swapped, as
White's half shows it (`f`). Every region `planSide` lays out looks like one of these around each
of its squares, so a piece whose 3 × 3 square shows the background is stuck (`stuck_of_region`). -/

open Rules

/-- The colours swapped in White's half (`f`). -/
def flipC (f : Bool) (c : Char) : Char := if f then swap c else c

/-- The pattern around the square `(u, v)` of its period, as the half `f` shows it: Black's
    (`f = false`), or White's, turned over with the colours swapped. -/
def bgNb (f : Bool) (u v dx dy : Int) : Option Piece :=
  Gadgets.pieceOfChar (flipC f (bg ((u + dx) % 6) ((v + (if f then -dy else dy) - dx) % 21)))

set_option maxRecDepth 10000 in
/-- **No piece of the pattern can move** where the pattern goes on around it: the kernel checks
    each of its 126 squares, in either half. -/
theorem bg_stuck : ∀ f : Bool, ∀ u : Fin 6, ∀ v : Fin 21,
    stuckN (bgNb f ((u : Nat) : Int) ((v : Nat) : Int)) = true := by
  decide +kernel

/-- White's wall where the strip's pattern has `v + u ≤ 12`. -/
theorem seamPat_P {u v : Int} (h : v + u ≤ 12) : seamPat u v = 'P' := by
  unfold seamPat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The region's background around a square `u` right of a file at `t = y - x` (in the half's
    own frame), as the half `f` shows it. -/
def regionNb (f : Bool) (lo ocdg : Int) (R : Nat) (u t dx dy : Int) : Option Piece :=
  Gadgets.pieceOfChar (flipC f (bgRegion lo ocdg R ((u + dx) % 6) (t + (if f then -dy else dy) - dx)))

/-- White's wall and the files, as the half `f` shows them. -/
def solidNb (f : Bool) (u dx _dy : Int) : Option Piece :=
  Gadgets.pieceOfChar (flipC f (if (u + dx) % 6 = 0 then '.' else 'P'))

set_option maxRecDepth 100000 in
/-- **No piece moves near the region's edges in `y - x`**, on a region with two routes'
    diagonals (`lo = 0`, the coup de grace's diagonal at 73): the kernel checks every square from
    27 under the lowest diagonal to 5 over the coup de grace's, in either half. -/
theorem regionCheck1 : ∀ f : Bool, ∀ u : Fin 6, ∀ w : Fin 106,
    stuckN (regionNb f 0 73 1 ((u : Nat) : Int) (((w : Nat) : Int) - 27)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- …and with one route's diagonal (the coup de grace's at 52), up to 32 over it. -/
theorem regionCheck0 : ∀ f : Bool, ∀ u : Fin 6, ∀ w : Fin 60,
    stuckN (regionNb f 0 52 0 ((u : Nat) : Int) (((w : Nat) : Int) - 27)) = true := by
  decide +kernel

/-- …and in White's wall with its files. -/
theorem solidCheck : ∀ f : Bool, ∀ u : Fin 6, stuckN (solidNb f ((u : Nat) : Int)) = true := by
  decide

/-- The pattern's own diagonal and strips, from 20 under the lowest diagonal up to the highest. -/
theorem bgRegion_band {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) {u t : Int}
    (ht : lo - 20 ≤ t) (ht' : t ≤ lo + 21 * R) :
    bgRegion lo ocdg R u t = bg u ((t - lo) % 21) := by
  unfold bgRegion bg
  by_cases hu : u = 0
  · rw [ite_eq_left hu, ite_eq_left hu]
  rw [ite_eq_right hu, ite_eq_right hu, ite_eq_right (show ¬ ocdg < t by omega),
    ite_eq_right (show ¬ t = ocdg by omega), ite_eq_right (show ¬ lo + 21 * (R : Int) < t by omega)]
  by_cases hd : lo ≤ t ∧ (t - lo) % 21 = 0
  · rw [ite_eq_left hd, ite_eq_left hd.2]
  rw [ite_eq_right hd, ite_eq_right (show ¬ (t - lo) % 21 = 0 by omega)]
  by_cases hlow : t < lo
  · rw [ite_eq_left hlow]; congr 1; omega
  · rw [ite_eq_right hlow]

/-- Where the region is White's wall and the files. -/
theorem bgRegion_solid {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) {u t : Int}
    (hu : 0 ≤ u ∧ u < 6)
    (ht : t < lo - 20 ∨ (lo + 21 * R < t ∧ t ≤ ocdg - 15) ∨ ocdg < t) :
    bgRegion lo ocdg R u t = if u = 0 then '.' else 'P' := by
  unfold bgRegion
  repeat' split
  all_goals first | rfl | omega | exact seamPat_P (by omega)

/-- Near the lowest diagonal, a region with two routes' diagonals or more looks like the one
    `regionCheck1` checks. -/
theorem bgRegion_low {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) (hR : 1 ≤ R)
    {u t : Int} (ht : t ≤ lo + 20) : bgRegion lo ocdg R u t = bgRegion 0 73 1 u (t - lo) := by
  unfold bgRegion
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- …and so does a region with one, up to 32 over it, like the one `regionCheck0` checks. -/
theorem bgRegion_low0 {lo ocdg : Int} (hocdg : lo + 52 ≤ ocdg) {u t : Int} (hu : 0 ≤ u ∧ u < 6)
    (ht : t ≤ lo + 32) : bgRegion lo ocdg 0 u t = bgRegion 0 52 0 u (t - lo) := by
  unfold bgRegion
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) |
    (rw [seamPat_P (by omega), seamPat_P (by omega)])

/-- Near the highest diagonal, a region looks like `regionCheck1`'s near its higher one. -/
theorem bgRegion_top {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) (hR : 1 ≤ R)
    {u t : Int} (hu : 0 ≤ u ∧ u < 6) (ht : lo + 21 * R - 20 ≤ t) (ht' : t ≤ lo + 21 * R + 32) :
    bgRegion lo ocdg R u t = bgRegion 0 73 1 u (t - lo - 21 * ((R : Int) - 1)) := by
  unfold bgRegion
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) |
    (rw [seamPat_P (by omega), seamPat_P (by omega)])

/-- Near the coup de grace's diagonal, a region looks like `regionCheck1`'s near its own. -/
theorem bgRegion_cdg {lo ocdg : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg) {u t : Int}
    (ht : ocdg - 30 ≤ t) : bgRegion lo ocdg R u t = bgRegion 0 73 1 u (t - ocdg + 73) := by
  unfold bgRegion
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- **No piece of the region's background can move**: a piece whose 3 × 3 square shows the
    background (`bgRegion`) around it, `u` right of a file at `t = y - x` of its half's frame,
    as the half `f` shows it, is stuck, on any board, for every region `planSide` lays out. -/
theorem stuck_of_region (V : Variant) (f : Bool) {p : Position} {s : Sq} {lo ocdg : Int} {R : Nat}
    (hocdg : lo + 21 * R + 52 ≤ ocdg) {t : Int}
    (hb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      p.board (s.1 + dx, s.2 + dy) = regionNb f lo ocdg R ((s.1 - 1) % 6) t dx dy)
    {pc : Piece} (hs : p.board s = some pc) : V.Stuck p s pc := by
  apply stuck_of_stuckN V hs
  rw [stuckN_congr hb]
  have hu0 : 0 ≤ (s.1 - 1) % 6 ∧ (s.1 - 1) % 6 < 6 := by omega
  have hdy : ∀ dy : Int, -1 ≤ dy → dy ≤ 1 →
      -1 ≤ (if f then -dy else dy) ∧ (if f then -dy else dy) ≤ 1 := by
    intro dy h1 h2; cases f <;> simp <;> omega
  -- the square's neighbours, as a checked region's or White's wall
  have to (lo' ocdg' : Int) (R' : Nat) (w : Int)
      (e : ∀ dx e : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ e → e ≤ 1 →
        bgRegion lo ocdg R (((s.1 - 1) % 6 + dx) % 6) (t + e - dx) =
          bgRegion lo' ocdg' R' (((s.1 - 1) % 6 + dx) % 6) (w + e - dx))
      (hc : stuckN (regionNb f lo' ocdg' R' ((s.1 - 1) % 6) w) = true) :
      stuckN (regionNb f lo ocdg R ((s.1 - 1) % 6) t) = true := by
    refine Eq.trans (stuckN_congr fun dx dy h1 h2 h3 h4 => ?_) hc
    unfold regionNb
    rw [e dx _ h1 h2 (hdy dy h3 h4).1 (hdy dy h3 h4).2]
  have fin6 : (((((s.1 - 1) % 6).toNat : Nat) : Int)) = (s.1 - 1) % 6 := by omega
  have chk1 (w : Int) (h1 : -27 ≤ w) (h2 : w < 79) :
      stuckN (regionNb f 0 73 1 ((s.1 - 1) % 6) w) = true := by
    have := regionCheck1 f ⟨((s.1 - 1) % 6).toNat, by omega⟩ ⟨(w + 27).toNat, by omega⟩
    simp only [fin6] at this
    rwa [show (((w + 27).toNat : Nat) : Int) - 27 = w by omega] at this
  have chk0 (w : Int) (h1 : -27 ≤ w) (h2 : w < 33) :
      stuckN (regionNb f 0 52 0 ((s.1 - 1) % 6) w) = true := by
    have := regionCheck0 f ⟨((s.1 - 1) % 6).toNat, by omega⟩ ⟨(w + 27).toNat, by omega⟩
    simp only [fin6] at this
    rwa [show (((w + 27).toNat : Nat) : Int) - 27 = w by omega] at this
  have solid (hsol : ∀ dx e : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ e → e ≤ 1 →
      t + e - dx < lo - 20 ∨ (lo + 21 * R < t + e - dx ∧ t + e - dx ≤ ocdg - 15) ∨
        ocdg < t + e - dx) :
      stuckN (regionNb f lo ocdg R ((s.1 - 1) % 6) t) = true := by
    have := solidCheck f ⟨((s.1 - 1) % 6).toNat, by omega⟩
    simp only [fin6] at this
    refine Eq.trans (stuckN_congr fun dx dy h1 h2 h3 h4 => ?_) this
    unfold regionNb solidNb
    rw [bgRegion_solid hocdg (by omega)
      (hsol dx _ h1 h2 (hdy dy h3 h4).1 (hdy dy h3 h4).2)]
  -- the cases, by `t`
  by_cases ha : t ≤ lo - 24
  · exact solid fun dx e _ _ _ _ => by omega
  by_cases hi : ocdg + 3 < t
  · exact solid fun dx e _ _ _ _ => by omega
  by_cases hc : ocdg - 16 ≤ t
  · exact to 0 73 1 (t - ocdg + 73)
      (fun dx e _ _ _ _ => by rw [bgRegion_cdg hocdg (by omega)]; congr 1; omega)
      (chk1 _ (by omega) (by omega))
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    by_cases hl : t ≤ lo + 30
    · exact to 0 52 0 (t - lo)
        (fun dx e _ _ _ _ => by rw [bgRegion_low0 (by omega) (by omega) (by omega)]; congr 1; omega)
        (chk0 _ (by omega) (by omega))
    · exact solid fun dx e _ _ _ _ => by omega
  by_cases hl : t ≤ lo + 10
  · exact to 0 73 1 (t - lo)
      (fun dx e _ _ _ _ => by rw [bgRegion_low hocdg hR (by omega)]; congr 1; omega)
      (chk1 _ (by omega) (by omega))
  by_cases hb' : t < lo + 21 * R - 10
  · -- the band: the pattern
    have h := bg_stuck f ⟨((s.1 - 1) % 6).toNat, by omega⟩ ⟨((t - lo) % 21).toNat, by omega⟩
    refine Eq.trans (stuckN_congr fun dx dy h1 h2 h3 h4 => ?_) h
    have := hdy dy h3 h4
    unfold regionNb bgNb
    rw [bgRegion_band hocdg (by omega) (by omega)]
    congr 3 <;> simp only [] <;> omega
  by_cases ht : t ≤ lo + 21 * R + 30
  · exact to 0 73 1 (t - lo - 21 * ((R : Int) - 1))
      (fun dx e _ _ _ _ => by
        rw [bgRegion_top hocdg hR (by omega) (by omega) (by omega)]; congr 1; omega)
      (chk1 _ (by omega) (by omega))
  exact solid fun dx e _ _ _ _ => by omega

/-- **A piece of the region is stuck** where the board shows the region's background (`G.base`)
    on the 3 × 3 square around it, inside the region (between its first and last files, from its
    bottom up to the row under the top): in Black's half as it stands (`f = false`, `n` unused),
    in White's turned over with the colours swapped (`f = true`, its frame's row `n - y`). -/
theorem stuck_of_base (V : Variant) (f : Bool) {G : Grid} {lo ocdg : Int} {R : Nat}
    (hG : G.Shape lo ocdg R) {p : Position} {s : Sq} {n : Int}
    (hx : 2 ≤ s.1) (hx' : s.1 ≤ 6 * (G.nf - 1))
    (hy : G.bottom + 1 ≤ (if f then n - s.2 else s.2))
    (hy' : (if f then n - s.2 else s.2) ≤ G.N - 3)
    (hb : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      p.board (s.1 + dx, s.2 + dy) = Gadgets.pieceOfChar
        (flipC f (G.base (s.1 + dx) (if f then n - (s.2 + dy) else s.2 + dy))))
    {pc : Piece} (hs : p.board s = some pc) : V.Stuck p s pc := by
  refine stuck_of_region V f hG.ocdg (t := (if f then n - s.2 else s.2) - s.1) (fun dx dy h1 h2 h3 h4 => ?_) hs
  rw [hb dx dy h1 h2 h3 h4]
  unfold regionNb
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy hy' ⊢
    rw [Grid.base_eq hG (by omega) (by omega) (by omega) (by omega)]
    congr 3 <;> omega
  · simp only [↓reduceIte] at hy hy' ⊢
    rw [Grid.base_eq hG (by omega) (by omega) (by omega) (by omega)]
    congr 3 <;> omega

end LatticeChess.Instance

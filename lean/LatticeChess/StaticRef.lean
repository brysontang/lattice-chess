/-
  Lattice Chess N×N — The static lemma's reference pictures
  =========================================================
  Each kind of place on a QBF's board (`Instance.lean`) looks, around itself, like one small
  picture, whatever the QBF: a route's island with its gate and cap, a clause island, a strict
  crossing, an island on the coup de grace's diagonal, White's wall with its files, the region's
  background with the band. This file draws each picture, relative to its anchor, and checks in
  the kernel that no piece of it can move (`stuckN`), in either half (`f`: Black's as it stands,
  White's turned over with the colours swapped). `Static.lean` shows that the board matches the
  pictures.

  A picture is a function from a square to its letter, `'#'` for a square off the board, which
  `stuckN` reads as a pawn of the piece's own colour (`stuck_of_stuckN_edge`).
-/
import LatticeChess.Static

namespace LatticeChess.Instance

open LatticeChess.Rules

/-! ## Pictures and how `stuckN` reads them -/

/-- A picture's letter as a piece: `'#'` is off the board, a pawn of colour `c`. -/
def pieceIn (c : Color) (ch : Char) : Option Piece :=
  if ch = '#' then some ⟨c, .P⟩ else Gadgets.pieceOfChar ch

/-- The 3 × 3 square around `(cx, cy)` of a picture, as the half `f` shows it: Black's as it
    stands, White's turned over (`dy` reversed) with the colours swapped. -/
def picNb (f : Bool) (pic : Int → Int → Char) (cx cy dx dy : Int) : Option Piece :=
  pieceIn (((Gadgets.pieceOfChar (flipC f (pic cx cy))).map (·.color)).getD .white)
    (flipC f (pic (cx + dx) (cy + if f then -dy else dy)))

/-- The model region: `bgRegion 0 73 1`, the routes' diagonals at 0 and 21 and the coup de
    grace's at 73, at `u` columns right of a file and `t = y - x`. -/
def mbg (u t : Int) : Char := bgRegion 0 73 1 (u % 6) t

/-! ## White's wall -/

/-- The patterns a file shows on three squares, from the bottom, in White's wall: empty, its
    bottom end on a bishop, the band's or a cap's lower end and its bishop, the top row. -/
def fileCols : List String := ["...", "..P", ".PP", "PPP", "PPB", "PB.", "B..", "P..", ".P#"]

/-- **White's wall with its files** around a square `u` right of a file: White's pawns but on
    the file, which shows `fc` from the bottom; off the board to the left (`L`), to the right
    (`R`) or above (`T`). -/
def gsPic (u : Int) (fc : String) (L R T : Bool) (dx dy : Int) : Char :=
  if (L ∧ dx = -1) ∨ (R ∧ dx = 1) ∨ (T ∧ dy = 1) then '#'
  else if (u + dx) % 6 = 0 then fc.toList.getD (dy + 1).toNat '.' else 'P'

set_option maxRecDepth 10000 in
/-- No piece of White's wall can move, whatever its file shows, at the board's edges too. -/
theorem gs_stuck : ∀ f : Bool, ∀ u : Fin 6, ∀ fc ∈ fileCols, ∀ L R T : Bool,
    stuckN (picNb f (gsPic ((u : Nat) : Int) fc L R T) 0 0) = true := by
  decide +kernel

/-- The seam outside the controllers: White's wall over Black's, at the board's right edge
    (`R`) too. -/
def seamPic (R : Bool) (dx dy : Int) : Char :=
  if R ∧ dx = 1 then '#' else if dy < 0 then 'p' else 'P'

theorem seam_stuck : ∀ f R : Bool, stuckN (picNb f (seamPic R) 0 0) = true := by
  decide +kernel

/-! ## The region's background with the band -/

/-- **The region with the band**: `bgRegion`, but a banded file (`banded`) is White's wall from
    four over the highest route's diagonal up to 15 under the coup de grace's, where it ends on
    a bishop; and the coup de grace's diagonal is White's wall right of the king (`kray`). -/
def bandRegion (lo ocdg : Int) (R : Nat) (banded kray : Bool) (u t : Int) : Char :=
  if u = 0 then
    (if banded ∧ lo + 21 * R + 4 ≤ t ∧ t ≤ ocdg - 15 then 'P'
     else if banded ∧ t = ocdg - 14 then 'B' else '.')
  else if kray ∧ t = ocdg then 'P'
  else bgRegion lo ocdg R u t

/-- The region with the band around a square `u` right of a file at `t = y - x`, as the half
    `f` shows it. -/
def bandNb (f : Bool) (lo ocdg : Int) (R : Nat) (banded kray : Bool) (u t dx dy : Int) :
    Option Piece :=
  Gadgets.pieceOfChar
    (flipC f (bandRegion lo ocdg R banded kray ((u + dx) % 6) (t + (if f then -dy else dy) - dx)))

set_option maxRecDepth 100000 in
/-- **No piece of the region with the band can move**, on the model region (`lo = 0`, the coup
    de grace's diagonal at 73), from 27 under the lower diagonal to 5 over the coup de grace's,
    banded or not, in either half. -/
theorem bandCheck : ∀ f banded kray : Bool, ∀ u : Fin 6, ∀ w : Fin 106,
    stuckN (bandNb f 0 73 1 banded kray ((u : Nat) : Int) (((w : Nat) : Int) - 27)) = true := by
  decide +kernel

/-! ## Islands, gates and crossings -/

/-- A route's island gate and the cap over it: the file White's wall from the island up to a
    bishop `ct` over it. -/
def capPic (ct : Int) (dx dy : Int) : Option Char :=
  islandGate.cell dx dy <|>
    (if dx = 0 ∧ 1 ≤ dy ∧ dy ≤ ct then some (if dy = ct then 'B' else 'P') else none)

/-- **A route's island under the highest** (anchor: the island): its gate, the cap up to a
    bishop seven over it, the staircase left of the file on and under the diagonal, and the
    region's pattern around. -/
def riPic (dx dy : Int) : Char :=
  (capPic 7 dx dy).getD
    (if dx < 0 ∧ dx % 6 ≠ 0 ∧ dy - dx ≤ 0 then 'P'
     else (islandP.cell dx dy).getD (mbg dx (dy - dx)))

set_option maxRecDepth 100000 in
theorem ri_stuck : ∀ f : Bool, ∀ i : Fin 9, ∀ j : Fin 13,
    stuckN (picNb f riPic (((i : Nat) : Int) - 4) (((j : Nat) : Int) - 4)) = true := by
  decide +kernel

/-- **The highest route's island**: its gate, the file White's wall from the island up (the cap
    and the band over it), the staircase left of the file on and under the diagonal, White's
    wall over the diagonal. -/
def ritPic (dx dy : Int) : Char :=
  ((if dx = 0 ∧ 4 ≤ dy then some 'P' else none) <|> capPic 1000 dx dy).getD
    (if dx < 0 ∧ dx % 6 ≠ 0 ∧ dy - dx ≤ 0 then 'P'
     else (islandP.cell dx dy).getD (mbg dx (dy - dx + 21)))

set_option maxRecDepth 100000 in
theorem rit_stuck : ∀ f : Bool, ∀ i : Fin 9, ∀ j : Fin 9,
    stuckN (picNb f ritPic (((i : Nat) : Int) - 4) (((j : Nat) : Int) - 4)) = true := by
  decide +kernel

/-- **A clause island**, on a route's diagonal under the highest (`w0 = 0`) or on the highest
    (`w0 = 21`): the island patch on the region's pattern. -/
def ciPic (w0 : Int) (dx dy : Int) : Char := (islandP.cell dx dy).getD (mbg dx (w0 + dy - dx))

set_option maxRecDepth 100000 in
theorem ci_stuck : ∀ f : Bool, ∀ w0 ∈ [(0 : Int), 21], ∀ i : Fin 7, ∀ j : Fin 7,
    stuckN (picNb f (ciPic w0) (((i : Nat) : Int) - 3) (((j : Nat) : Int) - 3)) = true := by
  decide +kernel

/-- **A strict crossing** of a clock's file with a route's diagonal under the highest (`w0 = 0`)
    or the highest (`w0 = 21`). -/
def scPic (w0 : Int) (dx dy : Int) : Char := (strictP.cell dx dy).getD (mbg dx (w0 + dy - dx))

set_option maxRecDepth 100000 in
theorem sc_stuck : ∀ f : Bool, ∀ w0 ∈ [(0 : Int), 21], ∀ i : Fin 9, ∀ j : Fin 9,
    stuckN (picNb f (scPic w0) (((i : Nat) : Int) - 4) (((j : Nat) : Int) - 4)) = true := by
  decide +kernel

/-- **An island on the coup de grace's diagonal**, a clock's or a turn's. -/
def kiPic (dx dy : Int) : Char := (islandP.cell dx dy).getD (mbg dx (73 + dy - dx))

set_option maxRecDepth 100000 in
theorem ki_stuck : ∀ f : Bool, ∀ i : Fin 7, ∀ j : Fin 7,
    stuckN (picNb f kiPic (((i : Nat) : Int) - 3) (((j : Nat) : Int) - 3)) = true := by
  decide +kernel

/-! ## The altars, the king, the left edge and the top edge -/

/-- The bishops under an altar's exit: under its first five squares. -/
def alBs : List (Int × Int) := [(-1, 0), (-2, 1), (-3, 2), (-4, 3), (-5, 4)]

/-- **An altar** (anchor: A, on a clause file, `dA` over the highest route's diagonal), for terms
    of three literals or four (`k4`): the turn at its corner Z, the pawn under it, the altar's
    patch, the bishops under the exit, the exit, the clause file's band from A up, the turn file's
    band up to a bishop under Z, and the coup de grace's strip around. -/
def alPic (k4 : Bool) (dx dy : Int) : Char :=
  (turnP.cell (dx + 6) (dy - 6) <|> (if dx = -6 ∧ dy = 4 then some 'P' else none) <|>
    (if k4 then altar4 else altar3).cell dx dy <|>
    (if alBs.contains (dx, dy) then some 'B' else none) <|>
    (if 1 ≤ -dx ∧ -dx ≤ 6 ∧ dy = -dx then some '.' else none) <|>
    (if dx = 0 ∧ 1 ≤ dy then some 'P' else none) <|>
    (if dx = -6 ∧ dy ≤ 4 then some 'P' else if dx = -6 ∧ dy = 5 then some 'B' else none)).getD
    (mbg dx (37 + dy - dx))

/-- The altar's centres: around A, and up the turn file to Z and past it. -/
def alCenters : List (Int × Int) :=
  ((List.range 14).flatMap fun (i : Nat) => (List.range 11).map fun (j : Nat) =>
    ((i : Int) - 9, (j : Int) - 5)) ++
  ((List.range 8).flatMap fun (i : Nat) => (List.range 9).map fun (j : Nat) =>
    ((i : Int) - 9, (j : Int) + 6))

set_option maxRecDepth 100000 in
theorem al_stuck : ∀ f k4 : Bool, ∀ c ∈ alCenters, stuckN (picNb f (alPic k4) c.1 c.2) = true := by
  decide +kernel

/-- **White's king** (anchor: the king, at the coup de grace's top end), with the board's top
    row `dyTop` over it (2 or 3): the king's corner, where every piece but the king is stuck; the
    coup de grace's diagonal White's wall from the king on (but on the files), the last turn's
    island four down and to the left, the top edge's fix at the diagonal's end, and the coup de
    grace's strip around. -/
def kgPic (dyTop : Int) (dx dy : Int) : Char :=
  if dyTop < dy then '#'
  else
    (cdgCorner.cell dx dy <|>
      (if dx = 0 ∧ dy = 0 then some 'K'
       else if 0 ≤ dx ∧ dy = dx ∧ (dx + 4) % 6 ≠ 0 then some 'P' else none) <|>
      islandP.cell (dx + 4) (dy + 4)).getD
      (if dy = dyTop then 'P'
       else if dy = dyTop - 1 ∧ dx = dyTop + 1 then 'P'
       else mbg (dx + 4) (73 + dy - dx))

set_option maxRecDepth 100000 in
theorem kg_stuck : ∀ f : Bool, ∀ dyTop ∈ [(2 : Int), 3], ∀ i : Fin 14, ∀ j : Fin 12,
    ((j : Nat) : Int) - 8 ≤ dyTop → ((i : Nat) ≠ 8 ∨ (j : Nat) ≠ 8) →
    stuckN (picNb f (kgPic dyTop) (((i : Nat) : Int) - 8) (((j : Nat) : Int) - 8)) = true := by
  decide +kernel

/-- **The board's left edge at the coup de grace's strip**, on the model region (`t = y - x`):
    off the board left of column 0; column 0's seam two rows higher than the pattern's; file 1's
    band ending on a bishop two rows later. -/
def lePic (x y : Int) : Char :=
  if x < 0 then '#'
  else if x = 0 then
    (if y = 73 then '.' else if 73 < y then 'P'
     else if 64 ≤ y ∧ (73 - y) % 2 = 1 then 'p' else 'P')
  else if x = 1 then
    (if 25 ≤ y - 1 ∧ y - 1 ≤ 60 then 'P' else if y - 1 = 61 then 'B' else '.')
  else mbg (x - 1) (y - x)

set_option maxRecDepth 100000 in
theorem le_stuck : ∀ f : Bool, ∀ i : Fin 3, ∀ w : Fin 20,
    stuckN (picNb f lePic ((i : Nat) : Int) (57 + (w : Nat) + (i : Nat))) = true := by
  decide +kernel

/-- The model region's top edge, column `u` right of a file whose top square has
    `T = N - 1 - x`, `j` rows down from the top (`j < 0` off the board): the band on every file,
    the top row White's but for its fixes (`Grid.fixes`): a black pawn beyond a diagonal's end
    where it cannot move, else a white pawn defended from beside the end, and a black bishop
    over a file with black pawns beside its top. -/
def teCell (u T j : Int) : Char :=
  let bg' (u t : Int) : Char := bgRegion 0 73 1 (u % 6) t
  let isDiag (o : Int) : Bool := o = 0 || o = 21 || o = 73
  let cond (uc o : Int) : Bool :=
    bg' uc (o - 1) ≠ '.' && (bg' (uc + 1) (o - 2) = 'p' || bg' (uc + 1) (o - 2) = '.')
  if j < 0 then '#'
  else if j = 0 then
    (if isDiag T && cond u T then 'p'
     else if u % 6 = 0 ∧ bg' 5 T = 'p' ∧ bg' 1 (T - 2) = 'p' then 'b' else 'P')
  else if u % 6 = 0 ∧ 25 ≤ T - j ∧ T - j ≤ 58 then 'P'
  else if u % 6 = 0 ∧ T - j = 59 then 'B'
  else if j = 1 && isDiag (T + 1) && !cond (u - 1) (T + 1) then 'P'
  else bg' u (T - j)

/-- The top edge around a square `u0` right of a file, with `T0` and `j0` as in `teCell`. -/
def tePic (u0 T0 j0 : Int) (dx dy : Int) : Char := teCell (u0 + dx) (T0 - dx) (j0 - dy)

set_option maxRecDepth 100000 in
theorem te_stuck : ∀ f : Bool, ∀ u : Fin 6, ∀ w : Fin 106, ∀ j : Fin 3,
    stuckN (picNb f (tePic ((u : Nat) : Int) (((w : Nat) : Int) - 27) ((j : Nat) : Int)) 0 0) =
      true := by
  decide +kernel

end LatticeChess.Instance

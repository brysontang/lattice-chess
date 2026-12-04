/-
  Lattice Chess N×N — The board of a QBF
  ======================================
  The position `buildInstance` (scripts/gadgets/instance.mjs) builds for a QBF, as Lean
  functions of the square. The board is two halves that meet at a seam, each built in its own
  frame from its layout (`planSide`): Black's attack above the seam as it stands, White's below
  it turned upside down with the colours swapped (`QBFBoard.cell`). A half (`Half.cell`, `buildSide`)
  is painted in steps, each over the one before:
  - the crossing region of files and literal diagonals (`Grid`, `buildGrid` in crossing.mjs),
    with its islands and strict crossings;
  - the controllers side by side on the seam (`ctrlMapAt`, `controllerMap`), each with the route
    of its clock that comes up into this half (`blackRouteAt`, `whiteRouteAt`, clockroute.mjs);
  - each route's file from its stop up into the region, the staircase of White's wall left of
    it, and its cap and gate over its island (entry.mjs);
  - the band between the literal diagonals and the coup de grace, the clauses' altars and the
    turns of their exits (clausemate.mjs), and White's king at the end of the coup de grace
    (cdg.mjs).

  Here each step is a function of the square that falls back on the step before. Where the
  script reads what it has painted so far (the region's top edge, how far up a route's cap goes,
  which squares under an altar's exit become bishops), the half records the answer, computed
  from the steps before (`Grid.fixes`, `capsOf`, `bsOf`).

  `lake exe boardcheck` compares the board with the script's, square by square, for the QBFs
  that `scripts/gadgets/export-boardcheck.mjs` exports.
-/
import LatticeChess.RaceSpec
import LatticeChess.Gadgets

namespace LatticeChess.Instance

open LatticeChess.Race (Side specOf kOf ownerOf)
open LatticeChess.G3 (CNF)

/-! ## Pictures and patches -/

/-- The colours swapped (`swap` in instance.mjs): White's pieces (uppercase) and Black's
    (lowercase) trade places, an empty square stays empty. -/
def swap (c : Char) : Char :=
  if c = '.' then '.' else if c.isUpper then c.toLower else c.toUpper

/-- Changes to a picture relative to a point, `(dx, dy, piece)`, applied in order: a later
    entry for the same square would win (none of the patches here has two). `r` bounds `|dx|`
    and `|dy|`. -/
structure Patch where
  cells : List (Int × Int × Char)
  r : Nat

def Patch.of (cells : List (Int × Int × Char)) : Patch :=
  ⟨cells, cells.foldl (fun m c => max m (max c.1.natAbs c.2.1.natAbs)) 0⟩

/-- What the patch puts `(dx, dy)` from its point, if anything. -/
def Patch.cell (p : Patch) (dx dy : Int) : Option Char :=
  if p.r < dx.natAbs ∨ p.r < dy.natAbs then none
  else p.cells.foldl (fun acc c => if c.1 = dx ∧ c.2.1 = dy then some c.2.2 else acc) none

/-- The patch pasted at each of `pts` in turn: what the last one that reaches `(x, y)` puts
    there. -/
def Patch.cellAny (p : Patch) (pts : List (Int × Int)) (x y : Int) : Option Char :=
  pts.foldl (fun acc q => (p.cell (x - q.1) (y - q.2)) <|> acc) none

/-- Single squares written in turn: what the last write to `(x, y)` put there. -/
def lastWrite (w : List (Int × Int × Char)) (x y : Int) : Option Char :=
  w.foldl (fun acc c => if c.1 = x ∧ c.2.1 = y then some c.2.2 else acc) none

/-! ## The gadgets' patches (as the scripts list them) -/

/-- The island patch (`ISLAND` in crossing.mjs), relative to the crossing. -/
def islandP : Patch := .of [
    (-2, 2, 'R'), (1, 2, '.'), (-2, 1, 'R'), (-2, 0, 'R'), (1, -1, 'p'), (2, -1, '.'),
    (2, -2, '.')]

/-- The strict patch (`STRICT` in crossing.mjs): a crossing where no queen steps across. -/
def strictP : Patch := .of [
    (2, -3, 'P'), (3, -3, 'B'), (-3, -2, '.'), (1, -2, 'P'), (2, -2, 'B'), (3, -2, '.'),
    (2, -1, '.'), (-3, 0, 'B'), (1, 2, '.')]

/-- The island's gate on the staircase (`ISLAND_GATE` in entry.mjs), relative to the island. -/
def islandGate : Patch := .of [
    (-3, 3, 'B'), (-2, 3, 'P'), (-1, 3, 'B'), (0, 3, 'P'), (1, 3, 'R'), (2, 3, 'P'),
    (-3, 2, 'P'), (-2, 2, 'P'), (-1, 2, 'p'), (0, 2, 'P'), (1, 2, 'P'), (3, 2, 'p'),
    (-3, 1, 'P'), (-2, 1, '.'), (-1, 1, 'p'), (0, 1, '.'), (2, 1, 'p'), (3, 1, 'P'),
    (-3, 0, 'P'), (-2, 0, 'p'), (-1, 0, 'P'), (1, 0, 'p'), (2, 0, 'p'), (3, 0, 'b'),
    (-3, -1, '.'), (-2, -1, 'P'), (-1, -1, 'p'), (1, -1, 'p'), (2, -1, 'b'), (3, -1, '.'),
    (-3, -2, 'B'), (-2, -2, '.'), (-1, -2, 'P'), (1, -2, 'p'), (2, -2, '.'), (3, -2, 'p'),
    (-3, -3, 'R'), (-2, -3, 'B'), (-1, -3, 'P'), (1, -3, 'P'), (2, -3, 'b'), (3, -3, 'P')]

/-- The king's corner of the coup de grace (`CDG_CORNER` in cdg.mjs), relative to the king. -/
def cdgCorner : Patch := .of [
    (-3, -2, '.'), (0, -2, '.'), (-3, -1, '.'), (0, -1, 'P'), (-2, 0, 'p'), (-1, 0, 'B'),
    (1, 0, 'P'), (-2, 1, 'B'), (0, 1, 'R'), (-2, 2, 'R')]

/-- The three-queen file altar (`ALTAR_PATCH` in clausemate.mjs), relative to A. -/
def altar3 : Patch := .of [
    (-2, -4, 'R'), (2, -4, 'B'), (-3, -3, 'B'), (-2, -3, 'B'), (2, -3, 'R'), (3, -3, 'R'),
    (-3, -2, 'B'), (3, -2, 'B'), (-3, -1, 'B'), (-2, -1, 'B'), (2, -1, 'B'), (3, -1, 'B'),
    (-4, 0, 'R'), (-3, 0, 'R'), (-2, 0, 'R'), (-1, 0, 'P'), (0, 0, 'P'), (3, 0, 'B'),
    (-5, 1, 'B'), (-4, 1, 'B'), (-3, 1, 'R'), (-1, 1, 'P'), (0, 1, 'B'), (2, 1, 'B'),
    (3, 1, 'B'), (-6, 2, 'R'), (-5, 2, 'R'), (-2, 2, 'R'), (-1, 2, 'B'), (1, 2, 'R'),
    (2, 2, 'R'), (-6, 3, 'R'), (-2, 3, 'B'), (0, 3, 'B'), (1, 3, 'B'), (-6, 4, 'B'),
    (-3, 4, 'B'), (-2, 4, 'R'), (-1, 4, 'B'), (0, 4, 'B')]

/-- The four-queen file altar (`ALTAR4_PATCH` in clausemate.mjs), relative to A. -/
def altar4 : Patch := .of [
    (-2, -4, 'R'), (2, -4, 'R'), (-3, -3, 'B'), (3, -3, 'B'), (3, -2, '.'), (3, -1, 'B'),
    (-4, 0, 'B'), (-3, 0, 'B'), (-2, 0, 'R'), (-1, 0, 'P'), (0, 0, 'P'), (3, 0, '.'),
    (-5, 1, 'R'), (-4, 1, 'B'), (-3, 1, 'R'), (-2, 1, 'P'), (-1, 1, 'B'), (3, 1, '.'),
    (-6, 2, 'R'), (-5, 2, 'B'), (-2, 2, 'R'), (-1, 2, 'B'), (1, 2, 'B'), (-6, 3, 'B'),
    (-2, 3, 'B'), (1, 3, 'B'), (-6, 4, 'B'), (-5, 4, 'B'), (-2, 4, '.')]

/-- The turn from an altar's exit into its file (`TURN_PATCH` in clausemate.mjs), relative to its corner Z. -/
def turnP : Patch := .of [
    (0, -3, 'R'), (-1, -3, 'B'), (3, -2, 'B'), (-1, -2, 'B'), (-2, -2, 'R'), (2, -1, 'B'),
    (-1, -1, 'R'), (-2, -1, 'B'), (2, 0, '.'), (2, 2, 'B'), (-2, 2, 'B'), (2, 3, '.'),
    (-2, 3, '.'), (2, 4, 'B'), (-2, 4, '.'), (2, 5, 'B'), (2, 6, 'R'), (-2, 6, 'R'),
    (2, 7, 'R'), (-2, 7, 'B')]

/-- The delay line's entry (`CLOCK_LINE.entry[0]` in clockroute.mjs), for SB on an even x, relative to SB. -/
def lineEntry0 : Patch := .of [
    (1, -1, '.'), (2, -1, 'P'), (3, -1, '.'), (1, 0, '.'), (2, 0, 'p'), (5, 0, 'B'),
    (2, 1, 'p'), (3, 1, '.'), (-1, 2, 'R')]

/-- The delay line's entry for SB on an odd x (`CLOCK_LINE.entry[1]`). -/
def lineEntry1 : Patch := .of [
    (1, -3, 'B'), (2, -3, 'P'), (3, -3, 'B'), (1, -2, '.'), (2, -2, 'P'), (3, -2, '.'),
    (4, -2, 'P'), (1, -1, '.'), (2, -1, 'P'), (3, -1, '.'), (4, -1, 'P'), (1, 0, '.'),
    (2, 0, 'p'), (3, 0, '.'), (4, 0, 'P'), (5, 0, 'B'), (6, 0, 'P'), (2, 1, 'p'),
    (3, 1, '.'), (0, 3, 'R')]

/-- The delay line's exit (`CLOCK_LINE.exit`), relative to its last piece. -/
def lineExit : Patch := .of [
    (2, -3, 'P'), (1, -2, '.'), (2, -2, 'P'), (-4, -1, 'R'), (0, -1, 'p'), (1, -1, '.'),
    (3, -1, 'B'), (4, -1, 'R'), (2, 0, 'P'), (3, 0, '.'), (4, 0, 'B'), (5, 0, 'R'),
    (6, 0, 'B')]

/-- The corner where a clock's leg turns up into a file (`CLOCK_CORNER`), relative to Z. -/
def clockCorner : Patch := .of [
    (1, -1, '.'), (-3, -1, 'p'), (-2, 0, 'p'), (-1, 1, 'p'), (2, -2, 'P'), (-4, -3, '.'),
    (-4, -2, '.'), (-4, -1, 'B'), (-4, 0, 'R'), (-4, 1, 'B'), (-4, 2, '.')]

/-- `CONTROLLER_CLOCK_ROWS` (clock.mjs): the controller's own 30 × 30 board with its clocks'
    legs, top row first; White's wall above the seam under row 12, Black's below. -/
def ctrlRows : Array (Array Char) := #[
  "KPPPPPPPPPPPPPPPPPPPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPPPPPPPPPPPPPPPP",
  "PPPPPPPPPPPPP.PPPPP.PPPPPPPPPP",
  "PPPPPPPPPPPPP.P.BPP.PRRRRPPPPP",
  "PPPPPPPPPPPPP.PBPRP.PPPPPPPPPP",
  "PPPPPPPPPPPPP.PPPPP.PPPPPPPPP.",
  "PPPPPPPPPPPPP.PPPPP.PPPPPPPP.p",
  "PPPPPPPPPPPPP.PPPPP.PPPPPPP.pP",
  "PPPPPPPPPPPPP.P.PPP.PRRBP..pP.",
  "PPPPPPPPPPPPP.PBPPp.PRRPP.pPpB",
  "PPPPPPPPPPPPP.PRPpP.PPPP.pP.P.",
  "PPPBP.PRPPBPP.PBpP.p.PP.pPpBPB",
  "PPPRPBpPRBRBP.P.P.pPpP.pP.P.PP",
  "PPPBP.B.BRRRP.P..pP.P.pPpBPBPP",
  "PPPBRBPBRRPPP...pPp..pP.P.PPPP",
  "PPPPPRPRRRRPP...PpP.pPpBPBPPPP",
  "PPPRBBRPBRRP..p.pP.pP.P.PPPPPP",
  "PPPPBRBPPRP..pPpP.pPpBPBRPPPPP",
  "pppPPPRBPPPP.p.P.pPbPpBpPppppp",
  "ppp.PRBPRP.Q.Pp.pPbPpPbPpppppp",
  "ppp.PPBPP.p...P.PpBbPbrprppppp",
  "ppp.PRPP.prpq.Pp.PbBp.pppppppp",
  "ppp.PRP.pprp.p.P.pBpPbpppppppp",
  "ppp.PRP.pbpppPpPpPpPprpppppppp",
  "ppppPRP.p.prp.p.PpPbpbpppppppp",
  "ppprpPP.pppppbPp.Pp.p.pppppppp",
  "ppppppp.prbbrrbpp.PpPbpbpppppp",
  "ppprpbp.ppbbbrprpp.Pp.p.pppppp",
  "pppppppppppppppppppppppppppppp",
  "kppppppppppppppppppppppppppppp"].map fun s => s.toList.toArray

/-- The controller's own square `(x, y)`, `y` counted up from its bottom row. -/
def ctrlRow (x y : Int) : Char := ((ctrlRows[(29 - y).toNat]?).bind (·[x.toNat]?)).getD 'P'

/-- `V_BAND` (clockroute.mjs): the band under a corridor up and to the right, by `k` (1 to 6)
    and the parity of `x`. -/
def vBand (k x : Int) : Char :=
  (["pp", "PP", ".p", "BP", ".P", "BP"].getD (k - 1).toNat "PP").toList.getD
    (if x % 2 = 1 then 0 else 1) 'P'

/-- `DELAY_ZONE` (clockroute.mjs): the row of a delay line's piece, `k` = 1 to 6 squares on. -/
def delayZone (k : Int) : Char := ".pP.BP".toList.getD (k - 1).toNat '.'

/-! ## The controller and its clocks' routes -/

/-- `nextFile` (clockroute.mjs): the region's files lie six apart, on x = 1 (mod 6). -/
def nextFile (x : Int) : Int := x + (1 - x) % 6

def sbOf (n : Int) : Int := 27 + n % 2
def zxOf (n : Int) : Int := nextFile (sbOf n + n + 7)

/-- `ctrlOf` (instance.mjs) for terms of `k` literals: Black's and White's clocks' delay pieces,
    their corners in the controller's coordinates, and the region's bottom row there. -/
structure CtrlGeom where
  NB : Int
  NW : Int
  cornerB : Int × Int
  cornerW : Int × Int
  bottom : Int

def ctrlOf (k : Nat) : CtrlGeom :=
  let NB : Int := 4 * k + 1
  let NW : Int := 4 * k
  { NB, NW, cornerB := (zxOf NB, zxOf NB - 5), cornerW := (zxOf NW, 20 - zxOf NW),
    bottom := zxOf NW + 7 }

/-- `blackRoute` (clockroute.mjs, `x0 = 24`): what Black's clock route puts on the square
    `(x, y)` of the controller's coordinates, if anything. From E its leg runs up x - y = 5
    through White's wall (the band under it from `V_BAND`), past the `n` pieces of the delay
    line from the stop SB = (sb, sb - 5), to the corner Z = (zx, zx - 5) and up the file x = zx
    to `top`. -/
def blackRouteAt (n sb zx top x y : Int) : Option Char :=
  let x0 : Int := 24
  let zy := zx - 5
  clockCorner.cell (x - zx) (y - zy) <|>
  (if x = zx ∧ zy + 1 ≤ y ∧ y ≤ top then some '.' else none) <|>
  lineExit.cell (x - (sb + n)) (y - (sb + n - 5)) <|>
  (if sb % 2 = 0 then lineEntry0 else lineEntry1).cell (x - sb) (y - (sb - 5)) <|>
  (let i := y + 5 - sb
   let k := x - y - 5
   if 1 ≤ i ∧ i ≤ n ∧ 0 ≤ k ∧ k ≤ 6 then some (if k = 0 then 'P' else delayZone k) else none) <|>
  (if x0 ≤ x ∧ x ≤ zx ∧ y = x - 5 then some '.' else none) <|>
  (if x0 - 5 ≤ y ∧ y ≤ top + 2 ∧ x0 ≤ x ∧ x ≤ zx + 12 then
     let k := x - y - 5
     if 1 ≤ k ∧ k ≤ 6 ∧ x + y ≤ 2 * zx - 5 then some (vBand k x)
     else if k ≠ 0 then some 'P' else none
   else none)

/-- `whiteRoute` (clockroute.mjs): Black's route mirrored about y = 7.5 with the colours
    swapped, and below the controller's board (rows 1 to -3) the mirror of the plain band. -/
def whiteRouteAt (n sb zx top x y : Int) : Option Char :=
  let x0 : Int := 24
  if 20 - x0 < y ∧ y ≤ 1 ∧ 19 - y ≤ x ∧ x ≤ x0 + 16 then
    let k := x + y - 20
    some (if k = 0 then '.' else if 1 ≤ k ∧ k ≤ 6 then swap (vBand k x) else 'p')
  else (blackRouteAt n sb zx top x (15 - y)).map swap

/-- `controllerMap` (instance.mjs): what a controller puts on the square `(x, y)` of its own
    coordinates, if anything: its window (for an unset constant, a black pawn in front of the
    flip pawn and (10, 11) emptied; its own board's kings gone), and the route of the clock that
    comes up into this half: Black's in a controller that stands as found (U), up to two rows
    under the region if it is used and three past its corner if not; White's in one turned over
    (F). Nothing of it lies left of the window or more than 12 columns past Black's corner. -/
def ctrlMapAt (flip constant : Bool) (k : Nat) (clock : Bool) (x y : Int) : Option Char :=
  let C := ctrlOf k
  if x < 0 ∨ C.cornerB.1 + 12 < x then none
  else
    (if flip then whiteRouteAt C.NW (sbOf C.NW) (zxOf C.NW) (C.bottom - 10) x y
     else blackRouteAt C.NB (sbOf C.NB) (zxOf C.NB)
       (if clock then C.bottom - 2 else C.cornerB.2 + 3) x y) <|>
    (if 0 ≤ x ∧ x < 30 ∧ 0 ≤ y ∧ y < 30 then
      some (if x = 0 ∧ y = 29 then 'P' else if x = 0 ∧ y = 0 then 'p'
        else if constant ∧ x = 11 ∧ y = 12 then 'p' else if constant ∧ x = 10 ∧ y = 11 then '.'
        else ctrlRow x y)
     else none)

/-! ## A half's layout -/

/-- A controller in a half's frame (`sideControllers`, `placeController`): its window's left
    edge, whether it stands turned over (F: the attacker's own) or as found (U), whether it is
    an unset constant, the routes it sends up (`v` and `notV` from U, `c` from F) and whether
    its clock is used. -/
structure Ctrl where
  idx : Nat
  X : Int
  flip : Bool
  constant : Bool
  rv : Bool
  rnotV : Bool
  rc : Bool
  clock : Bool

/-- A route: its file, the row of the stop where it turns into the file, the literal it
    carries and its diagonal y = x + o. -/
structure Route where
  x : Int
  stopY : Int
  lit : Nat × Bool
  o : Int

/-- A clock that comes up into the half: its file and its corner's row. -/
structure Clock where
  x : Int
  zy : Int

/-- `planSide` (instance.mjs): a half's layout in its own frame, White's wall from row `Y0`
    up. The routes run left to right, each with its diagonal, the leftmost highest (21 rows
    apart); the clause files stand twelve apart right of every route and clock, each term's
    turn six left of its file; the clause islands (`cisl`) lie where a clause's file crosses its
    literals' diagonals; the altars `dA` above the highest diagonal, and the coup de grace's
    diagonal `ocdg` 36 above that, to White's king at `kx`. `need` is the rows the half needs
    above its seam. -/
structure Plan where
  k : Nat
  Y0 : Int
  base : Int
  bottom : Int
  ctrls : List Ctrl
  routes : List Route
  clocks : List Clock
  terms : List (List (Nat × Bool))
  top : Int
  dA : Int
  ocdg : Int
  file : List Int
  turnFile : List Int
  kx : Int
  cisl : List (Int × Int)
  need : Int

/-- Number each element from `i` on. -/
def numbered {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | a :: l, i => (a, i) :: numbered l (i + 1)

def planSide (Y0 : Int) (ctrls : List Ctrl) (terms : List (List (Nat × Bool))) (k : Nat)
    (D : Int := 21) (above : Int := 16) (up : Int := 36) : Plan :=
  let C := ctrlOf k
  let base := Y0 - 12
  let bottom := base + C.bottom
  let place (c : Ctrl) (xw yw : Int) : Int × Int :=
    (c.X + xw, if c.flip then base + 23 - yw else base + yw)
  let raw : List (Int × Int × (Nat × Bool)) := ctrls.flatMap fun c =>
    (if c.rv then [((place c 19 19).1, (place c 19 19).2, (c.idx, true))] else []) ++
    (if c.rnotV then [((place c 13 14).1, (place c 13 14).2, (c.idx, false))] else []) ++
    (if c.rc then [((place c 7 7).1, (place c 7 7).2, (c.idx, true))] else [])
  let sorted := raw.mergeSort fun a b => decide (a.1 ≤ b.1)
  let R : Int := sorted.length
  let lo := bottom + 12
  let routes : List Route := (numbered sorted 0).map fun (r, i) =>
    { x := r.1, stopY := r.2.1, lit := r.2.2, o := lo + D * (R - 1 - i) }
  let clocks : List Clock := ctrls.filterMap fun c =>
    if c.clock then
      let s := if c.flip then place c C.cornerW.1 C.cornerW.2 else place c C.cornerB.1 C.cornerB.2
      some { x := s.1, zy := s.2 }
    else none
  let top := (routes.head?.map (·.o)).getD lo
  let dA := top + above
  let ocdg := dA + up
  let c1 := nextFile ((routes.map (·.x) ++ clocks.map (·.x)).foldl max 0 + 12)
  let file := (List.range terms.length).map fun (j : Nat) => c1 + 12 * (j : Int)
  let turnFile := file.map (· - 6)
  let kx := turnFile.getLastD 0 + 4
  let oOf (l : Nat × Bool) : Int := ((routes.find? (·.lit = l)).map (·.o)).getD 0
  let cisl := (terms.zip file).flatMap fun (t, fx) => t.map fun l => (fx, fx + oOf l)
  { k, Y0, base, bottom, ctrls, routes, clocks, terms, top, dA, ocdg, file, turnFile, kx, cisl,
    need := kx + ocdg + 3 - Y0 }

/-! ## The crossing region (`buildGrid`) -/

/-- The region's files: x = 1, 7, 13, … below N - 2. -/
def isFile (N x : Int) : Bool := decide (1 ≤ x ∧ x < N - 2 ∧ x % 6 = 1)

/-- `buildGrid`'s region as `buildSide` lays it (`bottom` given, the seam under the coup de
    grace's diagonal where a diagonal 21 below would put it): files every six columns, the
    diagonals y = x + o for `o` in `diags` (decreasing), Black's wall up to row `yb`. -/
structure Grid where
  N : Int
  diags : List Int
  yb : Int
  bottom : Int
  islands : List (Int × Int)
  strict : List (Int × Int)

/-- The diagonal whose strip holds `t = y - x`: the first `j` with `diags[j+1] < t < diags[j]`
    (the last with `t < diags[j]`), and that diagonal. -/
def stripOf : List Int → Int → Nat → Option (Nat × Int)
  | [], _, _ => none
  | [o], t, j => if t < o then some (j, o) else none
  | o :: o' :: l, t, j => if t < o ∧ o' < t then some (j, o) else stripOf (o' :: l) t (j + 1)

namespace Grid

variable (G : Grid)

/-- The number of files: x = 1 + 6m below N - 2. -/
def nf : Int := (G.N + 2) / 6

/-- The files left of column `x` (`strip`). -/
def strip (x : Int) : Int := min G.nf (max 0 ((x + 4) / 6))

/-- `seamRow`: the row of the seam under diagonal `j` (whose offset is `o`) in the strip of
    column `x`, halfway between the strip's crossings with this diagonal and the next one down. -/
def seamRow (x : Int) (j : Nat) (o : Int) : Int :=
  let black := (o - 1) % 2
  let i := G.strip x
  let lo := (if i = 0 then -1 else 1 + 6 * (i - 1)) + 1
  let hi := (if i + 1 ≤ G.nf then 1 + 6 * i else G.N) - 1
  let below := if j = 0 then o - 21 else G.diags.getD (j + 1) (G.diags.getLastD 0 - 21)
  let r := (hi + below + 4 + lo + o - 2) / 2
  let edge := if isFile G.N (lo - 1) then lo else hi
  if (edge + r) % 2 = black then r + 1 else r

/-- `at0`: a square off the files. The diagonals are empty; above the top one White's wall;
    in each diagonal's strip the checkerboard (black right under the diagonal), and halfway
    down to the next diagonal a seam of bishops, White's wall under it. -/
def at0 (x y : Int) : Char :=
  let t := y - x
  if G.diags.contains t ∧ G.yb + 3 ≤ y then '.'
  else if G.diags.headD 0 < t then 'P'
  else match stripOf G.diags t 0 with
    | none => 'P'
    | some (j, o) =>
      let black := (o - 1) % 2
      let C := if (x + y) % 2 = black then 'p' else 'P'
      let r := G.seamRow x j o
      if r - 1 ≤ G.yb + 1 then C
      else if r < y then C
      else if y = r then (if (x + y) % 2 = black then '.' else 'P')
      else if y = r - 1 then (if (x + r) % 2 = black then 'B' else 'P')
      else 'P'

/-- `at`: Black's wall up to `yb`, White's top row, the files from `bottom` (on a white bishop)
    to the row under the top, and `at0` elsewhere. -/
def base (x y : Int) : Char :=
  if y ≤ G.yb then 'p'
  else if y = G.N - 1 then 'P'
  else if isFile G.N x then
    (if G.bottom ≤ y ∧ y ≤ G.N - 2 then '.' else if y = G.bottom - 1 then 'B' else G.at0 x y)
  else G.at0 x y

/-- The top edge's fixes, in the script's order: above each file's top end a black bishop
    where black pawns stand beside it; beyond each diagonal's top end a black pawn that cannot
    move, or else a white pawn defended from beside the end. -/
def fixes : List (Int × Int × Char) :=
  let N := G.N
  let w1 := (List.range G.nf.toNat).filterMap fun (m : Nat) =>
    let a : Int := 1 + 6 * (m : Int)
    if G.base (a - 1) (N - 2) = 'p' ∧ G.base (a + 1) (N - 2) = 'p' then some (a, N - 1, 'b')
    else none
  G.diags.foldl (fun w o =>
    let xt := N - 2 - o
    if xt < 0 ∨ N ≤ xt + 2 then w
    else
      let g (x y : Int) : Char := (lastWrite w x y).getD (G.base x y)
      if g (xt + 1) (N - 2) ≠ '.' ∧ (g (xt + 2) (N - 2) = 'p' ∨ g (xt + 2) (N - 2) = '.') then
        w ++ [(xt + 1, N - 1, 'p')]
      else w ++ [(xt + 2, N - 2, 'P')]) w1

/-- The region as `buildGrid` returns it: the top edge fixed, the island patch at each island,
    the strict patch at each strict crossing, and its own board's kings in the corners. -/
def cell (fx : List (Int × Int × Char)) (x y : Int) : Char :=
  if x = G.N - 1 ∧ y = 0 then 'k'
  else if x = 0 ∧ y = G.N - 1 then 'K'
  else
    (strictP.cellAny G.strict x y <|> islandP.cellAny G.islands x y <|>
      (if G.N - 2 ≤ y then lastWrite fx x y else none)).getD (G.base x y)

end Grid

/-! ## A half (`buildSide`) -/

namespace Plan

variable (P : Plan)

/-- The region of the half's layout on an N × N board. -/
def grid (N : Int) : Grid where
  N := N
  diags := P.ocdg :: P.routes.map (·.o)
  yb := P.Y0 - 1
  bottom := P.bottom
  islands := P.routes.map (fun r => (r.x, r.x + r.o)) ++ P.cisl ++
    P.clocks.map (fun c => (c.x, c.x + P.ocdg)) ++ P.turnFile.map (fun a => (a, a + P.ocdg))
  strict := P.clocks.flatMap fun c => (P.routes.filter (·.x < c.x)).map fun r => (c.x, c.x + r.o)

/-- The controllers over the region: the last whose map reaches the square and puts something
    other than the plain wall there (White's above the seam, Black's below). -/
def ctrlAt (x y : Int) : Option Char :=
  P.ctrls.foldl (fun acc c =>
    match ctrlMapAt c.flip c.constant P.k c.clock (x - c.X)
        (if c.flip then P.base + 23 - y else y - P.base) with
    | some p0 =>
      let p := if c.flip then swap p0 else p0
      if p = (if P.Y0 ≤ y then 'P' else 'p') then acc else some p
    | none => acc) none

/-- Each route's file from its stop up to the region, and each clock's square under it. -/
def channelAt (x y : Int) : Bool :=
  P.routes.any (fun r => x = r.x ∧ r.stopY < y ∧ y < P.bottom) ||
    P.clocks.any (fun c => x = c.x ∧ y = P.bottom - 1)

/-- The staircase: left of each route's file, its diagonal and the band under it (down to the
    next route's diagonal) are White's wall, except on the files. -/
def stairBand : List Route → Int → Int → Bool
  | [], _, _ => false
  | [r], t, x => decide (x < r.x ∧ t ≤ r.o)
  | r :: r' :: l, t, x => decide (x < r.x ∧ t ≤ r.o ∧ r'.o < t) || stairBand (r' :: l) t x

def stairAt (N x y : Int) : Bool :=
  decide (P.bottom ≤ y ∧ y ≤ N - 2 ∧ 0 ≤ x) && !isFile N x && stairBand P.routes (y - x) x

end Plan

/-- A white piece that a cap may stand on (`white` in `buildSide`). -/
def whitePiece (c : Char) : Bool := c = 'P' || c = 'B' || c = 'R'

/-- The caps: each route's file ends at its island under White's wall, up to a bishop on the
    cap's row; the island gets its gate. Later routes paint over earlier ones. -/
def capLayer (caps : List (Route × Int)) (N x y : Int) : Option Char :=
  caps.foldl (fun acc rc =>
    let r := rc.1
    let h := r.x + r.o
    islandGate.cell (x - r.x) (y - h) <|>
      (if x = r.x ∧ h + 1 ≤ y ∧ y ≤ min rc.2 (N - 2) then some (if y = rc.2 then 'B' else 'P')
       else none) <|> acc) none

/-- How far up the file runs from `t` while White's pieces stand on both sides of it. -/
def scanUp (g : Int → Int → Char) (a N : Int) : Nat → Int → Int
  | 0, t => t
  | f + 1, t =>
    if t ≤ N - 2 ∧ whitePiece (g (a - 1) t) ∧ whitePiece (g (a + 1) t) then scanUp g a N f (t + 1)
    else t

/-- Each route's cap, as the script finds it on the board painted so far (`pre`, and the
    earlier routes' caps): from four rows above the island up while White's wall stands on both
    sides of the file, and two rows back (the top row if the wall reaches it). -/
def capsOf (P : Plan) (N : Int) (pre : Int → Int → Char) : List (Route × Int) :=
  P.routes.foldl (fun acc r =>
    let g (x y : Int) : Char := (capLayer acc N x y).getD (pre x y)
    let t := scanUp g r.x N (N.toNat + 1) (r.x + r.o + 4)
    acc ++ [(r, if N - 2 < t then N - 1 else t - 2)]) []

namespace Plan

variable (P : Plan)

/-- The band under the coup de grace: every file but the clocks' is White's wall from above
    its altar (a clause file), or four rows above the highest diagonal, up to its turn's corner
    (a turn's file) or to the seam under the coup de grace, where it ends on a bishop. -/
def bandAt (G : Grid) (x y : Int) : Option Char :=
  if isFile G.N x ∧ !(P.clocks.any (·.x = x)) then
    let fr := if P.file.contains x then x + P.dA + 1 else x + P.top + 4
    let to := if P.turnFile.contains x then x + 6 + P.dA + 6
      else min (G.seamRow (x - 1) 0 P.ocdg) (G.seamRow (x + 1) 0 P.ocdg)
    if fr ≤ y ∧ y ≤ min to G.N - 2 then some 'P'
    else if y = to - 1 ∧ to - 1 ≤ G.N - 2 then some 'B'
    else none
  else none

/-- An altar's exit: six squares up and to the left of A. -/
def exits (fx h : Int) : List (Int × Int) := (List.range 6).map fun (t : Nat) => (fx - ((t : Int) + 1), h + ((t : Int) + 1))

/-- The altars, each with its exit, the bishops under the exit (`bs`), its patch, the pawn at
    the exit's fourth square left of the file, and the turn at its corner Z. -/
def altarLayer (bs : List (List (Int × Int))) (x y : Int) : Option Char :=
  (P.file.zip bs).foldl (fun acc fb =>
    let fx := fb.1
    let h := fx + P.dA
    turnP.cell (x - (fx - 6)) (y - (h + 6)) <|>
      (if x = fx - 6 ∧ y = h + 4 then some 'P' else none) <|>
      (if P.k = 4 then altar4 else altar3).cell (x - fx) (y - h) <|>
      (if fb.2.contains (x, y) then some 'B' else none) <|>
      (if 1 ≤ fx - x ∧ fx - x ≤ 6 ∧ y - h = fx - x then some '.' else none) <|> acc) none

/-- White's king at the coup de grace's top end, its diagonal White's wall from the king on
    (but on the files), the corner around the king, and a white pawn in the region's corner. -/
def kingAt (N x y : Int) : Option Char :=
  cdgCorner.cell (x - P.kx) (y - (P.kx + P.ocdg)) <|>
    (if x = P.kx ∧ y = P.kx + P.ocdg then some 'K'
     else if P.kx ≤ x ∧ y = x + P.ocdg ∧ y ≤ N - 1 ∧ !isFile N x then some 'P'
     else if x = 0 ∧ y = N - 1 then some 'P'
     else none)

/-- The steps up to the staircase: the region, the controllers, the channels, the staircase. -/
def upToStairs (G : Grid) (fx : List (Int × Int × Char)) (x y : Int) : Char :=
  if P.stairAt G.N x y then 'P'
  else if P.channelAt x y then '.'
  else (P.ctrlAt x y).getD (G.cell fx x y)

/-- Then the caps and the band. -/
def upToBand (G : Grid) (fx : List (Int × Int × Char)) (caps : List (Route × Int)) (x y : Int) :
    Char :=
  (P.bandAt G x y <|> capLayer caps G.N x y).getD (P.upToStairs G fx x y)

end Plan

/-- Which squares under each altar's exit become bishops: those where the board painted so far
    (`pre`, and the earlier altars) has a white pawn. -/
def bsOf (P : Plan) (pre : Int → Int → Char) : List (List (Int × Int)) :=
  P.file.foldl (fun acc fx =>
    let h := fx + P.dA
    let ex := Plan.exits fx h
    let g (x y : Int) : Char :=
      if ex.contains (x, y) then '.' else (P.altarLayer acc x y).getD (pre x y)
    acc ++ [ex.filterMap fun e => if g e.1 (e.2 - 1) = 'P' then some (e.1, e.2 - 1) else none]) []

/-- A half of the board in its own frame (`buildSide`): its layout, its region, and what the
    script reads off the board as it paints it. -/
structure Half where
  P : Plan
  G : Grid
  fixes : List (Int × Int × Char)
  caps : List (Route × Int)
  bs : List (List (Int × Int))

def mkHalf (N : Int) (P : Plan) : Half :=
  let G := P.grid N
  let fx := G.fixes
  let caps := capsOf P N (P.upToStairs G fx)
  { P, G, fixes := fx, caps, bs := bsOf P (P.upToBand G fx caps) }

/-- The half's square `(x, y)`. -/
def Half.cell (H : Half) (x y : Int) : Char :=
  (H.P.kingAt H.G.N x y <|> H.P.altarLayer H.bs x y).getD (H.P.upToBand H.G H.fixes H.caps x y)

/-! ## The board of a QBF (`buildInstance`) -/

/-- The terms that side `s` attacks (`specOf`'s, so the race's): Black's W-LOSE above the seam,
    White's B-LOSE below it. -/
def termsOf (n : Nat) (φ : CNF) (s : Side) : List (List (Nat × Bool)) :=
  (specOf n φ 0 0 .W).terms s

/-- `sideControllers` (instance.mjs): every controller in the frame of `s`'s attack, 66 columns
    apart. Those of the other side stand as found and send up Q's routes (the literals of their
    variable that `s`'s terms use, either way); `s`'s own stand turned over and send up C's
    (their variable, set). Every clock is used but a constant's of the other side. -/
def ctrlsOf (n : Nat) (φ : CNF) (s : Side) : List Ctrl :=
  let k := kOf φ
  let used (l : Nat × Bool) : Bool := (termsOf n φ s).any (·.contains l)
  (List.range (4 * n + 1 + 2 * (k - 2))).map fun i =>
    let U := ownerOf n k i != s
    { idx := i, X := 66 * i, flip := !U, constant := decide (4 * n < i),
      rv := U && used (i, true), rnotV := U && used (i, false), rc := !U && used (i, true),
      clock := !(decide (4 * n < i) && U) }

def even (n : Int) : Int := n + n % 2

/-- The board of a QBF: its size `N`, the seam `Y0` (as low as White's half allows, both even)
    and its two halves, each in its own frame. -/
structure QBFBoard where
  N : Int
  Y0 : Int
  B : Half
  W : Half

def build (n : Nat) (φ : CNF) : QBFBoard :=
  let plan (s : Side) (Y0 : Int) : Plan := planSide Y0 (ctrlsOf n φ s) (termsOf n φ s) (kOf φ)
  let Y0 := even (plan .W 0).need
  let N := even (Y0 + (plan .B 0).need)
  { N, Y0, B := mkHalf N (plan .B Y0), W := mkHalf N (plan .W (N - Y0)) }

/-- The square `(x, y)`: Black's half from the seam up, White's below it, turned upside down
    with the colours swapped. -/
def QBFBoard.cell (I : QBFBoard) (x y : Int) : Char :=
  if I.Y0 ≤ y then I.B.cell x y else swap (I.W.cell x (I.N - 1 - y))

/-- The board as a position of the rules (`Rules.lean`): the script's letters read as pieces
    (`pieceOfChar`), nothing off the N × N board, White to move, no castling rights, no
    en-passant trail and a fresh clock. -/
def QBFBoard.position (I : QBFBoard) : Rules.Position where
  board s := if 0 ≤ s.1 ∧ s.1 < I.N ∧ 0 ≤ s.2 ∧ s.2 < I.N then Gadgets.pieceOfChar (I.cell s.1 s.2)
    else none
  turn := .white
  castling := ⟨false, false, false, false⟩
  ep := none
  halfmove := 0

end LatticeChess.Instance

/-
  Lattice Chess N×N — The static lemma's pictures under the region
  ================================================================
  Between the seam and the crossing region each half is White's wall (`Instance.lean`, in the
  half's own frame), the files ending on a bishop under the region's bottom row; over it stand the
  controllers' windows, 66 columns apart, and out of each controller the route of its clock
  comes up to its corner and turns into its file. Around that route the half looks, relative to
  the controller, like one picture of four kinds: a controller that stands as found (Black's
  clock route, used or not) or turned over (White's, mirrored), for terms of three literals or
  four. This file draws them (`routePic`), checks in the kernel that no piece of one can move
  (`stuckN`) in a box around the route, in either half, and that outside the box and the window
  the picture is the plain wall (`lowClock`), whose pieces `gs_stuck` shows stuck.
-/
import LatticeChess.StaticRef

namespace LatticeChess.Instance

open LatticeChess.Rules

/-- A controller's map as its half's frame shows it, relative to its window's left edge and
    the half's `base` (twelve rows under the seam): one that stands turned over upside down with
    the colours swapped, as `Plan.ctrlAt` reads it. -/
def ctrlFrame (flip : Bool) (k : Nat) (clock : Bool) (xc yc : Int) : Option Char :=
  (ctrlMapAt flip false k clock xc (if flip then 23 - yc else yc)).map
    fun p => if flip then swap p else p

/-- White's wall under the region, relative to a controller: the files end on a bishop under
    the region's bottom row (`(ctrlOf k).bottom`, relative to the half's `base`) and are empty
    from there up. -/
def lowWall (k : Nat) (xc yc : Int) : Char :=
  if xc % 6 = 1 ∧ (ctrlOf k).bottom ≤ yc then '.'
  else if xc % 6 = 1 ∧ yc = (ctrlOf k).bottom - 1 then 'B' else 'P'

/-- The wall with the controller's clock's file empty from its corner up, if the clock is used
    (the corner is five rows under the file's column in a controller that stands as found, three
    over it in one turned over). -/
def lowClock (flip : Bool) (k : Nat) (clock : Bool) (xc yc : Int) : Char :=
  let zx := (ctrlOf k).cornerB.1
  if clock ∧ xc = zx ∧ (if flip then zx + 3 else zx - 5) < yc then '.' else lowWall k xc yc

/-- **A controller's clock route under the region**: the controller's map where it puts
    something other than White's pawn, the wall elsewhere, and the clock's square under the
    region empty if it is used. -/
def routePic (flip : Bool) (k : Nat) (clock : Bool) (xc yc : Int) : Char :=
  if clock ∧ xc = (ctrlOf k).cornerB.1 ∧ yc = (ctrlOf k).bottom - 1 then '.'
  else match ctrlFrame flip k clock xc yc with
    | some p => if p = 'P' then lowWall k xc yc else p
    | none => lowWall k xc yc

set_option maxRecDepth 100000 in
/-- **No piece around a clock route that comes up from a controller standing as found can
    move**, terms of three literals: in the box from its window's right edge to three columns
    past the corner, from five rows over the seam to four under the corner. -/
theorem routeU3_stuck : ∀ f clock : Bool, ∀ i : Fin 24, ∀ j : Fin 32,
    stuckN (picNb f (routePic false 3 clock) (((i : Nat) : Int) + 29) (((j : Nat) : Int) + 17)) =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The same, terms of four literals. -/
theorem routeU4_stuck : ∀ f clock : Bool, ∀ i : Fin 30, ∀ j : Fin 38,
    stuckN (picNb f (routePic false 4 clock) (((i : Nat) : Int) + 29) (((j : Nat) : Int) + 17)) =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **No piece around a clock route that comes up from a controller turned over can move**
    (its clock always used), terms of three literals: in the box from the window's top, ten
    columns left of its right edge, to three past the corner and three over it. -/
theorem routeF3_stuck : ∀ f : Bool, ∀ i : Fin 34, ∀ j : Fin 33,
    stuckN (picNb f (routePic true 3 true) (((i : Nat) : Int) + 19) (((j : Nat) : Int) + 23)) =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The same, terms of four literals. -/
theorem routeF4_stuck : ∀ f : Bool, ∀ i : Fin 40, ∀ j : Fin 39,
    stuckN (picNb f (routePic true 4 true) (((i : Nat) : Int) + 19) (((j : Nat) : Int) + 23)) =
      true := by
  decide +kernel

/-- The squares of a controller's window that no square outside the window and outside its
    route's box (those of `routeU3_stuck` and the others) has in its 3 × 3 square: the window but
    its left column, its top row and the stretch of its right column next to squares outside
    the box. -/
def winCore (flip : Bool) (xc yc : Int) : Bool :=
  if flip then decide ((1 ≤ xc ∧ xc ≤ 28 ∧ yc ≤ 22) ∨ (20 ≤ xc ∧ xc ≤ 28 ∧ yc = 23))
  else decide ((1 ≤ xc ∧ xc ≤ 28 ∧ yc ≤ 28) ∨ (xc = 29 ∧ 18 ≤ yc ∧ yc ≤ 23))

/-- The squares within one of a route's box's edges: what a square outside the box has in its
    3 × 3 square stays out of them. -/
def boxIn (flip : Bool) (k : Nat) (xc yc : Int) : Bool :=
  let zx := (ctrlOf k).cornerB.1
  if flip then decide (20 ≤ xc ∧ xc ≤ zx + 2 ∧ 24 ≤ yc ∧ yc ≤ zx + 5)
  else decide (30 ≤ xc ∧ xc ≤ zx + 2 ∧ 18 ≤ yc ∧ yc ≤ zx - 2)

set_option maxRecDepth 100000 in
/-- **Outside its box and its window's core, a clock route's picture is the plain wall** with
    the clock's file, across the controller's 66 columns, from the seam to two rows over the
    region's bottom, terms of three literals. -/
theorem route3_wall : ∀ flip clock : Bool, ∀ i : Fin 66, ∀ j : Fin 47,
    winCore flip (i : Nat) ((j : Nat) + 12 : Int) = false →
    boxIn flip 3 (i : Nat) ((j : Nat) + 12 : Int) = false → (flip = true → clock = true) →
    routePic flip 3 clock (i : Nat) ((j : Nat) + 12 : Int) =
      lowClock flip 3 clock (i : Nat) ((j : Nat) + 12 : Int) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The same, terms of four literals. -/
theorem route4_wall : ∀ flip clock : Bool, ∀ i : Fin 66, ∀ j : Fin 53,
    winCore flip (i : Nat) ((j : Nat) + 12 : Int) = false →
    boxIn flip 4 (i : Nat) ((j : Nat) + 12 : Int) = false → (flip = true → clock = true) →
    routePic flip 4 clock (i : Nat) ((j : Nat) + 12 : Int) =
      lowClock flip 4 clock (i : Nat) ((j : Nat) + 12 : Int) := by
  decide +kernel

end LatticeChess.Instance

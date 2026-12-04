/-
  Lattice Chess N×N — The One-Way Switch, Forever and at Every Size
  =================================================================
  `Switch.lean` checks the 12×12 switch: open A → B in 4 moves. In Fraenkel and
  Lichtenstein's reduction a switch must also stay shut for as long as it matters, and their
  timing constant grows with the formula, so a fixed number of moves is not enough; and it
  must work inside a bigger board, with thick walls around it. This file proves both:

  * `switch_shut_forever`: whatever Black plays, its queen never gets from the B end to the A
    end, in any number of moves;
  * `switch_shut_forever_any_size`, `switch_forward_any_size`: the same, and the 4-move route
    A → B, in the corner of any board of side at least 12 filled with back-to-back wall.

  ### Method
  From the B end, with Black playing anything and White answering by `whiteStrategy`, only
  128 positions with Black to move ever arise (`shutStates`). Each is the switch board with
  at most nine squares changed: where the queen is (or that it has been captured, and by
  what), whether the gate pawn U and the plug pawn L are still there, and where the two
  tempo rooks stand. The kernel checks that this set is closed (`closedAt`, by
  `decide +kernel` in 16 chunks): from each position,
  * every Black move leaves the queen off the A end (9,2), and
  * White's strategy has a legal reply, which leads back into the set.

  The same check also verifies the local conditions of the padding theorem (`Frame.lean`):
  every ray of the side to move that leaves the 12×12 box runs into its own wall, no pawn
  of the side to move is near a start or promotion rank, and the moves keep the kings and
  knights as they were. An induction on the number of moves then turns closure into the
  strategy-free statements, on the 12×12 board (`shut_of_closed`) and on every bigger board
  (`shut_any`). The forward route transfers the same way, along its small tree of positions
  (`fwd_any`).
-/
import LatticeChess.Switch
import LatticeChess.Moves
import LatticeChess.Frame

namespace LatticeChess.Gadgets

open LatticeChess.Rules

/-! ## Positions as differences from the switch board -/

/-- A switch position, written as the squares where it differs from `switchFromB`. -/
abbrev Diff := List (Sq × Option Piece)

/-- The board of a difference list (empty off the board). -/
def realizeB (d : Diff) : Board := fun s =>
  if V12.onBoard s then
    match d.find? (fun e => decide (e.1 = s)) with
    | some e => e.2
    | none => switchFromB.board s
  else none

/-- The position of a difference list: Black to move, no castling rights, no en passant. -/
def stateOf (d : Diff) : Position :=
  { board := realizeB d, turn := .black, castling := ⟨false, false, false, false⟩, ep := none,
    halfmove := 0 }

/-- The squares where a board differs from `switchFromB`, in square order. -/
def diffOf (b : Board) : Diff :=
  V12.squares.filterMap fun s => if b s = switchFromB.board s then none else some (s, b s)

/-- Closed-set positions 0–7. -/
def shutStates0 : List Diff := [
  [],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((2, 7), none), ((3, 7), none)],
  [((2, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩)],
  [((1, 6), none), ((3, 7), none)],
  [((3, 7), none), ((5, 7), none)],
  [((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)]]

/-- Closed-set positions 8–15. -/
def shutStates1 : List Diff := [
  [((5, 5), some ⟨.black, .Q⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((1, 7), none), ((3, 7), none)],
  [((1, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((2, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((2, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((1, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 7), none), ((5, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 16–23. -/
def shutStates2 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 5), some ⟨.black, .Q⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((1, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 5), none), ((5, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 3), none), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 4), none), ((4, 5), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 24–31. -/
def shutStates3 : List Diff := [
  [((5, 5), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((6, 4), some ⟨.black, .Q⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 5), none), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 5), none), ((5, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 3), none), ((5, 5), none), ((3, 7), none)]]

/-- Closed-set positions 32–39. -/
def shutStates4 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((4, 5), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 5), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((6, 4), some ⟨.black, .Q⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 5), none), ((1, 7), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 5), none), ((3, 7), none)]]

/-- Closed-set positions 40–47. -/
def shutStates5 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((4, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 3), none), ((5, 4), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((4, 5), some ⟨.white, .R⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((6, 5), some ⟨.white, .R⟩), ((6, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 4), none), ((5, 4), none), ((7, 4), some ⟨.white, .R⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 4), none), ((5, 4), none), ((8, 4), some ⟨.white, .R⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 48–55. -/
def shutStates6 : List Diff := [
  [((4, 4), none), ((5, 4), none), ((9, 4), some ⟨.white, .R⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 3), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((7, 5), some ⟨.white, .R⟩), ((7, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((5, 5), some ⟨.black, .Q⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((2, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((2, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 56–63. -/
def shutStates7 : List Diff := [
  [((5, 4), none), ((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((1, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((3, 7), none), ((5, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((1, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 64–71. -/
def shutStates8 : List Diff := [
  [((5, 4), none), ((4, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none)],
  [((4, 3), none), ((5, 4), none), ((3, 7), none)],
  [((4, 4), none), ((5, 4), none), ((4, 5), some ⟨.white, .R⟩), ((3, 7), none)],
  [((5, 4), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((6, 5), some ⟨.white, .R⟩), ((6, 6), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((7, 4), some ⟨.white, .R⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((8, 4), some ⟨.white, .R⟩), ((3, 7), none)]]

/-- Closed-set positions 72–79. -/
def shutStates9 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((9, 4), some ⟨.white, .R⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 3), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((7, 5), some ⟨.white, .R⟩), ((7, 6), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), some ⟨.black, .Q⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((2, 7), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((2, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none)]]

/-- Closed-set positions 80–87. -/
def shutStates10 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((1, 6), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 7), none), ((5, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((1, 7), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((1, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((5, 4), none), ((1, 7), none), ((3, 7), none)],
  [((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((3, 7), none)]]

/-- Closed-set positions 88–95. -/
def shutStates11 : List Diff := [
  [((5, 4), none), ((4, 5), none), ((5, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none)],
  [((4, 3), none), ((5, 5), none), ((3, 7), none)],
  [((5, 4), none), ((5, 5), none), ((6, 5), some ⟨.white, .R⟩), ((6, 6), none), ((3, 7), none)],
  [((4, 4), none), ((5, 4), none), ((4, 5), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none)],
  [((5, 4), none), ((5, 5), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none)],
  [((5, 4), none), ((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((5, 4), none), ((5, 5), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 96–103. -/
def shutStates12 : List Diff := [
  [((5, 4), none), ((5, 5), none), ((1, 7), none), ((3, 7), none)],
  [((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((5, 5), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((4, 5), none), ((5, 5), none), ((5, 6), some ⟨.white, .B⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 3), none), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((6, 5), some ⟨.white, .R⟩), ((6, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((4, 5), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((7, 5), none), ((6, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 104–111. -/
def shutStates13 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((3, 3), none), ((4, 4), some ⟨.white, .P⟩), ((5, 4), none), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 3), none), ((5, 4), none), ((3, 7), none)],
  [((5, 4), none), ((5, 5), none), ((2, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((2, 5), none), ((5, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((5, 5), none), ((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)]]

/-- Closed-set positions 112–119. -/
def shutStates14 : List Diff := [
  [((5, 4), none), ((5, 5), none), ((1, 6), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((5, 5), none), ((3, 7), none), ((5, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((5, 5), none), ((1, 7), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((5, 4), none), ((1, 5), none), ((5, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((4, 3), none), ((5, 4), none), ((3, 7), none), ((10, 11), some ⟨.white, .R⟩), ((11, 11), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((2, 7), none), ((3, 7), none)]]

/-- Closed-set positions 120–127. -/
def shutStates15 : List Diff := [
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((2, 5), none), ((5, 5), none), ((3, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((3, 6), none), ((3, 7), none), ((4, 7), some ⟨.white, .B⟩)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((1, 6), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((3, 7), none), ((5, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((3, 5), none), ((5, 5), none), ((4, 6), some ⟨.white, .P⟩), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((4, 4), none), ((5, 4), none), ((6, 4), some ⟨.white, .R⟩), ((5, 5), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((5, 5), none), ((1, 7), none), ((3, 7), none)],
  [((0, 0), none), ((1, 0), some ⟨.black, .R⟩), ((5, 4), none), ((1, 5), none), ((5, 5), none), ((2, 6), some ⟨.white, .P⟩), ((3, 7), none)]]

/-- **The closed set:** the 128 positions (Black to move) that arise from the B end. -/
def shutStates : List Diff :=
  shutStates0 ++ shutStates1 ++ shutStates2 ++ shutStates3 ++ shutStates4 ++ shutStates5 ++ shutStates6 ++ shutStates7 ++ shutStates8 ++ shutStates9 ++ shutStates10 ++ shutStates11 ++ shutStates12 ++ shutStates13 ++ shutStates14 ++ shutStates15

/-- Does the board match one of the closed-set positions on every square? -/
def matchesState (b : Board) : Bool :=
  match shutStates.find? (fun d => decide (d = diffOf b)) with
  | some d => V12.squares.all fun s => decide (b s = realizeB d s)
  | none => false

/-- A move that lifts a piece from `f` and puts it on `t`, both on the board. -/
def simpleMove : Move → Bool
  | .step f t | .push f t | .pawnCapture f t => V12.onBoard f && V12.onBoard t
  | _ => false

/-- White's reply `r` is simple and leads back into the closed set. -/
def nextOK (q : Position) (r : Move) : Bool :=
  simpleMove r && matchesState (V12.play q r).board &&
    decide ((V12.play q r).ep = none) &&
    decide ((V12.play q r).castling = ⟨false, false, false, false⟩)

/-- **One Black move `m` from a closed-set position, and White's answer:** `m` is simple and
    keeps the queen off the A end, and White's strategy answers it with a legal move that
    leads back into the set. Both moves also pass the local checks of the padding theorem
    (`Frame.lean`), for the version of this result on every board size. -/
def stepOK (P : Position) (m : Move) : Bool :=
  simpleMove m && postB 12 5 P.board m && decide ((V12.play P m).ep = none) &&
    !decide ((V12.play P m).board (9, 2) = some ⟨.black, .Q⟩) &&
    match whiteStrategy (V12.play P m) with
    | none => false
    | some r => (V12.legalMoves (V12.play P m)).contains r && nextOK (V12.play P m) r &&
        postB 12 5 (V12.play P m).board r && pawnOKB 12 5 (V12.play P m) r

/-- **Closure at one position:** every Black move passes `stepOK`, and the position passes the
    padding theorem's checks for the side to move. -/
def closedAt (d : Diff) : Bool :=
  frameMovesB V12 12 5 (stateOf d) && (V12.legalMoves (stateOf d)).all (stepOK (stateOf d))

/-! ## The kernel checks closure, 8 positions at a time -/

theorem closed0 : shutStates0.all closedAt = true := by decide +kernel
theorem closed1 : shutStates1.all closedAt = true := by decide +kernel
theorem closed2 : shutStates2.all closedAt = true := by decide +kernel
theorem closed3 : shutStates3.all closedAt = true := by decide +kernel
theorem closed4 : shutStates4.all closedAt = true := by decide +kernel
theorem closed5 : shutStates5.all closedAt = true := by decide +kernel
theorem closed6 : shutStates6.all closedAt = true := by decide +kernel
theorem closed7 : shutStates7.all closedAt = true := by decide +kernel
theorem closed8 : shutStates8.all closedAt = true := by decide +kernel
theorem closed9 : shutStates9.all closedAt = true := by decide +kernel
theorem closed10 : shutStates10.all closedAt = true := by decide +kernel
theorem closed11 : shutStates11.all closedAt = true := by decide +kernel
theorem closed12 : shutStates12.all closedAt = true := by decide +kernel
theorem closed13 : shutStates13.all closedAt = true := by decide +kernel
theorem closed14 : shutStates14.all closedAt = true := by decide +kernel
theorem closed15 : shutStates15.all closedAt = true := by decide +kernel

theorem shutStates_closed : ∀ d ∈ shutStates, closedAt d = true := by
  apply List.all_eq_true.mp
  simp only [shutStates, List.all_append, closed0, closed1, closed2, closed3, closed4, closed5, closed6, closed7, closed8, closed9, closed10, closed11, closed12, closed13, closed14, closed15,
    Bool.and_self]

/-! ## From closure to every number of moves -/

/-- The positions of the closed set: one of `shutStates`, Black to move, any clock. -/
def InShut (p : Position) : Prop :=
  ∃ d ∈ shutStates, p.board = realizeB d ∧ p.turn = .black ∧
    p.castling = ⟨false, false, false, false⟩ ∧ p.ep = none

theorem realizeB_off (d : Diff) {s : Sq} (hs : V12.onBoard s = false) : realizeB d s = none := by
  simp [realizeB, hs]

theorem whiteStrategy_congr {p p' : Position} (hb : p.board = p'.board) (ht : p.turn = p'.turn)
    (hc : p.castling = p'.castling) (he : p.ep = p'.ep) : whiteStrategy p = whiteStrategy p' := by
  unfold whiteStrategy blackQueen?
  rw [V12.legalMoves_congr hb ht hc he, hb]

theorem play_simple {p : Position} {m : Move} (h : simpleMove m = true) :
    ∃ f t, V12.onBoard f = true ∧ V12.onBoard t = true ∧
      (V12.play p m).board = (p.board.set f none).set t (p.board f) := by
  cases m <;> simp only [simpleMove, Bool.and_eq_true, reduceCtorEq] at h
  all_goals exact ⟨_, _, h.1, h.2, rfl⟩

/-- A simple move keeps the board empty off the board. -/
theorem off_of_simple {p : Position} {m : Move} (h : simpleMove m = true)
    (hp : ∀ s, V12.onBoard s = false → p.board s = none) :
    ∀ s, V12.onBoard s = false → (V12.play p m).board s = none := by
  obtain ⟨f, t, hf, ht, hb⟩ := play_simple (p := p) h
  intro s hs
  have hsf : s ≠ f := by intro e; rw [e, hf] at hs; cases hs
  have hst : s ≠ t := by intro e; rw [e, ht] at hs; cases hs
  rw [hb, Board.set_ne _ _ hst, Board.set_ne _ _ hsf]
  exact hp s hs

theorem matchesState_sound {b : Board} (h : matchesState b = true)
    (hoff : ∀ s, V12.onBoard s = false → b s = none) : ∃ d ∈ shutStates, b = realizeB d := by
  unfold matchesState at h
  split at h
  · rename_i d hd
    refine ⟨d, List.mem_of_find?_eq_some hd, ?_⟩
    funext s
    cases hs : V12.onBoard s
    · rw [hoff s hs, realizeB_off d hs]
    · exact of_decide_eq_true (List.all_eq_true.mp h s (V12.mem_squares_of_onBoard hs))
  · cases h

/-- **Closure gives every number of moves:** from any position of the closed set, Black
    cannot force its queen onto the A end in any number of moves. -/
theorem shut_of_closed (hclosed : ∀ d ∈ shutStates, closedAt d = true) :
    ∀ (k : Nat) (p : Position), InShut p → reaches V12 (9, 2) k p = false
  | 0, _, _ => rfl
  | k + 1, p, ⟨d, hd, hb, ht, hc, he⟩ => by
    have hb0 : p.board = (stateOf d).board := hb
    have ht0 : p.turn = (stateOf d).turn := ht
    have hc0 : p.castling = (stateOf d).castling := hc
    have he0 : p.ep = (stateOf d).ep := he
    have hcl := List.all_eq_true.mp (by
      have := hclosed d hd
      simp only [closedAt, Bool.and_eq_true] at this
      exact this.2)
    unfold reaches
    rw [List.any_eq_false]
    intro m hm
    rw [V12.legalMoves_congr hb0 ht0 hc0 he0] at hm
    have h := hcl m hm
    unfold stepOK at h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨hsimple, -⟩, -⟩, hnotA⟩, hstrat⟩ := h
    obtain ⟨hqb, hqt, hqc, hqe⟩ := V12.play_congr hb0 ht0 hc0 he0 m
    have hlq := V12.legalMoves_congr hqb hqt hqc hqe
    have hwq := whiteStrategy_congr hqb hqt hqc hqe
    intro hreach
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at hreach
    rcases hreach with hA | ⟨⟨_, hne⟩, hall⟩
    · exact hnotA (hqb ▸ hA)
    · rw [hlq] at hne hall
      rw [← hwq] at hstrat
      split at hstrat
      · cases hstrat
      · rename_i r hr
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hstrat
        obtain ⟨⟨⟨hrmem, hnext⟩, -⟩, -⟩ := hstrat
        have hnext' := hnext
        unfold nextOK at hnext'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext'
        obtain ⟨⟨⟨hrs, hmatch⟩, hep⟩, hcas⟩ := hnext'
        -- the next position is in the closed set
        have hoff0 : ∀ s, V12.onBoard s = false → (stateOf d).board s = none :=
          fun s hs => realizeB_off d hs
        have hoff := off_of_simple (p := V12.play (stateOf d) m) hrs
          (off_of_simple hsimple hoff0)
        obtain ⟨d', hd', hbd'⟩ := matchesState_sound hmatch hoff
        obtain ⟨hrb, hrt, hrc, hre⟩ := V12.play_congr hqb hqt hqc hqe r
        have hin : InShut (V12.play (V12.play p m) r) := by
          refine ⟨d', hd', hrb.trans hbd', ?_, hrc.trans hcas, hre.trans hep⟩
          rw [V12.play_turn, V12.play_turn, ht]
          rfl
        have := hall r hrmem
        rw [shut_of_closed hclosed k _ hin] at this
        cases this

theorem switchFromB_board : switchFromB.board = realizeB [] := by
  funext s
  unfold realizeB
  cases hs : V12.onBoard s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs' : ¬(0 ≤ s.1 ∧ s.1 < ((12 : Nat) : Int) ∧ 0 ≤ s.2 ∧ s.2 < ((12 : Nat) : Int)) := by
      intro h
      rw [(Variant.onBoard_iff V12).mpr h] at hs
      cases hs
    exact boardOf_off _ 12 (by decide) (by decide) hs'
  · simp

theorem switchFromB_inShut : InShut switchFromB :=
  ⟨[], by decide, switchFromB_board, rfl, rfl, rfl⟩

/-- **The switch stays shut B → A, forever:** whatever Black does, and however long it tries,
    its queen never gets from the B end to the A end. (`Switch.lean` checks the other
    direction: A → B is open, in 4 moves.) -/
theorem switch_shut_forever (k : Nat) : reaches V12 (9, 2) k switchFromB = false :=
  shut_of_closed shutStates_closed k switchFromB switchFromB_inShut

/-- The 4-move claim, as a special case. -/
theorem switch_backward_blocked : reaches V12 (9, 2) 4 switchFromB = false :=
  switch_shut_forever 4



/-! ## On every board size

The switch in the corner of any bigger board, inside back-to-back pawn wall (black pawns below
row 5, white pawns from row 5 up). By the padding theorem (`Frame.lean`) its legal moves there
are the same moves, so the same White strategy keeps the switch shut, and the same Black
strategy gets through. -/

section anySize

variable {Vb : Variant}

/-- The closed set on a bigger board: a state of the switch, inside wall. -/
def InShutAt (p : Position) : Prop :=
  ∃ d ∈ shutStates, BoardOK 12 5 (realizeB d) ∧ p.board = embedBoard 12 5 (realizeB d) ∧
    p.turn = .black ∧ p.castling = ⟨false, false, false, false⟩ ∧ p.ep = none

theorem onBoard12 (s : Sq) : V12.onBoard s = inBox 12 s := onBoard_iff_inBox (M := 12) rfl

theorem realizeB_offBox (d : Diff) : ∀ s, inBox 12 s = false → realizeB d s = none := by
  intro s hs
  apply realizeB_off
  rw [onBoard12]
  exact hs

theorem castling_play_none {P : Position} (h : P.castling = ⟨false, false, false, false⟩)
    (m : Move) : (V12.play P m).castling = ⟨false, false, false, false⟩ := by
  cases m <;> simp [Variant.play, Variant.finish, h, Variant.updateCastling_none]

theorem boxMove_of_simple {m : Move} (h : simpleMove m = true) : BoxMove 12 m := by
  cases m <;> simp only [simpleMove, Bool.and_eq_true, reduceCtorEq] at h
  all_goals exact ⟨by rw [← onBoard12]; exact h.1,
    by rw [← onBoard12]; exact h.2⟩

theorem boardOK_play {P : Position} (hB : BoardOK 12 5 P.board) {m : Move}
    (hs : simpleMove m = true) (hk : postB 12 5 P.board m = true) :
    BoardOK 12 5 (V12.play P m).board := by
  have hbox := boxMove_of_simple hs
  cases m with
  | step f t | push f t | pawnCapture f t => exact keepsB_sound hB hbox.1 hbox.2 hk
  | _ => exact hbox.elim

theorem offBox_play {P : Position} (hP : ∀ s, inBox 12 s = false → P.board s = none) {m : Move}
    (hs : simpleMove m = true) : ∀ s, inBox 12 s = false → (V12.play P m).board s = none := by
  intro s hsb
  apply off_of_simple hs
  · intro x hx
    apply hP
    rw [← onBoard12]
    exact hx
  · rw [onBoard12]
    exact hsb

/-- **The closed set stays closed on every bigger board.** -/
theorem shut_any (hclosed : ∀ d ∈ shutStates, closedAt d = true) (hN : 12 ≤ Vb.N) :
    ∀ (k : Nat) (p : Position), InShutAt p → reaches Vb (9, 2) k p = false
  | 0, _, _ => rfl
  | k + 1, p, ⟨d, hd, hBd, hb, ht, hc, he⟩ => by
    have hM : V12.N = 12 := rfl
    have hr : (1 : Int) ≤ 5 ∧ (5 : Int) ≤ ((12 : Nat) : Int) := by decide
    have hcl := hclosed d hd
    simp only [closedAt, Bool.and_eq_true] at hcl
    obtain ⟨hfm, hsteps⟩ := hcl
    have hoff : ∀ s, inBox 12 s = false → (stateOf d).board s = none := realizeB_offBox d
    obtain ⟨hmo, hpost⟩ := frameMovesB_sound hM hfm hBd hoff
    have hb0 : p.board = (embedPos 12 5 (stateOf d)).board := hb
    have ht0 : p.turn = (embedPos 12 5 (stateOf d)).turn := ht
    have hc0 : p.castling = (embedPos 12 5 (stateOf d)).castling := hc
    have he0 : p.ep = (embedPos 12 5 (stateOf d)).ep := he
    unfold reaches
    rw [List.any_eq_false]
    intro m hm
    rw [Vb.legalMoves_congr hb0 ht0 hc0 he0, legalMoves_embed hM hN hr hmo hpost] at hm
    have hstep := List.all_eq_true.mp hsteps m hm
    unfold stepOK at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, decide_eq_true_eq] at hstep
    obtain ⟨⟨⟨⟨hsimple, hpm⟩, hqep⟩, hnotA⟩, hstrat⟩ := hstep
    have hbox : BoxMove 12 m := boxMove_of_simple hsimple
    obtain ⟨hqb, hqt, hqc, hqe⟩ := Vb.play_congr hb0 ht0 hc0 he0 m
    rw [play_embed (Vs := V12) hmo.castling hbox] at hqb hqt hqc hqe
    have hBq := boardOK_play (P := stateOf d) hBd hsimple hpm
    have hqcas := castling_play_none (P := stateOf d) hmo.castling m
    intro hreach
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at hreach
    rcases hreach with hA | ⟨⟨_, hne⟩, hall⟩
    · -- the queen is not on the A end
      rw [hqb] at hA
      simp only [embedPos] at hA
      rw [embedBoard_in (by decide)] at hA
      exact hnotA hA
    · split at hstrat
      · cases hstrat
      · rename_i r hr'
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hstrat
        obtain ⟨⟨⟨hrmem, hnext⟩, hpr⟩, hpawnr⟩ := hstrat
        have hnext' := hnext
        unfold nextOK at hnext'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext'
        obtain ⟨⟨⟨hrs, hmatch⟩, hep⟩, hcas⟩ := hnext'
        -- White's reply is legal on the big board too
        have hBqr := boardOK_play (P := V12.play (stateOf d) m) hBq hrs hpr
        obtain ⟨hrlegal, hrbox⟩ := legal_embed_of hM hN (Q := V12.play (stateOf d) m) hqep hqcas
          hBq hrmem (pawnOKB_sound hpawnr) hBqr
        rw [← Vb.legalMoves_congr hqb hqt hqc hqe] at hrlegal
        have := hall r hrlegal
        -- and the position after it is in the closed set on the big board
        have hoffr := offBox_play (offBox_play hoff hsimple) hrs
        obtain ⟨d', hd', hbd'⟩ := matchesState_sound hmatch (fun s hs => hoffr s
          (by rw [← onBoard12]; exact hs))
        obtain ⟨hrb, hrt, hrc, hre⟩ := Vb.play_congr hqb hqt hqc hqe r
        rw [play_embed (Vs := V12) hqcas hrbox] at hrb hrt hrc hre
        have hin : InShutAt (Vb.play (Vb.play p m) r) := by
          refine ⟨d', hd', hbd' ▸ hBqr, ?_, ?_, ?_, ?_⟩
          · rw [hrb]; simp only [embedPos]; rw [hbd']
          · rw [Vb.play_turn, Vb.play_turn, ht]; rfl
          · rw [hrc]; exact hcas
          · rw [hre]; exact hep
        rw [shut_any hclosed hN k _ hin] at this
        cases this

theorem switchB_boardOK : boardB V12 12 5 (realizeB []) = true := by decide +kernel

theorem embed_inShutAt : InShutAt (embedPos 12 5 switchFromB) :=
  ⟨[], by decide, boardB_sound rfl switchB_boardOK,
    by simp only [embedPos]; rw [switchFromB_board], rfl, rfl, rfl⟩

/-- **The switch stays shut forever, on every board size:** in the corner of any board of side
    at least 12, inside wall, Black's queen never gets from the B end to the A end. -/
theorem switch_shut_forever_any_size (Vb : Variant) (hN : 12 ≤ Vb.N) (k : Nat) :
    reaches Vb (9, 2) k (embedPos 12 5 switchFromB) = false :=
  shut_any shutStates_closed hN k _ embed_inShutAt

/-- The padding theorem's checks along Black's forward route and every White reply. -/
def fwdOK : Nat → Position → Bool
  | 0, _ => true
  | k + 1, p =>
    match blackStrategy p with
    | none => true
    | some m =>
      simpleMove m && postB 12 5 p.board m && pawnOKB 12 5 p m &&
        decide ((V12.play p m).ep = none) && frameMovesB V12 12 5 (V12.play p m) &&
        (V12.legalMoves (V12.play p m)).all fun r =>
          simpleMove r && decide ((V12.play (V12.play p m) r).ep = none) &&
            fwdOK k (V12.play (V12.play p m) r)

/-- **A route found on the small board works on every bigger board.** -/
theorem fwd_any (hN : 12 ≤ Vb.N) {g : Sq} (hg : inBox 12 g = true) :
    ∀ (k : Nat) (p : Position), BoardOK 12 5 p.board →
      (∀ s, inBox 12 s = false → p.board s = none) → p.ep = none →
      p.castling = ⟨false, false, false, false⟩ →
      reachesWith V12 blackStrategy g k p = true → fwdOK k p = true →
      ∀ p' : Position, p'.board = embedBoard 12 5 p.board → p'.turn = p.turn →
        p'.castling = p.castling → p'.ep = p.ep → reaches Vb g k p' = true
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [reachesWith] at h
  | k + 1, p, hB, hoff, hep, hcas, hrw, hfw, p', hb, ht, hc, he => by
    have hM : V12.N = 12 := rfl
    have hr : (1 : Int) ≤ 5 ∧ (5 : Int) ≤ ((12 : Nat) : Int) := by decide
    unfold reachesWith at hrw
    unfold fwdOK at hfw
    split at hrw
    · cases hrw
    · rename_i m hσ
      rw [hσ] at hfw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfw
      obtain ⟨⟨⟨⟨⟨hsm, hpm⟩, hpawn⟩, hqep⟩, hfmq⟩, hreplies⟩ := hfw
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at hrw
      obtain ⟨hmem, hwin⟩ := hrw
      -- Black's move is legal on the big board
      have hBq := boardOK_play (P := p) hB hsm hpm
      obtain ⟨hmb, hbox⟩ := legal_embed_of (Vb := Vb) hM hN hep hcas hB hmem (pawnOKB_sound hpawn) hBq
      have hb0 : p'.board = (embedPos 12 5 p).board := hb
      have ht0 : p'.turn = (embedPos 12 5 p).turn := ht
      have hc0 : p'.castling = (embedPos 12 5 p).castling := hc
      have he0 : p'.ep = (embedPos 12 5 p).ep := he
      rw [← Vb.legalMoves_congr hb0 ht0 hc0 he0] at hmb
      obtain ⟨hqb, hqt, hqc, hqe⟩ := Vb.play_congr hb0 ht0 hc0 he0 m
      rw [play_embed (Vs := V12) hcas hbox] at hqb hqt hqc hqe
      unfold reaches
      apply List.any_eq_true.mpr
      refine ⟨m, hmb, ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.all_eq_true]
      rcases hwin with hgoal | ⟨⟨hk, hne⟩, hall⟩
      · left
        rw [hqb]
        simp only [embedPos]
        rw [embedBoard_in hg]
        exact hgoal
      · right
        -- White's replies are the same on both boards
        have hoffq := offBox_play hoff hsm
        have hqcas := castling_play_none (P := p) hcas m
        obtain ⟨hmoq, hpostq⟩ := frameMovesB_sound hM hfmq hBq hoffq
        have hlq : ∀ r, r ∈ Vb.legalMoves (Vb.play p' m) ↔ r ∈ V12.legalMoves (V12.play p m) := by
          intro r
          rw [Vb.legalMoves_congr hqb hqt hqc hqe]
          exact legalMoves_embed hM hN hr hmoq hpostq r
        refine ⟨⟨hk, ?_⟩, fun r hr' => ?_⟩
        · -- White has a move on the big board, as on the small one
          cases hl : V12.legalMoves (V12.play p m) with
          | nil => rw [hl] at hne; cases hne
          | cons r0 rs =>
            have h0 : r0 ∈ Vb.legalMoves (Vb.play p' m) :=
              (hlq r0).mpr (by rw [hl]; exact List.mem_cons_self)
            cases hb' : Vb.legalMoves (Vb.play p' m) with
            | nil => rw [hb'] at h0; cases h0
            | cons _ _ => rfl
        · have hr0 := (hlq r).mp hr'
          obtain ⟨⟨hrs, hrep⟩, hfwr⟩ := hreplies r hr0
          have hrbox := boxMove_of_simple hrs
          obtain ⟨hrb, hrt, hrc, hre⟩ := Vb.play_congr hqb hqt hqc hqe r
          rw [play_embed (Vs := V12) hqcas hrbox] at hrb hrt hrc hre
          have hrpseudo : r ∈ V12.pseudoMoves (V12.play p m) := (List.mem_filter.mp hr0).1
          exact fwd_any hN hg k _ (hpostq r hrpseudo) (offBox_play hoffq hrs) hrep
            (castling_play_none hqcas r) (hall r hr0) hfwr _ hrb hrt hrc hre

theorem switchA_boardOK : boardB V12 12 5 switchFromA.board = true := by decide +kernel
theorem switch_forward_framed : fwdOK 4 switchFromA = true := by decide +kernel

theorem switchFromA_offBox : ∀ s, inBox 12 s = false → switchFromA.board s = none := by
  intro s hs
  have hs' : ¬(0 ≤ s.1 ∧ s.1 < ((12 : Nat) : Int) ∧ 0 ≤ s.2 ∧ s.2 < ((12 : Nat) : Int)) := by
    rw [← inBox_iff, hs]; simp
  exact boardOf_off _ 12 (by decide) (by decide) hs'

/-- **A → B is open on every board size:** in the corner of any board of side at least 12,
    inside wall, Black's queen gets through in 4 moves against every White reply. -/
theorem switch_forward_any_size (Vb : Variant) (hN : 12 ≤ Vb.N) :
    reaches Vb (3, 7) 4 (embedPos 12 5 switchFromA) = true :=
  fwd_any hN (by decide) 4 switchFromA (boardB_sound rfl switchA_boardOK) switchFromA_offBox rfl rfl
    switch_forward_cert switch_forward_framed _ rfl rfl rfl rfl

end anySize

end LatticeChess.Gadgets

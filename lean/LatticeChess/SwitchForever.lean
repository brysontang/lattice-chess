/-
  Lattice Chess N×N — The One-Way Switch Stays Shut Forever
  ========================================================
  `Switch.lean` checks the 12×12 switch: open A → B in 4 moves, and shut B → A for 4 moves.
  In Fraenkel and Lichtenstein's reduction a switch must stay shut for as long as it
  matters, and their timing constant grows with the formula, so a fixed number of moves is
  not enough. This file proves the switch is shut for every number of moves
  (`switch_shut_forever`).

  ### Method
  From the B end, with Black playing anything and White answering by `whiteStrategy`, only
  128 positions with Black to move ever arise (`shutStates`). Each is the switch board with
  at most nine squares changed: where the queen is (or that it has been captured, and by
  what), whether the gate pawn U and the plug pawn L are still there, and where the two
  tempo rooks stand. The kernel checks that this set is closed (`closedAt`, by
  `decide +kernel` in 16 chunks): from each position,
  * every Black move leaves the queen off the A end (9,2), and
  * White's strategy has a legal reply, which leads back into the set.

  The positions are stored as differences from `switchFromB`, and matched by comparing
  boards square by square. An induction on the number of moves (`shut_of_closed`) turns
  closure into the strategy-free statement for every `k`.
-/
import LatticeChess.Switch
import LatticeChess.Moves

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

/-- **Closure at one position:** every Black move is simple and keeps the queen off the A end,
    and then either White has no move or White's strategy answers legally, back into the
    set. -/
def closedAt (d : Diff) : Bool :=
  (V12.legalMoves (stateOf d)).all fun m =>
    simpleMove m && !decide ((V12.play (stateOf d) m).board (9, 2) = some ⟨.black, .Q⟩) &&
      ((V12.legalMoves (V12.play (stateOf d) m)).isEmpty ||
        match whiteStrategy (V12.play (stateOf d) m) with
        | none => false
        | some r => (V12.legalMoves (V12.play (stateOf d) m)).contains r &&
            nextOK (V12.play (stateOf d) m) r)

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
    have hcl := List.all_eq_true.mp (hclosed d hd)
    unfold reaches
    rw [List.any_eq_false]
    intro m hm
    rw [V12.legalMoves_congr hb0 ht0 hc0 he0] at hm
    have h := hcl m hm
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      Bool.or_eq_true] at h
    obtain ⟨⟨hsimple, hnotA⟩, hrest⟩ := h
    obtain ⟨hqb, hqt, hqc, hqe⟩ := V12.play_congr hb0 ht0 hc0 he0 m
    have hlq := V12.legalMoves_congr hqb hqt hqc hqe
    have hwq := whiteStrategy_congr hqb hqt hqc hqe
    intro hreach
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at hreach
    rcases hreach with hA | ⟨⟨_, hne⟩, hall⟩
    · exact hnotA (hqb ▸ hA)
    · rw [hlq] at hne hall
      rcases hrest with hempty | hstrat
      · rw [hempty] at hne; cases hne
      · rw [← hwq] at hstrat
        split at hstrat
        · cases hstrat
        · rename_i r hr
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hstrat
          obtain ⟨hrmem, hnext⟩ := hstrat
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

theorem switchFromB_inShut : InShut switchFromB := by
  refine ⟨[], by decide, ?_, rfl, rfl, rfl⟩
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

/-- **The switch stays shut B → A, forever:** whatever Black does, and however long it tries,
    its queen never gets from the B end to the A end. (`Switch.lean` checks the other
    direction: A → B is open, in 4 moves.) -/
theorem switch_shut_forever (k : Nat) : reaches V12 (9, 2) k switchFromB = false :=
  shut_of_closed shutStates_closed k switchFromB switchFromB_inShut

/-- The 4-move claim, as a special case. -/
theorem switch_backward_blocked : reaches V12 (9, 2) 4 switchFromB = false :=
  switch_shut_forever 4

end LatticeChess.Gadgets

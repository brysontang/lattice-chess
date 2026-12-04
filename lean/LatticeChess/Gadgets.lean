/-
  Lattice Chess N×N — Hardness Gadgets, Checked by the Kernel
  ===========================================================
  Building blocks of the Fraenkel–Lichtenstein reduction (docs/COMPLEXITY.md §4), built as
  concrete lattice-chess positions and checked against the rules in `LatticeChess.Rules`.

  Every theorem here is proved by `decide +kernel`: Lean's kernel runs the move generator on
  the position and checks the claim, so the proofs use only the standard axioms (no
  `native_decide`, which would trust compiled code).

  The gadgets follow F–L's design principles but are our own drawings: their figures are
  scaled-down sketches (their segments and shields must really be at least `U` long).

  ### The queen race (F–L's timing primitive)
  Each half of the board is a solid wall of one colour: white pawns facing up in the top
  half, black pawns facing down in the bottom half, meeting back to back so no pawn can
  move. Each queen sits in a staircase channel through its own colour's wall, which leads to
  the enemy king's pocket. A bishop stands under every white channel square (and over every
  black one), where a pawn would otherwise step into the channel. A queen needs one move
  per stair; the last move lands on the line to the enemy king and mates.

  These seven boards are checked by search. `RaceFamily.lean` proves the race for every route
  length and board size, and re-derives the outcomes checked here.
-/
import LatticeChess.Rules
import LatticeChess.ForcedWins

namespace LatticeChess.Gadgets

open LatticeChess.Rules

/-! ## Drawing positions -/

/-- `rows! ["PPk.", ...]` turns string literals into `List (List Char)` while elaborating,
    so the kernel works on plain character lists and never decodes strings. -/
macro "rows!" "[" ss:str,* "]" : term => do
  let rows ← ss.getElems.mapM fun s => do
    let cs : Array Lean.Term :=
      s.getString.toList.toArray.map fun c => ⟨(Lean.Syntax.mkCharLit c).raw⟩
    `([ $cs,* ])
  `([ $rows,* ])

/-- Uppercase is White, lowercase Black, `.` is empty; `N` is the knight (`leaper 1 2`). -/
def pieceOfChar (c : Char) : Option Piece :=
  let k : Option Kind :=
    match c.toUpper with
    | 'K' => some .K | 'Q' => some .Q | 'R' => some .R | 'B' => some .B
    | 'N' => some (.leaper 1 2) | 'P' => some .P
    | _ => none
  k.map fun k => ⟨if c.isUpper then .white else .black, k⟩

/-- The board drawn by `rows`, top row first (the top row is rank `N - 1`). -/
def boardOf (rows : List (List Char)) : Board := fun s =>
  if s.1 < 0 ∨ s.2 < 0 ∨ rows.length ≤ s.2.toNat then none
  else
    match rows[rows.length - 1 - s.2.toNat]? with
    | some row => (row[s.1.toNat]?).bind pieceOfChar
    | none => none

/-- A position with the given side to move, no castling rights, no en-passant trail and a
    fresh clock. -/
def ofRows (rows : List (List Char)) (turn : Color) : Position :=
  { board := boardOf rows, turn, castling := ⟨false, false, false, false⟩, ep := none,
    halfmove := 0 }

/-- Off the drawn rows and columns the board is empty. -/
theorem boardOf_off (rows : List (List Char)) (n : Nat) (hlen : rows.length = n)
    (hrow : ∀ r ∈ rows, r.length = n) {s : Sq}
    (hs : ¬(0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n)) : boardOf rows s = none := by
  unfold boardOf
  split
  · rfl
  · rename_i h
    split
    · rename_i row hr
      have hmem : row ∈ rows := List.mem_of_getElem? hr
      have := hrow row hmem
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rfl

/-! ## What we check -/

def Move.frm : Move → Sq
  | .step f _ | .push f _ | .pawnCapture f _ | .promote f _ _ | .enPassant f _ _
  | .castle f _ _ _ => f

/-- Squares of the side to move's pieces that have at least one legal move. -/
def movers (V : Variant) (p : Position) : List Sq :=
  ((V.legalMoves p).map Move.frm).eraseDups

/-! Forced wins (`Variant.winsWithin`, `Variant.losesWithin`) are defined in
`LatticeChess.ForcedWins`. -/

/-! ## The race boards (N = 16, the real 16×16 roster, fifty-move rule off) -/

/-- Lattice chess at N = 16: `generateBackRank(16)` and no fifty-move rule. -/
def V16 : Variant :=
  { N := 16, fiftyMoveRule := false,
    backRank := [.R, .leaper 1 3, .B, .leaper 1 2, .rider 1 2, .A, .C, .Q, .K, .C, .A,
                 .rider 1 2, .leaper 1 2, .B, .leaper 1 3, .R] }

/-- Race board: White's route needs 1 move, Black's 1. -/
def race11 : Position := ofRows rows! [
  "PPPPPPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "PPPkPPPPPPPPPPPP",
  "PPRP.PPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppp.prpp",
  "ppppppppppppKppp",
  "pppppppppppppppp",
  "pppppppppppppppp"] .white

/-- Race board: White's route needs 2 moves, Black's 1. -/
def race21 : Position := ofRows rows! [
  "PPPPPPPPPPPPPPPP",
  "PPPPPPkPPPPPPPPP",
  "PPPPP.PRPPPPPPPP",
  "PPPP.BPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppp.prpp",
  "ppppppppppppKppp",
  "pppppppppppppppp",
  "pppppppppppppppp"] .white

/-- Race board: White's route needs 1 move, Black's 2. -/
def race12 : Position := ofRows rows! [
  "PPPPPPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "PPPkPPPPPPPPPPPP",
  "PPRP.PPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppb.pppp",
  "pppppppprp.ppppp",
  "pppppppppKpppppp",
  "pppppppppppppppp"] .white

/-- Race board: White's route needs 2 moves, Black's 2. -/
def race22 : Position := ofRows rows! [
  "PPPPPPPPPPPPPPPP",
  "PPPPPPkPPPPPPPPP",
  "PPPPP.PRPPPPPPPP",
  "PPPP.BPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppb.pppp",
  "pppppppprp.ppppp",
  "pppppppppKpppppp",
  "pppppppppppppppp"] .white

/-- Race board: White's route needs 3 moves, Black's 2. -/
def race32 : Position := ofRows rows! [
  "PPPkPPPPPPPPPPPP",
  "PPRP.PPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPP.BPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppb.pppp",
  "pppppppprp.ppppp",
  "pppppppppKpppppp",
  "pppppppppppppppp"] .white

/-- Race board: White's route needs 2 moves, Black's 3. -/
def race23 : Position := ofRows rows! [
  "PPPPPPPPPPPPPPPP",
  "PPPPPPkPPPPPPPPP",
  "PPPPP.PRPPPPPPPP",
  "PPPP.BPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppb.pppp",
  "pppppppppp.bpppp",
  "ppppppppppp.prpp",
  "ppppppppppppKppp"] .white

/-- Race board: White's route needs 3 moves, Black's 3. -/
def race33 : Position := ofRows rows! [
  "PPPkPPPPPPPPPPPP",
  "PPRP.PPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPP.BPPPPPPPPPP",
  "PPPPB.PPPPPPPPPP",
  "PPPPQBPPPPPPPPPP",
  "PPPPBPPPPPPPPPPP",
  "PPPPPPPPPPPPPPPP",
  "pppppppppppppppp",
  "pppppppppppbpppp",
  "ppppppppppbqpppp",
  "pppppppppp.bpppp",
  "ppppppppppb.pppp",
  "pppppppppp.bpppp",
  "ppppppppppp.prpp",
  "ppppppppppppKppp"] .white

/-! ## Checked claims

For every race board: only the two queens can move (every wall piece and both kings are
stuck), neither king starts in check, the side to move (White) wins exactly when its route
is not longer than Black's, and never sooner than its route allows. -/

theorem race11_only_queens_move :
    movers V16 race11 = [(4, 10)] ∧ movers V16 { race11 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race11_no_check :
    V16.inCheck race11.board .white = false ∧ V16.inCheck race11.board .black = false := by
  decide +kernel

/-- White's route (1) is not longer than Black's (1): White mates in 1. -/
theorem race11_white_wins : V16.winsWithin 1 race11 = true := by decide +kernel

theorem race21_only_queens_move :
    movers V16 race21 = [(4, 10)] ∧ movers V16 { race21 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race21_no_check :
    V16.inCheck race21.board .white = false ∧ V16.inCheck race21.board .black = false := by
  decide +kernel

/-- White's route (2) is longer than Black's (1): whatever White plays, Black mates in 1. -/
theorem race21_white_loses : V16.losesWithin 1 race21 = true := by decide +kernel

/-- No shortcut: White cannot mate in fewer than 2 moves. -/
theorem race21_not_sooner : V16.winsWithin 1 race21 = false := by decide +kernel

theorem race12_only_queens_move :
    movers V16 race12 = [(4, 10)] ∧ movers V16 { race12 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race12_no_check :
    V16.inCheck race12.board .white = false ∧ V16.inCheck race12.board .black = false := by
  decide +kernel

/-- White's route (1) is not longer than Black's (2): White mates in 1. -/
theorem race12_white_wins : V16.winsWithin 1 race12 = true := by decide +kernel

theorem race22_only_queens_move :
    movers V16 race22 = [(4, 10)] ∧ movers V16 { race22 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race22_no_check :
    V16.inCheck race22.board .white = false ∧ V16.inCheck race22.board .black = false := by
  decide +kernel

/-- White's route (2) is not longer than Black's (2): White mates in 2. -/
theorem race22_white_wins : V16.winsWithin 2 race22 = true := by decide +kernel

/-- No shortcut: White cannot mate in fewer than 2 moves. -/
theorem race22_not_sooner : V16.winsWithin 1 race22 = false := by decide +kernel

theorem race32_only_queens_move :
    movers V16 race32 = [(4, 10)] ∧ movers V16 { race32 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race32_no_check :
    V16.inCheck race32.board .white = false ∧ V16.inCheck race32.board .black = false := by
  decide +kernel

/-- White's route (3) is longer than Black's (2): whatever White plays, Black mates in 2. -/
theorem race32_white_loses : V16.losesWithin 2 race32 = true := by decide +kernel

/-- No shortcut: White cannot mate in fewer than 3 moves. -/
theorem race32_not_sooner : V16.winsWithin 2 race32 = false := by decide +kernel

theorem race23_only_queens_move :
    movers V16 race23 = [(4, 10)] ∧ movers V16 { race23 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race23_no_check :
    V16.inCheck race23.board .white = false ∧ V16.inCheck race23.board .black = false := by
  decide +kernel

/-- White's route (2) is not longer than Black's (3): White mates in 2. -/
theorem race23_white_wins : V16.winsWithin 2 race23 = true := by decide +kernel

/-- No shortcut: White cannot mate in fewer than 2 moves. -/
theorem race23_not_sooner : V16.winsWithin 1 race23 = false := by decide +kernel

theorem race33_only_queens_move :
    movers V16 race33 = [(4, 10)] ∧ movers V16 { race33 with turn := .black } = [(11, 5)] := by
  decide +kernel

theorem race33_no_check :
    V16.inCheck race33.board .white = false ∧ V16.inCheck race33.board .black = false := by
  decide +kernel

/-- White's route (3) is not longer than Black's (3): White mates in 3. -/
theorem race33_white_wins : V16.winsWithin 3 race33 = true := by decide +kernel

/-- No shortcut: White cannot mate in fewer than 3 moves. -/
theorem race33_not_sooner : V16.winsWithin 2 race33 = false := by decide +kernel

/-! ## The same race with the fifty-move rule switched on

The rule cannot spoil a forced win that fits on the clock (`winsWithin50_of_room`): here the
whole race takes 6 plies, far below the 16×16 limit of 2·L(16) = 200 plies. -/

/-- Lattice chess at N = 16 with the default fifty-move rule. -/
def V16rule : Variant := { V16 with fiftyMoveRule := true }

theorem race33_white_wins_with_fifty_move_rule : V16rule.winsWithin50 3 race33 = true :=
  V16rule.winsWithin50_of_room 3 race33 (by decide) (by decide +kernel)

end LatticeChess.Gadgets

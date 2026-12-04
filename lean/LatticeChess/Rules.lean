/-
  Lattice Chess N×N — Executable Rules
  ====================================
  A line-by-line port of the rules engine in `src/engine/` (geometry.js, setup.js and
  board.js) as pure Lean functions: piece geometry, pseudo-legal and legal move
  generation, move execution, check, castling, generalized en passant, promotion and
  game status. Nothing here is axiomatized: the rules *are* these definitions.

  Fidelity to the JavaScript engine is tested, not proved: `lake exe crosscheck`
  (driven by `npm run crosscheck`) compares perft node counts and game status on
  hundreds of positions exported from the JS engine. Theorems about these rules live in
  `LatticeChess/GameLength.lean`.

  Deliberate representation choices (equivalent on every position reachable in play):
  * the board is a function `Sq → Option Piece` instead of an array;
  * check detection scans for the king instead of tracking `kingPos`;
  * attacks are computed piece-by-piece instead of by the engine's ray-from-target
    lookup tables (the two agree because every D₄ orbit is closed under negation);
  * unbounded riders get step cap `N`, enough to cross any N×N board.
-/
import LatticeChess
import LatticeChess.Complexity

namespace LatticeChess.Rules

open LatticeChess (d4Orbit d4Raw pawnInitialPush castleDistance leaperStepCap obliqueRiderStepCap)
open LatticeChess.Complexity (fiftyMoveLimit)

/-! ## Pieces, squares, boards -/

inductive Color where
  | white
  | black
  deriving DecidableEq, Repr, Inhabited

def Color.opp : Color → Color
  | .white => .black
  | .black => .white

/-- Piece kinds. `leaper a b` is the `(a, b)` leaper family (the Knight is `leaper 1 2`,
    the Camel `leaper 1 3`, …, procedural `L_a_b`); `rider a b` is the oblique rider family
    (Nightrider `rider 1 2`, …, procedural `R_a_b`). -/
inductive Kind where
  | K | P | Q | R | B | A | C | AM
  | leaper (a b : Nat)
  | rider (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq, Repr, Inhabited

/-- A square `(file, rank)`. White's back rank is rank 0. -/
abbrev Sq := Int × Int

abbrev Board := Sq → Option Piece

/-- Overwrite one square. -/
def Board.set (b : Board) (s : Sq) (x : Option Piece) : Board :=
  fun t => if t = s then x else b t

/-! ## Variants: board size, roster and rule parameters -/

/-- A lattice-chess variant: board size, back-rank roster (files `0 … N-1`), and the two
    engine options. The roster is a parameter, so every theorem holds for any roster. -/
structure Variant where
  N : Nat
  backRank : List Kind
  adaptive : Bool := true
  fiftyMoveRule : Bool := true

namespace Variant

variable (V : Variant)

/-- `leaperStepCap` in geometry.js (always 1 in classic mode). -/
def leaperCap (b : Nat) : Nat := if V.adaptive then leaperStepCap b V.N else 1

/-- `obliqueRiderStepCap` in geometry.js (unbounded, i.e. `N`, when `b ≤ 1`). -/
def riderCap (b : Nat) : Nat := if b ≤ 1 then V.N else obliqueRiderStepCap b V.N

/-- Move atoms `(a, b, cap)` of each kind, as in `getPieceDefinition`. -/
def atoms : Kind → List (Nat × Nat × Nat)
  | .K => [(0, 1, 1), (1, 1, 1)]
  | .P => []
  | .Q => [(0, 1, V.N), (1, 1, V.N)]
  | .R => [(0, 1, V.N)]
  | .B => [(1, 1, V.N)]
  | .A => [(1, 1, V.N), (1, 2, V.leaperCap 2)]
  | .C => [(0, 1, V.N), (1, 2, V.leaperCap 2)]
  | .AM => [(0, 1, V.N), (1, 1, V.N), (1, 2, V.leaperCap 2)]
  | .leaper a b => [(a, b, V.leaperCap b)]
  | .rider a b => [(a, b, V.riderCap b)]

def onBoard (s : Sq) : Bool :=
  decide (0 ≤ s.1 ∧ s.1 < V.N ∧ 0 ≤ s.2 ∧ s.2 < V.N)

/-- All squares in engine index order `y * N + x`. -/
def squares : List Sq :=
  (List.range V.N).flatMap fun (y : Nat) => (List.range V.N).map fun (x : Nat) => ((x : Int), (y : Int))

def homeRank : Color → Int
  | .white => 0
  | .black => V.N - 1

def startRank : Color → Int
  | .white => 1
  | .black => V.N - 2

def promoRank : Color → Int
  | .white => V.N - 1
  | .black => 0

/-- First index of `k` in a list. -/
def indexOf? (k : Kind) : List Kind → Option Nat
  | [] => none
  | x :: xs => if x = k then some 0 else (indexOf? k xs).map (· + 1)

def kingFile : Option Int := (indexOf? .K V.backRank).map fun n => (n : Int)

def leftRookFile : Option Int := if V.backRank.head? = some .R then some 0 else none

def rightRookFile : Option Int :=
  if V.backRank.getLast? = some .R then some ((V.N : Int) - 1) else none

/-- Promotion targets: every distinct non-royal, non-pawn kind in the roster. -/
def promotionKinds : List Kind :=
  (V.backRank.filter fun k => k ≠ .K ∧ k ≠ .P).eraseDups

end Variant

def pawnDir : Color → Int
  | .white => 1
  | .black => -1

/-! ## Positions and moves -/

/-- Castling rights: `wl` = White toward file 0, `wr` = White toward file `N-1`, etc. -/
structure Castling where
  wl : Bool
  wr : Bool
  bl : Bool
  br : Bool
  deriving DecidableEq, Repr, Inhabited

def Castling.get (cr : Castling) : Color → Bool → Bool
  | .white, false => cr.wl
  | .white, true => cr.wr
  | .black, false => cr.bl
  | .black, true => cr.br

/-- The en-passant trail left by a pawn push of two or more squares: every skipped rank on
    `file` is a capture target, and `cap` is the square of the pawn that can be taken. -/
structure EpTrail where
  file : Int
  ranks : List Int
  cap : Sq
  deriving DecidableEq, Repr, Inhabited

structure Position where
  board : Board
  turn : Color
  castling : Castling
  ep : Option EpTrail
  halfmove : Nat

inductive Move where
  /-- A non-pawn piece moves from `frm` to `to`, capturing whatever stands there. -/
  | step (frm to : Sq)
  /-- A non-promoting pawn push of one or more squares. -/
  | push (frm to : Sq)
  /-- A non-promoting diagonal pawn capture. -/
  | pawnCapture (frm to : Sq)
  /-- A pawn push or capture onto the last rank, promoting to `k`. -/
  | promote (frm to : Sq) (k : Kind)
  /-- An en-passant capture of the pawn standing on `cap`. -/
  | enPassant (frm to cap : Sq)
  /-- Castling: the king goes `frm → to`, the rook `rookFrom → rookTo`. -/
  | castle (frm to rookFrom rookTo : Sq)
  deriving DecidableEq, Repr, Inhabited

namespace Variant

variable (V : Variant)

/-! ## Rays and attacks -/

/-- Walk from `cur` along `v` for at most `n` steps, stopping at the board edge and at
    (and including) the first occupied square. -/
def walk (bd : Board) (v : Sq) : Sq → Nat → List Sq
  | _, 0 => []
  | cur, n + 1 =>
    let nxt : Sq := (cur.1 + v.1, cur.2 + v.2)
    if V.onBoard nxt then
      match bd nxt with
      | none => nxt :: walk bd v nxt n
      | some _ => [nxt]
    else []

/-- Does the piece `pc` standing on `s` attack square `t`? -/
def attacksFrom (bd : Board) (s : Sq) (pc : Piece) (t : Sq) : Bool :=
  match pc.kind with
  | .P => decide (t.2 = s.2 + pawnDir pc.color ∧ (t.1 = s.1 + 1 ∨ t.1 = s.1 - 1))
  | k => (V.atoms k).any fun (a, b, cap) =>
      -- `d4Raw` has the same members as `d4Orbit` (`mem_d4Orbit_iff`) and skips the dedup.
      (d4Raw a b).any fun v => (V.walk bd v s cap).contains t

/-- `isSquareAttacked` in board.js. -/
def attacked (bd : Board) (t : Sq) (byColor : Color) : Bool :=
  V.squares.any fun s =>
    match bd s with
    | some pc => decide (pc.color = byColor) && V.attacksFrom bd s pc t
    | none => false

def kingSq? (bd : Board) (c : Color) : Option Sq :=
  V.squares.find? fun s => decide (bd s = some ⟨c, .K⟩)

def inCheck (bd : Board) (c : Color) : Bool :=
  match V.kingSq? bd c with
  | some k => V.attacked bd k c.opp
  | none => false

/-! ## Pseudo-legal move generation -/

/-- Moves of a non-pawn piece along its lattice atoms. -/
def officerMoves (bd : Board) (s : Sq) (pc : Piece) : List Move :=
  (V.atoms pc.kind).flatMap fun (a, b, cap) =>
    (d4Orbit a b).flatMap fun v =>
      (V.walk bd v s cap).filterMap fun t =>
        match bd t with
        | some q => if q.color = pc.color then none else some (.step s t)
        | none => some (.step s t)

def pawnMoves (p : Position) (s : Sq) (c : Color) : List Move :=
  let bd := p.board
  let dir := pawnDir c
  let maxPush := if s.2 = V.startRank c then pawnInitialPush V.N else 1
  let pushTargets := (V.walk bd (0, dir) s maxPush).filter fun t => decide (bd t = none)
  let pushes := pushTargets.flatMap fun t =>
    if t.2 = V.promoRank c then V.promotionKinds.map (Move.promote s t) else [Move.push s t]
  let captures := [(-1 : Int), 1].flatMap fun dx =>
    let t : Sq := (s.1 + dx, s.2 + dir)
    if V.onBoard t then
      match bd t with
      | some q =>
        if q.color = c then []
        else if t.2 = V.promoRank c then V.promotionKinds.map (Move.promote s t)
        else [Move.pawnCapture s t]
      | none =>
        match p.ep with
        | some e =>
          if e.file = t.1 ∧ t.2 ∈ e.ranks ∧ bd e.cap = some ⟨c.opp, .P⟩ then
            [Move.enPassant s t e.cap]
          else []
        | none => []
    else []
  pushes ++ captures

/-- Files strictly between `a` and `b`. -/
def between (a b : Int) : List Int :=
  if a < b then (List.range (b - a - 1).toNat).map fun (i : Nat) => a + 1 + i
  else (List.range (a - b - 1).toNat).map fun (i : Nat) => b + 1 + i

/-- Generalized castling toward the left (`right = false`) or right corner rook. -/
def tryCastle (p : Position) (s : Sq) (right : Bool) : List Move :=
  let c := p.turn
  let home := V.homeRank c
  match (if right then V.rightRookFile else V.leftRookFile) with
  | none => []
  | some rf =>
    if p.castling.get c right = true ∧ p.board (rf, home) = some ⟨c, .R⟩ then
      let x := s.1
      let dir : Int := if rf > x then 1 else -1
      let span := (rf - x).natAbs
      if span < 2 then []
      else if (between x rf).all (fun f => decide (p.board (f, home) = none)) then
        let dist : Nat := min (castleDistance V.N) (span - 1)
        let kd := x + dir * dist
        let rd := kd - dir
        let path := (List.range (dist + 1)).map fun (i : Nat) => x + dir * i
        if path.all (fun f => !V.attacked p.board (f, home) c.opp) then
          [Move.castle s (kd, home) (rf, home) (rd, home)]
        else []
      else []
    else []

def castleMoves (p : Position) (s : Sq) : List Move :=
  if s.2 = V.homeRank p.turn ∧ V.kingFile = some s.1 then
    V.tryCastle p s true ++ V.tryCastle p s false
  else []

/-- `generatePseudoLegalMoves` in board.js. -/
def pseudoMoves (p : Position) : List Move :=
  V.squares.flatMap fun s =>
    match p.board s with
    | some pc =>
      if pc.color = p.turn then
        match pc.kind with
        | .P => V.pawnMoves p s pc.color
        | .K => V.officerMoves p.board s pc ++ V.castleMoves p s
        | _ => V.officerMoves p.board s pc
      else []
    | none => []

/-! ## Making a move -/

/-- The trail left by a pawn push `f → t` (skipped ranks, if it moved two or more). -/
def epTrailOf (f t : Sq) : Option EpTrail :=
  let d := t.2 - f.2
  if 2 ≤ d.natAbs then
    let dir : Int := if 0 < d then 1 else -1
    some { file := f.1, ranks := (List.range (d.natAbs - 1)).map (fun (i : Nat) => f.2 + dir * ((i : Int) + 1)),
           cap := t }
  else none

/-- Castling-rights update of `makeMoveFast`: a king move clears its side's rights, and any
    move from or to a corner-rook square clears that corner's right. -/
def updateCastling (cr : Castling) (c : Color) (kingMoved : Bool) (f t : Sq) : Castling :=
  let cr :=
    if kingMoved then
      match c with
      | .white => { cr with wl := false, wr := false }
      | .black => { cr with bl := false, br := false }
    else cr
  let touches (sq : Sq) : Bool := decide (f = sq ∨ t = sq)
  let cr :=
    match V.leftRookFile with
    | some lf => { cr with wl := cr.wl && !touches (lf, 0), bl := cr.bl && !touches (lf, (V.N : Int) - 1) }
    | none => cr
  match V.rightRookFile with
  | some rf => { cr with wr := cr.wr && !touches (rf, 0), br := cr.br && !touches (rf, (V.N : Int) - 1) }
  | none => cr

def isKindAt (bd : Board) (s : Sq) (k : Kind) : Bool :=
  match bd s with
  | some pc => decide (pc.kind = k)
  | none => false

/-- Common bookkeeping after the board update: turn, castling, en passant, half-move clock
    (reset by any pawn move or capture, exactly as `makeMoveFast`). -/
def finish (p : Position) (bd : Board) (f t : Sq) (captured : Bool) (ep : Option EpTrail) :
    Position :=
  { board := bd
    turn := p.turn.opp
    castling := V.updateCastling p.castling p.turn (isKindAt p.board f .K) f t
    ep := ep
    halfmove := if isKindAt p.board f .P || captured then 0 else p.halfmove + 1 }

/-- `makeMoveFast` in board.js. -/
def play (p : Position) : Move → Position
  | .step f t =>
    V.finish p ((p.board.set f none).set t (p.board f)) f t (p.board t).isSome none
  | .push f t =>
    V.finish p ((p.board.set f none).set t (p.board f)) f t false (epTrailOf f t)
  | .pawnCapture f t =>
    V.finish p ((p.board.set f none).set t (p.board f)) f t (p.board t).isSome none
  | .promote f t k =>
    V.finish p ((p.board.set f none).set t (some ⟨p.turn, k⟩)) f t (p.board t).isSome none
  | .enPassant f t cap =>
    V.finish p (((p.board.set f none).set cap none).set t (p.board f)) f t true none
  | .castle f t rf rt =>
    V.finish p ((((p.board.set f none).set rf none).set t (p.board f)).set rt (p.board rf))
      f t false none

/-- `generateLegalMoves`: pseudo-legal moves that do not leave the mover's king attacked. -/
def legalMoves (p : Position) : List Move :=
  (V.pseudoMoves p).filter fun m => !V.inCheck (V.play p m).board p.turn

/-! ## Game status -/

def isMinor : Kind → Bool
  | .B => true
  | .leaper _ _ => true
  | _ => false

/-- Color-bound minors: every atom has `a + b` even. -/
def colorBoundMinor : Kind → Bool
  | .B => true
  | .leaper a b => decide ((a + b) % 2 = 0)
  | _ => false

/-- `isInsufficientMaterial` in board.js. -/
def insufficient (bd : Board) : Bool :=
  let others := (V.squares.filterMap fun s => (bd s).map (s, ·)).filter fun (_, pc) => pc.kind ≠ .K
  if others.any (fun (_, pc) => !isMinor pc.kind) then false
  else
    match others with
    | [] => true
    | [_] => true
    | [(s₁, p₁), (s₂, p₂)] =>
      decide (p₁.color ≠ p₂.color) && colorBoundMinor p₁.kind && colorBoundMinor p₂.kind &&
        decide ((s₁.1 + s₁.2) % 2 = (s₂.1 + s₂.2) % 2)
    | _ => false

inductive Outcome where
  | checkmate (winner : Color)
  | stalemate
  | repetition
  | fiftyMove
  | insufficient
  | ongoing
  deriving DecidableEq, Repr

/-- `getStatus` in board.js; `repCount` is how often the current position has occurred. -/
def status (p : Position) (repCount : Nat) : Outcome :=
  if (V.legalMoves p).isEmpty then
    if V.inCheck p.board p.turn then .checkmate p.turn.opp else .stalemate
  else if 3 ≤ repCount then .repetition
  else if V.fiftyMoveRule = true ∧ 2 * fiftyMoveLimit V.N ≤ p.halfmove then .fiftyMove
  else if V.insufficient p.board then .insufficient
  else .ongoing

/-- What the engine's Zobrist hash identifies: placement, side to move, castling rights and
    the en-passant file. Two positions with equal keys count as a repetition. -/
structure Key where
  squares : List (Option Piece)
  turn : Color
  castling : Castling
  epFile : Option Int
  deriving DecidableEq

def key (p : Position) : Key :=
  ⟨V.squares.map p.board, p.turn, p.castling, p.ep.map (·.file)⟩

/-! ## The starting position and perft -/

def initial : Position :=
  { board := fun s =>
      if V.onBoard s then
        if s.2 = 0 then (V.backRank[s.1.toNat]?).map (⟨.white, ·⟩)
        else if s.2 = 1 then some ⟨.white, .P⟩
        else if s.2 = (V.N : Int) - 2 then some ⟨.black, .P⟩
        else if s.2 = (V.N : Int) - 1 then (V.backRank[s.1.toNat]?).map (⟨.black, ·⟩)
        else none
      else none
    turn := .white
    castling := ⟨V.leftRookFile.isSome, V.rightRookFile.isSome,
                 V.leftRookFile.isSome, V.rightRookFile.isSome⟩
    ep := none
    halfmove := 0 }

/-- Perft: the number of legal move sequences of length `d`. -/
def perft (p : Position) : Nat → Nat
  | 0 => 1
  | d + 1 =>
    let ms := V.legalMoves p
    if d = 0 then ms.length
    else ms.foldl (fun acc m => acc + perft (V.play p m) d) 0

end Variant

/-- Standard FIDE chess is lattice chess at N = 8 with the classic roster. -/
def fide : Variant :=
  { N := 8, backRank := [.R, .leaper 1 2, .B, .Q, .K, .B, .leaper 1 2, .R] }

end LatticeChess.Rules

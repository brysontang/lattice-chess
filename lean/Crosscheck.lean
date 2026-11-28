/-
  Differential test of the Lean rules (`LatticeChess.Rules`) against the JS engine.

  Reads positions exported by `scripts/export-crosscheck.mjs` (one per line, on stdin or
  from a file argument), recomputes perft, the root divide and the game status with the
  Lean rules, and reports every disagreement. Exit code 0 iff everything agrees.
-/
import LatticeChess.Rules

open LatticeChess.Rules

def namedFamilies : List (String × String × Nat × Nat) :=
  [("N", "NR", 1, 2), ("CM", "CR", 1, 3), ("Z", "ZR", 2, 3), ("G", "GR", 1, 4),
   ("AN", "AR", 3, 4), ("IB", "IR", 1, 5), ("FL", "FR", 2, 5), ("ST", "SR", 3, 5),
   ("CN", "XR", 1, 6), ("LX", "LR", 4, 5)]

def parseKind (s : String) : Option Kind :=
  match s with
  | "K" => some .K | "P" => some .P | "Q" => some .Q | "R" => some .R | "B" => some .B
  | "A" => some .A | "C" => some .C | "AM" => some .AM
  | _ =>
    match namedFamilies.find? (fun (l, _, _, _) => l = s) with
    | some (_, _, a, b) => some (.leaper a b)
    | none =>
      match namedFamilies.find? (fun (_, r, _, _) => r = s) with
      | some (_, _, a, b) => some (.rider a b)
      | none =>
        match s.splitOn "_" with
        | ["L", a, b] => do pure (.leaper (← a.toNat?) (← b.toNat?))
        | ["R", a, b] => do pure (.rider (← a.toNat?) (← b.toNat?))
        | _ => none

def kindCode : Kind → String
  | .K => "K" | .P => "P" | .Q => "Q" | .R => "R" | .B => "B"
  | .A => "A" | .C => "C" | .AM => "AM"
  | .leaper a b =>
    match namedFamilies.find? (fun (_, _, a', b') => a' = a ∧ b' = b) with
    | some (l, _, _, _) => l
    | none => s!"L_{a}_{b}"
  | .rider a b =>
    match namedFamilies.find? (fun (_, _, a', b') => a' = a ∧ b' = b) with
    | some (_, r, _, _) => r
    | none => s!"R_{a}_{b}"

def parsePiece (s : String) : Option (Option Piece) :=
  if s = "." then some none
  else
    let color := if s.startsWith "w" then some Color.white
      else if s.startsWith "b" then some Color.black else none
    match color, parseKind (s.drop 1).toString with
    | some c, some k => some (some ⟨c, k⟩)
    | _, _ => none

def parseColor (s : String) : Option Color :=
  if s = "w" then some .white else if s = "b" then some .black else none

def parseEp (s : String) : Option (Option EpTrail) :=
  if s = "-" then some none
  else match s.splitOn ":" with
    | [file, ranks, cap] => do
      let file ← file.toInt?
      let ranks ← (ranks.splitOn "/").mapM String.toInt?
      let cap ← match cap.splitOn "/" with
        | [x, y] => do pure ((← x.toInt?), (← y.toInt?))
        | _ => none
      pure (some ⟨file, ranks, cap⟩)
    | _ => none

def sqStr (s : Sq) : String := s!"{s.1}.{s.2}"

/-- Same notation as `moveStr` in scripts/export-crosscheck.mjs. Castling is labelled: on
    small boards it moves the king one file, like an ordinary king step. -/
def moveStr : Move → String
  | .step f t | .push f t | .pawnCapture f t | .enPassant f t _ => s!"{sqStr f}-{sqStr t}"
  | .castle f t _ _ => s!"{sqStr f}-{sqStr t}=castle"
  | .promote f t k => s!"{sqStr f}-{sqStr t}={kindCode k}"

def statusStr : Variant.Outcome → String
  | .checkmate .white => "checkmate-w"
  | .checkmate .black => "checkmate-b"
  | .stalemate => "stalemate"
  | .repetition => "repetition"
  | .fiftyMove => "fifty"
  | .insufficient => "insufficient"
  | .ongoing => "ongoing"

/-- An array-backed board. -/
def arrayBoard (V : Variant) (arr : Array (Option Piece)) : Board :=
  fun s => if V.onBoard s then (arr[(s.2 * V.N + s.1).toNat]?).join else none

def parseDivideEntry (e : String) : Except String (String × Nat) :=
  match e.splitOn ":" with
  | [m, n] =>
    match n.toNat? with
    | some n => pure (m, n)
    | none => throw "bad divide count"
  | _ => throw "bad divide entry"

structure Case where
  V : Variant
  pos : Position
  depth : Nat
  perft : Nat
  status : String
  divide : List (String × Nat)
  label : String

def parseCase (line : String) : Except String Case := do
  let f := (line.splitOn " ").toArray
  if f.size < 14 then throw s!"expected 14 fields, got {f.size}"
  let get (i : Nat) : String := f[i]!
  let some N := (get 0).toNat? | throw "bad N"
  let some backRank := ((get 3).splitOn ",").mapM parseKind | throw "bad back rank"
  let V : Variant := { N, backRank, adaptive := get 1 = "1", fiftyMoveRule := get 2 = "1" }
  let some turn := parseColor (get 4) | throw "bad turn"
  let cs := (get 5).toList.map (· == '1')
  let castling : Castling := ⟨cs[0]!, cs[1]!, cs[2]!, cs[3]!⟩
  let some ep := parseEp (get 6) | throw "bad ep"
  let some halfmove := (get 7).toNat? | throw "bad halfmove"
  let some cells := ((get 8).splitOn ",").mapM parsePiece | throw "bad board"
  if cells.length ≠ N * N then throw "board size mismatch"
  let board := arrayBoard V cells.toArray
  let some depth := (get 9).toNat? | throw "bad depth"
  let some perft := (get 10).toNat? | throw "bad perft"
  let divide ← if get 12 = "-" then pure [] else ((get 12).splitOn ";").mapM parseDivideEntry
  pure { V, pos := { board, turn, castling, ep, halfmove }, depth, perft,
         status := get 11, divide, label := get 13 }

/-- Play a move and copy the resulting board into an array, so lookups stay O(1) instead of
    walking a growing chain of `Board.set` closures. The array is built as a plain value
    first: a definition that *returns* the board closure would be eta-expanded by the
    compiler and rebuild the array on every lookup. -/
def playFlat (V : Variant) (p : Position) (m : Move) : Position :=
  let q := V.play p m
  let arr : Array (Option Piece) := (V.squares.map q.board).toArray
  { q with board := arrayBoard V arr }

/-- `Variant.perft` on array-backed boards (same legal moves and `play`, faster lookups). -/
def perftFast (V : Variant) (p : Position) : Nat → Nat
  | 0 => 1
  | d + 1 =>
    let ms := V.legalMoves p
    if d = 0 then ms.length
    else ms.foldl (fun acc m => acc + perftFast V (playFlat V p m) d) 0

/-- Check one case; returns the list of disagreements. -/
def check (c : Case) : List String := Id.run do
  let V := c.V
  let p := c.pos
  let mut errs : List String := []
  let st := statusStr (V.status p 1)
  if st ≠ c.status then errs := errs ++ [s!"status: lean {st}, js {c.status}"]
  let legal := V.legalMoves p
  let leanRoot := (legal.map moveStr).mergeSort (· ≤ ·)
  let jsRoot := (c.divide.map (·.1)).mergeSort (· ≤ ·)
  if leanRoot ≠ jsRoot then
    let missing := jsRoot.filter (· ∉ leanRoot)
    let extra := leanRoot.filter (· ∉ jsRoot)
    errs := errs ++ [s!"root moves differ: missing {missing}, extra {extra}"]
  else
    -- Compare the root divide as a multiset of (move, count) pairs, and the total.
    let leanDivide := legal.map fun m => (moveStr m, perftFast V (playFlat V p m) (c.depth - 1))
    let key (e : String × Nat) : String := s!"{e.1}:{e.2}"
    let leanSorted := (leanDivide.map key).mergeSort (· ≤ ·)
    let jsSorted := (c.divide.map key).mergeSort (· ≤ ·)
    if leanSorted ≠ jsSorted then
      let onlyLean := leanSorted.filter (· ∉ jsSorted)
      let onlyJs := jsSorted.filter (· ∉ leanSorted)
      errs := errs ++ [s!"divide differs: lean only {onlyLean}, js only {onlyJs}"]
    let total := if c.depth = 0 then 1 else (leanDivide.map (·.2)).sum
    if total ≠ c.perft then errs := errs ++ [s!"perft: lean {total}, js {c.perft}"]
  errs

def fideStartPerft : List (Nat × Nat) := [(1, 20), (2, 400), (3, 8902), (4, 197281)]

def main (args : List String) : IO UInt32 := do
  -- Built-in sanity check (the FIDE starting position), run alongside the positions below.
  let fideTask := Task.spawn fun _ => fideStartPerft.map fun (d, _) => fide.perft fide.initial d
  let mut failures := 0
  let input ← match args with
    | [path] => IO.FS.readFile path
    | _ => (← IO.getStdin).readToEnd
  let lines := (input.splitOn "\n").filter (· ≠ "")
  -- Check positions in parallel (one task each); report in input order.
  let jobs := lines.map fun line =>
    match parseCase line with
    | .error e => (line, Except.error e, Task.pure [])
    | .ok c => (line, Except.ok c, Task.spawn fun _ => check c)
  let mut checked := 0
  let mut nodes := 0
  for (line, parsed, task) in jobs do
    match parsed with
    | .error e =>
      IO.println s!"PARSE ERROR ({e}): {line.take 80}"
      failures := failures + 1
    | .ok c =>
      checked := checked + 1
      nodes := nodes + c.perft
      let errs := task.get
      unless errs.isEmpty do
        failures := failures + 1
        IO.println s!"MISMATCH {c.label} (N={c.V.N}, depth {c.depth}):"
        for e in errs do IO.println s!"  {e}"
  let got := fideTask.get
  IO.println s!"fide start perft 1..4 = {got} (expected {fideStartPerft.map (·.2)})"
  if got ≠ fideStartPerft.map (·.2) then
    IO.println "FAIL fide start perft"
    failures := failures + 1
  IO.println s!"checked {checked} positions ({nodes} perft nodes): {failures} failure(s)"
  return if failures = 0 then 0 else 1

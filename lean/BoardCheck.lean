/-
  Differential test of the board of a QBF in Lean (`LatticeChess.Instance`) against
  instance.mjs.

  Reads what `scripts/gadgets/export-boardcheck.mjs` writes (on stdin, or from a file argument):
  for each QBF a `qbf` line, a `board N Y0` line and the script's N rows, top first. Lean builds
  the board from the QBF (`Instance.build`) and compares its size, its seam and every square.
  Exit code 0 iff everything agrees.
-/
import LatticeChess.Instance

open LatticeChess.Instance

/-- A literal as the script writes it: `x3`, `-y0`. -/
def parseLit (s : String) : Option LatticeChess.G3.QLit := do
  let (pos, s) := if s.startsWith "-" then (false, (s.drop 1).toString) else (true, s)
  let y ← if s.startsWith "y" then some true else if s.startsWith "x" then some false else none
  let i ← (s.drop 1).toString.toNat?
  pure ⟨y, i, pos⟩

/-- `qbf n clauses`, the clauses `;`-separated, their literals `,`-separated (`-` for none). -/
def parseQBF (fields : List String) : Option (Nat × LatticeChess.G3.CNF) := do
  match fields with
  | [n, cls] =>
    let n ← n.toNat?
    let φ ← if cls = "-" then some [] else (cls.splitOn ";").mapM fun cl => (cl.splitOn ",").mapM parseLit
    pure (n, φ)
  | _ => none

/-- Lean's row `y` of the board. -/
def rowOf (I : QBFBoard) (y : Int) : String :=
  String.ofList ((List.range I.N.toNat).map fun (x : Nat) => I.cell x y)

/-- Compare one board with the script's rows; returns the disagreements (at most `max`). -/
def compare (I : QBFBoard) (N Y0 : Int) (rows : Array String) (max : Nat := 10) : List String := Id.run do
  let mut errs : List String := []
  if I.N ≠ N ∨ I.Y0 ≠ Y0 then
    return [s!"size: lean N = {I.N}, Y0 = {I.Y0}; js N = {N}, Y0 = {Y0}"]
  for i in List.range N.toNat do
    let y : Int := N - 1 - i
    let js := rows[i]!
    let lean := rowOf I y
    if lean ≠ js then
      let l := lean.toList
      let j := js.toList
      for x in List.range (Nat.max l.length j.length) do
        let a := l.getD x ' '
        let b := j.getD x ' '
        if a ≠ b ∧ errs.length < max then
          errs := errs ++ [s!"({x}, {y}): lean {a}, js {b}"]
  errs

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | [path] => IO.FS.readFile path
    | _ => (← IO.getStdin).readToEnd
  let lines := (input.splitOn "\n").toArray
  let mut i := 0
  let mut boards := 0
  let mut failures := 0
  while i < lines.size do
    let line := lines[i]!
    if line.startsWith "qbf " then
      let q := parseQBF ((line.drop 4).toString.splitOn " ")
      let hdr := (lines[i + 1]!.splitOn " ")
      match q, hdr with
      | some (n, φ), ["board", Ns, Y0s] =>
        let N := Ns.toNat!
        let Y0 := Y0s.toNat!
        let rows := lines.extract (i + 2) (i + 2 + N)
        let t0 ← IO.monoMsNow
        let errs := compare (build n φ) N Y0 rows
        let t1 ← IO.monoMsNow
        boards := boards + 1
        if errs.isEmpty then
          IO.println s!"{line.take 60}: {N} x {N}, every square agrees ({t1 - t0} ms)"
        else
          failures := failures + 1
          IO.println s!"MISMATCH for {line.take 60}:"
          for e in errs do IO.println s!"  {e}"
        i := i + 2 + N
      | _, _ =>
        IO.println s!"PARSE ERROR: {line.take 80}"
        failures := failures + 1
        i := i + 1
    else
      if line ≠ "" then
        IO.println s!"PARSE ERROR: {line.take 80}"
        failures := failures + 1
      i := i + 1
  IO.println s!"checked {boards} boards: {failures} failure(s)"
  return if failures = 0 then 0 else 1

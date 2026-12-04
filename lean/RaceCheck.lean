/-
  Differential test of the race game in Lean (`LatticeChess.Race`) against gamerace.mjs.

  Reads what `scripts/gadgets/export-racecheck.mjs` writes (on stdin, or from a file argument):
  a `spec` line for each instance, then `pos` lines, each a position with every move of the side
  to move (and the position it leads to) and, with the winner to move, its strategy's move. Lean
  recomputes both with `Spec.moves` and `Spec.sigma` and reports every disagreement. Exit code 0
  iff everything agrees.
-/
import LatticeChess.Race

open LatticeChess.Race

def exitChar : Exit → String
  | .P => "P"
  | .F => "F"
  | .T => "T"

def bit (g : Bool) : String := if g then "1" else "0"

def sideStr : Side → String
  | .W => "W"
  | .B => "B"

/-- A queen as the script writes it (`leanTok`). -/
def tokQ : Queen → String
  | .home => "H"
  | .dead => "D"
  | .onE => "E"
  | .route x g p n j =>
    s!"{exitChar x}{bit g}.{p}.{n}" ++
      (if p < n then "" else match j with | some j => s!"@{j}" | none => "@*")

/-- A position as the script writes it (`lean.key`). -/
def keyOf (sp : Spec) (S : State) : String :=
  let r (s : Side) : String := match S.R s with | some r => toString r | none => "-"
  "|".intercalate
    [sideStr S.turn,
     String.join (sp.ctrls.map fun i => toString (S.f i)),
     ";".intercalate (sp.ctrls.map fun i => tokQ (S.q i .W) ++ "," ++ tokQ (S.q i .B)),
     r .W ++ "," ++ r .B,
     toString (S.tl .W) ++ "," ++ toString (S.tl .B),
     match S.tg with | some j => toString j | none => "-"]

/-- A move as the script writes it (`lean.kind`). -/
def kindStr : Kind → String
  | .tick => "tick"
  | .altar => "altar"
  | .on i => s!"on.{i}"
  | .arrive i none => s!"arrive.{i}.*"
  | .arrive i (some j) => s!"arrive.{i}.{j}"
  | .pxQ i => s!"pxQ.{i}"
  | .qxE i => s!"QxE.{i}"
  | .clock i => s!"clock.{i}"
  | .launch i x g => s!"launch.{i}.{exitChar x}.{bit g}"
  | .set i => s!"set.{i}"
  | .back i => s!"back.{i}"
  | .wait => "wait"

def parseSide (s : String) : Option Side :=
  if s = "W" then some .W else if s = "B" then some .B else none

def parseBits (s : String) : Array Bool := (s.toList.map (· == '1')).toArray

def parseTerms (s : String) : Option (List (List (Nat × Bool))) :=
  if s = "-" then some []
  else (s.splitOn ";").mapM fun tm =>
    (tm.splitOn ",").mapM fun l =>
      match l.splitOn ":" with
      | [v, g] => do pure ((← v.toNat?), g = "1")
      | _ => none

/-- `spec nc t c k winner owners pushable clockW clockB termsW termsB` -/
def parseSpec (fields : List String) : Option Spec := do
  match fields with
  | [nc, t, c, k, w, owners, push, cw, cb, tw, tb] =>
    let nc ← nc.toNat?
    let owners := (owners.toList.map fun ch => if ch = 'W' then Side.W else Side.B).toArray
    let push := parseBits push
    let cw := parseBits cw
    let cb := parseBits cb
    let tw ← parseTerms tw
    let tb ← parseTerms tb
    pure {
      nc, t := ← t.toNat?, c := ← c.toNat?, k := ← k.toNat?, winner := ← parseSide w,
      owner := fun i => owners.getD i .W,
      pushable := fun i => push.getD i false,
      clockOK := fun i s => match s with | .W => cw.getD i false | .B => cb.getD i false,
      terms := fun s => match s with | .W => tw | .B => tb }
  | _ => none

def parseExit (c : Char) : Option Exit :=
  if c = 'P' then some .P else if c = 'F' then some .F else if c = 'T' then some .T else none

def parseQueen (s : String) : Option Queen :=
  if s = "H" then some .home
  else if s = "D" then some .dead
  else if s = "E" then some .onE
  else do
    let (body, j) ← match s.splitOn "@" with
      | [b] => some (b, none)
      | [b, "*"] => some (b, none)
      | [b, j] => do pure (b, some (← j.toNat?))
      | _ => none
    match body.splitOn "." with
    | [xg, p, n] =>
      let cs := xg.toList
      let x ← parseExit (cs.getD 0 ' ')
      pure (.route x (cs.getD 1 '0' = '1') (← p.toNat?) (← n.toNat?) j)
    | _ => none

def parseState (s : String) : Option State := do
  match s.splitOn "|" with
  | [turn, f, qs, r, tl, tg] =>
    let turn ← parseSide turn
    let f := (f.toList.map fun ch => ch.toNat - '0'.toNat).toArray
    let qs ← (qs.splitOn ";").mapM fun pr =>
      match pr.splitOn "," with
      | [a, b] => do pure ((← parseQueen a), (← parseQueen b))
      | _ => none
    let qs := qs.toArray
    let opt (x : String) : Option (Option Nat) := if x = "-" then some none else x.toNat?.map some
    let (rw, rb) ← match r.splitOn "," with
      | [a, b] => do pure ((← opt a), (← opt b))
      | _ => none
    let (tw, tb) ← match tl.splitOn "," with
      | [a, b] => do pure ((← a.toNat?), (← b.toNat?))
      | _ => none
    let tg ← opt tg
    pure {
      turn, tg,
      f := fun i => f.getD i 0,
      q := fun i s => let p := qs.getD i (.home, .home); match s with | .W => p.1 | .B => p.2,
      R := fun s => match s with | .W => rw | .B => rb,
      tl := fun s => match s with | .W => tw | .B => tb }
  | _ => none

def showMove (sp : Spec) (m : Kind × State) : String := s!"{kindStr m.1}={keyOf sp m.2}"

/-- Check one position; returns the disagreements. -/
def check (sp : Spec) (S : State) (moves strat : String) : List String := Id.run do
  let mut errs : List String := []
  let lean := ((sp.moves S).map (showMove sp)).mergeSort (· ≤ ·)
  let js := (if moves = "" then [] else moves.splitOn " ").mergeSort (· ≤ ·)
  if lean ≠ js then
    errs := errs ++ [s!"moves differ: lean only {lean.filter (· ∉ js)}, js only {js.filter (· ∉ lean)}"]
  if strat ≠ "." then
    let mine := match sp.sigma S with | some m => showMove sp m | none => "-"
    if mine ≠ strat then errs := errs ++ [s!"strategy: lean {mine}, js {strat}"]
  errs

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | [path] => IO.FS.readFile path
    | _ => (← IO.getStdin).readToEnd
  let mut sp? : Option Spec := none
  let mut checked := 0
  let mut failures := 0
  for line in (input.splitOn "\n").filter (· ≠ "") do
    if line.startsWith "spec " then
      sp? := parseSpec ((line.drop 5).toString.splitOn " ")
      if sp?.isNone then
        IO.println s!"PARSE ERROR (spec): {line.take 80}"
        failures := failures + 1
    else if line.startsWith "pos " then
      match sp?, (line.drop 4).toString.splitOn "\t" with
      | some sp, [st, moves, strat] =>
        match parseState st with
        | some S =>
          checked := checked + 1
          let errs := check sp S moves strat
          unless errs.isEmpty do
            failures := failures + 1
            if failures ≤ 20 then
              IO.println s!"MISMATCH at {st}:"
              for e in errs do IO.println s!"  {e}"
        | none =>
          IO.println s!"PARSE ERROR (position): {st.take 80}"
          failures := failures + 1
      | _, _ =>
        IO.println s!"PARSE ERROR: {line.take 80}"
        failures := failures + 1
  IO.println s!"checked {checked} positions: {failures} failure(s)"
  return if failures = 0 then 0 else 1

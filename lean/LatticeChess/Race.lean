/-
  Lattice Chess N×N — The Whole Game as Races
  ===========================================
  `scripts/gadgets/gamerace.mjs` plays the PSPACE construction's whole game as races between
  queens (docs/PSPACE-PLAN.md, "A tiny instance", items 8 and 9). Every controller has a flip
  pawn and two queens, one a side. A side may push one of its pawns, send a queen out by an exit,
  move a queen on along its route, run a clock, go through an altar once a term's queens have
  arrived, take a queen it can take, and (the loser only) step back or wait. A side mates when
  its clock runs out or its altar's last move is made.

  This file defines that game and the winner's strategy (`sigma`) move for move as the script
  does, so that the argument of item 9 (the strategy wins for every QBF) can be carried out in
  Lean. `lake exe racecheck` compares both with the script on positions it exports
  (`node scripts/gadgets/export-racecheck.mjs`).

  The game is played with the winner fixed (`Spec.winner`), as the script's `--strategy` plays it:
  the winner never waits or steps back, never stops on a guarded exit, never sends out a queen that
  carries nothing and blocks nothing, and picks its clause as its queen arrives; the loser may wait
  and step back as often as it likes once a queen has left home, and its queens on their clause
  islands count for every clause of their literal.

  The loser's queens may also cross over on their clause islands, one move, and then fill any one
  literal of any term (the script's `--foreign`): on the board a queen can change corridors there,
  stepping across beside a through-crossing (one move more than arriving) or going on up the
  clause file to another island and along that literal's diagonal (two). Without this move the
  race would give the loser less than the board does.
-/

namespace LatticeChess.Race

/-- The two sides. -/
inductive Side
  | W
  | B
  deriving DecidableEq, Repr, Inhabited

namespace Side

def opp : Side → Side
  | W => B
  | B => W

@[simp] theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl
@[simp] theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> decide
@[simp] theorem ne_opp (s : Side) : s ≠ s.opp := by cases s <;> decide

end Side

/-- The exit a queen left home by: `P` (the owner's queen, past the pushed pawn), `F` and `T` (the
    other side's queen, by eF or eT). The detour leaves by eT and carries the negative literal. -/
inductive Exit
  | P
  | F
  | T
  deriving DecidableEq, Repr, Inhabited

/-- A queen: at home, taken, on its controller's clock square, or on its route with the exit it
    left by, the sign it carries, the moves it has made and needs, and the clause it arrived at.
    `none` once arrived (`p = n`) is the loser's queen, which counts for every clause. `across`: a
    queen of the loser's that has crossed over from her clause island, and fills any one literal
    of any term. -/
inductive Queen
  | home
  | dead
  | onE
  | route (x : Exit) (g : Bool) (p n : Nat) (j : Option Nat)
  | across
  deriving DecidableEq, Repr, Inhabited

/-- The race game of a spec: controllers `0 … nc - 1`, each with an owner, a pawn that can be pushed
    unless it is a constant's, and a clock for each side or not; each side's terms (the terms it
    attacks: White B-LOSE's, Black W-LOSE's); routes of `t` moves, `c` moves after a term's queens
    arrive, `k` literals a term; and the side whose strategy is played. -/
structure Spec where
  nc : Nat
  owner : Nat → Side
  pushable : Nat → Bool
  clockOK : Nat → Side → Bool
  terms : Side → List (List (Nat × Bool))
  t : Nat
  c : Nat
  k : Nat
  winner : Side

/-- A position: the side to move, each pawn (`0` unset, `1` pushed, `2` it took a queen on eT
    while unset, which counts as set), every queen, each side's clock (moves left once it runs),
    each side's altar (moves left), and the winner's target, the term it attacks. -/
structure State where
  turn : Side
  f : Nat → Nat
  q : Nat → Side → Queen
  R : Side → Option Nat
  tl : Side → Nat
  tg : Option Nat

namespace State

def setQ (S : State) (i : Nat) (s : Side) (x : Queen) : State :=
  { S with q := fun i' s' => if i' = i ∧ s' = s then x else S.q i' s' }

def setF (S : State) (i v : Nat) : State :=
  { S with f := fun i' => if i' = i then v else S.f i' }

def setR (S : State) (s : Side) (r : Option Nat) : State :=
  { S with R := fun s' => if s' = s then r else S.R s' }

def setTl (S : State) (s : Side) (v : Nat) : State :=
  { S with tl := fun s' => if s' = s then v else S.tl s' }

/-- The same position with the other side to move. -/
def next (S : State) : State := { S with turn := S.turn.opp }

end State

/-- A move, as the script describes it (`d` in `moves`). -/
inductive Kind
  | tick
  | altar
  | on (i : Nat)
  | arrive (i : Nat) (j : Option Nat)
  | pxQ (i : Nat)
  | qxE (i : Nat)
  | clock (i : Nat)
  | launch (i : Nat) (x : Exit) (g : Bool)
  | set (i : Nat)
  | back (i : Nat)
  | wait
  | cross (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## Positions -/

/-- Side `s`'s queen in controller `i` is shut in: the controller is set and the other queen
    stands on its set exit or the stop after it (by the detour, on the exit only). -/
def shut (S : State) (i : Nat) (s : Side) : Bool :=
  S.f i != 0 &&
    match S.q i s.opp with
    | .route x g p _ _ => if x == .P || (x == .T && g) then decide (p ≤ 2) else x == .T && p == 1
    | _ => false

/-- The queen has arrived with sign `g`, at clause `j` or (the loser's) at every clause. -/
def arrivedAt (x : Queen) (j : Nat) (g : Bool) : Bool :=
  match x with
  | .route _ g' p n jj => p == n && (jj == some j || jj == none) && g' == g
  | _ => false

/-- A literal is true while its variable stands so (a pawn that took a queen counts as set). -/
def truth (S : State) (v : Nat) (g : Bool) : Bool := g == decide (S.f v ≥ 1)

/-- Side `s`'s queen of `v` is out on its route with sign `g`. -/
def carried (S : State) (v : Nat) (g : Bool) (s : Side) : Bool :=
  match S.q v s with
  | .route _ g' _ _ _ => g' == g
  | _ => false

/-- A literal of a term at home: its variable, sign, and the exit it leaves by (`T` with `g` false
    is the detour). -/
structure Home where
  v : Nat
  g : Bool
  x : Exit
  deriving DecidableEq, Repr

/-- A term as an attack: its count `r` of moves to mate, its literals at home, its queens on
    their way. -/
structure Plan where
  j : Nat
  r : Nat
  home : List Home
  away : List Nat
  deriving Repr

/-- A queen of `s`'s at home can be shut in: its controller is set and the other queen is home. -/
def blockable (S : State) (s : Side) (l : Home) : Bool :=
  decide (S.f l.v ≥ 1) && S.q l.v s.opp == .home

namespace Spec

variable (sp : Spec)

/-- A clock, and a term that holds, take `L` moves. -/
def L : Nat := sp.k * sp.t + sp.c

def loser : Side := sp.winner.opp

def ctrls : List Nat := List.range sp.nc

def termAt (s : Side) (j : Nat) : List (Nat × Bool) := (sp.terms s).getD j []

def termIdx (s : Side) : List Nat := List.range (sp.terms s).length

/-- The terms of side `s` with the literal `(i, g)`. -/
def termsOf (s : Side) (i : Nat) (g : Bool) : List Nat :=
  (sp.termIdx s).filter fun j => (sp.termAt s j).contains (i, g)

/-- The other side's queen of controller `i` stands on the exit its flip pawn guards: eT while
    unset, eF once set. -/
def exposed (S : State) (i : Nat) : Bool :=
  match S.q i (sp.owner i).opp with
  | .route x _ p _ _ => p == 1 && ((x == .T && S.f i == 0) || (x == .F && S.f i == 1))
  | _ => false

/-- Some queen has left home. -/
def out (S : State) : Bool := sp.ctrls.any fun i => S.q i .W != .home || S.q i .B != .home

/-- Side `s`'s queens that have crossed over. -/
def acrossCount (S : State) (s : Side) : Nat := (sp.ctrls.filter fun i => S.q i s == .across).length

/-- The literals of term `j` of side `s` whose own queen has not arrived at it. -/
def missing (S : State) (s : Side) (j : Nat) : List (Nat × Bool) :=
  (sp.termAt s j).filter fun (v, g) => !arrivedAt (S.q v s) j g

/-- Some term of side `s` has every literal's queen arrived at it, or (the loser's) every literal
    but as many as its queens across, which fill them. -/
def complete (S : State) (s : Side) : Bool :=
  (sp.termIdx s).any (fun j => (sp.termAt s j).all fun (v, g) => arrivedAt (S.q v s) j g) ||
    (s == sp.loser &&
      (sp.termIdx s).any fun j => decide ((sp.missing S s j).length ≤ sp.acrossCount S s))

/-- Term `j` is live for `s`: each literal is carried by `s`'s queen, or is true with the queen at
    home and free to leave. -/
def live (S : State) (s : Side) (j : Nat) : Bool :=
  (sp.termAt s j).all fun (v, g) =>
    carried S v g s || (S.q v s == .home && truth S v g && !shut S v s)

/-! ## The moves -/

/-- The moves of the side to move at `S`, each with the position it leads to. -/
def moves (S : State) : List (Kind × State) :=
  let s := S.turn
  let o := s.opp
  let N := S.next
  let ticks : List (Kind × State) :=
    match S.R s with
    | some r => if r > 0 then [(.tick, N.setR s (some (r - 1)))] else []
    | none => []
  let altars : List (Kind × State) :=
    if S.tl s > 0 && sp.complete S s then [(.altar, N.setTl s (S.tl s - 1))] else []
  let per (i : Nat) : List (Kind × State) :=
    let q := S.q i s
    let onward : List (Kind × State) :=
      match q with
      | .route x g p n j =>
        if p < n then
          if p + 1 < n then [(.on i, N.setQ i s (.route x g (p + 1) n j))]
          else if s = sp.loser then
            if (sp.termsOf s i g).isEmpty then [] else [(.arrive i none, N.setQ i s (.route x g n n none))]
          else (sp.termsOf s i g).map fun jj => (.arrive i (some jj), N.setQ i s (.route x g n n (some jj)))
        else []
      | _ => []
    let pxq : List (Kind × State) :=
      if sp.owner i = s && sp.exposed S i then
        [(.pxQ i, if S.f i = 0 then (N.setQ i o .dead).setF i 2 else N.setQ i o .dead)]
      else []
    let qxe : List (Kind × State) :=
      if S.q i o = .onE && S.R o = some (sp.L - 1) && q = .home then
        let N1 := ((N.setQ i o .dead).setR o none).setQ i s .onE
        [(.qxE i, if S.R s = none then N1.setR s (some (sp.L - 1)) else N1)]
      else []
    let clock : List (Kind × State) :=
      if q = .home && S.R s = none && sp.clockOK i s && S.q i o != .onE then
        [(.clock i, (N.setQ i s .onE).setR s (some (sp.L - 1)))]
      else []
    let launches : List (Kind × State) :=
      if q = .home && !shut S i s then
        let f := S.f i
        let blocks (x : Exit) : Bool := decide (f ≥ 1) && (x == .P || x == .T) && S.q i o == .home
        let useless (x : Exit) (g : Bool) : Bool := (sp.termsOf s i g).isEmpty && !blocks x
        let skip (x : Exit) (g guarded : Bool) : Bool :=
          (s = sp.winner && (guarded || useless x g)) || (s = sp.loser && useless x g && sp.out S)
        let go (x : Exit) (g : Bool) (need : Nat) (guarded : Bool) : List (Kind × State) :=
          if skip x g guarded then [] else [(.launch i x g, N.setQ i s (.route x g 1 need none))]
        if sp.owner i = s then (if f ≥ 1 then go .P true sp.t false else [])
        else if f = 0 then go .F false sp.t false ++ go .T true sp.t true
        else if f = 1 then go .T true sp.t false ++ go .T false (sp.t + 1) false ++ go .F false sp.t true
        else []
      else []
    let push : List (Kind × State) :=
      if sp.owner i = s && sp.pushable i && S.f i = 0 then [(.set i, N.setF i 1)] else []
    let back : List (Kind × State) :=
      match q with
      | .route x g p n j =>
        if s = sp.loser && p < n then
          [(.back i, N.setQ i s (if p = 1 then .home else .route x g (p - 1) n j))]
        else []
      | _ => []
    let cross : List (Kind × State) :=
      match q with
      | .route _ _ p n none => if s = sp.loser ∧ p = n then [(.cross i, N.setQ i s .across)] else []
      | _ => []
    onward ++ pxq ++ qxe ++ clock ++ launches ++ push ++ back ++ cross
  let waits : List (Kind × State) := if s = sp.loser && sp.out S then [(.wait, N)] else []
  ticks ++ altars ++ sp.ctrls.flatMap per ++ waits

/-- The side that just moved has mated: its clock ran out or its altar's last move was made. -/
def mated (S : State) : Bool := S.R S.turn.opp == some 0 || S.tl S.turn.opp == 0

/-! ## The G₃ game on the flip pawns -/

/-- Some term of side `s` holds at the pawns `f`. -/
def holdsAt (f : Nat → Nat) (s : Side) : Bool :=
  (sp.terms s).any fun tm => tm.all fun (v, g) => g == decide (f v ≥ 1)

/-- The pawns side `s` can still push. -/
def pushes (f : Nat → Nat) (s : Side) : List Nat :=
  sp.ctrls.filter fun i => sp.owner i == s && sp.pushable i && f i == 0

def upd (f : Nat → Nat) (v : Nat) : Nat → Nat := fun i => if i = v then 1 else f i

/-- Side `s`, to push at `f`, wins the set-only G₃ game within `fuel` of its turns: some push
    leaves the other side's targets false, and every reply makes `s`'s own targets hold or leaves
    `s` winning again. -/
def g3wins : Nat → (Nat → Nat) → Side → Bool
  | 0, _, _ => false
  | fuel + 1, f, s => (sp.pushes f s).any fun v =>
      !sp.holdsAt (upd f v) s.opp &&
        (sp.pushes (upd f v) s.opp).all fun u =>
          sp.holdsAt (upd (upd f v) u) s || g3wins fuel (upd (upd f v) u) s

/-- A push that wins the G₃ game. -/
def goodPush (f : Nat → Nat) (s : Side) (v : Nat) : Bool :=
  !sp.holdsAt (upd f v) s.opp &&
    (sp.pushes (upd f v) s.opp).all fun u =>
      sp.holdsAt (upd (upd f v) u) s || sp.g3wins sp.nc (upd (upd f v) u) s

/-! ## The winner's strategy (item 9) -/

/-- Term `j` of side `s` as an attack, or `none` if some literal can no longer be carried (its
    queen out with the other sign, arrived at another clause, taken, on E, or shut in). -/
def termPlan (S : State) (s : Side) (j : Nat) : Option Plan :=
  (sp.termAt s j).foldlM (init := ({ j, r := S.tl s, home := [], away := [] } : Plan))
    fun pl (v, g) =>
      match S.q v s with
      | .route _ g' p n jj =>
        if g' != g || (p == n && jj != some j) then none
        else some { pl with r := pl.r + (n - p), away := if p < n then pl.away ++ [v] else pl.away }
      | .home =>
        if shut S v s then none
        else
          let f := S.f v
          let x? : Option Exit :=
            if sp.owner v = s then (if g && f ≥ 1 then some .P else none)
            else if !g && f == 0 then some .F
            else if f == 1 then some .T
            else none
          match x? with
          | none => none
          | some x =>
            some { pl with r := pl.r + (if !g && x == Exit.T then sp.t + 1 else sp.t),
                           home := pl.home ++ [Home.mk v g x] }
      | _ => none

/-- A queen that can be shut in, whose other queen would carry a literal of a live term. -/
def danger (S : State) (s : Side) (l : Home) : Bool :=
  blockable S s l &&
    (sp.termIdx s.opp).any fun jj => sp.live S s.opp jj && (sp.termAt s.opp jj).contains (l.v, true)

def rank (S : State) (s : Side) (l : Home) : Nat :=
  if sp.danger S s l then 0 else if blockable S s l then 1 else 2

/-- The literal at home to send out first: least rank, then least variable. -/
def firstHome (S : State) (s : Side) (home : List Home) : Option Home :=
  home.foldl (init := none) fun best l =>
    match best with
    | none => some l
    | some b =>
      if sp.rank S s l < sp.rank S s b || (sp.rank S s l == sp.rank S s b && l.v < b.v) then some l
      else some b

/-- The next move of an attack, as a test on moves: a queen that a push has left on a guarded
    exit moves on first; then the queens at home leave (`firstHome`); then the first queen on its
    way moves on, arriving at the target. -/
def nextKind (S : State) (s : Side) (pl : Plan) : Kind → Bool :=
  let exposedAway := pl.away.filter fun v => sp.owner v != s && sp.exposed S v
  let onward : Kind → Bool :=
    match exposedAway.head? <|> pl.away.head? with
    | none => fun _ => false
    | some v =>
      match S.q v s with
      | .route _ _ p n _ => if p + 1 < n then (· == .on v) else (· == .arrive v (some pl.j))
      | _ => fun _ => false
  match sp.firstHome S s pl.home with
  | some l => if exposedAway.isEmpty then (· == .launch l.v l.x l.g) else onward
  | none => onward

def isPxQ : Kind → Bool
  | .pxQ _ => true
  | _ => false

def isQxE : Kind → Bool
  | .qxE _ => true
  | _ => false

/-- The winner's move at `S` (with the winner to move), in order (docs/PSPACE-PLAN.md, item 9):
    1. mate if it can; 2. take a queen on a guarded exit; 3. run its clock, go through the altar;
    4. go on with its target while that is faster than a clock or no clock can be had, else run a
    clock; 5. with everything at home, attack the first term that holds; 6. run a clock (taking
    one on E first); 7. push as the G₃ strategy does. -/
def sigma (S : State) : Option (Kind × State) :=
  let s := S.turn
  let o := s.opp
  let ms := sp.moves S
  let pick (p : Kind → Bool) : Option (Kind × State) := ms.find? fun m => p m.1
  if S.R s = some 1 then pick (· == .tick)
  else if S.tl s = 1 && sp.complete S s then pick (· == .altar)
  else
    match pick isPxQ with
    | some m => some m
    | none =>
      if (match S.R s with | some r => decide (r > 0) | none => false) then pick (· == .tick)
      else if S.tl s > 0 && sp.complete S s then pick (· == .altar)
      else
        let safe := if S.R s = none then
            sp.ctrls.filter fun i => S.q i s == .home && sp.clockOK i s && S.q i o != .home && S.q i o != .onE
          else []
        let clock : Option (Kind × State) :=
          if S.R s = none then
            match pick isQxE with
            | some m => some m
            | none => match safe.head? with
              | some i => pick (· == .clock i)
              | none => none
          else none
        match S.tg with
        | some j =>
          match sp.termPlan S s j with
          | some pl =>
            if decide (pl.r < sp.L) || clock.isNone then
              match pick (sp.nextKind S s pl) with
              | some m => some m
              | none => clock
            else clock
          | none => clock
        | none =>
          if sp.out S then clock
          else
            let attack : Option (Kind × State) :=
              match (sp.termIdx s).find? (fun jj => (sp.termPlan S s jj).map (·.r) == some sp.L) with
              | some j =>
                match sp.termPlan S s j with
                | some pl => (pick (sp.nextKind S s pl)).map fun m => (m.1, { m.2 with tg := some j })
                | none => none
              | none => none
            match attack with
            | some m => some m
            | none =>
              match (sp.pushes S.f s).find? (sp.goodPush S.f s) with
              | some v => pick (· == .set v)
              | none => none

/-- The starting position: White to move, every pawn unset, every queen home, no clocks. -/
def start : State :=
  { turn := .W, f := fun _ => 0, q := fun _ _ => .home, R := fun _ => none, tl := fun _ => sp.c,
    tg := none }

end Spec

end LatticeChess.Race

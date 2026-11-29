/-
  Lattice Chess N×N — A One-Way Switch, Checked by the Kernel
  ===========================================================
  A one-way switch lets a black queen through a stretch of White's wall in one direction
  only: from the A end to the B end, never back. Fraenkel and Lichtenstein's reduction uses
  such switches to stop queens running backwards through the network.

  A one-way gadget cannot come from geometry alone: on a fixed board any queen slide can be
  retraced. It needs a reply from White that only becomes available depending on the
  direction the queen came from. This one works like this (12×12, the real roster):

  * The gate square (5,5) holds a white pawn U; directly below it, on (5,4), sits a white
    pawn L. L is all that blocks a battery of two white rooks, (3,4) and (4,4), aimed along
    row 4, which is the A corridor.
  * **A → B.** The queen comes along row 4 (the battery is shut), stops next to L, captures U
    on the gate, and leaves diagonally up-left, off the battery's line, to the B end (3,7).
  * **B → A.** The queen captures U and must then step onto row 4 next to L. Only now can L
    step up into the empty gate. That opens the battery, and every square of row 4 is
    covered by the rooks: the queen is captured wherever it stops.

  The walls are solid masses of one colour (white pawns facing up, black pawns facing down),
  with rooks above the A corridor and bishops under the B corridor so that the queen cannot
  safely chew through them and no wall piece can step into a corridor. Each side also has
  a tempo rook in a two-square box, with knights next to the box so that no pawn can step
  into the square the rook leaves (a knight never moves to an adjacent square).

  All theorems are proved by `decide +kernel` (standard axioms only). The A → B claim is
  checked against a stated strategy for Black, and a soundness lemma turns that into the
  strategy-free statement `reaches`. `SwitchForever.lean` proves the B → A direction shut for
  every number of moves, and both directions on every board size. `scripts/gadgets/switch.mjs` re-checks the same board with
  the JS engine.
-/
import LatticeChess.Gadgets

namespace LatticeChess.Gadgets

open LatticeChess.Rules

def Move.to : Move → Sq
  | .step _ t | .push _ t | .pawnCapture _ t | .promote _ t _ | .enPassant _ t _
  | .castle _ t _ _ => t

/-- The square of Black's queen, if it has one. -/
def blackQueen? (V : Variant) (p : Position) : Option Sq :=
  V.squares.find? fun s => decide (p.board s = some ⟨.black, .Q⟩)

/-- Black, to move, can force its queen onto `g` within `k` of its moves, whatever White
    replies. (Strategy-free; this is what the theorems are about.) -/
def reaches (V : Variant) (g : Sq) : Nat → Position → Bool
  | 0, _ => false
  | k + 1, p => (V.legalMoves p).any fun m =>
      decide ((V.play p m).board g = some ⟨.black, .Q⟩) ||
        (k != 0 && !(V.legalMoves (V.play p m)).isEmpty &&
          (V.legalMoves (V.play p m)).all fun r => reaches V g k (V.play (V.play p m) r))

/-- Black's strategy `σ` brings its queen onto `g` within `k` moves against every reply. -/
def reachesWith (V : Variant) (σ : Position → Option Move) (g : Sq) : Nat → Position → Bool
  | 0, _ => false
  | k + 1, p =>
    match σ p with
    | none => false
    | some m =>
      (V.legalMoves p).contains m &&
        (decide ((V.play p m).board g = some ⟨.black, .Q⟩) ||
          (k != 0 && !(V.legalMoves (V.play p m)).isEmpty &&
            (V.legalMoves (V.play p m)).all fun r => reachesWith V σ g k (V.play (V.play p m) r)))

theorem reachesWith_sound (V : Variant) (σ : Position → Option Move) (g : Sq) :
    ∀ (k : Nat) (p : Position), reachesWith V σ g k p = true → reaches V g k p = true
  | 0, _, h => by simp [reachesWith] at h
  | k + 1, p, h => by
    unfold reachesWith at h
    split at h
    · cases h
    · rename_i m _
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
      obtain ⟨hm, hwin⟩ := h
      unfold reaches
      apply List.any_eq_true.mpr
      refine ⟨m, hm, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hwin ⊢
      rcases hwin with hg | ⟨⟨hk, hne⟩, hall⟩
      · exact Or.inl hg
      · exact Or.inr ⟨⟨hk, hne⟩, fun r hr => reachesWith_sound V σ g k _ (hall r hr)⟩

/-- Lattice chess at N = 12: `generateBackRank(12)`, fifty-move rule on. -/
def V12 : Variant :=
  { N := 12,
    backRank := [.R, .leaper 1 2, .B, .rider 1 2, .A, .Q, .K, .A, .rider 1 2, .B, .leaper 1 2, .R] }

/-- The switch with the black queen at the A end (9,2), Black to move. -/
def switchFromA : Position := ofRows rows! [
  "PPPPPPPPPP.R",
  "PPPPPPPPPPNN",
  "PPPPPPPPPPPP",
  "KPPPPPPPPPPP",
  "PPP.PPPPPPPP",
  "PPRB.PRRRRPP",
  "PPPPBPPPPPPP",
  "PPPRRP....pp",
  "pppPPpppp.pp",
  "pppppppppqpp",
  "nnpppppppppk",
  "r.pppppppppp"] .black

/-- The switch with the black queen at the B end (3,7), Black to move. -/
def switchFromB : Position := ofRows rows! [
  "PPPPPPPPPP.R",
  "PPPPPPPPPPNN",
  "PPPPPPPPPPPP",
  "KPPPPPPPPPPP",
  "PPPqPPPPPPPP",
  "PPRB.PRRRRPP",
  "PPPPBPPPPPPP",
  "PPPRRP....pp",
  "pppPPpppp.pp",
  "ppppppppp.pp",
  "nnpppppppppk",
  "r.pppppppppp"] .black

/-- Black's route from the A end: up to the corner, along row 4 to the gate, capture the
    gate pawn, then off the battery line to the B end. -/
def blackRoute : List (Sq × Sq) :=
  [((9, 2), (9, 4)), ((9, 4), (6, 4)), ((6, 4), (5, 5)), ((5, 5), (3, 7))]

def blackStrategy (p : Position) : Option Move :=
  match blackQueen? V12 p with
  | some s => (blackRoute.find? fun e => decide (e.1 = s)).map fun e => Move.step e.1 e.2
  | none => none

/-- White's strategy: capture the queen if possible; otherwise push L into the gate if it
    can; otherwise move the tempo rook. -/
def whiteStrategy (q : Position) : Option Move :=
  let ms := V12.legalMoves q
  let capture := match blackQueen? V12 q with
    | some s => ms.find? fun (m : Move) => decide (Move.to m = s)
    | none => none
  match capture with
  | some m => some m
  | none =>
    match ms.find? fun (m : Move) => decide (m = Move.push (5, 4) (5, 5)) with
    | some m => some m
    | none =>
      match ms.find? fun (m : Move) => decide (Move.frm m = (10, 11) ∨ Move.frm m = (11, 11)) with
      | some m => some m
      | none => ms.head?

/-! ## Checked claims -/

/-- Only the intended pieces can move: the queen and Black's tempo rook, and White's tempo
    rook. Every wall piece, the gate pawns, the battery and both kings are stuck. -/
theorem switch_only_intended_movers :
    movers V12 switchFromA = [(0, 0), (9, 2)] ∧
    movers V12 switchFromB = [(0, 0), (3, 7)] ∧
    movers V12 { switchFromA with turn := .white } = [(11, 11)] := by
  decide +kernel

theorem switch_no_check :
    V12.inCheck switchFromA.board .white = false ∧ V12.inCheck switchFromA.board .black = false ∧
    V12.inCheck switchFromB.board .white = false ∧ V12.inCheck switchFromB.board .black = false := by
  decide +kernel

/-- Black's strategy brings the queen from the A end to the B end in 4 moves, against every
    White reply (checked by the kernel). -/
theorem switch_forward_cert : reachesWith V12 blackStrategy (3, 7) 4 switchFromA = true := by
  decide +kernel

/-- **A → B is open:** Black's queen gets from the A end to the B end in 4 moves, whatever
    White does. -/
theorem switch_forward : reaches V12 (3, 7) 4 switchFromA = true :=
  reachesWith_sound V12 blackStrategy (3, 7) 4 switchFromA switch_forward_cert

/-! The B → A direction is proved for every number of moves in `SwitchForever.lean`
(`switch_shut_forever`), and both directions on every board size. -/

end LatticeChess.Gadgets

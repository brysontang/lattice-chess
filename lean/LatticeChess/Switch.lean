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

  All theorems are proved by `decide +kernel` (standard axioms only). Each claim is checked
  against a stated strategy, and the soundness lemmas turn that into the strategy-free
  statement `reaches`. `scripts/gadgets/switch.mjs` re-checks the same board with the JS
  engine, including a stronger version of the B → A claim (8 Black moves).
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

/-- White's strategy `τ` keeps Black's queen off `g` for `k` Black moves, whatever Black
    plays (a game that ends because White has no move also keeps it off). -/
def blocksWith (V : Variant) (τ : Position → Option Move) (g : Sq) : Nat → Position → Bool
  | 0, _ => true
  | k + 1, p => (V.legalMoves p).all fun m =>
      !decide ((V.play p m).board g = some ⟨.black, .Q⟩) &&
        ((V.legalMoves (V.play p m)).isEmpty ||
          match τ (V.play p m) with
          | none => false
          | some r => (V.legalMoves (V.play p m)).contains r &&
              blocksWith V τ g k (V.play (V.play p m) r))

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

theorem blocksWith_sound (V : Variant) (τ : Position → Option Move) (g : Sq) :
    ∀ (k : Nat) (p : Position), blocksWith V τ g k p = true → reaches V g k p = false
  | 0, _, _ => rfl
  | k + 1, p, h => by
    unfold blocksWith at h
    unfold reaches
    cases hr : (V.legalMoves p).any _
    · rfl
    · obtain ⟨m, hm, hwin⟩ := List.any_eq_true.mp hr
      have hb := List.all_eq_true.mp h m hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true] at hb
      obtain ⟨hnot, hrest⟩ := hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true] at hwin
      rcases hwin with hg | ⟨⟨_, hne⟩, hall⟩
      · exact absurd hg hnot
      · rcases hrest with hempty | hτ
        · rw [hempty] at hne
          cases hne
        · split at hτ
          · cases hτ
          · rename_i r _
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hτ
            obtain ⟨hrm, hblk⟩ := hτ
            have := blocksWith_sound V τ g k _ hblk
            rw [hall r hrm] at this
            cases this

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

/-- **A → B is open:** Black's queen gets from the A end to the B end in 4 moves, whatever
    White does. -/
theorem switch_forward : reaches V12 (3, 7) 4 switchFromA = true :=
  reachesWith_sound V12 blackStrategy (3, 7) 4 switchFromA (by decide +kernel)

/-! The B → A check is split by Black's moves, so that each piece is a separate kernel
check: one 4-move tree at once needs more memory than this machine has. -/

/-- One branch of `blocksWith … (k + 1) p`: Black's move `m`, White's reply by its strategy,
    then `k` more Black moves. -/
def branch (p : Position) (k : Nat) (m : Move) : Bool :=
  !decide ((V12.play p m).board (9, 2) = some ⟨.black, .Q⟩) &&
    ((V12.legalMoves (V12.play p m)).isEmpty ||
      match whiteStrategy (V12.play p m) with
      | none => false
      | some r => (V12.legalMoves (V12.play p m)).contains r &&
          blocksWith V12 whiteStrategy (9, 2) k (V12.play (V12.play p m) r))

theorem blocks_split (p : Position) (k : Nat) :
    blocksWith V12 whiteStrategy (9, 2) (k + 1) p = (V12.legalMoves p).all (branch p k) := rfl

/-- A branch holds if Black's move does not reach the target, White's strategy answers with
    the legal move `r`, and the rest of the tree holds. -/
theorem branch_of (p : Position) (k : Nat) (m r : Move)
    (h1 : decide ((V12.play p m).board (9, 2) = some ⟨.black, .Q⟩) = false)
    (h2 : whiteStrategy (V12.play p m) = some r)
    (h3 : (V12.legalMoves (V12.play p m)).contains r = true)
    (h4 : blocksWith V12 whiteStrategy (9, 2) k (V12.play (V12.play p m) r) = true) :
    branch p k m = true := by
  unfold branch
  rw [h2]
  simp only [h1, h3, h4, Bool.not_false, Bool.true_and, Bool.and_self, Bool.or_true]

theorem switchFromB_moves : V12.legalMoves switchFromB =
    [Move.step (0, 0) (1, 0),
     Move.step (3, 7) (3, 8),
     Move.step (3, 7) (3, 6),
     Move.step (3, 7) (4, 7),
     Move.step (3, 7) (2, 7),
     Move.step (3, 7) (4, 8),
     Move.step (3, 7) (4, 6),
     Move.step (3, 7) (5, 5),
     Move.step (3, 7) (2, 8),
     Move.step (3, 7) (2, 6)] := by
  decide +kernel

theorem back_1 : branch switchFromB 3 (Move.step (3, 7) (3, 8)) = true := by decide +kernel
theorem back_2 : branch switchFromB 3 (Move.step (3, 7) (3, 6)) = true := by decide +kernel
theorem back_3 : branch switchFromB 3 (Move.step (3, 7) (4, 7)) = true := by decide +kernel
theorem back_4 : branch switchFromB 3 (Move.step (3, 7) (2, 7)) = true := by decide +kernel
theorem back_5 : branch switchFromB 3 (Move.step (3, 7) (4, 8)) = true := by decide +kernel
theorem back_6 : branch switchFromB 3 (Move.step (3, 7) (4, 6)) = true := by decide +kernel
theorem back_8 : branch switchFromB 3 (Move.step (3, 7) (2, 8)) = true := by decide +kernel
theorem back_9 : branch switchFromB 3 (Move.step (3, 7) (2, 6)) = true := by decide +kernel

/-- After Black waits with its tempo rook and White answers with its own. -/
def afterTempo : Position :=
  V12.play (V12.play switchFromB (Move.step (0, 0) (1, 0))) (Move.step (11, 11) (10, 11))

theorem afterTempo_moves : V12.legalMoves afterTempo =
    [Move.step (1, 0) (0, 0),
     Move.step (3, 7) (3, 8),
     Move.step (3, 7) (3, 6),
     Move.step (3, 7) (4, 7),
     Move.step (3, 7) (2, 7),
     Move.step (3, 7) (4, 8),
     Move.step (3, 7) (4, 6),
     Move.step (3, 7) (5, 5),
     Move.step (3, 7) (2, 8),
     Move.step (3, 7) (2, 6)] := by
  decide +kernel

theorem back_0_0 : branch afterTempo 2 (Move.step (1, 0) (0, 0)) = true := by decide +kernel
theorem back_0_1 : branch afterTempo 2 (Move.step (3, 7) (3, 8)) = true := by decide +kernel
theorem back_0_2 : branch afterTempo 2 (Move.step (3, 7) (3, 6)) = true := by decide +kernel
theorem back_0_3 : branch afterTempo 2 (Move.step (3, 7) (4, 7)) = true := by decide +kernel
theorem back_0_4 : branch afterTempo 2 (Move.step (3, 7) (2, 7)) = true := by decide +kernel
theorem back_0_5 : branch afterTempo 2 (Move.step (3, 7) (4, 8)) = true := by decide +kernel
theorem back_0_6 : branch afterTempo 2 (Move.step (3, 7) (4, 6)) = true := by decide +kernel
theorem back_0_7 : branch afterTempo 2 (Move.step (3, 7) (5, 5)) = true := by decide +kernel
theorem back_0_8 : branch afterTempo 2 (Move.step (3, 7) (2, 8)) = true := by decide +kernel
theorem back_0_9 : branch afterTempo 2 (Move.step (3, 7) (2, 6)) = true := by decide +kernel

theorem back_0 : branch switchFromB 3 (Move.step (0, 0) (1, 0)) = true :=
  branch_of _ _ _ (Move.step (11, 11) (10, 11)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by
    show blocksWith V12 whiteStrategy (9, 2) (2 + 1) afterTempo = true
    rw [blocks_split, afterTempo_moves]
    simp only [List.all_cons, List.all_nil, back_0_0, back_0_1, back_0_2, back_0_3, back_0_4, back_0_5, back_0_6, back_0_7, back_0_8, back_0_9, Bool.and_true])

/-- After the queen captures the gate pawn and White answers with its tempo rook (L cannot step up while the queen stands on the gate). -/
def afterGate : Position :=
  V12.play (V12.play switchFromB (Move.step (3, 7) (5, 5))) (Move.step (11, 11) (10, 11))

theorem afterGate_moves : V12.legalMoves afterGate =
    [Move.step (0, 0) (1, 0),
     Move.step (5, 5) (5, 6),
     Move.step (5, 5) (5, 4),
     Move.step (5, 5) (6, 5),
     Move.step (5, 5) (4, 5),
     Move.step (5, 5) (6, 6),
     Move.step (5, 5) (6, 4),
     Move.step (5, 5) (4, 6),
     Move.step (5, 5) (3, 7),
     Move.step (5, 5) (2, 8),
     Move.step (5, 5) (4, 4)] := by
  decide +kernel

theorem back_7_0 : branch afterGate 2 (Move.step (0, 0) (1, 0)) = true := by decide +kernel
theorem back_7_1 : branch afterGate 2 (Move.step (5, 5) (5, 6)) = true := by decide +kernel
theorem back_7_2 : branch afterGate 2 (Move.step (5, 5) (5, 4)) = true := by decide +kernel
theorem back_7_3 : branch afterGate 2 (Move.step (5, 5) (6, 5)) = true := by decide +kernel
theorem back_7_4 : branch afterGate 2 (Move.step (5, 5) (4, 5)) = true := by decide +kernel
theorem back_7_5 : branch afterGate 2 (Move.step (5, 5) (6, 6)) = true := by decide +kernel
theorem back_7_6 : branch afterGate 2 (Move.step (5, 5) (6, 4)) = true := by decide +kernel
theorem back_7_7 : branch afterGate 2 (Move.step (5, 5) (4, 6)) = true := by decide +kernel
theorem back_7_8 : branch afterGate 2 (Move.step (5, 5) (3, 7)) = true := by decide +kernel
theorem back_7_9 : branch afterGate 2 (Move.step (5, 5) (2, 8)) = true := by decide +kernel
theorem back_7_10 : branch afterGate 2 (Move.step (5, 5) (4, 4)) = true := by decide +kernel

theorem back_7 : branch switchFromB 3 (Move.step (3, 7) (5, 5)) = true :=
  branch_of _ _ _ (Move.step (11, 11) (10, 11)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by
    show blocksWith V12 whiteStrategy (9, 2) (2 + 1) afterGate = true
    rw [blocks_split, afterGate_moves]
    simp only [List.all_cons, List.all_nil, back_7_0, back_7_1, back_7_2, back_7_3, back_7_4, back_7_5, back_7_6, back_7_7, back_7_8, back_7_9, back_7_10, Bool.and_true])

/-- **B → A is shut:** whatever Black does, its queen cannot get from the B end to the A
    end in 4 moves (the length of the open route), because White springs the trap. -/
theorem switch_backward_blocked : reaches V12 (9, 2) 4 switchFromB = false := by
  apply blocksWith_sound V12 whiteStrategy (9, 2) 4 switchFromB
  show blocksWith V12 whiteStrategy (9, 2) (3 + 1) switchFromB = true
  rw [blocks_split, switchFromB_moves]
  simp only [List.all_cons, List.all_nil, back_0, back_1, back_2, back_3, back_4, back_5, back_6, back_7, back_8, back_9, Bool.and_true]

end LatticeChess.Gadgets

/-
  Lattice Chess N×N — The race game of a QBF
  ==========================================
  The spec of the race game (Race.lean) that `specOf` (scripts/gadgets/instance.mjs) and
  `raceGame` (gamerace.mjs) build from a QBF ∃x₀ ∀y₀ … ∃xₙ₋₁ ∀yₙ₋₁ φ: a controller for each of
  `encode`'s variables (G3.lean: `a_i`, `b_i`, `c_i`, `d_i` and the end marker `z = 4n`) and
  `k - 2` unset constants a side, where `k` is the terms' length (three, or four with a clause of
  three). White attacks B-LOSE, padded with Black's constants; Black attacks W-LOSE with White's
  falsifiers negative (`encodeN`, G3Neg.lean), padded with White's. The terms come in the order
  `encode` (qbf-g3.mjs) lists them, which `wLoseJS` and `bLoseJS` follow; they are G3.lean's
  (`mem_wLoseJS`, `mem_bLoseJS`). `lake exe racecheck` compares `specOf` with the script's spec for
  every QBF it exports.
-/
import LatticeChess.RacePush
import LatticeChess.G3Copy

namespace LatticeChess.Race

open LatticeChess.G3 (QLit CNF DNF va vb vc vd clauseTermN wFixed bFixed encodeN)

/-- The longest clause's length. -/
def maxLen : CNF → Nat
  | [] => 0
  | cl :: φ => max cl.length (maxLen φ)

/-- Literals a term: three, or one more than the longest clause. -/
def kOf (φ : CNF) : Nat := max 3 (maxLen φ + 1)

/-- W-LOSE's fixed terms of round `i`, in the order `encode` (qbf-g3.mjs) lists them. -/
def wRound (n i : Nat) : DNF :=
  [[(va i, true), (vb i, true)], [(vc i, true), (va i, false), (vb i, false)],
   [(vd i, true), (va i, false), (vb i, false)]] ++
  (if i + 1 < n then
    [[(va (i + 1), true), (va i, false), (vb i, false)],
     [(vb (i + 1), true), (va i, false), (vb i, false)]] else [])

/-- B-LOSE's terms of round `i`, in `encode`'s order. -/
def bRound (n i : Nat) : DNF :=
  [(vc i, true), (vd i, true)] ::
  (if i + 1 < n then
    [[(vc (i + 1), true), (vc i, false), (vd i, false)],
     [(vd (i + 1), true), (vc i, false), (vd i, false)],
     [(va (i + 1), true), (vc i, false), (vd i, false)],
     [(vb (i + 1), true), (vc i, false), (vd i, false)]] else [])

/-- W-LOSE with White's falsifiers negative (`encodeN`), in `encode`'s order: Black's attack. -/
def wLoseJS (n : Nat) (φ : CNF) : DNF :=
  (List.range n).flatMap (wRound n) ++ [[(4 * n, true), (va (n - 1), false), (vb (n - 1), false)]] ++
    φ.map (clauseTermN n)

/-- B-LOSE in `encode`'s order: White's attack. -/
def bLoseJS (n : Nat) : DNF :=
  (List.range n).flatMap (bRound n) ++ [[(4 * n, true), (vc (n - 1), false), (vd (n - 1), false)]]

theorem mem_wLoseJS {n : Nat} {φ : CNF} {tm : List (Nat × Bool)} :
    tm ∈ wLoseJS n φ ↔ tm ∈ (encodeN n φ).wLose := by
  simp only [wLoseJS, encodeN, wFixed, wRound, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨i, hi, h | h⟩ | h) | h)
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, h⟩))
    · split at h
      · exact Or.inl (Or.inl (Or.inr ⟨i, by omega, by simpa using h⟩))
      · simp at h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((((⟨i, hi, h⟩ | ⟨i, hi, h⟩)) | h) | h)
    · exact Or.inl (Or.inl ⟨i, hi, Or.inl h⟩)
    · refine Or.inl (Or.inl ⟨i, by omega, Or.inr ?_⟩)
      simp only [show i + 1 < n by omega, ↓reduceIte]; simpa using h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem mem_bLoseJS {n : Nat} {tm : List (Nat × Bool)} : tm ∈ bLoseJS n ↔ tm ∈ bFixed n := by
  simp only [bLoseJS, bFixed, bRound, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi, h | h⟩ | h)
    · exact Or.inl (Or.inl ⟨i, hi, h.symm⟩)
    · split at h
      · exact Or.inl (Or.inr ⟨i, by omega, by simpa using h⟩)
      · simp at h
    · exact Or.inr h
  · rintro ((⟨i, hi, h⟩ | ⟨i, hi, h⟩) | h)
    · exact Or.inl ⟨i, hi, Or.inl h.symm⟩
    · refine Or.inl ⟨i, by omega, Or.inr ?_⟩
      simp only [show i + 1 < n by omega, ↓reduceIte]; simpa using h
    · exact Or.inr h

/-- A term padded to `k` literals with unset constants `base, base + 1, …`. -/
def pad (k base : Nat) (tm : List (Nat × Bool)) : List (Nat × Bool) :=
  tm ++ (List.range (k - tm.length)).map fun m => (base + m, false)

/-- The owner of controller `v`: White's variables `a_i`, `b_i` and the end marker `z = 4n`,
    Black's `c_i`, `d_i`; then Black's constants (`K′`, `K2′`), then White's (`K`, `K2`). -/
def ownerOf (n k v : Nat) : Side :=
  if v ≤ 4 * n then (if v = 4 * n ∨ v % 4 < 2 then .W else .B)
  else if v ≤ 4 * n + (k - 2) then .B else .W

/-- **The race game of a QBF**, as `specOf` (instance.mjs) and `raceGame` (gamerace.mjs) build it:
    a controller for each of `encode`'s variables and `k - 2` unset constants a side; White attacks
    B-LOSE padded with Black's constants, Black W-LOSE (`encodeN`'s) padded with White's; every
    clock is there but a constant's for the other side. -/
def specOf (n : Nat) (φ : CNF) (t c : Nat) (winner : Side) : Spec where
  nc := 4 * n + 1 + 2 * (kOf φ - 2)
  owner := ownerOf n (kOf φ)
  pushable v := decide (v ≤ 4 * n)
  clockOK v s := decide (v ≤ 4 * n) || ownerOf n (kOf φ) v == s
  terms s := match s with
    | .W => (bLoseJS n).map (pad (kOf φ) (4 * n + 1))
    | .B => (wLoseJS n φ).map (pad (kOf φ) (4 * n + 1 + (kOf φ - 2)))
  t := t
  c := c
  k := kOf φ
  winner := winner

end LatticeChess.Race

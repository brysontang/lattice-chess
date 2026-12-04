/-
  Lattice Chess N×N — Any Window of a Board
  =========================================
  `Frame.lean` carries a gadget from its own small board into the corner of a bigger board padded
  with wall. The board of a QBF (`Instance.lean`) is not padded: its gadgets stand side by side,
  each in a window of a board thousands of squares wide. This file carries what a piece can do
  from a small board into any window of any board that shows it (`Shows`: the box `[0, M)²` moved
  by an offset `d` holds what the small board holds), as long as what the piece does stays inside
  the window:

  * `localMoves` computes on the small board the moves of the piece on a square, when they stay
    inside the box: a king's steps, the rays of a queen, rook or bishop that end on a piece inside
    the box, a pawn's step and captures. On the big board the piece has exactly these moves, moved
    by `d` (`pieceMoves_of_local`), given no castling rights, no en-passant trail, and pawns off
    their start and promotion ranks (`PawnPlain`, true in any window two rows clear of the board's
    top and bottom). `pieceMoves` is `pseudoMoves` square by square (`pseudoMoves_eq`);
  * playing such a move on the big board leaves it showing the small board after the move
    (`shows_play`) and changes nothing outside the window (`play_outside`);
  * on a board of kings, queens, rooks, bishops and pawns a square can only be attacked along its
    eight lines, by the first piece on each (`attacked_eq_false_of_lines`). A square whose lines
    end inside the window on pieces that do not attack it (`sealedB`, computed on the small board)
    is not attacked on the big board (`attacked_eq_false_of_sealed`); lines that leave the window
    are proved safe separately (`LineSafe`).

  The small board's side of each statement is a computation the kernel can check, once for a
  gadget, for every board the gadget stands in.
-/
import LatticeChess.Frame

namespace LatticeChess.Rules

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

/-! ## Shifts -/

/-- The square `s` moved by `d`. -/
def shiftSq (d s : Sq) : Sq := (s.1 + d.1, s.2 + d.2)

theorem shiftSq_step (d s w : Sq) :
    (((shiftSq d s).1 + w.1, (shiftSq d s).2 + w.2) : Sq) = shiftSq d (s.1 + w.1, s.2 + w.2) := by
  simp only [shiftSq, Prod.mk.injEq]; omega

theorem shiftSq_inj {d s t : Sq} : shiftSq d s = shiftSq d t ↔ s = t := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only [shiftSq, Prod.mk.injEq]
  omega

/-- A move moved by `d`. -/
def Move.shift (d : Sq) : Move → Move
  | .step f t => .step (shiftSq d f) (shiftSq d t)
  | .push f t => .push (shiftSq d f) (shiftSq d t)
  | .pawnCapture f t => .pawnCapture (shiftSq d f) (shiftSq d t)
  | .promote f t k => .promote (shiftSq d f) (shiftSq d t) k
  | .enPassant f t c => .enPassant (shiftSq d f) (shiftSq d t) (shiftSq d c)
  | .castle f t rf rt => .castle (shiftSq d f) (shiftSq d t) (shiftSq d rf) (shiftSq d rt)

/-! ## A window of a board -/

/-- The board `B` of variant `V` shows the small board `b` at `d`: each square of the box
    `[0, M)²`, moved by `d`, is on `V`'s board and holds what `b` holds there. -/
def Shows (V : Variant) (B : Board) (M : Nat) (d : Sq) (b : Board) : Prop :=
  ∀ t : Sq, inBox M t = true → V.onBoard (shiftSq d t) = true ∧ B (shiftSq d t) = b t

/-- The ray from `s` along `w` on the small board, if it ends inside the box: its squares up to
    and including the first occupied one, or `none` if it reaches the box's edge first (or runs
    out of `fuel`). -/
def localRay (M : Nat) (b : Board) (w : Sq) : Nat → Sq → Option (List Sq)
  | 0, _ => none
  | fuel + 1, s =>
    if inBox M (s.1 + w.1, s.2 + w.2) then
      match b (s.1 + w.1, s.2 + w.2) with
      | none => (localRay M b w fuel (s.1 + w.1, s.2 + w.2)).map ((s.1 + w.1, s.2 + w.2) :: ·)
      | some _ => some [(s.1 + w.1, s.2 + w.2)]
    else none

/-- The walk from `s` along `w` of at most `n` steps on the small board, if it stays inside the
    box; `none` if it would leave it. -/
def localWalk (M : Nat) (b : Board) (w : Sq) : Nat → Sq → Option (List Sq)
  | 0, _ => some []
  | n + 1, s =>
    if inBox M (s.1 + w.1, s.2 + w.2) then
      match b (s.1 + w.1, s.2 + w.2) with
      | none => (localWalk M b w n (s.1 + w.1, s.2 + w.2)).map ((s.1 + w.1, s.2 + w.2) :: ·)
      | some _ => some [(s.1 + w.1, s.2 + w.2)]
    else none

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

theorem localRay_length {w : Sq} : ∀ (fuel : Nat) (s : Sq) (l : List Sq),
    localRay M b w fuel s = some l → l.length ≤ fuel
  | 0, s, l, h => by simp [localRay] at h
  | fuel + 1, s, l, h => by
    simp only [localRay] at h
    split at h
    · split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        have := localRay_length fuel _ l' hl'
        simp only [List.length_cons]
        omega
      · cases h; simp
    · cases h

/-- **A ray that ends inside the window is the same on the big board**, for every cap at least
    its length. -/
theorem walk_of_localRay (h : Shows V B M d b) {w : Sq} : ∀ (fuel : Nat) (s : Sq) (l : List Sq),
    localRay M b w fuel s = some l → ∀ n, l.length ≤ n → V.walk B w (shiftSq d s) n = l.map (shiftSq d)
  | 0, s, l, hl, n, _ => by simp [localRay] at hl
  | fuel + 1, s, l, hl, n, hn => by
    simp only [localRay] at hl
    split at hl
    · rename_i hin
      obtain ⟨hon, hB⟩ := h _ hin
      split at hl
      · rename_i hnone
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
        simp only [Variant.walk, shiftSq_step, hon, ↓reduceIte, hB, hnone, List.map_cons]
        rw [walk_of_localRay h fuel _ l' hl' n' (by simp only [List.length_cons] at hn; omega)]
      · rename_i q hq
        cases hl
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
        simp only [Variant.walk, shiftSq_step, hon, ↓reduceIte, hB, hq, List.map_cons, List.map_nil]
    · cases hl

/-- **A walk that stays inside the window is the same on the big board.** -/
theorem walk_of_localWalk (h : Shows V B M d b) {w : Sq} : ∀ (n : Nat) (s : Sq) (l : List Sq),
    localWalk M b w n s = some l → V.walk B w (shiftSq d s) n = l.map (shiftSq d)
  | 0, s, l, hl => by simp only [localWalk, Option.some.injEq] at hl; subst hl; rfl
  | n + 1, s, l, hl => by
    simp only [localWalk] at hl
    split at hl
    · rename_i hin
      obtain ⟨hon, hB⟩ := h _ hin
      split at hl
      · rename_i hnone
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
        simp only [Variant.walk, shiftSq_step, hon, ↓reduceIte, hB, hnone, List.map_cons]
        rw [walk_of_localWalk h n _ l' hl']
      · rename_i q hq
        cases hl
        simp only [Variant.walk, shiftSq_step, hon, ↓reduceIte, hB, hq, List.map_cons, List.map_nil]
    · cases hl

theorem localRay_mem {w : Sq} : ∀ (fuel : Nat) (s : Sq) (l : List Sq),
    localRay M b w fuel s = some l → ∀ t ∈ l, inBox M t = true
  | 0, s, l, h => by simp [localRay] at h
  | fuel + 1, s, l, h => by
    simp only [localRay] at h
    split at h
    · rename_i hin
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hin
        · exact localRay_mem fuel _ l' hl' t ht
      · cases h
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact hin
    · cases h

theorem localWalk_mem {w : Sq} : ∀ (n : Nat) (s : Sq) (l : List Sq),
    localWalk M b w n s = some l → ∀ t ∈ l, inBox M t = true
  | 0, s, l, h => by simp only [localWalk, Option.some.injEq] at h; subst h; simp
  | n + 1, s, l, h => by
    simp only [localWalk] at h
    split at h
    · rename_i hin
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hin
        · exact localWalk_mem n _ l' hl' t ht
      · cases h
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact hin
    · cases h

end window

/-! ## Officers -/

/-- What a step of a piece of colour `c` from `s` to `t` is, by what stands on `t`: no move onto
    one of its own pieces. -/
def stepTo (bd : Board) (s : Sq) (c : Color) (t : Sq) : Option Move :=
  match bd t with
  | some q => if q.color = c then none else some (.step s t)
  | none => some (.step s t)

/-- The moves of a piece of colour `c` on `s` along `w` on the small board: to each square of its
    ray (`long`) or of its one step, but one of its own pieces; `none` if the ray or the step
    leaves the box. -/
def localSlide (M : Nat) (b : Board) (s : Sq) (c : Color) (long : Bool) (w : Sq) :
    Option (List Move) :=
  (if long then localRay M b w M s else localWalk M b w 1 s).map fun l => l.filterMap (stepTo b s c)

/-- `f` on every element, joined; `none` if `f` gives `none` on any. -/
def optFlatMap {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: l =>
    match f a, optFlatMap f l with
    | some x, some y => some (x ++ y)
    | _, _ => none

theorem flatMap_of_optFlatMap {α β γ : Type} (f : α → Option (List β)) (g : α → List γ)
    (h : β → γ) : ∀ (L : List α) (r : List β), optFlatMap f L = some r →
      (∀ a ∈ L, ∀ x, f a = some x → g a = x.map h) → L.flatMap g = r.map h
  | [], r, hr, _ => by simp only [optFlatMap, Option.some.injEq] at hr; subst hr; rfl
  | a :: L, r, hr, hg => by
    simp only [optFlatMap] at hr
    split at hr
    · rename_i x y hx hy
      cases hr
      rw [List.flatMap_cons, List.map_append, hg a (List.mem_cons_self ..) x hx,
        flatMap_of_optFlatMap f g h L y hy fun a' ha' => hg a' (List.mem_cons_of_mem _ ha')]
    · cases hr

/-- The moves of a king, queen, rook or bishop on `s` of the small board, if every ray of it ends
    inside the box (`none` otherwise, and for any other piece). -/
def localOfficer (M : Nat) (b : Board) (s : Sq) (pc : Piece) : Option (List Move) :=
  match pc.kind with
  | .K => optFlatMap (localSlide M b s pc.color false) (d4Orbit 0 1 ++ d4Orbit 1 1)
  | .Q => optFlatMap (localSlide M b s pc.color true) (d4Orbit 0 1 ++ d4Orbit 1 1)
  | .R => optFlatMap (localSlide M b s pc.color true) (d4Orbit 0 1)
  | .B => optFlatMap (localSlide M b s pc.color true) (d4Orbit 1 1)
  | _ => none

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr_mem l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

theorem filterMap_stepTo (h : Shows V B M d b) {s : Sq} {c : Color} {l : List Sq}
    (hl : ∀ t ∈ l, inBox M t = true) :
    (l.map (shiftSq d)).filterMap (stepTo B (shiftSq d s) c) =
      (l.filterMap (stepTo b s c)).map (Move.shift d) := by
  rw [List.filterMap_map, List.map_filterMap]
  apply filterMap_congr_mem
  intro t ht
  have hB := (h t (hl t ht)).2
  simp only [Function.comp_apply, stepTo, hB]
  cases b t with
  | none => rfl
  | some q => by_cases hq : q.color = c <;> simp [hq, Move.shift]

/-- **One direction of a piece's moves, on the big board**: the same as on the small board, moved,
    when its ray (for a queen, rook or bishop: any cap of at least `M`) or its step (a king's: cap
    one) ends inside the window. -/
theorem slide_of_local (h : Shows V B M d b) {s w : Sq} {c : Color} {long : Bool} {cap : Nat}
    (hcap : if long then M ≤ cap else cap = 1) {x : List Move}
    (hx : localSlide M b s c long w = some x) :
    (V.walk B w (shiftSq d s) cap).filterMap (stepTo B (shiftSq d s) c) = x.map (Move.shift d) := by
  unfold localSlide at hx
  cases long with
  | true =>
    simp only [↓reduceIte] at hx hcap
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [walk_of_localRay h M s l hl cap (by have := localRay_length M s l hl; omega)]
    exact filterMap_stepTo h (localRay_mem M s l hl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hx hcap
    subst hcap
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [walk_of_localWalk h 1 s l hl]
    exact filterMap_stepTo h (localWalk_mem 1 s l hl)

theorem officerMoves_eq (bd : Board) (s : Sq) (pc : Piece) :
    V.officerMoves bd s pc = (V.atoms pc.kind).flatMap fun (a, b, cap) =>
      (d4Orbit a b).flatMap fun v => (V.walk bd v s cap).filterMap (stepTo bd s pc.color) := by
  unfold Variant.officerMoves
  congr 1

/-- **A king's, queen's, rook's or bishop's moves on the big board** are its moves on the small
    board, moved, when each of its rays ends inside the window. -/
theorem officerMoves_of_local (h : Shows V B M d b) (hM : M ≤ V.N) {s : Sq} {pc : Piece}
    {ms : List Move} (hms : localOfficer M b s pc = some ms) :
    V.officerMoves B (shiftSq d s) pc = ms.map (Move.shift d) := by
  rw [officerMoves_eq]
  obtain ⟨c, k⟩ := pc
  cases k <;> simp only [localOfficer, reduceCtorEq] at hms <;>
    simp only [Variant.atoms, List.flatMap_cons, List.flatMap_nil, List.append_nil] <;>
    first
    | (rw [← List.flatMap_append]
       exact flatMap_of_optFlatMap _ _ _ _ ms hms fun w _ x hx =>
         slide_of_local h (long := true) (by simpa using hM) hx)
    | (rw [← List.flatMap_append]
       exact flatMap_of_optFlatMap _ _ _ _ ms hms fun w _ x hx =>
         slide_of_local h (long := false) rfl hx)
    | exact flatMap_of_optFlatMap _ _ _ _ ms hms fun w _ x hx =>
         slide_of_local h (long := true) (by simpa using hM) hx

end window

/-! ## Pawns -/

/-- A capture of a pawn of colour `c` from `s` onto `t`, by what stands there. -/
def pawnTake (bd : Board) (s : Sq) (c : Color) (t : Sq) : List Move :=
  match bd t with
  | some q => if q.color = c then [] else [.pawnCapture s t]
  | none => []

/-- A pawn's moves on the small board, if its square ahead and both its forward diagonals are in
    the box: one step ahead onto an empty square, and the captures of the other side's pieces on
    its diagonals. (On the big board it must not stand on its start rank where the square ahead
    is empty, nor in front of its promotion rank, and there must be no en-passant trail.) -/
def localPawn (M : Nat) (b : Board) (s : Sq) (c : Color) : Option (List Move) :=
  if inBox M (s.1, s.2 + pawnDir c) && inBox M (s.1 + -1, s.2 + pawnDir c) &&
      inBox M (s.1 + 1, s.2 + pawnDir c) then
    some ((if b (s.1, s.2 + pawnDir c) = none then [Move.push s (s.1, s.2 + pawnDir c)] else []) ++
      (pawnTake b s c (s.1 + -1, s.2 + pawnDir c) ++ pawnTake b s c (s.1 + 1, s.2 + pawnDir c)))
  else none

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

theorem shiftSq_pawn (d s : Sq) (dx dy : Int) :
    (((shiftSq d s).1 + dx, (shiftSq d s).2 + dy) : Sq) = shiftSq d (s.1 + dx, s.2 + dy) := by
  simp only [shiftSq, Prod.mk.injEq]; omega

/-- **A pawn's moves on the big board** are its moves on the small board, moved, when its square
    ahead and its diagonals are inside the window, it is not on its start rank with the square
    ahead empty, not in front of its promotion rank, and there is no en-passant trail. -/
theorem pawnMoves_of_local (h : Shows V B M d b) {P : Position} (hPB : P.board = B)
    (hep : P.ep = none) {s : Sq} {c : Color}
    (hstart : b (s.1, s.2 + pawnDir c) = none → (shiftSq d s).2 ≠ V.startRank c)
    (hpromo : (shiftSq d s).2 + pawnDir c ≠ V.promoRank c) {ms : List Move}
    (hms : localPawn M b s c = some ms) :
    V.pawnMoves P (shiftSq d s) c = ms.map (Move.shift d) := by
  unfold localPawn at hms
  split at hms
  · rename_i hin
    simp only [Bool.and_eq_true] at hin
    obtain ⟨⟨hf, hl⟩, hr⟩ := hin
    cases hms
    obtain ⟨honf, hBf⟩ := h _ hf
    obtain ⟨honl, hBl⟩ := h _ hl
    obtain ⟨honr, hBr⟩ := h _ hr
    have ef : (((shiftSq d s).1 + (0, pawnDir c).1, (shiftSq d s).2 + (0, pawnDir c).2) : Sq) =
        shiftSq d (s.1, s.2 + pawnDir c) := by simp only [shiftSq, Prod.mk.injEq]; omega
    have hpromo' : (shiftSq d (s.1, s.2 + pawnDir c)).2 ≠ V.promoRank c := by
      simp only [shiftSq] at hpromo ⊢; omega
    unfold Variant.pawnMoves
    simp only [hPB, hep]
    rw [List.map_append, List.map_append]
    congr 1
    · -- the push
      cases hbf : b (s.1, s.2 + pawnDir c) with
      | none =>
        have hk : (if (shiftSq d s).2 = V.startRank c then LatticeChess.pawnInitialPush V.N else 1) = 1 := by
          rw [ite_eq_right (hstart hbf)]
        rw [hk]
        simp only [Variant.walk, ef, honf, ↓reduceIte, hBf, hbf, List.filter_cons, List.filter_nil,
          decide_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpromo', List.map_cons,
          List.map_nil, Move.shift]
      | some q =>
        obtain ⟨k, hk⟩ : ∃ k, (if (shiftSq d s).2 = V.startRank c then
            LatticeChess.pawnInitialPush V.N else 1) = k + 1 := by
          split
          · exact ⟨LatticeChess.pawnInitialPush V.N - 1, by
              unfold LatticeChess.pawnInitialPush; omega⟩
          · exact ⟨0, rfl⟩
        rw [hk]
        have hw : V.walk B (0, pawnDir c) (shiftSq d s) (k + 1) = [shiftSq d (s.1, s.2 + pawnDir c)] := by
          simp only [Variant.walk, ef, honf, ↓reduceIte, hBf, hbf]
        rw [hw]
        simp [hBf, hbf]
    · -- the captures
      have el : (((shiftSq d s).1 + -1, (shiftSq d s).2 + pawnDir c) : Sq) =
          shiftSq d (s.1 + -1, s.2 + pawnDir c) := shiftSq_pawn d s _ _
      have er : (((shiftSq d s).1 + 1, (shiftSq d s).2 + pawnDir c) : Sq) =
          shiftSq d (s.1 + 1, s.2 + pawnDir c) := shiftSq_pawn d s _ _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, el, er, honl, honr,
        ↓reduceIte, hBl, hBr]
      congr 1
      · unfold pawnTake
        cases b (s.1 + -1, s.2 + pawnDir c) with
        | none => rfl
        | some q => by_cases hq : q.color = c <;> simp [hq, hpromo, Move.shift]
      · unfold pawnTake
        cases b (s.1 + 1, s.2 + pawnDir c) with
        | none => rfl
        | some q => by_cases hq : q.color = c <;> simp [hq, hpromo, Move.shift]
  · cases hms

end window

/-! ## A piece's moves -/

/-- The pseudo-legal moves of the piece on `s`: `pseudoMoves`, square by square. -/
def Variant.pieceMoves (V : Variant) (p : Position) (s : Sq) : List Move :=
  match p.board s with
  | some pc =>
    if pc.color = p.turn then
      match pc.kind with
      | .P => V.pawnMoves p s pc.color
      | .K => V.officerMoves p.board s pc ++ V.castleMoves p s
      | _ => V.officerMoves p.board s pc
    else []
  | none => []

theorem Variant.pseudoMoves_eq (V : Variant) (p : Position) :
    V.pseudoMoves p = V.squares.flatMap (V.pieceMoves p) := rfl

theorem Variant.mem_pseudoMoves_iff (V : Variant) {p : Position} {m : Move} :
    m ∈ V.pseudoMoves p ↔ ∃ s, V.onBoard s = true ∧ m ∈ V.pieceMoves p s := by
  rw [V.pseudoMoves_eq, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hm⟩; exact ⟨s, V.mem_squares hs, hm⟩
  · rintro ⟨s, hs, hm⟩; exact ⟨s, V.mem_squares_of_onBoard hs, hm⟩

/-- The moves of the piece on `s` of the small board, with side `c` to move, if they all lie in
    the box (a king's, queen's, rook's or bishop's rays end inside it, a pawn's squares ahead are
    in it); `none` otherwise, or for any other piece. -/
def localMoves (M : Nat) (b : Board) (c : Color) (s : Sq) : Option (List Move) :=
  match b s with
  | some pc =>
    if pc.color = c then
      match pc.kind with
      | .P => localPawn M b s pc.color
      | _ => localOfficer M b s pc
    else some []
  | none => some []

/-- A pawn of colour `c` on `s` (in the window at `d`) stands where its moves on the big board are
    the plain ones: not on its start rank with the square ahead empty, and not in front of its
    promotion rank. -/
def PawnPlain (V : Variant) (d : Sq) (b : Board) (s : Sq) (c : Color) : Prop :=
  (b (s.1, s.2 + pawnDir c) = none → (shiftSq d s).2 ≠ V.startRank c) ∧
    (shiftSq d s).2 + pawnDir c ≠ V.promoRank c

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

/-- Pawns are plain everywhere in a window that keeps two rows off the big board's top and bottom
    edges. -/
theorem pawnPlain_of_rows (hrows : 2 ≤ d.2 ∧ d.2 + M + 2 ≤ V.N) {s : Sq} (hs : inBox M s = true)
    (c : Color) : PawnPlain V d b s c := by
  rw [inBox_iff] at hs
  refine ⟨fun _ => ?_, ?_⟩ <;> cases c <;>
    simp only [shiftSq, Variant.startRank, Variant.promoRank, pawnDir] <;> omega

/-- **The moves of a piece on the big board** are its moves on the small board, moved, when they
    all lie inside the window (`localMoves`), pawns are plain there, and there are no castling
    rights and no en-passant trail. -/
theorem pieceMoves_of_local (h : Shows V B M d b) (hM : M ≤ V.N) {P : Position}
    (hPB : P.board = B) (hep : P.ep = none) (hcas : P.castling = ⟨false, false, false, false⟩)
    {s : Sq} (hs : inBox M s = true) (hplain : ∀ c, PawnPlain V d b s c) {ms : List Move}
    (hms : localMoves M b P.turn s = some ms) :
    V.pieceMoves P (shiftSq d s) = ms.map (Move.shift d) := by
  have hBs := (h s hs).2
  unfold Variant.pieceMoves localMoves at *
  rw [hPB, hBs]
  cases hbs : b s with
  | none => rw [hbs] at hms; cases hms; rfl
  | some pc =>
    rw [hbs] at hms
    simp only at hms ⊢
    by_cases hc : pc.color = P.turn
    · rw [ite_eq_left hc] at hms ⊢
      obtain ⟨col, k⟩ := pc
      cases k <;> simp only at hms ⊢
      case P => exact pawnMoves_of_local h hPB hep (hplain col).1 (hplain col).2 hms
      case K =>
        rw [V.castleMoves_eq_nil hcas, List.append_nil]
        exact officerMoves_of_local h hM hms
      all_goals first
        | exact officerMoves_of_local h hM hms
        | (simp only [localOfficer] at hms; cases hms)
    · rw [ite_eq_right hc] at hms ⊢
      cases hms
      rfl

end window

/-! ## Playing a move inside the window -/

/-- The small board after a move of a piece from `f` to `t` (a step, a push or a pawn's capture). -/
def localPlay (b : Board) : Move → Board
  | .step f t | .push f t | .pawnCapture f t => (b.set f none).set t (b f)
  | _ => b

/-- The moves the small board's generators make: a step, a push or a pawn's capture, with both
    squares in the box. -/
def LocalMove (M : Nat) : Move → Prop
  | .step f t | .push f t | .pawnCapture f t => inBox M f = true ∧ inBox M t = true
  | _ => False

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

theorem Board.set_shift (B : Board) (d s t : Sq) (x : Option Piece) :
    (B.set (shiftSq d s) x) (shiftSq d t) = if t = s then x else B (shiftSq d t) := by
  simp only [Board.set, shiftSq_inj]

theorem shows_set (h : Shows V B M d b) {s : Sq} (x : Option Piece) :
    Shows V (B.set (shiftSq d s) x) M d (b.set s x) := by
  intro t ht
  refine ⟨(h t ht).1, ?_⟩
  rw [Board.set_shift, (h t ht).2]
  rfl

/-- **A move inside the window, played on the big board,** leaves it showing the small board after
    the same move. -/
theorem shows_play (h : Shows V B M d b) {P : Position} (hPB : P.board = B) {m : Move}
    (hm : LocalMove M m) : Shows V (V.play P (m.shift d)).board M d (localPlay b m) := by
  cases m <;> simp only [LocalMove] at hm
  all_goals
    obtain ⟨hf, -⟩ := hm
    simp only [Move.shift, Variant.play, Variant.finish, localPlay, hPB]
    rw [(h _ hf).2]
    exact shows_set (shows_set h none) _

/-- …and changes nothing outside it. -/
theorem play_outside {P : Position} {m : Move} (hm : LocalMove M m) {x : Sq}
    (hx : ∀ t, inBox M t = true → x ≠ shiftSq d t) :
    (V.play P (m.shift d)).board x = P.board x := by
  cases m <;> simp only [LocalMove] at hm
  all_goals
    obtain ⟨hf, ht⟩ := hm
    simp only [Move.shift, Variant.play, Variant.finish, Board.set]
    rw [ite_eq_right (hx _ ht), ite_eq_right (hx _ hf)]

/-- A move of one square leaves no en-passant trail. -/
theorem epTrailOf_short {f t : Sq} (h : (t.2 - f.2).natAbs < 2) : Variant.epTrailOf f t = none := by
  unfold Variant.epTrailOf
  simp only
  rw [ite_eq_right (by omega)]

end window

/-! ## Attacks along lines -/

/-- The eight directions of a queen. -/
def dirs8 : List Sq := [(0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- Kings, queens, rooks, bishops and pawns: the pieces that attack only along lines. -/
def basicKind : Kind → Bool
  | .K | .Q | .R | .B | .P => true
  | _ => false

/-- Whether the piece `pc`, standing `j` squares from a square along `u` with nothing between,
    attacks that square (the worst for any piece but a king, queen, rook, bishop or pawn). -/
def attacksAlong (pc : Piece) (u : Sq) (j : Nat) : Bool :=
  match pc.kind with
  | .Q => true
  | .R => u.1 == 0 || u.2 == 0
  | .B => u.1 != 0 && u.2 != 0
  | .K => j == 1
  | .P => j == 1 && u.1 != 0 && u.2 == -pawnDir pc.color
  | _ => true

/-- Along the line from `t` in direction `u`, the first piece of side `c` (with nothing before it)
    does not attack `t`. -/
def LineSafe (bd : Board) (t u : Sq) (c : Color) : Prop :=
  ∀ j : Nat, 1 ≤ j → (∀ i : Nat, 1 ≤ i → i < j → bd (rayAt t u i) = none) →
    ∀ pc, bd (rayAt t u j) = some pc → pc.color = c → attacksAlong pc u j = false

theorem rayAt_zero (s w : Sq) : rayAt s w 0 = s := by simp [rayAt]

/-- Back along a ray: `i` steps back from the `j`-th square is the `(j - i)`-th. -/
theorem rayAt_back (s v : Sq) {i j : Nat} (hij : i ≤ j) :
    rayAt (rayAt s v j) (-v.1, -v.2) i = rayAt s v (j - i) := by
  simp only [rayAt, Prod.mk.injEq]
  rw [Int.ofNat_sub hij, Int.sub_mul, Int.sub_mul, Int.mul_neg, Int.mul_neg]
  constructor <;> omega

theorem neg_mem_dirs8 {a b : Nat} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1)) {v : Sq}
    (hv : v ∈ d4Raw a b) : ((-v.1, -v.2) : Sq) ∈ dirs8 := by
  obtain ⟨v1, v2⟩ := v
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **No attack but along the lines**: on a board of kings, queens, rooks, bishops and pawns, `t`
    is not attacked by side `c` if along each of the eight directions the first piece does not
    attack `t` from where it stands. -/
theorem attacked_eq_false_of_lines (V : Variant) {bd : Board} {t : Sq} {c : Color}
    (hbasic : ∀ s pc, bd s = some pc → basicKind pc.kind = true)
    (h : ∀ u ∈ dirs8, LineSafe bd t u c) :
    V.attacked bd t c = false := by
  apply V.attacked_eq_false
  intro s pc _ hbs hc
  have hb := hbasic s pc hbs
  cases hA : V.attacksFrom bd s pc t with
  | false => rfl
  | true =>
    exfalso
    by_cases hP : pc.kind = .P
    · -- a pawn attacks the squares diagonally in front of it
      have hA' := hA
      unfold Variant.attacksFrom at hA'
      rw [hP] at hA'
      simp only [decide_eq_true_eq] at hA'
      obtain ⟨hy, hx⟩ := hA'
      have hu : ((s.1 - t.1, s.2 - t.2) : Sq) ∈ dirs8 := by
        simp only [dirs8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        cases hcol : pc.color <;> simp only [hcol, pawnDir] at hy <;> omega
      have hs : rayAt t (s.1 - t.1, s.2 - t.2) 1 = s := by
        obtain ⟨s1, s2⟩ := s; simp only [rayAt, Prod.mk.injEq]; omega
      have := h _ hu 1 (Nat.le_refl _) (fun i hi1 hi => by omega) pc (by rw [hs]; exact hbs) hc
      have e1 : (s.1 - t.1 != 0) = true := by simp only [bne_iff_ne, ne_eq]; omega
      have e2 : (s.2 - t.2 == -pawnDir pc.color) = true := by simp only [beq_iff_eq]; omega
      simp [attacksAlong, hP, e1, e2] at this
    · obtain ⟨a, b, cap, hatom, w, hw, ht⟩ := (V.attacksFrom_officer hP).mp hA
      obtain ⟨j, hj1, hjc, rfl, -, hbetween⟩ := (V.mem_walk_iff cap s t).mp ht
      have hw' := (mem_d4Orbit_iff a b w).mp hw
      have hs : rayAt (rayAt s w j) (-w.1, -w.2) j = s := by
        rw [rayAt_back s w (Nat.le_refl j), Nat.sub_self, rayAt_zero]
      have hfree : ∀ i : Nat, 1 ≤ i → i < j → bd (rayAt (rayAt s w j) (-w.1, -w.2) i) = none := by
        intro i hi1 hi
        rw [rayAt_back s w (Nat.le_of_lt hi)]
        exact (hbetween (j - i) (by omega) (by omega)).2
      obtain ⟨col, k⟩ := pc
      cases k <;> simp only [basicKind, reduceCtorEq] at hb hP <;>
        simp only [Variant.atoms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hatom
      case K =>
        have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by omega
        have := h _ (neg_mem_dirs8 hab hw') j hj1 hfree _ (by rw [hs]; exact hbs) hc
        simp only [attacksAlong] at this
        revert this; simp only [beq_eq_false_iff_ne]; omega
      case Q =>
        have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by omega
        have := h _ (neg_mem_dirs8 hab hw') j hj1 hfree _ (by rw [hs]; exact hbs) hc
        simp [attacksAlong] at this
      case R =>
        obtain ⟨rfl, rfl, rfl⟩ := hatom
        have := h _ (neg_mem_dirs8 (Or.inl ⟨rfl, rfl⟩) hw') j hj1 hfree _ (by rw [hs]; exact hbs) hc
        simp only [attacksAlong] at this
        obtain ⟨w1, w2⟩ := w
        simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw'
        revert this
        rcases hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      case B =>
        obtain ⟨rfl, rfl, rfl⟩ := hatom
        have := h _ (neg_mem_dirs8 (Or.inr ⟨rfl, rfl⟩) hw') j hj1 hfree _ (by rw [hs]; exact hbs) hc
        simp only [attacksAlong] at this
        obtain ⟨w1, w2⟩ := w
        simp only [d4Raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw'
        revert this
        rcases hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ## Attacks seen in a window -/

/-- How far from `s` along `w` the first occupied square of the small board is, if it and every
    square before it lie in the box. -/
def firstHit (M : Nat) (b : Board) (w : Sq) : Nat → Sq → Option Nat
  | 0, _ => none
  | fuel + 1, s =>
    if inBox M (s.1 + w.1, s.2 + w.2) then
      match b (s.1 + w.1, s.2 + w.2) with
      | none => (firstHit M b w fuel (s.1 + w.1, s.2 + w.2)).map (· + 1)
      | some _ => some 1
    else none

/-- The square `k` of the small board is sealed against side `c`: along each of the eight
    directions but those in `skip`, the first piece stands inside the box and does not attack
    `k` from there. -/
def sealedB (M : Nat) (b : Board) (k : Sq) (c : Color) (skip : List Sq := []) : Bool :=
  dirs8.all fun u =>
    skip.contains u ||
      match firstHit M b u M k with
      | some j =>
        match b (rayAt k u j) with
        | some pc => !(pc.color == c && attacksAlong pc u j)
        | none => true
      | none => false

section window

variable {V : Variant} {B : Board} {M : Nat} {d : Sq} {b : Board}

theorem firstHit_spec {w : Sq} : ∀ (fuel : Nat) (s : Sq) (j : Nat), firstHit M b w fuel s = some j →
    1 ≤ j ∧ inBox M (rayAt s w j) = true ∧ b (rayAt s w j) ≠ none ∧
      ∀ i : Nat, 1 ≤ i → i < j → inBox M (rayAt s w i) = true ∧ b (rayAt s w i) = none
  | 0, s, j, h => by simp [firstHit] at h
  | fuel + 1, s, j, h => by
    simp only [firstHit] at h
    split at h
    · rename_i hin
      split at h
      · rename_i hnone
        obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, hin', hocc, hbefore⟩ := firstHit_spec fuel _ j' hj'
        rw [← rayAt_one, rayAt_succ] at hin' hocc
        refine ⟨by omega, hin', hocc, fun i hi1 hi => ?_⟩
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · obtain rfl : i = 1 := by omega
          rw [rayAt_one]; exact ⟨hin, hnone⟩
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have := hbefore i' (by omega) (by omega)
          rw [← rayAt_one, rayAt_succ] at this
          exact this
      · rename_i q hq
        cases h
        refine ⟨Nat.le_refl _, by rw [rayAt_one]; exact hin, by rw [rayAt_one, hq]; simp,
          fun i hi1 hi => by omega⟩
    · cases h

theorem rayAt_shift (d k u : Sq) (i : Nat) : rayAt (shiftSq d k) u i = shiftSq d (rayAt k u i) := by
  simp only [rayAt, shiftSq, Prod.mk.injEq]; omega

/-- **A line seen in the window**: if the first piece from `k` along `u` stands inside the box,
    the line on the big board is safe when that piece does not attack `k`. -/
theorem lineSafe_of_firstHit (h : Shows V B M d b) {k u : Sq} {fuel j0 : Nat}
    (hj0 : firstHit M b u fuel k = some j0) {c : Color}
    (hok : ∀ pc, b (rayAt k u j0) = some pc → pc.color = c → attacksAlong pc u j0 = false) :
    LineSafe B (shiftSq d k) u c := by
  obtain ⟨h1, hin0, hocc0, hbefore⟩ := firstHit_spec fuel k j0 hj0
  intro j hj hfree pc hpc hc
  rw [rayAt_shift] at hpc
  rcases Nat.lt_trichotomy j j0 with hlt | rfl | hgt
  · obtain ⟨hin, hnone⟩ := hbefore j hj hlt
    rw [(h _ hin).2, hnone] at hpc
    cases hpc
  · rw [(h _ hin0).2] at hpc
    exact hok pc hpc hc
  · have := hfree j0 h1 hgt
    rw [rayAt_shift, (h _ hin0).2] at this
    exact absurd this hocc0

/-- **A sealed square is not attacked**: on a board of kings, queens, rooks, bishops and pawns, a
    square sealed in the window is not attacked, given that the lines it skips are safe. -/
theorem attacked_eq_false_of_sealed (h : Shows V B M d b)
    (hbasic : ∀ s pc, B s = some pc → basicKind pc.kind = true) {k : Sq} {c : Color}
    {skip : List Sq} (hk : sealedB M b k c skip = true)
    (hskip : ∀ u ∈ skip, LineSafe B (shiftSq d k) u c) :
    V.attacked B (shiftSq d k) c = false := by
  apply attacked_eq_false_of_lines V hbasic
  intro u hu
  have hu' := List.all_eq_true.mp hk u hu
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hu'
  rcases hu' with hsk | hu'
  · exact hskip u hsk
  · split at hu'
    · rename_i j hj
      refine lineSafe_of_firstHit h hj fun pc hpc hc => ?_
      rw [hpc] at hu'
      simp only [hc, beq_self_eq_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at hu'
      exact hu'
    · cases hu'

end window

end LatticeChess.Rules

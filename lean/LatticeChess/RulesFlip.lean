/-
  Lattice Chess N×N — The Rules Turned Upside Down
  ================================================
  The rules (`Rules.lean`) do not tell the board from itself turned upside down with the colours
  swapped (`Position.flip`: rank `y` becomes `N - 1 - y`, White becomes Black, the other side
  is to move, castling rights and the en-passant trail to match). The board of every QBF is two
  halves, Black's attack above the seam and White's below it turned over (`Instance.lean`), so
  with this each gadget's moves need proving only once, in a half's own frame.

  Main results:
  * `walk_flip`, `attacksFrom_flip`, `attacked_flip`: rays and attacks turned over;
  * `inCheck_flip`: check, given at most one king of the colour (`OneKing`);
  * `mem_pieceMoves_flip`, `mem_pseudoMoves_flip`: a piece's pseudo-legal moves turned over are
    the moves of the piece turned over (pawns, en passant and castling included);
  * `play_flip`: playing the move turned over gives the position turned over;
  * `oneKing_play`: no pseudo-legal move makes a second king of either colour;
  * `mem_legalMoves_flip`, `legalMoves_flip_eq_nil`: the legal moves turned over, with one king
    for the side to move.
-/
import LatticeChess.Locality

namespace LatticeChess.Rules

open LatticeChess (d4Orbit d4Raw mem_d4Orbit_iff)

/-! ## Turning the board over -/

/-- The square `s` with the board turned upside down: rank `y` becomes `N - 1 - y`. -/
def flipSq (N : Int) (s : Sq) : Sq := (s.1, N - 1 - s.2)

@[simp] theorem flipSq_flipSq (N : Int) (s : Sq) : flipSq N (flipSq N s) = s := by
  simp only [flipSq]; ext <;> simp only; omega

theorem flipSq_inj {N : Int} {s t : Sq} : flipSq N s = flipSq N t ↔ s = t := by
  constructor
  · intro h; rw [← flipSq_flipSq N s, h, flipSq_flipSq]
  · rintro rfl; rfl

/-- The piece with its colour swapped. -/
def Piece.flip (pc : Piece) : Piece := ⟨pc.color.opp, pc.kind⟩

@[simp] theorem Piece.flip_flip (pc : Piece) : pc.flip.flip = pc := by
  simp [Piece.flip, Color.opp_opp]

@[simp] theorem Piece.flip_color (pc : Piece) : pc.flip.color = pc.color.opp := rfl
@[simp] theorem Piece.flip_kind (pc : Piece) : pc.flip.kind = pc.kind := rfl

theorem Piece.flip_inj {p q : Piece} : p.flip = q.flip ↔ p = q := by
  constructor
  · intro h; rw [← Piece.flip_flip p, h, Piece.flip_flip]
  · rintro rfl; rfl

theorem Color.opp_inj {a b : Color} : a.opp = b.opp ↔ a = b := by
  cases a <;> cases b <;> decide

theorem Piece.flip_eq {p q : Piece} : p.flip = q ↔ p = q.flip := by
  rw [← Piece.flip_inj, Piece.flip_flip]

/-- The board turned upside down with the colours swapped. -/
def Board.flip (N : Int) (bd : Board) : Board := fun s => (bd (flipSq N s)).map Piece.flip

@[simp] theorem Board.flip_apply (N : Int) (bd : Board) (s : Sq) :
    bd.flip N s = (bd (flipSq N s)).map Piece.flip := rfl

@[simp] theorem Board.flip_flip (N : Int) (bd : Board) : (bd.flip N).flip N = bd := by
  funext s; cases h : bd s <;> simp [h]

theorem Board.flip_set (N : Int) (bd : Board) (s : Sq) (x : Option Piece) :
    (bd.set s x).flip N = (bd.flip N).set (flipSq N s) (x.map Piece.flip) := by
  funext t
  simp only [Board.flip_apply, Board.set]
  by_cases h : t = flipSq N s
  · rw [ite_eq_left h, ite_eq_left (by rw [h, flipSq_flipSq])]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [← e, flipSq_flipSq]))]

theorem flip_none {N : Int} {bd : Board} {s : Sq} :
    bd.flip N (flipSq N s) = none ↔ bd s = none := by
  simp

theorem flip_some {N : Int} {bd : Board} {s : Sq} {pc : Piece} :
    bd.flip N (flipSq N s) = some pc ↔ bd s = some pc.flip := by
  simp only [Board.flip_apply, flipSq_flipSq]
  cases bd s <;> simp [Piece.flip_eq]

namespace Variant

variable (V : Variant)

theorem onBoard_flip (s : Sq) : V.onBoard (flipSq V.N s) = V.onBoard s := by
  cases h : V.onBoard s
  · cases h' : V.onBoard (flipSq V.N s)
    · rfl
    · rw [onBoard_iff] at h'
      have : V.onBoard s = true := by rw [onBoard_iff]; simp only [flipSq] at h'; omega
      rw [h] at this; cases this
  · rw [onBoard_iff] at h ⊢; simp only [flipSq]; omega

/-- A ray turned over is the ray along the reflected direction. -/
theorem walk_flip (bd : Board) (v : Sq) : ∀ (n : Nat) (cur : Sq),
    V.walk (bd.flip V.N) (v.1, -v.2) (flipSq V.N cur) n = (V.walk bd v cur n).map (flipSq V.N)
  | 0, _ => rfl
  | n + 1, cur => by
    have hn : ((flipSq V.N cur).1 + (v.1, -v.2).1, (flipSq V.N cur).2 + (v.1, -v.2).2) =
        flipSq V.N (cur.1 + v.1, cur.2 + v.2) := by
      simp only [flipSq, Prod.mk.injEq, true_and]; omega
    simp only [walk]
    rw [hn, onBoard_flip]
    split
    · rw [Board.flip_apply, flipSq_flipSq]
      cases bd (cur.1 + v.1, cur.2 + v.2) with
      | none => simp only [Option.map_none, List.map_cons]; rw [walk_flip bd v n]
      | some _ => simp
    · rfl

theorem mem_d4Raw_refl {a b : Nat} {v : Sq} (h : v ∈ d4Raw a b) : (v.1, -v.2) ∈ d4Raw a b := by
  obtain ⟨dx, dy⟩ := v
  simp only [d4Raw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem mem_d4Orbit_refl {a b : Nat} {v : Sq} (h : v ∈ d4Orbit a b) :
    (v.1, -v.2) ∈ d4Orbit a b := by
  rw [mem_d4Orbit_iff] at h ⊢; exact mem_d4Raw_refl h

/-- An `any` over an orbit does not see the reflection. -/
theorem any_refl {l : List Sq} (hl : ∀ v ∈ l, (v.1, -v.2) ∈ l) (g : Sq → Bool) :
    (l.any fun v => g (v.1, -v.2)) = l.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hg⟩; exact ⟨_, hl v hv, hg⟩
  · rintro ⟨v, hv, hg⟩
    refine ⟨(v.1, -v.2), hl v hv, ?_⟩
    simp only [Int.neg_neg]; exact hg

theorem attacksFrom_flip (bd : Board) (s : Sq) (pc : Piece) (t : Sq) :
    V.attacksFrom (bd.flip V.N) (flipSq V.N s) pc.flip (flipSq V.N t) =
      V.attacksFrom bd s pc t := by
  unfold attacksFrom
  simp only [Piece.flip_kind]
  split
  · rename_i hk
    have hd : pawnDir pc.flip.color = - pawnDir pc.color := by
      simp only [Piece.flip_color]; cases pc.color <;> rfl
    rw [hd]
    apply decide_eq_decide.mpr
    simp only [flipSq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · congr 1
    funext ⟨a, b, cap⟩
    have : (fun v : Sq => (V.walk (bd.flip V.N) v (flipSq V.N s) cap).contains (flipSq V.N t)) =
        fun v : Sq => (fun w : Sq => (V.walk bd w s cap).contains t) (v.1, -v.2) := by
      funext v
      have hv := V.walk_flip bd (v.1, -v.2) cap s
      simp only [Int.neg_neg] at hv
      rw [hv]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map, flipSq_inj]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro h; exact ⟨t, h, rfl⟩
    simp only
    rw [this]
    exact any_refl (fun v hv => mem_d4Raw_refl hv) (fun w => (V.walk bd w s cap).contains t)


theorem flip_some' {N : Int} {bd : Board} {s : Sq} {pc : Piece} :
    bd.flip N s = some pc ↔ bd (flipSq N s) = some pc.flip := by
  rw [← flip_some, flipSq_flipSq]

/-- Any test over the squares does not see the board turned over. -/
theorem any_squares_flip (g : Sq → Bool) :
    (V.squares.any fun s => g (flipSq V.N s)) = V.squares.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨_, V.mem_squares_of_onBoard (by rw [onBoard_flip]; exact V.mem_squares hs), h⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨flipSq V.N s, V.mem_squares_of_onBoard (by rw [onBoard_flip]; exact V.mem_squares hs),
      ?_⟩
    rw [flipSq_flipSq]; exact h

theorem attacked_flip (bd : Board) (t : Sq) (c : Color) :
    V.attacked (bd.flip V.N) (flipSq V.N t) c.opp = V.attacked bd t c := by
  unfold attacked
  rw [← any_squares_flip V]
  congr 1
  funext s
  rw [Board.flip_apply, flipSq_flipSq]
  cases bd s with
  | none => rfl
  | some pc =>
    simp only [Option.map_some]
    rw [V.attacksFrom_flip bd s pc t, Piece.flip_color]
    congr 1
    exact decide_eq_decide.mpr Color.opp_inj

/-- At most one king of colour `c` on the board. -/
def OneKing (bd : Board) (c : Color) : Prop :=
  ∀ s t, V.onBoard s = true → V.onBoard t = true → bd s = some ⟨c, .K⟩ → bd t = some ⟨c, .K⟩ →
    s = t

theorem king_flip (c : Color) : (⟨c.opp, .K⟩ : Piece).flip = ⟨c, .K⟩ := by
  simp [Piece.flip, Color.opp_opp]

theorem oneKing_flip {bd : Board} {c : Color} (h : V.OneKing bd c) :
    V.OneKing (bd.flip V.N) c.opp := by
  intro s t hs ht hbs hbt
  rw [flip_some', king_flip] at hbs hbt
  have := h _ _ (by rw [onBoard_flip]; exact hs) (by rw [onBoard_flip]; exact ht) hbs hbt
  exact flipSq_inj.mp this

theorem kingSq?_flip {bd : Board} {c : Color} (h : V.OneKing bd c) :
    V.kingSq? (bd.flip V.N) c.opp = (V.kingSq? bd c).map (flipSq V.N) := by
  cases hk : V.kingSq? bd c with
  | some k =>
    have hks := V.mem_squares (List.mem_of_find?_eq_some hk)
    have hkb := List.find?_some hk
    simp only [decide_eq_true_eq] at hkb
    simp only [Option.map_some]
    refine V.kingSq?_eq (by rw [onBoard_flip]; exact hks) ?_ ?_
    · rw [flip_some, king_flip]; exact hkb
    · intro s hs hbs
      exact V.oneKing_flip h s _ hs (by rw [onBoard_flip]; exact hks) hbs
        (by rw [flip_some, king_flip]; exact hkb)
  | none =>
    simp only [Option.map_none]
    unfold kingSq? at hk ⊢
    rw [List.find?_eq_none] at hk ⊢
    intro s hs
    have := hk (flipSq V.N s)
      (V.mem_squares_of_onBoard (by rw [onBoard_flip]; exact V.mem_squares hs))
    simp only [decide_eq_true_eq] at this ⊢
    rw [flip_some', king_flip]; exact this

theorem inCheck_flip {bd : Board} {c : Color} (h : V.OneKing bd c) :
    V.inCheck (bd.flip V.N) c.opp = V.inCheck bd c := by
  unfold inCheck
  rw [kingSq?_flip V h]
  cases V.kingSq? bd c with
  | none => rfl
  | some k => exact V.attacked_flip bd k c.opp

end Variant

/-- The move turned over. -/
def Move.flip (N : Int) : Move → Move
  | .step f t => .step (flipSq N f) (flipSq N t)
  | .push f t => .push (flipSq N f) (flipSq N t)
  | .pawnCapture f t => .pawnCapture (flipSq N f) (flipSq N t)
  | .promote f t k => .promote (flipSq N f) (flipSq N t) k
  | .enPassant f t c => .enPassant (flipSq N f) (flipSq N t) (flipSq N c)
  | .castle f t rf rt => .castle (flipSq N f) (flipSq N t) (flipSq N rf) (flipSq N rt)

@[simp] theorem Move.flip_flip (N : Int) (m : Move) : (m.flip N).flip N = m := by
  cases m <;> simp [Move.flip]

theorem Move.flip_inj {N : Int} {m m' : Move} : m.flip N = m'.flip N ↔ m = m' := by
  constructor
  · intro h; rw [← Move.flip_flip N m, h, Move.flip_flip]
  · rintro rfl; rfl

theorem Move.flip_eq {N : Int} {m m' : Move} : m.flip N = m' ↔ m = m'.flip N := by
  rw [← Move.flip_inj (N := N), Move.flip_flip]

namespace Variant

variable (V : Variant)

theorem mem_officerMoves_flip {bd : Board} {s : Sq} {pc : Piece} {m : Move} :
    m.flip V.N ∈ V.officerMoves (bd.flip V.N) (flipSq V.N s) pc.flip ↔
      m ∈ V.officerMoves bd s pc := by
  rw [V.mem_officerMoves_iff, V.mem_officerMoves_iff]
  simp only [Piece.flip_kind, Piece.flip_color]
  constructor
  · rintro ⟨a, b, cap, hatom, w, hw, t, ht, hcol, hm⟩
    have hw' := mem_d4Orbit_refl hw
    have hwk := V.walk_flip bd (w.1, -w.2) cap s
    simp only [Int.neg_neg] at hwk
    rw [hwk] at ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    refine ⟨a, b, cap, hatom, _, hw', t0, ht0, fun q hq => ?_, ?_⟩
    · have := hcol q.flip (by rw [flip_some, Piece.flip_flip]; exact hq)
      rw [Piece.flip_color] at this
      exact fun e => this (by rw [e])
    · rw [Move.flip_eq] at hm; rw [hm]; simp [Move.flip]
  · rintro ⟨a, b, cap, hatom, w, hw, t, ht, hcol, rfl⟩
    refine ⟨a, b, cap, hatom, _, mem_d4Orbit_refl hw, flipSq V.N t, ?_, fun q hq => ?_, rfl⟩
    · rw [V.walk_flip bd w cap s]; exact List.mem_map_of_mem ht
    · rw [flip_some] at hq
      have := hcol _ hq
      rw [Piece.flip_color] at this
      exact fun e => this (by rw [e, Color.opp_opp])


end Variant

/-- Castling rights with the colours swapped. -/
def Castling.flip (cr : Castling) : Castling := ⟨cr.bl, cr.br, cr.wl, cr.wr⟩

theorem Castling.get_flip (cr : Castling) (c : Color) (r : Bool) :
    cr.flip.get c.opp r = cr.get c r := by
  cases c <;> cases r <;> rfl

/-- An en-passant trail turned over. -/
def EpTrail.flip (N : Int) (e : EpTrail) : EpTrail :=
  { file := e.file, ranks := e.ranks.map fun r => N - 1 - r, cap := flipSq N e.cap }

/-- The position turned over: the board upside down with the colours swapped, the other side
    to move, castling rights and the en-passant trail to match. -/
def Position.flip (N : Int) (p : Position) : Position :=
  { board := p.board.flip N, turn := p.turn.opp, castling := p.castling.flip,
    ep := p.ep.map (EpTrail.flip N), halfmove := p.halfmove }

theorem mem_ranks_flip {N y : Int} {l : List Int} :
    N - 1 - y ∈ l.map (fun r => N - 1 - r) ↔ y ∈ l := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = y := by omega
    rw [← this]; exact ha
  · intro h; exact ⟨y, h, rfl⟩

theorem pawnDir_opp (c : Color) : pawnDir c.opp = - pawnDir c := by cases c <;> rfl

namespace Variant

variable (V : Variant)

theorem startRank_flip (c : Color) (y : Int) :
    (V.N - 1 - y = V.startRank c.opp) ↔ (y = V.startRank c) := by
  cases c <;> simp only [startRank, Color.opp] <;> omega

theorem promoRank_flip (c : Color) (y : Int) :
    (V.N - 1 - y = V.promoRank c.opp) ↔ (y = V.promoRank c) := by
  cases c <;> simp only [promoRank, Color.opp] <;> omega

theorem homeRank_flip (c : Color) : V.homeRank c.opp = V.N - 1 - V.homeRank c := by
  cases c <;> simp only [homeRank, Color.opp] <;> omega

@[simp] theorem Position.flip_board (N : Int) (p : Position) : (p.flip N).board = p.board.flip N :=
  rfl
@[simp] theorem Position.flip_turn (N : Int) (p : Position) : (p.flip N).turn = p.turn.opp := rfl
@[simp] theorem Position.flip_ep (N : Int) (p : Position) :
    (p.flip N).ep = p.ep.map (EpTrail.flip N) := rfl
@[simp] theorem Position.flip_castling (N : Int) (p : Position) :
    (p.flip N).castling = p.castling.flip := rfl

theorem walk_flip' (bd : Board) (dx dy : Int) (n : Nat) (cur : Sq) :
    V.walk (bd.flip V.N) (dx, -dy) (flipSq V.N cur) n =
      (V.walk bd (dx, dy) cur n).map (flipSq V.N) :=
  V.walk_flip bd (dx, dy) n cur

theorem pawnMoves_flip (p : Position) (s : Sq) (c : Color) :
    V.pawnMoves (p.flip V.N) (flipSq V.N s) c.opp = (V.pawnMoves p s c).map (Move.flip V.N) := by
  have hmax : (if (flipSq V.N s).2 = V.startRank c.opp then pawnInitialPush V.N else 1) =
      (if s.2 = V.startRank c then pawnInitialPush V.N else 1) := by
    simp only [flipSq, V.startRank_flip]
  unfold pawnMoves
  simp only [List.map_append]
  congr 1
  · rw [hmax, pawnDir_opp, Position.flip_board, walk_flip', List.filter_map, List.flatMap_map,
      List.map_flatMap]
    have hq : ((fun t => decide (p.board.flip V.N t = none)) ∘ flipSq V.N) =
        fun t => decide (p.board t = none) := by
      funext t; simp only [Function.comp, flip_none]
    rw [hq]
    congr 1
    funext t
    by_cases h : t.2 = V.promoRank c
    · rw [ite_eq_left h, ite_eq_left (by simp only [flipSq]; exact (V.promoRank_flip c t.2).mpr h),
        List.map_map]
      rfl
    · rw [ite_eq_right h,
        ite_eq_right (fun e => h (by simp only [flipSq] at e; exact (V.promoRank_flip c t.2).mp e))]
      rfl
  · rw [List.map_flatMap]
    congr 1
    funext dx
    have h2 : (flipSq V.N s).2 + pawnDir c.opp = V.N - 1 - (s.2 + pawnDir c) := by
      rw [pawnDir_opp]; simp only [flipSq]; omega
    have ht : ((flipSq V.N s).1 + dx, (flipSq V.N s).2 + pawnDir c.opp) =
        flipSq V.N (s.1 + dx, s.2 + pawnDir c) := by
      rw [h2]; rfl
    simp only [ht, onBoard_flip]
    simp only [h2, V.promoRank_flip]
    by_cases hon : V.onBoard (s.1 + dx, s.2 + pawnDir c) = true
    · simp only [hon, ite_true]
      rw [Position.flip_board, Board.flip_apply, flipSq_flipSq]
      cases hb : p.board (s.1 + dx, s.2 + pawnDir c) with
      | some q =>
        simp only [Option.map_some, Piece.flip_color, Color.opp_inj]
        by_cases hq : q.color = c
        · simp [hq]
        · by_cases hpr : s.2 + pawnDir c = V.promoRank c
          · simp [hq, hpr, List.map_map, Move.flip]
          · simp [hq, hpr, Move.flip]
      | none =>
        simp only [Option.map_none]
        rw [Position.flip_ep]
        cases he : p.ep with
        | none => rfl
        | some e =>
          dsimp only [Option.map_some]
          have hc : (e.flip V.N).file = (flipSq V.N s).1 + dx ↔ e.file = s.1 + dx := Iff.rfl
          have hr : V.N - 1 - (s.2 + pawnDir c) ∈ (e.flip V.N).ranks ↔ s.2 + pawnDir c ∈ e.ranks :=
            mem_ranks_flip
          have hcap : p.board.flip V.N (e.flip V.N).cap = some ⟨c.opp.opp, .P⟩ ↔
              p.board e.cap = some ⟨c.opp, .P⟩ := by
            simp only [EpTrail.flip]; rw [flip_some]; simp [Piece.flip, Color.opp_opp]
          by_cases hcond :
              e.file = s.1 + dx ∧ s.2 + pawnDir c ∈ e.ranks ∧ p.board e.cap = some ⟨c.opp, .P⟩
          · rw [ite_eq_left hcond,
              ite_eq_left ⟨hc.mpr hcond.1, hr.mpr hcond.2.1, hcap.mpr hcond.2.2⟩]
            rfl
          · rw [ite_eq_right hcond,
              ite_eq_right (fun h => hcond ⟨hc.mp h.1, hr.mp h.2.1, hcap.mp h.2.2⟩)]
            rfl
    · simp [hon]




theorem tryCastle_flip (p : Position) (s : Sq) (r : Bool) :
    V.tryCastle (p.flip V.N) (flipSq V.N s) r = (V.tryCastle p s r).map (Move.flip V.N) := by
  have hsq : ∀ f : Int, (f, V.homeRank p.turn.opp) = flipSq V.N (f, V.homeRank p.turn) := by
    intro f; rw [homeRank_flip]; rfl
  have hR : (⟨p.turn.opp, .R⟩ : Piece).flip = ⟨p.turn, .R⟩ := by simp [Piece.flip, Color.opp_opp]
  unfold tryCastle
  simp only [Position.flip_turn, Position.flip_board, Position.flip_castling, hsq,
    Castling.get_flip, flip_none, flip_some, hR, attacked_flip]
  cases (if r then V.rightRookFile else V.leftRookFile) with
  | none => rfl
  | some rf =>
    simp only [apply_ite (List.map (Move.flip V.N)), List.map_cons, List.map_nil]
    rfl

theorem castleMoves_flip (p : Position) (s : Sq) :
    V.castleMoves (p.flip V.N) (flipSq V.N s) = (V.castleMoves p s).map (Move.flip V.N) := by
  unfold castleMoves
  have hc : ((flipSq V.N s).2 = V.homeRank (p.flip V.N).turn ∧ V.kingFile = some (flipSq V.N s).1) ↔
      (s.2 = V.homeRank p.turn ∧ V.kingFile = some s.1) := by
    simp only [Position.flip_turn, homeRank_flip, flipSq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  by_cases h : s.2 = V.homeRank p.turn ∧ V.kingFile = some s.1
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h), List.map_append, tryCastle_flip, tryCastle_flip]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hc.mp e))]; rfl

theorem mem_map_flip {N : Int} {m : Move} {l : List Move} :
    m.flip N ∈ l.map (Move.flip N) ↔ m ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨m0, hm0, h⟩; rw [Move.flip_inj] at h; rw [← h]; exact hm0
  · intro h; exact ⟨m, h, rfl⟩

theorem mem_pieceMoves_flip (p : Position) (s : Sq) (m : Move) :
    m.flip V.N ∈ V.pieceMoves (p.flip V.N) (flipSq V.N s) ↔ m ∈ V.pieceMoves p s := by
  unfold pieceMoves
  rw [Position.flip_board, Board.flip_apply, flipSq_flipSq, Position.flip_turn]
  cases hb : p.board s with
  | none => simp
  | some pc =>
    simp only [Option.map_some]
    rw [Piece.flip_color, Piece.flip_kind]
    by_cases hc : pc.color = p.turn
    · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]
      cases hk : pc.kind with
      | P => rw [pawnMoves_flip, mem_map_flip]
      | K =>
        rw [List.mem_append, List.mem_append, mem_officerMoves_flip, castleMoves_flip,
          mem_map_flip]
      | _ => exact V.mem_officerMoves_flip
    · rw [ite_eq_right hc, ite_eq_right (fun e => hc (Color.opp_inj.mp e))]; simp


theorem mem_pseudoMoves_flip (p : Position) (m : Move) :
    m.flip V.N ∈ V.pseudoMoves (p.flip V.N) ↔ m ∈ V.pseudoMoves p := by
  rw [V.mem_pseudoMoves_iff, V.mem_pseudoMoves_iff]
  constructor
  · rintro ⟨s', hs', hm⟩
    refine ⟨flipSq V.N s', by rw [onBoard_flip]; exact hs', ?_⟩
    rw [← mem_pieceMoves_flip, flipSq_flipSq]; exact hm
  · rintro ⟨s, hs, hm⟩
    exact ⟨flipSq V.N s, by rw [onBoard_flip]; exact hs, (V.mem_pieceMoves_flip p s m).mpr hm⟩

/-! ## Playing a move turned over -/

theorem isKindAt_flip (bd : Board) (s : Sq) (k : Kind) :
    isKindAt (bd.flip V.N) (flipSq V.N s) k = isKindAt bd s k := by
  unfold isKindAt
  rw [Board.flip_apply, flipSq_flipSq]
  cases bd s <;> rfl

theorem flipSq_eq_bottom {N x : Int} {f : Sq} : flipSq N f = (x, 0) ↔ f = (x, N - 1) := by
  obtain ⟨a, b⟩ := f
  simp only [flipSq, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem flipSq_eq_top {N x : Int} {f : Sq} : flipSq N f = (x, N - 1) ↔ f = (x, 0) := by
  obtain ⟨a, b⟩ := f
  simp only [flipSq, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem updateCastling_flip (cr : Castling) (c : Color) (km : Bool) (f t : Sq) :
    V.updateCastling cr.flip c.opp km (flipSq V.N f) (flipSq V.N t) =
      (V.updateCastling cr c km f t).flip := by
  unfold updateCastling
  cases c <;> cases km <;> cases V.leftRookFile <;> cases V.rightRookFile <;>
    simp [Castling.flip, Color.opp, flipSq_eq_bottom, flipSq_eq_top]

theorem finish_flip (p : Position) (bd : Board) (f t : Sq) (cap : Bool) (ep : Option EpTrail) :
    V.finish (p.flip V.N) (bd.flip V.N) (flipSq V.N f) (flipSq V.N t) cap
        (ep.map (EpTrail.flip V.N)) = (V.finish p bd f t cap ep).flip V.N := by
  unfold finish Position.flip
  simp only [isKindAt_flip, updateCastling_flip]

theorem epTrailOf_flip (f t : Sq) :
    epTrailOf (flipSq V.N f) (flipSq V.N t) = (epTrailOf f t).map (EpTrail.flip V.N) := by
  unfold epTrailOf
  have hd : (flipSq V.N t).2 - (flipSq V.N f).2 = -(t.2 - f.2) := by simp only [flipSq]; omega
  simp only [hd, Int.natAbs_neg]
  by_cases h2 : 2 ≤ (t.2 - f.2).natAbs
  · rw [ite_eq_left h2, ite_eq_left h2]
    simp only [Option.map_some, EpTrail.flip, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, flipSq]
    by_cases hpos : 0 < t.2 - f.2
    · rw [ite_eq_right (show ¬ (0 < -(t.2 - f.2)) by omega), ite_eq_left hpos]; omega
    · rw [ite_eq_left (show 0 < -(t.2 - f.2) by omega), ite_eq_right hpos]; omega
  · rw [ite_eq_right h2, ite_eq_right h2]; rfl

theorem play_flip (p : Position) (m : Move) :
    V.play (p.flip V.N) (m.flip V.N) = (V.play p m).flip V.N := by
  have hget : ∀ s, (p.flip V.N).board (flipSq V.N s) = (p.board s).map Piece.flip := by
    intro s; rw [Position.flip_board, Board.flip_apply, flipSq_flipSq]
  have hsome : ∀ s, ((p.flip V.N).board (flipSq V.N s)).isSome = (p.board s).isSome := by
    intro s; rw [hget]; cases p.board s <;> rfl
  have hmv : ∀ f t, (((p.flip V.N).board.set (flipSq V.N f) none).set (flipSq V.N t)
      ((p.flip V.N).board (flipSq V.N f))) = ((p.board.set f none).set t (p.board f)).flip V.N := by
    intro f t; rw [Board.flip_set, Board.flip_set, hget]; rfl
  cases m with
  | step f t =>
    simp only [Move.flip, play]
    rw [hmv, hsome]
    exact V.finish_flip p _ f t _ none
  | push f t =>
    simp only [Move.flip, play]
    rw [hmv, epTrailOf_flip]
    exact V.finish_flip p _ f t _ _
  | pawnCapture f t =>
    simp only [Move.flip, play]
    rw [hmv, hsome]
    exact V.finish_flip p _ f t _ none
  | promote f t k =>
    simp only [Move.flip, play]
    have hb : (((p.flip V.N).board.set (flipSq V.N f) none).set (flipSq V.N t)
        (some ⟨(p.flip V.N).turn, k⟩)) =
        ((p.board.set f none).set t (some ⟨p.turn, k⟩)).flip V.N := by
      rw [Board.flip_set, Board.flip_set]; rfl
    rw [hb, hsome]
    exact V.finish_flip p _ f t _ none
  | enPassant f t c =>
    simp only [Move.flip, play]
    have hb : ((((p.flip V.N).board.set (flipSq V.N f) none).set (flipSq V.N c) none).set
        (flipSq V.N t) ((p.flip V.N).board (flipSq V.N f))) =
        (((p.board.set f none).set c none).set t (p.board f)).flip V.N := by
      rw [Board.flip_set, Board.flip_set, Board.flip_set, hget]; rfl
    rw [hb]
    exact V.finish_flip p _ f t _ none
  | castle f t rf rt =>
    simp only [Move.flip, play]
    have hb : (((((p.flip V.N).board.set (flipSq V.N f) none).set (flipSq V.N rf) none).set
        (flipSq V.N t) ((p.flip V.N).board (flipSq V.N f))).set (flipSq V.N rt)
        ((p.flip V.N).board (flipSq V.N rf))) =
        ((((p.board.set f none).set rf none).set t (p.board f)).set rt (p.board rf)).flip V.N := by
      rw [Board.flip_set, Board.flip_set, Board.flip_set, Board.flip_set, hget, hget]; rfl
    rw [hb]
    exact V.finish_flip p _ f t _ none


/-! ## One king a side, and the legal moves -/

theorem oneKing_set {bd : Board} {c : Color} {s : Sq} {x : Option Piece} (h : V.OneKing bd c)
    (hx : x ≠ some ⟨c, .K⟩) : V.OneKing (bd.set s x) c := by
  intro u v hu hv hbu hbv
  simp only [Board.set] at hbu hbv
  by_cases hus : u = s
  · rw [ite_eq_left hus] at hbu; exact absurd hbu hx
  · by_cases hvs : v = s
    · rw [ite_eq_left hvs] at hbv; exact absurd hbv hx
    · rw [ite_eq_right hus] at hbu; rw [ite_eq_right hvs] at hbv
      exact h u v hu hv hbu hbv

theorem set_sub {bd : Board} {c : Color} {s : Sq} {x : Option Piece} (hx : x ≠ some ⟨c, .K⟩) :
    ∀ u, (bd.set s x) u = some ⟨c, .K⟩ → bd u = some ⟨c, .K⟩ := by
  intro u hu
  simp only [Board.set] at hu
  by_cases hus : u = s
  · rw [ite_eq_left hus] at hu; exact absurd hu hx
  · rw [ite_eq_right hus] at hu; exact hu

/-- A piece moved from `f` (now empty) to `t` makes no second king. -/
theorem oneKing_move {bd bd' : Board} {c : Color} {f t : Sq} (hf : V.onBoard f = true)
    (h : V.OneKing bd c) (hsub : ∀ u, bd' u = some ⟨c, .K⟩ → bd u = some ⟨c, .K⟩)
    (hf' : bd' f = none) : V.OneKing (bd'.set t (bd f)) c := by
  intro u v hu hv hbu hbv
  simp only [Board.set] at hbu hbv
  by_cases hut : u = t
  · by_cases hvt : v = t
    · rw [hut, hvt]
    · rw [ite_eq_left hut] at hbu; rw [ite_eq_right hvt] at hbv
      have := h f v hf hv hbu (hsub v hbv)
      rw [← this, hf'] at hbv; cases hbv
  · by_cases hvt : v = t
    · rw [ite_eq_right hut] at hbu; rw [ite_eq_left hvt] at hbv
      have := h f u hf hu hbv (hsub u hbu)
      rw [← this, hf'] at hbu; cases hbu
    · rw [ite_eq_right hut] at hbu; rw [ite_eq_right hvt] at hbv
      exact h u v hu hv (hsub u hbu) (hsub v hbv)

theorem promotionKinds_ne_K {k : Kind} (h : k ∈ V.promotionKinds) : k ≠ .K := by
  simp only [promotionKinds] at h
  have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
  simp only [decide_eq_true_eq] at this
  exact this.1

theorem promote_mem_pawnMoves {p : Position} {s : Sq} {c : Color} {f t : Sq} {k : Kind}
    (h : Move.promote f t k ∈ V.pawnMoves p s c) : k ∈ V.promotionKinds := by
  simp only [pawnMoves, List.mem_append, List.mem_flatMap, List.mem_filter] at h
  rcases h with ⟨u, _, hm⟩ | ⟨dx, _, hm⟩
  · split at hm
    · obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
      cases he; exact hk'
    · cases List.mem_singleton.mp hm
  · split at hm
    · split at hm
      · split at hm
        · cases hm
        · split at hm
          · obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
            cases he; exact hk'
          · cases List.mem_singleton.mp hm
      · split at hm
        · split at hm
          · cases List.mem_singleton.mp hm
          · cases hm
        · cases hm
    · cases hm

/-- No pseudo-legal move makes a second king of either colour. -/
theorem oneKing_play {p : Position} {m : Move} {c : Color} (hm : m ∈ V.pseudoMoves p)
    (h : V.OneKing p.board c) : V.OneKing (V.play p m).board c := by
  have hnone : (none : Option Piece) ≠ some ⟨c, .K⟩ := by simp
  have hstep : ∀ s t, V.onBoard s = true →
      V.OneKing ((p.board.set s none).set t (p.board s)) c :=
    fun s t hs => V.oneKing_move hs h (set_sub hnone) (by simp [Board.set])
  obtain ⟨s, pc, hs, hbs, hcol, hcase⟩ := V.mem_pseudoMoves hm
  rcases hcase with ⟨_, hpm⟩ | ⟨_, hom⟩ | ⟨_, hcm⟩
  · rcases V.mem_pawnMoves hpm with ⟨t, rfl, _⟩ | ⟨t, k, rfl, _⟩ | ⟨t, rfl, _⟩ | ⟨t, cap, rfl, _⟩
    · exact hstep s t hs
    · have hk := V.promotionKinds_ne_K (V.promote_mem_pawnMoves hpm)
      show V.OneKing ((p.board.set s none).set t (some ⟨p.turn, k⟩)) c
      exact V.oneKing_set (V.oneKing_set h hnone) (by simp [hk])
    · exact hstep s t hs
    · show V.OneKing (((p.board.set s none).set cap none).set t (p.board s)) c
      refine V.oneKing_move hs h (fun u hu => set_sub hnone u (set_sub hnone u hu)) ?_
      simp only [Board.set]; split <;> simp
  · obtain ⟨_, _, _, _, _, _, t, _, _, rfl⟩ := (V.mem_officerMoves_iff).mp hom
    exact hstep s t hs
  · obtain ⟨_, hct⟩ := V.mem_castleMoves hcm
    have hcast : ∀ r, m ∈ V.tryCastle p s r → V.OneKing (V.play p m).board c := by
      intro r hr
      obtain ⟨rf, kd, rd, rfl, hrook, -, -, -⟩ := V.mem_tryCastle hr
      show V.OneKing ((((p.board.set s none).set (rf, V.homeRank p.turn) none).set
        (kd, V.homeRank p.turn) (p.board s)).set (rd, V.homeRank p.turn)
        (p.board (rf, V.homeRank p.turn))) c
      rw [hrook]
      refine V.oneKing_set ?_ (by simp)
      refine V.oneKing_move hs h (fun u hu => set_sub hnone u (set_sub hnone u hu)) ?_
      simp only [Board.set]; split <;> simp
    rcases hct with hr | hr
    · exact hcast true hr
    · exact hcast false hr

/-- **The rules do not see the board turned over:** a move is legal exactly when the move
    turned over is legal in the position turned over (one king a side to move). -/
theorem mem_legalMoves_flip (p : Position) (m : Move) (hk : V.OneKing p.board p.turn) :
    m.flip V.N ∈ V.legalMoves (p.flip V.N) ↔ m ∈ V.legalMoves p := by
  unfold legalMoves
  rw [List.mem_filter, List.mem_filter, mem_pseudoMoves_flip, play_flip, Position.flip_board,
    Position.flip_turn]
  constructor
  · rintro ⟨hps, hc⟩
    rw [inCheck_flip V (V.oneKing_play hps hk)] at hc
    exact ⟨hps, hc⟩
  · rintro ⟨hps, hc⟩
    rw [inCheck_flip V (V.oneKing_play hps hk)]
    exact ⟨hps, hc⟩


theorem mem_legalMoves_flip' (p : Position) (m : Move) (hk : V.OneKing p.board p.turn) :
    m ∈ V.legalMoves (p.flip V.N) ↔ m.flip V.N ∈ V.legalMoves p := by
  rw [← mem_legalMoves_flip V p (m.flip V.N) hk, Move.flip_flip]

theorem legalMoves_flip_eq_nil (p : Position) (hk : V.OneKing p.board p.turn) :
    V.legalMoves (p.flip V.N) = [] ↔ V.legalMoves p = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h m hm
    exact h (m.flip V.N) ((V.mem_legalMoves_flip p m hk).mpr hm)
  · intro h m hm
    exact h (m.flip V.N) ((V.mem_legalMoves_flip' p m hk).mp hm)

theorem inCheck_flip_turn (p : Position) (hk : V.OneKing p.board p.turn) :
    V.inCheck (p.flip V.N).board (p.flip V.N).turn = V.inCheck p.board p.turn := by
  rw [Position.flip_board, Position.flip_turn, inCheck_flip V hk]

end Variant

theorem Castling.flip_flip (cr : Castling) : cr.flip.flip = cr := by cases cr; rfl

theorem EpTrail.flip_flip (N : Int) (e : EpTrail) : (e.flip N).flip N = e := by
  obtain ⟨f, r, c⟩ := e
  simp only [EpTrail.flip, List.map_map, flipSq_flipSq, EpTrail.mk.injEq, true_and, and_true]
  conv => rhs; rw [← List.map_id r]
  apply List.map_congr_left
  intro a _; simp only [Function.comp, id]; omega

theorem Position.flip_flip (N : Int) (p : Position) : (p.flip N).flip N = p := by
  obtain ⟨b, t, c, e, h⟩ := p
  simp only [Position.flip, Board.flip_flip, Color.opp_opp, Castling.flip_flip, Option.map_map]
  congr 1
  cases e with
  | none => rfl
  | some e => simp only [Option.map_some, Function.comp, EpTrail.flip_flip]

end LatticeChess.Rules

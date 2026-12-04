/-
  Lattice Chess N×N — The layers that the script reads off its own board
  ======================================================================
  Where `buildSide` paints a layer from what it has painted so far, the half records the
  answer: each route's cap (`capsOf`) and the bishops under each altar's exit (`bsOf`). On every
  half `build` lays out these come out the same whatever the QBF: a route's file is White's wall
  from its island to seven rows over it, the highest route's to 14 under the coup de grace's
  diagonal (`Lay.caps_eq`, where the scan up the file meets Black's pawns beside it), and each
  altar has a bishop under each of the first five squares of its exit (`Lay.bs_eq`). The band
  under the coup de grace is White's wall on each file between rows that depend only on the
  file's kind (`Lay.bandAt_turn`, `Lay.bandAt_clause`, `Lay.bandAt_plain`), and the islands' and
  crossings' patches stand where the layout puts them (`Lay.mem_islands`, `Lay.mem_strict`).
-/
import LatticeChess.StaticLay

namespace LatticeChess.Instance

open LatticeChess.Rules

theorem progr_pairwise (lo : Int) : ∀ R : Nat, (progr lo R).Pairwise (fun a b => b < a)
  | 0 => List.Pairwise.nil
  | R + 1 => by
    simp only [progr]
    refine List.Pairwise.cons (fun b hb => ?_) (progr_pairwise lo R)
    obtain ⟨m, hm, rfl⟩ := mem_progr.mp hb
    omega

/-- The region off its top rows: its islands and crossings on its background. -/
theorem Grid.cell_mid {G : Grid} {fx : List (Int × Int × Char)} {x y : Int} (h0 : 0 < y)
    (h2 : y < G.N - 2) :
    G.cell fx x y =
      (strictP.cellAny G.strict x y <|> islandP.cellAny G.islands x y).getD (G.base x y) := by
  unfold Grid.cell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ G.N - 2 ≤ y),
    orElse_none']

/-- How far up the file runs: `k` steps while White's pieces stand on both sides. -/
theorem scanUp_eq (g : Int → Int → Char) (a N : Int) : ∀ (k f : Nat) (t : Int),
    (∀ j : Nat, j < k → t + j ≤ N - 2 ∧ whitePiece (g (a - 1) (t + j)) = true ∧
      whitePiece (g (a + 1) (t + j)) = true) →
    ¬ (t + k ≤ N - 2 ∧ whitePiece (g (a - 1) (t + k)) = true ∧
      whitePiece (g (a + 1) (t + k)) = true) →
    k < f → scanUp g a N f t = t + k
  | 0, f + 1, t, _, hk, _ => by
    simp only [scanUp]
    rw [ite_eq_right (by simpa using hk)]
    omega
  | k + 1, f + 1, t, hj, hk, hf => by
    simp only [scanUp]
    rw [ite_eq_left (by have := hj 0 (by omega); simpa using this),
      scanUp_eq g a N k f (t + 1) (fun j hj' => by
        have := hj (j + 1) (by omega)
        rwa [show t + ((j + 1 : Nat) : Int) = t + 1 + (j : Int) by omega] at this)
        (by rwa [show t + ((k + 1 : Nat) : Int) = t + 1 + (k : Int) by omega] at hk) (by omega)]
    omega

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
theorem routes_pairwise : P.routes.Pairwise (fun a b => b.o < a.o) := by
  have h := progr_pairwise (P.bottom + 12) (L.R + 1)
  rw [← L.ord, List.pairwise_map] at h
  exact h

/-- The region's islands: the routes', the clause islands, the clocks' and the turns'. -/
theorem mem_islands {q : Int × Int} (hq : q ∈ (P.grid N).islands) :
    (∃ i, i ≤ L.R ∧ q = (L.rx i, L.rx i + (P.top - 21 * (i : Int)))) ∨
    (∃ fx ∈ P.file, ∃ i, i ≤ L.R ∧ q = (fx, fx + (P.top - 21 * (i : Int)))) ∨
    (∃ cl ∈ P.clocks, q = (cl.x, cl.x + P.ocdg)) ∨
    (∃ a ∈ P.turnFile, q = (a, a + P.ocdg)) := by
  simp only [Plan.grid, List.mem_append, List.mem_map] at hq
  rcases hq with ((⟨r, hr, rfl⟩ | hq) | ⟨cl, hcl, rfl⟩) | ⟨a, ha, rfl⟩
  · obtain ⟨i, hi, hx, ho⟩ := L.route r hr
    exact Or.inl ⟨i, hi, by rw [hx, ho]⟩
  · obtain ⟨fx, hfx, i, hi, rfl⟩ := L.cisl q hq
    exact Or.inr (Or.inl ⟨fx, hfx, i, hi, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cl, hcl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))

/-- The strict crossings: a clock's file with the diagonal of a route left of it. -/
theorem mem_strict {q : Int × Int} (hq : q ∈ (P.grid N).strict) :
    ∃ cl ∈ P.clocks, ∃ i, i ≤ L.R ∧ L.rx i < cl.x ∧
      q = (cl.x, cl.x + (P.top - 21 * (i : Int))) := by
  simp only [Plan.grid, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨cl, hcl, r, ⟨hr, hrx⟩, rfl⟩ := hq
  obtain ⟨i, hi, hx, ho⟩ := L.route r hr
  exact ⟨cl, hcl, i, hi, by omega, by rw [ho]⟩

/-- No island's patch reaches a square two away from each island. -/
theorem isl_none {x y : Int}
    (h1 : ∀ i, i ≤ L.R → 2 < (x - L.rx i).natAbs ∨
      2 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs)
    (h2 : ∀ fx ∈ P.file, ∀ i, i ≤ L.R → 2 < (x - fx).natAbs ∨
      2 < (y - (fx + (P.top - 21 * (i : Int)))).natAbs)
    (h3 : ∀ cl ∈ P.clocks, 2 < (x - cl.x).natAbs ∨ 2 < (y - (cl.x + P.ocdg)).natAbs)
    (h4 : ∀ a ∈ P.turnFile, 2 < (x - a).natAbs ∨ 2 < (y - (a + P.ocdg)).natAbs) :
    islandP.cellAny (P.grid N).islands x y = none := by
  refine Patch.cellAny_far fun q hq => ?_
  rw [islandP_r]
  rcases L.mem_islands hq with ⟨i, hi, rfl⟩ | ⟨fx, hfx, i, hi, rfl⟩ | ⟨cl, hcl, rfl⟩ |
    ⟨a, ha, rfl⟩
  · exact h1 i hi
  · exact h2 fx hfx i hi
  · exact h3 cl hcl
  · exact h4 a ha

include L in
/-- No strict crossing's patch reaches a square three columns from every clock's file. -/
theorem strict_none {x y : Int} (h : ∀ cl ∈ P.clocks, 3 < (x - cl.x).natAbs) :
    strictP.cellAny (P.grid N).strict x y = none := by
  refine Patch.cellAny_far fun q hq => ?_
  rw [strictP_r]
  obtain ⟨cl, hcl, i, -, -, rfl⟩ := L.mem_strict hq
  exact Or.inl (h cl hcl)

include L in
/-- The region's square in its rows under the top, away from its islands' and crossings'
    patches: its background. -/
theorem gcell_base {x y : Int} (hy : P.bottom + 1 ≤ y) (hy' : y < N - 2)
    (hs : strictP.cellAny (P.grid N).strict x y = none)
    (hi : islandP.cellAny (P.grid N).islands x y = none) :
    (P.grid N).cell (P.grid N).fixes x y = (P.grid N).base x y := by
  have := L.bot
  rw [Grid.cell_mid (by omega) (by show y < N - 2; omega), hs, hi]
  rfl

/-- The background between the first and last files, from the region's bottom up to the row
    under the top. -/
theorem base_bg {x y : Int} (hx : 1 ≤ x) (hx' : x + 8 ≤ N) (hy : P.bottom ≤ y)
    (hy' : y ≤ N - 2) :
    (P.grid N).base x y =
      bgRegion (P.bottom + 12) P.ocdg L.R ((x - 1) % 6) (y - x) := by
  refine Grid.base_eq L.shape hx ?_ hy hy'
  show x ≤ 6 * ((N + 2) / 6 - 1) + 1
  omega

end Lay

/-! ## The caps -/

/-- Each route's cap: seven rows over its island, the highest route's 14 rows under the coup de
    grace's diagonal. -/
def capRow (P : Plan) (r : Route) : Int :=
  if r.o = P.top then r.x + P.ocdg - 14 else r.x + r.o + 7

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
theorem upToStairs_eq {fx : List (Int × Int × Char)} {x y : Int} (hy : P.bottom + 1 ≤ y) :
    P.upToStairs (P.grid N) fx x y =
      if P.stairAt N x y then 'P' else (P.grid N).cell fx x y := by
  unfold Plan.upToStairs
  rw [L.chan x y (by omega), L.ctrl x y hy]
  rfl

/-- The caps of the routes with higher diagonals (left of route `i`) paint nothing beside its
    file. -/
theorem capLayer_side {acc : List (Route × Int)} {i : Nat} (hi : i ≤ L.R)
    (hacc : ∀ rc ∈ acc, rc.1 ∈ P.routes ∧ P.top - 21 * (i : Int) < rc.1.o) {x y : Int}
    (hx : x = L.rx i - 1 ∨ x = L.rx i + 1) : capLayer acc N x y = none := by
  unfold capLayer
  refine foldl_id fun rc hrc a => ?_
  obtain ⟨hr, ho⟩ := hacc rc hrc
  obtain ⟨j, hj, hjx, hjo⟩ := L.route rc.1 hr
  have hji : j < i := by omega
  have := L.sorted j i hji hi
  have hm := L.rx_mod hj
  have hm' := L.rx_mod hi
  dsimp only
  rw [Patch.cell_far (by rw [islandGate_r]; omega), ite_eq_right (by omega)]
  rfl

/-- Beside a route's file, from four over its island up: the region's background. -/
theorem scan_sq {acc : List (Route × Int)} {i : Nat} (hi : i ≤ L.R)
    (hacc : ∀ rc ∈ acc, rc.1 ∈ P.routes ∧ P.top - 21 * (i : Int) < rc.1.o) {x y : Int}
    (hx : x = L.rx i - 1 ∨ x = L.rx i + 1) (hy : L.rx i + (P.top - 21 * (i : Int)) + 4 ≤ y)
    (hy' : y ≤ L.rx i + P.ocdg - 12) :
    (capLayer acc N x y).getD (P.upToStairs (P.grid N) (P.grid N).fixes x y) =
      bgRegion (P.bottom + 12) P.ocdg L.R ((x - 1) % 6) (y - x) := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  have hm := L.rx_mod hi
  rw [L.capLayer_side hi hacc hx, Option.getD_none, L.upToStairs_eq (by omega),
    L.stairAt_false (fun j hj h1 h2 h3 => by
      rcases Nat.lt_trichotomy j i with h | rfl | h
      · have := L.sorted j i h hi; omega
      · omega
      · have := L.sorted i j h hj; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [L.gcell_base (by omega) (by omega)
    (L.strict_none fun cl hcl => by have := L.clock_route hcl hi; omega)
    (L.isl_none
      (fun j hj => by
        rcases Nat.lt_trichotomy j i with h | rfl | h
        · have := L.sorted j i h hi; omega
        · omega
        · have := L.sorted i j h hj; omega)
      (fun fx hfx j _ => by have := (L.file_mem hfx).2.1; omega)
      (fun cl hcl => by have := L.clock_route hcl hi; omega)
      (fun a ha => by have := (L.file_mem (L.turn_mem ha)).2.1; omega)),
    L.base_bg (by omega) (by omega) (by omega) (by omega)]

/-- Beside a file in a strip under the highest diagonal: White's wall up to the seam. -/
theorem bg_mid_P {lo ocdg o t u : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg)
    (ho : lo ≤ o) (ho' : o + 21 ≤ lo + 21 * R) (hom : (o - lo) % 21 = 0)
    (h : (u = 5 ∧ 1 ≤ t - o ∧ t - o ≤ 9) ∨ (u = 1 ∧ 1 ≤ t - o ∧ t - o ≤ 13)) :
    bgRegion lo ocdg R u t = 'P' := by
  have hv : (t - lo) % 21 = t - o := by omega
  have hu : u ≠ 0 := by omega
  unfold bgRegion
  rw [ite_eq_right hu, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), hv]
  unfold seamPat
  repeat' split
  all_goals first | rfl | omega

theorem bg_mid_p {lo ocdg o t : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg)
    (ho : lo ≤ o) (ho' : o + 21 ≤ lo + 21 * R) (hom : (o - lo) % 21 = 0) (h : t = o + 10) :
    bgRegion lo ocdg R 5 t = 'p' := by
  have hv : (t - lo) % 21 = t - o := by omega
  unfold bgRegion
  rw [ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), hv]
  unfold seamPat
  repeat' split
  all_goals first | rfl | omega

/-- …and over the highest diagonal, up to the coup de grace's seam. -/
theorem bg_top_P {lo ocdg t u : Int} {R : Nat} (_hocdg : lo + 21 * R + 52 ≤ ocdg)
    (h : lo + 21 * R < t) (h' : (u = 5 ∧ t ≤ ocdg - 12) ∨ (u = 1 ∧ t ≤ ocdg - 8)) :
    bgRegion lo ocdg R u t = 'P' := by
  unfold bgRegion seamPat; repeat' split
  all_goals first | rfl | omega

theorem bg_top_p {lo ocdg t : Int} {R : Nat} (hocdg : lo + 21 * R + 52 ≤ ocdg)
    (h : t = ocdg - 11) : bgRegion lo ocdg R 5 t = 'p' := by
  unfold bgRegion seamPat; repeat' split
  all_goals first | rfl | omega

/-- Where a route's cap scan stops: nine rows over its island, or for the highest route 12
    under the coup de grace's diagonal. -/
theorem scan_route {acc : List (Route × Int)} {i : Nat} (hi : i ≤ L.R)
    (hacc : ∀ rc ∈ acc, rc.1 ∈ P.routes ∧ P.top - 21 * (i : Int) < rc.1.o) :
    scanUp (fun x y => (capLayer acc N x y).getD (P.upToStairs (P.grid N) (P.grid N).fixes x y))
        (L.rx i) N (N.toNat + 1) (L.rx i + (P.top - 21 * (i : Int)) + 4) =
      if i = 0 then L.rx i + P.ocdg - 12 else L.rx i + (P.top - 21 * (i : Int)) + 9 := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hsh := L.shape.ocdg
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  have hm := L.rx_mod hi
  have e1 : (L.rx i - 1 - 1) % 6 = 5 := by omega
  have e2 : (L.rx i + 1 - 1) % 6 = 1 := by omega
  have sq := fun (j : Int) (x : Int) (hx : x = L.rx i - 1 ∨ x = L.rx i + 1) (h1 : 0 ≤ j)
      (h2 : L.rx i + (P.top - 21 * (i : Int)) + 4 + j ≤ L.rx i + P.ocdg - 12) =>
    L.scan_sq (x := x) (y := L.rx i + (P.top - 21 * (i : Int)) + 4 + j) hi hacc hx (by omega) h2
  have nw : whitePiece 'p' = false := by decide
  by_cases h0 : i = 0
  · rw [ite_eq_left h0]
    refine (scanUp_eq _ _ _ 36 _ _ (fun j hj => ?_) ?_ (by omega)).trans (by omega)
    · rw [sq j _ (Or.inl rfl) (by omega) (by omega), sq j _ (Or.inr rfl) (by omega) (by omega),
        e1, e2, bg_top_P hsh (by omega) (Or.inl ⟨rfl, by omega⟩),
        bg_top_P hsh (by omega) (Or.inr ⟨rfl, by omega⟩)]
      exact ⟨by omega, rfl, rfl⟩
    · rw [sq ((36 : Nat) : Int) _ (Or.inl rfl) (by omega) (by omega), e1,
        bg_top_p hsh (by omega), nw]
      rintro ⟨-, h, -⟩
      cases h
  · rw [ite_eq_right h0]
    have ho : P.bottom + 12 ≤ P.top - 21 * (i : Int) := by omega
    have ho' : P.top - 21 * (i : Int) + 21 ≤ P.bottom + 12 + 21 * (L.R : Int) := by omega
    have hom : (P.top - 21 * (i : Int) - (P.bottom + 12)) % 21 = 0 := by omega
    refine (scanUp_eq _ _ _ 5 _ _ (fun j hj => ?_) ?_ (by omega)).trans (by omega)
    · rw [sq j _ (Or.inl rfl) (by omega) (by omega), sq j _ (Or.inr rfl) (by omega) (by omega),
        e1, e2, bg_mid_P hsh ho ho' hom (Or.inl ⟨rfl, by omega, by omega⟩),
        bg_mid_P hsh ho ho' hom (Or.inr ⟨rfl, by omega, by omega⟩)]
      exact ⟨by omega, rfl, rfl⟩
    · rw [sq ((5 : Nat) : Int) _ (Or.inl rfl) (by omega) (by omega), e1,
        bg_mid_p hsh ho ho' hom (by omega), nw]
      rintro ⟨-, h, -⟩
      cases h

end Lay

/-- The caps as `capsOf` finds them, given each route's cap from those of the routes with
    higher diagonals. -/
theorem capsOf_eq {P : Plan} {N : Int} {pre : Int → Int → Char} (cap : Route → Int)
    (hp : P.routes.Pairwise (fun a b => b.o < a.o))
    (h : ∀ (acc : List (Route × Int)) (r : Route), r ∈ P.routes →
      (∀ rc ∈ acc, rc.1 ∈ P.routes ∧ r.o < rc.1.o) →
      (if N - 2 < scanUp (fun x y => (capLayer acc N x y).getD (pre x y)) r.x N (N.toNat + 1)
          (r.x + r.o + 4) then N - 1
       else scanUp (fun x y => (capLayer acc N x y).getD (pre x y)) r.x N (N.toNat + 1)
          (r.x + r.o + 4) - 2) = cap r) :
    capsOf P N pre = P.routes.map fun r => (r, cap r) := by
  unfold capsOf
  have key : ∀ (l : List Route) (acc : List (Route × Int)), (∀ r ∈ l, r ∈ P.routes) →
      l.Pairwise (fun a b => b.o < a.o) →
      (∀ rc ∈ acc, rc.1 ∈ P.routes ∧ ∀ r ∈ l, r.o < rc.1.o) →
      l.foldl (fun acc r =>
        let g (x y : Int) : Char := (capLayer acc N x y).getD (pre x y)
        let t := scanUp g r.x N (N.toNat + 1) (r.x + r.o + 4)
        acc ++ [(r, if N - 2 < t then N - 1 else t - 2)]) acc =
        acc ++ l.map fun r => (r, cap r) := by
    intro l
    induction l with
    | nil => intro acc _ _ _; simp
    | cons r l ih =>
      intro acc hl hpl hacc
      simp only [List.foldl_cons]
      have hr := hl r (List.mem_cons_self ..)
      rw [h acc r hr fun rc hrc => ⟨(hacc rc hrc).1, (hacc rc hrc).2 r (List.mem_cons_self ..)⟩]
      rw [ih (acc ++ [(r, cap r)]) (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
        (List.pairwise_cons.mp hpl).2 (fun rc hrc => by
          rcases List.mem_append.mp hrc with hrc | hrc
          · exact ⟨(hacc rc hrc).1, fun r' hr' => (hacc rc hrc).2 r' (List.mem_cons_of_mem _ hr')⟩
          · rw [List.mem_singleton] at hrc
            subst hrc
            exact ⟨hr, fun r' hr' => (List.pairwise_cons.mp hpl).1 r' hr'⟩)]
      simp
  simpa using key P.routes [] (fun r hr => hr) hp (by simp)

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
/-- **The caps**: each route's file is White's wall from its island up to its cap, seven rows
    over the island or, for the highest route, 14 under the coup de grace's diagonal. -/
theorem caps_eq : (mkHalf N P).caps = P.routes.map fun r => (r, capRow P r) := by
  show capsOf P N (P.upToStairs (P.grid N) (P.grid N).fixes) = _
  refine capsOf_eq _ L.routes_pairwise fun acc r hr hacc => ?_
  obtain ⟨i, hi, hx, ho⟩ := L.route r hr
  have hs := L.scan_route (acc := acc) hi (fun rc hrc => ⟨(hacc rc hrc).1, by
    rw [← ho]; exact (hacc rc hrc).2⟩)
  rw [hx, ho, hs]
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hrR := L.rx_mono hi (Nat.le_refl L.R)
  unfold capRow
  rw [hx, ho]
  by_cases h0 : i = 0
  · rw [show (if i = 0 then L.rx i + P.ocdg - 12 else L.rx i + (P.top - 21 * (i : Int)) + 9) =
        L.rx i + P.ocdg - 12 from ite_eq_left h0,
      ite_eq_right (show ¬ (N - 2 < L.rx i + P.ocdg - 12) by omega),
      ite_eq_left (show P.top - 21 * (i : Int) = P.top by omega)]
    omega
  · rw [show (if i = 0 then L.rx i + P.ocdg - 12 else L.rx i + (P.top - 21 * (i : Int)) + 9) =
        L.rx i + (P.top - 21 * (i : Int)) + 9 from ite_eq_right h0,
      ite_eq_right (show ¬ (N - 2 < L.rx i + (P.top - 21 * (i : Int)) + 9) by omega),
      ite_eq_right (show ¬ (P.top - 21 * (i : Int) = P.top) by omega)]
    omega

end Lay

/-! ## The altars' bishops -/

theorem zip_map_self {α β : Type} (f : α → β) : ∀ (l r : List α),
    (l ++ r).zip (l.map f) = l.map fun a => (a, f a)
  | [], r => by simp
  | a :: l, r => by simp [zip_map_self f l r]

theorem exits_mem {fx h x y : Int} :
    (x, y) ∈ Plan.exits fx h ↔ 1 ≤ fx - x ∧ fx - x ≤ 6 ∧ y - h = fx - x := by
  unfold Plan.exits
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(fx - x - 1).toNat, by omega, by omega, by omega⟩

/-- A file's altar paints only from eight columns left of the file to three right of it. -/
theorem altarLayer_away {P : Plan} {bs : List (List (Int × Int))} {x y : Int}
    (hbs : ∀ fb ∈ P.file.zip bs, ∀ q ∈ fb.2, fb.1 - 5 ≤ q.1 ∧ q.1 ≤ fb.1 - 1)
    (hx : ∀ fb ∈ P.file.zip bs, x < fb.1 - 8 ∨ fb.1 + 3 < x) : P.altarLayer bs x y = none := by
  unfold Plan.altarLayer
  refine foldl_id fun fb hfb acc => ?_
  have h1 := hx fb hfb
  have h2 := hbs fb hfb
  have hab : ∀ e ∈ (if P.k = 4 then altar4 else altar3).cells,
      -6 ≤ e.1 ∧ e.1 ≤ 3 ∧ -4 ≤ e.2.1 ∧ e.2.1 ≤ 4 := by
    split
    · exact altar4_box
    · exact altar3_box
  dsimp only
  rw [Patch.cell_box turnP_box (by omega), ite_eq_right (by omega),
    Patch.cell_box hab (by omega),
    ite_eq_right (by
      intro hc
      have := h2 _ (List.contains_iff_mem.mp hc)
      simp only at this; omega),
    ite_eq_right (by omega)]
  rfl

/-- The bishops as `bsOf` finds them, given each file's from the altars of the files before. -/
theorem bsOf_eq {P : Plan} {pre : Int → Int → Char} (bsf : Int → List (Int × Int))
    (hstep : ∀ (l₀ l : List Int) (fx : Int), P.file = l₀ ++ fx :: l →
      (Plan.exits fx (fx + P.dA)).filterMap (fun e =>
        if (if (Plan.exits fx (fx + P.dA)).contains (e.1, e.2 - 1) then '.'
            else (P.altarLayer (l₀.map bsf) e.1 (e.2 - 1)).getD (pre e.1 (e.2 - 1))) = 'P'
        then some (e.1, e.2 - 1) else none) = bsf fx) :
    bsOf P pre = P.file.map bsf := by
  unfold bsOf
  have key : ∀ (l l₀ : List Int), P.file = l₀ ++ l →
      l.foldl (fun acc fx =>
        let h := fx + P.dA
        let ex := Plan.exits fx h
        let g (x y : Int) : Char :=
          if ex.contains (x, y) then '.' else (P.altarLayer acc x y).getD (pre x y)
        acc ++ [ex.filterMap fun e => if g e.1 (e.2 - 1) = 'P' then some (e.1, e.2 - 1)
          else none]) (l₀.map bsf) = (l₀ ++ l).map bsf := by
    intro l
    induction l with
    | nil => intro l₀ _; simp
    | cons fx l ih =>
      intro l₀ hP
      simp only [List.foldl_cons]
      rw [hstep l₀ l fx hP, show l₀.map bsf ++ [bsf fx] = (l₀ ++ [fx]).map bsf by simp,
        ih (l₀ ++ [fx]) (by simp [hP])]
      simp
  simpa using key P.file [] rfl

/-- Under an altar's exit: bishops under its first five squares, not under the sixth. -/
theorem exits_filterMap (fx h : Int) (g : Int → Int → Char)
    (hg : ∀ t : Nat, t < 5 → g (fx - ((t : Int) + 1)) (h + ((t : Int) + 1) - 1) = 'P')
    (h6 : g (fx - (((5 : Nat) : Int) + 1)) (h + (((5 : Nat) : Int) + 1) - 1) ≠ 'P') :
    (Plan.exits fx h).filterMap (fun e => if g e.1 (e.2 - 1) = 'P' then some (e.1, e.2 - 1)
      else none) = alBs.map fun q => (fx + q.1, h + q.2) := by
  have e6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  unfold Plan.exits
  rw [e6]
  simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
    hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
    h6, ↓reduceIte, alBs, List.cons.injEq, Prod.mk.injEq, and_true]
  omega

theorem bandAt_nonfile {P : Plan} {G : Grid} {x y : Int} (h : isFile G.N x = false) :
    P.bandAt G x y = none := by
  unfold Plan.bandAt
  simp [h]

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

include L in
theorem file_pairwise : P.file.Pairwise (· < ·) := by
  rw [L.fileEq, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- Route `i`'s cap. -/
def capI (i : Nat) : Int :=
  if i = 0 then L.rx i + P.ocdg - 14 else L.rx i + (P.top - 21 * (i : Int)) + 7

/-- The caps paint nothing three away from each route's island, off the routes' files between
    the island and the cap. -/
theorem capLayer_none' {x y : Int}
    (h : ∀ i, i ≤ L.R → (3 < (x - L.rx i).natAbs ∨
      3 < (y - (L.rx i + (P.top - 21 * (i : Int)))).natAbs) ∧
      (x = L.rx i → y ≤ L.rx i + (P.top - 21 * (i : Int)) ∨ L.capI i < y)) :
    capLayer (P.routes.map fun r => (r, capRow P r)) N x y = none := by
  unfold capLayer
  refine foldl_id fun rc hrc acc => ?_
  rw [List.mem_map] at hrc
  obtain ⟨r, hr, rfl⟩ := hrc
  obtain ⟨i, hi, hx, ho⟩ := L.route r hr
  obtain ⟨h1, h2⟩ := h i hi
  have hcap : capRow P r = L.capI i := by
    unfold capRow capI
    have htop := L.top
    by_cases h0 : i = 0
    · rw [ite_eq_left (by omega), ite_eq_left h0, hx]
    · rw [ite_eq_right (by omega), ite_eq_right h0, hx, ho]
  dsimp only
  rw [Patch.cell_far (by rw [islandGate_r, hx, ho]; omega), hcap,
    ite_eq_right (by rw [hx, ho]; omega)]
  rfl

end Lay

/-! ## The band -/

theorem getD_none_orElse {α : Type} (d : α) : ((none : Option α) <|> none).getD d = d := rfl

theorem upToBand_def {P : Plan} {N : Int} {fx : List (Int × Int × Char)}
    {caps : List (Route × Int)} {x y : Int} :
    P.upToBand (P.grid N) fx caps x y =
      (P.bandAt (P.grid N) x y <|> capLayer caps N x y).getD (P.upToStairs (P.grid N) fx x y) :=
  rfl

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

/-- The seam under the coup de grace's diagonal beside an inner file: 13 rows under it. -/
theorem band_to {x : Int} (hf : x % 6 = 1) (hx : 7 ≤ x) (hx' : x + 14 ≤ N) :
    min ((P.grid N).seamRow (x - 1) 0 P.ocdg) ((P.grid N).seamRow (x + 1) 0 P.ocdg) =
      x + P.ocdg - 13 := by
  have hnf : (P.grid N).nf = (N + 2) / 6 := rfl
  rw [Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega),
    Grid.seamRow_eq (by simp) (by omega) (by omega) (by omega)]
  omega

theorem isFile_iff {x : Int} : isFile N x = true ↔ 1 ≤ x ∧ x < N - 2 ∧ x % 6 = 1 := by
  unfold isFile; simp only [decide_eq_true_eq]

theorem isFile_false {x : Int} (h : x % 6 ≠ 1) : isFile N x = false := by
  unfold isFile; simp only [decide_eq_false_iff_not]; omega

/-- The clocks' files are not clause files, turns' files or the files of a clock. -/
theorem noclock {x : Int} (h : ∀ cl ∈ P.clocks, cl.x ≠ x) :
    (!(P.clocks.any (·.x = x))) = true := by
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  exact h

include L in
/-- **A turn's file in the band**: White's wall from four over the highest diagonal up to two
    under its corner, and a bishop under the corner. -/
theorem bandAt_turn {a y : Int} (ha : a ∈ P.turnFile) :
    P.bandAt (P.grid N) a y =
      if a + P.top + 4 ≤ y ∧ y ≤ a + P.dA + 10 then some 'P'
      else if y = a + P.dA + 11 then some 'B' else none := by
  have hf := L.file_mem (L.turn_mem ha)
  have hN := L.Ntop; have hkx := L.kx; have hdA := L.dA; have hoc := L.ocdg
  have hc1 := L.c1route; have hR := L.rx_mod (Nat.le_refl L.R)
  have htop := L.top; have hb := L.bot
  have hnf : ¬ (a ∈ P.file) := by
    intro h; have := L.file_mem h; omega
  unfold Plan.bandAt
  rw [ite_eq_left ⟨isFile_iff.mpr ⟨by omega, by show a < N - 2; omega, by omega⟩,
    noclock fun cl hcl h => by have := L.c1clock cl hcl; omega⟩]
  have e1 : P.file.contains a = false := by
    cases h : P.file.contains a
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnf
  have e2 : P.turnFile.contains a = true := List.contains_iff_mem.mpr ha
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  show (if a + P.top + 4 ≤ y ∧ y ≤ min (a + 6 + P.dA + 6) N - 2 then some 'P'
    else if y = a + 6 + P.dA + 6 - 1 ∧ a + 6 + P.dA + 6 - 1 ≤ N - 2 then some 'B' else none) = _
  rw [show min (a + 6 + P.dA + 6) N = a + P.dA + 12 by omega]
  by_cases h1 : a + P.top + 4 ≤ y ∧ y ≤ a + P.dA + 10
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : y = a + P.dA + 11
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]

include L in
/-- **A clause's file in the band**: White's wall from over its altar up to 15 under the coup
    de grace's diagonal, where it ends on a bishop. -/
theorem bandAt_clause {fx y : Int} (hfx : fx ∈ P.file) :
    P.bandAt (P.grid N) fx y =
      if fx + P.dA + 1 ≤ y ∧ y ≤ fx + P.ocdg - 15 then some 'P'
      else if y = fx + P.ocdg - 14 then some 'B' else none := by
  have hf := L.file_mem hfx
  have hN := L.Ntop; have hkx := L.kx; have hdA := L.dA; have hoc := L.ocdg
  have hc1 := L.c1route; have hR := L.rx_mod (Nat.le_refl L.R)
  have htop := L.top; have hb := L.bot
  have hnt : ¬ (fx ∈ P.turnFile) := by
    intro h; have := L.file_mem (L.turn_mem h); omega
  unfold Plan.bandAt
  rw [ite_eq_left ⟨isFile_iff.mpr ⟨by omega, by show fx < N - 2; omega, hf.1⟩,
    noclock fun cl hcl h => by have := L.c1clock cl hcl; omega⟩]
  have e1 : P.file.contains fx = true := List.contains_iff_mem.mpr hfx
  have e2 : P.turnFile.contains fx = false := by
    cases h : P.turnFile.contains fx
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnt
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rw [band_to hf.1 (by omega) (by omega)]
  show (if fx + P.dA + 1 ≤ y ∧ y ≤ min (fx + P.ocdg - 13) N - 2 then some 'P'
    else if y = fx + P.ocdg - 13 - 1 ∧ fx + P.ocdg - 13 - 1 ≤ N - 2 then some 'B' else none) = _
  rw [show min (fx + P.ocdg - 13) N = fx + P.ocdg - 13 by omega]
  by_cases h1 : fx + P.dA + 1 ≤ y ∧ y ≤ fx + P.ocdg - 15
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : y = fx + P.ocdg - 14
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]

/-- **Any other inner file in the band**, but a clock's: White's wall from four over the
    highest diagonal up to 15 under the coup de grace's, where it ends on a bishop if the board
    reaches it. -/
theorem bandAt_plain {x y : Int} (hf : x % 6 = 1) (hx : 7 ≤ x) (hx' : x + 14 ≤ N)
    (hnf : x ∉ P.file) (hnt : x ∉ P.turnFile) (hcl : ∀ cl ∈ P.clocks, cl.x ≠ x) :
    P.bandAt (P.grid N) x y =
      if x + P.top + 4 ≤ y ∧ y ≤ min (x + P.ocdg - 13) N - 2 then some 'P'
      else if y = x + P.ocdg - 14 ∧ x + P.ocdg - 14 ≤ N - 2 then some 'B' else none := by
  unfold Plan.bandAt
  rw [ite_eq_left ⟨isFile_iff.mpr ⟨by omega, by show x < N - 2; omega, hf⟩, noclock hcl⟩]
  have e1 : P.file.contains x = false := by
    cases h : P.file.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnf
  have e2 : P.turnFile.contains x = false := by
    cases h : P.turnFile.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnt
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rw [band_to hf (by omega) (by omega)]
  simp only [show x + P.ocdg - 13 - 1 = x + P.ocdg - 14 by omega]
  rfl

end Lay

namespace Lay

variable {P : Plan} {N : Int} (L : Lay P N)

/-- In the coup de grace's strip right of every route, off the files and the islands: White's
    wall, as the board stands before the altars. -/
theorem upToBand_strip {x y : Int} (hx : L.c1 - 6 ≤ x) (hxk : x ≤ P.kx + 2) (hu : x % 6 ≠ 1)
    (ht : P.top < y - x) (ht' : y - x ≤ P.ocdg - 15) (hy' : y < N - 2)
    (hi2 : ∀ fx ∈ P.file, ∀ i, i ≤ L.R → 2 < (x - fx).natAbs ∨
      2 < (y - (fx + (P.top - 21 * (i : Int)))).natAbs)
    (hi4 : ∀ a ∈ P.turnFile, 2 < (x - a).natAbs ∨ 2 < (y - (a + P.ocdg)).natAbs) :
    P.upToBand (P.grid N) (P.grid N).fixes (P.routes.map fun r => (r, capRow P r)) x y = 'P' := by
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route
  have hsh := L.shape.ocdg
  have hrR : ∀ i, i ≤ L.R → L.rx i ≤ L.rx L.R := fun i hi => L.rx_mono hi (Nat.le_refl _)
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  rw [upToBand_def]
  rw [bandAt_nonfile (isFile_false hu),
    L.capLayer_none' (fun i hi => by have := hrR i hi; constructor <;> omega),
    getD_none_orElse, L.upToStairs_eq (by omega),
    L.stairAt_false (fun j hj h1 h2 h3 => by have := hrR j hj; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [L.gcell_base (by omega) hy'
    (L.strict_none fun cl hcl => by have := L.c1clock cl hcl; omega)
    (L.isl_none (fun j hj => by have := hrR j hj; omega) hi2
      (fun cl hcl => by have := L.c1clock cl hcl; omega) hi4),
    L.base_bg (by omega) (by omega) (by omega) (by omega),
    bgRegion_solid hsh (by omega) (by omega), ite_eq_right (by omega)]

include L in
/-- **The altars' bishops**: under the first five squares of each altar's exit. -/
theorem bs_eq : (mkHalf N P).bs =
    P.file.map fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2) := by
  show bsOf P (P.upToBand (P.grid N) (P.grid N).fixes (mkHalf N P).caps) = _
  rw [L.caps_eq]
  refine bsOf_eq _ fun l₀ l fx hP => ?_
  have hb := L.bot; have htop := L.top; have hoc := L.ocdg; have hN := L.Ntop
  have hkx := L.kx; have hm1 := L.m1; have hc1 := L.c1route; have hdA := L.dA
  have hR7 := (L.rx_mod (Nat.le_refl L.R)).2
  have hfx : fx ∈ P.file := by rw [hP]; simp
  have hf := L.file_mem hfx
  have hl₀ : ∀ f' ∈ l₀, f' + 12 ≤ fx := fun f' hf' => by
    have hpw := L.file_pairwise
    rw [hP, List.pairwise_append] at hpw
    have hlt := hpw.2.2 f' hf' fx (List.mem_cons_self ..)
    have hf'm : f' ∈ P.file := by rw [hP]; exact List.mem_append_left _ hf'
    have := L.file_mem hf'm
    omega
  have hal : ∀ x y, fx - 6 ≤ x → x ≤ fx - 1 →
      P.altarLayer (l₀.map fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2)) x y =
        none := by
    intro x y h1 h2
    refine altarLayer_away (fun fb hfb q hq => ?_) (fun fb hfb => ?_)
    · rw [hP, zip_map_self, List.mem_map] at hfb
      obtain ⟨f', hf', rfl⟩ := hfb
      simp only [alBs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    · rw [hP, zip_map_self, List.mem_map] at hfb
      obtain ⟨f', hf', rfl⟩ := hfb
      have := hl₀ f' hf'
      simp only
      omega
  have hex : ∀ x y, y - (fx + P.dA) ≠ fx - x →
      (Plan.exits fx (fx + P.dA)).contains (x, y) = false := by
    intro x y h
    cases hc : (Plan.exits fx (fx + P.dA)).contains (x, y)
    · rfl
    · rw [List.contains_iff_mem, exits_mem] at hc; omega
  refine exits_filterMap fx (fx + P.dA) (fun x y =>
    if (Plan.exits fx (fx + P.dA)).contains (x, y) then '.'
    else (P.altarLayer (l₀.map fun fx => alBs.map fun q => (fx + q.1, fx + P.dA + q.2))
      x y).getD (P.upToBand (P.grid N) (P.grid N).fixes
        (P.routes.map fun r => (r, capRow P r)) x y)) (fun t ht => ?_) ?_
  · rw [hex _ _ (by omega), hal _ _ (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    refine L.upToBand_strip (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun f' hf' i hi => by have := L.file_mem hf'; omega)
      (fun a ha => by have := L.file_mem (L.turn_mem ha); omega)
  · rw [hex _ _ (by omega), hal _ _ (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    rw [upToBand_def]
    have ht : fx - (((5 : Nat) : Int) + 1) ∈ P.turnFile := by
      rw [L.turn, List.mem_map]; exact ⟨fx, hfx, by omega⟩
    rw [L.bandAt_turn ht, ite_eq_right (by omega), ite_eq_left (by omega)]
    show 'B' ≠ 'P'
    decide

end Lay

end LatticeChess.Instance

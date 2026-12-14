import Mathlib.Topology.MetricSpace.Contracting
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.DirectedMetric
section

/-!
# Nonexpansive projections on ordered metric spaces

A directed distance vanishes on ordered pairs and recovers the metric by symmetrization.
We extend calibrated edges backwards by contraction and lift the extension along a
comparison of projections. The final lemmas extend a diamond identity to paths.
-/

noncomputable section

namespace OAI.Analysis.DirectedMetric

open Function Set

/-- An asymmetric defect which vanishes on ordered pairs and symmetrizes to the metric. -/
structure OrderedDistance (X : Type*) [MetricSpace X] [SemilatticeInf X] where
  D : X → X → ℝ
  nonneg (x y) : 0 ≤ D x y
  zero_iff {x y} : D x y = 0 ↔ x ≤ y
  chain {x y z} : x ≤ y → y ≤ z → D z x = D z y + D y x
  triangle (x y z) : D x z ≤ D x y + D y z
  symm (x y) : dist x y = D x y + D y x

variable {X : Type*} [MetricSpace X] [SemilatticeInf X]

namespace OrderedDistance

variable (d : OrderedDistance X)

@[simp]
lemma self (x : X) : d.D x x = 0 :=
  d.zero_iff.mpr le_rfl

include d in
lemma isClosed_le : IsClosed {p : X × X | p.1 ≤ p.2} := by
  have h : LipschitzWith 2 (fun p : X × X => d.D p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    rw [d.symm] at h₁ h₂
    constructor
    · linarith [d.triangle p.1 q.1 p.2, d.triangle q.1 q.2 p.2,
        d.nonneg q.1 p.1, d.nonneg p.2 q.2]
    · linarith [d.triangle q.1 p.1 q.2, d.triangle p.1 p.2 q.2,
        d.nonneg p.1 q.1, d.nonneg q.2 p.2]
  simp only [← d.zero_iff]
  exact isClosed_eq h.continuous continuous_const

include d in
lemma closed_below (y : X) : IsClosed (Iic y) :=
  d.isClosed_le.preimage (continuous_id.prodMk (continuous_const (y := y)))

include d in
lemma closed_above (y : X) : IsClosed (Ici y) :=
  d.isClosed_le.preimage ((continuous_const (y := y)).prodMk continuous_id)

/-- Sum of defects for a pair. -/
def pairDefect (x y : X × X) := d.D x.1 y.1 + d.D x.2 y.2

lemma pairDefect_nonpos_iff (x y) : d.pairDefect x y ≤ 0 ↔ x ≤ y := by
  change d.D x.1 y.1 + d.D x.2 y.2 ≤ 0 ↔ _ ∧ _
  rw [← d.zero_iff, ← d.zero_iff]
  have := d.nonneg x.1 y.1
  have := d.nonneg x.2 y.2
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    linarith

lemma pairDefect_chain {x y z} (h : x ≤ y) (g : y ≤ z) :
    d.pairDefect z x = d.pairDefect z y + d.pairDefect y x := by
  unfold pairDefect
  rw [d.chain h.1 g.1, d.chain h.2 g.2]
  abel

lemma pairDefect_antisymm {x y z} (h : x ≤ y) (g : y ≤ z)
    (l : d.pairDefect z x ≤ d.pairDefect z y) : x = y := by
  apply le_antisymm h
  rw [← d.pairDefect_nonpos_iff]
  linarith [d.pairDefect_chain h g]

end OrderedDistance

/-- A directedly nonexpansive idempotent on pairs. -/
structure PairProjection (d : OrderedDistance X) where
  run : X × X → X × X
  idem (x) : run (run x) = run x
  nonexp (x y) : d.pairDefect (run x) (run y) ≤ d.pairDefect x y

variable {d : OrderedDistance X}

namespace PairProjection

variable (Q : PairProjection d)

lemma mono : Monotone Q.run := by
  intro x y h
  rw [← d.pairDefect_nonpos_iff] at *
  exact (Q.nonexp x y).trans h

lemma fixed_inf {x y} (hx : Q.run x = x) (hy : Q.run y = y) :
    Q.run (x ⊓ y) = x ⊓ y := by
  have h : Q.run (x ⊓ y) ≤ x ⊓ y :=
    le_inf ((Q.mono inf_le_left).trans_eq hx) ((Q.mono inf_le_right).trans_eq hy)
  apply d.pairDefect_antisymm h inf_le_left
  simpa only [hx] using Q.nonexp x (x ⊓ y)

/-- Projection preserves the defect from the upper endpoint of a fixed interval. -/
lemma between {x y z} (hx : Q.run x = x) (hz : Q.run z = z) (l : x ≤ y) (u : y ≤ z) :
    d.pairDefect z (Q.run y) = d.pairDefect z y := by
  have h := Q.nonexp z y
  have g := Q.nonexp y x
  rw [hz] at h
  rw [hx] at g
  linarith [d.pairDefect_chain l u, d.pairDefect_chain (hx ▸ Q.mono l) (hz ▸ Q.mono u)]

end PairProjection

/-- Find a fixed point on a closed invariant set by half-contraction. -/
lemma exists_fixed {A : Type*} [MetricSpace A] [CompleteSpace A] {s : Set A} (f : A → A)
    (hc : IsClosed s) (hne : s.Nonempty) (hm : MapsTo f s s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist x y / 2) :
    ∃ x ∈ s, f x = x := by
  obtain ⟨a,ha⟩ := hne
  have h : ContractingWith (1/2) (hm.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    push_cast
    rw [one_div, ← div_eq_inv_mul]
    exact hd x x.property y y.property
  obtain ⟨x,hx,hf,_⟩ := h.exists_fixedPoint' hc.isComplete hm ha (edist_ne_top _ _)
  exact ⟨x,hx,hf⟩

/-- Fixed edges of a projection with a closed set of calibrated pairs. -/
structure FixedEdges (Q : PairProjection d) where
  /-- Admissible fixed edges -/
  edge : X × X → Prop
  fixed {x} : edge x → Q.run x = x
  edge_inf {x y} : edge x → edge y → edge (x ⊓ y)
  edge_above {x y} : edge x → x ≤ y → Q.run y = y → edge y
  /-- Equality of defects in the two coordinates. -/
  balance {x y} : edge x → edge y → d.D x.1 y.1 = d.D x.2 y.2
  /-- Calibrated pairs -/
  cal : Set (X × X)
  closed : IsClosed cal
  calibrated {x} : edge x → x ∈ cal
  inj {x y} : x ∈ cal → y ∈ cal → x.2 = y.2 → x.1 = y.1
  swing {x y} : x ∈ cal → edge y →
    let s := Q.run (x.1,y.1)
    let t := Q.run (x.2,y.2)
    edge s ∧ edge t ∧ (s.1,t.1) ∈ cal ∧ (s.2,t.2) ∈ cal

namespace FixedEdges

variable {Q : PairProjection d} (G : FixedEdges Q)

lemma shrink {x y} {z : X}
    (hx : G.edge (Q.run (x,z))) (hy : G.edge (Q.run (y,z))) :
    dist (Q.run (x,z)).1 (Q.run (y,z)).1 ≤ dist x y / 2 := by
  have h := Q.nonexp (x,z) (y,z)
  have g := Q.nonexp (y,z) (x,z)
  simp only [OrderedDistance.pairDefect, d.self] at h g
  rw [d.symm, d.symm]
  linarith [G.balance hx hy, G.balance hy hx]

lemma partner {x y z : X} (hx : G.edge (Q.run (x,z))) (hy : G.edge (y,z))
    (h : (Q.run (x,z)).1 = x) : x = y := by
  have g := G.shrink hx (z := z) (y := y) ((G.fixed hy).symm ▸ hy)
  rw [G.fixed hy, h] at g
  exact dist_le_zero.mp (by linarith)

variable [CompleteSpace X]

/-- Extend a fixed edge backwards by coupled contraction. -/
theorem backward {q p} (e : G.edge (q,p)) :
    ∃ a, G.edge (a,q) := by
  -- Solve for a calibrated pair (a,b) with
  -- Q(a,q)=(a,c), Q(b,p)=(b,d)
  let f (x : X × X) := ((Q.run (x.1,q)).1,(Q.run (x.2,p)).1)
  obtain ⟨⟨a,b⟩,hab,hfix⟩ : ∃ x ∈ G.cal, f x = x := by
    apply exists_fixed _ G.closed ⟨_,G.calibrated e⟩ (fun x hx => (G.swing hx e).2.2.1)
    intro x hx y hy
    rw [Prod.dist_eq, Prod.dist_eq]
    apply max_le
    · apply (G.shrink (G.swing hx e).1 (G.swing hy e).1).trans
      exact div_le_div_of_nonneg_right (le_max_left ..) (by norm_num)
    · apply (G.shrink (G.swing hx e).2.1 (G.swing hy e).2.1).trans
      exact div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)
  change ((Q.run (a,q)).1,(Q.run (b,p)).1) = (a,b) at hfix
  -- Uniqueness forces b=q, d=p. Then calibration forces c=q.
  obtain ⟨ea,eb,_,hcd⟩ := G.swing hab e
  have := G.partner eb e (congrArg Prod.snd hfix)
  change b = q at this
  subst b
  have hfst := congrArg Prod.fst hfix
  have hsnd := congrArg Prod.snd (G.fixed e)
  have hc : (Q.run (a,q)).2 = q :=
    G.inj hcd (G.calibrated e) hsnd
  have : Q.run (a,q) = (a,q) := Prod.ext hfst hc
  exact ⟨a, this ▸ ea⟩

/-- Extend to the meet below a given edge. -/
theorem meet {q p} (e : G.edge (q,p)) :
    ∃ a ≤ q, G.edge (a,q ⊓ p) := by
  obtain ⟨a,ha⟩ := G.backward e
  exact ⟨a ⊓ q, inf_le_right, G.edge_inf ha e⟩

end FixedEdges

variable {Y : Type*} [MetricSpace Y] [SemilatticeInf Y]
variable {h : OrderedDistance Y}

/-- Compare two projections along a map preserving the defect on a lower interval. The
invariant closed subsets ensure that iteration preserves `keep`. -/
structure ProjectionComparison (P : PairProjection d) (Q : PairProjection h) where
  κ : X → Y
  nonexp (x y) : h.D (κ x) (κ y) ≤ d.D x y
  compare (x) : Prod.map κ κ (P.run x) ≤ Q.run (Prod.map κ κ x)
  top : X
  exact_below {x y} : x ≤ top → y ≤ top → h.D (κ x) (κ y) = d.D x y
  inf_below {x y} : x ≤ top → y ≤ top → κ (x ⊓ y) = κ x ⊓ κ y
  keep : X → Prop
  keep_inf {x y} : keep x → keep y → keep (x ⊓ y)
  stop {q m} : keep q → keep m → ∃ s : Set X,
    q ∈ s ∧ (∀ x ∈ s, keep x) ∧ IsClosed s ∧ MapsTo (fun x => (P.run (x,m)).1) s s

namespace ProjectionComparison

variable {P : PairProjection d} {Q : PairProjection h}
variable (B : ProjectionComparison P Q) (G : FixedEdges Q)

def pair (x : X × X) := Prod.map B.κ B.κ x

lemma mono : Monotone B.κ := by
  intro x y l
  exact h.zero_iff.mp (le_antisymm ((B.nonexp x y).trans_eq (d.zero_iff.mpr l)) (h.nonneg ..))

lemma continuous : Continuous B.κ := by
  suffices LipschitzWith 1 B.κ from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, h.symm, d.symm]
  exact add_le_add (B.nonexp ..) (B.nonexp ..)

lemma iso {x y} (hx : x ≤ B.top) (hy : y ≤ B.top) :
    dist (B.κ x) (B.κ y) = dist x y := by
  rw [h.symm, d.symm, B.exact_below hx hy, B.exact_below hy hx]

lemma pairDefect_exact {x y} (hx : x ≤ (B.top,B.top)) (hy : y ≤ (B.top,B.top)) :
    h.pairDefect (B.pair x) (B.pair y) = d.pairDefect x y :=
  congrArg₂ _ (B.exact_below hx.1 hy.1) (B.exact_below hx.2 hy.2)

/-- A fixed pair in the interval whose image is an admissible edge. -/
structure AdmissibleEdge (u : X × X) : Prop where
  le : u ≤ (B.top,B.top)
  first : B.keep u.1
  second : B.keep u.2
  fixed : P.run u = u
  high : G.edge (B.pair u)

variable {B G}

/-- Between a lower edge in the target and an admissible pair in the source, the projections
commute with restriction. -/
lemma commute {u l x} (hu : B.AdmissibleEdge G u) (hl : G.edge l)
    (xu : x ≤ u) (lx : l ≤ B.pair x) :
    B.pair (P.run x) = Q.run (B.pair x) := by
  have fx := G.fixed hu.high
  have kxu : B.pair x ≤ B.pair u := ⟨B.mono xu.1, B.mono xu.2⟩
  apply h.pairDefect_antisymm (z := B.pair u) (B.compare x) ((Q.mono kxu).trans_eq fx)
  change h.pairDefect (B.pair u) (B.pair (P.run x)) ≤ h.pairDefect (B.pair u) (Q.run (B.pair x))
  rw [Q.between (G.fixed hl) fx lx kxu, B.pairDefect_exact hu.le
    (((P.mono xu).trans_eq hu.fixed).trans hu.le), B.pairDefect_exact hu.le (xu.trans hu.le)]
  simpa only [hu.fixed] using P.nonexp u x

variable [CompleteSpace X]

/-- Lift an edge with prescribed second component. -/
theorem lift {q p m w} (hu : B.AdmissibleEdge G (q,p)) (km : B.keep m)
    (mp : m ≤ p) (wq : w ≤ B.κ q) (lo : G.edge (w,B.κ m)) :
    ∃ a ≤ q, B.κ a = w ∧ B.AdmissibleEdge G (a,m) := by
  obtain ⟨s,hq,keep,hc,hm⟩ := B.stop hu.first km
  -- Iterate x ↦ P(x,m).1 in {x ≤ q | w ≤ κx}.
  -- It contracts there, by commuting with high iteration.
  let t := s ∩ (Iic q ∩ (B.κ ⁻¹' Ici w))
  let f (x : X) := (P.run (x,m)).1
  have full {x} (hx : x ∈ t) : P.run (x,m) ≤ (q,p) :=
    (P.mono (show (x,m) ≤ (q,p) from ⟨hx.2.1,mp⟩)).trans_eq hu.fixed
  have high {x} (hx : x ∈ t) : (w,B.κ m) ≤ Q.run (B.κ x,B.κ m) :=
    (G.fixed lo).symm.trans_le (Q.mono ⟨hx.2.2,le_rfl⟩)
  have co {x} (hx : x ∈ t) : B.pair (P.run (x,m)) = Q.run (B.κ x,B.κ m) :=
    commute hu lo ⟨hx.2.1,mp⟩ ⟨hx.2.2,le_rfl⟩
  have cf {x} (hx : x ∈ t) : B.κ (f x) = (Q.run (B.κ x,B.κ m)).1 := by
    rw [← co hx]; rfl
  have edge {x} (hx : x ∈ t) : G.edge (Q.run (B.κ x,B.κ m)) :=
    G.edge_above lo (high hx) (Q.idem _)
  have bnd {x} (hx : x ∈ t) : x ≤ B.top := le_trans hx.2.1 hu.le.1
  have stable : MapsTo f t t := by
    intro x hx
    exact ⟨hm hx.1,(full hx).1, (high hx).1.trans_eq (cf hx).symm⟩
  obtain ⟨a,ha,fa⟩ : ∃ x ∈ t, f x = x := by
    apply exists_fixed _ (hc.inter ((d.closed_below q).inter
      ((h.closed_above w).preimage B.continuous))) ⟨q,hq,le_rfl,wq⟩ stable
    intro x hx y hy
    rw [← B.iso (bnd hx) (bnd hy), ← B.iso (bnd (stable hx)) (bnd (stable hy)),
      cf hx, cf hy]
    exact G.shrink (edge hx) (edge hy)
  -- Uniqueness recovers w.
  have ka : B.κ a = w := G.partner (edge ha) lo (by rw [← cf ha, fa])
  subst w
  have km' : B.κ (P.run (a,m)).2 = B.κ m := by
    change (B.pair _).2 = _
    rw [co ha, G.fixed lo]
  have hm' : (P.run (a,m)).2 = m := by
    rw [← dist_eq_zero, ← B.iso (((full ha).trans hu.le).2) (mp.trans hu.le.2), km',
      dist_self]
  exact ⟨a,ha.2.1,rfl,⟨bnd ha,mp.trans hu.le.2⟩, keep a ha.1,km,Prod.ext fa hm',lo⟩

variable [CompleteSpace Y]

/-- Extend an admissible edge backwards to the meet. -/
theorem meet {q p} (hu : B.AdmissibleEdge G (q,p)) :
    ∃ a ≤ q, B.AdmissibleEdge G (a,q ⊓ p) := by
  obtain ⟨w,wq,lo⟩ := G.meet hu.high
  obtain ⟨a,aq,-,ha⟩ := lift hu (B.keep_inf hu.first hu.second) inf_le_right wq
    (by rw [B.inf_below hu.le.1 hu.le.2]; exact lo)
  exact ⟨a,aq,ha⟩

end ProjectionComparison

/-! ## Diamond identities -/

section

variable {A : Type*} [Lattice A]

/-- Opposite relations satisfy a diamond rule. -/
structure Diamond (R S : A → A → Prop) : Prop where
  pos {x y} : R x y → x ≤ y
  neg {x y} : S x y → x ≤ y
  cross {x y t} : R x t → S y t →
    x ⊔ y = t ∧ R (x ⊓ y) y ∧ S (x ⊓ y) x

open Relation

variable {R S : A → A → Prop}

lemma Diamond.flip (h : Diamond R S) : Diamond S R where
  pos := h.neg
  neg := h.pos
  cross {x y t} hx hy := by
    obtain ⟨eq,u,v⟩ := h.cross hy hx
    rw [sup_comm,inf_comm]
    exact ⟨eq,v,u⟩

lemma Diamond.close_left (h : Diamond R S) : Diamond (ReflTransGen R) S where
  pos {x y} hxy := by
    induction hxy with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (h.pos e)
  neg := h.neg
  cross {x y t} hx hy := by
    induction hx generalizing y with
    | refl =>
      rw [sup_of_le_left (h.neg hy),inf_of_le_right (h.neg hy)]
      exact ⟨rfl,.refl,hy⟩
    | @tail m t xm mt ih =>
      obtain ⟨top,u,v⟩ := h.cross mt hy
      obtain ⟨mid,l,r⟩ := ih v
      have : x ⊓ (m ⊓ y) = x ⊓ y := by
        rw [← inf_assoc, inf_of_le_left ((le_sup_left (b := m ⊓ y)).trans_eq mid)]
      rw [this] at l r
      rw [← mid,sup_assoc,sup_of_le_right (show m ⊓ y ≤ y from inf_le_right)] at top
      exact ⟨top,l.tail u,r⟩

lemma Diamond.close (h : Diamond R S) : Diamond (ReflTransGen R) (ReflTransGen S) :=
  h.close_left.flip.close_left.flip

/-- Iterating the diamond identity extends the positive steps below the initial meet. -/
theorem Diamond.weave (h : Diamond R S) (edge : A → A → Prop)
    (down : ∀ {q p}, edge q p → ∃ a ≤ q, edge a (q ⊓ p))
    (rise : ∀ {a b q p}, edge a b → edge q p → a ≤ q → R b p → R a q)
    {x y} (seed : edge x y) (left : S (x ⊓ y) x) (right : R (x ⊓ y) y) :
    ∃ f : ℕ → A, f 0 = x ⊓ y ∧ ∀ n, R (f (n+1)) (f n) := by
  -- Repeat the following step:
  --    a    --R-->    q
  --    ^              ^
  --    S              S
  --    |              |
  --    m'   --R-->    m   --R-->  p
  -- (q,p) edge, (a,m) new edge
  let P (m : A) := ∃ q p, m = q ⊓ p ∧ edge q p ∧ S m q ∧ R m p
  have step (m) : P m → ∃ m', P m' ∧ R m' m := by
    rintro ⟨q,p,rfl,e,l,r⟩
    obtain ⟨a,aq,g⟩ := down e
    obtain ⟨_,u,v⟩ := h.cross (rise g e aq r) l
    exact ⟨_,⟨a,_,rfl,g,v,u⟩,u⟩
  choose next lives moves using step
  let f : ℕ → Subtype P := Nat.rec ⟨_,x,y,rfl,seed,left,right⟩
    (fun _ t => ⟨next _ t.property, lives _ t.property⟩)
  exact ⟨fun n => (f n).val, rfl, fun n => moves _ (f n).property⟩

end

end OAI.Analysis.DirectedMetric

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Basic
section

/-!
# Broadcast

Abstract interface to template states before taking the ancient limit.
Labels = alphabet elements at one site. Only dyadic alphabets.
Normalization chosen to give width = squared speed of raising top temperature.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT

structure Broadcast where
  S : Type → Type 1
  [metric : ∀ X, MetricSpace (S X)]
  [complete : ∀ X, CompleteSpace (S X)]
  [space : ∀ X, Space (S X)]
  [wSpace : ∀ X, WSpace (S X)]
  [disk : ∀ X, DiskSpace (S X)]
  [wires : Wires S]
  [rig : IsometricGates S]
  [nice : Nice S]
  [saturated : Saturated S]
  [wet : PreservesInterpolation S]
  alphabet {X : Type} (x : S X) : Alphabet X
  /-- Bottom/top GHZ template. Used with `a ≤ b`. -/
  ghz (X : Type) [Alphabet X] (a b : ℝ) : S X
  dist_ghz_sq (X : Type) [Alphabet X] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    dist (ghz X a b) (ghz X c d) ^ 2 = ((a - c)^2 + (b - d)^2) * width X
  ghz_prod (X Y : Type) [Alphabet X] [Alphabet Y] {a b : ℝ} (h : a ≤ b) :
    ghz (X × Y) a b = (Wiring.pack (ghz X a b) (ghz Y a b))
  run_ghz {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) {a b : ℝ} (h : a ≤ b) :
    run e (ghz X a b) = ghz Y a b
  run_byKey_ghz {X Y : Type} [Alphabet X] [Alphabet Y] (f : X → Equiv.Perm Y)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    run (byKey f) ((Wiring.pack (ghz X a b) (ghz Y c d))) = (Wiring.pack (ghz X a b) (ghz Y c d))
  dist_run_split_sq_le {X Y : Type} [Alphabet X] [Alphabet Y] [AddGroup Y]
    (e : Equiv.Perm (X × Y)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    dist ((Wiring.pack (ghz X a b) (ghz Y a c))) (run e ((Wiring.pack (ghz X a b) (ghz Y a c)))) ^ 2 ≤
      4 * (c - b) ^ 2 * width ↥(Set.range fun p => (e p).2 - p.2)

instance : CoeFun Broadcast (fun _ => Type → Type 1) := ⟨Broadcast.S⟩

instance fieldsch19308p0 : OAI.schProjectionType (@Broadcast.metric) := @Broadcast.metric
instance fieldsch19308p1 : OAI.schProjectionType (@Broadcast.complete) := @Broadcast.complete
instance fieldsch19308p2 : OAI.schProjectionType (@Broadcast.space) := @Broadcast.space
instance fieldsch19308p3 : OAI.schProjectionType (@Broadcast.wSpace) := @Broadcast.wSpace
instance fieldsch19308p4 : OAI.schProjectionType (@Broadcast.disk) := @Broadcast.disk
instance fieldsch19308p5 : OAI.schProjectionType (@Broadcast.wires) := @Broadcast.wires
instance fieldsch19308p6 : OAI.schProjectionType (@Broadcast.rig) := @Broadcast.rig
instance fieldsch19308p7 : OAI.schProjectionType (@Broadcast.nice) := @Broadcast.nice
instance fieldsch19308p8 : OAI.schProjectionType (@Broadcast.saturated) := @Broadcast.saturated
instance fieldsch19308p9 : OAI.schProjectionType (@Broadcast.wet) := @Broadcast.wet

namespace Broadcast

variable (B : Broadcast) {X : Type}

instance [Alphabet X] : Nonempty (B X) := ⟨B.ghz X 0 0⟩

instance [Subsingleton X] : Subsingleton (B X) := by
  constructor
  intro x y
  have g : (swapG : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X))) = idG :=
    Equiv.ext fun _ => Subsingleton.elim (α := X × X) _ _
  have h := sq_pack x y y x
  have s := run_swap x y
  rw [g, run_id] at s
  rw [s, dist_self, dist_comm y x] at h
  apply dist_eq_zero.mp
  nlinarith

end Broadcast
end OAI.NumberTheory.Transcendence.Schanuel

/-!
# A pointed world

Remember a sequence of origins on each register, and use gates preserving this.
This convenience allows unrestricted wiring on the resulting ancient limits.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT

structure Reg (B : Broadcast) where
  X : Type
  base : ℕ → B X

variable {B : Broadcast}

instance (r : B.Reg) : Alphabet r.X := B.alphabet (r.base 0)

structure Postcard (r s : B.Reg) where
  e : r.X ≃ s.X
  base (n : ℕ) : run e (r.base n) = s.base n

theorem Postcard.ext {r s : B.Reg} {p q : Postcard r s} (h : p.e = q.e) : p = q := by
  cases p
  cases q
  congr

instance : GateSystem B.Reg where
  pair r s := ⟨r.X × s.X, fun n => (Wiring.pack (r.base n) (s.base n))⟩
  Gate := Postcard
  idG {r} := ⟨Equiv.refl _, fun n => run_id (r.base n)⟩
  invG p := ⟨p.e.symm, fun n => by change run (X := B.S) (invG p.e) _ = _; rw [← p.base n, run_inv]⟩
  seq p q := ⟨p.e.trans q.e, fun _ => by
    change run (X := B.S) ((GateSystem.seq p.e q.e)) _ = _
    rw [run_seq, p.base, q.base]⟩
  par {r s t u} p q := ⟨p.e.prodCongr q.e, fun n => by
    change run (X := B.S) ((GateSystem.par p.e q.e)) ((Wiring.pack (r.base n) (s.base n))) = (Wiring.pack (t.base n) (u.base n))
    rw [run_par, p.base, q.base]⟩
  swapG {r s} := ⟨Equiv.prodComm r.X s.X, fun n => run_swap (r.base n) (s.base n)⟩
  assocG {r s t} := ⟨Equiv.prodAssoc r.X s.X t.X, fun n =>
    run_assoc (r.base n) (s.base n) (t.base n)⟩
  unitR := ⟨Unit, fun _ => vac (X := B.S)⟩
  leftG {r} := ⟨leftG (A := r.X), fun n => run_left (r.base n)⟩
  rightG {r} := ⟨rightG (A := r.X), fun n => run_right (r.base n)⟩

instance : Coherent B.Reg where
  ext h := by
    let X (r : B.Reg) := r.X
    let : Wires X := {
      run := fun g => g.e
      pack := Prod.mk
      vac := ()
      run_id := by intros; rfl
      run_inv := fun g => Equiv.left_inv g.e
      run_inv' := fun g => Equiv.right_inv g.e
      run_seq := by intros; rfl
      run_par := by intros; rfl
      run_swap := by intros; rfl
      run_assoc := by intros; rfl
      run_left := by intros; rfl
      run_right := by intros; rfl
    }
    apply Postcard.ext
    exact Equiv.ext (h X (.bySurjective (fun _ _ z => ⟨z.1, z.2, rfl⟩) fun _ => rfl))

variable {r s t u : B.Reg}

@[simp] lemma e_id : (idG : (GateSystem.Gate r r)).e = Equiv.refl r.X := rfl

@[simp] lemma e_inv (p : (GateSystem.Gate r s)) : (invG p).e = p.e.symm := rfl

@[simp] lemma e_seq (p : (GateSystem.Gate r s)) (q : (GateSystem.Gate s t)) : ((GateSystem.seq p q)).e = p.e.trans q.e := rfl

@[simp] lemma e_par (p : (GateSystem.Gate r t)) (q : (GateSystem.Gate s u)) :
    ((GateSystem.par p q)).e = p.e.prodCongr q.e := rfl

@[simp] lemma e_swap : (swapG : (GateSystem.Gate (GateSystem.pair r s) (GateSystem.pair s r))).e = Equiv.prodComm r.X s.X := rfl

@[simp] lemma e_assoc :
    (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair r s))) t) (GateSystem.pair r (GateSystem.pair s t)))).e = Equiv.prodAssoc r.X s.X t.X := rfl

@[simp] lemma e_left : (leftG : (GateSystem.Gate (GateSystem.pair unitR r) r)).e = Equiv.punitProd r.X := rfl

@[simp] lemma e_right : (rightG : (GateSystem.Gate (GateSystem.pair r unitR) r)).e = Equiv.prodPUnit r.X := rfl

/-! ## Old and young registers -/

variable (B)

abbrev old (X : Type) [Alphabet X] : B.Reg :=
  ⟨X, fun n => B.ghz X (-n) 0⟩

abbrev young (X : Type) [Alphabet X] : B.Reg :=
  ⟨X, fun _ => B.ghz X 0 0⟩

def oldZip (X Y : Type) [Alphabet X] [Alphabet Y] :
    (GateSystem.Gate (GateSystem.pair (B.old X) (B.old Y)) (B.old (X × Y))) where
  e := Equiv.refl _
  base n := (run_id _).trans (B.ghz_prod X Y (neg_nonpos.mpr <| Nat.cast_nonneg n)).symm

def youngZip (X Y : Type) [Alphabet X] [Alphabet Y] :
    (GateSystem.Gate (GateSystem.pair (B.young X) (B.young Y)) (B.young (X × Y))) where
  e := Equiv.refl _
  base _ := (run_id _).trans (B.ghz_prod X Y le_rfl).symm

variable {X Y : Type} [Alphabet X] [Alphabet Y]

def oldPerm (e : X ≃ Y) : (GateSystem.Gate (B.old X) (B.old Y)) where
  e := e
  base n := B.run_ghz e (neg_nonpos.mpr <| Nat.cast_nonneg n)

def youngPerm (e : X ≃ Y) : (GateSystem.Gate (B.young X) (B.young Y)) where
  e := e
  base _ := B.run_ghz e le_rfl

def keyG (f : X → Equiv.Perm Y) : (GateSystem.Gate (GateSystem.pair (B.old X) (B.young Y)) (GateSystem.pair (B.old X) (B.young Y))) where
  e := byKey f
  base n := B.run_byKey_ghz f (neg_nonpos.mpr <| Nat.cast_nonneg n) le_rfl le_rfl

@[simp] theorem e_oldZip : (B.oldZip X Y).e = Equiv.refl (X × Y) := rfl
@[simp] theorem e_youngZip : (B.youngZip X Y).e = Equiv.refl (X × Y) := rfl
@[simp] theorem e_oldPerm (e : X ≃ Y) : (B.oldPerm e).e = e := rfl
@[simp] theorem e_youngPerm (e : X ≃ Y) : (B.youngPerm e).e = e := rfl
@[simp] theorem e_keyG (f : X → Equiv.Perm Y) : (B.keyG f).e = byKey f := rfl

/-! ## The pullback of the wire spaces -/

def Early (r : B.Reg) := B r.X

variable {B}

instance : MetricSpace (B.Early r) := inferInstanceAs (MetricSpace (B r.X))
instance : CompleteSpace (B.Early r) := inferInstanceAs (CompleteSpace (B r.X))
instance : Space (B.Early r) := inferInstanceAs (Space (B r.X))
instance : WSpace (B.Early r) := inferInstanceAs (WSpace (B r.X))
instance : DiskSpace (B.Early r) := inferInstanceAs (DiskSpace (B r.X))
instance : Nonempty (B.Early r) := inferInstanceAs (Nonempty (B r.X))

instance : Wires B.Early where
  run p := run (X := B.S) p.e
  pack := pack (X := B.S)
  vac := vac (X := B.S)
  run_id := run_id (X := B.S)
  run_inv p := run_inv (X := B.S) p.e
  run_inv' p := run_inv' (X := B.S) p.e
  run_seq p q := run_seq (X := B.S) p.e q.e
  run_par p q := run_par (X := B.S) p.e q.e
  run_swap := run_swap (X := B.S)
  run_assoc := run_assoc (X := B.S)
  run_left := run_left (X := B.S)
  run_right := run_right (X := B.S)

instance : IsometricGates B.Early where
  dist_run p := dist_run (X := B.S) p.e
  dist_pack_right := dist_pack_right (X := B.S)

instance : Nice B.Early where
  sq_pack := sq_pack (X := B.S)

instance : Saturated B.Early where
  split := Saturated.split (X := B.S)

instance : PreservesInterpolation B.Early where
  wMap_run p := PreservesInterpolation.wMap_run (X := B.S) p.e
  wMap_pack := PreservesInterpolation.wMap_pack (X := B.S)

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
section

/-!
# Thermal systems on dyadic registers

A thermal system supports interpolation on the disk, circuit actions,
products and GHZ states. The rate is the limit of ε² times the natural
logarithm of the dimension. The distance estimates use registers of
dyadic dimension and finite rate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Filter Topology

variable {ι : Type}

namespace Presentation

/-- A dyadic dimension at every index. -/
def Reg.Dyadic (X : Reg ι) : Prop :=
  ∀ i, ∃ n : ℕ, Fintype.card (X i) = 2 ^ n

namespace ThermalReg

variable {w : ThermalScale ι}

/-- Rate means the asymptotic log dimension in units of `eps`. -/
def HasRate (X : ThermalReg w) (c : ℝ) : Prop :=
  Tendsto (fun i => w.eps i ^ 2 * Real.log (X.dim i)) w.U (𝓝 c)

def rate (X : ThermalReg w) : ℝ :=
  limUnder w.U fun i => w.eps i ^ 2 * Real.log (X.dim i)

/-- A dyadic-dimension register with finite rate. -/
structure Warm (X : ThermalReg w) : Prop where
  dyadic : X.Dyadic
  hasRate : X.HasRate X.rate

variable {X Y : ThermalReg w} {c d : ℝ}

lemma HasRate.rate (h : X.HasRate c) : X.rate = c :=
  Tendsto.limUnder_eq h

lemma HasRate.warm (h : X.HasRate c) (h' : X.Dyadic) : X.Warm :=
  ⟨h', h.rate.symm ▸ h⟩

lemma HasRate.nonneg (h : X.HasRate c) : 0 ≤ c := by
  apply ge_of_tendsto' h
  intro i
  have : 1 ≤ X.dim i := by
    unfold Frame.dim
    exact_mod_cast Fintype.card_pos
  exact mul_nonneg (sq_nonneg _) (Real.log_nonneg this)

lemma Warm.nonneg (h : X.Warm) : 0 ≤ X.rate := h.hasRate.nonneg

lemma HasRate.pair (h : X.HasRate c) (h' : Y.HasRate d) :
    ((GateSystem.pair X Y)).HasRate (c + d) := by
  apply (Tendsto.add h h').congr'
  refine Eventually.of_forall fun i => ?_
  change _ = _ * Real.log ((X.toFrame.prod Y.toFrame).dim i)
  rw [Frame.dim_prod, Real.log_mul (X.dim_pos i).ne' (Y.dim_pos i).ne', mul_add]

lemma Warm.pair (h : X.Warm) (h' : Y.Warm) : ((GateSystem.pair X Y)).Warm := by
  apply (h.hasRate.pair h'.hasRate).warm
  intro i
  obtain ⟨n, hn⟩ := h.dyadic i
  obtain ⟨m, hm⟩ := h'.dyadic i
  refine ⟨n + m, ?_⟩
  rw [pow_add, ← hn, ← hm]
  exact Fintype.card_prod _ _

lemma HasRate.equiv (h : X.HasRate c) (e : ∀ i, X i ≃ Y i) :
    Y.HasRate c := by
  apply Tendsto.congr' _ h
  refine Eventually.of_forall fun i => ?_
  simp only [Frame.dim, Fintype.card_congr (e i)]

lemma Warm.equiv (h : X.Warm) (e : ∀ i, X i ≃ Y i) : Y.Warm := by
  apply (h.hasRate.equiv e).warm
  intro i
  rw [← Fintype.card_congr (e i)]
  exact h.dyadic i

lemma hasRate_unit : (unitR : ThermalReg w).HasRate 0 := by
  have e (i : ι) : (unitR : ThermalReg w).dim i = 1 := by
    change (Fintype.card Unit : ℝ) = 1
    simp
  simpa only [HasRate, e, Real.log_one, mul_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (w.U : Filter ι)))

lemma warm_unit : (unitR : ThermalReg w).Warm :=
  hasRate_unit.warm fun _ => ⟨0, by rw [pow_zero]; exact Fintype.card_unique (α := Unit)⟩

end ThermalReg
end Presentation

open Presentation

/-- A stabilized engine. GHZ claims apply on the half-plane
`b ≤ t`, to warm registers only. -/
structure ThermalSystem (w : ThermalScale ι) where
  state (X : ThermalReg w) : Type 1
  [metricSpace (X) : MetricSpace (state X)]
  [completeSpace (X) : CompleteSpace (state X)]
  [catSpace (X) : CAT.Space (state X)]
  [wSpace (X) : CAT.WSpace (state X)]
  [diskSpace (X) : CAT.DiskSpace (state X)]
  [wires : Wires state]
  [rig : IsometricGates state]
  [nice : Nice state]
  [wet : PreservesInterpolation state]
  [sat : Saturated state]

  /-- Equality on a large set gives equality of actions. -/
  run_congr {X Y : ThermalReg w} {g h : (GateSystem.Gate X Y)}
    (e : ∀ᶠ i in (w.U : Filter ι), g.mat i = h.mat i)
    (x : state X) : run g x = run h x
  /-- A relabeling moving a negligible fraction of labels is free. -/
  perm_small {X : ThermalReg w} (e : ∀ i, X i ≃ X i)
    (h : Tendsto (fun i => (Fintype.card {x // e i x ≠ x} : ℝ) / X.dim i) w.U (𝓝 0))
    (x : state X) : run (MatrixIso.perm e) x = x

  /-- GHZ state on a temperature interval; equal endpoints give a wire. -/
  ghz (X : ThermalReg w) (b t : ℝ) : state X

  /-- Origin on all registers. -/
  cold (X : ThermalReg w) : state X
  pack_cold (X Y : ThermalReg w) : (Wiring.pack (cold X) (cold Y)) = cold ((GateSystem.pair X Y))
  run_cold {X Y : ThermalReg w} (e : ∀ i, X i ≃ Y i) : run (MatrixIso.perm e) (cold X) = cold Y
  cold_unit : cold unitR = vac

  ghz_zero (X : ThermalReg w) : ghz X 0 0 = cold X
  ghz_unit {b t : ℝ} (h : b ≤ t) : ghz unitR b t = vac

  pack_ghz {X Y : ThermalReg w} (hX : X.Warm) (hY : Y.Warm)
    {b t : ℝ} (h : b ≤ t) :
    (Wiring.pack (ghz X b t) (ghz Y b t)) = ghz ((GateSystem.pair X Y)) b t

  dist_ghz_sq {X : ThermalReg w} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') :
    dist (ghz X b t) (ghz X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2)

  run_ghz {X Y : ThermalReg w} (e : ∀ i, X i ≃ Y i) (hX : X.Warm)
    {b t : ℝ} (h : b ≤ t) :
    run (MatrixIso.perm e) (ghz X b t) = ghz Y b t

  /-- The longer interval controls a permutation on the shorter. -/
  ghz_ctrl {X Y : ThermalReg w} (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (MatrixIso.perm e) ((Wiring.pack (ghz X a d) (ghz Y b c))) = (Wiring.pack (ghz X a d) (ghz Y b c))

  /-- A wire allows unitary changes of basis. -/
  ghz_unitary {X : ThermalReg w} (g : (GateSystem.Gate X X))
    (he : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hX : X.Warm) (b : ℝ) :
    run g (ghz X b b) = ghz X b b

namespace ThermalSystem

instance fieldsch19364p0 : OAI.schProjectionType (@metricSpace) := @metricSpace
instance fieldsch19364p1 : OAI.schProjectionType (@completeSpace) := @completeSpace
instance fieldsch19364p2 : OAI.schProjectionType (@catSpace) := @catSpace
instance fieldsch19364p3 : OAI.schProjectionType (@wSpace) := @wSpace
instance fieldsch19364p4 : OAI.schProjectionType (@diskSpace) := @diskSpace
instance fieldsch19364p5 : OAI.schProjectionType (@wires) := @wires
instance fieldsch19364p6 : OAI.schProjectionType (@rig) := @rig
instance fieldsch19364p7 : OAI.schProjectionType (@nice) := @nice
instance fieldsch19364p8 : OAI.schProjectionType (@wet) := @wet
instance fieldsch19364p9 : OAI.schProjectionType (@sat) := @sat

variable {w : ThermalScale ι}

instance : CoeFun (ThermalSystem w) (fun _ => ThermalReg w → Type 1) := ⟨state⟩

instance (E : ThermalSystem w) (X : ThermalReg w) : Nonempty (E X) := ⟨E.ghz X 0 0⟩

end ThermalSystem

end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Crossing
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT
open scoped unitInterval

section Geometry

variable {Z : Type*} [MetricSpace Z] [Space Z]

private lemma diagonal {m a b x : Z} {p q d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : dist m a = p)
    (hb : dist m b = q)
    (hab : dist a b = p + q)
    (hxa : dist x a ^ 2 = d)
    (hxm : dist x m ^ 2 = d + p ^ 2) :
    d + (p + q) ^ 2 ≤ dist x b ^ 2 := by
  let r : I := ⟨p / (p+q), unitInterval.div_mem hp.le (by positivity) (by linarith)⟩
  have hr : (r:ℝ) * (p + q) = p := div_mul_cancel₀ _ (by positivity)
  have hm : m = chord a b r :=
    eq_chord (by rw [ha, hab, hr]) (by rw [hb, hab, sub_mul, hr]; linarith)
  have h := cn a b r x
  rw [← hm, hxm, hxa, hab, ← show ((r:ℝ) * (p + q)) ^ 2 = p ^ 2 from by rw [hr]] at h
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) from div_pos hp (by positivity))
  linear_combination h

private lemma strip (m a b n x y : Z) (p q d : ℝ)
    (ha : dist m a = p)
    (hx : dist n x = p)
    (hxa : dist x a ^ 2 = d)
    (hxm : dist x m ^ 2 = d + p ^ 2)
    (hb : dist m b = q)
    (hy : dist n y = q)
    (hyb : dist y b ^ 2 = d)
    (hym : dist y m ^ 2 = d + q ^ 2)
    (hab : dist a b = p + q) :
    dist x y = p + q := by
  by_cases ex : n = x
  · rw [← ex, hy, ← hx, ← ex, dist_self, zero_add]
  by_cases ey : n = y
  · rw [← ey, dist_comm, hx, ← hy, ← ey, dist_self, add_zero]
  have hp : 0 < p := hx ▸ dist_pos.mpr ex
  have hq : 0 < q := hy ▸ dist_pos.mpr ey
  apply le_antisymm
  · rw [← hx, ← hy, dist_comm n x]
    exact dist_triangle ..
  have hxb := diagonal hp hq ha hb hab hxa hxm
  have hya := diagonal hq hp hb ha (by rw [dist_comm, hab, add_comm]) hyb hym
  have h := cross_le x y a b
  rw [hab, cross, hxa, hyb] at h
  apply le_of_mul_le_mul_right _ (add_pos hp hq)
  linear_combination h + hxb/2 + hya/2

end Geometry

variable (B : Broadcast) (X : Type) [Alphabet X]

private lemma common (f : X → Equiv.Perm X)
    (hf : ∀ p, Function.Bijective (fun x => f x p))
    {a c s t : ℝ} (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist ((Wiring.pack (B.ghz X a s) (B.ghz X a c)))
      (run (byKey f) ((Wiring.pack (B.ghz X a c) (B.ghz X a t)))) =
        dist (B.ghz X a s) (B.ghz X a t) := by
  -- g p computes y from x, h y computes p from x
  let g (p : X) := Equiv.ofBijective _ (hf p)
  let h (y : X) : X ≃ X := {
    toFun x := (f x).symm y
    invFun p := (g p).symm y
    left_inv x := (Equiv.symm_apply_eq _).mpr ((f x).apply_symm_apply y).symm
    right_inv p := (Equiv.symm_apply_eq _).mpr ((g p).apply_symm_apply y).symm
  }
  let sw := swapG (A := X) (B := X)
  have e : (GateSystem.seq (byKey f) (((GateSystem.seq sw (byKey h))))) = (GateSystem.seq (((GateSystem.seq sw (byKey g)))) sw) := by
    apply Equiv.ext
    rintro ⟨x, p⟩
    exact Prod.ext rfl ((f x).symm_apply_apply p)
  rw [← dist_run ((GateSystem.seq sw (byKey h))), ← run_seq, e,
    run_seq, run_seq _ swapG, run_seq, run_swap, run_swap,
    B.run_byKey_ghz h le_rfl ha hs, B.run_byKey_ghz g le_rfl (ha.trans hs) ht,
    run_swap, dist_pack_left]

private lemma vertical {a s t : ℝ} (ha : a ≤ s) (hst : s ≤ t) :
    dist (B.ghz X a s) (B.ghz X a t) = (t - s) * √(width X) := by
  apply (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))).mp
  rw [B.dist_ghz_sq X ha (ha.trans hst), mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

/-- Top-temperature tap crossing with the second interval bottom allowed higher. -/
theorem dist_cross_sq (f : X → Equiv.Perm X)
    (hf : ∀ p, Function.Bijective (fun x => f x p))
    {a b c s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist ((Wiring.pack (B.ghz X a s) (B.ghz X b c)))
      (run (byKey f) ((Wiring.pack (B.ghz X a c) (B.ghz X b t)))) ^ 2 =
        (t-s)^2 * width X := by
  have hac := ha.trans hs
  have hat := hac.trans ht
  have hbt := hbc.trans ht
  rw [← Real.sq_sqrt (width_nonneg X), ← mul_pow,
    show t-s = c-s + (t-c) from by ring, add_mul]
  congr 1
  refine strip ((Wiring.pack (B.ghz X a c) (B.ghz X a c))) ((Wiring.pack (B.ghz X a s) (B.ghz X a c)))
    (run (byKey f) ((Wiring.pack (B.ghz X a c) (B.ghz X a t)))) ((Wiring.pack (B.ghz X a c) (B.ghz X b c)))
    _ _ _ _ ((b-a)^2 * width X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dist_pack_right, dist_comm, vertical B X ha hs]
  · rw [dist_pack_right, dist_comm, vertical B X ha hs]
  · rw [dist_pack_left, B.dist_ghz_sq X hbc hac]
    ring
  · rw [sq_pack, vertical B X ha hs, B.dist_ghz_sq X hbc hac]
    ring
  · rw [← B.run_byKey_ghz f le_rfl hac le_rfl, dist_run,
      dist_pack_left, vertical B X hac ht]
  · rw [← B.run_byKey_ghz f hab hbc le_rfl, dist_run,
      dist_pack_left, vertical B X hbc ht]
  · rw [dist_run, dist_pack_left, B.dist_ghz_sq X hbt hat]
    ring
  · rw [← B.run_byKey_ghz f le_rfl hac le_rfl, dist_run,
      dist_pack_left, B.dist_ghz_sq X hbt hac]
    rw [mul_pow (t-c), Real.sq_sqrt (width_nonneg _)]
    ring
  · rw [common B X f hf ha hs ht, vertical B X ha (hs.trans ht)]
    ring

end OAI.NumberTheory.Transcendence.Schanuel.Broadcast

end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
section

/-!
# Tail bounds in thermal systems and state spaces

Interface add-on: symmetric tail fee with circuit and W laws, plus
uniform tail control on GHZ steps (polynomial control suffices).
In engines, quantitative displacement bound for doors near identity
at an exponential scale corresponding to a strike.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Presentation Filter
open scoped Matrix.Norms.L2Operator

namespace ThermalSystem

variable {ι : Type} {w : ThermalScale ι}

class Buffered (E : ThermalSystem w) where
  [tail : ∀ X, Tail (E X)]
  [wTail : ∀ X, WTail (E X)]
  [massTail : MassTail E.state]
  tailNorm_ghz {X} (hw : ThermalReg.Warm X) {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') (s : ℝ) :
    s * tailNorm (E.ghz X b t) (E.ghz X b' t') s ≤
      100 * dist (E.ghz X b t) (E.ghz X b' t') ^ 2
  dist_run_close {X : ThermalReg w} (d : (GateSystem.Gate X X)) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i)) (x : E X) :
    dist (run d x) x ≤ 2 * tailNorm (E.cold X) x s

instance fieldsch19421p1 : OAI.schProjectionType (@Buffered.tail) := @Buffered.tail
instance fieldsch19421p2 : OAI.schProjectionType (@Buffered.wTail) := @Buffered.wTail
instance fieldsch19421p3 : OAI.schProjectionType (@Buffered.massTail) := @Buffered.massTail

end ThermalSystem

namespace Broadcast

class Buffered (B : Broadcast) where
  [tail : ∀ X, Tail (B X)]
  [wTail : ∀ X, WTail (B X)]
  [massTail : MassTail B.S]
  tailNorm_ghz (X : Type) [Alphabet X] {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') (s : ℝ) :
    s * tailNorm (B.ghz X b t) (B.ghz X b' t') s ≤
      100 * dist (B.ghz X b t) (B.ghz X b' t') ^ 2

instance fieldsch19421p5 : OAI.schProjectionType (@Buffered.tail) := @Buffered.tail
instance fieldsch19421p6 : OAI.schProjectionType (@Buffered.wTail) := @Buffered.wTail
instance fieldsch19421p7 : OAI.schProjectionType (@Buffered.massTail) := @Buffered.massTail

end Broadcast

namespace StateSpace

class Buffered (A : StateSpace) where
  [tail : ∀ X, Tail (A X)]
  [wTail : ∀ X, WTail (A X)]
  [massTail : MassTail A.S]
  tailNorm_anchor (X : Type) [Alphabet X] (b t s : ℝ) :
    s * tailNorm (A.anchor X b) (A.anchor X t) s ≤
      100 * dist (A.anchor X b) (A.anchor X t) ^ 2

instance fieldsch19421p9 : OAI.schProjectionType (@Buffered.tail) := @Buffered.tail
instance fieldsch19421p10 : OAI.schProjectionType (@Buffered.wTail) := @Buffered.wTail
instance fieldsch19421p11 : OAI.schProjectionType (@Buffered.massTail) := @Buffered.massTail

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.DiagonalClosure
section

/-!
# Diagonal closure

Countable compactness for inequalities that can be tested by the representing
sequences. In particular: within bounds, defects give a complete metric.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

open CAT Topology

/-- Cost whose value on objects is evaluated from real costs. -/
def Recorded (F : LimitState B X → RealGerm B.U) : Prop :=
  ∃ c : (i : ι) → (B.arena i) (X i) → ℝ,
    ∀ {x : StateFamily B X} {a : LimitState B X}, x.Represents a → B.eval (fun i => c i (x i)) = F a

theorem recorded_D_left (y : LimitState B X) : Recorded (fun x => D x y) :=
  ⟨fun i z => StateSpace.D z (y.rep i), fun h => h.D_eq y.represents⟩

theorem recorded_D_right (x : LimitState B X) : Recorded (D x) :=
  ⟨fun i z => StateSpace.D (x.rep i) z, fun h => x.represents.D_eq h⟩

theorem Recorded.add {F G : LimitState B X → RealGerm B.U} (h : Recorded F) (g : Recorded G) :
    Recorded (fun x => F x + G x) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, g⟩ := g
  exact ⟨fun i z => c i z + d i z, fun hx => by rw [Scale.eval_add, h hx, g hx]⟩

def Test (P : LimitState B X → Prop) : Prop :=
  ∃ c : (i : ι) → (B.arena i) (X i) → ℝ,
    ∀ {x : StateFamily B X} {a : LimitState B X}, x.Represents a →
    (P a ↔ Tendsto (fun i => c i (x i)) B.U (𝓝 0))

theorem Recorded.test {F : LimitState B X → RealGerm B.U} (h : Recorded F) (r : ℝ) :
    Test (fun x => F x ≤ (algebraMap ℝ (RealGerm B.U)) r) := by
  obtain ⟨c, H⟩ := h
  refine ⟨fun i z => max (B.weight i * c i z) r - r, ?_⟩
  intro x a hx
  beta_reduce
  rw [← H hx, Scale.eval, ← trim_eq_zero_iff, trim_sub, trim_max, sub_eq_zero,
    trim_const, max_eq_right_iff]

theorem Test.and {P Q : LimitState B X → Prop} (h : Test P) (g : Test Q) :
    Test (fun x => P x ∧ Q x) := by
  obtain ⟨c, H⟩ := h
  obtain ⟨d, G⟩ := g
  refine ⟨fun i z => max |c i z| |d i z|, ?_⟩
  intro x a hx
  beta_reduce
  rw [H hx, G hx, ← trim_eq_zero_iff, ← trim_eq_zero_iff, ← trim_eq_zero_iff, trim_max,
    trim_abs, trim_abs]
  exact ⟨fun h => by simp [h.1, h.2], fun h => by simpa using max_le_iff.mp h.le⟩

variable [UL.Free B.U]

theorem diagonal {l u : ℝ} (P : ℕ → LimitState B X → Prop) (ht : ∀ n, Test (P n))
    (h : ∀ n, ∃ x, Band l u x ∧ ∀ j ≤ n, P j x) :
    ∃ x, Band l u x ∧ ∀ j, P j x := by
  choose c hc using ht
  choose x hx hP using h
  choose y hy hyb using fun n => (hx n).exists_caps
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let charge (i : ι) (f : X i → X i) (z : (B.arena i) (X i)) : ℝ :=
    B.weight i * StateSpace.defect f z z
  have diag (n : ℕ) : ∀ᶠ i in B.U,
      |charge i id (y n i)| < r n ∧ |charge i Neg.neg (y n i)| < r n ∧
      ∀ j ∈ Finset.Iic n, |c j i (y n i)| < r n := by
    have small {g : ι → ℝ} (hg : Tendsto g B.U (𝓝 0)) :
        ∀ᶠ i in B.U, |g i| < r n :=
      hg.abs.eventually (gt_mem_nhds (by rw [abs_zero]; dsimp [r]; positivity))
    exact (small (B.eval_eq_zero_iff.mp (hy n).live.self_id)).and
      ((small (B.eval_eq_zero_iff.mp (hy n).live.self_neg)).and
        ((eventually_all_finset _).mpr fun j hj =>
          small ((hc j (hy n)).mp (hP n j (Finset.mem_Iic.mp hj)))))
  obtain ⟨n, hn, H⟩ := UL.diagonal diag
  let z : StateFamily B X := fun i => y (n i) i
  have zb : z.Caps l u := Eventually.of_forall fun i => hyb (n i) i
  have small {g : ι → ℝ} (h : ∀ᶠ i in B.U, |g i| < r (n i)) :
      Tendsto g B.U (𝓝 0) := by
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero_norm' (h.mono fun i hi => by simpa using hi.le) (hr.comp hn)
  have live : z.Admissible :=
    ⟨⟨l, u, zb⟩, B.eval_eq_zero_iff.mpr (small (H.mono fun _ => And.left)),
      B.eval_eq_zero_iff.mpr (small (H.mono fun _ hi => hi.2.1))⟩
  refine ⟨z.obj, live.represents.band zb, fun j => (hc j live.represents).mpr (small ?_)⟩
  filter_upwards [H, hn.eventually (eventually_ge_atTop j)] with i hi hi'
  exact hi.2.2 _ (Finset.mem_Iic.mpr hi')

theorem diagonal_seq {l u : ℝ} (P : ℕ → LimitState B X → Prop) (ht : ∀ n, Test (P n))
    (x : ℕ → LimitState B X) (hx : ∀ n, Band l u (x n))
    (h : ∀ j, ∀ᶠ n in atTop, P j (x n)) : ∃ y, Band l u y ∧ ∀ j, P j y := by
  refine diagonal P ht fun n => ?_
  obtain ⟨k, hk⟩ := ((eventually_all_finset (Finset.Iic n)).mpr (fun j _ => h j)).exists
  exact ⟨_, hx k, fun _ hj => hk _ (Finset.mem_Iic.mpr hj)⟩

/-- Completeness in the symmetrized defect within fixed caps. -/
theorem complete_D {l u : ℝ} (x : ℕ → LimitState B X) (hx : ∀ n, Band l u (x n))
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (x m) (x n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    ∃ y, Band l u y ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, D (x n) y ≤ (algebraMap ℝ (RealGerm B.U)) ε ∧ D y (x n) ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  choose N hN using fun j => hc (r j) (by dsimp [r]; positivity)
  obtain ⟨y, hy, H⟩ := diagonal_seq
    (fun j y => D (x (N j)) y ≤ (algebraMap ℝ (RealGerm B.U)) (r j) ∧ D y (x (N j)) ≤ (algebraMap ℝ (RealGerm B.U)) (r j))
    (fun _ => ((recorded_D_right _).test _).and ((recorded_D_left _).test _)) x hx (fun j =>
      eventually_atTop.mpr ⟨N j, fun n hn => ⟨hN j _ le_rfl _ hn, hN j _ hn _ le_rfl⟩⟩)
  refine ⟨y, hy, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have plus : (algebraMap ℝ (RealGerm B.U)) (r j) + (algebraMap ℝ (RealGerm B.U)) (r j) ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
    rw [← map_add]
    exact (algebraMap_strictMono _).monotone (by dsimp [r]; linarith)
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  exact ⟨(D_triangle ..).trans ((add_le_add (hN j _ hn _ le_rfl) (H j).1).trans plus),
    (D_triangle ..).trans ((add_le_add (H j).2 (hN j _ le_rfl _ hn)).trans plus)⟩

omit [UL.Free B.U] in
theorem Normal.of_lim {x y : LimitState B X}
    (h : ∀ ε > (0 : ℝ), ∃ z, Normal x z ∧ D y z ≤ (algebraMap ℝ (RealGerm B.U)) ε ∧ D z y ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    Normal x y := by
  obtain ⟨z, hz, hyz, hzy⟩ := h 1 one_pos
  refine ⟨hz.toLocal.trans ⟨⟨_, hzy⟩, ⟨_, hyz⟩⟩, fun ε he => ?_, fun ε he => ?_⟩
  · obtain ⟨w, hw, _, hwy⟩ := h _ (half_pos he)
    obtain ⟨s, hs, hs'⟩ := hw.soft _ (half_pos he)
    refine ⟨s, hs, (fee_triangle hs.le x w y).trans
      ((add_le_add hs' (fee_le.trans hwy)).trans ?_)⟩
    rw [← map_add, add_halves]
  · obtain ⟨w, hw, hyw, _⟩ := h _ (half_pos he)
    obtain ⟨s, hs, hs'⟩ := hw.soft' _ (half_pos he)
    refine ⟨s, hs, (fee_triangle hs.le y w x).trans
      ((add_le_add (fee_le.trans hyw) hs').trans ?_)⟩
    rw [← map_add, add_halves]

theorem complete_here {r : LimitState B X} (x : ℕ → LimitState B X) (hx : ∀ n, Here r (x n))
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (x m) (x n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    ∃ y, Here r y ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, D (x n) y ≤ (algebraMap ℝ (RealGerm B.U)) ε ∧ D y (x n) ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  obtain ⟨y, hy, H⟩ := complete_D x (fun n => (hx n).band) hc
  refine ⟨y, ⟨hy, .of_lim (fun ε hε => ?_)⟩, H⟩
  obtain ⟨n, h⟩ := (H ε hε).exists
  exact ⟨_, (hx n).normal, h.2, h.1⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Completeness
section

/-!
# Completeness of normal states

Symmetrize the directed cost on normal states to obtain a metric. For a free ultrafilter
this space is complete.
-/

noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Filter Topology

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/-- States normal relative to `r`. The symmetrized defect gives the metric on this space. -/

structure NormalState (r : LimitState B X) where
  node : LimitState B X
  here : LimitState.Here r node

namespace NormalState

variable {r : LimitState B X}

lemma band (x : NormalState r) : x.node.Band 0 1 := x.here.band
lemma normal (x : NormalState r) : LimitState.Normal r x.node := x.here.normal

theorem ext {p q : NormalState r} (h : p.node = q.node) : p = q := by
  cases p
  cases q
  congr

instance : SemilatticeInf (NormalState r) where
  le x y := x.node ≤ y.node
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h g := NormalState.ext (le_antisymm h g)
  inf x y := ⟨x.node ⊓ y.node,x.band.inf y.band,x.normal.inf y.normal⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

lemma le_iff {x y : NormalState r} : x ≤ y ↔ x.node ≤ y.node := Iff.rfl

def cost (x y : NormalState r) := (x.node.D y.node).toReal

@[simp] lemma cost_real (x y : NormalState r) : (algebraMap ℝ (RealGerm B.U)) (cost x y) = x.node.D y.node :=
  (x.normal.symm.trans y.normal).locality.D_real

lemma cost_nonneg (x y : NormalState r) : 0 ≤ cost x y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_zero,cost_real]
  exact LimitState.D_nonneg ..

lemma cost_zero {x y : NormalState r} : cost x y = 0 ↔ x ≤ y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_zero,cost_real,le_iff,LimitState.le_def]

lemma cost_triangle (x y z : NormalState r) : cost x z ≤ cost x y + cost y z := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_add,cost_real,cost_real,cost_real]
  exact LimitState.D_triangle ..

instance : MetricSpace (NormalState r) where
  dist x y := cost x y + cost y x
  dist_self x := by rw [cost_zero.mpr le_rfl,add_zero]
  dist_comm _ _ := add_comm ..
  dist_triangle x y z := by linarith [cost_triangle x y z,cost_triangle z y x]
  eq_of_dist_eq_zero {x y} h := by
    change cost x y + cost y x = 0 at h
    rw [add_eq_zero_iff_of_nonneg (cost_nonneg x y) (cost_nonneg y x),
      cost_zero,cost_zero] at h
    exact le_antisymm h.1 h.2

lemma dist_eq (x y : NormalState r) : dist x y = cost x y + cost y x := rfl

lemma cost_le_dist (x y : NormalState r) : cost x y ≤ dist x y :=
  le_add_of_nonneg_right (cost_nonneg y x)

lemma D_le_iff (x y : NormalState r) (ε : ℝ) : x.node.D y.node ≤ (algebraMap ℝ (RealGerm B.U)) ε ↔ cost x y ≤ ε := by
  rw [← cost_real,(algebraMap_strictMono (RealGerm B.U)).le_iff_le]

lemma tendsto {p : ℕ → NormalState r} {x : NormalState r} :
    Tendsto p atTop (𝓝 x) ↔
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (p n).node.D x.node ≤ (algebraMap ℝ (RealGerm B.U)) ε ∧ x.node.D (p n).node ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  simp only [D_le_iff,Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_,fun h ε hε => ?_⟩
  · filter_upwards [h ε hε] with n hn
    exact ⟨(cost_le_dist ..).trans hn.le,
      ((cost_le_dist ..).trans_eq (dist_comm ..)).trans hn.le⟩
  · filter_upwards [h (ε/3) (by positivity)] with n hn
    rw [dist_eq]
    linarith [hn.1,hn.2]

instance [CAT.UL.Free B.U] : CompleteSpace (NormalState r) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro p hp
  obtain ⟨x,hx,h⟩ := LimitState.complete_here (fun n => (p n).node) (fun n => (p n).here)
    (fun ε hε => by
      obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hp ε hε
      exact ⟨N, fun m hm n hn => (D_le_iff ..).mpr ((cost_le_dist ..).trans
        (h _ hm _ hn).le)⟩)
  exact ⟨⟨x,hx⟩,tendsto.mpr h⟩

def orderedDistance (r : LimitState B X) : OrderedDistance (NormalState r) where
  D := cost
  nonneg := cost_nonneg
  zero_iff := cost_zero
  chain h g := by
    rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_add,cost_real,cost_real,cost_real]
    rw [le_iff] at h g
    rw [LimitState.D_of_le (h.trans g),LimitState.D_of_le g,LimitState.D_of_le h,sub_add_sub_cancel]
  triangle := cost_triangle
  symm := dist_eq

@[simp] lemma orderedDistance_D_real (x y : NormalState r) : (algebraMap ℝ (RealGerm B.U)) ((orderedDistance r).D x y) = x.node.D y.node :=
  cost_real x y

end NormalState
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end

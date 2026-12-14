import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part047Crossing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Gate
section

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

instance fieldb266p0 : OAI.projectionType (@Ports.finA) := @Ports.finA
instance fieldb266p1 : OAI.projectionType (@Ports.finW) := @Ports.finW
instance fieldb266p2 : OAI.projectionType (@Ports.finC) := @Ports.finC
instance fieldb266p3 : OAI.projectionType (@Ports.finB) := @Ports.finB

abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

/-- As a vector indexed by the flattened format. -/
def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K

def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

/-- Target data. The ideal target reads the state label W ∈ X by
adding it to the query x ∈ X in memory (using `add x W`); also swaps
the two Y-labels, and carries the idle wire. -/
structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

instance fieldb266p4 : OAI.projectionType (@Target.finI) := @Target.finI
instance fieldb266p5 : OAI.projectionType (@Target.finX) := @Target.finX
instance fieldb266p6 : OAI.projectionType (@Target.finY) := @Target.finY
instance fieldb266p7 : OAI.projectionType (@Target.finZ) := @Target.finZ

namespace Target

variable (t : Target)

abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)
def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)

def M : ℝ := t.bitX + t.bitY
def N : ℝ := t.bitI + t.M

def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

/-- Sufficient numerical hypotheses. C is a dimension slack in bits,
R controls all excess prices over the baseline needed in the obstruction,
L controls format sizes in bits. -/
structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

/-- Indices in a seam cell: P horizontal, U slant, V vertical. -/
structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

instance fieldb266p8 : OAI.projectionType (@CellShape.finP) := @CellShape.finP
instance fieldb266p9 : OAI.projectionType (@CellShape.finU) := @CellShape.finU
instance fieldb266p10 : OAI.projectionType (@CellShape.finV) := @CellShape.finV

/-- The network for one cell (eq:S-cell), with memory tuple (b,w). -/
def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

/-- Terminal seam test. Cell arrays have no height or norm restriction. -/
def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.ZariskiCurve
section

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- Fixed coordinate scalings preserving a set also preserve its closure. -/
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

/-! ## Additional lemmas -/
open MvPolynomial

theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl

theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)

theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl

theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]

theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)

theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)

theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]

theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]

/-- For example `k` may be the algebraic numbers and the grid may consist of all roots of
unity. We interpolate over `K`, using the original grid embedded in `K`. -/
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx

variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn

lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Game
section

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

structure Game (L cost : ℝ) where
  defeated {K : Type} [Field K] [CharZero K] {p : Ports} (t r : ℝ) (M : Gate p K) : Prop
  mono {K : Type} [Field K] [CharZero K] {p : Ports} {t r t' r' : ℝ} {M : Gate p K} :
    t ≤ t' → r ≤ r' → defeated t' r' M → defeated t r M
  restrict {K : Type} [Field K] [CharZero K] {p q : Ports} {t r : ℝ} {M : Gate p K}
      (g : Restr p q K) :
    defeated t r M → defeated t r (g.act M)
  rank_add_move {K : Type} [Field K] [CharZero K] {p : Ports} {t r d : ℝ} {M X : Gate p K} :
    defeated t (r+d) M → LowRank d X → defeated t r (M + X)
  map_iff {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {p : Ports}
      (φ : K →+* K') {t r : ℝ} {M : Gate p K} :
    defeated (p := p) t r (M.map φ) ↔ defeated t r M
  of_mem_zcl {K : Type} [Field K] [CharZero K] {p : Ports} {t r : ℝ} {M : Gate p K} :
    M.asFn ∈ zcl (Gate.asFn '' {N | defeated t r N}) → defeated t r M
  step {p : Ports} {t t' r : ℝ} {M : Gate p qbar} (H P : Emb qbar → ℝ)
      (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
      (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
      (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
      (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
      (hstep : ∀ v : Emb qbar, 0 < P v →
        ∃ N : Gate p _, defeated t' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    defeated t r M

structure Defender (s : Target) extends Game s.L (s.R ^ 100) where
  terminal {K : Type} [Field K] [CharZero K] {p : Ports} {M : Gate p K} {t r : ℝ} :
    t ≤ 1 → r ≤ s.rankBudget → Seam s M → defeated t r M
  good {M : Gate s.ports ℂ} :
    defeated 0 0 M → MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ) → False

class SensorPrinciple : Prop where
  defender (s : Target) : s.Valid → Nonempty (Defender s)

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

theorem increase_ineq (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost')
    {H : Emb qbar → ℝ} (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) :
    cost * (L + mean qbar H) ≤ cost' * (L' + mean qbar H) :=
  mul_le_mul hc' (add_le_add_left hL' _) (add_nonneg hL (Emb.mean_nonneg hH hH₀)) (hc.trans hc')

/-- Same predicate with a weaker cost rule. -/
def increase (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost') :
    Game L' cost' where
  defeated := G.defeated
  mono := G.mono
  restrict := G.restrict
  rank_add_move := G.rank_add_move
  map_iff := G.map_iff
  of_mem_zcl := G.of_mem_zcl
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀
      ((increase_ineq hL hL' hc hc' hH hH₀).trans hcost)
      hheight hstep

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

theorem isClosed_defeated [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsClosed {M : Gate p K | G.defeated t r M} := by
  have hc : Continuous (Gate.asFn : Gate p K → _) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  convert (isClosed_zcl (Gate.asFn '' {M : Gate p K | G.defeated t r M})).preimage hc
  exact ⟨fun h => subset_zcl _ ⟨_, h, rfl⟩, G.of_mem_zcl⟩

section
variable {G}

theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

theorem defeated.map (h : G.defeated t r M) (φ : K →+* K') :
    G.defeated (p := p) t r (M.map φ) :=
  (G.map_iff φ).mpr h

theorem defeated.rank_add_move (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.rank_add_move (h.mono le_rfl hr) hx

/-- Absorb a low-rank error into the defeated gate. -/
theorem defeated.near {F : Type} [NormedField F] [CharZero F] {a : ℝ}
    {A B : Gate p F} (h : G.defeated t r' B) (he : Near d a A B) (hr : r + d ≤ r') :
    ∃ C : Gate p F, G.defeated t r C ∧ MatSmall a (A - C) := by
  rcases he with ⟨Y,hY,hS⟩
  exact ⟨_, h.rank_add_move hY hr, by rwa [← sub_sub]⟩

end

variable {σ : Type}
open MvPolynomial

theorem defeated_eval_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x))) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_grid A.asFn s hs ?_ y
  exact fun x hx => ⟨_,h x hx,rfl⟩

theorem defeated_eval₂_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x)))
    (φ : K →+* K') (y : σ → K') :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_map_grid φ A.asFn s hs ?_ y
  exact fun x hx => ⟨_,(h x hx).map φ,rfl⟩

/-- Transfer a polynomial family at once. For continuations `Near` a defeated gate,
use `defeated.near`. -/
theorem step_poly (A : Gate p (MvPolynomial σ qbar)) (H P : Emb qbar → ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
    (hheight : ∀ (v : Emb qbar) (x), (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : ∀ (v : Emb qbar), 0 < P v → ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p _, G.defeated t' r N ∧
         MatSmall (-P v) (A.map (eval₂Hom v.cHom x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.defeated_eval₂_of_grid A (fun _ => {u | IsOfFinOrder u}) (fun _ => infinite_roots qbar)
  intro x hx
  have he (v : Emb qbar) : (A.map (eval x)).map v.cHom =
      A.map (eval₂Hom v.cHom (v.cHom ∘ x)) :=
    Matrix.ext fun i j => (map_eval v.cHom x (A i j)).trans (eval_map _ _ _)
  have hn (v : Emb qbar) (i : σ) : ‖(v.cHom ∘ x) i‖ ≤ 1 :=
    le_of_eq (v.cHom.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one
  refine G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost (fun v => ?_) (fun v hv => ?_)
  · rw [he]; exact hheight v _ (hn v)
  · rw [he]; exact hstep v hv _ (hn v)

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower
section

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

/-- Coefficient expansion over subsets. -/
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← map_prod C, ← map_prod C,
    ← map_mul C, mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j

lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]

lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp

lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl

lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]

lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]

lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

/-- Pair a split power with an integral functional `f`. -/
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i

lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl

lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]

lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]

lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]

lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Vanishing to order strictly greater than `θ*n` at `a` in direction `b`. -/
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0

namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}

lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))

lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)

lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]

lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]

lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]

lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]

end PairVanishes
end SplitDot

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
section

/-!
# The tensor-price multiplicity obstruction

For arithmetic applications we want high-multiplicity vanishing with
controlled coefficient height. We obtain this at any fixed layout and
format, in all sufficiently high degrees.

The coefficients are indexed by words; they describe a homogeneous
polynomial, obtained by pairing against a tensor power. `PairVanishes`
asserts vanishing to order strictly greater than `θ*n` at an atom of
discount `g`, along a direction of price within `d` of the benchmark.
Even when the overhead `h` for pricing arbitrary tensors is very large,
the multiplicity ratio can be taken independent of `h`. It is the
*coefficient height bound* which grows with `h`.

This is a dual form of the meshes/truncations used in the arithmetic
transfer arguments in the target papers. The multiplicity obstruction
serves all six papers, in conjunction with product-formula iteration
for sensor certificates or the direct transfer criterion of
`TransferSpec` here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I X : Type}

/-- Algebraic-integer atom. `Cheap` will be a price bound, tested in all conjugates. -/
structure Atom (Cheap : (I → ℂ) → ℝ → Prop) (B p : ℝ) (T : I → qbar) : Prop where
  integral (i : I) : IsIntegral ℤ (T i)
  house (σ : qbar →+* ℂ) (i : I) : ‖σ (T i)‖ ≤ (2 : ℝ) ^ B
  cheap (σ : qbar →+* ℂ) : Cheap (σ ∘ T) p

/-- A lift from a raw format to a tensor format. Allows auxiliary
resources (such as catalysts); the lift reads a single entry at a time. -/
structure EntryLift (I X : Type) where
  row : X → I
  sign : X → ℤ
  bound (x : X) : |sign x| ≤ 1

def EntryLift.act (E : EntryLift I X) (T : I → ℂ) : X → ℂ :=
  fun x => E.sign x * T (E.row x)

/-- Arithmetic price obstruction, assembly node. Estimates use bits. -/
class Multiplicity : Prop where
  /-- Existence of a small integral separator for cheap atoms. Price is measured
  after the lift, if any. See also `exists_sep` for identity lift. -/
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : EntryLift I X} {Y : I → ℤ} {w : ℝ}
      (hY : IsTarget L (E.act fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, TP L (E.act T) (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b → PairVanishes f θ a b

theorem Multiplicity.exists_sep [Multiplicity] [Finite X] {L : Layout Plane X}
    {Y : X → ℤ} {w : ℝ}
    (hY : IsTarget L (fun x => Y x) w)
    (hwidth : Width L.supp 100)
    {B h g d θ : ℝ} (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
    (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
    (hexpensive : ∀ T, TP L T (w + h))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → X) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : X → qbar, Atom (TP L) B (w-g) a →
        Atom (TP L) B (w+d) b → PairVanishes f θ a b := by
  let E : EntryLift X X := ⟨id, fun _ => 1, by simp⟩
  have act (T) : E.act T = T := by funext; simp [E, EntryLift.act]
  simpa only [act] using
    Multiplicity.lift (E := E) (Y := Y) (w := w) (by rwa [act]) hwidth hB hX hX
      hg hgd hd hdh (fun _ => hexpensive _) hθ hθ' hrate

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
section

/-!
# Multiplicity obstruction with Laurent lifts

A generalization of `Multiplicity` to lifting maps with monomial
entries of possibly negative degree. The lift of the raw target
must involve only nonnegative degrees, with a shared-label tensor
as constant coefficient. Other tensors are priced via evaluation
after lifting.

We only need monomials here. This supports lifting constructions
using catalyst labels and degeneration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ

namespace LaurentLift

variable {I X : Type} (E : LaurentLift I X)

def eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)

def leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0

def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p

end LaurentLift

class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b

theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity] : Multiplicity := by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E' : LaurentLift I X := ⟨E, fun _ => 0⟩
  have lead (T) : E'.leading T = E.act T := by
    funext; simp [LaurentLift.leading, EntryLift.act, E']
  have price : E'.Price L = fun T => TP L (E.act T) := by
    have eq (t T) : E'.eval t T = E.act T := by
      funext; simp [LaurentLift.eval, EntryLift.act, E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero, fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.PowerSpan
section

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.

Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.
-/

section
namespace OAI.NumberTheory.Transcendence

section
variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

namespace Tensor

variable {ι K : Type} [Field K]

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh

end Tensor
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric
section

/-!
# Span compression for symmetric tensors; Zariski price lemma

Tensors here are just arrays of coefficients indexed by words. We need
the usual facts on symmetric tensors (invariants, not coinvariants):
dimension grows polynomially with degree, and they are spanned by pure
powers over an infinite field.

This gives span compression, and the Zariski price lemma via the block
criterion. We use the Zariski power-span argument from the November
release of OpenAI, and the same histogram idea as in
`OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean`, here for general
symmetric tensors (not necessarily presented as combinations of pure powers).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)

theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'

section Linear
variable [Field K]

def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) := {
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl, add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
}

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le

open MvPolynomial

theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]

end Linear

open Filter

variable [Finite I]

/-- Span compression at arbitrarily small rate. -/
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk

variable {S : Type} [Dist S]

/-- A uniform price bound for the span of a family of cheap symmetric
tensors (possibly priced after a linear map). -/
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp

/-- Price sublevels are Zariski closed. -/
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]

end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
section

/-!
# Specialization and elementary size bounds for split powers

In particular for families of pairs polynomial in parameters, vanishing can be checked
on an infinite grid (e.g., roots of unity), and propagated by Zariski closure.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type*} {n : ℕ}

namespace PairVanishes

variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial

lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj

lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha

lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb

lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj

lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h

lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx

end PairVanishes

open Finset

lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)

lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _

/-! ## Polynomial identities -/

open Polynomial

variable [Finite I]

section
variable {R : Type*} [CommRing R]

lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]

lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]

lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]

/-- Tilting the line of vanishing towards the radial direction. -/
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl

/-- Expansion also in the direction argument. -/
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]

end

/-- Prepare to translate by `e` using the vanishing hypothesis along `b+t*e`. -/
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.GateAPI
section

/-! # Gate utilities and core multiplicity interface

Including:

* A restriction of a fixed gate can always be effected also by sparse matrices
  (as a function of only the **output** gate format size). In particular one can
  witness failure of polynomial identities on the orbit by sparse short
  parameters, independent of input size.
* Restriction preserves cell decompositions and low-rank corrections.
* Size estimates don't use catalyst budget in `Valid`.
* `Core` interface: a small integer high-multiplicity separator against the
  ideal gate for seams (including rank corrections). Used to build the
  arithmetic sensor.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

namespace Restr
open Matrix

variable {α β K : Type} {p q : Ports}

def Sparse [Zero K] (d : ℕ) (A : Matrix α β K) : Prop :=
  ∃ s : Finset (α × β), s.card ≤ d ∧ ∀ i j, (i, j) ∉ s → A i j = 0

theorem Sparse.map [Zero K] {L : Type} [Zero L] {d : ℕ} {A : Matrix α β K}
    (h : Sparse d A) {f : K → L} (hf : f 0 = 0) : Sparse d (A.map f) :=
  let ⟨s, hs, h⟩ := h
  ⟨s, hs, fun i j hij => by rw [Matrix.map_apply, h i j hij, hf]⟩

structure AllSparse [Zero K] (d : ℕ) (g : Restr p q K) : Prop where
  a : Sparse d g.a
  w : Sparse d g.w
  c : Sparse d g.c
  b : Sparse d g.b

section

variable [Field K]

theorem exists_sparse [Fintype α] [Fintype β] (F : Matrix α β K → Gate q K)
    (hadd : ∀ x y, F (x+y) = F x + F y)
    (hs : ∀ (c : K) x, F (c • x) = c • F x)
    (A : Matrix α β K) :
    ∃ B, F B = F A ∧ Sparse (Fintype.card q.Index) B := by
  classical
  let f : Matrix α β K →ₗ[K] Gate q K := ⟨⟨F, hadd⟩, hs⟩
  let e (i : α × β) := Matrix.single i.1 i.2 (A i.1 i.2)
  have he : ∑ i, e i = A := by
    rw [Fintype.sum_prod_type]
    exact (matrix_eq_sum_single A).symm
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K (f ∘ e)
  let := Fintype.ofInjective a ha
  have h : f A ∈ Submodule.span K (Set.range ((f ∘ e) ∘ a)) := by
    rw [hspan, ← he, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨∑ i, c i • e (a i), ?_, Finset.univ.image a, ?_, ?_⟩
  · change f _ = f A
    simp only [map_sum, map_smul]
    exact hc
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    simpa [Gate, Module.finrank_matrix, Ports.Index] using hli.fintype_card_le_finrank
  · intro i j hij
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Matrix.smul_apply]
    suffices e (a k) i j = 0 by rw [this, smul_zero]
    unfold e
    rw [Matrix.single_apply, ite_eq_right]
    exact fun h => hij (Finset.mem_image.mpr ⟨k, hk, Prod.ext h.1 h.2⟩)

theorem exists_allSparse (g : Restr p q K) (M : Gate p K) :
    ∃ k : Restr p q K, k.act M = g.act M ∧ AllSparse (Fintype.card q.Index) k := by
  obtain ⟨a, w, c, b⟩ := g
  have ha := exists_sparse (q := q) (fun z => act ⟨z, w, c, b⟩ M)
  obtain ⟨a', ea, sa⟩ := ha (by simp [act, kronecker, add_kronecker, Matrix.mul_add])
    (by simp [act, kronecker, smul_kronecker]) a
  have hw := exists_sparse (q := q) (fun z => act ⟨a', z, c, b⟩ M)
  obtain ⟨w', ew, sw⟩ := hw (by simp [act, kronecker, kronecker_add, Matrix.mul_add])
    (by simp [act, kronecker, kronecker_smul]) w
  have hc := exists_sparse (q := q) (fun z => act ⟨a', w', z, b⟩ M)
  obtain ⟨c', ec, sc⟩ := hc (by simp [act, kronecker, add_kronecker, Matrix.add_mul])
    (by simp [act, kronecker, smul_kronecker]) c
  have hb := exists_sparse (q := q) (fun z => act ⟨a', w', c', z⟩ M)
  obtain ⟨b', eb, sb⟩ := hb (by simp [act, kronecker, kronecker_add, Matrix.add_mul])
    (by simp [act, kronecker, kronecker_smul]) b
  exact ⟨⟨a', w', c', b'⟩, eb.trans (ec.trans (ew.trans ea)), sa, sw, sc, sb⟩

end

variable {γ δ : Type} {d d' : ℕ} {A : Matrix α β K}

theorem Sparse.transpose [Zero K] (h : Sparse d A) : Sparse d Aᵀ := by
  classical
  rcases h with ⟨s, hs, h⟩
  refine ⟨s.image Prod.swap, Finset.card_image_le.trans hs, fun i j hij =>
    h j i fun hji => hij ?_⟩
  exact Finset.mem_image.mpr ⟨_, hji, rfl⟩

theorem Sparse.kronecker [Semiring K] (h : Sparse d A)
    {B : Matrix γ δ K} (h' : Sparse d' B) :
    Sparse (d*d') (A.kronecker B) := by
  classical
  rcases h with ⟨s, hs, h⟩
  rcases h' with ⟨s', hs', h'⟩
  refine ⟨(s ×ˢ s').image fun z =>
    ((z.1.1, z.2.1), (z.1.2, z.2.2)), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs hs'
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  change A i j * B k l = 0
  by_cases ha : (i, j) ∈ s
  · refine mul_eq_zero_of_right _ (h' k l fun hb => hij ?_)
    exact Finset.mem_image.mpr ⟨((i, j), (k, l)), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · rw [h i j ha, zero_mul]

theorem Sparse.exists_rows [Zero K] (h : Sparse d A) :
    ∃ s : Finset α, s.card ≤ d ∧ ∀ i ∉ s, ∀ j, A i j = 0 := by
  classical
  rcases h with ⟨s, hs, h⟩
  exact ⟨s.image Prod.fst, Finset.card_image_le.trans hs,
    fun i hi j => h i j fun hij => hi (Finset.mem_image.mpr ⟨_, hij, rfl⟩)⟩

end Restr

open MatrixApprox
variable {p q r : Ports} {K L : Type} {s : Target}

/-! ## Restricting gates -/

namespace Restr

def map (g : Restr p q K) (f : K → L) : Restr p q L :=
  ⟨g.a.map f, g.w.map f, g.c.map f, g.b.map f⟩

theorem AllSparse.map [Zero K] [Zero L] {d : ℕ} {g : Restr p q K}
    (h : AllSparse d g) {f : K → L} (hf : f 0 = 0) : AllSparse d (g.map f) :=
  ⟨h.a.map hf, h.w.map hf, h.c.map hf, h.b.map hf⟩

open Classical in
noncomputable def id (p : Ports) (K : Type) [Zero K] [One K] : Restr p p K :=
  ⟨1, 1, 1, 1⟩

section
variable [Semiring K]

@[simp] 
theorem id_act (M : Gate p K) : (id p K).act M = M := by
  classical
  simp [id, act, Matrix.kronecker]

def comp (g : Restr q r K) (h : Restr p q K) : Restr p r K :=
  ⟨h.a * g.a, h.w * g.w, g.c * h.c, g.b * h.b⟩

@[simp] 
theorem act_zero (g : Restr p q K) : g.act 0 = 0 := by simp [act]

theorem act_add (g : Restr p q K) (M N : Gate p K) :
    g.act (M+N) = g.act M + g.act N := by
  simp [act, Matrix.mul_add, Matrix.add_mul]

theorem act_sum {ι : Type*} (g : Restr p q K) (s : Finset ι) (M : ι → Gate p K) :
    g.act (∑ i ∈ s, M i) = ∑ i ∈ s, g.act (M i) := by
  simp [act, Matrix.mul_sum, Matrix.sum_mul]

theorem act_map [Semiring L] (g : Restr p q K) (M : Gate p K) (f : K →+* L) :
    (g.act M).map f = (g.map f).act (M.map f) := by
  ext
  simp [act, map, Matrix.mul_apply]

end

theorem act_sub [Ring K] (g : Restr p q K) (M N : Gate p K) :
    g.act (M-N) = g.act M - g.act N := by simp [act, Matrix.mul_sub, Matrix.sub_mul]

theorem act_lowRank [Field K] (g : Restr p q K) {M : Gate p K} {d : ℝ} (h : LowRank d M) :
    LowRank d (g.act M) :=
  (h.mul_left _).mul_right _

theorem comp_act [CommSemiring K] (g : Restr q r K) (h : Restr p q K) (M : Gate p K) :
    (g.comp h).act M = g.act (h.act M) := by
  simp [act, comp, Matrix.kronecker, Matrix.mul_kronecker_mul, Matrix.mul_assoc]

theorem act_smul [CommSemiring K] (g : Restr p q K) (c : K) (M : Gate p K) :
    g.act (c • M) = c • g.act M := by simp [act]

end Restr

/-! ## Cell realizations as data -/

structure CellData (p : Ports) (u : CellShape) (K : Type) where
  a : p.A → u.P → u.U → K
  c : p.C → u.P → u.U → K
  d : u.P → u.P → u.V → K
  e : p.B → p.W → u.U → u.U → u.V → K

variable {u : CellShape}

namespace CellData

def map (d : CellData p u K) (f : K → L) : CellData p u L where
  a a i x := f (d.a a i x)
  c c j y := f (d.c c j y)
  d i j v := f (d.d i j v)
  e b w x y v := f (d.e b w x y v)

def term [Mul K] (d : CellData p u K) (i j : u.P) (x y : u.U) (v : u.V) :
    Gate p K :=
  Matrix.of fun (c, b) (a, w) => d.a a i x * d.c c j y * d.d i j v * d.e b w x y v

def matrix [Semiring K] (d : CellData p u K) : Gate p K :=
  ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.term i j x y v

theorem matrix_apply [Semiring K] (d : CellData p u K) (c b a w) :
    d.matrix (c, b) (a, w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.a a i x * d.c c j y * d.d i j v * d.e b w x y v := by
  simp only [matrix, Matrix.sum_apply, term, Matrix.of_apply]

theorem matrix_cell [Semiring K] (d : CellData p u K) : IsCell u d.matrix :=
  ⟨_, _, _, _, d.matrix_apply⟩

theorem matrix_map [Semiring K] [Semiring L] (d : CellData p u K) (f : K →+* L) :
    d.matrix.map f = (d.map f).matrix := by
  apply Matrix.ext
  rintro ⟨c, b⟩ ⟨a, w⟩
  simp [matrix_apply, map]

variable [CommSemiring K]

def restrict (d : CellData p u K) (g : Restr p q K) : CellData q u K where
  a a i x := ∑ t, g.a t a * d.a t i x
  c c j y := ∑ t, g.c c t * d.c t j y
  d := d.d
  e b w x y v := ∑ t, ∑ k, g.w t w * g.b b k * d.e k t x y v

theorem term_restrict (d : CellData p u K) (g : Restr p q K) (i j x y v) :
    g.act (d.term i j x y v) = (d.restrict g).term i j x y v := by
  apply Matrix.ext
  rintro ⟨c, b⟩ ⟨a, w⟩
  simp only [Restr.act, term, restrict, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem matrix_restrict (d : CellData p u K) (g : Restr p q K) :
    g.act d.matrix = (d.restrict g).matrix := by
  simp only [matrix, Restr.act_sum, term_restrict]

end CellData

theorem IsCell.exists_data [Semiring K] {M : Gate p K} (h : IsCell u M) :
    ∃ d : CellData p u K, M = d.matrix := by
  obtain ⟨a, c, d, e, h⟩ := h
  refine ⟨⟨a, c, d, e⟩, Matrix.ext ?_⟩
  rintro ⟨_, _⟩ ⟨_, _⟩
  rw [CellData.matrix_apply, h]

theorem IsCell.act [CommSemiring K] {M : Gate p K} (h : IsCell u M) (g : Restr p q K) :
    IsCell u (g.act M) := by
  obtain ⟨d, rfl⟩ := h.exists_data
  rw [CellData.matrix_restrict]
  exact CellData.matrix_cell _

theorem IsCell.map [Semiring K] [Semiring L] {M : Gate p K} (h : IsCell u M) (f : K →+* L) :
    IsCell (p := p) u (M.map f) := by
  obtain ⟨d, rfl⟩ := h.exists_data
  rw [CellData.matrix_map]
  exact CellData.matrix_cell _

theorem Seam.act [CommSemiring K] {M : Gate p K} (h : Seam s M) (g : Restr p q K) :
    Seam s (g.act M) := by
  obtain ⟨ι, inst, u, N, hu, hN, rfl⟩ := h
  exact ⟨ι, inst, u, _, hu, fun i => (hN i).act g, g.act_sum _ N⟩

theorem Seam.map [Semiring K] [Semiring L] {M : Gate p K} (h : Seam s M) (f : K →+* L) :
    Seam (p := p) s (M.map f) := by
  obtain ⟨ι, inst, u, N, hu, hN, rfl⟩ := h
  refine ⟨ι, inst, u, _, hu, fun i => (hN i).map f, ?_⟩
  ext; simp [Matrix.sum_apply]

namespace Target
/-! ## Sizing -/

/-- Variant of `Valid` omitting the catalyst budget. -/
structure Admissible (t : Target) : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L

theorem Valid.admissible (h : s.Valid) : s.Admissible :=
  { h with }

variable (s) in
theorem map_ideal [Semiring K] [Semiring L] (f : K →+* L) :
    (s.ideal K).map f = s.ideal L := by
  classical
  ext
  simp [ideal, apply_ite f]

variable (s)

theorem bits_I : bits s.I = s.bitI := bits_eq _
theorem bitI_nonneg : 0 ≤ s.bitI := s.bits_I ▸ bits_nonneg _

theorem bits_X : bits s.X = s.bitX := bits_eq _
theorem bitX_nonneg : 0 ≤ s.bitX := s.bits_X ▸ bits_nonneg _

theorem bits_Y : bits s.Y = s.bitY := bits_eq _
theorem bitY_nonneg : 0 ≤ s.bitY := s.bits_Y ▸ bits_nonneg _

theorem bits_Z : bits s.Z = s.bitZ := bits_eq _
theorem bitZ_nonneg : 0 ≤ s.bitZ := s.bits_Z ▸ bits_nonneg _

theorem bits_W_le : bits s.ports.W ≤ s.M := by
  cases isEmpty_or_nonempty s.X <;> cases isEmpty_or_nonempty s.Y
  all_goals try rw [bits_subsingleton]; exact add_nonneg s.bitX_nonneg s.bitY_nonneg
  simpa [ports, s.bits_X, s.bits_Y, M] using (bits_prod s.X s.Y).le

theorem M_nonneg : 0 ≤ s.M := add_nonneg s.bitX_nonneg s.bitY_nonneg
theorem M_le_N : s.M ≤ s.N := le_add_of_nonneg_left s.bitI_nonneg

namespace Admissible
variable {s} (h : s.Admissible)
include h

theorem z : Nonempty s.Z :=
  h.read.elim fun x => ⟨s.add x x⟩

theorem R_ge : 10 ≤ s.R := h.slack.trans h.slack_le
theorem R_pos : 0 < s.R := lt_of_lt_of_le (by norm_num) h.R_ge
theorem L_ge : 10 ≤ s.L := h.R_ge.trans h.excess_le
theorem L_pos : 0 < s.L := lt_of_lt_of_le (by norm_num) h.L_ge
theorem C_le_L : s.C ≤ s.L := h.slack_le.trans h.excess_le
theorem M_le_L : s.M ≤ s.L := s.M_le_N.trans h.state

theorem index : Nonempty s.ports.Index := by
  have := h.idle
  have := h.read
  have := h.swap
  have := h.z
  infer_instance

theorem bit_W : bits s.ports.W = s.M := by
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_X, s.bits_Y, M]

theorem bit_A : bits s.ports.A = s.N := by
  have := h.idle
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_I, s.bits_X, s.bits_Y, M, N]

theorem bit_C : bits s.ports.C = s.N := h.bit_A

theorem bit_B : bits s.ports.B ≤ s.M + s.C := by
  have := h.z
  have := h.swap
  simp only [bits_prod, s.bits_Z, s.bits_Y, M]
  linarith [h.expansion]

theorem card_columns :
    (Fintype.card (s.ports.A × s.ports.W) : ℝ) ≤ (2:ℝ) ^ (2*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  rw [← bits_le_iff, bits_prod, h.bit_A, h.bit_W]
  linarith [h.state, h.M_le_L]

theorem card_index :
    (Fintype.card s.ports.Index : ℝ) ≤ (2:ℝ) ^ (5*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  have := h.z
  rw [← bits_le_iff]
  unfold Ports.Index
  rw [bits_prod, bits_prod, bits_prod s.ports.A s.ports.W, h.bit_C, h.bit_W]
  linarith [h.state, h.M_le_L, h.C_le_L, h.bit_B]

theorem cells_le : s.ν + 2*s.τ ≤ s.bitX + 2*s.bitY := by
  have hpos : 0 < s.bitX + 2*s.bitY - s.ν - 2*s.τ :=
    pos_of_mul_pos_right ((by linarith [h.slack] : 0 < 1000*s.C).trans_le h.gap) h.slope_pos.le
  linarith

theorem R_large : 5000 ≤ s.R := by
  calc
    5000 ≤ 1000*s.C / 2 := by linarith [h.slack]
    _ ≤ s.γ * (s.bitX + 2*s.bitY - s.ν - 2*s.τ) / 2 := by linarith [h.gap]
    _ ≤ s.γ * s.M := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by
        unfold M; linarith [s.bitX_nonneg, h.cells, h.slants]) h.slope_pos.le
    _ ≤ _ := h.excess

end Admissible
end Target

open OAI.NumberTheory.Transcendence.Tensor.Dual in
/-- Core multiplicity obstruction, the input to the arithmetic recurrence. -/
def Core (s : Target) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ f : (Fin n → s.ports.Index) → ℤ,
    (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (s.R ^ 20 * s.L * n)) ∧
    splitDot f 0 (s.ideal ℤ).asFn (s.ideal ℤ).asFn ≠ 0 ∧
    ∀ {K : Type} [Field K] [CharZero K] (M X B : Gate s.ports K),
      Seam s M → LowRank s.rankBudget X →
        PairVanishes f (1 / s.R ^ 5) (Gate.asFn (M + X)) B.asFn

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation

/-! # Interpolating from roots of unity -/

variable {K I : Type}

abbrev Poly (K : Type) := MvPolynomial K ℤ

open MvPolynomial

/-- The complex specializations we test. -/
def Torus (φ : Poly K →+* ℂ) : Prop :=
  ∀ k, ‖φ (X k)‖ = 1

/-- Recover entries over K. -/
def specialize (K : Type) [CommRing K] : Poly K →+* K :=
  eval₂Hom (Int.castRingHom K) id

theorem specialize_X [CommRing K] (k : K) : specialize K (X k) = k := by
  simp [specialize]

variable {Price : (I → ℂ) → ℝ → Prop} {B p q : ℝ}

def ProbeOK (Price : (I → ℂ) → ℝ → Prop) (B p : ℝ)
    (a : I → Poly K) : Prop :=
  ∀ φ : Poly K →+* ℂ, Torus φ →
    (∀ i, ‖φ (a i)‖ ≤ (2:ℝ)^B) ∧ Price (φ ∘ a) p

theorem ProbeOK.atom {a : I → Poly K} (h : ProbeOK Price B p a)
    (x : K → qbar) (hx : ∀ k, IsOfFinOrder (x k)) :
    Atom Price B p (eval₂Hom (Int.castRingHom qbar) x ∘ a) := by
  let f := eval₂Hom (Int.castRingHom qbar) x
  have torus (σ : qbar →+* ℂ) : Torus (σ.comp f) := by
    intro k
    simpa [f] using (σ.toMonoidHom.isOfFinOrder (hx k)).norm_eq_one
  refine ⟨?_, fun σ => (h _ (torus σ)).1, fun σ => (h _ (torus σ)).2⟩
  intro i
  change IsIntegral ℤ (f (a i))
  induction a i using MvPolynomial.induction_on with
  | C z => simpa [f] using! (isIntegral_intCast (B := qbar) z)
  | add _ _ i j => rw [map_add]; exact i.add j
  | mul_X _ k i =>
      rw [map_mul]
      exact i.mul (by simpa [f] using! isIntegral_root (hx k))

theorem interpolate [Finite I] [CommRing K]
    {n : ℕ} {f : (Fin n → I) → ℤ} {θ : ℝ}
    (h : ∀ a b, Atom Price B p a → Atom Price B q b → PairVanishes f θ a b)
    {a b : I → Poly K} (ha : ProbeOK Price B p a) (hb : ProbeOK Price B q b) :
    PairVanishes f θ (specialize K ∘ a) (specialize K ∘ b) := by
  suffices PairVanishes f θ a b from this.map _
  exact PairVanishes.of_roots_map (Int.castRingHom qbar) Int.cast_injective
    (fun x hx => h _ _ (ha.atom x hx) (hb.atom x hx))

end OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation

end
end
end

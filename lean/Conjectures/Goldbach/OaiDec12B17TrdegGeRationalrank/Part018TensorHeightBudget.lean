import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part046Adic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part064Multiplicity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part081Pivot
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part002ConcentrationSpec
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part003IntegralInterpolation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.UltrametricMatrix
section

/-!
# Matrix bounds over ultrametric fields

Matrices with unit-norm diagonal and smaller off-diagonal entries preserve
the supremum norm. The entry conditions are stable under tensor powers.
-/

namespace OAI.Analysis

open IsUltrametricDist

variable {J K : Type*} [NormedField K]

/-- The diagonal entries have norm one and the off-diagonal entries have norm less than one. -/
structure IsNearDiagonal (M : J → J → K) : Prop where
  diag j : ‖M j j‖ = 1
  off {j k} : j ≠ k → ‖M j k‖ < 1

namespace IsNearDiagonal

variable {M : J → J → K}

lemma norm_entry_le_one (h : IsNearDiagonal M) (j k : J) : ‖M j k‖ ≤ 1 := by
  rcases eq_or_ne j k with rfl|ne
  · exact (h.diag _).le
  exact (h.off ne).le

lemma tensorPower {I : Type*} [Fintype I] (h : IsNearDiagonal M) :
    IsNearDiagonal (fun j k : I → J => ∏ i, M (j i) (k i)) where
  diag j := by simp [norm_prod, h.diag]
  off {j k} ne := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [norm_prod]
    refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
      (fun _ _ => norm_nonneg _) (fun _ _ _ => h.norm_entry_le_one _ _)).trans_lt ?_
    rw [Finset.prod_singleton]
    exact h.off hi

open Finset in
lemma norm_coeff_le_one [Fintype J] [IsUltrametricDist K] (h : IsNearDiagonal M) {c : J → K}
    (hb : ∀ j, ‖∑ k, c k * M j k‖ ≤ 1) (j₀ : J) : ‖c j₀‖ ≤ 1 := by
  classical
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => ‖c j‖)
  refine (hj j₀).trans ?_
  by_contra hnle
  have big := lt_of_not_ge hnle
  replace hb := (hb j).trans_lt big
  let d k := c k * M j k
  have di : ‖d j‖ = ‖c j‖ := by simp [d, h.diag]
  change ‖∑ k, d k‖ < ‖c j‖ at hb
  rw [← add_sum_erase _ _ (mem_univ j)] at hb
  have sm : ‖∑ k ∈ univ.erase j, d k‖ < ‖d j‖ := by
    rw [di]
    rcases (univ.erase j).eq_empty_or_nonempty with he|hn
    · simpa [he] using zero_lt_one.trans big
    obtain ⟨k,hk,b⟩ := exists_norm_finsetSum_le_of_nonempty hn d
    refine b.trans_lt ?_
    simp only [d, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hj k) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (zero_lt_one.trans big) (h.off (mem_erase.mp hk).1.symm))
  rw [norm_add_eq_max_of_norm_ne_norm sm.ne', max_eq_left sm.le, di] at hb
  exact lt_irrefl _ hb

end IsNearDiagonal

end OAI.Analysis

end

-- OAI.Analysis.BoundedBasis
section

/-!
# Bases in bounded subsets of normed spaces

Over a complete normed field, choosing a basis whose determinant is
within a factor of two of its supremum gives uniformly bounded coordinate
functions on the set. No compactness or attainment of the supremum is required.
-/

namespace OAI.Analysis

open Bornology Module

section

variable {I K E : Type*} [Fintype I] [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E]

/-- A bounded set containing a basis also contains a basis for which the
coordinates of every element of the set have norm at most two. -/
theorem exists_basis_norm_repr_le_two {s : Set E} (hs : IsBounded s)
    (b : Basis I K E) (hb : ∀ i, b i ∈ s) :
    ∃ a : Basis I K E, (∀ i, a i ∈ s) ∧ ∀ x ∈ s, ∀ i, ‖a.repr x i‖ ≤ 2 := by
  classical
  let D (v) := ‖b.det v‖
  let t := Set.univ.pi (fun _ : I => s)
  have ht : BddAbove (D '' t) := by
    let M : ContinuousMultilinearMap K (fun _ : I => E) K :=
      ⟨b.det.toMultilinearMap, b.continuous_toMatrix.matrix_det⟩
    obtain ⟨C,hC⟩ := hs.exists_norm_le
    refine ⟨‖M‖ * ∏ _ : I, C, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact M.le_opNorm_mul_prod_of_le fun i => hC _ (hv i trivial)
  have h1 : 1 ∈ D '' t := ⟨b, fun i _ => hb i, by simp [D,Basis.det_self]⟩
  have hp : 0 < sSup (D '' t) := zero_lt_one.trans_le (le_csSup ht h1)
  obtain ⟨_, ⟨v,hv,rfl⟩, hd⟩ := exists_lt_of_lt_csSup ⟨_, h1⟩ (half_lt_self hp)
  have pos := (half_pos hp).trans hd
  obtain ⟨a,rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b (norm_pos_iff.mp pos)
  refine ⟨a, fun i => hv i trivial, fun x hx i => ?_⟩
  have h : Function.update (⇑a) i x ∈ t := by
    intro j _
    by_cases h : j = i
    · simpa [h]
    simpa [h] using hv j trivial
  refine le_of_mul_le_mul_left ?_ pos
  refine le_trans ?_ ((le_csSup ht ⟨_,h,rfl⟩).trans (by linarith only [hd]))
  unfold D
  conv_rhs => rw [b.det.eq_smul_basis_det a]
  simp [OAI.NumberTheory.Transcendence.Arith.Gauge.det_update]

end

universe u v

/-- A bounded set of vectors has a spanning subfamily with dual rows and
representations by coefficients of norm at most two. -/
theorem exists_spanning_family_norm_coeff_le_two {I : Type u} [Fintype I]
    {K : Type v} [NontriviallyNormedField K] [CompleteSpace K] {s : Set (I → K)}
    (hs : IsBounded s) :
    ∃ (J : Type (max u v)) (_ : DecidableEq J) (_ : Fintype J), Fintype.card J ≤ finrank K (I → K) ∧
    ∃ x : J → (I → K), (∀ j, x j ∈ s) ∧
      (∀ j : J, ∃ r, ∀ k, r ⬝ᵥ x k = if j = k then 1 else 0) ∧
      ∀ y ∈ s, ∃ c : J → K, (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • x j = y := by
  classical
  obtain ⟨u, hu, eq, hi⟩ := exists_linearIndependent K s
  have := hi.finite
  let := Fintype.ofFinite u
  let V := Submodule.span K (Set.range (Subtype.val : u → (I → K)))
  have hb : IsBounded ((Subtype.val : V → (I → K)) ⁻¹' s) := by
    rw [Metric.isBounded_iff] at *
    exact hs.imp fun _ h => fun _ hx _ hy => h hx hy
  obtain ⟨a,ha,bd⟩ := exists_basis_norm_repr_le_two hb (Basis.span hi)
    (fun i => by rw [Basis.span_apply]; exact hu i.property)
  refine ⟨_, inferInstance, _, hi.fintype_card_le_finrank, fun j => a j, ha, ?_, fun y hy => ?_⟩
  · intro j
    obtain ⟨g,hg⟩ := (a.coord j).exists_extend
    refine ⟨fun i => g (fun j => if i = j then 1 else 0), fun k => ?_⟩
    rw [dotProduct_comm]
    refine (g.pi_apply_eq_sum_univ (a k)).symm.trans ?_
    change (g ∘ₗ V.subtype) (a k) = _
    rw [hg]
    simp [Finsupp.single_apply, eq_comm]
  let z : V := ⟨y, by simpa [V, eq] using Submodule.subset_span (R := K) hy⟩
  refine ⟨_, bd z hy, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (a.sum_repr z)

end OAI.Analysis

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalApproximation
section

/-
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
This file was modified.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Polynomial IntermediateField Arith Arith.Local ProductFormula
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-- Algebraic and at most one at unpaid places. -/
def away (p : ℕ) : Subring ℂ := {
  carrier := {x | IsAlgebraic ℚ x ∧ ∀ v : AwayFinitePlace p, v.val.abv x ≤ 1}
  zero_mem' := ⟨isAlgebraic_zero, fun v => by simp⟩
  one_mem' := ⟨isAlgebraic_one, fun v => by simp⟩
  , add_mem' hx hy := ⟨hx.1.add hy.1, fun v =>
    (v.val.nonarch _ _).trans (max_le (hx.2 _) (hy.2 _))⟩
  neg_mem' hx := ⟨hx.1.neg, fun v => by rw [AbsoluteValue.map_neg]; exact hx.2 v⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1, fun v => by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.val.abv.nonneg _) (hx.2 _)).trans (hy.2 _)⟩ }

omit [Fact p.Prime] in
lemma away_of_integral {x : ℂ} (hx : IsIntegral ℤ x) : x ∈ away p :=
  ⟨hx.tower_top.isAlgebraic, fun v => abv_le_one_of_isIntegral v.val.nonarch hx⟩

omit [Fact p.Prime] in
private lemma inv_away : (p : ℂ)⁻¹ ∈ away p :=
  ⟨(natCast_mem (away p) p).1.inv, fun v => by rw [map_inv₀, v.property, inv_one]⟩

/-- Conjugate roots over Qp can be exchanged isometrically. -/
private lemma cp_move {u v : ℂ_[p]} (hu : IsIntegral ℚ_[p] u)
    (h : IsConjRoot ℚ_[p] u v) :
    ∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) ∧ g u = v := by
  let i := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  have lift {z : ℂ_[p]} (hz : IsIntegral ℚ_[p] z) : ∃ y, i y = z := by
    have mem : z ∈ algebraicClosure (Qpbar p) ℂ_[p] :=
      mem_algebraicClosure_iff.mpr hz.tower_top.isAlgebraic
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ..)] at mem
    exact mem
  obtain ⟨a,rfl⟩ := lift hu
  obtain ⟨b,rfl⟩ := lift (h.isIntegral hu)
  have h' : IsConjRoot ℚ_[p] a b := by
    simpa only [IsConjRoot, minpoly.algHom_eq i i.injective] using h
  obtain ⟨g,hg⟩ := isConjRoot_iff_exists_algEquiv.mp h'.symm
  refine ⟨MulSemiringAction.toAlgEquiv ℚ ℂ_[p] g, norm_smul_cp g, ?_⟩
  rw [← hg]
  exact (algebraMap_gqp_apply _ _).symm

private lemma qp_mem_closure (S : Subring ℂ_[p]) (hs : (p : ℂ_[p])⁻¹ ∈ S)
    (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
  have zp (z : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] z ∈ S.topologicalClosure := by
    refine PadicInt.denseRange_natCast.induction_on z ?_ ?_
    · exact S.isClosed_topologicalClosure.preimage
        ((continuous_algebraMap ..).comp (continuous_algebraMap ℤ_[p] ℚ_[p]))
    · intro n
      rw [PadicInt.coe_natCast, map_natCast]
      exact natCast_mem _ _
  have small : Filter.Tendsto (fun n : ℕ => ‖(p : ℚ_[p]) ^ n * x‖)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul, norm_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const x).norm
  obtain ⟨n, hn⟩ := (small.eventually (ge_mem_nhds zero_lt_one)).exists
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero n hp) x, ← inv_pow, map_mul,
    map_pow, map_inv₀, map_natCast]
  exact mul_mem (pow_mem (S.le_topologicalClosure hs) _) (zp ⟨_,hn⟩)

private lemma adjoin_mem_closure (S : Subring ℂ_[p]) (hs : (p : ℂ_[p])⁻¹ ∈ S)
    {u : ℂ_[p]} (hu : IsIntegral ℚ_[p] u) (h : u ∈ S)
    {x : ℂ_[p]} (hx : x ∈ ℚ_[p]⟮u⟯) : x ∈ S.topologicalClosure := by
  let A : Subalgebra ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with algebraMap_mem' := qp_mem_closure S hs }
  have le : ℚ_[p]⟮u⟯.toSubalgebra ≤ A := by
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hu.isAlgebraic]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (S.le_topologicalClosure h))
  exact le hx

/-- Simultaneous isometric control of all conjugates,
while approximating at a fixed place. -/
lemma approximate (π : PadicAlgEquiv p) {I : Type} [Finite I]
    (U : Set (I → ℂ_[p])) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ R : I → ℂ, π ∘ R ∈ U ∧ (∀ i, R i ∈ away p) ∧
      ∀ σ : PadicAlgEquiv p, ∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p],
        (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ i, σ (R i) = g (π (R i)) := by
  -- First approximation by algebraic elements over Qp.
  let ι := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  have dense : DenseRange (Pi.map fun _ : I => ι) :=
    DenseRange.piMap (fun _ => UniformSpace.Completion.denseRange_coe)
  obtain ⟨a, ha⟩ := dense.exists_mem_open ho hne
  have alg : ∀ x ∈ Set.range (ι ∘ a), IsAlgebraic ℚ_[p] x := by
    rintro _ ⟨i,rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (a i)).algHom ι
  obtain ⟨u,F,_,_,hF,Fmin,contains⟩ :=
    OAI.NumberTheory.Padics.exists_integral_generator _ (Set.finite_range _) alg
  have root : aeval u F = 0 := by
    rw [← aeval_map_algebraMap ℚ_[p], Fmin, minpoly.aeval]
  have int : IsIntegral ℤ u := ⟨F,hF,root⟩
  have local_int : IsIntegral ℚ_[p] u := int.tower_top
  -- Second approximation in Z[1/p,u].
  let S := Subring.closure {u, (p : ℂ_[p])⁻¹}
  have cl : ι ∘ a ∈ closure (Set.univ.pi fun _ : I => (S : Set ℂ_[p])) := by
    rw [closure_pi_set]
    intro i _
    exact adjoin_mem_closure S (Subring.subset_closure (by simp)) local_int
      (Subring.subset_closure (by simp)) (contains _ (Set.mem_range_self i))
  obtain ⟨r,hr,hrS⟩ := mem_closure_iff.mp cl U ho ha
  refine ⟨π.symm ∘ r, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, AlgEquiv.apply_symm_apply]
  · have le : S ≤ (away p).comap π.symm := by
      refine Subring.closure_le.mpr ?_
      rintro x (rfl|rfl)
      · exact away_of_integral (int.map (π.symm.toAlgHom.restrictScalars ℤ))
      · change π.symm ((p : ℂ_[p])⁻¹) ∈ away p
        rw [map_inv₀, map_natCast]
        exact inv_away
    exact fun i => le (hrS i (Set.mem_univ i))
  · -- All conjugations act isometrically on S.
    intro σ
    let τ := (π.symm.trans σ).toAlgHom.restrictScalars ℤ
    have conj : IsConjRoot ℚ_[p] u (τ u) := by
      rw [isConjRoot_iff_aeval_eq_zero local_int, ← Fmin,
          aeval_map_algebraMap, aeval_algHom, AlgHom.comp_apply, root, map_zero]
    obtain ⟨g,hg,agree⟩ := cp_move local_int conj
    have le : S ≤ RingHom.eqLocus τ.toRingHom g.toRingHom := by
      refine Subring.closure_le.mpr ?_
      rintro x (rfl|rfl)
      · exact agree.symm
      · change τ _ = g _
        simp only [map_inv₀, map_natCast]
    refine ⟨g,hg, fun i => ?_⟩
    rw [Function.comp_apply, AlgEquiv.apply_symm_apply]
    exact le (hrS i (Set.mem_univ i))

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorSpanningStatement
section

/-!
# Tensor spanning with bounds at p-adic places

A tensor power of a nonzero vector lies in the span of a subexponential
number of vectors with bounded archimedean norm and controlled local
representations. Powers of p clear their denominators.

The statement adapts the tensor estimates in `Schanuel.Places.TensorPowers`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places

variable {p : ℕ} [Fact p.Prime]

def CompatibleEmbeddings (t : Coupling.Tags) (σ τ : ProductFormula.PadicAlgEquiv p) : Prop :=
  (σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit) ≠ 0

structure HasBoundedTensorExpansion {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (t : Coupling.Tags) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ)
    (b ε : ℝ) (y : (I → X) → ℂ) : Prop where
  integral : ∃ n : ℕ, ∀ w, IsIntegral ℤ ((p : ℂ) ^ n * y w)
  arch (σ : Arch) : eu (σ ∘ y) ≤ Real.exp (Fintype.card I * ε)
  rep (σ : ProductFormula.PadicAlgEquiv p) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K),
      Fintype.card K ≤ Real.exp (Fintype.card I * ε) ∧
      ∃ (τ : K → I → ProductFormula.PadicAlgEquiv p) (c : K → ℂ_[p]),
        (∀ k, c k ≠ 0 →
          (∀ i, CompatibleEmbeddings t σ (τ k i)) ∧ ‖c k‖ ≤ Real.exp (∑ i, (b - f (τ k i)))) ∧
        σ ∘ y = ∑ k, c k • tpi (fun i => τ k i ∘ x)

def TensorSpanning : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X]
    (μ : ProductFormula.Law p) (t : Coupling.Tags) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ) (b ε : ℝ),
    x ≠ 0 → 0 < ε → ProductFormula.PadicLogBounded f →
    (∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ) →
    (∀ σ, (ProductFormula.padicPlace σ).lmax x ≤ f σ) →
    μ.paid f + (μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
      μ.unpaid (fun v => (ProductFormula.awayPlace v).lmax x)) < b →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
      (J : Type) (_ : Fintype J) (_ : Nonempty J),
      Fintype.card J ≤ Real.exp (Fintype.card I * ε) ∧
      ∃ (y : J → (I → X) → ℂ) (c : J → ℂ),
        (∀ j, HasBoundedTensorExpansion t x f b ε (y j)) ∧
        tpi (fun _ : I => x) = ∑ j, c j • y j

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.BoundedTensorBases
section

/-!
# Bases for bounded sets over a p-adic field

A bounded set spanning a finite-dimensional nonarchimedean space has
a basis from the set with uniformly bounded coordinate functionals.
Approximation gives measurement rows integral away from p.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open ProductFormula Bornology

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

open IsUltrametricDist

/-- Measurements relative to a set of atoms S. -/
structure MeasurementBasis (S : Set (I → ℂ_[p])) where
  J : Type
  [ft : Fintype J]
  card : Fintype.card J ≤ Fintype.card I
  row : J → I → ℂ
  good j i : row j i ∈ away p
  z : PadicAlgEquiv p → J → I → ℂ_[p]
  mem σ j : z σ j ∈ S
  near (σ : PadicAlgEquiv p) : OAI.Analysis.IsNearDiagonal (fun j k => (σ ∘ row j) ⬝ᵥ z σ k)
  expand σ : ∀ y ∈ S, ∃ c : J → ℂ_[p], (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • z σ j = y

instance fieldbpd92p0 : OAI.projectionType (@MeasurementBasis.ft) := @MeasurementBasis.ft

variable {S : Set (I → ℂ_[p])}

lemma MeasurementBasis.cost (d : MeasurementBasis S) (σ : PadicAlgEquiv p) (j : d.J) {y} (hy : y ∈ S) :
    ‖(σ ∘ d.row j) ⬝ᵥ y‖ ≤ 2 := by
  obtain ⟨c,hc,rfl⟩ := d.expand σ _ hy
  rw [dotProduct_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun k _ => ?_
  rw [dotProduct_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((d.near σ).norm_entry_le_one _ _)).trans (hc k)

lemma MeasurementBasis.nonempty (d : MeasurementBasis S) (σ : PadicAlgEquiv p) {y} (hy : y ∈ S) (hne : y ≠ 0) :
    Nonempty d.J := by
  obtain ⟨c,_,rfl⟩ := d.expand σ _ hy
  by_contra! hempty
  exact hne (by simp)

private lemma dot_open_aux {ι κ K : Type} [Fintype ι] [NormedField K]
    (j : κ) (x : ι → K) (c : K) :
    Continuous (fun r : κ × ι → K => ‖(fun i => r (j,i)) ⬝ᵥ x - c‖) := by
  unfold dotProduct
  fun_prop

set_option maxHeartbeats 600000 in
lemma exists_measurementBasis (π : PadicAlgEquiv p) (hb : IsBounded S)
    (stable : ∀ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) → ∀ y ∈ S, g ∘ y ∈ S) :
    Nonempty (MeasurementBasis S) := by
  obtain ⟨K,_,_,card,x,hx,dual,expands⟩ := OAI.Analysis.exists_spanning_family_norm_coeff_le_two hb
  rw [Module.finrank_fintype_fun_eq_card] at card
  let U := {r : K × I → ℂ_[p] | ∀ j k, ‖(fun i => r (j,i)) ⬝ᵥ x k -
    (if j = k then 1 else 0)‖ < 1}
  have ho : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      isOpen_lt ?_ continuous_const

    exact dot_open_aux j (x k) _
  have hu : U.Nonempty := by
    choose r hr using dual
    exact ⟨fun a => r a.1 a.2, fun j k => by simp [hr]⟩
  obtain ⟨R, hR, good, conj⟩ := approximate π U ho hu
  choose g hg act using conj
  refine ⟨⟨K, card, (fun j i => R (j,i)), (fun j i => good _),
    (fun σ j => g σ ∘ x j), (fun σ j => stable _ (hg σ) _ (hx j)), ?_, ?_⟩⟩
  · intro σ
    have eq (j k) :
        ‖(σ ∘ (fun i => R (j,i))) ⬝ᵥ (g σ ∘ x k)‖ =
          ‖(fun i => (π ∘ R) (j,i)) ⬝ᵥ x k‖ := by
      rw [← hg σ ((fun i => _) ⬝ᵥ x k)]
      simp only [dotProduct, Function.comp_apply, act σ, map_sum, map_mul]
    constructor
    · intro j
      have h := hR j j
      rw [ite_eq_left rfl, sub_eq_add_neg] at h
      have un : ‖-(1 : ℂ_[p])‖ = 1 := by simp
      rw [eq, ← un]
      exact norm_eq_of_add_norm_lt_max (h.trans_le (un.ge.trans (le_max_right _ _)))
    · intro j k ne
      rw [eq]
      simpa only [ite_eq_right ne, sub_zero] using hR j k
  · intro σ y hy
    have sym (z) : ‖(g σ).symm z‖ = ‖z‖ := by rw [← hg σ, AlgEquiv.apply_symm_apply]
    obtain ⟨c,hc,eq⟩ := expands _ (stable _ sym _ hy)
    refine ⟨g σ ∘ c, fun j => (hg σ _).le.trans (hc j), ?_⟩
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Function.comp_apply, AlgEquiv.apply_symm_apply] using congrArg (g σ) (congrFun eq i)

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorEncoding
section

/-
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
This file was modified.
-/

-- Reuse private batch construction/lemmas for the symmetric tensor.

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places ProductFormula
open Real

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

structure TensorEncoding (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X]
    [Nonempty X] [DecidableEq X] where
  μ : ProductFormula.Law p
  t : Coupling.Tags
  x : X → ℂ
  f : PadicAlgEquiv p → ℝ
  b : ℝ
  ε : ℝ
  m : ℕ
  nz : x ≠ 0
  pos : 0 < ε
  length : 0 < m
  light : PadicLogBounded f
  stable : ∀ σ τ : PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ
  lower : ∀ σ, (padicPlace σ).lmax x ≤ f σ
  size : 2 * Fintype.card (t.J × (X → Fin (m+1))) ≤ exp (m * ε)
  room : log t.d + log (2 * p) <
    m * (b - (μ.paid f + (μ.arch (fun σ => log (eu (σ ∘ x))) +
      μ.unpaid (fun v => (awayPlace v).lmax x))))

namespace TensorEncoding

omit [Nonempty X] in
open Filter in
lemma block (t : Coupling.Tags) (c : ℝ) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 2 * Fintype.card (t.J × (X → Fin (m+1))) ≤ exp (m * ε) ∧
      c < m * δ := by
  have large := (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_gt_atTop c)
  obtain ⟨m,hm,size,room⟩ := ((eventually_gt_atTop 0).and
    ((Coupling.small_shelf (X := X) t he).and large)).exists
  refine ⟨m,hm,le_trans ?_ size,room⟩
  simp only [Coupling.Shelf, Fintype.card_prod, Fintype.card_fun]
  exact mul_le_mul (by norm_num) ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide)))
    (by positivity) (by norm_num)

lemma paid_integral (σ : PadicAlgEquiv p) {x : ℂ} (hx : IsIntegral ℤ x) :
    ‖σ x‖ ≤ 1 := Arith.abv_le_one_of_isIntegral (finitePlaceOfPadicEquiv σ).nonarch hx

variable (D : TensorEncoding p X)

abbrev LetterCounts := X → Fin (D.m + 1)
abbrev TagIndex := D.t.J × D.LetterCounts

/-- Compressed tensor. -/
def taggedTensor : D.TagIndex → ℂ := Coupling.batch D.t D.x D.m

lemma taggedTensor_word j w : D.taggedTensor (j, wordType w) = D.t.emit j * tpow D.x D.m w :=
  Coupling.batch_word _ _ _ _ _

lemma norm_taggedTensor_le (v : Place) (i : D.TagIndex) :
    v.abv (D.taggedTensor i) ≤ v.abv (D.t.emit i.1) * exp (D.m * v.lmax D.x) :=
  Coupling.batch_size _ _ _ _ _

lemma norm_taggedTensor_fin_le (v : FinitePlace) (i : D.TagIndex) :
    v.abv (D.taggedTensor i) ≤ exp (D.m * (Place.fin v).lmax D.x) :=
  (D.norm_taggedTensor_le (.fin v) i).trans (mul_le_of_le_one_left (exp_pos _).le
    (Arith.abv_le_one_of_isIntegral v.nonarch (D.t.emit_int _)))

def atoms : Set (D.TagIndex → ℂ_[p]) :=
  {y | ∃ (τ : PadicAlgEquiv p) (c : ℂ_[p]), ‖c‖ ≤ exp (D.m * (D.b - D.f τ)) ∧
    y = c • (τ ∘ D.taggedTensor)}

lemma atoms_size {y} (hy : y ∈ D.atoms) (i : D.TagIndex) :
    ‖y i‖ ≤ exp (D.m * D.b) := by
  obtain ⟨τ,c,hc,rfl⟩ := hy
  rw [Pi.smul_apply, norm_smul]
  have h : ‖(τ ∘ D.taggedTensor) i‖ ≤ exp (D.m * (padicPlace τ).lmax D.x) :=
    D.norm_taggedTensor_fin_le (finitePlaceOfPadicEquiv τ) i
  refine (mul_le_mul hc h (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [D.lower τ]) (Nat.cast_nonneg _)

lemma exists_atom (τ : PadicAlgEquiv p) :
    ∃ c : ℂ_[p], c ≠ 0 ∧ exp (D.m * (D.b - D.f τ)) ≤ ‖c‖ * p ∧
      c • (τ ∘ D.taggedTensor) ∈ D.atoms := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos := zero_lt_one.trans hp
  obtain ⟨n,hn,hn'⟩ := exists_mem_Ioc_zpow (exp_pos (D.m * (D.b - D.f τ))) hp
  let c := algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p])⁻¹ ^ n)
  have e : ‖c‖ = (p : ℝ)^n := by
    simp only [c, norm_algebraMap', norm_zpow, norm_inv, Padic.norm_p, inv_inv]
  rw [zpow_add_one₀ pos.ne', ← e] at hn'
  exact ⟨c, norm_pos_iff.mp (e.symm ▸ zpow_pos pos n), hn', τ,c,e.le.trans hn.le,rfl⟩

lemma scale_exists : Nonempty (MeasurementBasis D.atoms) := by
  have place : Nonempty (PadicAlgEquiv p) := by
    by_contra! h
    have one := D.μ.paid_one
    rw [show (fun _ : PadicAlgEquiv p => (1 : ℝ)) = 0 by ext z; exact isEmptyElim z, map_zero] at one
    exact zero_ne_one one
  refine exists_measurementBasis place.some ?_ ?_
  · exact isBounded_iff_forall_norm_le.mpr ⟨exp (D.m * D.b), fun y hy =>
      (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (D.atoms_size hy)⟩
  · rintro g hg _ ⟨τ,c,hc,rfl⟩
    refine ⟨τ.trans g, g c, ?_, ?_⟩
    · rw [hg, D.stable (τ.trans g) τ (fun _ => hg _)]
      exact hc
    · funext i
      exact map_mul g _ _

def measurementBasis : MeasurementBasis D.atoms := D.scale_exists.some

lemma shift_exists : ∃ n : ℕ, ‖(p : ℂ_[p])‖ ^ n * exp (D.m * D.b) ≤ 1 := by
  have h : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const
    (exp (D.m * D.b))).eventually (ge_mem_nhds (by simp))).exists

def denominatorPower : ℕ := D.shift_exists.choose

abbrev EncodedIndex := D.measurementBasis.J ⊕ D.LetterCounts

lemma card_encodedIndex_le : (Fintype.card D.EncodedIndex : ℝ) ≤ exp (D.m * D.ε) := by
  refine le_trans ?_ D.size
  rw [Fintype.card_sum, two_mul]
  norm_cast
  refine Nat.add_le_add D.measurementBasis.card ?_
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

lemma card_measurementBasis_le : (Fintype.card D.measurementBasis.J : ℝ) ≤ exp (D.m * D.ε) := by
  refine le_trans ?_ D.card_encodedIndex_le
  rw [Fintype.card_sum]
  exact_mod_cast Nat.le_add_right _ _

def read (w : D.LetterCounts) (i : D.TagIndex) : ℂ :=
  if i.2 = w then D.t.read i.1 else 0

lemma read_integral w i : IsIntegral ℤ (D.read w i) := by
  unfold read
  split
  · exact D.t.read_int _
  exact isIntegral_zero

/-- Measurement rows + scaled readouts. -/
def encodingRow : D.EncodedIndex → D.TagIndex → ℂ
  | .inl j => D.measurementBasis.row j
  | .inr w => fun i => (p : ℂ) ^ D.denominatorPower * D.read w i

lemma encodingRow_inl j : D.encodingRow (.inl j) = D.measurementBasis.row j := by rw [encodingRow]

lemma good (a : D.EncodedIndex) (i : D.TagIndex) : D.encodingRow a i ∈ away p := by
  cases a with
  | inl j => exact D.measurementBasis.good j i
  | inr w =>
    rw [encodingRow]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (away_of_integral (D.read_integral w i))

lemma cost (σ : PadicAlgEquiv p) (a : D.EncodedIndex) {y} (hy : y ∈ D.atoms) :
    ‖(σ ∘ D.encodingRow a) ⬝ᵥ y‖ ≤ 2 := by
  cases a with
  | inl j => exact D.measurementBasis.cost σ j hy
  | inr w =>
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun i _ => ?_
    rw [Function.comp_apply, encodingRow, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow]
    refine (mul_le_mul (mul_le_of_le_one_right (by positivity)
      (paid_integral σ (D.read_integral w i))) (D.atoms_size hy i)
      (norm_nonneg _) (by positivity)).trans ?_
    exact D.shift_exists.choose_spec.trans (by norm_num)

/-- Coordinate selector for decoding. -/
def select (w : Fin D.m → X) : D.EncodedIndex := .inr (wordType w)

lemma cross {K : Type} [Field K] (σ τ : ℂ →+* K) (w : Fin D.m → X) :
    (σ ∘ D.encodingRow (D.select w)) ⬝ᵥ (τ ∘ D.taggedTensor) =
      (p : K) ^ D.denominatorPower * ((σ ∘ D.t.read) ⬝ᵥ (τ ∘ D.t.emit)) *
      tpow (τ ∘ D.x) D.m w := by
  rw [dotProduct, Fintype.sum_prod_type, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (wordType w)]
  · simp only [Function.comp_apply, select, encodingRow, read, ite_true, taggedTensor_word, tpow_apply,
      map_mul, map_prod, map_pow, map_natCast, mul_assoc]
  · intro b _ ne; simp [select, encodingRow, read, ne]
  · simp

def encodedVector (a : D.EncodedIndex) : ℂ := D.encodingRow a ⬝ᵥ D.taggedTensor

lemma encodedVector_select (w : Fin D.m → X) :
    D.encodedVector (D.select w) = (p : ℂ) ^ D.denominatorPower * D.t.d * tpow D.x D.m w := by
  rw [← D.t.diagonal]
  exact D.cross (RingHom.id ℂ) (RingHom.id ℂ) w

lemma encodedVector_ne_zero : D.encodedVector ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp D.nz
  have e : D.encodedVector (D.select (fun _ => x)) ≠ 0 := by
    rw [encodedVector_select, tpow_apply]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
        (by exact_mod_cast D.t.dpos.ne'))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => hx)
  exact Function.ne_iff.mpr ⟨_,e⟩

lemma many (τ : PadicAlgEquiv p) : Nonempty D.measurementBasis.J := by
  have qne : D.taggedTensor ≠ 0 := fun h => D.encodedVector_ne_zero (by ext; simp [encodedVector,h])
  obtain ⟨c,hc,_,mem⟩ := D.exists_atom τ
  refine D.measurementBasis.nonempty τ mem (smul_ne_zero hc ?_)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp qne
  exact Function.ne_iff.mpr ⟨i,(map_ne_zero τ).mpr hi⟩

end TensorEncoding
end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorHeightBudget
section

/-!
# Height budget for an encoded tensor

The archimedean, p-adic and remaining finite-place bounds on the encoded
vector give a global height budget for its tensor powers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places ProductFormula
open Real

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

namespace TensorEncoding

variable (D : TensorEncoding p X)

/-- Desired arch log-cost. -/
def archHeight (σ : Arch) : ℝ :=
  D.m * log (eu (σ ∘ D.x)) + log D.t.d

lemma conjugates {ι : Type} [Finite ι] (z : ι → ℂ) (halg : ∀ i, IsAlgebraic ℚ (z i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ : Arch) i, (Place.arch σ).abv (z i) ≤ c := by
  have fin : (⋃ i, (minpoly ℚ (z i)).rootSet ℂ).Finite := Set.finite_iUnion
    (fun i => Polynomial.rootSet_finite _ _)
  obtain ⟨c,hc⟩ := (fin.image norm).bddAbove
  refine ⟨max c 1, zero_lt_one.trans_le (le_max_right ..), fun σ i => ?_⟩
  change ‖σ (z i)‖ ≤ _
  refine (hc ⟨_,Set.mem_iUnion.mpr ⟨i,?_⟩,rfl⟩).trans (le_max_left ..)
  exact (isConjRoot_iff_mem_minpoly_rootSet (halg i).isIntegral).mp
    (minpoly.algEquiv_eq σ _).symm

lemma eu_x_pos (σ : Arch) : 0 < eu (σ ∘ D.x) :=
  eu_pos (conjugated_ne σ D.nz)

lemma dominates : ∃ c : ℝ, ∀ σ : Arch, (Place.arch σ).lmax D.encodedVector ≤ D.archHeight σ + c := by
  obtain ⟨c,hc,b⟩ := conjugates
    (fun a : D.EncodedIndex × D.TagIndex => D.encodingRow a.1 a.2 * D.t.emit a.2.1)
    (fun a => (D.good _ _).1.mul (D.t.emit_int _).tower_top.isAlgebraic)
  refine ⟨log (Fintype.card D.TagIndex * c) - log D.t.d, fun σ => ?_⟩
  let w := Place.arch σ
  have norm : w.lmax D.x ≤ log (eu (σ ∘ D.x)) :=
    w.lmax_le D.nz (fun i => by rw [exp_log (D.eu_x_pos σ)]; exact norm_le_eu (σ ∘ D.x) i)
  refine w.lmax_le D.encodedVector_ne_zero fun a => (w.abv.sum_le _ _).trans ?_
  rw [archHeight, add_assoc, add_sub_cancel, exp_add, exp_log (by positivity),
    mul_comm (exp _), mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (D.norm_taggedTensor_le w i) (w.abv.nonneg _)).trans ?_
  rw [← mul_assoc, ← map_mul]
  exact mul_le_mul (b σ (a,i))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _)))
    (exp_pos _).le hc.le

lemma unpaid (v : AwayFinitePlace p) :
    (awayPlace v).lmax D.encodedVector ≤ D.m * (awayPlace v).lmax D.x := by
  refine (awayPlace v).lmax_le D.encodedVector_ne_zero fun a => ?_
  refine (v.val.nonarch.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.val.abv.nonneg _) ((D.good a i).2 v)).trans
    (D.norm_taggedTensor_fin_le v.val i)

lemma paid (σ : PadicAlgEquiv p) :
    (padicPlace σ).lmax D.encodedVector ≤ log (2 * p) - D.m * (D.b - D.f σ) := by
  obtain ⟨c,_,hc,mem⟩ := D.exists_atom σ
  have pos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (padicPlace σ).lmax_le D.encodedVector_ne_zero fun a => ?_
  have h := D.cost σ a mem
  have pair : (σ ∘ D.encodingRow a) ⬝ᵥ (σ ∘ D.taggedTensor) = σ (D.encodedVector a) :=
    (RingHom.map_dotProduct σ.toRingHom _ _).symm
  rw [dotProduct_smul, norm_smul, pair] at h
  change ‖σ (D.encodedVector a)‖ ≤ _
  rw [exp_sub, exp_log (by positivity), le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h pos.le

lemma budget (c : ℝ) :
    D.μ.arch (fun σ => D.archHeight σ + c) +
      D.μ.toLaw.fin (fun v => (Place.fin v).lmax D.encodedVector) < c := by
  have lp := D.μ.paid_mono (.lmax D.encodedVector)
    ((PadicLogBounded.const (log (2 * p))).sub
      (((PadicLogBounded.const D.b).sub D.light).const_mul D.m)) D.paid
  have lu := D.μ.unpaid_mono (.lmax D.encodedVector)
    ((LogBoundedOn.lmax D.x).const_mul D.m) D.unpaid
  refine (add_le_add_right (add_le_add lp lu) _).trans_lt ?_
  simp only [archHeight, mean_add, mean_sub, mean_const_mul, D.μ.arch_const, D.μ.paid_const]
  linarith only [D.room]

/-- Cheap encoded vectors. The clause about σ and τ agreeing
on B will be used for paid expansions. -/
structure HasHeightBound {n : ℕ} (g : (Fin n → D.EncodedIndex) → ℂ) : Prop where
  integral w : IsIntegral ℤ (g w)
  rep (σ : Arch) :
    ∃ (K : Type) (_ : Fintype K),
      Fintype.card K ≤ exp (n * (D.m * D.ε)) ∧
      ∃ (τ : K → Arch) (c : K → ℂ),
        (∀ k, c k ≠ 0 →
          (∀ a i, σ (D.encodingRow a i) = τ k (D.encodingRow a i)) ∧ ‖c k‖ ≤ exp (n * -D.archHeight (τ k))) ∧
        σ ∘ g = ∑ k, c k • tpow (τ k ∘ D.encodedVector) n

/-- HasBoundedTensorExpansion span at arch before decoding. -/
lemma exists_tensor_mem_span [Arith.TransferLaws] :
    ∃ n : ℕ, 0 < n ∧ tpow D.encodedVector n ∈ Submodule.span ℂ {g | D.HasHeightBound g} := by
  obtain ⟨b,hb⟩ := D.dominates
  obtain ⟨t, tag⟩ := Coupling.tagged (fun x : D.EncodedIndex × D.TagIndex => D.encodingRow x.1 x.2)
  have sym (σ) : D.archHeight (Coupling.mirror σ) = D.archHeight σ := by
    have e : eu (Coupling.mirror σ ∘ D.x) = eu (σ ∘ D.x) := eu_conj (σ ∘ D.x)
    rw [archHeight, archHeight, e]
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop 0).and
    (Coupling.packed_span t D.encodedVector D.μ.toLaw (f := fun σ => D.archHeight σ + b) (fun σ => by rw [sym])
      ((((ArchLogBounded.eu D.x).const_mul _).add (ArchLogBounded.const _)).add (ArchLogBounded.const _))
      hb (mul_pos (Nat.cast_pos.mpr D.length) D.pos) (D.budget b))).exists
  refine ⟨n,hn,Submodule.span_mono ?_ h⟩
  rintro g ⟨int,rep⟩
  refine ⟨int, fun σ => ?_⟩
  obtain ⟨K,_,_,size,τ,c,hc,r⟩ := rep σ
  refine ⟨K,inferInstance,size,τ,c,fun k hk => ⟨fun a i => ?_,?_⟩,r⟩
  · obtain ⟨φ,fixes,act⟩ := tag σ (τ k) (hc k hk).1
    exact (congrArg σ (fixes _ (mem_algebraicClosure_iff.mpr (D.good a i).1))).symm.trans
      (act (a,i))
  · rw [show -D.archHeight (τ k) = b - (D.archHeight (τ k) + b) by ring]
    exact (hc k hk).2

end TensorEncoding
end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

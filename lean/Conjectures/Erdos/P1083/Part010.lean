import Mathlib
import Conjectures.Erdos.P1083.Part009

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.Algebra.AlgebraicObstruction.FiniteCoefficients
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped Classical
variable {K σ α ι : Type*} [CommRing K] [Fintype α] [Fintype ι]
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped Classical
variable {K σ α ι : Type*} [CommRing K] [Fintype α] [Fintype ι]
theorem vanishes_two_of_coeff (f : MvPowerSeries σ K)
    (h0 : coeff 0 f = 0) (h1 : ∀ j, coeff (Finsupp.single j 1) f = 0) :
    Vanishes 2 f := by
  intro e he
  by_cases hz : e.degree = 0
  · have : e = 0 := (Finsupp.degree_eq_zero_iff e).mp hz
    simpa only [this] using h0
  · have hd : e.sum (fun _ n => n) = 1 := by
      change e.degree = 1
      omega
    obtain ⟨j,rfl⟩ := (Finsupp.sum_eq_one_iff e).mp hd
    exact h1 j
def internalJacobian (F : ι → MvPolynomial (α ⊕ ι) K) : Matrix ι ι K :=
  fun i j => (F i).coeff (Finsupp.single (Sum.inr j) 1)
def implicitG (F : ι → MvPolynomial (α ⊕ ι) K) (A : Matrix ι ι K) (i : ι) :
    MvPolynomial (α ⊕ ι) K :=
  MvPolynomial.X (Sum.inr i) - ∑ j, MvPolynomial.C (A i j) * F j
def implicitL (G : ι → MvPolynomial (α ⊕ ι) K) (i : ι) : MvPolynomial α K :=
  ∑ a, MvPolynomial.C ((G i).coeff (Finsupp.single (Sum.inl a) 1)) * MvPolynomial.X a
def implicitH (G : ι → MvPolynomial (α ⊕ ι) K) (i : ι) :
    MvPolynomial (α ⊕ ι) K :=
  G i - ∑ a, MvPolynomial.C ((G i).coeff (Finsupp.single (Sum.inl a) 1)) *
    MvPolynomial.X (Sum.inl a)
omit [Fintype α] in
theorem implicitG_constant [Fintype α] (F : ι → MvPolynomial (α ⊕ ι) K) (A : Matrix ι ι K)
    (hF : ∀ i, (F i).coeff 0 = 0) (i : ι) : (implicitG F A i).coeff 0 = 0 := by
  simp [implicitG,MvPolynomial.coeff_C_mul,hF]
omit [Fintype α] in
theorem implicitG_internal_linear [Fintype α] (F : ι → MvPolynomial (α ⊕ ι) K) (A : Matrix ι ι K)
    (hA : A * internalJacobian F = 1) (i j : ι) :
    (implicitG F A i).coeff (Finsupp.single (Sum.inr j) 1) = 0 := by
  have h := congrArg (fun M : Matrix ι ι K => M i j) hA
  simp only [Matrix.mul_apply,Matrix.one_apply,internalJacobian] at h
  simp only [implicitG,MvPolynomial.coeff_sub,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,Finsupp.single_left_inj (by decide : (1:ℕ) ≠ 0),
    Sum.inr.injEq,h,sub_self]
omit [Fintype ι] in
theorem implicitL_centered [Fintype ι] (G : ι → MvPolynomial (α ⊕ ι) K) (i : ι) :
    constantCoeff (implicitL G i).toMvPowerSeries = 0 := by
  change (implicitL G i).coeff 0 = 0
  simp [implicitL,MvPolynomial.coeff_C_mul]
omit [Fintype ι] in
theorem implicitH_quadratic [Fintype ι] (G : ι → MvPolynomial (α ⊕ ι) K)
    (h0 : ∀ i, (G i).coeff 0 = 0)
    (h1 : ∀ i j, (G i).coeff (Finsupp.single (Sum.inr j) 1) = 0) (i : ι) :
    Vanishes 2 (implicitH G i).toMvPowerSeries := by
  apply vanishes_two_of_coeff
  · change (implicitH G i).coeff 0 = 0
    simp [implicitH,MvPolynomial.coeff_C_mul,h0]
  · intro j
    change (implicitH G i).coeff (Finsupp.single j 1) = 0
    cases j with
    | inl a =>
      simp [implicitH,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,
        Finsupp.single_left_inj (by decide : (1:ℕ) ≠ 0)]
    | inr j =>
      simp [implicitH,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,
        Finsupp.single_left_inj (by decide : (1:ℕ) ≠ 0),h1]
theorem polynomial_series_sub (f g : MvPolynomial σ K) :
    (f-g).toMvPowerSeries = f.toMvPowerSeries-g.toMvPowerSeries :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom f g
theorem polynomial_series_sum {β : Type*} (s : Finset β) (f : β → MvPolynomial σ K) :
    (∑ b ∈ s, f b).toMvPowerSeries = ∑ b ∈ s, (f b).toMvPowerSeries :=
  map_sum MvPolynomial.coeToMvPowerSeries.ringHom f s
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.EtaleCharts
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped TensorProduct
structure AffineEtaleChart (K α : Type) [CommRing K] where
  S : Type
  ringS : CommRing S
  baseS : Algebra (MvPolynomial α K) S
  etale : Algebra.Etale (MvPolynomial α K) S
  expansion : S →ₐ[MvPolynomial α K] MvPowerSeries α K
variable {K α : Type} [CommRing K]
instance chartRing (E : AffineEtaleChart K α) : CommRing E.S := E.ringS
instance chartBase (E : AffineEtaleChart K α) : Algebra (MvPolynomial α K) E.S := E.baseS
instance chartEtale (E : AffineEtaleChart K α) : Algebra.Etale (MvPolynomial α K) E.S := E.etale
noncomputable def AffineEtaleChart.base : AffineEtaleChart K α where
  S := MvPolynomial α K
  ringS := inferInstance
  baseS := inferInstance
  etale := inferInstance
  expansion := Algebra.ofId _ _
noncomputable def AffineEtaleChart.prod (E F : AffineEtaleChart K α) :
    AffineEtaleChart K α where
  S := E.S ⊗[MvPolynomial α K] F.S
  ringS := inferInstance
  baseS := inferInstance
  etale := Algebra.Etale.comp (MvPolynomial α K) E.S _
  expansion := Algebra.TensorProduct.lift E.expansion F.expansion
    (fun _ _ ↦ Commute.all _ _)
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.AlgebraicReplacement
theorem coordinate_series_flat {K α : Type*} [Field K] [Finite α] :
    Module.Flat (MvPolynomial α K) (MvPowerSeries α K) := by
  exact Module.Flat.of_linearEquiv
    (MvPowerSeries.toAdicCompletionAlgEquiv α K).toLinearEquiv
theorem etale_expansion_faithfullyFlat
    {K α E : Type*} [Field K] [Finite α] [CommRing E]
    [Algebra (MvPolynomial α K) E]
    [Algebra.FormallyUnramified (MvPolynomial α K) E]
    [Algebra.EssFiniteType (MvPolynomial α K) E]
    [Algebra E (MvPowerSeries α K)]
    [IsScalarTower (MvPolynomial α K) E (MvPowerSeries α K)]
    [IsLocalRing E] [IsLocalHom (algebraMap E (MvPowerSeries α K))] :
    Module.FaithfullyFlat E (MvPowerSeries α K) := by
  let := coordinate_series_flat (K := K) (α := α)
  let : Module.Flat E (MvPowerSeries α K) :=
    Algebra.FormallyUnramified.flat_of_restrictScalars
      (MvPolynomial α K) E (MvPowerSeries α K)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
end BoundaryOnly.FormalObstruction.AlgebraicReplacement
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {K α : Type} [Field K] [Finite α]
namespace AffineEtaleChart
def point (E : AffineEtaleChart K α) : Ideal E.S :=
  RingHom.ker ((constantCoeff : MvPowerSeries α K →+* K).comp E.expansion.toRingHom)
instance (E : AffineEtaleChart K α) : (point E).IsPrime := RingHom.ker_isPrime _
abbrev LocalRing (E : AffineEtaleChart K α) := Localization.AtPrime E.point
omit [Finite α] in
lemma outside_point_unit [Finite α] (E : AffineEtaleChart K α) (y : E.point.primeCompl) :
    IsUnit (E.expansion y) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  exact y.property
noncomputable def localExpansion (E : AffineEtaleChart K α) :
    E.LocalRing →ₐ[MvPolynomial α K] MvPowerSeries α K :=
  IsLocalization.liftAlgHom E.outside_point_unit
@[simp] lemma localExpansion_map (E : AffineEtaleChart K α) (x : E.S) :
    E.localExpansion (algebraMap E.S E.LocalRing x) = E.expansion x :=
  IsLocalization.lift_eq E.outside_point_unit x
instance localExpansion_isLocalHom (E : AffineEtaleChart K α) :
    IsLocalHom E.localExpansion := by
  constructor
  intro z hz
  obtain ⟨x,y,rfl⟩ := IsLocalization.exists_mk'_eq E.point.primeCompl z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff E.LocalRing E.point x y).mpr
  have hxy := congrArg E.localExpansion (IsLocalization.mk'_spec E.LocalRing x y)
  simp only [map_mul, localExpansion_map] at hxy
  have hu : IsUnit (E.expansion x) := hxy ▸ (hz.mul (E.outside_point_unit y))
  exact (MvPowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
noncomputable instance localAlgebra (E : AffineEtaleChart K α) :
    Algebra E.LocalRing (MvPowerSeries α K) := E.localExpansion.toRingHom.toAlgebra
instance localTower (E : AffineEtaleChart K α) :
    IsScalarTower (MvPolynomial α K) E.LocalRing (MvPowerSeries α K) :=
  IsScalarTower.of_algebraMap_eq (fun p ↦ (E.localExpansion.commutes p).symm)
instance localAlgebra_isLocalHom (E : AffineEtaleChart K α) :
    IsLocalHom (algebraMap E.LocalRing (MvPowerSeries α K)) :=
  ⟨fun x hx ↦ isUnit_of_map_unit E.localExpansion x hx⟩
instance localEssFiniteType (E : AffineEtaleChart K α) :
    Algebra.EssFiniteType (MvPolynomial α K) E.LocalRing :=
  Algebra.EssFiniteType.comp (MvPolynomial α K) E.S E.LocalRing
instance localFormallyEtale (E : AffineEtaleChart K α) :
    Algebra.FormallyEtale (MvPolynomial α K) E.LocalRing := inferInstance
theorem localFaithfullyFlat (E : AffineEtaleChart K α) :
    Module.FaithfullyFlat E.LocalRing (MvPowerSeries α K) :=
  BoundaryOnly.FormalObstruction.AlgebraicReplacement.etale_expansion_faithfullyFlat
end AffineEtaleChart
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.AnalyticReducedness
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
open scoped TensorProduct nonZeroDivisors
namespace BoundaryOnly.FormalObstruction.AlgebraicReplacement.AnalyticReducedness
variable {R A S F KA KS : Type*}
variable [CommRing R] [IsDomain R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S]
variable [Field F] [Algebra R F] [IsFractionRing R F]
variable [Field KA] [Field KS] [Algebra R KA] [Algebra R KS]
variable [Algebra F KA] [Algebra F KS]
variable [IsScalarTower R F KA] [IsScalarTower R F KS]
omit [IsDomain R] in
theorem reduced_tensor_of_field_embeddings [IsDomain R] [CharZero F]
    [FiniteDimensional F KS] [Module.Flat R A]
    (i : A →ₐ[R] KA) (hi : Function.Injective i)
    (j : S →ₐ[R] KS) (hj : Function.Injective j) : IsReduced (A ⊗[R] S) := by
  have : Module.Flat R F := IsLocalization.flat F R⁰
  have : Module.Flat R KS := Module.Flat.trans R F KS
  let f : A ⊗[R] S →ₐ[R] A ⊗[R] KS := Algebra.TensorProduct.map (AlgHom.id R A) j
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap hj
  let g : A ⊗[R] KS →ₐ[R] KA ⊗[R] KS := Algebra.TensorProduct.map i (AlgHom.id R KS)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap hi
  let e : KA ⊗[F] KS ≃ₐ[F] KA ⊗[R] KS :=
    IsLocalization.algebraTensorEquiv R⁰ F KA KS
  have : Algebra.FormallyUnramified F KS := Algebra.FormallyUnramified.of_isSeparable F KS
  have : Algebra.EssFiniteType F KS := inferInstance
  have : IsReduced (KA ⊗[F] KS) :=
    Algebra.FormallyUnramified.isReduced_of_field KA (KA ⊗[F] KS)
  have : IsReduced (KA ⊗[R] KS) := isReduced_of_injective e.symm e.symm.injective
  exact isReduced_of_injective (g.comp f) (hg.comp hf)
section Domains
local instance ddLift {B K : Type*} [CommRing B] [Field K] [Algebra B K] [FaithfulSMul B K] :
    Algebra (FractionRing B) K := FractionRing.liftAlgebra (R := B) (K := K)
local instance ddLiftTower {B K : Type*} [CommRing B] [Field K] [Algebra B K] [FaithfulSMul B K] :
    IsScalarTower B (FractionRing B) K := FractionRing.isScalarTower_liftAlgebra (R := B) (K := K)
theorem reduced_flat_domain_tensor [IsDomain A] [IsDomain S] [CharZero R]
    [FaithfulSMul R A] [FaithfulSMul R S] [Module.Finite R S] [Module.Flat R A] :
    IsReduced (A ⊗[R] S) := by
  apply reduced_tensor_of_field_embeddings (F := FractionRing R)
    (IsScalarTower.toAlgHom R A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A))
    (IsScalarTower.toAlgHom R S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S))
end Domains
end BoundaryOnly.FormalObstruction.AlgebraicReplacement.AnalyticReducedness
end
end OAI
end

-- DistinctDistances.TrackA.FormalJacobianGraphSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPowerSeries
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
def formalFreeInclusion : MvPowerSeries α K →ₐ[K] MvPowerSeries (α ⊕ ι) K :=
  rename (Function.Embedding.inl : α ↪ α ⊕ ι)
theorem formalGraph_hasSubst (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) : HasSubst (Sum.elim X w) :=
  hasSubst_of_constantCoeff_zero (fun j => by cases j <;> simp [hw])
def formalGraphEvaluation (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) :
    MvPowerSeries (α ⊕ ι) K →ₐ[K] MvPowerSeries α K :=
  substAlgHom (formalGraph_hasSubst w hw)
@[simp] theorem formalGraphEvaluation_apply (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) (p : MvPowerSeries (α ⊕ ι) K) :
    formalGraphEvaluation w hw p = subst (Sum.elim X w) p :=
  substAlgHom_apply (formalGraph_hasSubst w hw) p
def formalGraphIdeal (w : ι → MvPowerSeries α K) : Ideal (MvPowerSeries (α ⊕ ι) K) :=
  Ideal.span (Set.range (fun i => X (Sum.inr i) - formalFreeInclusion (w i)))
@[simp] theorem formalGraphEvaluation_free (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) (p : MvPowerSeries α K) :
    formalGraphEvaluation w hw (formalFreeInclusion (ι := ι) p) = p := by
  rw [formalGraphEvaluation_apply]
  change subst (Sum.elim X w) (rename Function.Embedding.inl p) = p
  rw [rename_eq_subst, subst_comp_subst_apply
    (HasSubst.X_comp _) (formalGraph_hasSubst w hw)]
  simp only [Function.comp_apply, subst_X (formalGraph_hasSubst w hw),
    Function.Embedding.inl_apply, Sum.elim_inl, subst_self, id_eq]
theorem formalGraph_full_substitution (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) (p : MvPowerSeries (α ⊕ ι) K) :
    subst (Sum.elim (fun a => X (Sum.inl a)) (fun i => formalFreeInclusion (ι := ι) (w i))) p =
      formalFreeInclusion (formalGraphEvaluation w hw p) := by
  rw [formalGraphEvaluation_apply]
  change _ = rename Function.Embedding.inl (subst (Sum.elim X w) p)
  rw [rename_eq_subst, subst_comp_subst_apply
    (formalGraph_hasSubst w hw) (HasSubst.X_comp _)]
  congr 1
  funext j
  cases j with
  | inl a =>
      simp only [Sum.elim_inl, subst_X (HasSubst.X_comp _), Function.comp_apply]
      rfl
  | inr i =>
      simp only [Sum.elim_inr, formalFreeInclusion]
      exact rename_eq_subst Function.Embedding.inl (w i)
theorem formalGraphIdeal_eq_kernel (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) :
    formalGraphIdeal w = RingHom.ker (formalGraphEvaluation w hw).toRingHom := by
  let v : (α ⊕ ι) → MvPowerSeries (α ⊕ ι) K :=
    Sum.elim (fun a => X (Sum.inl a)) (fun i => formalFreeInclusion (w i))
  let δ : ι → MvPowerSeries (α ⊕ ι) K :=
    fun i => X (Sum.inr i) - formalFreeInclusion (w i)
  have hv : ∀ j, constantCoeff (v j) = 0 := by
    intro j
    cases j <;> simp [v, formalFreeInclusion, hw]
  have hδ : ∀ i, constantCoeff (δ i) = 0 := by
    intro i
    simp [δ, formalFreeInclusion, hw]
  have hshift : shiftedGraph v δ = X := by
    funext j
    cases j <;> simp [shiftedGraph, v, δ]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change formalGraphEvaluation w hw (X (Sum.inr i) - formalFreeInclusion (w i)) = 0
    rw [map_sub, formalGraphEvaluation_free]
    rw [formalGraphEvaluation_apply, subst_X (formalGraph_hasSubst w hw)]
    exact sub_self _
  · intro p hp
    have hpzero : formalGraphEvaluation w hw p = 0 := hp
    obtain ⟨q, hq⟩ := evaluated_first_remainder p v δ hv hδ
    have hsub : subst v p = 0 := by
      change subst (Sum.elim (fun a => X (Sum.inl a))
        (fun i => formalFreeInclusion (w i))) p = 0
      rw [formalGraph_full_substitution w hw p, hpzero, map_zero]
    rw [hshift, subst_self, hsub, sub_zero, id_eq] at hq
    rw [hq]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
def formalGraphQuotientEquiv (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) :
    (MvPowerSeries (α ⊕ ι) K ⧸ formalGraphIdeal w) ≃ₐ[K] MvPowerSeries α K := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := formalGraphEvaluation w hw)
    (fun p => ⟨formalFreeInclusion p, formalGraphEvaluation_free w hw p⟩)
  exact (Ideal.quotientEquivAlgOfEq K (formalGraphIdeal_eq_kernel w hw)).trans e
theorem formalGraphIdeal_isPrime (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0) : (formalGraphIdeal w).IsPrime := by
  rw [formalGraphIdeal_eq_kernel w hw]
  let : IsDomain (MvPowerSeries α K) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.FormalJacobianIdealSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPowerSeries Matrix
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
theorem formalNormalized_ideal_eq_graph
    (L : ι → MvPowerSeries α K) (H : ι → MvPowerSeries (α ⊕ ι) K)
    (hH : ∀ i, Vanishes 2 (H i)) (w : ι → MvPowerSeries α K)
    (hw : ∀ i, constantCoeff (w i) = 0)
    (hfixed : ∀ i, w i = L i + subst (Sum.elim X w) (H i)) :
    Ideal.span (Set.range (fun i => X (Sum.inr i) - formalFreeInclusion (L i) - H i)) =
      formalGraphIdeal w := by
  let v : (α ⊕ ι) → MvPowerSeries (α ⊕ ι) K :=
    Sum.elim (fun a => X (Sum.inl a)) (fun i => formalFreeInclusion (w i))
  let δ : ι → MvPowerSeries (α ⊕ ι) K :=
    fun i => X (Sum.inr i) - formalFreeInclusion (w i)
  have hv : ∀ j, constantCoeff (v j) = 0 := by
    intro j
    cases j <;> simp [v, formalFreeInclusion, hw]
  have hδ : ∀ i, constantCoeff (δ i) = 0 := by
    intro i
    simp [δ, formalFreeInclusion, hw]
  have hshift : shiftedGraph v δ = X := by
    funext j
    cases j <;> simp [shiftedGraph, v, δ]
  choose q hq hfact using (fun i => exists_first_remainder (H i))
  let B : Matrix ι ι (MvPowerSeries (α ⊕ ι) K) :=
    fun i j => subst (Sum.elim v δ) (q i j)
  have hB : ∀ i j, Vanishes 1 (B i j) := by
    intro i j
    exact (hq i 1 (hH i) j).subst _ (extended_centered v δ hv hδ)
  have hunit : IsUnit (1-B) := by
    simpa only [sub_eq_add_neg] using matrix_one_add_isUnit (-B)
      (fun i j => (hB i j).neg)
  have hdiff (i : ι) : H i - subst v (H i) = (B *ᵥ δ) i := by
    have hs := hasSubst_of_constantCoeff_zero (extended_centered v δ hv hδ)
    have he := congrArg (substAlgHom hs) (hfact i)
    simp only [map_sub, map_sum, map_mul, substAlgHom_apply, subst_X hs,
      Sum.elim_inr, subst_extended_shifted v δ hv hδ,
      subst_extended_base v δ hv hδ, hshift, subst_self, id_eq] at he
    exact he
  have hfixed' (i : ι) : formalFreeInclusion (ι := ι) (w i) =
      formalFreeInclusion (L i) + subst v (H i) := by
    rw [hfixed i, map_add]
    congr 1
    simpa only [formalGraphEvaluation_apply] using
      (formalGraph_full_substitution w hw (H i)).symm
  have heq : (fun i => X (Sum.inr i) - formalFreeInclusion (L i) - H i) =
      (1-B) *ᵥ δ := by
    funext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change _ = δ i - (B *ᵥ δ) i
    rw [← hdiff]
    dsimp only [δ]
    rw [hfixed']
    abel
  rw [heq]
  exact vectorIdeal_unit_mulVec (1-B) hunit δ
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.FormalJacobianPolynomialSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPowerSeries Matrix
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
theorem formalPolynomial_normalization
    (F : ι → MvPolynomial (α ⊕ ι) K) (A : Matrix ι ι K) (i : ι) :
    X (Sum.inr i) - formalFreeInclusion (implicitL (implicitG F A) i).toMvPowerSeries -
      (implicitH (implicitG F A) i).toMvPowerSeries =
        ((A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)) *ᵥ
          (fun j => (F j).toMvPowerSeries)) i := by
  have hlinear : formalFreeInclusion (ι := ι)
      (implicitL (implicitG F A) i).toMvPowerSeries =
      (∑ a, MvPolynomial.C ((implicitG F A i).coeff (Finsupp.single (Sum.inl a) 1)) *
        MvPolynomial.X (Sum.inl a)).toMvPowerSeries := by
    simp only [formalFreeInclusion, implicitL, polynomial_series_sum,
      MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X,
      map_sum, map_mul, rename_C, rename_X]
    rfl
  rw [hlinear, implicitH, polynomial_series_sub]
  have hG : (implicitG F A i).toMvPowerSeries =
      X (Sum.inr i) - ((A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)) *ᵥ
        (fun j => (F j).toMvPowerSeries)) i := by
    simp only [implicitG, polynomial_series_sub, polynomial_series_sum,
      MvPolynomial.coe_X, MvPolynomial.coe_mul, MvPolynomial.coe_C,
      Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hG]
  abel
theorem formalPolynomial_ideal_eq_graph
    (F : ι → MvPolynomial (α ⊕ ι) K) (hF : ∀ i, (F i).coeff 0 = 0)
    (hdet : IsUnit (internalJacobian F).det) :
    ∃ (w : ι → MvPowerSeries α K) (hw : ∀ i, constantCoeff (w i) = 0),
      Ideal.span (Set.range (fun i => (F i).toMvPowerSeries)) = formalGraphIdeal w := by
  let A : Matrix ι ι K := (internalJacobian F)⁻¹
  let G := implicitG F A
  let L := fun i => (implicitL G i).toMvPowerSeries
  let H := fun i => (implicitH G i).toMvPowerSeries
  have hA : A * internalJacobian F = 1 := Matrix.nonsing_inv_mul _ hdet
  have hL : ∀ i, constantCoeff (L i) = 0 := implicitL_centered G
  have hH : ∀ i, Vanishes 2 (H i) := implicitH_quadratic G
    (implicitG_constant F A hF) (implicitG_internal_linear F A hA)
  obtain ⟨w, ⟨hw, hfixed⟩, _⟩ := centered_implicit_solution L H hL hH
  refine ⟨w, hw, ?_⟩
  have hu : IsUnit (A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)) := by
    apply ((A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)).isUnit_iff_isUnit_det).mpr
    have hmap := (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K).map_det A
    change MvPowerSeries.C A.det = (A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)).det at hmap
    rw [← hmap]
    exact (Matrix.isUnit_nonsing_inv_det _ hdet).map MvPowerSeries.C
  have hnorm : (fun i => X (Sum.inr i) - formalFreeInclusion (L i) - H i) =
      (A.map (MvPowerSeries.C : K →+* MvPowerSeries (α ⊕ ι) K)) *ᵥ
        (fun i => (F i).toMvPowerSeries) := by
    funext i
    exact formalPolynomial_normalization F A i
  calc
    Ideal.span (Set.range (fun i => (F i).toMvPowerSeries)) =
        Ideal.span (Set.range (fun i => X (Sum.inr i) - formalFreeInclusion (L i) - H i)) := by
      rw [hnorm]
      exact (vectorIdeal_unit_mulVec _ hu _).symm
    _ = formalGraphIdeal w := formalNormalized_ideal_eq_graph L H hH w hw hfixed
theorem formalPolynomial_quotient_exists
    (F : ι → MvPolynomial (α ⊕ ι) K) (hF : ∀ i, (F i).coeff 0 = 0)
    (hdet : IsUnit (internalJacobian F).det) :
    Nonempty ((MvPowerSeries (α ⊕ ι) K ⧸ Ideal.span
      (Set.range (fun i => (F i).toMvPowerSeries))) ≃ₐ[K] MvPowerSeries α K) := by
  obtain ⟨w, hw, heq⟩ := formalPolynomial_ideal_eq_graph F hF hdet
  exact ⟨(Ideal.quotientEquivAlgOfEq K heq).trans (formalGraphQuotientEquiv w hw)⟩
theorem formalPolynomial_ideal_isPrime
    (F : ι → MvPolynomial (α ⊕ ι) K) (hF : ∀ i, (F i).coeff 0 = 0)
    (hdet : IsUnit (internalJacobian F).det) :
    (Ideal.span (Set.range (fun i => (F i).toMvPowerSeries))).IsPrime := by
  obtain ⟨w, hw, heq⟩ := formalPolynomial_ideal_eq_graph F hF hdet
  rw [heq]
  exact formalGraphIdeal_isPrime w hw
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalJacobianIdealSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPowerSeries
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
variable {K α ι : Type} [Field K] [Fintype α] [Fintype ι]
theorem formalOrigin_localized_span_map
    (F : ι → MvPolynomial (α ⊕ ι) K) :
    (((Ideal.span (Set.range F)).map (algebraMap (MvPolynomial (α ⊕ ι) K)
      (AffineEtaleChart.base (K := K) (α := α ⊕ ι)).LocalRing)).map
        (AffineEtaleChart.base (K := K) (α := α ⊕ ι)).localExpansion.toRingHom) =
      Ideal.span (Set.range (fun i => (F i).toMvPowerSeries)) := by
  let E : AffineEtaleChart K (α ⊕ ι) := .base
  rw [Ideal.map_map, Ideal.map_span, ← Set.range_comp]
  apply congrArg (fun g : ι → MvPowerSeries (α ⊕ ι) K => Ideal.span (Set.range g))
  funext i
  change E.localExpansion (algebraMap (MvPolynomial (α ⊕ ι) K) E.LocalRing (F i)) = _
  change E.localExpansion (algebraMap E.S E.LocalRing (F i)) = _
  exact E.localExpansion_map (F i)
theorem localCenteredPolynomial_ideal_isPrime
    (F : ι → MvPolynomial (α ⊕ ι) K) (hF : ∀ i, (F i).coeff 0 = 0)
    (hdet : IsUnit (internalJacobian F).det) :
    ((Ideal.span (Set.range F)).map (algebraMap (MvPolynomial (α ⊕ ι) K)
      (AffineEtaleChart.base (K := K) (α := α ⊕ ι)).LocalRing)).IsPrime := by
  let E : AffineEtaleChart K (α ⊕ ι) := .base
  let I := (Ideal.span (Set.range F)).map
    (algebraMap (MvPolynomial (α ⊕ ι) K) E.LocalRing)
  let : Module.FaithfullyFlat E.LocalRing (MvPowerSeries (α ⊕ ι) K) :=
    E.localFaithfullyFlat
  have hmap : I.map (algebraMap E.LocalRing (MvPowerSeries (α ⊕ ι) K)) =
      Ideal.span (Set.range (fun i => (F i).toMvPowerSeries)) :=
    formalOrigin_localized_span_map F
  have : (I.map (algebraMap E.LocalRing (MvPowerSeries (α ⊕ ι) K))).IsPrime := by
    rw [hmap]
    exact formalPolynomial_ideal_isPrime F hF hdet
  have hprime := Ideal.comap_isPrime (algebraMap E.LocalRing (MvPowerSeries (α ⊕ ι) K))
    (I.map (algebraMap E.LocalRing (MvPowerSeries (α ⊕ ι) K)))
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hprime
  exact hprime
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackB.SkewPencil
noncomputable section
namespace DistinctDistances.TrackB
open LinearMap (BilinForm)
open scoped BigOperators
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
def alternatingForms : Submodule ℂ (BilinForm ℂ U) :=
  { add_mem' := fun hD hE => hD.add hE
    carrier := {D | D.IsAlt}
    zero_mem' := LinearMap.BilinForm.isAlt_zero
    smul_mem' := fun c _ hD => hD.smul c }
def skewPencil (Θ : Submodule ℂ (U × Module.Dual ℂ U)) (D : BilinForm ℂ U) :
    Θ →ₗ[ℂ] Module.Dual ℂ U :=
  LinearMap.comp ((LinearMap.snd ℂ U (Module.Dual ℂ U)) -
    LinearMap.comp D (LinearMap.fst ℂ U (Module.Dual ℂ U))) Θ.subtype
def projectedTangent (Θ : Submodule ℂ (U × Module.Dual ℂ U)) : Submodule ℂ U :=
  Θ.map (LinearMap.fst ℂ U (Module.Dual ℂ U))
def verticalTangent (Θ : Submodule ℂ (U × Module.Dual ℂ U)) :
    Submodule ℂ (Module.Dual ℂ U) :=
  Θ.comap (LinearMap.inr ℂ U (Module.Dual ℂ U))
def skewRestriction (A H : Submodule ℂ U) (D : BilinForm ℂ U) :
    A →ₗ[ℂ] Module.Dual ℂ H :=
  LinearMap.comp H.dualRestrict (LinearMap.comp D A.subtype)
def tangentProjection (Θ : Submodule ℂ (U × Module.Dual ℂ U)) :
    Θ →ₗ[ℂ] projectedTangent Θ where
  toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
theorem bilinear_bijective_of_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : BilinForm ℂ V) (h : Function.Injective B) :
    Function.Bijective B := by
  have hd : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) :=
    (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) hd).mp h⟩
namespace SquareSkewPencil
noncomputable def standardAlternating (k : ℕ) :
    BilinForm ℂ ((Fin k → ℂ) × (Fin k → ℂ)) :=
  LinearMap.mk₂ ℂ
    (fun x y => (∑ i, x.2 i * y.1 i) - ∑ i, x.1 i * y.2 i)
    (by intros; simp [add_mul, Finset.sum_add_distrib]; ring)
    (by
      intros
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum, mul_sub])
    (by intros; simp [mul_add, Finset.sum_add_distrib]; ring)
    (by
      intros
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_left_comm, ← Finset.mul_sum, mul_sub])
theorem standardAlternating_isAlt (k : ℕ) : (standardAlternating k).IsAlt := by
  intro x
  simp [standardAlternating, mul_comm]
theorem standardAlternating_injective (k : ℕ) :
    Function.Injective (standardAlternating k) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hx' : standardAlternating k x = 0 := hx
  have h1 : x.1 = 0 := by
    funext i
    have h := congrArg (fun f : Module.Dual ℂ ((Fin k → ℂ) × (Fin k → ℂ)) =>
      f (0, Pi.single i 1)) hx'
    simpa [standardAlternating, Pi.single_apply] using h
  have h2 : x.2 = 0 := by
    funext i
    have h := congrArg (fun f : Module.Dual ℂ ((Fin k → ℂ) × (Fin k → ℂ)) =>
      f (Pi.single i 1, 0)) hx'
    simpa [standardAlternating, Pi.single_apply] using h
  exact Prod.ext h1 h2
theorem even_dimensional_alternating_bijection
    (heven : Even (Module.finrank ℂ U)) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective D := by
  obtain ⟨k, hk⟩ := heven
  let E : U ≃ₗ[ℂ] ((Fin k → ℂ) × (Fin k → ℂ)) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hk)
  let D := (standardAlternating k).compl₁₂ E.toLinearMap E.toLinearMap
  have hD : D.IsAlt := fun x => standardAlternating_isAlt k (E x)
  have hinj : Function.Injective D := by
    intro x y hxy
    apply E.injective
    apply standardAlternating_injective k
    apply LinearMap.ext
    intro z
    have := congrArg (fun f : Module.Dual ℂ U => f (E.symm z)) hxy
    simpa [D] using this
  exact ⟨D, hD, bilinear_bijective_of_injective D hinj⟩
theorem alternating_bijection_has_regular_pencil_member (C J : BilinForm ℂ U)
    (hJ : J.IsAlt) (hbij : Function.Bijective J) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective (C - D) := by
  let E : U ≃ₗ[ℂ] Module.Dual ℂ U := LinearEquiv.ofBijective J hbij
  let T : Module.End ℂ U := E.symm.toLinearMap.comp C
  obtain ⟨t, ht⟩ := (Module.End.finite_spectrum T).exists_notMem
  have hunit : IsUnit (algebraMap ℂ (Module.End ℂ U) t - T) := by
    simpa only [spectrum.mem_iff, not_not] using ht
  have hinjT : Function.Injective (algebraMap ℂ (Module.End ℂ U) t - T) :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit)
  have hinj : Function.Injective (C - t • J) := by
    intro x y hxy
    apply hinjT
    apply E.injective
    have h : t • J x - C x = t • J y - C y := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, neg_sub] using
        congrArg Neg.neg hxy
    simpa [T, E, Algebra.algebraMap_eq_smul_one] using h
  exact ⟨t • J, hJ.smul t, bilinear_bijective_of_injective (C - t • J) hinj⟩
theorem even_dimensional_skew_perturbation (C : BilinForm ℂ U)
    (heven : Even (Module.finrank ℂ U)) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective (C - D) := by
  obtain ⟨J, hJ, hbij⟩ := even_dimensional_alternating_bijection heven
  exact alternating_bijection_has_regular_pencil_member C J hJ hbij
theorem odd_dimensional_nonalt_skew_perturbation (C : BilinForm ℂ U)
    (hodd : Odd (Module.finrank ℂ U)) (hnot : ¬ C.IsAlt) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective (C - D) := by
  classical
  change ¬ ∀ x, C x x = 0 at hnot
  obtain ⟨x, hxx⟩ := not_forall.mp hnot
  let f : Module.Dual ℂ U := C.flip x
  let H : Submodule ℂ U := LinearMap.ker f
  let rho : Module.Dual ℂ U := (C x x)⁻¹ • f
  have hrho : rho x = 1 := by simp [rho, f, hxx]
  have hf : Function.Surjective f := by
    intro c
    refine ⟨(c * (C x x)⁻¹) • x, ?_⟩
    simp [f, hxx]
  have hdim : 1 + Module.finrank ℂ H = Module.finrank ℂ U := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rwa [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at h
  have heven : Even (Module.finrank ℂ H) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    omega
  let pi : U →ₗ[ℂ] H :=
    (LinearMap.id - (LinearMap.toSpanSingleton ℂ U x).comp rho).codRestrict H (by
      intro v
      change f (v - rho v • x) = 0
      simp only [map_sub, map_smul, smul_eq_mul, rho, LinearMap.smul_apply]
      change f v - ((C x x)⁻¹ * f v) * (C x x) = 0
      rw [mul_right_comm, inv_mul_cancel₀ hxx, one_mul, sub_self])
  have hpi_x : pi x = 0 := by
    apply Subtype.ext
    change x - rho x • x = 0
    simp [hrho]
  have hpi_H : ∀ v : H, pi v = v := by
    intro v
    apply Subtype.ext
    change v.1 - rho v.1 • x = v.1
    have hv : f v.1 = 0 := v.2
    simp [rho, hv]
  let C' : BilinForm ℂ H := C.compl₁₂ H.subtype H.subtype
  obtain ⟨D', hD', hbij⟩ := even_dimensional_skew_perturbation C' heven
  let D : BilinForm ℂ U := D'.compl₁₂ pi pi
  have hD : D.IsAlt := fun v => hD' (pi v)
  have hinj : Function.Injective (C - D) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro v hv
    change v = 0
    have hv' : (C - D) v = 0 := hv
    have hfv : f v = 0 := by
      have h := congrArg (fun l : Module.Dual ℂ U => l x) hv'
      simpa [D, hpi_x, f] using h
    let w : H := ⟨v, hfv⟩
    have hpi_v : pi v = w := hpi_H w
    have hw : (C' - D') w = 0 := by
      apply LinearMap.ext
      intro z
      have h := congrArg (fun l : Module.Dual ℂ U => l z.1) hv'
      simpa [C', D, w, hpi_v, hpi_H z] using h
    have hw0 : w = 0 := hbij.1 (by simpa using hw)
    exact congrArg Subtype.val hw0
  exact ⟨D, hD, bilinear_bijective_of_injective (C - D) hinj⟩
end SquareSkewPencil
namespace MixedSkewPencil
section CoordinateForms
noncomputable def dotForm (n : ℕ) : BilinForm ℂ (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ∑ i, x i * y i)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])
theorem dotForm_injective (n : ℕ) : Function.Injective (dotForm n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  funext i
  have hx' : dotForm n x = 0 := hx
  have h := congrArg (fun f : Module.Dual ℂ (Fin n → ℂ) => f (Pi.single i 1)) hx'
  simpa [dotForm, Pi.single_apply] using h
variable {I V : Type*} [AddCommGroup I] [Module ℂ I]
  [AddCommGroup V] [Module ℂ V]
def leftEmbedding : (I × V) →ₗ[ℂ] (I × (V × V)) where
  toFun := fun x => (x.1, (x.2, 0))
  map_add' := by intros; simp
  map_smul' := by intros; simp
def rightEmbedding : (I × V) →ₗ[ℂ] (I × (V × V)) where
  toFun := fun x => (x.1, (0, x.2))
  map_add' := by intros; simp
  map_smul' := by intros; simp
noncomputable def evenMixedForm (J : BilinForm ℂ I) (n : ℕ) :
    BilinForm ℂ (I × ((Fin n → ℂ) × (Fin n → ℂ))) :=
  LinearMap.mk₂ ℂ
    (fun x y => J x.1 y.1 + dotForm n x.2.1 y.2.2 - dotForm n y.2.1 x.2.2)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
theorem evenMixedForm_isAlt (J : BilinForm ℂ I) (hJ : J.IsAlt) (n : ℕ) :
    (evenMixedForm J n).IsAlt := by
  intro x
  simp [evenMixedForm, hJ x.1]
variable [FiniteDimensional ℂ I]
theorem evenMixedForm_restriction_bijective (J : BilinForm ℂ I)
    (hJ : Function.Injective J) (n : ℕ) :
    Function.Bijective ((evenMixedForm J n).compl₁₂ leftEmbedding rightEmbedding) := by
  let P := (evenMixedForm J n).compl₁₂ leftEmbedding rightEmbedding
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    rintro ⟨c, a⟩ hx
    change (c, a) = 0
    have hx' : P (c, a) = 0 := hx
    have hJc : J c = 0 := by
      apply LinearMap.ext
      intro d
      have h := congrArg (fun f : Module.Dual ℂ (I × (Fin n → ℂ)) => f (d, 0)) hx'
      simpa [P, evenMixedForm, leftEmbedding, rightEmbedding] using h
    have hc0 : c = 0 := hJ (by simpa using hJc)
    have hda : dotForm n a = 0 := by
      apply LinearMap.ext
      intro b
      have h := congrArg (fun f : Module.Dual ℂ (I × (Fin n → ℂ)) => f (0, b)) hx'
      simpa [P, evenMixedForm, leftEmbedding, rightEmbedding] using h
    have ha0 : a = 0 := dotForm_injective n (by simpa using hda)
    exact Prod.ext hc0 ha0
  exact bilinear_bijective_of_injective P hinj
noncomputable def oddMixedForm (J : BilinForm ℂ I) (n : ℕ) :
    BilinForm ℂ ((I × ℂ) × ((ℂ × (Fin n → ℂ)) × (ℂ × (Fin n → ℂ)))) :=
  LinearMap.mk₂ ℂ
    (fun x y => J x.1.1 y.1.1 + x.1.2 * y.2.2.1 - y.1.2 * x.2.2.1 +
      x.2.1.1 * y.1.2 - y.2.1.1 * x.1.2 +
      dotForm n x.2.1.2 y.2.2.2 - dotForm n y.2.1.2 x.2.2.2)
    (by intros; simp [map_add, add_mul]; ring)
    (by intros; simp [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp [map_add, mul_add]; ring)
    (by intros; simp [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
theorem oddMixedForm_isAlt (J : BilinForm ℂ I) (hJ : J.IsAlt) (n : ℕ) :
    (oddMixedForm J n).IsAlt := by
  intro x
  simp only [oddMixedForm, LinearMap.mk₂_apply, hJ x.1.1]
  ring
theorem oddMixedForm_restriction_bijective (J : BilinForm ℂ I)
    (hJ : Function.Injective J) (n : ℕ) :
    Function.Bijective ((oddMixedForm J n).compl₁₂ leftEmbedding rightEmbedding) := by
  let P := (oddMixedForm J n).compl₁₂ leftEmbedding rightEmbedding
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    rintro ⟨⟨g, t⟩, ⟨u, a⟩⟩ hx
    change ((g, t), (u, a)) = 0
    have hx' : P ((g, t), (u, a)) = 0 := hx
    have hg : J g = 0 := by
      apply LinearMap.ext
      intro d
      have h := congrArg
        (fun f : Module.Dual ℂ ((I × ℂ) × (ℂ × (Fin n → ℂ))) => f ((d, 0), (0, 0))) hx'
      simpa [P, oddMixedForm, leftEmbedding, rightEmbedding] using h
    have hg0 : g = 0 := hJ (by simpa using hg)
    have ht : t = 0 := by
      have h := congrArg
        (fun f : Module.Dual ℂ ((I × ℂ) × (ℂ × (Fin n → ℂ))) => f ((0, 0), (1, 0))) hx'
      simpa [P, oddMixedForm, leftEmbedding, rightEmbedding] using h
    have hu : u = 0 := by
      have h := congrArg
        (fun f : Module.Dual ℂ ((I × ℂ) × (ℂ × (Fin n → ℂ))) => f ((0, 1), (0, 0))) hx'
      simpa [P, oddMixedForm, leftEmbedding, rightEmbedding] using h
    have hda : dotForm n a = 0 := by
      apply LinearMap.ext
      intro b
      have h := congrArg
        (fun f : Module.Dual ℂ ((I × ℂ) × (ℂ × (Fin n → ℂ))) => f ((0, 0), (0, b))) hx'
      simpa [P, oddMixedForm, leftEmbedding, rightEmbedding] using h
    have ha0 : a = 0 := dotForm_injective n (by simpa using hda)
    exact Prod.ext (Prod.ext hg0 ht) (Prod.ext hu ha0)
  exact bilinear_bijective_of_injective P hinj
end CoordinateForms
section Decomposition
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
theorem common_subspace_decomposition (A H : Submodule ℂ U) :
    ∃ (A0 : Submodule ℂ A) (H0 : Submodule ℂ H)
      (EA : (↥(A ⊓ H) × A0) ≃ₗ[ℂ] A) (EH : (↥(A ⊓ H) × H0) ≃ₗ[ℂ] H)
      (S : (↥(A ⊓ H) × (A0 × H0)) →ₗ[ℂ] U)
      (R : U →ₗ[ℂ] (↥(A ⊓ H) × (A0 × H0))),
      R.comp S = LinearMap.id ∧
      (∀ (c : ↥(A ⊓ H)) (a : A0), S (c, (a, 0)) = (EA (c, a) : U)) ∧
      (∀ (c : ↥(A ⊓ H)) (h : H0), S (c, (0, h)) = (EH (c, h) : U)) := by
  let I := A ⊓ H
  let IA : Submodule ℂ A := I.comap A.subtype
  let IH : Submodule ℂ H := I.comap H.subtype
  obtain ⟨A0, hA0⟩ := IA.exists_isCompl
  obtain ⟨H0, hH0⟩ := IH.exists_isCompl
  let iA : I ≃ₗ[ℂ] IA := (Submodule.comapSubtypeEquivOfLe inf_le_left).symm
  let iH : I ≃ₗ[ℂ] IH := (Submodule.comapSubtypeEquivOfLe inf_le_right).symm
  let EA : (I × A0) ≃ₗ[ℂ] A :=
    (iA.prodCongr (LinearEquiv.refl ℂ A0)).trans (IA.prodEquivOfIsCompl A0 hA0)
  let EH : (I × H0) ≃ₗ[ℂ] H :=
    (iH.prodCongr (LinearEquiv.refl ℂ H0)).trans (IH.prodEquivOfIsCompl H0 hH0)
  let S : (I × (A0 × H0)) →ₗ[ℂ] U :=
    { toFun := fun x => x.1.1 + x.2.1.1.1 + x.2.2.1.1
      map_add' := by
        intro x y
        change ((x.1 : U) + y.1) + ((x.2.1.1 : U) + y.2.1.1) +
            ((x.2.2.1 : U) + y.2.2.1) =
          ((x.1 : U) + x.2.1.1 + x.2.2.1) + ((y.1 : U) + y.2.1.1 + y.2.2.1)
        abel
      map_smul' := by intros; simp [smul_add] }
  have hS : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    rintro ⟨c, a, h⟩ hx
    change (c, a, h) = 0
    have hx' : (c : U) + (a.1 : U) + (h.1 : U) = 0 := hx
    have haH : (a.1 : U) ∈ H := by
      have heq : (a.1 : U) = -(c : U) - (h.1 : U) := by
        calc
          (a.1 : U) = ((c : U) + (a.1 : U) + (h.1 : U)) - c - h.1 := by abel
          _ = -(c : U) - (h.1 : U) := by rw [hx']; simp
      rw [heq]
      exact H.sub_mem (H.neg_mem c.2.2) h.1.2
    have haIA : a.1 ∈ IA := ⟨a.1.2, haH⟩
    have ha0 : a = 0 :=
      Submodule.eq_zero_of_coe_mem_of_disjoint hA0.disjoint.symm haIA
    have hhA : (h.1 : U) ∈ A := by
      have heq : (h.1 : U) = -(c : U) := by simpa [ha0] using eq_neg_of_add_eq_zero_right hx'
      rw [heq]
      exact A.neg_mem c.2.1
    have hhIH : h.1 ∈ IH := ⟨hhA, h.1.2⟩
    have hh0 : h = 0 :=
      Submodule.eq_zero_of_coe_mem_of_disjoint hH0.disjoint.symm hhIH
    have hc0 : c = 0 := by
      apply Subtype.ext
      simpa [ha0, hh0] using hx'
    exact Prod.ext hc0 (Prod.ext ha0 hh0)
  obtain ⟨R, hR⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hS)
  refine ⟨A0, H0, EA, EH, S, R, hR, ?_, ?_⟩
  · intro c a
    change (c : U) + (a.1 : U) + 0 = (c : U) + (a.1 : U)
    simp
  · intro c h
    change (c : U) + 0 + (h.1 : U) = (c : U) + (h.1 : U)
    simp
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
theorem restriction_bijective_of_coordinates (A H : Submodule ℂ U)
    (hdim : Module.finrank ℂ A = Module.finrank ℂ H)
    (E : A ≃ₗ[ℂ] M) (F : H ≃ₗ[ℂ] N) (D : BilinForm ℂ U)
    (P : M →ₗ[ℂ] Module.Dual ℂ N) (hP : Function.Injective P)
    (heval : ∀ (a : A) (h : H), D a.1 h.1 = P (E a) (F h)) :
    Function.Bijective (skewRestriction A H D) := by
  have hinj : Function.Injective (skewRestriction A H D) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro a ha
    change a = 0
    have ha' : skewRestriction A H D a = 0 := ha
    have hp : P (E a) = 0 := by
      apply LinearMap.ext
      intro n
      obtain ⟨h, rfl⟩ := F.surjective n
      have heq := congrArg (fun f : Module.Dual ℂ H => f h) ha'
      change D a.1 h.1 = 0 at heq
      rwa [heval a h] at heq
    have he0 : E a = 0 := hP (by simpa using hp)
    exact E.injective (by simpa using he0)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans Subspace.dual_finrank_eq.symm)).mp hinj⟩
variable {I' V : Type*} [AddCommGroup I'] [Module ℂ I']
  [AddCommGroup V] [Module ℂ V]
theorem lift_mixed_form (A H : Submodule ℂ U)
    (hdim : Module.finrank ℂ A = Module.finrank ℂ H)
    (A0 : Submodule ℂ A) (H0 : Submodule ℂ H)
    (EA : (↥(A ⊓ H) × A0) ≃ₗ[ℂ] A) (EH : (↥(A ⊓ H) × H0) ≃ₗ[ℂ] H)
    (R : U →ₗ[ℂ] (↥(A ⊓ H) × (A0 × H0)))
    (hrA : ∀ (c : ↥(A ⊓ H)) (a : A0), R (EA (c, a) : U) = (c, (a, 0)))
    (hrH : ∀ (c : ↥(A ⊓ H)) (h : H0), R (EH (c, h) : U) = (c, (0, h)))
    (EI : ↥(A ⊓ H) ≃ₗ[ℂ] I') (E0 : A0 ≃ₗ[ℂ] V) (F0 : H0 ≃ₗ[ℂ] V)
    (D0 : BilinForm ℂ (I' × (V × V))) (hD0 : D0.IsAlt)
    (hbij : Function.Bijective (D0.compl₁₂ leftEmbedding rightEmbedding)) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective (skewRestriction A H D) := by
  let T := EI.prodCongr (E0.prodCongr F0)
  let RD := T.toLinearMap.comp R
  let D := D0.compl₁₂ RD RD
  let E := EA.symm.trans (EI.prodCongr E0)
  let F := EH.symm.trans (EI.prodCongr F0)
  let P := D0.compl₁₂ leftEmbedding rightEmbedding
  have heval : ∀ (a : A) (h : H), D a.1 h.1 = P (E a) (F h) := by
    intro a h
    obtain ⟨⟨c, a0⟩, rfl⟩ := EA.surjective a
    obtain ⟨⟨d, h0⟩, rfl⟩ := EH.surjective h
    simp [D, RD, T, E, F, P, hrA, hrH, leftEmbedding, rightEmbedding]
  exact ⟨D, (fun x => hD0 (RD x)),
    restriction_bijective_of_coordinates A H hdim E F D P hbij.1 heval⟩
end Decomposition
end MixedSkewPencil
theorem different_subspaces_skew_restriction (A H : Submodule ℂ U)
    (hdim : Module.finrank ℂ A = Module.finrank ℂ H) (hne : A ≠ H) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ Function.Bijective (skewRestriction A H D) := by
  obtain ⟨A0, H0, EA, EH, S, R, hRS, hSA, hSH⟩ := MixedSkewPencil.common_subspace_decomposition A H
  have hrA : ∀ (c : ↥(A ⊓ H)) (a : A0), R (EA (c, a) : U) = (c, (a, 0)) := by
    intro c a
    rw [← hSA c a]
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hRS (c, (a, 0))
  have hrH : ∀ (c : ↥(A ⊓ H)) (h : H0), R (EH (c, h) : U) = (c, (0, h)) := by
    intro c h
    rw [← hSH c h]
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hRS (c, (0, h))
  let I := A ⊓ H
  have hEA : Module.finrank ℂ I + Module.finrank ℂ A0 = Module.finrank ℂ A := by
    simpa only [Module.finrank_prod] using EA.finrank_eq
  have hEH : Module.finrank ℂ I + Module.finrank ℂ H0 = Module.finrank ℂ H := by
    simpa only [Module.finrank_prod] using EH.finrank_eq
  have hd0 : Module.finrank ℂ A0 = Module.finrank ℂ H0 := by omega
  have hk : 1 ≤ Module.finrank ℂ A0 := by
    by_contra hbad
    have hiA : Module.finrank ℂ I = Module.finrank ℂ A := by omega
    have hiH : Module.finrank ℂ I = Module.finrank ℂ H := hiA.trans hdim
    have hIA : I = A := Submodule.eq_of_le_of_finrank_eq inf_le_left hiA
    have hIH : I = H := Submodule.eq_of_le_of_finrank_eq inf_le_right hiH
    exact hne (hIA.symm.trans hIH)
  rcases Nat.even_or_odd (Module.finrank ℂ I) with heven | hodd
  · let n := Module.finrank ℂ A0
    let E0 : A0 ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [n])
    let F0 : H0 ≃ₗ[ℂ] (Fin n → ℂ) :=
      LinearEquiv.ofFinrankEq _ _ (by simpa [n] using hd0.symm)
    obtain ⟨J, hJ, hbij⟩ := SquareSkewPencil.even_dimensional_alternating_bijection heven
    exact MixedSkewPencil.lift_mixed_form A H hdim A0 H0 EA EH R hrA hrH
      (LinearEquiv.refl ℂ I) E0 F0 (MixedSkewPencil.evenMixedForm J n)
      (MixedSkewPencil.evenMixedForm_isAlt J hJ n) (MixedSkewPencil.evenMixedForm_restriction_bijective J hbij.1 n)
  · obtain ⟨q, hq⟩ := hodd
    let W := (Fin q → ℂ) × (Fin q → ℂ)
    let n := Module.finrank ℂ A0 - 1
    let EI : I ≃ₗ[ℂ] (W × ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [W]; omega)
    let E0 : A0 ≃ₗ[ℂ] (ℂ × (Fin n → ℂ)) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [n]; omega)
    let F0 : H0 ≃ₗ[ℂ] (ℂ × (Fin n → ℂ)) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [n]; omega)
    let J := SquareSkewPencil.standardAlternating q
    exact MixedSkewPencil.lift_mixed_form A H hdim A0 H0 EA EH R hrA hrH EI E0 F0 (MixedSkewPencil.oddMixedForm J n)
      (MixedSkewPencil.oddMixedForm_isAlt J (SquareSkewPencil.standardAlternating_isAlt q) n)
      (MixedSkewPencil.oddMixedForm_restriction_bijective J (SquareSkewPencil.standardAlternating_injective q) n)
theorem everywhere_singular_square_skew_pencil (C : BilinForm ℂ U)
    (hsingular : ∀ D : BilinForm ℂ U, D.IsAlt → ¬ Function.Bijective (C - D)) :
    Odd (Module.finrank ℂ U) ∧ C.IsAlt := by
  have hodd : Odd (Module.finrank ℂ U) := by
    rcases Nat.even_or_odd (Module.finrank ℂ U) with heven | hodd
    · obtain ⟨D, hD, hbij⟩ := SquareSkewPencil.even_dimensional_skew_perturbation C heven
      exact False.elim (hsingular D hD hbij)
    · exact hodd
  refine ⟨hodd, ?_⟩
  by_contra hnot
  obtain ⟨D, hD, hbij⟩ := SquareSkewPencil.odd_dimensional_nonalt_skew_perturbation C hodd hnot
  exact hsingular D hD hbij
namespace PlaneSkewPencil
theorem plane_quotient_reduction (Θ : Submodule ℂ (U × Module.Dual ℂ U))
    (hΘ : Module.finrank ℂ Θ = Module.finrank ℂ U) :
    Module.finrank ℂ (projectedTangent Θ) =
      Module.finrank ℂ (verticalTangent Θ).dualCoannihilator ∧
    ∃ C : projectedTangent Θ →ₗ[ℂ] Module.Dual ℂ (verticalTangent Θ).dualCoannihilator,
      (∀ (x : Θ) (h : (verticalTangent Θ).dualCoannihilator),
        C (tangentProjection Θ x) h = x.1.2 h.1) ∧
      (∀ D : BilinForm ℂ U,
        Function.Bijective
          (C - skewRestriction (projectedTangent Θ) (verticalTangent Θ).dualCoannihilator D) →
        Function.Bijective (skewPencil Θ D)) := by
  let A := projectedTangent Θ
  let B := verticalTangent Θ
  let H := B.dualCoannihilator
  let P := tangentProjection Θ
  have hP : Function.Surjective P := by
    rintro ⟨a, ha⟩
    obtain ⟨w, hw, heq⟩ := ha
    exact ⟨⟨w, hw⟩, Subtype.ext heq⟩
  let K := LinearMap.ker P
  let f : K →ₗ[ℂ] B :=
    { toFun := fun k => ⟨k.1.1.2, by
        have hk : P k.1 = 0 := k.2
        have hk0 : k.1.1.1 = 0 := congrArg Subtype.val hk
        change (0, k.1.1.2) ∈ Θ
        have heq : (0, k.1.1.2) = k.1.1 := Prod.ext hk0.symm rfl
        rw [heq]
        exact k.1.2⟩
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have hx : P x.1 = 0 := x.2
      have hy : P y.1 = 0 := y.2
      exact (congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm
    · exact congrArg Subtype.val hxy
  have hf_surj : Function.Surjective f := by
    intro b
    let x : Θ := ⟨(0, b.1), b.2⟩
    have hx : P x = 0 := by apply Subtype.ext; rfl
    exact ⟨⟨x, hx⟩, rfl⟩
  let E := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hdimK : Module.finrank ℂ K = Module.finrank ℂ B := E.finrank_eq
  have hrank : Module.finrank ℂ A + Module.finrank ℂ B = Module.finrank ℂ Θ := by
    have h := LinearMap.finrank_range_add_finrank_ker P
    rwa [LinearMap.range_eq_top.mpr hP, finrank_top, hdimK] at h
  have hdimH := Subspace.finrank_add_finrank_dualCoannihilator_eq B
  have hdim : Module.finrank ℂ A = Module.finrank ℂ H := by
    change Module.finrank ℂ A = Module.finrank ℂ B.dualCoannihilator
    omega
  refine ⟨hdim, ?_⟩
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  let mu : Θ →ₗ[ℂ] Module.Dual ℂ U :=
    (LinearMap.snd ℂ U (Module.Dual ℂ U)).comp Θ.subtype
  let C : A →ₗ[ℂ] Module.Dual ℂ H := H.dualRestrict.comp (mu.comp s)
  have heval : ∀ (x : Θ) (h : H), C (P x) h = x.1.2 h.1 := by
    intro x h
    have hfst : (s (P x)).1.1 = x.1.1 := by
      have h := congrArg Subtype.val (LinearMap.congr_fun hs (P x))
      exact h
    let b : Module.Dual ℂ U := (s (P x)).1.2 - x.1.2
    have hb : b ∈ B := by
      change (0, b) ∈ Θ
      have ht := Θ.sub_mem (s (P x)).2 x.2
      have heq : (0, b) = (s (P x)).1 - x.1 := by
        apply Prod.ext
        · change 0 = (s (P x)).1.1 - x.1.1
          simp [hfst]
        · rfl
      rw [heq]
      exact ht
    have hz := (Submodule.mem_dualCoannihilator h.1).mp h.2 b hb
    change (s (P x)).1.2 h.1 - x.1.2 h.1 = 0 at hz
    exact sub_eq_zero.mp hz
  refine ⟨C, heval, ?_⟩
  intro D hbij
  have hinj : Function.Injective (skewPencil Θ D) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    have hx' : skewPencil Θ D x = 0 := hx
    have hCx : (C - skewRestriction A H D) (P x) = 0 := by
      apply LinearMap.ext
      intro h
      have heq := congrArg (fun l : Module.Dual ℂ U => l h.1) hx'
      change C (P x) h - D (P x).1 h.1 = 0
      rw [heval x h]
      exact heq
    have hPx : P x = 0 := hbij.1 (by simpa using hCx)
    have hx0 : x.1.1 = 0 := congrArg Subtype.val hPx
    have hy0 : x.1.2 = 0 := by
      change x.1.2 - D x.1.1 = 0 at hx'
      simpa [hx0] using hx'
    apply Subtype.ext
    exact Prod.ext hx0 hy0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hΘ.trans Subspace.dual_finrank_eq.symm)).mp hinj⟩
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
theorem regular_pencil_member (C J : M →ₗ[ℂ] N) (hJ : Function.Bijective J) :
    ∃ t : ℂ, Function.Bijective (C - t • J) := by
  let E : M ≃ₗ[ℂ] N := LinearEquiv.ofBijective J hJ
  let T : Module.End ℂ M := E.symm.toLinearMap.comp C
  obtain ⟨t, ht⟩ := (Module.End.finite_spectrum T).exists_notMem
  have hunit : IsUnit (algebraMap ℂ (Module.End ℂ M) t - T) := by
    simpa only [spectrum.mem_iff, not_not] using ht
  have hinjT : Function.Injective (algebraMap ℂ (Module.End ℂ M) t - T) :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit)
  have hinj : Function.Injective (C - t • J) := by
    intro x y hxy
    apply hinjT
    apply E.injective
    have h : t • J x - C x = t • J y - C y := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, neg_sub] using congrArg Neg.neg hxy
    simpa [T, E, Algebra.algebraMap_eq_smul_one] using h
  exact ⟨t, hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank E.finrank_eq).mp hinj⟩
end PlaneSkewPencil
theorem singular_skew_pencil_isotropic (Θ : Submodule ℂ (U × Module.Dual ℂ U))
    (hΘ : Module.finrank ℂ Θ = Module.finrank ℂ U)
    (hsingular : ∀ D : BilinForm ℂ U, D.IsAlt →
      ¬ Function.Bijective (skewPencil Θ D)) :
    ∀ x : Θ, x.1.2 x.1.1 = 0 := by
  obtain ⟨hdim, C, heval, hlift⟩ := PlaneSkewPencil.plane_quotient_reduction Θ hΘ
  let A := projectedTangent Θ
  let H := (verticalTangent Θ).dualCoannihilator
  let P := tangentProjection Θ
  have hsingC : ∀ D : BilinForm ℂ U, D.IsAlt →
      ¬ Function.Bijective (C - skewRestriction A H D) := by
    intro D hD hbij
    exact hsingular D hD (hlift D hbij)
  have hAH : A = H := by
    by_contra hne
    obtain ⟨J, hJ, hbij⟩ := different_subspaces_skew_restriction A H hdim hne
    obtain ⟨t, ht⟩ := PlaneSkewPencil.regular_pencil_member C (skewRestriction A H J) hbij
    apply hsingC (t • J) (hJ.smul t)
    have hscale : skewRestriction A H (t • J) = t • skewRestriction A H J := by
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro h
      rfl
    rwa [hscale]
  let F : A ≃ₗ[ℂ] H :=
    { toFun := fun a => ⟨a.1, hAH ▸ a.2⟩
      invFun := fun h => ⟨h.1, hAH.symm ▸ h.2⟩
      left_inv := by intro a; apply Subtype.ext; rfl
      right_inv := by intro h; apply Subtype.ext; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let C_A : BilinForm ℂ A := C.compl₂ F.toLinearMap
  have hsingA : ∀ Z : BilinForm ℂ A, Z.IsAlt → ¬ Function.Bijective (C_A - Z) := by
    intro Z hZ hbij
    obtain ⟨r, hr⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
    have hra : ∀ a : A, r a.1 = a := by
      intro a
      simpa [LinearMap.comp_apply, Submodule.subtype] using LinearMap.congr_fun hr a
    let D : BilinForm ℂ U := Z.compl₁₂ r r
    have hD : D.IsAlt := fun x => hZ (r x)
    apply hsingC D hD
    have hinj : Function.Injective (C - skewRestriction A H D) := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm ?_ bot_le
      intro a ha
      change a = 0
      have ha' : (C - skewRestriction A H D) a = 0 := ha
      have hCa : (C_A - Z) a = 0 := by
        apply LinearMap.ext
        intro a'
        have h := congrArg (fun l : Module.Dual ℂ H => l (F a')) ha'
        simpa [C_A, D, skewRestriction, F, hra] using h
      exact hbij.1 (by simpa using hCa)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim.trans Subspace.dual_finrank_eq.symm)).mp hinj⟩
  have hAlt := (everywhere_singular_square_skew_pencil C_A hsingA).2
  intro x
  exact (heval x (F (P x))).symm.trans (hAlt (P x))
theorem alternating_evaluation_surjective (v : U) (hv : v ≠ 0)
    (y : Module.Dual ℂ U) (hy : y v = 0) :
    ∃ D : BilinForm ℂ U, D.IsAlt ∧ D v = y := by
  obtain ⟨θ, hθ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let D : BilinForm ℂ U :=
    LinearMap.mk₂ ℂ (fun x z => θ x * y z - θ z * y x)
      (by
        intro x₁ x₂ z
        simp only [map_add, add_mul, mul_add]
        ring)
      (by
        intro c x z
        simp only [map_smul, smul_eq_mul]
        ring)
      (by
        intro x z₁ z₂
        simp only [map_add, add_mul, mul_add]
        ring)
      (by
        intro c x z
        simp only [map_smul, smul_eq_mul]
        ring)
  refine ⟨D, ?_, ?_⟩
  · intro x
    simp [D]
  · ext z
    simp [D, hθ, hy]
end DistinctDistances.TrackB
end

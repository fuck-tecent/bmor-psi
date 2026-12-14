import Mathlib
import Conjectures.Erdos.P1083.Part017
import Conjectures.Erdos.P1083.Part035

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.GenericLinearCutSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open scoped TensorProduct
local instance ddLocal319x5z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
def universalLinearEquation {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) : MvPolynomial σ R :=
  ∑ j, MvPolynomial.X j * MvPolynomial.C (v j)
theorem unit_linear_polynomial_radical {R : Type*} [CommRing R] [IsReduced R]
    (u : Rˣ) (b : R) :
    (Ideal.span {Polynomial.C (u : R) * Polynomial.X + Polynomial.C b}).IsRadical := by
  let a : R := -(↑u⁻¹ * b)
  have hua : (u : R) * a = -b := by
    dsimp only [a]
    rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
  have heq : Polynomial.C (u : R) * Polynomial.X + Polynomial.C b =
      Polynomial.C (u : R) * (Polynomial.X - Polynomial.C a) := by
    rw [mul_sub, ← Polynomial.C_mul, hua, Polynomial.C_neg, sub_neg_eq_add]
  rw [heq, Ideal.span_singleton_mul_left_unit (u.isUnit.map Polynomial.C)]
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective (Polynomial.quotientSpanXSubCAlgEquiv a).toRingHom
    (Polynomial.quotientSpanXSubCAlgEquiv a).injective
theorem universalLinearEquation_option_radical {R τ : Type*}
    [CommRing R] [IsReduced R] [Fintype τ] (v : Option τ → R)
    (hv : IsUnit (v none)) :
    (Ideal.span {universalLinearEquation v}).IsRadical := by
  obtain ⟨u, hu⟩ := hv
  let B := MvPolynomial τ R
  let e := MvPolynomial.optionEquivLeft R τ
  let b : B := ∑ j, MvPolynomial.X j * MvPolynomial.C (v (some j))
  have he : e (universalLinearEquation v) =
      Polynomial.C (MvPolynomial.C (u : R)) * Polynomial.X + Polynomial.C b := by
    simp only [e, universalLinearEquation, map_sum, Fintype.sum_option, map_add, map_mul,
      MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      MvPolynomial.optionEquivLeft_C, b, hu]
    rw [mul_comm Polynomial.X]
  have hmap : (Ideal.span {universalLinearEquation v}).map e.toRingHom =
      Ideal.span {Polynomial.C (MvPolynomial.C (u : R)) * Polynomial.X + Polynomial.C b} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (universalLinearEquation v)} = _
    rw [he]
  have hred := unit_linear_polynomial_radical (u.map MvPolynomial.C.toMonoidHom) b
  change (Ideal.span {Polynomial.C (MvPolynomial.C (u : R)) *
    Polynomial.X + Polynomial.C b}).IsRadical at hred
  have hc := hred.comap e.toRingHom
  rw [← hmap, Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
  exact hc
theorem universalLinearEquation_radical {R σ : Type*}
    [CommRing R] [IsReduced R] [Fintype σ] (v : σ → R)
    (i : σ) (hv : IsUnit (v i)) :
    (Ideal.span {universalLinearEquation v}).IsRadical := by
  let τ := {j : σ // j ≠ i}
  let f : Option τ ≃ σ := Equiv.optionSubtypeNe i
  let e := MvPolynomial.renameEquiv R f.symm
  have he : e (universalLinearEquation v) = universalLinearEquation (v ∘ f) := by
    simp only [e, universalLinearEquation, map_sum, map_mul,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact Fintype.sum_equiv f.symm _ _ (fun j => by simp)
  have hmap : (Ideal.span {universalLinearEquation v}).map e.toRingHom =
      Ideal.span {universalLinearEquation (v ∘ f)} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (universalLinearEquation v)} = _
    rw [he]
  have hred := universalLinearEquation_option_radical (v ∘ f) hv
  have hc := hred.comap e.toRingHom
  rw [← hmap, Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
  exact hc
abbrev universalLinearGenericRing {K R σ : Type}
    [Field K] [CommRing R] [Algebra K R] [Fintype σ] (v : σ → R) :=
  FractionRing (MvPolynomial σ K) ⊗[MvPolynomial σ K]
    (MvPolynomial σ R ⧸ Ideal.span {universalLinearEquation v})
theorem universalLinearEquation_generic_reduced {K R σ : Type}
    [Field K] [CommRing R] [Algebra K R] [IsReduced R] [Fintype σ]
    (v : σ → R) (i : σ) (hv : IsUnit (v i)) :
    IsReduced (universalLinearGenericRing (K := K) v) := by
  let P := MvPolynomial σ K
  let Q := MvPolynomial σ R ⧸ Ideal.span {universalLinearEquation v}
  let : IsReduced Q := (Ideal.isRadical_iff_quotient_reduced _).mp
    (universalLinearEquation_radical v i hv)
  let : Algebra Q (FractionRing P ⊗[P] Q) := Algebra.TensorProduct.rightAlgebra
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid Q (nonZeroDivisors P))
    (FractionRing P ⊗[P] Q) inferInstance
def linearCutChartCoordinates {n : ℕ} (V : ProjectiveVariety n) (i : Fin n)
    (j : Fin n) : Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)) :=
  algebraMap (Poly n ⧸ V.ideal) _ (Ideal.Quotient.mk V.ideal (MvPolynomial.X j))
local instance linearCutChartAlgebra {n : ℕ} (V : ProjectiveVariety n) (i : Fin n) :
    Algebra ℂ (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) :=
  Algebra.compHom _ (algebraMap ℂ (Poly n ⧸ V.ideal))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ReducedScalarExtensionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical TensorProduct
local instance ddLocal387x5z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem reduced_tensor_of_minimal_prime_quotients {K R E : Type}
    [Field K] [CommRing R] [Algebra K R] [IsReduced R] [IsNoetherianRing R]
    [CommRing E] [Algebra K E]
    (hprime : ∀ p ∈ (⊥ : Ideal R).minimalPrimes, IsReduced (E ⊗[K] (R ⧸ p))) :
    IsReduced (E ⊗[K] R) := by
  let Q := (⊥ : Ideal R).minimalPrimes
  let : Fintype Q := (Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)).fintype
  let B : Q → Type := fun q => R ⧸ q.val
  let f : R →ₐ[K] ∀ q : Q, B q := AlgHom.pi fun q => Ideal.Quotient.mkₐ K q.val
  have hf : Function.Injective f := by
    intro x y h
    have hz : x-y ∈ (⊥ : Ideal R).radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro p hp
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr (congrFun h ⟨p, hp⟩)
    rw [Ideal.isRadical_bot.radical, Ideal.mem_bot] at hz
    exact sub_eq_zero.mp hz
  let g : E ⊗[K] R →ₐ[K] E ⊗[K] (∀ q : Q, B q) :=
    Algebra.TensorProduct.map (AlgHom.id K E) f
  have hg : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  let : ∀ q : Q, IsReduced (E ⊗[K] B q) := fun q => hprime q.val q.property
  let e := Algebra.TensorProduct.piRight K E E B
  let : IsReduced (E ⊗[K] (∀ q : Q, B q)) := isReduced_of_injective e e.injective
  exact isReduced_of_injective g hg
theorem reduced_tensor_over_algClosed {K R E : Type}
    [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [IsReduced R] [IsNoetherianRing R] [CommRing E] [IsDomain E] [Algebra K E] :
    IsReduced (E ⊗[K] R) := by
  apply reduced_tensor_of_minimal_prime_quotients
  intro p hp
  let : p.IsPrime := hp.isPrime
  let : IsDomain (E ⊗[K] (R ⧸ p)) :=
    OAI.MaximalSeshadri.BertiniIntegral.tensorProduct_isDomain_general
  infer_instance
theorem reduced_tensor_finite_domain_charZero {K R E : Type}
    [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsReduced R] [IsNoetherianRing R] [CommRing E] [IsDomain E] [Algebra K E]
    [Module.Finite K E] : IsReduced (E ⊗[K] R) := by
  apply reduced_tensor_of_minimal_prime_quotients
  intro p hp
  let : p.IsPrime := hp.isPrime
  let : IsReduced ((R ⧸ p) ⊗[K] E) :=
    OAI.BoundaryOnly.FormalObstruction.AlgebraicReplacement.AnalyticReducedness.reduced_flat_domain_tensor
  let e := Algebra.TensorProduct.comm K E (R ⧸ p)
  exact isReduced_of_injective e e.injective
theorem reduced_tensor_algebraic_charZero {K R E : Type}
    [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsReduced R] [IsNoetherianRing R] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] : IsReduced (E ⊗[K] R) := by
  let : IsReduced (R ⊗[K] E) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro B hB
    let : Algebra.FiniteType K B := (B.fg_iff_finiteType).mp hB
    let : Algebra.IsIntegral K B := ⟨fun x =>
      (isIntegral_algHom_iff B.val Subtype.val_injective).mp
        (Algebra.IsAlgebraic.isAlgebraic x.val).isIntegral⟩
    let : Module.Finite K B := Algebra.IsIntegral.finite
    let : IsReduced (B ⊗[K] R) := reduced_tensor_finite_domain_charZero
    let e := Algebra.TensorProduct.comm K R B
    exact isReduced_of_injective e e.injective
  let e := Algebra.TensorProduct.comm K E R
  exact isReduced_of_injective e e.injective
theorem reduced_tensor_charZero_finiteType {K R E : Type}
    [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsReduced R] [Algebra.FiniteType K R] [Field E] [Algebra K E] :
    IsReduced (E ⊗[K] R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let Ω := AlgebraicClosure K
  let F := AlgebraicClosure E
  let A := Ω ⊗[K] R
  let : IsReduced A := reduced_tensor_algebraic_charZero
  let : Algebra.FiniteType Ω A := inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Ω A
  let f : Ω →ₐ[K] F := IsAlgClosed.lift
  let : Algebra Ω F := f.toRingHom.toAlgebra
  let : IsScalarTower K Ω F :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let : IsReduced (F ⊗[Ω] A) := reduced_tensor_over_algClosed
  let e := Algebra.TensorProduct.cancelBaseChange K Ω F F R
  let : IsReduced (F ⊗[K] R) := isReduced_of_injective e.symm e.symm.injective
  let g : E ⊗[K] R →ₐ[K] F ⊗[K] R :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K E F) (AlgHom.id K R)
  have hg : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K E F).toLinearMap (RingHom.injective (algebraMap E F))
  exact isReduced_of_injective g hg
abbrev universalLinearGeometricRing {K R σ : Type}
    [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    (v : σ → R) (E : Type) [Field E] [Algebra (FractionRing (MvPolynomial σ K)) E] :=
  let P := MvPolynomial σ K
  let F := FractionRing P
  let G := universalLinearGenericRing (K := K) v
  let _ : Algebra F G := Algebra.TensorProduct.leftAlgebra
  E ⊗[F] G
instance universalLinearGeometricRing_commRing {K R σ : Type}
    [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    (v : σ → R) (E : Type) [Field E] [Algebra (FractionRing (MvPolynomial σ K)) E] :
    CommRing (universalLinearGeometricRing (K := K) v E) := by
  let P := MvPolynomial σ K
  let F := FractionRing P
  let G := universalLinearGenericRing (K := K) v
  let : CommRing G := inferInstance
  let : Algebra F G := Algebra.TensorProduct.leftAlgebra
  change CommRing (E ⊗[F] G)
  infer_instance
theorem universalLinearEquation_geometric_generic_reduced {K R σ : Type}
    [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsReduced R] [Algebra.FiniteType K R] [Fintype σ]
    (v : σ → R) (i : σ) (hv : IsUnit (v i))
    (E : Type) [Field E] [Algebra (FractionRing (MvPolynomial σ K)) E] :
    IsReduced (universalLinearGeometricRing (K := K) v E) := by
  let P := MvPolynomial σ K
  let F := FractionRing P
  let Q := MvPolynomial σ R ⧸ Ideal.span {universalLinearEquation v}
  let G := universalLinearGenericRing (K := K) v
  let : Algebra F G := Algebra.TensorProduct.leftAlgebra
  let : Algebra.FiniteType P (MvPolynomial σ R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K P (MvPolynomial σ R)
  let : Algebra.FiniteType P Q := inferInstance
  let : Algebra.FiniteType F G := inferInstance
  let : IsReduced G := universalLinearEquation_generic_reduced v i hv
  exact reduced_tensor_charZero_finiteType (K := F) (R := G) (E := E)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalizedLinearCutSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
def localizedQuotientMap {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    Localization.Away x →+* Localization.Away (Ideal.Quotient.mk I x) :=
  IsLocalization.Away.map _ _ (Ideal.Quotient.mk I) x
theorem localizedQuotientMap_ker {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    RingHom.ker (localizedQuotientMap I x) =
      I.map (algebraMap R (Localization.Away x)) := by
  let S := Localization.Away x
  let B := Localization.Away (Ideal.Quotient.mk I x)
  ext z
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
  change localizedQuotientMap I x (IsLocalization.mk' S a s) = 0 ↔ _
  rw [localizedQuotientMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_zero_iff,
    IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers x)]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := t.property
    change Ideal.Quotient.mk I x ^ n = (t : R ⧸ I) at hn
    refine ⟨x ^ n, ⟨n, rfl⟩, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, hn]
    exact ht
  · rintro ⟨m, ⟨n, rfl⟩, hm⟩
    refine ⟨⟨Ideal.Quotient.mk I x ^ n, ⟨n, rfl⟩⟩, ?_⟩
    simpa only [map_mul, map_pow] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem localizedQuotientMap_surjective {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    Function.Surjective (localizedQuotientMap I x) := by
  let S := Localization.Away x
  let B := Localization.Away (Ideal.Quotient.mk I x)
  intro z
  obtain ⟨a, s, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (Ideal.Quotient.mk I x)) z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := s.property
  refine ⟨IsLocalization.mk' (M := Submonoid.powers x) S r ⟨x ^ n, ⟨n, rfl⟩⟩, ?_⟩
  rw [localizedQuotientMap, IsLocalization.Away.map, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  simpa only [map_pow] using hn
theorem localized_sum_ideal_radical_of_quotient_cut {R : Type*} [CommRing R]
    (I : Ideal R) (x ℓ : R)
    (h : (Ideal.span {(algebraMap (R ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I x)) (Ideal.Quotient.mk I ℓ))}).IsRadical) :
    ((I ⊔ Ideal.span {ℓ}).map (algebraMap R (Localization.Away x))).IsRadical := by
  let S := Localization.Away x
  let B := Localization.Away (Ideal.Quotient.mk I x)
  let g := localizedQuotientMap I x
  let J : Ideal S := Ideal.span {algebraMap R S ℓ}
  have hmap : J.map g =
      Ideal.span {algebraMap (R ⧸ I) B (Ideal.Quotient.mk I ℓ)} := by
    simp only [J, Ideal.map_span, Set.image_singleton, g, localizedQuotientMap,
      IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have hc := h.comap g
  rw [← hmap, Ideal.comap_map_of_surjective g (localizedQuotientMap_surjective I x),
    ← RingHom.ker_eq_comap_bot, localizedQuotientMap_ker, sup_comm] at hc
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  exact hc
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CountableLinearSpecializationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical TensorProduct
local instance ddLocal397x5z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem universalLinearEquation_injective_specialization_reduced
    {R A K σ : Type} [Field R] [CharZero R] [CommRing A] [Algebra R A]
    [IsReduced A] [Algebra.FiniteType R A] [Field K] [Algebra R K] [Fintype σ]
    (v : σ → A) (i : σ) (hv : IsUnit (v i))
    (f : MvPolynomial σ R →ₐ[R] K) (hf : Function.Injective f) :
    let := f.toRingHom.toAlgebra
    IsReduced (K ⊗[MvPolynomial σ R]
      (MvPolynomial σ A ⧸ Ideal.span {universalLinearEquation v})) := by
  let P := MvPolynomial σ R
  let F := FractionRing P
  let Q := MvPolynomial σ A ⧸ Ideal.span {universalLinearEquation v}
  let : Algebra P K := f.toRingHom.toAlgebra
  let g : F →ₐ[R] K := IsFractionRing.liftAlgHom hf
  let : Algebra F K := g.toRingHom.toAlgebra
  let : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun p => by
    exact (IsFractionRing.lift_algebraMap hf p).symm
  let : IsReduced (universalLinearGeometricRing (K := R) v K) :=
    universalLinearEquation_geometric_generic_reduced v i hv K
  let e := Algebra.TensorProduct.cancelBaseChange P F K K Q
  exact isReduced_of_injective e.symm e.symm.injective
theorem universalLinearEquation_specialized_tensor_radical
    {R A K σ : Type} [Field R] [CharZero R] [CommRing A] [Algebra R A]
    [IsReduced A] [Algebra.FiniteType R A] [Field K] [Algebra R K] [Fintype σ]
    (v : σ → A) (i : σ) (hv : IsUnit (v i))
    (f : MvPolynomial σ R →ₐ[R] K) (hf : Function.Injective f) :
    (Ideal.span {∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v j} :
      Ideal (K ⊗[R] A)).IsRadical := by
  let P := MvPolynomial σ R
  let B := MvPolynomial σ A
  let I : Ideal B := Ideal.span {universalLinearEquation v}
  let : Algebra P K := f.toRingHom.toAlgebra
  let : IsScalarTower R P K :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : IsReduced (K ⊗[P] (B ⧸ I)) :=
    universalLinearEquation_injective_specialization_reduced v i hv f hf
  obtain ⟨e, heC, heX⟩ :=
    OAI.MaximalSeshadri.BertiniIntegral.mvPolynomial_parameter_tensor (R := R) (K := K) (A := A) (σ := σ)
  let J : Ideal (K ⊗[R] A) := Ideal.span {∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v j}
  have he : e (1 ⊗ₜ[P] universalLinearEquation v) =
      ∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v j := by
    rw [universalLinearEquation, TensorProduct.tmul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (1 : K) ⊗ₜ[P] (MvPolynomial.X j * MvPolynomial.C (v j)) =
      ((1 : K) ⊗ₜ[P] (MvPolynomial.X j : B)) *
        ((1 : K) ⊗ₜ[P] MvPolynomial.C (v j)) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    rw [map_mul, heX, heC, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  have hJ : J = (I.map
      (Algebra.TensorProduct.includeRight : B →ₐ[P] K ⊗[P] B).toRingHom).map e.toRingHom := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {e (1 ⊗ₜ[P] universalLinearEquation v)}
    rw [he]
  let q := (Algebra.TensorProduct.tensorQuotientEquiv K B K I).trans
    (Ideal.quotientEquivAlg _ J e hJ)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective q.symm q.symm.injective
theorem reduced_linear_equation_over_model
    {R A K B σ : Type} [Field R] [CharZero R] [CommRing A] [Algebra R A]
    [IsReduced A] [Algebra.FiniteType R A] [Field K] [Algebra R K]
    [CommRing B] [Algebra K B] [Fintype σ]
    (e : (K ⊗[R] A) ≃ₐ[K] B) (v₀ : σ → A) (v : σ → B)
    (hcoords : ∀ j, e (1 ⊗ₜ[R] v₀ j) = v j)
    (i : σ) (hv : IsUnit (v₀ i))
    (f : MvPolynomial σ R →ₐ[R] K) (hf : Function.Injective f) :
    (Ideal.span {∑ j, algebraMap K B (f (MvPolynomial.X j)) * v j}).IsRadical := by
  have hr := universalLinearEquation_specialized_tensor_radical v₀ i hv f hf
  let I : Ideal (K ⊗[R] A) := Ideal.span {∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v₀ j}
  let J : Ideal B := Ideal.span {∑ j, algebraMap K B (f (MvPolynomial.X j)) * v j}
  have he (a : K) (b : A) : e (a ⊗ₜ[R] b) = algebraMap K B a * e (1 ⊗ₜ[R] b) := by
    rw [show a ⊗ₜ[R] b = a • ((1 : K) ⊗ₜ[R] b) by
      rw [TensorProduct.smul_tmul']; simp]
    rw [map_smul, Algebra.smul_def]
  have hJ : J = I.map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {e (∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v₀ j)}
    have hsum : e (∑ j, f (MvPolynomial.X j) ⊗ₜ[R] v₀ j) =
        ∑ j, algebraMap K B (f (MvPolynomial.X j)) * v j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [he, hcoords]
    rw [hsum]
  let : IsReduced ((K ⊗[R] A) ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hr
  let q := Ideal.quotientEquivAlg I J e hJ
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective q.symm q.symm.injective
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ScalarModelDescentSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped TensorProduct
theorem scalar_model_reduced_and_unit {R K A B : Type}
    [Field R] [Field K] [Algebra R K] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra K B] [IsReduced B]
    (e : (K ⊗[R] A) ≃ₐ[K] B) (a u : A)
    (h : e (1 ⊗ₜ[R] a) * e (1 ⊗ₜ[R] u) = 1) :
    IsReduced A ∧ IsUnit a := by
  let g : A →+* B := e.toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A).toRingHom
  have hg : Function.Injective g := e.injective.comp
    (Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap R K)))
  refine ⟨isReduced_of_injective g hg, isUnit_iff_exists_inv.mpr ⟨u, ?_⟩⟩
  apply hg
  rw [map_mul, map_one]
  exact h
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CountableLinearModelSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical TensorProduct
open Polynomial
local instance ddLocal399x6z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem reduced_countable_model_with_unit {K A : Type} {n : ℕ}
    [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A]
    (v : Fin n → A) (i : Fin n) (hv : IsUnit (v i))
    (c : Set K) (hc : c.Countable) :
    ∃ (S : Subfield K), Countable S ∧ c ⊆ S ∧
      ∃ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) S))
        (e : (K ⊗[S] (MvPolynomial (Fin m) S ⧸ I)) ≃ₐ[K] A)
        (v₀ : Fin n → MvPolynomial (Fin m) S ⧸ I),
        (∀ j, e (1 ⊗ₜ[S] v₀ j) = v j) ∧
        IsReduced (MvPolynomial (Fin m) S ⧸ I) ∧ IsUnit (v₀ i) := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨S, hS, hcS, m, I, e, w₀, hw⟩ :=
    OAI.MaximalSeshadri.BertiniIntegral.countable_model_with_elements
      (Fin.snoc v u) c hc
  have hrel : e (1 ⊗ₜ[S] w₀ i.castSucc) * e (1 ⊗ₜ[S] w₀ (Fin.last n)) = 1 := by
    rw [hw, hw, Fin.snoc_castSucc, Fin.snoc_last]
    exact hu
  obtain ⟨hred, hunit⟩ := scalar_model_reduced_and_unit e
    (w₀ i.castSucc) (w₀ (Fin.last n)) hrel
  refine ⟨S, hS, hcS, m, I, e, (fun j => w₀ j.castSucc), ?_, hred, hunit⟩
  intro j
  simpa only [Fin.snoc_castSucc] using hw j.castSucc
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem reduced_linear_equation_countable_field {K A : Type} {n : ℕ}
    [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsReduced A]
    (v : Fin n → A) (i : Fin n) (hv : IsUnit (v i))
    (c : Set K) (hc : c.Countable) :
    ∃ S : Subfield K, Countable S ∧ c ⊆ S ∧
      ∀ f : MvPolynomial (Fin n) S →ₐ[S] K, Function.Injective f →
        (Ideal.span {∑ j, algebraMap K A (f (MvPolynomial.X j)) * v j}).IsRadical := by
  obtain ⟨S, hS, hcS, m, I, e, v₀, hcoords, hred, hunit⟩ :=
    reduced_countable_model_with_unit v i hv c hc
  let : IsReduced (MvPolynomial (Fin m) S ⧸ I) := hred
  refine ⟨S, hS, hcS, fun f hf => ?_⟩
  exact reduced_linear_equation_over_model e v₀ v hcoords i hunit f hf
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LinearParameterAvoidanceSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open Polynomial
local instance ddLocal400x5z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem injective_linear_parameters_ne_zero {R K σ : Type}
    [Field R] [Field K] [Algebra R K] [Fintype σ]
    (f : MvPolynomial σ R →ₐ[R] K) (hf : Function.Injective f)
    (x : σ → R) (hx : ∃ i, x i ≠ 0) :
    ∑ j, f (MvPolynomial.X j) * algebraMap R K (x j) ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  let p : MvPolynomial σ R := ∑ j, MvPolynomial.X j * MvPolynomial.C (x j)
  have hp : p ≠ 0 := by
    intro hz
    have he := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : R) else 0)) hz
    have hev : MvPolynomial.eval (fun j => if j = i then (1 : R) else 0) p = x i := by
      simp [p, ite_mul]
    rw [hev, map_zero] at he
    exact hi he
  intro hz
  have hC (r : R) : f (MvPolynomial.C r) = algebraMap R K r := f.commutes r
  have hfp : f p = 0 := by
    simpa only [p, map_sum, map_mul, hC] using hz
  exact hp (hf (hfp.trans (map_zero f).symm))
theorem simultaneous_reduced_linear_equations_avoiding {K ι τ : Type} {n : ℕ}
    [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Countable ι] [Countable τ]
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, Algebra K (A t)]
    [∀ t, Algebra.FiniteType K (A t)] [∀ t, IsReduced (A t)]
    (v : ∀ t, Fin n → A t) (i : ι → Fin n) (hv : ∀ t, IsUnit (v t (i t)))
    (x : τ → Fin n → K) (hx : ∀ t, ∃ j, x t j ≠ 0) :
    ∃ α : Fin n → K,
      (∀ t, (Ideal.span {∑ j, algebraMap K (A t) (α j) * v t j}).IsRadical) ∧
      ∀ t, ∑ j, α j * x t j ≠ 0 := by
  let P (t : ι) (α : Fin n → K) (_ : K) : Prop :=
    (Ideal.span {∑ j, algebraMap K (A t) (α j) * v t j}).IsRadical
  have hP t : ∃ S : Subfield K, Countable S ∧
      ∀ f : (MvPolynomial (Fin n) S)[X] →ₐ[S] K, Function.Injective f →
        P t (fun j => f (C (MvPolynomial.X j))) (f X) := by
    obtain ⟨S, hS, _, h⟩ := reduced_linear_equation_countable_field
      (v t) (i t) (hv t) (∅ : Set K) Set.countable_empty
    refine ⟨S, hS, fun f hf => ?_⟩
    exact h (f.comp Polynomial.CAlgHom) (hf.comp Polynomial.C_injective)
  let c : Set K := ⋃ t, Set.range (x t)
  have hc : c.Countable := Set.countable_iUnion fun t => Set.countable_range (x t)
  obtain ⟨S, hS, hcS, h⟩ :=
    OAI.MaximalSeshadri.BertiniIntegral.simultaneous_generic_hyperplane_parameters P hP c hc
  let : Countable S := hS
  obtain ⟨f, hf⟩ :=
    OAI.MaximalSeshadri.BertiniIntegral.independent_hyperplane_parameters (σ := Fin n) S
  refine ⟨fun j => f (C (MvPolynomial.X j)), h f hf, ?_⟩
  intro t
  let x₀ : Fin n → S := fun j => ⟨x t j, hcS (Set.mem_iUnion.mpr ⟨t, j, rfl⟩)⟩
  have hx₀ : ∃ j, x₀ j ≠ 0 := by
    obtain ⟨j, hj⟩ := hx t
    exact ⟨j, fun hz => hj (congrArg Subtype.val hz)⟩
  exact injective_linear_parameters_ne_zero (f.comp Polynomial.CAlgHom)
    (hf.comp Polynomial.C_injective) x₀ hx₀
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveReducedLinearFormSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal401x5z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance linearCutChartAlgebraHere {n : ℕ} (V : ProjectiveVariety n) (i : Fin n) :
    Algebra ℂ (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) :=
  linearCutChartAlgebra V i
def coefficientLinearForm {n : ℕ} (α : Fin n → ℂ) : Poly n :=
  ∑ j, MvPolynomial.C (α j) * MvPolynomial.X j
theorem coefficientLinearForm_homogeneous {n : ℕ} (α : Fin n → ℂ) :
    (coefficientLinearForm α).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C _ (α j)).mul (MvPolynomial.isHomogeneous_X _ j)
theorem coefficientLinearForm_eval {n : ℕ} (α : Fin n → ℂ) (x : Point n) :
    MvPolynomial.eval x (coefficientLinearForm α) = ∑ j, α j * x j := by
  simp [coefficientLinearForm]
theorem linearCutChart_finiteType {n : ℕ} (V : ProjectiveVariety n) (i : Fin n) :
    Algebra.FiniteType ℂ
      (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) := by
  let Q := Poly n ⧸ V.ideal
  let B := Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))
  let : Algebra.FiniteType ℂ Q := inferInstance
  apply RingHom.finiteType_algebraMap.mp
  change ((algebraMap Q B).comp (algebraMap ℂ Q)).FiniteType
  exact RingHom.FiniteType.comp
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Q B))
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ Q))
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem coefficientLinearForm_chart {n : ℕ} (V : ProjectiveVariety n)
    (i : Fin n) (α : Fin n → ℂ) :
    algebraMap (Poly n ⧸ V.ideal)
      (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)))
      (Ideal.Quotient.mk V.ideal (coefficientLinearForm α)) =
      ∑ j, algebraMap ℂ
        (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) (α j) *
        linearCutChartCoordinates V i j := by
  simp only [coefficientLinearForm, map_sum, map_mul, linearCutChartCoordinates]
  rfl
theorem projective_family_reduced_linear_form {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    ∃ ℓ : Poly n, ℓ.IsHomogeneous 1 ∧
      (∀ V ∈ F, ℓ ∉ V.ideal) ∧ ReducedLinearCutCharts (ProjectiveFamily.locus F) ℓ := by
  let V := ProjectiveFamily.locus F
  let A : Fin n → Type := fun i =>
    Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))
  let : ∀ i, CommRing (A i) := fun i => inferInstance
  let : ∀ i, Algebra ℂ (A i) := fun i => linearCutChartAlgebra V i
  let : ∀ i, Algebra.FiniteType ℂ (A i) := fun i => linearCutChart_finiteType V i
  let : IsReduced (Poly n ⧸ V.ideal) :=
    (Ideal.isRadical_iff_quotient_reduced V.ideal).mp V.isRadical
  let : ∀ i, IsReduced (A i) := fun i => inferInstance
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum)
  have hunit (i : Fin n) : IsUnit (linearCutChartCoordinates V i i) := by
    change IsUnit (algebraMap (Poly n ⧸ V.ideal)
      (Localization.Away (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)))
      (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)))
    exact IsLocalization.Away.algebraMap_isUnit _
  have hpoints (W : F) : ∃ p : ProjectivePoint n, p ∈ W.val.points :=
    ProjectiveFamily.irreducible_points_nonempty W.val (hF W.val W.property)
  choose p hp using hpoints
  let x : F → Fin n → ℂ := fun W => (p W).rep
  have hx (W : F) : ∃ j, x W j ≠ 0 := by
    by_contra h
    push Not at h
    apply (p W).rep_nonzero
    funext j
    exact h j
  obtain ⟨α, hcut, havoid⟩ := simultaneous_reduced_linear_equations_avoiding
    A (linearCutChartCoordinates V) id hunit x hx
  refine ⟨coefficientLinearForm α, coefficientLinearForm_homogeneous α, ?_, ?_⟩
  · intro W hW hmem
    let w : F := ⟨W, hW⟩
    have hz := hp w (p w).rep (p w).rep_nonzero (Projectivization.mk_rep (p w))
      (coefficientLinearForm α) hmem
    apply havoid w
    simpa only [MvPolynomial.aeval_eq_eval, coefficientLinearForm_eval] using hz
  · intro i
    apply localized_sum_ideal_radical_of_quotient_cut V.ideal (MvPolynomial.X i)
    rw [coefficientLinearForm_chart]
    exact hcut i
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ZeroDimSectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
local instance ddLocal437x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
abbrev ProjectiveLinearForms (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1
private def projectiveLinearFormEval {n : ℕ} (x : Point n) :
    ProjectiveLinearForms n →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval x).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1).subtype
@[simp] private theorem projectiveLinearFormEval_apply {n : ℕ} (x : Point n)
    (ℓ : ProjectiveLinearForms n) :
    projectiveLinearFormEval x ℓ = MvPolynomial.eval x ℓ.val := by
  simp [projectiveLinearFormEval, MvPolynomial.aeval_eq_eval]
private theorem projectiveLinearFormEval_ker_ne_top {n : ℕ} (x : Point n) (hx : x ≠ 0) :
    LinearMap.ker (projectiveLinearFormEval x) ≠ ⊤ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    have hall : ∀ i : Fin n, x i = 0 := by
      intro i
      by_contra hxi
      exact h ⟨i, hxi⟩
    exact hx (funext hall)
  let f : ProjectiveLinearForms n :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
  have hf : f ∉ LinearMap.ker (projectiveLinearFormEval x) := by
    intro h
    have hzero := LinearMap.mem_ker.mp h
    have hxi : x i = 0 := by
      simpa [f] using hzero
    exact hi hxi
  intro htop
  have hmem : f ∈ LinearMap.ker (projectiveLinearFormEval x) := by
    rw [htop]
    exact Submodule.mem_top
  exact hf hmem
theorem projective_zeroDim_points_subsingleton {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (hdim : V.dimension = 0) : V.points.Subsingleton := by
  intro p hp q hq
  let bad : Fin 2 → Submodule ℂ (ProjectiveLinearForms n) := fun i =>
    if i = 0 then LinearMap.ker (projectiveLinearFormEval p.rep)
    else LinearMap.ker (projectiveLinearFormEval q.rep)
  have hbad : ∀ i, bad i ≠ ⊤ := by
    intro i
    fin_cases i
    · simpa [bad] using projectiveLinearFormEval_ker_ne_top p.rep p.rep_nonzero
    · simpa [bad] using projectiveLinearFormEval_ker_ne_top q.rep q.rep_nonzero
  obtain ⟨ℓ, hℓ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  have hℓp : MvPolynomial.eval p.rep ℓ.val ≠ 0 := by
    intro hz
    have hmem : ℓ ∈ LinearMap.ker (projectiveLinearFormEval p.rep) := by
      apply LinearMap.mem_ker.mpr
      simpa only [projectiveLinearFormEval_apply] using hz
    exact hℓ 0 (by simpa [bad] using hmem)
  have hℓq : MvPolynomial.eval q.rep ℓ.val ≠ 0 := by
    intro hz
    have hmem : ℓ ∈ LinearMap.ker (projectiveLinearFormEval q.rep) := by
      apply LinearMap.mem_ker.mpr
      simpa only [projectiveLinearFormEval_apply] using hz
    exact hℓ 1 (by simpa [bad] using hmem)
  have hpCone : p.rep ∈ V.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).mp (by simpa using hp)
  have hqCone : q.rep ∈ V.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff V q.rep q.rep_nonzero).mp (by simpa using hq)
  have hℓV : ℓ.val ∉ V.ideal := by
    intro hmem
    exact hℓp (by simpa only [MvPolynomial.aeval_eq_eval] using hpCone ℓ.val hmem)
  let A := projectiveLinearSlice V ℓ.val
  have hAirr : A.IsIrreducible :=
    linearSlice_irreducible V hV ℓ.val ℓ.property hℓV
  have hAdim : A.dimension = 0 := by
    dsimp [A]
    rw [linearSlice_dimension V hV ℓ.val ℓ.property hℓV]
    exact hdim
  let cp : ℂ := (MvPolynomial.eval p.rep ℓ.val)⁻¹
  let cq : ℂ := (MvPolynomial.eval q.rep ℓ.val)⁻¹
  have hcp : cp ≠ 0 := inv_ne_zero hℓp
  have hcq : cq ≠ 0 := inv_ne_zero hℓq
  let yp : Point n := cp • p.rep
  let yq : Point n := cq • q.rep
  have hyp0 : yp ≠ 0 := smul_ne_zero hcp p.rep_nonzero
  have hyq0 : yq ≠ 0 := smul_ne_zero hcq q.rep_nonzero
  have hypA : yp ∈ A.points := by
    rw [linearSlice_points]
    refine ⟨cone_smul_mem V p.rep hpCone cp, ?_⟩
    change MvPolynomial.eval (cp • p.rep) ℓ.val = 1
    rw [Bridges.homogeneous_eval_smul ℓ.val ℓ.property]
    simp [cp, hℓp]
  have hyqA : yq ∈ A.points := by
    rw [linearSlice_points]
    refine ⟨cone_smul_mem V q.rep hqCone cq, ?_⟩
    change MvPolynomial.eval (cq • q.rep) ℓ.val = 1
    rw [Bridges.homogeneous_eval_smul ℓ.val ℓ.property]
    simp [cq, hℓq]
  obtain ⟨z, hAz, _⟩ := zeroDim_irreducible_data A hAirr hAdim
  have hypz : yp = z := by
    have hz : yp ∈ ({z} : Set (Point n)) := by rw [← hAz]; exact hypA
    exact Set.mem_singleton_iff.mp hz
  have hyqz : yq = z := by
    have hz : yq ∈ ({z} : Set (Point n)) := by rw [← hAz]; exact hyqA
    exact Set.mem_singleton_iff.mp hz
  have hpY : Projectivization.mk ℂ yp hyp0 = p := by
    calc
      Projectivization.mk ℂ yp hyp0 = Projectivization.mk ℂ p.rep p.rep_nonzero := by
        apply (Projectivization.mk_eq_mk_iff' ℂ yp p.rep hyp0 p.rep_nonzero).2
        exact ⟨cp, rfl⟩
      _ = p := by simp
  have hqY : Projectivization.mk ℂ yq hyq0 = q := by
    calc
      Projectivization.mk ℂ yq hyq0 = Projectivization.mk ℂ q.rep q.rep_nonzero := by
        apply (Projectivization.mk_eq_mk_iff' ℂ yq q.rep hyq0 q.rep_nonzero).2
        exact ⟨cq, rfl⟩
      _ = q := by simp
  have hypq : yp = yq := hypz.trans hyqz.symm
  have hprojYQ : Projectivization.mk ℂ yp hyp0 = Projectivization.mk ℂ yq hyq0 := by
    apply (Projectivization.mk_eq_mk_iff' ℂ yp yq hyp0 hyq0).2
    exact ⟨1, by simpa [hypq]⟩
  calc
    p = Projectivization.mk ℂ yp hyp0 := hpY.symm
    _ = Projectivization.mk ℂ yq hyq0 := hprojYQ
    _ = q := hqY
private def chosenProjectivePoint {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (V : F) : ProjectivePoint n :=
  Classical.choose (ProjectiveFamily.irreducible_points_nonempty V.val (hF V.val V.property))
private theorem chosenProjectivePoint_mem {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (V : F) : chosenProjectivePoint F hF V ∈ V.val.points :=
  Classical.choose_spec (ProjectiveFamily.irreducible_points_nonempty V.val (hF V.val V.property))
private def chosenProjectiveConePoint {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (V : F) : NonzeroConePoint V.val := by
  let p := chosenProjectivePoint F hF V
  have hp := chosenProjectivePoint_mem F hF V
  exact ⟨p.rep, p.rep_nonzero,
    (ProjectiveVariety.mem_points_mk_iff V.val p.rep p.rep_nonzero).mp (by simpa using hp)⟩
theorem regularSection_zeroDim_evaluation {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    ∃ ev : regularSectionSpace (ProjectiveFamily.locus F) D →ₗ[ℂ] (F → ℂ),
      Function.Injective ev := by
  have hirr : ∀ V ∈ F, V.IsIrreducible := fun V hV => (hF V hV).1
  let pF : (V : F) → NonzeroConePoint (ProjectiveFamily.locus F) := fun V =>
    nonzeroConeInclusion (ProjectiveFamily.locus F) V.val
      (projective_family_member_subvariety F V.val V.property)
      (chosenProjectiveConePoint F hirr V)
  let ev : regularSectionSpace (ProjectiveFamily.locus F) D →ₗ[ℂ] (F → ℂ) :=
    LinearMap.pi (fun V => (LinearMap.proj (pF V)).comp
      (regularSectionSpace (ProjectiveFamily.locus F) D).subtype)
  refine ⟨ev, ?_⟩
  intro s t he
  apply Subtype.ext
  funext x
  have hpX : Projectivization.mk ℂ x.val x.property.1 ∈ (ProjectiveFamily.locus F).points :=
    (ProjectiveVariety.mem_points_mk_iff _ x.val x.property.1).2 x.property.2
  rw [ProjectiveFamily.points_locus] at hpX
  simp only [Set.mem_iUnion] at hpX
  obtain ⟨V, hV, hpXV⟩ := hpX
  let v : F := ⟨V, hV⟩
  let p := chosenProjectivePoint F hirr v
  have hpV : p ∈ V.points := chosenProjectivePoint_mem F hirr v
  have hpX' : Projectivization.mk ℂ x.val x.property.1 ∈ V.points := hpXV
  have hproj : Projectivization.mk ℂ x.val x.property.1 = p :=
    projective_zeroDim_points_subsingleton V (hirr V hV) (hF V hV).2 hpX' hpV
  have hproj' : Projectivization.mk ℂ x.val x.property.1 =
      Projectivization.mk ℂ p.rep p.rep_nonzero := by simpa using hproj
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ x.val p.rep x.property.1 p.rep_nonzero).mp hproj'
  have hcn : c ≠ 0 := by
    intro hczero
    apply x.property.1
    calc
      x.val = c • p.rep := hc.symm
      _ = 0 := by simp [hczero]
  have hxRep : nonzeroConeScale (ProjectiveFamily.locus F) c hcn (pF v) = x := by
    apply Subtype.ext
    change c • p.rep = x.val
    exact hc
  have hev : s.val (pF v) = t.val (pF v) := by
    have h := congrFun he v
    change s.val (pF v) = t.val (pF v) at h
    exact h
  have hs := regularSection_scaling (ProjectiveFamily.locus F) D s (pF v) c hcn
  have ht := regularSection_scaling (ProjectiveFamily.locus F) D t (pF v) c hcn
  calc
    s.val x = s.val (nonzeroConeScale (ProjectiveFamily.locus F) c hcn (pF v)) :=
      congrArg s.val hxRep.symm
    _ = c^D * s.val (pF v) := hs
    _ = c^D * t.val (pF v) := by rw [hev]
    _ = t.val (nonzeroConeScale (ProjectiveFamily.locus F) c hcn (pF v)) := ht.symm
    _ = t.val x := congrArg t.val hxRep
theorem regularSection_zeroDim_finite {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) := by
  obtain ⟨ev, hev⟩ := regularSection_zeroDim_evaluation F hF D
  exact Module.Finite.of_injective ev hev
theorem regularSection_zeroDim_le_card {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) ≤ F.card := by
  obtain ⟨ev, hev⟩ := regularSection_zeroDim_evaluation F hF D
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hev
theorem projective_zeroDim_family_degree_eq_card {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) :
    ProjectiveFamily.degree F = (F.card : ℚ) := by
  obtain ⟨ℓ, hℓ, havoid⟩ := exists_common_linear_chart F
    (fun V hV => (hF V hV).1)
  have hdegree (V : ProjectiveVariety n) (hV : V ∈ F) : V.degree = 1 := by
    let A := projectiveLinearSlice V ℓ
    have hAirr : A.IsIrreducible := linearSlice_irreducible V (hF V hV).1 ℓ hℓ (havoid V hV)
    have hAdim : A.dimension = 0 := by
      dsimp [A]
      rw [linearSlice_dimension V (hF V hV).1 ℓ hℓ (havoid V hV)]
      exact (hF V hV).2
    obtain ⟨_, _, hAdegree⟩ := zeroDim_irreducible_data A hAirr hAdim
    calc
      V.degree = A.degree := (linearSlice_degree V (hF V hV).1 ℓ hℓ (havoid V hV)).symm
      _ = 1 := hAdegree
  calc
    ProjectiveFamily.degree F = ∑ V ∈ F, (1 : ℚ) := by
      unfold ProjectiveFamily.degree
      apply Finset.sum_congr rfl
      intro V hV
      exact hdegree V hV
    _ = (F.card : ℚ) := by simp
theorem regularSection_zeroDim_bound {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) ≤
      ProjectiveFamily.degree F := by
  calc
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) ≤
        (F.card : ℚ) := by exact_mod_cast regularSection_zeroDim_le_card F hF D
    _ = ProjectiveFamily.degree F := (projective_zeroDim_family_degree_eq_card F hF).symm
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveConeFamily
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
def coneFamily {n : ℕ} (F : ProjectiveFamily.Family n) : AffineFamily.Family n :=
  F.image ProjectiveVariety.affineCone
theorem affineCone_injective {n : ℕ} :
    Function.Injective (ProjectiveVariety.affineCone (n := n)) := by
  intro V W h
  exact ProjectiveVariety.ext (congrArg AffineVariety.ideal h)
theorem coneFamily_locus {n : ℕ} (F : ProjectiveFamily.Family n) :
    AffineFamily.locus (coneFamily F) = (ProjectiveFamily.locus F).affineCone := by
  apply AffineVariety.ext
  ext f
  change f ∈ (AffineFamily.locus (coneFamily F)).ideal ↔ f ∈ (ProjectiveFamily.locus F).ideal
  rw [chart_affine_family_mem, chart_projective_family_mem]
  constructor
  · intro h V hV
    exact h V.affineCone (Finset.mem_image.mpr ⟨V, hV, rfl⟩)
  · intro h A hA
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
    exact h V hV
theorem coneFamily_degree {n : ℕ} (F : ProjectiveFamily.Family n) :
    AffineFamily.degree (coneFamily F) = ProjectiveFamily.degree F := by
  unfold coneFamily AffineFamily.degree ProjectiveFamily.degree
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun V _ => ProjectiveVariety.degree_cone V)
  · intro V _ W _ h
    exact affineCone_injective h
theorem coneFamily_pure {n : ℕ} (F : ProjectiveFamily.Family n) (k : ℕ)
    (hF : ProjectiveFamily.IsPure F k) : AffineFamily.IsPure (coneFamily F) (k+1) := by
  intro A hA
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
  refine ⟨(hF V hV).1, ?_⟩
  rw [ProjectiveVariety.dimension_cone V
    (ProjectiveFamily.irreducible_points_nonempty V (hF V hV).1), (hF V hV).2]
theorem coneFamily_defined {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ)
    (hF : ProjectiveFamily.ComponentsDefinedInDegree F L) :
    AffineFamily.ComponentsDefinedInDegree (coneFamily F) L := by
  obtain ⟨E, hE, hc⟩ := hF
  refine ⟨E, ?_, ?_⟩
  · intro f hf
    obtain ⟨d, hd, hh⟩ := hE f hf
    exact hh.totalDegree_le.trans hd
  · intro A hA
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
    exact hc V hV
theorem coneFamily_lists {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ)
    (hF : FromProjectiveLists F L) : FromAffineLists (coneFamily F) L := by
  obtain ⟨r, lists, bounds, hdef, hunion, hsum⟩ := hF
  refine ⟨r, (fun i => coneFamily (lists i)), bounds, ?_, ?_, hsum⟩
  · intro i
    exact ⟨(hdef i).1, coneFamily_defined _ _ (hdef i).2⟩
  · intro A
    simp only [coneFamily, Finset.mem_image]
    constructor
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨i, hi⟩ := (hunion V).1 hV
      exact ⟨i, V, hi, rfl⟩
    · rintro ⟨i, V, hV, rfl⟩
      exact ⟨V, (hunion V).2 ⟨i, hV⟩, rfl⟩
def projectiveBadFamily {n : ℕ} (F : ProjectiveFamily.Family n)
    (bad : AffineFamily.Family n) : ProjectiveFamily.Family n :=
  F.filter (fun V => V.affineCone ∈ bad)
theorem coneFamily_bad {n : ℕ} (F : ProjectiveFamily.Family n)
    (bad : AffineFamily.Family n) (hbad : bad ⊆ coneFamily F) :
    coneFamily (projectiveBadFamily F bad) = bad := by
  ext A
  simp only [coneFamily, projectiveBadFamily, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨V, ⟨_, hV⟩, rfl⟩
    exact hV
  · intro hA
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp (hbad hA)
    exact ⟨V, ⟨hV, hA⟩, rfl⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AlgebraicEtaleOpenSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem algebraic_of_equal_finite_trdeg (k K L : Type) [Field k]
    [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FaithfulSMul k K] [FaithfulSMul K L]
    (d : ℕ) (hK : Algebra.trdeg k K = d) (hL : Algebra.trdeg k L = d) :
    Algebra.IsAlgebraic K L := by
  apply trdeg_eq_zero_iff.mp
  have h := trdeg_add_eq k K (A := L)
  rw [hK, hL, add_comm] at h
  exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.natCast_lt_aleph0).mp
    (by simpa using h)
theorem algebraic_domain_generic_etale (R B : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [CommRing B] [IsDomain B] [Algebra R B]
    [Algebra.IsAlgebraic R B] [Module.IsTorsionFree R B] :
    Algebra.IsEtaleAt R (⊥ : Ideal B) := by
  let L := Localization.AtPrime (⊥ : Ideal B)
  haveI : IsFractionRing B L := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
  letI : Field L := IsFractionRing.toField B
  haveI : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R B L]
    exact (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective R B)
  letI := FractionRing.liftAlgebra R L
  haveI : Algebra.IsAlgebraic R L :=
    (IsFractionRing.isAlgebraic_iff' R B L).mp inferInstance
  haveI : Algebra.IsAlgebraic (FractionRing R) L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := FractionRing R)).mp inferInstance
  haveI : Algebra.FormallyEtale (FractionRing R) L :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale R (FractionRing R) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallyEtale.comp R (FractionRing R) L
theorem algebraic_domain_etale_base_open (R B : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [IsNoetherianRing R] [CommRing B] [IsDomain B] [Algebra R B]
    [Algebra.FiniteType R B] [Algebra.IsAlgebraic R B] [Module.IsTorsionFree R B] :
    ∃ g : R, g ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R B g)) := by
  haveI : Algebra.FinitePresentation R B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.IsEtaleAt R (⊥ : Ideal B) := algebraic_domain_generic_etale R B
  obtain ⟨b, hb, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal B)
  have hb0 : b ≠ 0 := by simpa only [Ideal.mem_bot] using hb
  obtain ⟨g, hg, c, hgc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) b).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hb0)
  refine ⟨g, hg, Algebra.basicOpen_subset_etaleLocus_iff_etale.mp ?_⟩
  have hbe : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) ⊆ Algebra.etaleLocus R B :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr he
  rw [hgc]
  intro q hq
  exact hbe ((PrimeSpectrum.basicOpen_mul_le_left b c) hq)
theorem finiteType_finite_away_of_integral_generators (R B : Type*)
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (s : Finset B) (hs : Algebra.adjoin R (s : Set B) = ⊤)
    (c : R) (hc : ∀ b ∈ s, IsIntegral R (c • b)) :
    Module.Finite (Localization (Submonoid.powers c))
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers c))) := by
  let Rc := Localization (Submonoid.powers c)
  let Bc := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers c))
  haveI : IsLocalization.Away (algebraMap R B c) Bc := by
    change IsLocalization (Submonoid.powers (algebraMap R B c)) Bc
    rw [show Submonoid.powers (algebraMap R B c) =
      Algebra.algebraMapSubmonoid B (Submonoid.powers c) by
      simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]]
    infer_instance
  let ci : Rc := IsLocalization.Away.invSelf c
  have hci : algebraMap R Rc c * ci = 1 := IsLocalization.Away.mul_invSelf c
  have hgen (b : B) (hb : b ∈ s) : IsIntegral Rc (algebraMap B Bc b) := by
    have hi : IsIntegral Rc (algebraMap B Bc (c • b)) :=
      ((hc b hb).map (IsScalarTower.toAlgHom R B Bc)).tower_top
    have hi' := hi.smul ci
    have heq : ci • algebraMap B Bc (c • b) = algebraMap B Bc b := by
      simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R B Bc,
        IsScalarTower.algebraMap_apply R Rc Bc]
      rw [← mul_assoc, ← map_mul, mul_comm ci, hci, map_one, one_mul]
    rwa [heq] at hi'
  have hall (b : B) : IsIntegral Rc (algebraMap B Bc b) := by
    have hb : b ∈ Algebra.adjoin R (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact hgen b hb
    | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply R B Bc, IsScalarTower.algebraMap_apply R Rc Bc]
        exact isIntegral_algebraMap
    | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
    | mul a b _ _ ha hb => simpa only [map_mul] using ha.mul hb
  haveI : Algebra.IsIntegral Rc Bc := by
    constructor
    intro b
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap R B c) b
    have hi := (hall a).smul (ci ^ n)
    have heq : ci ^ n • algebraMap B Bc a = b := by
      rw [← ha, Algebra.smul_def, mul_comm, mul_assoc]
      conv_rhs => rw [← mul_one b]
      congr 1
      rw [← IsScalarTower.algebraMap_apply R B Bc, IsScalarTower.algebraMap_apply R Rc Bc,
        ← map_pow, ← map_mul, ← mul_pow, hci, one_pow, map_one]
    rwa [heq] at hi
  haveI : Algebra.FinitePresentation B Bc :=
    IsLocalization.Away.finitePresentation (algebraMap R B c)
  haveI : Algebra.FiniteType R Bc := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType R B) (inferInstance : Algebra.FiniteType B Bc)
  haveI : Algebra.FiniteType Rc Bc := Algebra.FiniteType.of_restrictScalars_finiteType R Rc Bc
  exact Algebra.IsIntegral.finite
theorem algebraic_finiteType_finite_etale_base_open (R B : Type*)
    [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    [Algebra.IsAlgebraic R B] [Module.IsTorsionFree R B] :
    ∃ g : R, g ≠ 0 ∧
      Module.Finite (Localization (Submonoid.powers g))
        (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers g))) ∧
      Algebra.Etale (Localization (Submonoid.powers g))
        (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers g))) := by
  obtain ⟨e, he, hetale⟩ := algebraic_domain_etale_base_open R B
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R B)
  obtain ⟨c, hc, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R s
  let g := e * c
  let Rg := Localization (Submonoid.powers g)
  let Bg := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers g))
  haveI : IsLocalization.Away (algebraMap R B g) Bg := by
    change IsLocalization (Submonoid.powers (algebraMap R B g)) Bg
    rw [show Submonoid.powers (algebraMap R B g) =
      Algebra.algebraMapSubmonoid B (Submonoid.powers g) by
      simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]]
    infer_instance
  have hfinite : Module.Finite Rg Bg :=
    finiteType_finite_away_of_integral_generators R B s hs g (by
      intro b hb
      simpa only [g, mul_smul] using (hint b hb).smul e)
  haveI : Algebra.FinitePresentation R B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hgEtale : Algebra.Etale R (Localization.Away (algebraMap R B g)) := by
    apply Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
    have heopen : (PrimeSpectrum.basicOpen (algebraMap R B e) : Set (PrimeSpectrum B)) ⊆
        Algebra.etaleLocus R B := Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr hetale
    intro q hq
    apply heopen
    change algebraMap R B e ∉ q.asIdeal
    have hq' : algebraMap R B g ∉ q.asIdeal := hq
    dsimp only [g] at hq'
    rw [map_mul] at hq'
    exact fun heq => hq' (q.asIdeal.mul_mem_right _ heq)
  haveI : Algebra.Etale R (Localization.Away (algebraMap R B g)) := hgEtale
  haveI : Algebra.Etale R Bg := Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers (algebraMap R B g))
      (Localization.Away (algebraMap R B g)) Bg).restrictScalars R)
  haveI : Algebra.Etale R Rg := Algebra.Etale.of_isLocalizationAway g
  exact ⟨g, mul_ne_zero he hc, hfinite, Algebra.Etale.of_restrictScalars R Rg Bg⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackE.CommonSourceSections
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_finite_cut_base_open {d k : ℕ}
    (X : AffineVariety d) (hX : X.IsIrreducible) (hd : X.dimension = k)
    (φ : AffineProjection d k) (hfinite : TrackA.FiniteAffineProjection φ X)
    (g : Poly d) (hg : g ∉ X.ideal) :
    ∃ b : Poly k, b ∉ (φ.image X).ideal ∧
      ∀ x ∈ X, MvPolynomial.eval (φ.apply x) b ≠ 0 →
        MvPolynomial.eval x g ≠ 0 := by
  letI : X.ideal.IsPrime := hX
  let A := Poly d ⧸ X.ideal
  let ρ : Poly k →ₐ[ℂ] A := (Ideal.Quotient.mkₐ ℂ X.ideal).comp φ.pullback
  letI : Algebra (Poly k) A := ρ.toRingHom.toAlgebra
  letI : Module (Poly k) A := ρ.toRingHom.toAlgebra.toModule
  have hρfinite : ρ.toRingHom.Finite := hfinite
  let u : A := Ideal.Quotient.mk X.ideal g
  have hu : u ≠ 0 := by
    exact fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hint : IsIntegral (Poly k) u := hρfinite.to_isIntegral u
  let f := minpoly (Poly k) u
  have hf : f.Monic := minpoly.monic hint
  have hfroot : Polynomial.aeval u f = 0 := minpoly.aeval (Poly k) u
  have hb : f.coeff 0 ≠ 0 := by
    intro hc
    have hfactor : Polynomial.X * f.divX = f := by
      simpa only [hc, Polynomial.C_0, add_zero] using Polynomial.X_mul_divX_add f
    have hmonic : f.divX.Monic := Polynomial.monic_X.of_mul_monic_left
      (hfactor.symm ▸ hf)
    have he := congrArg (Polynomial.aeval u) hfactor
    have hproduct : u * Polynomial.aeval u f.divX = 0 := by
      simpa only [map_mul, Polynomial.aeval_X, hfroot] using he
    have hdivroot : Polynomial.aeval u f.divX = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left hu
    exact (Polynomial.degree_divX_lt hf.ne_zero).not_ge
      (minpoly.min (Poly k) u hmonic hdivroot)
  let b : Poly k := f.coeff 0
  have hrel : u * Polynomial.aeval u f.divX + ρ b = 0 := by
    have he := congrArg (Polynomial.aeval u) (Polynomial.X_mul_divX_add f)
    have hbase : (algebraMap (Poly k) A) (f.coeff 0) = ρ b := rfl
    simpa only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      hfroot, hbase] using he
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (Polynomial.aeval u f.divX)
  have hcut : g * v + φ.pullback b ∈ X.ideal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_add, map_mul]
    change u * Ideal.Quotient.mk X.ideal v + ρ b = 0
    rw [hv]
    exact hrel
  refine ⟨b, ?_, ?_⟩
  · rw [TrackA.finite_affine_projection_image_ideal_bot X hX hd φ hfinite]
    simpa only [Ideal.mem_bot] using hb
  · intro x hx hxbase hxg
    have he := MvPolynomial.mem_zeroLocus_iff.mp hx (g * v + φ.pullback b) hcut
    have hxg' : MvPolynomial.aeval x g = 0 := hxg
    rw [map_add, map_mul, hxg', zero_mul, zero_add, φ.eval_pullback] at he
    exact hxbase he
theorem common_normalization_section_in_open {d k : ℕ}
    (X : AffineVariety d) (hX : X.IsIrreducible) (hd : X.dimension = k)
    (φ : AffineProjection d k) (hφ : Function.Surjective φ.linear)
    (hfinite : TrackA.FiniteAffineProjection φ X) (r : ℕ)
    (hr : φ.GenericallyFiniteOfDegree X r) (hdegree : (r : ℚ) = X.degree)
    (g : Poly d) (hg : g ∉ X.ideal) :
    ∃ t ∈ (φ.image X).points, ∃ S : Finset (Point d),
      (S.card : ℚ) = X.degree ∧
      (∀ x, x ∈ S ↔ x ∈ X ∧ φ.apply x = t) ∧
      ∀ x ∈ S, MvPolynomial.eval x g ≠ 0 := by
  obtain ⟨b, hb, havoid⟩ := common_finite_cut_base_open X hX hd φ hfinite g hg
  obtain ⟨_, c, hc, hcount⟩ := hr
  have hprime := φ.image_irreducible X hX
  have hbc : b * c ∉ (φ.image X).ideal := by
    intro hm
    exact (hprime.mem_or_mem hm).elim hb hc
  obtain ⟨t, ht, htbc⟩ := GenericFiber.exists_point_of_not_mem (φ.image X) (b * c) hbc
  have htb : MvPolynomial.aeval t b ≠ 0 := by
    intro hz
    exact htbc (by simp only [map_mul, hz, zero_mul])
  have htc : MvPolynomial.aeval t c ≠ 0 := by
    intro hz
    exact htbc (by simp only [map_mul, hz, mul_zero])
  obtain ⟨hfin, hcard⟩ := hcount t ht htc
  refine ⟨t, ht, hfin.toFinset, ?_, ?_, ?_⟩
  · have hn : hfin.toFinset.card = r := by
      rw [← Set.ncard_eq_toFinset_card (φ.fiber X t) hfin]
      exact hcard
    rw [hn]
    exact hdegree
  · intro x
    exact hfin.mem_toFinset
  · intro x hx
    have hfiber : x ∈ X ∧ φ.apply x = t := hfin.mem_toFinset.mp hx
    apply havoid x hfiber.1
    rw [hfiber.2]
    exact htb
end
end DistinctDistances.SparseCones
end

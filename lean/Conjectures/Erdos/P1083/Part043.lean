import Mathlib
import Conjectures.Erdos.P1083.Part035
import Conjectures.Erdos.P1083.Part038

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.AffineFiberTensorSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
def affineFiberTensorEquiv {n k : ℕ} (V : AffineVariety n) (ψ : LinearProjection n k)
    (y : Point k) :
    let Q := Poly n ⧸ affineFiberIdeal V (⟨ψ, 0⟩ : AffineProjection n k) y
    let qAlg : Algebra ℂ Q := inferInstance
    letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
    letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
      (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
    letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
      (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
    letI := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra
    letI : Module (Poly k) ℂ :=
      (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra.toModule
    letI : SMulCommClass (Poly k) ℂ ℂ := ⟨fun _ _ _ => by
      simp only [Algebra.smul_def, smul_eq_mul]
      ring⟩
    letI : Algebra ℂ Q := qAlg
    letI : Module ℂ Q := qAlg.toModule
    letI : SMul ℂ Q := qAlg.toSMul
    (ℂ ⊗[Poly k] (Poly n ⧸ V.ideal)) ≃ₐ[ℂ]
      Q := by
  let R := Poly k
  let B := Poly n ⧸ V.ideal
  let J := affineFiberIdeal V (⟨ψ, 0⟩ : AffineProjection n k) y
  let Q := Poly n ⧸ J
  let qAlg : Algebra ℂ Q := inferInstance
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module R B := (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul R B := (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra
  letI : Module R ℂ := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra.toModule
  letI : SMulCommClass R ℂ ℂ := ⟨fun _ _ _ => by
    simp only [Algebra.smul_def, smul_eq_mul]
    ring⟩
  letI : Algebra ℂ Q := qAlg
  letI : Module ℂ Q := qAlg.toModule
  letI : SMul ℂ Q := qAlg.toSMul
  letI : Algebra R Q := ((algebraMap ℂ Q).comp (MvPolynomial.aeval (R := ℂ) y).toRingHom).toAlgebra
  letI : Module R Q :=
    ((algebraMap ℂ Q).comp (MvPolynomial.aeval (R := ℂ) y).toRingHom).toAlgebra.toModule
  letI : SMul R Q :=
    ((algebraMap ℂ Q).comp (MvPolynomial.aeval (R := ℂ) y).toRingHom).toAlgebra.toSMul
  haveI : IsScalarTower R ℂ Q :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := ℂ) (A := Q) fun _ => rfl
  let T := ℂ ⊗[R] B
  letI : CommRing T := inferInstance
  letI : Algebra ℂ T := Algebra.TensorProduct.leftAlgebra
  let β : B →ₐ[ℂ] Q := Ideal.Quotient.liftₐ V.ideal (Ideal.Quotient.mkₐ ℂ J)
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hf))
  have hβmk (f : Poly n) : β (Ideal.Quotient.mk V.ideal f) = Ideal.Quotient.mk J f :=
    Ideal.Quotient.lift_mk _ _ _
  have hβ : β.comp (affineNormalizationMap V ψ) =
      (Algebra.ofId ℂ Q).comp (MvPolynomial.aeval y) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, affineNormalizationMap, MvPolynomial.aeval_X,
      β, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, Algebra.ofId_apply]
    change Ideal.Quotient.mk J (linearCoordinate ψ i) =
      Ideal.Quotient.mk J (MvPolynomial.C (y i))
    apply eq_of_sub_eq_zero
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hi : (⟨ψ, 0⟩ : AffineProjection n k).pullback (MvPolynomial.X i) -
        MvPolynomial.C (y i) ∈ J :=
      Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
    simpa only [J, affineFiberIdeal, AffineProjection.pullback, MvPolynomial.aeval_X,
      Pi.zero_apply, MvPolynomial.C_0, add_zero] using hi
  let βR : B →ₐ[R] Q :=
    { __ := β.toRingHom
      commutes' r := AlgHom.congr_fun hβ r }
  let forward : T →ₐ[ℂ] Q := Algebra.TensorProduct.lift
    (Algebra.ofId ℂ Q) βR (fun _ _ => Commute.all _ _)
  have hforward (a : ℂ) (b : B) : forward (a ⊗ₜ[R] b) = algebraMap ℂ Q a * β b := rfl
  let ev : Poly n →ₐ[ℂ] T :=
    ((Algebra.TensorProduct.includeRight : B →ₐ[R] T).restrictScalars ℂ).comp
      (Ideal.Quotient.mkₐ ℂ V.ideal)
  have hev (f : Poly n) : ev f = (1 : ℂ) ⊗ₜ[R] Ideal.Quotient.mk V.ideal f := rfl
  have hcoord (i : Fin k) : ev (linearCoordinate ψ i) = algebraMap ℂ T (y i) := by
    have hi := (Algebra.TensorProduct.includeRight : B →ₐ[R] T).commutes (MvPolynomial.X i)
    change Algebra.TensorProduct.includeRight
      (affineNormalizationMap V ψ (MvPolynomial.X i)) = algebraMap R T (MvPolynomial.X i) at hi
    simp only [affineNormalizationMap, MvPolynomial.aeval_X,
      IsScalarTower.algebraMap_apply R ℂ T] at hi
    have hR : algebraMap R ℂ (MvPolynomial.X i) = y i :=
      MvPolynomial.aeval_X y i
    rw [hR] at hi
    rw [hev]
    exact hi
  have hJ : ∀ f ∈ J, ev f = 0 := by
    have hle : J ≤ RingHom.ker ev.toRingHom := by
      apply sup_le
      · intro f hf
        change ev f = 0
        rw [hev, Ideal.Quotient.eq_zero_iff_mem.mpr hf, TensorProduct.tmul_zero]
      · apply Ideal.span_le.mpr
        rintro f ⟨i, rfl⟩
        change ev _ = 0
        simp only [AffineProjection.pullback, MvPolynomial.aeval_X, Pi.zero_apply,
          MvPolynomial.C_0, add_zero, map_sub, hcoord, MvPolynomial.C_eq_algebraMap,
          AlgHom.commutes, map_zero, sub_self]
    exact hle
  let backward : Q →ₐ[ℂ] T := Ideal.Quotient.liftₐ J ev hJ
  have hback (f : Poly n) : backward (Ideal.Quotient.mk J f) = ev f :=
    Ideal.Quotient.lift_mk _ _ _
  apply AlgEquiv.ofAlgHom forward backward
  · apply AlgHom.ext
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    change forward (backward (Ideal.Quotient.mk J f)) = Ideal.Quotient.mk J f
    rw [hback]
    have he : forward.comp ev = Ideal.Quotient.mkₐ ℂ J := by
      apply MvPolynomial.algHom_ext
      intro i
      change forward (ev (MvPolynomial.X i)) = Ideal.Quotient.mk J (MvPolynomial.X i)
      rw [hev, hforward, map_one, one_mul, hβmk]
    exact AlgHom.congr_fun he f
  · apply Algebra.TensorProduct.ext'
    intro a b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    change backward (forward (a ⊗ₜ[R] Ideal.Quotient.mk V.ideal f)) =
      a ⊗ₜ[R] Ideal.Quotient.mk V.ideal f
    rw [hforward, map_mul, backward.commutes, hβmk, hback, hev]
    change (a ⊗ₜ[R] (1 : B)) * ((1 : ℂ) ⊗ₜ[R] Ideal.Quotient.mk V.ideal f) =
      a ⊗ₜ[R] Ideal.Quotient.mk V.ideal f
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.GenericFiberFieldSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
def affineProjectionMap {n k : ℕ} (V : AffineVariety n) (φ : AffineProjection n k) :
    Poly k →ₐ[ℂ] (Poly n ⧸ V.ideal) :=
  (Ideal.Quotient.mkₐ ℂ V.ideal).comp φ.pullback
def affineProjectionRank {n k : ℕ} (V : AffineVariety n) (φ : AffineProjection n k) : ℕ :=
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  Module.finrank (Poly k) (Poly n ⧸ V.ideal)
def affineFiberOver {n k : ℕ} (V : AffineVariety n) (φ : AffineProjection n k)
    {K : Type*} [Field K] [Algebra ℂ K] (t : Fin k → K) : Set (Fin n → K) :=
  {x | (∀ f ∈ V.ideal, MvPolynomial.aeval x f = 0) ∧
    ∀ j, MvPolynomial.aeval x (φ.pullback (MvPolynomial.X j)) = t j}
theorem affineFiberOver_complex {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (y : Point k) : affineFiberOver V φ y = φ.fiber V y := by
  ext x
  change ((∀ f ∈ V.ideal, MvPolynomial.aeval x f = 0) ∧
    ∀ j, MvPolynomial.aeval x (φ.pullback (MvPolynomial.X j)) = y j) ↔
      x ∈ V.points ∧ φ.apply x = y
  simp only [φ.eval_pullback, MvPolynomial.aeval_X, funext_iff]
  rfl
def affineFiberOverAlgHomEquiv {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (K : Type*) [Field K] [Algebra ℂ K] (t : Fin k → K) :
    letI := (affineProjectionMap V φ).toRingHom.toAlgebra
    letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
      (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
    letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
      (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
    letI := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra
    letI : Module (Poly k) K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toModule
    letI : SMul (Poly k) K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toSMul
    ((Poly n ⧸ V.ideal) →ₐ[Poly k] K) ≃ affineFiberOver V φ t := by
  let R := Poly k
  let B := Poly n ⧸ V.ideal
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  letI : SMul R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
  haveI : IsScalarTower ℂ R B := IsScalarTower.of_algHom (affineProjectionMap V φ)
  letI := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra
  letI : Module R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toModule
  letI : SMul R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toSMul
  haveI : IsScalarTower ℂ R K := IsScalarTower.of_algHom (MvPolynomial.aeval (R := ℂ) t)
  let point (h : B →ₐ[R] K) : Fin n → K :=
    fun i => h (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))
  have hpoint (h : B →ₐ[R] K) : MvPolynomial.aeval (R := ℂ) (point h) =
      (h.restrictScalars ℂ).comp (Ideal.Quotient.mkₐ ℂ V.ideal) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rfl
  let fromPoint (x : affineFiberOver V φ t) : B →ₐ[R] K :=
    { __ := (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval (R := ℂ) x.1) x.2.1).toRingHom
      commutes' p := by
        have he : (MvPolynomial.aeval (R := ℂ) x.1).comp φ.pullback =
            MvPolynomial.aeval (R := ℂ) t := by
          apply MvPolynomial.algHom_ext
          intro j
          simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using x.2.2 j
        change (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval (R := ℂ) x.1) x.2.1)
          ((affineProjectionMap V φ) p) = MvPolynomial.aeval t p
        simp only [affineProjectionMap, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
        exact AlgHom.congr_fun he p }
  refine
    { toFun := fun h => ⟨point h, ?_⟩
      invFun := fromPoint
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro f hf
      rw [hpoint, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    · intro j
      rw [hpoint, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      change h (algebraMap R B (MvPolynomial.X j)) = t j
      rw [h.commutes]
      exact MvPolynomial.aeval_X t j
  · intro h
    apply AlgHom.ext
    intro b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    change (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval (R := ℂ) (point h)) _)
      (Ideal.Quotient.mk V.ideal f) = _
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, hpoint]
    rfl
  · intro x
    apply Subtype.ext
    funext i
    change (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval (R := ℂ) x.1) x.2.1)
      (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)) = x.1 i
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    exact MvPolynomial.aeval_X x.1 i
abbrev GenericBaseField (k : ℕ) := AlgebraicClosure (FractionRing (Poly k))
def genericBasePoint (k : ℕ) : Fin k → GenericBaseField k :=
  fun j => algebraMap (Poly k) (GenericBaseField k) (MvPolynomial.X j)
theorem genericBasePoint_independent (k : ℕ) :
    AlgebraicIndependent ℂ (genericBasePoint k) := by
  exact (MvPolynomial.algebraicIndependent_X (Fin k) ℂ).map'
    (f := IsScalarTower.toAlgHom ℂ (Poly k) (GenericBaseField k))
    ((RingHom.injective (algebraMap (FractionRing (Poly k)) (GenericBaseField k))).comp
      (IsFractionRing.injective (Poly k) (FractionRing (Poly k))))
theorem finite_etale_closed_algHom_count (K A : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.Etale K A] :
    Finite (A →ₐ[K] K) ∧ Nat.card (A →ₐ[K] K) = Module.finrank K A := by
  let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K A
  let ep := Algebra.FormallyEtale.equivPiOfIsSepClosed K A
  haveI : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  haveI : Finite (A →ₐ[K] K) := Finite.of_equiv (PrimeSpectrum A) e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr e, ep.toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi, Nat.card_eq_fintype_card]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineGenericRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
theorem affineProjection_etale_base_open {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (φ : AffineProjection n k)
    (hf : FiniteAffineProjection φ V) :
    letI := (affineProjectionMap V φ).toRingHom.toAlgebra
    ∃ g : Poly k, g ≠ 0 ∧ Algebra.Etale (Poly k)
      (Localization.Away (affineProjectionMap V φ g)) := by
  letI : V.ideal.IsPrime := hV
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
    (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
  haveI : Module.Finite (Poly k) (Poly n ⧸ V.ideal) := hf
  haveI : Module.IsTorsionFree (Poly k) (Poly n ⧸ V.ideal) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (finite_affine_projection_pullback_injective V hV hd φ hf)
  exact finite_domain_etale_base_open (Poly k) (Poly n ⧸ V.ideal)
theorem affineProjection_closed_field_fibers {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (φ : AffineProjection n k)
    (hf : FiniteAffineProjection φ V) :
    ∃ g : Poly k, g ≠ 0 ∧ ∀ (K : Type*) [Field K] [Algebra ℂ K] [IsAlgClosed K]
      (t : Fin k → K), MvPolynomial.aeval t g ≠ 0 →
        (affineFiberOver V φ t).Finite ∧
          (affineFiberOver V φ t).ncard = affineProjectionRank V φ := by
  obtain ⟨g, hg, he⟩ := affineProjection_etale_base_open V hV hd φ hf
  refine ⟨g, hg, ?_⟩
  intro K _ _ _ t hgt
  let R := Poly k
  let B := Poly n ⧸ V.ideal
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  letI : SMul R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
  letI := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra
  letI : Module R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toModule
  letI : SMul R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toSMul
  haveI : Module.Finite R B := hf
  obtain ⟨hetale, hrank⟩ := etale_base_open_field_fiber R B K g hg he hgt
  letI := hetale
  obtain ⟨hfinite, hcount⟩ := finite_etale_closed_algHom_count K (K ⊗[R] B)
  let e : (K ⊗[R] B →ₐ[K] K) ≃ affineFiberOver V φ t :=
    (AlgHom.liftEquiv R K B K).symm.trans (affineFiberOverAlgHomEquiv V φ K t)
  letI := hfinite
  haveI : Finite (affineFiberOver V φ t) := Finite.of_equiv _ e
  refine ⟨Set.toFinite _, ?_⟩
  exact (Nat.card_congr e.symm).trans (hcount.trans hrank)
theorem affineProjectionRank_eq_genericDegree {n k r : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (φ : AffineProjection n k)
    (hf : FiniteAffineProjection φ V) (hr : φ.GenericallyFiniteOfDegree V r) :
    affineProjectionRank V φ = r := by
  obtain ⟨g, hg, hfiber⟩ := affineProjection_closed_field_fibers V hV hd φ hf
  obtain ⟨_, q, hq, hqfiber⟩ := hr
  have himage := finite_affine_projection_image_ideal_bot V hV hd φ hf
  have hq0 : q ≠ 0 := by simpa only [himage, Ideal.mem_bot] using hq
  obtain ⟨y, hy⟩ : ∃ y : Point k, MvPolynomial.eval y (g * q) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hg hq0 (MvPolynomial.funext (by simpa using h))
  have hgy : MvPolynomial.aeval y g ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hy)).1
  have hqy : MvPolynomial.aeval y q ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hy)).2
  have hyimage : y ∈ (φ.image V).points := by
    intro f hf
    rw [himage, Ideal.mem_bot] at hf
    simp only [hf, map_zero]
  exact (hfiber ℂ y hgy).2.symm.trans
    ((congrArg Set.ncard (affineFiberOver_complex V φ y)).trans (hqfiber y hyimage hqy).2)
theorem affineFiberOver_generic_count {n k r : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (φ : AffineProjection n k)
    (hf : FiniteAffineProjection φ V) (hr : φ.GenericallyFiniteOfDegree V r)
    (K : Type*) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (t : Fin k → K) (ht : AlgebraicIndependent ℂ t) :
    (affineFiberOver V φ t).Finite ∧ (affineFiberOver V φ t).ncard = r := by
  obtain ⟨g, hg, hfiber⟩ := affineProjection_closed_field_fibers V hV hd φ hf
  have hgt : MvPolynomial.aeval t g ≠ 0 := by
    intro h
    exact hg ((algebraicIndependent_iff_injective_aeval.mp ht) (by simpa using h))
  obtain ⟨hfin, hcount⟩ := hfiber K t hgt
  exact ⟨hfin, hcount.trans (affineProjectionRank_eq_genericDegree V hV hd φ hf hr)⟩
theorem finite_domain_field_map_injective (R B K : Type*) [CommRing R] [IsDomain R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
    [Field K] [Algebra R K] (hRK : Function.Injective (algebraMap R K))
    (h : B →ₐ[R] K) : Function.Injective h := by
  apply (RingHom.injective_iff_ker_eq_bot h.toRingHom).mpr
  apply eq_bot_iff.mpr
  intro b hb
  change b = 0
  by_contra hb0
  obtain ⟨g, hg, c, hgc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) b).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hb0)
  have he : algebraMap R K g = 0 := by
    rw [← h.commutes, hgc, map_mul]
    change h b = 0 at hb
    rw [hb, zero_mul]
  exact hg (hRK (by simpa using he))
theorem affineFiberOver_eval_ker {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (φ : AffineProjection n k) (hf : FiniteAffineProjection φ V)
    (K : Type*) [Field K] [Algebra ℂ K] (t : Fin k → K)
    (ht : AlgebraicIndependent ℂ t) (x : affineFiberOver V φ t) :
    RingHom.ker (MvPolynomial.aeval (R := ℂ) x.1).toRingHom = V.ideal := by
  let R := Poly k
  let B := Poly n ⧸ V.ideal
  letI : V.ideal.IsPrime := hV
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  letI : SMul R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
  letI := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra
  letI : Module R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toModule
  letI : SMul R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toSMul
  let h := (affineFiberOverAlgHomEquiv V φ K t).symm x
  haveI : Module.Finite R B := hf
  have hi : Function.Injective h := finite_domain_field_map_injective R B K
    (algebraicIndependent_iff_injective_aeval.mp ht) h
  ext f
  change MvPolynomial.aeval x.1 f = 0 ↔ f ∈ V.ideal
  have he : h (Ideal.Quotient.mk V.ideal f) = MvPolynomial.aeval x.1 f := by
    change (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval (R := ℂ) x.1) x.2.1)
      (Ideal.Quotient.mk V.ideal f) = _
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  rw [← he, map_eq_zero_iff h hi, Ideal.Quotient.eq_zero_iff_mem]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.GenericFiberIsolationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
def genericFiberEquations {n k : ℕ} (φ : AffineProjection n k)
    {K : Type*} [Field K] [Algebra ℂ K] (t : Fin k → K) (E : Set (Poly n)) :
    Set (FieldPoly n K) :=
  (MvPolynomial.map (algebraMap ℂ K) '' E) ∪
    Set.range (fun j : Fin k =>
      MvPolynomial.map (algebraMap ℂ K) (φ.pullback (MvPolynomial.X j)) -
        MvPolynomial.C (t j))
theorem finite_algebra_map_integral (R B K A : Type*) [CommRing R] [CommRing B]
    [CommRing K] [CommRing A] [Algebra R B] [Module.Finite R B]
    [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    (β : B →ₐ[R] A) (b : B) : IsIntegral K (β b) := by
  have hi : IsIntegral R b := Algebra.IsIntegral.isIntegral b
  exact (hi.map β).tower_top
theorem finite_affine_fiber_quotient_integral {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (hf : FiniteAffineProjection φ V)
    (K : Type*) [Field K] [Algebra ℂ K] (t : Fin k → K)
    (Q : Ideal (FieldPoly n K))
    (hVQ : ∀ f ∈ V.ideal, MvPolynomial.map (algebraMap ℂ K) f ∈ Q)
    (hbase : ∀ j, MvPolynomial.map (algebraMap ℂ K)
      (φ.pullback (MvPolynomial.X j)) - MvPolynomial.C (t j) ∈ Q) :
    Algebra.IsIntegral K (FieldPoly n K ⧸ Q) := by
  let R := Poly k
  let B := Poly n ⧸ V.ideal
  let A := FieldPoly n K ⧸ Q
  letI := (affineProjectionMap V φ).toRingHom.toAlgebra
  letI : Module R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toModule
  letI : SMul R B := (affineProjectionMap V φ).toRingHom.toAlgebra.toSMul
  haveI : Module.Finite R B := hf
  letI := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra
  letI : Module R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toModule
  letI : SMul R K := (MvPolynomial.aeval (R := ℂ) t).toRingHom.toAlgebra.toSMul
  letI : Algebra R A :=
    ((algebraMap K A).comp (MvPolynomial.aeval (R := ℂ) t).toRingHom).toAlgebra
  letI : Module R A :=
    ((algebraMap K A).comp (MvPolynomial.aeval (R := ℂ) t).toRingHom).toAlgebra.toModule
  letI : SMul R A :=
    ((algebraMap K A).comp (MvPolynomial.aeval (R := ℂ) t).toRingHom).toAlgebra.toSMul
  haveI : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq
    (R := R) (S := K) (A := A) fun _ => rfl
  let m : Poly n →ₐ[ℂ] FieldPoly n K := MvPolynomial.mapAlgHom (Algebra.ofId ℂ K)
  let e : Poly n →ₐ[ℂ] A :=
    ((Ideal.Quotient.mkₐ K Q).restrictScalars ℂ).comp m
  have he (f : Poly n) : e f =
      Ideal.Quotient.mk Q (MvPolynomial.map (algebraMap ℂ K) f) := rfl
  let β : B →ₐ[ℂ] A := Ideal.Quotient.liftₐ V.ideal e (fun f hf => by
    rw [he, Ideal.Quotient.eq_zero_iff_mem]
    exact hVQ f hf)
  have hβ (f : Poly n) : β (Ideal.Quotient.mk V.ideal f) = e f :=
    Ideal.Quotient.lift_mk _ _ _
  have hβbase : β.comp (affineProjectionMap V φ) =
      ((Algebra.ofId K A).restrictScalars ℂ).comp (MvPolynomial.aeval (R := ℂ) t) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, affineProjectionMap, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.aeval_X]
    change β (Ideal.Quotient.mk V.ideal (φ.pullback (MvPolynomial.X j))) =
      algebraMap K A (t j)
    rw [hβ, he]
    change Ideal.Quotient.mk Q (MvPolynomial.map (algebraMap ℂ K)
      (φ.pullback (MvPolynomial.X j))) = Ideal.Quotient.mk Q (MvPolynomial.C (t j))
    apply eq_of_sub_eq_zero
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hbase j
  let βR : B →ₐ[R] A :=
    { __ := β.toRingHom
      commutes' p := AlgHom.congr_fun hβbase p }
  have hX (j : Fin n) : IsIntegral K (Ideal.Quotient.mk Q (MvPolynomial.X j)) := by
    have hi : IsIntegral K (βR (Ideal.Quotient.mk V.ideal (MvPolynomial.X j) : B)) :=
      finite_algebra_map_integral R B K A βR _
    have hβX : βR (Ideal.Quotient.mk V.ideal (MvPolynomial.X j)) =
        Ideal.Quotient.mk Q (MvPolynomial.X j) := by
      change β (Ideal.Quotient.mk V.ideal (MvPolynomial.X j)) = _
      rw [hβ, he, MvPolynomial.map_X]
    rw [hβX] at hi
    exact hi
  constructor
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c => exact isIntegral_algebraMap
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul] using hp.mul (hX j)
theorem affineFiberOver_minimalPrime {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (hf : FiniteAffineProjection φ V)
    (E : Set (Poly n)) (hV : V.IsComponentOf (Ideal.span E))
    (K : Type*) [Field K] [Algebra ℂ K] (t : Fin k → K)
    (ht : AlgebraicIndependent ℂ t) (x : affineFiberOver V φ t) :
    pointIdealOver x.1 ∈ (Ideal.span (genericFiberEquations φ t E)).minimalPrimes := by
  let m : Poly n →+* FieldPoly n K := MvPolynomial.map (algebraMap ℂ K)
  have hvan (f : Poly n) : MvPolynomial.eval x.1 (m f) = MvPolynomial.aeval x.1 f := by
    exact (MvPolynomial.eval₂_eq_eval_map _ _ f).symm
  have hker : (pointIdealOver x.1).comap m = V.ideal := by
    ext f
    change m f ∈ pointIdealOver x.1 ↔ f ∈ V.ideal
    rw [pointIdealOver, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.aeval_eq_eval, hvan]
    exact SetLike.ext_iff.mp (affineFiberOver_eval_ker V hV.isPrime φ hf K t ht x) f
  have hEP : Ideal.span (genericFiberEquations φ t E) ≤ pointIdealOver x.1 := by
    apply Ideal.span_le.mpr
    rintro f (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
    · change m f ∈ pointIdealOver x.1
      rw [pointIdealOver, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      rw [MvPolynomial.aeval_eq_eval]
      exact (hvan f).trans (x.2.1 f (hV.le (Ideal.subset_span hf)))
    · change m (φ.pullback (MvPolynomial.X j)) - MvPolynomial.C (t j) ∈ pointIdealOver x.1
      rw [pointIdealOver, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change MvPolynomial.eval x.1 (m (φ.pullback (MvPolynomial.X j)) -
        MvPolynomial.C (t j)) = 0
      simp only [map_sub, MvPolynomial.eval_C, hvan, x.2.2, sub_self]
  refine ⟨⟨inferInstance, hEP⟩, ?_⟩
  intro Q hQ hQP
  letI : Q.IsPrime := hQ.1
  have hQE : Ideal.span E ≤ Q.comap m := by
    apply Ideal.span_le.mpr
    intro f hf
    exact hQ.2 (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))
  have hQV : Q.comap m ≤ V.ideal := by
    rw [← hker]
    exact Ideal.comap_mono hQP
  have hVQ : V.ideal ≤ Q.comap m := hV.2 ⟨Ideal.IsPrime.comap m, hQE⟩ hQV
  have hbase (j : Fin k) : MvPolynomial.map (algebraMap ℂ K)
      (φ.pullback (MvPolynomial.X j)) - MvPolynomial.C (t j) ∈ Q :=
    hQ.2 (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
  haveI : Algebra.IsIntegral K (FieldPoly n K ⧸ Q) :=
    finite_affine_fiber_quotient_integral V φ hf K t Q hVQ hbase
  have hQmax : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr
    (isField_of_isIntegral_of_isField' (R := K) (S := FieldPoly n K ⧸ Q) (Field.toIsField K))
  exact (hQmax.eq_of_le (inferInstance : (pointIdealOver x.1).IsPrime).ne_top hQP).symm.le
theorem affineFiberOver_disjoint {n k : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (hne : V ≠ W)
    (φ : AffineProjection n k) (hfV : FiniteAffineProjection φ V)
    (hfW : FiniteAffineProjection φ W) (K : Type*) [Field K] [Algebra ℂ K]
    (t : Fin k → K) (ht : AlgebraicIndependent ℂ t) :
    Disjoint (affineFiberOver V φ t) (affineFiberOver W φ t) := by
  apply Set.disjoint_left.mpr
  intro x hxV hxW
  apply hne
  apply AffineVariety.ext
  exact (affineFiberOver_eval_ker V hV φ hfV K t ht ⟨x, hxV⟩).symm.trans
    (affineFiberOver_eval_ker W hW φ hfW K t ht ⟨x, hxW⟩)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.GenericFiberFamilySupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem affineFamily_genericFiber_finset {n k : ℕ} (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F k) (φ : AffineProjection n k)
    (hnorm : ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
      (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r)
    (K : Type*) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (t : Fin k → K) (ht : AlgebraicIndependent ℂ t) :
    ∃ S : Finset (FieldPoint n K),
      (∀ x, x ∈ S ↔ ∃ V ∈ F, x ∈ affineFiberOver V φ t) ∧
        (S.card : ℚ) = AffineFamily.degree F := by
  have hfinite (V : AffineVariety n) (hV : V ∈ F) :
      (affineFiberOver V φ t).Finite ∧
        ((affineFiberOver V φ t).ncard : ℚ) = V.degree := by
    obtain ⟨hf, r, hdegree, hr⟩ := hnorm V hV
    obtain ⟨hfin, hcount⟩ := affineFiberOver_generic_count V (hF V hV).1
      (hF V hV).2 φ hf hr K t ht
    exact ⟨hfin, by rw [hcount, hdegree]⟩
  let sheets (V : AffineVariety n) : Finset (FieldPoint n K) :=
    if hV : V ∈ F then (hfinite V hV).1.toFinset else ∅
  have hsheets (V : AffineVariety n) (hV : V ∈ F) (x : FieldPoint n K) :
      x ∈ sheets V ↔ x ∈ affineFiberOver V φ t := by
    simp only [sheets, dif_pos hV, Set.Finite.mem_toFinset]
  have hdisjoint : (F : Set (AffineVariety n)).PairwiseDisjoint sheets := by
    intro V hV W hW hne
    apply Finset.disjoint_left.mpr
    intro x hxV hxW
    exact Set.disjoint_left.mp (affineFiberOver_disjoint V W (hF V hV).1
      (hF W hW).1 hne φ (hnorm V hV).1 (hnorm W hW).1 K t ht)
      ((hsheets V hV x).mp hxV) ((hsheets W hW x).mp hxW)
  refine ⟨F.biUnion sheets, ?_, ?_⟩
  · intro x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨V, hV, hx⟩
      exact ⟨V, hV, (hsheets V hV x).mp hx⟩
    · rintro ⟨V, hV, hx⟩
      exact ⟨V, hV, (hsheets V hV x).mpr hx⟩
  · rw [Finset.card_biUnion hdisjoint, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro V hV
    simpa only [sheets, dif_pos hV,
      Set.ncard_eq_toFinset_card _ (hfinite V hV).1] using (hfinite V hV).2
theorem affineFamily_locus_ideal_le {n : ℕ} (F : AffineFamily.Family n)
    (V : AffineVariety n) (hV : V ∈ F) : (AffineFamily.locus F).ideal ≤ V.ideal := by
  change (⨅ W ∈ F, W.ideal).radical ≤ V.ideal
  calc
    _ ≤ V.ideal.radical := Ideal.radical_mono (iInf₂_le V hV)
    _ = V.ideal := V.isRadical.radical
def affineFamilyFiberEvaluation {n k r : ℕ} (F : AffineFamily.Family n)
    (φ : AffineProjection n k) (K : Type*) [Field K] [Algebra ℂ K]
    (t : Fin k → K) (points : Fin r → FieldPoint n K)
    (hp : ∀ j, ∃ V ∈ F, points j ∈ affineFiberOver V φ t) :
    (Poly n ⧸ (AffineFamily.locus F).ideal) →ₐ[ℂ] (Fin r → K) :=
  AlgHom.pi (fun j => Ideal.Quotient.liftₐ (AffineFamily.locus F).ideal
    (MvPolynomial.aeval (R := ℂ) (points j)) (by
      intro f hf
      obtain ⟨V, hV, hx⟩ := hp j
      exact hx.1 f (affineFamily_locus_ideal_le F V hV hf)))
theorem affineFamilyFiberEvaluation_coordinates {n k r : ℕ} (F : AffineFamily.Family n)
    (φ : AffineProjection n k) (K : Type*) [Field K] [Algebra ℂ K]
    (t : Fin k → K) (points : Fin r → FieldPoint n K)
    (hp : ∀ j, ∃ V ∈ F, points j ∈ affineFiberOver V φ t)
    (f : Poly n) (j : Fin r) :
    affineFamilyFiberEvaluation F φ K t points hp
      (Ideal.Quotient.mk (AffineFamily.locus F).ideal f) j =
        MvPolynomial.eval₂ (algebraMap ℂ K) (points j) f := by
  simp only [affineFamilyFiberEvaluation, AlgHom.pi_apply,
    Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  rfl
theorem affineFamilyFiberEvaluation_base {n k r : ℕ} (F : AffineFamily.Family n)
    (φ : AffineProjection n k) (K : Type*) [Field K] [Algebra ℂ K]
    (t : Fin k → K) (points : Fin r → FieldPoint n K)
    (hp : ∀ j, ∃ V ∈ F, points j ∈ affineFiberOver V φ t) (i : Fin k) :
    affineFamilyFiberEvaluation F φ K t points hp
      (Ideal.Quotient.mk (AffineFamily.locus F).ideal (φ.pullback (MvPolynomial.X i))) =
        fun _ => t i := by
  funext j
  rw [affineFamilyFiberEvaluation_coordinates]
  obtain ⟨V, hV, hx⟩ := hp j
  exact hx.2 i
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.GeoCommon
noncomputable section
namespace DistinctDistances
namespace TrackD
namespace GeoCommon
open Classical
variable {d : ℕ}
theorem finrank_pi_fin (r : ℕ) : Module.finrank ℂ (Fin r → ℂ) = r := by
  rw [Module.finrank_pi]
  simp
noncomputable def coordEquiv (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) : (Fin r → ℂ) ≃ₗ[ℂ] V :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi_fin, hr])
theorem pi_decomp {n : ℕ} (y : Fin n → ℂ) :
    y = ∑ j : Fin n, y j • Pi.single j (1 : ℂ) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp
noncomputable def sliceForms (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) : Fin d → Poly r :=
  fun i => MvPolynomial.C (p₀ i) +
    ∑ j : Fin r, MvPolynomial.C (((e (Pi.single j 1) : V) : Point d) i) *
      MvPolynomial.X j
theorem sliceForms_deg (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (i : Fin d) :
    (sliceForms p₀ V r e i).totalDegree ≤ 1 := by
  unfold sliceForms
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le_iff.mpr ⟨?_, ?_⟩)
  · simp
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    apply Finset.sup_le
    intro j _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp
theorem aeval_C_self {r : ℕ} (y : Fin r → ℂ) (c : ℂ) :
    MvPolynomial.aeval y (MvPolynomial.C c) = c := by simp
theorem finsupp_apply_le_sum {n : ℕ} (s : Fin n →₀ ℕ) (k : Fin n) :
    s k ≤ s.sum (fun _ e => e) := by
  classical
  by_cases hkS : k ∈ s.support
  · calc s k ≤ ∑ i ∈ s.support, s i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) hkS
      _ = s.sum (fun _ e => e) := rfl
  · rw [Finsupp.notMem_support_iff.mp hkS]
    exact Nat.zero_le _
theorem finsupp_eq_single_of_sum_eq_one {n : ℕ} (s : Fin n →₀ ℕ)
    (hne : s ≠ 0) (hsum : s.sum (fun _ e => e) = 1) :
    ∃ j, s = Finsupp.single j 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra hc
    apply hne
    apply Finsupp.ext
    intro k
    simp only [Finsupp.zero_apply]
    exact not_not.mp (fun hk => hc ⟨k, hk⟩)
  refine ⟨j, ?_⟩
  have hsj : s j = 1 := by
    have hle : s j ≤ s.sum (fun _ e => e) := finsupp_apply_le_sum s j
    omega
  apply Finsupp.ext
  intro k
  by_cases hkj : k = j
  · subst hkj
    simp [hsj]
  · have h0 : (Finsupp.single j (1:ℕ) : Fin n →₀ ℕ) k = 0 :=
      Finsupp.single_eq_of_ne hkj
    rw [h0]
    by_contra hk0
    have hkS : k ∈ s.support := Finsupp.mem_support_iff.mpr hk0
    have hjS : j ∈ s.support := Finsupp.mem_support_iff.mpr (by omega : s j ≠ 0)
    have h2 : s j + s k ≤ s.sum (fun _ e => e) := by
      calc s j + s k = ∑ i ∈ ({j, k} : Finset (Fin n)), s i := by
            rw [Finset.sum_pair (Ne.symm hkj)]
        _ ≤ ∑ i ∈ s.support, s i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact hjS
              · exact hkS
            · intro i _ _
              exact Nat.zero_le _
        _ = s.sum (fun _ e => e) := rfl
    omega
theorem linear_eq_zero {r : ℕ} (f : Poly r) (hdeg : f.totalDegree ≤ 1)
    (hvan : ∀ y : Fin r → ℂ, MvPolynomial.aeval y f = 0) : f = 0 := by
  classical
  have hcoeff0 : f.coeff 0 = 0 := by
    have h0 : MvPolynomial.aeval (0 : Fin r → ℂ) f = f.coeff 0 := by
      simp [MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq]
    rw [← h0, hvan 0]
  have hcoeff1 : ∀ j : Fin r, f.coeff (Finsupp.single j 1) = 0 := by
    intro j
    have heval : MvPolynomial.aeval (Pi.single j (1 : ℂ) : Fin r → ℂ) f
        = f.coeff (Finsupp.single j 1) := by
      rw [MvPolynomial.as_sum f, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single j 1)]
      · rw [MvPolynomial.aeval_monomial]
        simp
      · intro s hs hne
        rw [MvPolynomial.aeval_monomial]
        have hcs : f.coeff s ≠ 0 := Finsupp.mem_support_iff.mp
          (Finset.mem_coe.mp hs)
        have hsum_le : s.sum (fun _ e => e) ≤ 1 := by
          by_contra hlt
          push_neg at hlt
          have hlt2 : f.totalDegree < s.sum (fun _ e => e) :=
            lt_of_le_of_lt hdeg (by omega : 1 < s.sum (fun _ e => e))
          exact hcs (MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt2)
        by_cases hs0 : s = 0
        · subst hs0
          simp [hcoeff0]
        · have hsum1 : s.sum (fun _ e => e) = 1 := by
            have hpos : 1 ≤ s.sum (fun _ e => e) := by
              obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by
                by_contra hc
                apply hs0
                apply Finsupp.ext
                intro k
                simp only [Finsupp.zero_apply]
                exact not_not.mp (fun hk => hc ⟨k, hk⟩)
              calc 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr hk
                _ ≤ s.sum (fun _ e => e) := finsupp_apply_le_sum s k
            omega
          obtain ⟨k, hk⟩ := finsupp_eq_single_of_sum_eq_one s hs0 hsum1
          have hkj : k ≠ j := by
            intro hkj
            subst hkj
            exact hne hk
          subst hk
          have hprod : (Finsupp.single k 1).prod
              (fun i e => (Pi.single j 1 : Fin r → ℂ) i ^ e)
              = (Pi.single j 1 : Fin r → ℂ) k := by
            rw [Finsupp.prod_single_index (by simp)]
            simp
          rw [hprod]
          have hyk : (Pi.single j 1 : Fin r → ℂ) k = 0 := by simp [hkj]
          rw [hyk, mul_zero]
      · intro hcon
        rw [MvPolynomial.aeval_monomial]
        simp [Finsupp.notMem_support_iff.mp hcon]
    rw [← heval, hvan _]
  ext s
  show f.coeff s = 0
  by_cases hs0 : s = 0
  · subst hs0
    exact hcoeff0
  · by_cases hsum : 1 < s.sum (fun _ e => e)
    · have hlt : f.totalDegree < s.sum (fun _ e => e) :=
        lt_of_le_of_lt hdeg hsum
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt
    · push_neg at hsum
      have hsum1 : s.sum (fun _ e => e) = 1 := by
        have hpos : 1 ≤ s.sum (fun _ e => e) := by
          obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
            by_contra hc
            apply hs0
            apply Finsupp.ext
            intro k
            simp only [Finsupp.zero_apply]
            exact not_not.mp (fun hk => hc ⟨k, hk⟩)
          calc 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr hj
            _ ≤ s.sum (fun _ e => e) := finsupp_apply_le_sum s j
        omega
      obtain ⟨j, hj⟩ := finsupp_eq_single_of_sum_eq_one s hs0 hsum1
      subst hj
      exact hcoeff1 _
theorem sliceForms_eval (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (y : Fin r → ℂ) (i : Fin d) :
    MvPolynomial.aeval y (sliceForms p₀ V r e i) = (p₀ + e y : Point d) i := by
  have hdecomp : e y = ∑ j : Fin r, y j • e (Pi.single j (1 : ℂ)) := by
    conv_lhs => rw [pi_decomp y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
  have hcoord : ((e y : Point d)) i
      = ∑ j : Fin r, y j * ((((e (Pi.single j 1) : V)) : Point d) i) := by
    conv_lhs => rw [hdecomp, Submodule.coe_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  unfold sliceForms
  simp only [map_add, map_sum, map_mul, aeval_C_self, MvPolynomial.aeval_X,
    Pi.add_apply]
  rw [hcoord]
  apply congrArg (p₀ i + ·)
  apply Finset.sum_congr rfl
  intro j _
  ring
noncomputable def slicePull (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) : Poly d →ₐ[ℂ] Poly r :=
  MvPolynomial.aeval (sliceForms p₀ V r e)
theorem slicePull_comp (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (y : Fin r → ℂ) :
    (MvPolynomial.aeval y).comp (slicePull p₀ V r e)
      = MvPolynomial.aeval (p₀ + e y : Point d) := by
  apply MvPolynomial.algHom_ext
  intro i
  show MvPolynomial.aeval y (MvPolynomial.aeval (sliceForms p₀ V r e)
      (MvPolynomial.X i)) = _
  simp only [MvPolynomial.aeval_X]
  exact sliceForms_eval p₀ V r e y i
theorem slicePull_apply (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (y : Fin r → ℂ) (g : Poly d) :
    MvPolynomial.aeval y (slicePull p₀ V r e g)
      = MvPolynomial.aeval (p₀ + e y : Point d) g :=
  AlgHom.ext_iff.mp (slicePull_comp p₀ V r e y) g
noncomputable def sliceIdeal (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) : Ideal (Poly d) :=
  RingHom.ker (slicePull p₀ V r e).toRingHom
theorem sliceIdeal_prime (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) : (sliceIdeal p₀ V r e).IsPrime :=
  RingHom.ker_isPrime _
theorem sliceRange (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) :
    Set.range (fun y : Fin r → ℂ => (p₀ + e y : Point d))
      = ↑(AffineSubspace.mk' p₀ V) := by
  ext x
  simp only [Set.mem_range, AffineSubspace.mem_mk', SetLike.mem_coe]
  constructor
  · rintro ⟨y, rfl⟩
    have hmem : (p₀ + (e y : Point d)) -ᵥ p₀ = (e y : Point d) := by
      rw [vsub_eq_sub]
      abel
    rw [hmem]
    exact (e y).property
  · intro hx
    have hxV : x - p₀ ∈ V := by
      have := hx
      rwa [vsub_eq_sub] at this
    refine ⟨e.symm ⟨x - p₀, hxV⟩, ?_⟩
    show p₀ + ((e (e.symm ⟨x - p₀, hxV⟩) : V) : Point d) = x
    have happ : ((e (e.symm ⟨x - p₀, hxV⟩) : V) : Point d) = x - p₀ :=
      Subtype.ext_iff.mp (e.apply_symm_apply _)
    rw [happ, add_sub_cancel]
theorem totalDegree_aeval_linear_le {r : ℕ} (L : Fin d → Poly r)
    (hL : ∀ i, (L i).totalDegree ≤ 1) (g : Poly d) :
    (MvPolynomial.aeval L g).totalDegree ≤ g.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum g, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro s hs
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [MvPolynomial.aeval_monomial]
  calc (algebraMap ℂ (Poly r) (g.coeff s) * s.prod _).totalDegree
        ≤ (algebraMap ℂ (Poly r) (g.coeff s)).totalDegree
          + (s.prod fun i k => L i ^ k).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + s.sum (fun _ e => e) := by
          apply add_le_add _ _
          · have hC : algebraMap ℂ (Poly r) (g.coeff s)
                = MvPolynomial.C (g.coeff s) := by
              rw [MvPolynomial.algebraMap_eq]
            rw [hC, MvPolynomial.totalDegree_C]
          · calc (s.prod fun i k => L i ^ k).totalDegree
                ≤ ∑ i ∈ s.support, ((L i ^ s i)).totalDegree :=
                  MvPolynomial.totalDegree_finsetProd _ _
              _ ≤ ∑ i ∈ s.support, s i := by
                  apply Finset.sum_le_sum
                  intro i _
                  calc ((L i ^ s i)).totalDegree ≤ s i * (L i).totalDegree :=
                        MvPolynomial.totalDegree_pow _ _
                    _ ≤ s i * 1 :=
                        mul_le_mul_of_nonneg_left (hL i) (Nat.zero_le _)
                    _ = s i := Nat.mul_one _
              _ = s.sum (fun _ e => e) := rfl
      _ = s.sum (fun _ e => e) := zero_add _
theorem slicePull_deg (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (g : Poly d) :
    (slicePull p₀ V r e g).totalDegree ≤ g.totalDegree := by
  apply totalDegree_aeval_linear_le
  intro i
  exact sliceForms_deg p₀ V r e i
theorem sliceIdeal_le (X : AffineVariety d) (p₀ : Point d) (V : Submodule ℂ (Point d))
    (r : ℕ) (e : (Fin r → ℂ) ≃ₗ[ℂ] V)
    (hXsub : X.points ⊆ ↑(AffineSubspace.mk' p₀ V)) :
    sliceIdeal p₀ V r e ≤ X.ideal := by
  intro g hg
  have hker : slicePull p₀ V r e g = 0 := RingHom.mem_ker.mp hg
  have hvan : g ∈ MvPolynomial.vanishingIdeal ℂ X.points := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hxS := hXsub hx
    rw [← sliceRange p₀ V r e] at hxS
    obtain ⟨y, hy⟩ := hxS
    subst hy
    simp only []
    rw [← slicePull_apply p₀ V r e y g, hker]
    rfl
  rwa [AffineVariety.vanishingIdeal_points] at hvan
theorem finrank_point (d : ℕ) : Module.finrank ℂ (Point d) = d := by
  rw [Module.finrank_pi]
  simp
theorem finrank_quotDir (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) :
    Module.finrank ℂ (Point d ⧸ V) = d - r := by
  have htot : Module.finrank ℂ (Point d) = d := finrank_point d
  have hadd := Submodule.finrank_quotient_add_finrank V
  omega
noncomputable def quotEquiv (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) : (Point d ⧸ V) ≃ₗ[ℂ] (Fin (d - r) → ℂ) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_quotDir V r hr, finrank_pi_fin])
noncomputable def projQuot (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) : Point d →ₗ[ℂ] (Fin (d - r) → ℂ) :=
  (quotEquiv V r hr).toLinearMap.comp V.mkQ
theorem projQuot_ker (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) : LinearMap.ker (projQuot V r hr) = V := by
  ext x
  simp only [LinearMap.mem_ker, projQuot, LinearMap.comp_apply]
  constructor
  · intro hx
    have hmk : V.mkQ x = 0 := by
      have hinj := (quotEquiv V r hr).injective
      have h0 : (quotEquiv V r hr) (V.mkQ x) = (quotEquiv V r hr) 0 := by
        simpa using hx
      exact hinj h0
    have hmem : x ∈ LinearMap.ker V.mkQ := LinearMap.mem_ker.mpr hmk
    rwa [Submodule.ker_mkQ] at hmem
  · intro hx
    have hmem : x ∈ LinearMap.ker V.mkQ := by
      rwa [Submodule.ker_mkQ]
    have hmk : V.mkQ x = 0 := LinearMap.mem_ker.mp hmem
    rw [hmk, map_zero]
noncomputable def cutForms (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) : Fin (d - r) → Poly d :=
  fun i => (∑ j : Fin d, MvPolynomial.C (((projQuot V r hr) (Pi.single j 1)) i) *
      MvPolynomial.X j) - MvPolynomial.C (((projQuot V r hr) p₀) i)
theorem cutForms_deg (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (i : Fin (d - r)) :
    (cutForms p₀ V r hr i).totalDegree ≤ 1 := by
  unfold cutForms
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le_iff.mpr ⟨?_, ?_⟩)
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    apply Finset.sup_le
    intro j _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp
  · rw [← map_neg]
    simp
theorem cutForms_eval (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (x : Point d) (i : Fin (d - r)) :
    MvPolynomial.aeval x (cutForms p₀ V r hr i)
      = ((projQuot V r hr) (x - p₀)) i := by
  have hx : ((projQuot V r hr) x) i
      = ∑ j : Fin d, x j * (((projQuot V r hr) (Pi.single j 1)) i) := by
    conv_lhs => rw [pi_decomp x]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin d, (((projQuot V r hr) (Pi.single j 1)) i) * x j)
      = ∑ j : Fin d, x j * (((projQuot V r hr) (Pi.single j 1)) i) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp : ((projQuot V r hr) p₀) i
      = ∑ j : Fin d, p₀ j * (((projQuot V r hr) (Pi.single j 1)) i) := by
    conv_lhs => rw [pi_decomp p₀]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  unfold cutForms
  simp only [map_sub, map_sum, map_mul, aeval_C_self, MvPolynomial.aeval_X]
  rw [Pi.sub_apply, hx, hp, hsum]
theorem cutForms_mem (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (x : Point d) :
    x ∈ AffineSubspace.mk' p₀ V ↔
      ∀ i : Fin (d - r), MvPolynomial.aeval x (cutForms p₀ V r hr i) = 0 := by
  rw [AffineSubspace.mem_mk']
  constructor
  · intro hx i
    rw [cutForms_eval]
    have hx' : x - p₀ ∈ V := by rwa [vsub_eq_sub] at hx
    have hP : (projQuot V r hr) (x - p₀) = 0 :=
      LinearMap.mem_ker.mp (by rw [projQuot_ker]; exact hx')
    simp [hP]
  · intro hx
    have hP : (projQuot V r hr) (x - p₀) = 0 := by
      funext i
      show ((projQuot V r hr) (x - p₀)) i = (0 : Fin (d - r) → ℂ) i
      rw [Pi.zero_apply]
      have hi := hx i
      rwa [cutForms_eval] at hi
    have hxV : x - p₀ ∈ V := by
      have hmem : x - p₀ ∈ LinearMap.ker (projQuot V r hr) :=
        LinearMap.mem_ker.mpr hP
      rwa [projQuot_ker] at hmem
    rwa [vsub_eq_sub]
theorem cutForms_mem_ideal (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (e : (Fin r → ℂ) ≃ₗ[ℂ] V)
    (i : Fin (d - r)) : cutForms p₀ V r hr i ∈ sliceIdeal p₀ V r e := by
  have hdeg : (slicePull p₀ V r e (cutForms p₀ V r hr i)).totalDegree ≤ 1 := by
    refine le_trans (slicePull_deg p₀ V r e _) ?_
    exact cutForms_deg p₀ V r hr i
  have hvan : ∀ y : Fin r → ℂ,
      MvPolynomial.aeval y (slicePull p₀ V r e (cutForms p₀ V r hr i)) = 0 := by
    intro y
    rw [slicePull_apply]
    have hmem : (p₀ + e y : Point d) ∈ AffineSubspace.mk' p₀ V := by
      rw [AffineSubspace.mem_mk']
      have hsub : (p₀ + (e y : Point d)) -ᵥ p₀ = (e y : Point d) := by
        rw [vsub_eq_sub]
        abel
      rw [hsub]
      exact (e y).property
    have hcut := (cutForms_mem p₀ V r hr (p₀ + e y : Point d)).mp hmem i
    exact hcut
  have hzero := linear_eq_zero _ hdeg hvan
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  exact hzero
theorem sliceIdeal_zeroLocus (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (e : (Fin r → ℂ) ≃ₗ[ℂ] V) :
    MvPolynomial.zeroLocus ℂ (sliceIdeal p₀ V r e) = ↑(AffineSubspace.mk' p₀ V) := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff, SetLike.mem_coe]
  constructor
  · intro hx
    have hcut : ∀ i : Fin (d - r),
        MvPolynomial.aeval x (cutForms p₀ V r hr i) = 0 := by
      intro i
      exact hx _ (cutForms_mem_ideal p₀ V r hr e i)
    have hmem := (cutForms_mem p₀ V r hr x).mpr hcut
    exact hmem
  · intro hx g hg
    have hxS : x ∈ Set.range (fun y : Fin r → ℂ => (p₀ + e y : Point d)) := by
      rw [sliceRange p₀ V r e]
      exact hx
    obtain ⟨y, hy⟩ := hxS
    subst hy
    simp only []
    have hker : slicePull p₀ V r e g = 0 := RingHom.mem_ker.mp hg
    rw [← slicePull_apply p₀ V r e y g, hker]
    exact map_zero _
theorem sliceIdeal_dim_le (p₀ : Point d) (V : Submodule ℂ (Point d)) (r : ℕ)
    (hr : Module.finrank ℂ V = r) (e : (Fin r → ℂ) ≃ₗ[ℂ] V) :
    OAI.QuarticPowerFree.affineDimension (sliceIdeal p₀ V r e) ≤ r := by
  classical
  have hQdeg : ((Polynomial.X + Polynomial.C ((r : ℕ) : ℚ) : Polynomial ℚ) ^ r).natDegree
      = r := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hfactN : ∀ T : ℕ, (T + r).factorial
      = T.factorial * ∏ i ∈ Finset.range r, (T + 1 + i) := by
    intro T
    have h1 : ∏ i ∈ Finset.range (T + r), (i + 1) = (T + r).factorial :=
      Finset.prod_range_add_one_eq_factorial _
    have h2 : ∏ i ∈ Finset.range T, (i + 1) = T.factorial :=
      Finset.prod_range_add_one_eq_factorial _
    have h3 : ∏ i ∈ Finset.range (T + r), (i + 1)
        = (∏ i ∈ Finset.range T, (i + 1))
          * ∏ i ∈ Finset.range r, (T + 1 + i) := by
      rw [Finset.prod_range_add (fun i => i + 1) T r]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [h1, h2] at h3
    exact h3
  have hPR : ∀ T : ℕ, (T + r).choose r * r.factorial
      = ∏ i ∈ Finset.range r, (T + 1 + i) := by
    intro T
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ T + r)
    rw [show T + r - r = T by omega] at hch
    have hTeq : (T + r).choose r * r.factorial * T.factorial
        = (∏ i ∈ Finset.range r, (T + 1 + i)) * T.factorial := by
      rw [hch, hfactN]
      ring
    exact mul_right_cancel₀ (Nat.factorial_ne_zero T) hTeq
  have hchoose_le : ∀ T : ℕ, (T + r).choose r ≤ (T + r) ^ r := by
    intro T
    have hr1 : 1 ≤ r.factorial := by
      have h := Nat.factorial_pos r
      omega
    calc (T + r).choose r = (T + r).choose r * 1 := (mul_one _).symm
      _ ≤ (T + r).choose r * r.factorial :=
        mul_le_mul_of_nonneg_left hr1 (Nat.zero_le _)
      _ = ∏ i ∈ Finset.range r, (T + 1 + i) := hPR T
      _ ≤ ∏ _i ∈ Finset.range r, (T + r) := by
        apply Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i hi => ?_)
        have hiT : i < r := Finset.mem_range.mp hi
        omega
      _ = (T + r) ^ r := by
        rw [Finset.prod_const, Finset.card_range]
  have hQeval : ∀ T : ℕ, (((T + r).choose r : ℕ) : ℚ)
      ≤ ((Polynomial.X + Polynomial.C ((r : ℕ) : ℚ) : Polynomial ℚ) ^ r).eval
        (T : ℚ) := by
    intro T
    have h1 : (((T + r).choose r : ℕ) : ℚ) ≤ ((((T + r) ^ r : ℕ)) : ℚ) :=
      Nat.cast_le.mpr (hchoose_le T)
    have h2 : ((((T + r) ^ r : ℕ)) : ℚ)
        = ((Polynomial.X + Polynomial.C ((r : ℕ) : ℚ) : Polynomial ℚ) ^ r).eval
          (T : ℚ) := by
      push_cast
      simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
    rwa [h2] at h1
  have hHTle : ∀ T : ℕ,
      ((Module.finrank ℂ ↥(Submodule.map
        (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)).toLinearMap
        (OAI.QuarticPowerFree.totalSpace T)) : ℕ) : ℚ)
      ≤ (((T + r).choose r : ℕ) : ℚ) := by
    intro T
    haveI := OAI.QuarticPowerFree.totalSpace_finite (n := d) (K := ℂ) (T := T)
    haveI := OAI.QuarticPowerFree.totalSpace_finite (n := r) (K := ℂ) (T := T)
    let Ψ : ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T) →ₗ[ℂ]
        Poly r :=
      (slicePull p₀ V r e).toLinearMap.comp
        (OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T).subtype
    let Φ : ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T) →ₗ[ℂ]
        (Poly d ⧸ sliceIdeal p₀ V r e) :=
      (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)).toLinearMap.comp
        (OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T).subtype
    have hΨcomp : ∀ g : ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T),
        Ψ g = slicePull p₀ V r e (g : Poly d) := fun g => rfl
    have hΦcomp : ∀ g : ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T),
        Φ g = (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)) (g : Poly d) :=
      fun g => rfl
    have hrange : LinearMap.range Φ = Submodule.map
        (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)).toLinearMap
        (OAI.QuarticPowerFree.totalSpace T) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, g.property, (hΦcomp g).symm⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, hg⟩, hΦcomp _⟩
    have hker : LinearMap.ker Φ = LinearMap.ker Ψ := by
      ext g
      simp only [LinearMap.mem_ker]
      rw [hΦcomp]
      constructor
      · intro h1
        have hmk2 : Ideal.Quotient.mk (sliceIdeal p₀ V r e) (g : Poly d) = 0 := by
          rwa [Ideal.Quotient.mkₐ_eq_mk] at h1
        have hgJ : (g : Poly d) ∈ sliceIdeal p₀ V r e :=
          Ideal.Quotient.eq_zero_iff_mem.mp hmk2
        have hpi : slicePull p₀ V r e (g : Poly d) = 0 := RingHom.mem_ker.mp hgJ
        rw [hΨcomp]
        exact hpi
      · intro h2
        have hpi : slicePull p₀ V r e (g : Poly d) = 0 := by
          rwa [hΨcomp] at h2
        have hgJ : (g : Poly d) ∈ sliceIdeal p₀ V r e :=
          RingHom.mem_ker.mpr hpi
        have hmk2 : Ideal.Quotient.mk (sliceIdeal p₀ V r e) (g : Poly d) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hgJ
        have hmk : (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)) (g : Poly d) = 0 :=
          hmk2
        exact hmk
    have hΦ := LinearMap.finrank_range_add_finrank_ker Φ
    have hΨ := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrange_le : LinearMap.range Ψ
        ≤ OAI.QuarticPowerFree.totalSpace (σ := Fin r) (K := ℂ) T := by
      intro y hy
      obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hy
      rw [hΨcomp]
      rw [OAI.QuarticPowerFree.mem_totalSpace]
      have hgT : ((g : Poly d)) ∈ OAI.QuarticPowerFree.totalSpace T := g.property
      rw [OAI.QuarticPowerFree.mem_totalSpace] at hgT
      exact le_trans (slicePull_deg _ _ _ _ _) hgT
    have hrangeΨ : Module.finrank ℂ ↥(LinearMap.range Ψ)
        ≤ Module.finrank ℂ
          ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin r) (K := ℂ) T) :=
      Submodule.finrank_mono hrange_le
    have hfin2 : Module.finrank ℂ
        ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin r) (K := ℂ) T)
        = (T + r).choose r :=
      OAI.QuarticPowerFree.totalSpace_finrank T
    have hMeq : Module.finrank ℂ ↥(Submodule.map
        (Ideal.Quotient.mkₐ ℂ (sliceIdeal p₀ V r e)).toLinearMap
        (OAI.QuarticPowerFree.totalSpace T))
        = Module.finrank ℂ ↥(LinearMap.range Ψ) := by
      rw [← hrange]
      have h1 : Module.finrank ℂ ↥(LinearMap.range Φ)
          + Module.finrank ℂ ↥(LinearMap.ker Φ)
          = Module.finrank ℂ ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T) := hΦ
      have h2 : Module.finrank ℂ ↥(LinearMap.range Ψ)
          + Module.finrank ℂ ↥(LinearMap.ker Ψ)
          = Module.finrank ℂ ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin d) (K := ℂ) T) := hΨ
      rw [hker] at h1
      omega
    rw [hMeq]
    exact_mod_cast le_trans hrangeΨ (le_of_eq hfin2)
  have hdim : OAI.QuarticPowerFree.affineDimension (sliceIdeal p₀ V r e)
      = (OAI.QuarticPowerFree.coordinateHilbert (sliceIdeal p₀ V r e)).natDegree :=
    rfl
  rw [hdim]
  conv_rhs => rw [← hQdeg]
  apply OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually
        (sliceIdeal p₀ V r e)] with T hT
    exact le_trans (Nat.cast_nonneg _) (le_of_eq hT)
  · filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually
        (sliceIdeal p₀ V r e)] with T hT
    exact le_trans (le_of_eq hT.symm)
      (le_trans (by exact_mod_cast hHTle T) (hQeval T))
theorem dim_le_of_mem_flat (X : AffineVariety d) (k : ℕ) (hX : X.IsIrreducible)
    (hk : X.dimension = k) (p₀ : Point d) (V : Submodule ℂ (Point d))
    (hXS : X.points ⊆ ↑(AffineSubspace.mk' p₀ V))
    (r : ℕ) (hr : Module.finrank ℂ V = r) : k ≤ r := by
  classical
  haveI : X.ideal.IsPrime := hX
  have e := coordEquiv V r hr
  haveI : (sliceIdeal p₀ V r e).IsPrime := sliceIdeal_prime p₀ V r e
  have hJI : sliceIdeal p₀ V r e ≤ X.ideal := sliceIdeal_le X p₀ V r e hXS
  have hdimJ := sliceIdeal_dim_le p₀ V r hr e
  have hdimX : OAI.QuarticPowerFree.affineDimension X.ideal = k := hk
  have hanti := OAI.QuarticPowerFree.affineDimension_antitone
    (sliceIdeal p₀ V r e) X.ideal hJI
  omega
theorem span_eq_of_dim_eq (X : AffineVariety d) (k : ℕ) (hX : X.IsIrreducible)
    (hk : X.dimension = k) (hXne : X.points.Nonempty)
    (p₀ : Point d) (V : Submodule ℂ (Point d))
    (hXS : X.points ⊆ ↑(AffineSubspace.mk' p₀ V))
    (r : ℕ) (hr : Module.finrank ℂ V = r) (hkr : k = r) :
    X.points = ↑(AffineSubspace.mk' p₀ V) := by
  classical
  haveI : X.ideal.IsPrime := hX
  by_cases hr0 : r = 0
  · subst hr0
    have hVbot : V = ⊥ :=
      Submodule.finrank_eq_zero.mp hr
    have hS : (↑(AffineSubspace.mk' p₀ V) : Set (Point d)) = {p₀} := by
      rw [hVbot]
      ext x
      simp only [AffineSubspace.mem_mk', SetLike.mem_coe, Set.mem_singleton_iff,
        Submodule.mem_bot]
      exact vsub_eq_zero_iff_eq
    rw [hS] at hXS ⊢
    obtain ⟨x0, hx0⟩ := hXne
    have hx0' : x0 = p₀ := Set.mem_singleton_iff.mp (hXS hx0)
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mp (hXS hx)
    · intro hxp
      subst hxp
      exact hx0' ▸ hx0
  · obtain ⟨h, hh⟩ : ∃ h, r = h + 1 := Nat.exists_eq_succ_of_ne_zero hr0
    subst hh
    have e := coordEquiv V (h + 1) hr
    haveI : (sliceIdeal p₀ V (h + 1) e).IsPrime :=
      sliceIdeal_prime p₀ V (h + 1) e
    have hJI : sliceIdeal p₀ V (h + 1) e ≤ X.ideal :=
      sliceIdeal_le X p₀ V (h + 1) e hXS
    have hdimJ_le := sliceIdeal_dim_le p₀ V (h + 1) hr e
    have hdimX : OAI.QuarticPowerFree.affineDimension X.ideal = k := hk
    have hanti := OAI.QuarticPowerFree.affineDimension_antitone
      (sliceIdeal p₀ V (h + 1) e) X.ideal hJI
    have hdimJ : OAI.QuarticPowerFree.affineDimension (sliceIdeal p₀ V (h + 1) e)
        = h + 1 := by
      omega
    have hdimX2 : OAI.QuarticPowerFree.affineDimension X.ideal = h + 1 := by
      rw [hdimX]
      exact hkr
    have hIJ : sliceIdeal p₀ V (h + 1) e = X.ideal := by
      apply OAI.QuarticPowerFree.prime_same_dimension_eq
      · exact hJI
      · exact hdimJ
      · exact hdimX2
    have hloc : X.points
        = MvPolynomial.zeroLocus ℂ (sliceIdeal p₀ V (h + 1) e) := by
      have h1 : X.points = MvPolynomial.zeroLocus ℂ X.ideal := rfl
      rwa [← hIJ] at h1
    rw [hloc, sliceIdeal_zeroLocus p₀ V (h + 1) hr e]
theorem commonflat_aux (X : AffineVariety d) (k : ℕ) (hX : X.IsIrreducible)
    (hk : X.dimension = k) (hXne : X.points.Nonempty) (hnl : ¬ IsFlat X)
    (hkd : k + 1 < d) (G : AffineSubspace ℂ (Point d))
    (hG : Module.finrank ℂ G.direction ≤ k + 1) (hXG : X.points ⊆ ↑G) :
    complexSpan X ≠ ⊤ ∧ G = complexSpan X := by
  classical
  haveI : X.ideal.IsPrime := hX
  set S : AffineSubspace ℂ (Point d) := complexSpan X with hS
  have hSG : S ≤ G := affineSpan_le.mpr hXG
  have hdir : S.direction ≤ G.direction := AffineSubspace.direction_le hSG
  have hfrank : Module.finrank ℂ S.direction ≤ Module.finrank ℂ G.direction :=
    Submodule.finrank_mono hdir
  have hstop : Module.finrank ℂ (⊤ : AffineSubspace ℂ (Point d)).direction = d := by
    rw [AffineSubspace.direction_top, finrank_top]
    exact finrank_point d
  have hSne : (S : Set (Point d)).Nonempty :=
    hXne.mono (subset_affineSpan ℂ _)
  obtain ⟨p₀, hp₀⟩ := hSne
  have hp₀' : p₀ ∈ S := hp₀
  have hSeq : S = AffineSubspace.mk' p₀ S.direction :=
    (AffineSubspace.mk'_eq hp₀').symm
  have hr_le : Module.finrank ℂ S.direction ≤ k + 1 := le_trans hfrank hG
  have hSXS : X.points ⊆ ↑(AffineSubspace.mk' p₀ S.direction) := by
    rw [← hSeq]
    exact subset_affineSpan ℂ _
  by_cases hrk : Module.finrank ℂ S.direction ≤ k
  · have hkle : k ≤ Module.finrank ℂ S.direction :=
      dim_le_of_mem_flat X k hX hk p₀ S.direction hSXS _ rfl
    have hreq : Module.finrank ℂ S.direction = k := le_antisymm hrk hkle
    have hflat : IsFlat X := by
      refine ⟨S, ?_⟩
      have heq := span_eq_of_dim_eq X k hX hk hXne p₀ S.direction hSXS _ rfl
        (by omega : k = Module.finrank ℂ ↥S.direction)
      rwa [← hSeq] at heq
    exact absurd hflat hnl
  · have hr_eq : Module.finrank ℂ S.direction = k + 1 := by omega
    have hGdir_eq : S.direction = G.direction := by
      have hle2 : Module.finrank ℂ S.direction = Module.finrank ℂ G.direction := by
        omega
      exact Submodule.eq_of_le_of_finrank_eq hdir hle2
    have hGS : S = G :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hGdir_eq ⟨p₀, hp₀⟩ hSG
    have hSne_top : S ≠ ⊤ := by
      intro htop
      have hfin : Module.finrank ℂ S.direction = d := by
        rw [htop]
        exact hstop
      omega
    exact ⟨hSne_top, hGS.symm⟩
end GeoCommon
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackE.ComplexSpan
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
def cplxLinearMap : RPoint d →ₗ[ℝ] Point d where
  toFun := cplx
  map_add' := by intro x y; ext i; simp [cplx]
  map_smul' := by intro t x; ext i; simp [cplx]
theorem exists_complex_span_of_real_subspace (U : Submodule ℝ (RPoint d)) :
    ∃ W : Submodule ℂ (Point d), Module.finrank ℂ W ≤ Module.finrank ℝ U ∧
      ∀ v ∈ U, cplx v ∈ W := by
  classical
  let b := Module.finBasis ℝ U
  let W := Submodule.span ℂ (Set.range fun i => cplx (b i : RPoint d))
  refine ⟨W, ?_, ?_⟩
  · simpa only [W, Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := ℂ) (fun i => cplx (b i : RPoint d)))
  · intro v hv
    have hb : ∑ i, b.repr ⟨v, hv⟩ i • (b i : RPoint d) = v := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg U.subtype (b.sum_repr ⟨v, hv⟩)
    have hc := congrArg (fun x : RPoint d => cplxLinearMap x) hb
    rw [map_sum] at hc
    simp only [map_smul] at hc
    change (∑ i, b.repr ⟨v, hv⟩ i • cplx (b i : RPoint d)) = cplx v at hc
    rw [← hc]
    change (∑ i, b.repr ⟨v, hv⟩ i • cplx (b i : RPoint d)) ∈ W.restrictScalars ℝ
    apply (W.restrictScalars ℝ).sum_mem
    intro i _
    apply (W.restrictScalars ℝ).smul_mem
    exact Submodule.subset_span ⟨i, rfl⟩
theorem radialProjection_submodule_le_of_mem (p q : RPoint d)
    (hq : cplx q ≠ cplx p) (W : Submodule ℂ (Point d))
    (hmem : cplx (q - p) ∈ W) :
    (radialProjection (cplx p) (cplx q) hq).submodule ≤ W := by
  rw [radialProjection, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  have hsub : cplx (q - p) = cplx q - cplx p := by ext i; simp [cplx]
  rwa [hsub] at hmem
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.RadiusClass
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem sum_card_filter_swap {α β : Type*} (S : Finset α) (T : Finset β)
    (R : α → β → Prop) :
    ∑ x ∈ S, (T.filter (R x)).card = ∑ y ∈ T, (S.filter fun x => R x y).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm
open Classical in
theorem card_le_two_mul_of_many_collisions {α β : Type*} (S : Finset α) (Z : Finset β)
    (R : α → β × β → Prop) (M B : ℝ) (hM : 0 < M) (hB : 0 ≤ B) (hZ : Z.Nonempty)
    (hrow : ∀ x ∈ S, (Z.card : ℝ) ^ 2 / (2 * M) ≤
      ((Z.offDiag.filter (R x)).card : ℝ))
    (hcol : ∀ e ∈ Z.offDiag, ((S.filter fun x => R x e).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ 2 * M * B := by
  classical
  have hcount :
      (S.card : ℝ) * ((Z.card : ℝ) ^ 2 / (2 * M)) ≤
        (Z.card : ℝ) ^ 2 * B := by
    calc
      _ = ∑ x ∈ S, (Z.card : ℝ) ^ 2 / (2 * M) := by simp
      _ ≤ ∑ x ∈ S, ((Z.offDiag.filter (R x)).card : ℝ) :=
        Finset.sum_le_sum hrow
      _ = ∑ e ∈ Z.offDiag, ((S.filter fun x => R x e).card : ℝ) := by
        exact_mod_cast sum_card_filter_swap S Z.offDiag R
      _ ≤ ∑ _ ∈ Z.offDiag, B := Finset.sum_le_sum hcol
      _ = (Z.offDiag.card : ℝ) * B := by simp
      _ ≤ (Z.card : ℝ) ^ 2 * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        have h := Finset.card_le_card (show Z.offDiag ⊆ Z.product Z from by
          intro e he
          exact Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp he).1,
            (Finset.mem_offDiag.mp he).2.1⟩)
        simpa [Finset.card_product, pow_two] using (Nat.cast_le.mpr h :
          (Z.offDiag.card : ℝ) ≤ (Z.product Z).card)
  have hL : 0 < (Z.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
    positivity
  have hcount' : (S.card : ℝ) * (Z.card : ℝ) ^ 2 ≤
      ((Z.card : ℝ) ^ 2 * B) * (2 * M) := by
    exact (div_le_iff₀ (by positivity : 0 < 2 * M)).mp (by
      simpa [mul_div_assoc] using hcount)
  apply (mul_le_mul_iff_right₀ hL).mp
  nlinarith [hcount']
theorem inner_sub_sub_eq_zero_of_dist_eq (p q z z' : RPoint d)
    (hp : dist z p = dist z' p) (hq : dist z q = dist z' q) :
    inner ℝ (q - p) (z - z') = 0 := by
  have h := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq hp hq
  have h' : inner ℝ (q - p) (z' - z) = 0 := by simpa only [vsub_eq_sub] using h
  rw [← neg_sub z' z, inner_neg_right, h', neg_zero]
theorem exists_generator_inner_ne_zero (p : RPoint d) (T : Finset (RPoint d))
    (n : RPoint d) (hn : n ≠ 0)
    (hmem : n ∈ Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))) :
    ∃ q ∈ T, inner ℝ (q - p) n ≠ 0 := by
  classical
  by_contra! hz
  have hspan : ∀ v ∈ Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d))),
      inner ℝ v n = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q, hq, rfl⟩ := hv
      exact hz q hq
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul r x _ hx => simp [inner_smul_left, hx]
  exact hn ((inner_self_eq_zero).mp (hspan n hmem))
theorem exists_partner_inner_ne_zero_of_projection_ne (p : RPoint d)
    (T : Finset (RPoint d)) (z z' : RPoint d)
    (hproj :
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z ≠
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z') :
    ∃ q ∈ T, inner ℝ (q - p) (z - z') ≠ 0 := by
  let U := Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))
  let n : U := U.orthogonalProjectionOnto (z - z')
  have hn : (n : RPoint d) ≠ 0 := by
    intro hz
    apply hproj
    have hn0 : n = 0 := Subtype.ext hz
    change U.orthogonalProjectionOnto (z - z') = 0 at hn0
    rw [map_sub, sub_eq_zero] at hn0
    exact hn0
  obtain ⟨q, hq, hneq⟩ := exists_generator_inner_ne_zero p T (n : RPoint d) hn n.property
  refine ⟨q, hq, ?_⟩
  have hqU : q - p ∈ U := Submodule.subset_span ⟨q, hq, rfl⟩
  have hinner : inner ℝ (q - p) (n : RPoint d) = inner ℝ (q - p) (z - z') :=
    U.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨q - p, hqU⟩ (z - z')
  rwa [hinner] at hneq
theorem proper_section_of_projection_ne (p : RPoint d) (T : Finset (RPoint d))
    (Y : ProjectiveVariety d) (hY : ∀ q ∈ T, DirMem Y p q) (z z' : RPoint d)
    (hproj :
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z ≠
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z') :
    ∃ v ∈ Y.affineCone.points, ∑ i, v i * cplx (z - z') i ≠ 0 := by
  obtain ⟨q, hq, hneq⟩ := exists_partner_inner_ne_zero_of_projection_ne p T z z' hproj
  obtain ⟨hne, hdir⟩ := hY q hq
  have hsub : cplx (q - p) = cplx q - cplx p := by ext i; simp [cplx]
  refine ⟨cplx (q - p), ?_, ?_⟩
  · change cplx (q - p) ∈ MvPolynomial.zeroLocus ℂ Y.ideal
    rw [hsub]
    exact hdir (cplx q - cplx p) (sub_ne_zero.mpr hne) rfl
  · have hsum : ∑ i, cplx (q - p) i * cplx (z - z') i =
        ((inner ℝ (q - p) (z - z') : ℝ) : ℂ) := by
      simp only [cplx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    exact_mod_cast hneq
open Classical in
theorem direction_section_count_le (p : RPoint d) (T : Finset (RPoint d))
    (F : ProjectiveFamily.Family d) (n : RPoint d) (C A degree : ℝ) (a : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hcover : ∀ q ∈ T, inner ℝ (q - p) n = 0 → ∃ V ∈ F, DirMem V p q)
    (hdegree : (∑ V ∈ F, (V.degree : ℝ)) ≤ degree)
    (hcap : ∀ V ∈ F, ((T.filter fun q => DirMem V p q).card : ℝ) ≤
      C * (V.degree : ℝ) * A ^ a) :
    ((T.filter fun q => inner ℝ (q - p) n = 0).card : ℝ) ≤ C * degree * A ^ a := by
  classical
  have hsubset : (T.filter fun q => inner ℝ (q - p) n = 0) ⊆
      F.biUnion (fun V => T.filter fun q => DirMem V p q) := by
    intro q hq
    obtain ⟨hqT, hqn⟩ := Finset.mem_filter.mp hq
    obtain ⟨V, hVF, hqV⟩ := hcover q hqT hqn
    exact Finset.mem_biUnion.mpr ⟨V, hVF, Finset.mem_filter.mpr ⟨hqT, hqV⟩⟩
  calc
    _ ≤ ((F.biUnion (fun V => T.filter fun q => DirMem V p q)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsubset)
    _ ≤ ∑ V ∈ F, ((T.filter fun q => DirMem V p q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := F)
        (t := fun V => T.filter fun q => DirMem V p q))
    _ ≤ ∑ V ∈ F, C * (V.degree : ℝ) * A ^ a := Finset.sum_le_sum hcap
    _ = C * (∑ V ∈ F, (V.degree : ℝ)) * A ^ a := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C * degree * A ^ a := by gcongr
open Classical in
theorem direction_count_of_rich_radius (p : RPoint d) (T Z : Finset (RPoint d))
    (A M C degree : ℝ) (a : ℕ) (hA : 0 ≤ A) (hM : 0 < M) (hMA : M ≤ A)
    (hC : 0 ≤ C) (hdegree : 0 ≤ degree) (ha : 1 ≤ a) (hZ : Z.Nonempty)
    (hradius : ∀ z ∈ Z, ∀ z' ∈ Z, dist z p = dist z' p)
    (henergy : ∀ q ∈ T, (Z.card : ℝ) ^ 2 / (2 * M) ≤
      ((Z.offDiag.filter fun e => dist e.1 q = dist e.2 q).card : ℝ))
    (hsection : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
      ((T.filter fun q => inner ℝ (q - p) (z - z') = 0).card : ℝ) ≤
        C * degree * A ^ (a - 1)) :
    (T.card : ℝ) ≤ 2 * C * degree * A ^ a := by
  classical
  have hcount := card_le_two_mul_of_many_collisions T Z
    (fun q e => dist e.1 q = dist e.2 q) M (C * degree * A ^ (a - 1)) hM
    (by positivity) hZ henergy (by
      intro e he
      obtain ⟨hz, hz', hne⟩ := Finset.mem_offDiag.mp he
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
        (hsection e.1 hz e.2 hz' hne)
      intro q hq
      obtain ⟨hqT, heq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqT,
        inner_sub_sub_eq_zero_of_dist_eq p q e.1 e.2 (hradius e.1 hz e.2 hz') heq⟩)
  calc
    (T.card : ℝ) ≤ 2 * M * (C * degree * A ^ (a - 1)) := hcount
    _ ≤ 2 * A * (C * degree * A ^ (a - 1)) := by gcongr
    _ = 2 * C * degree * A ^ a := by
      have hpow : A ^ (a - 1) * A = A ^ a := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      calc
        _ = 2 * C * degree * (A ^ (a - 1) * A) := by ring
        _ = _ := by rw [hpow]
open Classical in
theorem direction_count_of_rich_radius_sections (p : RPoint d)
    (T Z : Finset (RPoint d)) (Y : ProjectiveVariety d) (A M C : ℝ)
    (hA : 0 ≤ A) (hM : 0 < M) (hMA : M ≤ A) (hC : 0 ≤ C)
    (hdegree : 0 ≤ (Y.degree : ℝ)) (ha : 1 ≤ Y.dimension)
    (hT : ∀ q ∈ T, DirMem Y p q) (hZ : Z.Nonempty)
    (hradius : ∀ z ∈ Z, ∀ z' ∈ Z, dist z p = dist z' p)
    (hproj : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z ≠
      (Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))).orthogonalProjectionOnto z')
    (henergy : ∀ q ∈ T, (Z.card : ℝ) ^ 2 / (2 * M) ≤
      ((Z.offDiag.filter fun e => dist e.1 q = dist e.2 q).card : ℝ))
    (hsections : ∀ n : RPoint d,
      (∃ v ∈ Y.affineCone.points, ∑ i, v i * cplx n i ≠ 0) →
      ∃ F : ProjectiveFamily.Family d,
        (∀ V ∈ F, V.IsIrreducible ∧ V.dimension + 1 = Y.dimension) ∧
        (∑ V ∈ F, (V.degree : ℝ)) ≤ (Y.degree : ℝ) ∧
        ∀ q ∈ T, inner ℝ (q - p) n = 0 → ∃ V ∈ F, DirMem V p q)
    (hcap : ∀ V : ProjectiveVariety d, V.IsIrreducible → V.dimension + 1 = Y.dimension →
      ((T.filter fun q => DirMem V p q).card : ℝ) ≤
        C * (V.degree : ℝ) * A ^ (Y.dimension - 1)) :
    (T.card : ℝ) ≤ 2 * C * (Y.degree : ℝ) * A ^ Y.dimension := by
  apply direction_count_of_rich_radius p T Z A M C (Y.degree : ℝ) Y.dimension
    hA hM hMA hC hdegree ha hZ hradius henergy
  intro z hz z' hz' hne
  obtain ⟨F, hF, hdeg, hcover⟩ := hsections (z - z')
    (proper_section_of_projection_ne p T Y hT z z' (hproj z hz z' hz' hne))
  exact direction_section_count_le p T F (z - z') C A (Y.degree : ℝ)
    (Y.dimension - 1) hC hA hcover hdeg
    (fun V hVF => hcap V (hF V hVF).1 (hF V hVF).2)
end Reduction
end
end DistinctDistances
end

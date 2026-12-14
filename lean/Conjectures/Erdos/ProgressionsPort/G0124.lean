import Conjectures.Erdos.ProgressionsPort.G0121

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.TranslationMajorCorrelationIdentity
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ L : Type} {U ι : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M) {e : ℕ}
    (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationSymbolProjection :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1) →*
      (weightedFiltration w d hwd).RealPolynomialSymbolGroup (fun _ : U => 1) :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.polynomialSymbol_lowerCentralSeries_eq_bot (fun _ : U => 1))
    (hM := (weightedFiltration w d hwd).polynomialSymbol_lowerCentralSeries_eq_bot (fun _ : U => 1))
    ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.filteredPolynomialSymbolMap (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
      (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : U => 1))

@[simp] theorem detectedTranslationSymbolProjection_coord
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (detectedTranslationSymbolProjection w d hw hwd M hM D P).coord =
      realificationLieHom
        ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.filteredPolynomialSymbolMap (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
          (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : U => 1)) P.coord := rfl

noncomputable def detectedTranslationSymbolLift :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1) →*
      (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1) :=
  (translationPolynomialSymbolLiftHom w d hw hwd).comp
    (detectedTranslationSymbolProjection w d hw hwd M hM D)

@[simp] theorem detectedTranslationSymbolLift_apply
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    detectedTranslationSymbolLift w d hw hwd M hM D P =
      translationPolynomialSymbolLift w d hw hwd
        (detectedTranslationSymbolProjection w d hw hwd M hM D P) := by
  simp only [detectedTranslationSymbolLift, MonoidHom.comp_apply,
    translationPolynomialSymbolLiftHom_apply]

@[simp] theorem detectedTranslationSymbolLift_log
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (detectedTranslationSymbolLift w d hw hwd M hM D P).log =
      (weightedFiltration w d hwd).realSymbolRepresentative (weightedBasis w d hw) (weightedBasisGrade w d)
        (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
        (realificationLieHom
          ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.filteredPolynomialSymbolMap (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
            (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : U => 1)) P.coord) := by
  rw [detectedTranslationSymbolLift_apply, translationPolynomialSymbolLift_log,
    detectedTranslationSymbolProjection_coord]

theorem detectedTranslationSymbolLift_mul
    (P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    detectedTranslationSymbolLift w d hw hwd M hM D (P * Q) =
      detectedTranslationSymbolLift w d hw hwd M hM D P *
        detectedTranslationSymbolLift w d hw hwd M hM D Q :=
  (detectedTranslationSymbolLift w d hw hwd M hM D).map_mul P Q

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationSymbolProjection_pairOrbitSymbol
    (p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1))
    (q : D.filtration.realification.PolynomialOrbit (fun _ : U => 1)) :
    detectedTranslationSymbolProjection w d hw hwd M hM D
      (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D p q b ω hN) = translationPolynomialSymbolHom w d hw hwd p := by
  apply NilpotentLieBCHGroup.ext
  rw [detectedTranslationSymbolProjection_coord, translationPolynomialSymbolHom_coord]
  exact pairOrbitSymbol_first_projection (weightedTranslationResidueNilmanifold w d hw hwd M hM) D (fun _ : U => 1) b ω hN
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) p q

theorem detectedTranslationSymbolLift_pairOrbitSymbol
    (p : (weightedFiltration w d hwd).realification.PolynomialOrbit (fun _ : U => 1))
    (q : D.filtration.realification.PolynomialOrbit (fun _ : U => 1)) :
    detectedTranslationSymbolLift w d hw hwd M hM D (pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM) D p q b ω hN) =
      translationPolynomialSymbolLift w d hw hwd (translationPolynomialSymbolHom w d hw hwd p) := by
  rw [detectedTranslationSymbolLift_apply,
    detectedTranslationSymbolProjection_pairOrbitSymbol w d hw hwd M hM D b ω hN]

theorem detectedTranslationSymbolLift_value_mem_fast
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W)) (t : U → ℝ) :
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval (fun _ : U => 1) t
      (detectedTranslationSymbolLift w d hw hwd M hM D P)).coord ∈
      realificationLieSubalgebra
        (W.map (weightedTranslationGradedProjection (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))) := by
  change eval₂ t (detectedTranslationSymbolLift w d hw hwd M hM D P).log ∈ _
  rw [detectedTranslationSymbolLift_log]
  unfold weightedTranslationGradedProjection
  have h := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.projected_realSymbolRepresentative_mem_homogeneous_image (weightedFiltration w d hwd) b ω hN
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true) (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : U => 1) W P.coord hP t
  convert h using 1

theorem detectedTranslationSymbolLift_coefficients_mem_fast
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W)) (α : U →₀ ℕ) :
    coefficients (detectedTranslationSymbolLift w d hw hwd M hM D P).log α ∈
      realificationLieSubalgebra
        (W.map (weightedTranslationGradedProjection (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))) := by
  rw [detectedTranslationSymbolLift_log]
  unfold weightedTranslationGradedProjection
  have h := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.projected_realSymbolRepresentative_coefficients_mem_homogeneous_image (weightedFiltration w d hwd) b ω hN
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true) (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D) (fun _ : U => 1) W P.coord hP α
  convert h using 1

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (v : σ → ℕ)

theorem realGradedSymbolPolynomial_constant (x : F.RealPolynomialSymbol v) :
    coefficients (F.realGradedSymbolPolynomial b ω hF v x) 0 = 0 := by
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  change ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
    (coefficients (F.realGradedSymbolPolynomial b ω hF v x) 0) i = 0
  apply F.realGradedSymbolPolynomial_coordinate_of_ne
  rw [map_zero]
  exact (F.adaptedBasis_weight_pos b ω hF i).ne

theorem scalarSymbolPolynomial_constant (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (g : F.RealPolynomialSymbolGroup v) :
    (F.scalarSymbolPolynomial b ω hF v θ g).coeff 0 = 0 := by
  rw [F.coeff_scalarSymbolPolynomial, F.realGradedSymbolPolynomial_constant, map_zero]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.PolynomialTranslationLie

open Module RationalFilteredNilmanifold VectorPolynomial

variable {B L : Type} {σ ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationBasePolynomial_constant
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) :
    coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) 0 = 0 := by
  rw [detectedTranslationBasePolynomial_coefficients,
    NilpotentLieFiltration.realGradedSymbolPolynomial_constant, map_zero]

theorem detectedTranslationBaseFunctional_basis_eq_zero_of_ne
    (i : B) (j : ι) (hj : ω j ≠ w i) :
    detectedTranslationBaseFunctional w d hw hwd M hM D i
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis
        b ω hN j) = 0 := by
  rw [detectedTranslationBaseFunctional_basis_apply, ite_eq_right hj]

theorem detectedTranslationBaseScalar_isHomogeneous
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) (i : B) :
    ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
      b ω hN (fun _ : σ => 1) (detectedTranslationBaseFunctional w d hw hwd M hM D i) g).IsHomogeneous (w i) := by
  exact NilpotentLieFiltration.scalarSymbolPolynomial_isWeightedHomogeneous
    _ b ω hN (fun _ : σ => 1) _ (w i)
    (fun j hj => detectedTranslationBaseFunctional_basis_eq_zero_of_ne
      w d hw hwd M hM D b ω hN i j hj) g

theorem detectedTranslationBasePolynomial_coordinate_isHomogeneous
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) (i : B) :
    (coordinate (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g)).IsHomogeneous (w i) := by
  rw [detectedTranslationBasePolynomial_coordinate]
  exact detectedTranslationBaseScalar_isHomogeneous w d hw hwd M hM D b ω hN g i

theorem detectedTranslationBasePolynomial_coefficients_apply_of_degree_ne
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) (α : σ →₀ ℕ) (i : B) (hα : α.degree ≠ w i) :
    coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) α i = 0 := by
  rw [detectedTranslationBasePolynomial_coefficients_apply]
  exact (detectedTranslationBaseScalar_isHomogeneous w d hw hwd M hM D b ω hN g i).coeff_eq_zero hα

theorem detectedTranslationBasePolynomial_coordinate_totalDegree_le
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) (i : B) :
    (coordinate (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g)).totalDegree ≤ w i :=
  (detectedTranslationBasePolynomial_coordinate_isHomogeneous w d hw hwd M hM D b ω hN g i).totalDegree_le

theorem detectedTranslationBasePolynomial_coordinate_homogeneousComponent
    (g : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup
      (fun _ : σ => 1)) (i : B) :
    MvPolynomial.homogeneousComponent (w i)
      (coordinate (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
        (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g)) =
      coordinate (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
        (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN g) :=
  MvPolynomial.weightedHomogeneousComponent_eq_self
    (detectedTranslationBasePolynomial_coordinate_isHomogeneous w d hw hwd M hM D b ω hN g i)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationGroupEval (u : U → ℝ) :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1) →*
      PolynomialTranslationGroupOver ℝ B :=
  (bchRealTranslationHom w d hwd).comp
    (((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
      (fun _ : U => 1) u).comp (detectedTranslationSymbolLift w d hw hwd M hM D))

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationGroupEval_major_factorization
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (partner : D.filtration.realification.PolynomialOrbit (fun _ : U => 1))
    (E P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hprod : E * P * Q = pairOrbitSymbol
      (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner b ω hN)
    (u : U → ℝ) :
    algebraicMajorSymbol
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F)
      (specializeMajorParameters (RingHom.id ℝ)
        (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F) 0)
      (majorTranslationTopCoordinates w A) u =
        detectedTranslationGroupEval w d hw hwd M hM D u E *
          detectedTranslationGroupEval w d hw hwd M hM D u P *
            detectedTranslationGroupEval w d hw hwd M hM D u Q := by
  rw [← majorTranslationPolynomialOrbit_degree_symbolLift_realEval w d hw hwd F hF A hA u,
    ← detectedTranslationSymbolLift_pairOrbitSymbol w d hw hwd M hM D b ω hN
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner,
    ← hprod]
  exact (detectedTranslationGroupEval w d hw hwd M hM D u).map_mul (E * P) Q |>.trans
    (congrArg (· * detectedTranslationGroupEval w d hw hwd M hM D u Q)
      ((detectedTranslationGroupEval w d hw hwd M hM D u).map_mul E P))

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationSymbolLift_base_coordinate
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) (i : B) :
    coordinate (((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i)).toAddMonoidHom
      (detectedTranslationSymbolLift w d hw hwd M hM D P).log =
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
      b ω hN (fun _ : U => 1) (detectedTranslationBaseFunctional w d hw hwd M hM D i) P := by
  rw [detectedTranslationSymbolLift_log]
  let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
  let η := (LinearMap.proj i).comp (baseLinear.comp (weightedSubalgebra w d).subtype)
  have h := N.filtration.homogeneousProjected_scalar_coordinate
    (weightedFiltration w d hwd) b ω hN
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    (fun _ : U => 1) η P.coord
  change N.filtration.scalarSymbolPolynomial b ω hN (fun _ : U => 1)
    (detectedTranslationBaseFunctional w d hw hwd M hM D i) P = _ at h
  dsimp only [η] at h
  rw [realifyTranslationBaseFunctional_eq_coord w d hw] at h
  convert h.symm using 1

theorem detectedTranslationGroupEval_base
    (u : U → ℝ)
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (detectedTranslationGroupEval w d hw hwd M hM D u P).base =
      eval₂ u (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P) := by
  funext i
  change (bchRealTranslationHom w d hwd
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval (fun _ : U => 1) u
      (detectedTranslationSymbolLift w d hw hwd M hM D P))).base i = _
  rw [bchRealTranslationHom_base_coordinate w d hw hwd]
  change ((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i)
      (eval₂ u (detectedTranslationSymbolLift w d hw hwd M hM D P).log) =
    (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ)
      (eval₂ u (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P))
  rw [coordinate_eval₂, coordinate_eval₂,
    detectedTranslationSymbolLift_base_coordinate w d hw hwd M hM D b ω hN,
    detectedTranslationBasePolynomial_coordinate w d hw hwd M hM D b ω hN]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationGroupEval_fast_potential
    (hd : 0 < d)
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (P : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W))
    (V : MvPolynomial B ℚ) :
    let fast := W.map (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))
    (∀ x ∈ fast, ∀ z ∈ fast.toSubmodule.map
      (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) →
    ∀ u z, z ∈ (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) →
    eval z (detectedTranslationGroupEval w d hw hwd M hM D u P).polynomial =
      eval₂ (algebraMap ℚ ℝ) z V -
        eval₂ (algebraMap ℚ ℝ) (z - (detectedTranslationGroupEval w d hw hwd M hM D u P).base) V := by
  intro fast hderiv u z hz
  have hg := detectedTranslationSymbolLift_value_mem_fast w d hw hwd M hM D b ω hN W P hP u
  have h := bchRealTranslationHom_eval_potential w d hw hd hwd fast V hderiv
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
      (fun _ : U => 1) u (detectedTranslationSymbolLift w d hw hwd M hM D P)) hg z hz
  simpa only [detectedTranslationGroupEval, MonoidHom.comp_apply, eval_map] using h

theorem detectedTranslationGroupEval_major_identity
    (hd : 0 < d)
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (partner : D.filtration.realification.PolynomialOrbit (fun _ : U => 1))
    (E P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hprod : E * P * Q = pairOrbitSymbol
      (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner b ω hN)
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W))
    (V : MvPolynomial B ℚ) :
    let fast := W.map (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))
    let K := (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))
    let Ftop := weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F
    let F₀ := specializeMajorParameters (RingHom.id ℝ) Ftop 0
    (∀ x ∈ fast, ∀ z ∈ fast.toSubmodule.map
      (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) →
    (∀ u, (detectedTranslationGroupEval w d hw hwd M hM D u Q).base ∈ K) →
    ∀ u z, z ∈ K →
      let shift := z - fun j => eval u (majorTranslationTopCoordinates w A j)
      let left := detectedTranslationGroupEval w d hw hwd M hM D u E
      let right := detectedTranslationGroupEval w d hw hwd M hM D u Q
      eval (Sum.elim u z) Ftop = eval shift F₀ + eval (shift + left.base) left.polynomial -
        eval₂ (algebraMap ℚ ℝ) (shift + left.base) V + eval z right.polynomial +
          eval₂ (algebraMap ℚ ℝ) (z - right.base) V := by
  intro fast K Ftop F₀ hderiv hright u z hz shift left right
  have hfactor := detectedTranslationGroupEval_major_factorization w d hw hwd M hM D b ω hN
    F hF A hA partner E P Q hprod u
  have hpotential := detectedTranslationGroupEval_fast_potential w d hw hwd M hM D b ω hN
    hd W P hP V hderiv u
  have hid := PolynomialTranslationGroupOver.algebraic_major_eval_on_subspace K
    (specializeMajorParameters (RingHom.id ℝ) Ftop u) F₀ (map (algebraMap ℚ ℝ) V)
    (fun j => eval u (majorTranslationTopCoordinates w A j)) left
    (detectedTranslationGroupEval w d hw hwd M hM D u P) right hfactor
    (by simpa only [eval_map] using hpotential) (hright u) z hz
  simpa only [specializeMajorParameters_eval, eval₂_id, eval_map] using hid

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped Matrix

universe u v z

theorem exists_detectedTranslation_separated_base :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B L : Type} {σ : Type u} {ι : Type v} {J : Type z}
    [Fintype B] [Fintype ι] [Fintype J] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (_hd : 1 ≤ d) {p : ℝ} (_hp : 0 ≤ p)
    (_hB : (Fintype.card B : ℝ) ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p)
    (_hJ : (Fintype.card J : ℝ) ≤ p)
    (_hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (W : LieSubalgebra ℚ
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (v : J → (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hvheight : ∀ j i, rationalLogHeight
      (((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hN).repr (v j) i) ≤ p)
    (E P Q X : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (_hprod : E * P * Q = X)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C)^C) ≤ T i)
    (_hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : σ => 1) T (Real.exp p) E)
    (_hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra
        b ω hN (fun _ : σ => 1) W))
    (m : ℕ) (_hm : 0 < m) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : σ => 1) m Q)
    (retained : Submodule ℝ (B → ℝ))
    (_hX : ∀ α, coefficients
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X) α ∈ retained)
    (_hretained : retained ≤ Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ)))),
    (∀ α, coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN E) α ∈
      Submodule.span ℝ (Set.range (fun j i =>
        (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ)))) ∧
    (∀ α, coefficients (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN Q) α ∈
      Submodule.span ℝ (Set.range (fun j i =>
        (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ)))) ∧
    ∀ u : σ → ℝ,
      (detectedTranslationGroupEval w d hw hwd M hM D u E).base ∈
        Submodule.span ℝ (Set.range (fun j i =>
          (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) ∧
      (detectedTranslationGroupEval w d hw hwd M hM D u Q).base ∈
        Submodule.span ℝ (Set.range (fun j i =>
          (detectedTranslationBaseMap w d hw hwd M hM D (v j) i : ℝ))) := by
  let budget : Polynomial ℕ := (Polynomial.X + 3)^5
  obtain ⟨C, hC, hsep⟩ := exists_vectorPolynomial_subspace_separation budget
  refine ⟨C, hC, ?_⟩
  intro B L σ ι J _ _ _ _ _ w d hw hwd _ M hM e D b ω hN hd p hp hB hι hJ
    hb W v hv hvheight E P Q X hprod T hT hE hP m hm hmp hQ retained hX hretained
  have hbudget : budget.eval₂ (Nat.castRingHom ℝ) p = (p + 3)^5 := by
    simp [budget, Polynomial.eval₂_pow]
  obtain ⟨hpbudget, hsmall, hceil⟩ := detectedTranslationSeparation_budget hp
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  let H : ℕ := ⌈Real.exp ((p + 2)^4)⌉₊
  let A : Matrix B J ℚ := fun i j => detectedTranslationBaseMap w d hw hwd M hM D (v j) i
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    exact rationalHeightLE_ceil_exp
      (detectedTranslationBaseFunctional_value_logHeight w d hw hwd M hM D
        b ω hN hp hι hb (v j) (hvheight j) i)
  obtain ⟨q, hq, hqbound, hgrid⟩ :=
    detectedTranslationBasePolynomial_exists_coefficient_grid w d hw hwd M hM D
      b ω hN hp hι hb hB m hm hmp Q hQ
  have hslow := detectedTranslationBasePolynomial_slow_coefficients w d hw hwd M hM D
    b ω hN hp hι hb T hTpos E hE
  have hqbudget : (q : ℝ) ≤ Real.exp (budget.eval₂ (Nat.castRingHom ℝ) p) := by
    rw [hbudget]
    exact hqbound.trans (Real.exp_le_exp.mpr hsmall)
  obtain ⟨hEco, hQco, hEeval, hQeval⟩ :=
    hsep A H q (one_le_ceil_exp _) hq hA p hp
      (by rw [hbudget]; exact hB.trans hpbudget)
      (by rw [hbudget]; exact hJ.trans hpbudget)
      (by rw [hbudget]; exact hceil) hqbudget T hT
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN X)
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN E)
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN P)
      (detectedTranslationBasePolynomial w d hw hwd M hM D b ω hN Q)
      (detectedTranslationBasePolynomial_factorization w d hw hwd M hM D b ω hN hd E P Q X hprod)
      (fun α => hretained (hX α))
      (detectedTranslationBasePolynomial_fast_coefficients_mem_span w d hw hwd M hM D b ω hN W v hv P hP)
      (detectedTranslationBasePolynomial_constant w d hw hwd M hM D b ω hN E)
      (detectedTranslationBasePolynomial_constant w d hw hwd M hM D b ω hN Q)
      (fun α i => (hslow α i).trans (by
        rw [hbudget]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hsmall)
          (monomialScale_pos T hTpos α).le)) hgrid
  refine ⟨hEco, hQco, fun u => ?_⟩
  rw [detectedTranslationGroupEval_base w d hw hwd M hM D b ω hN,
    detectedTranslationGroupEval_base w d hw hwd M hM D b ω hN]
  have heval (Y : VectorPolynomial σ ℝ (B → ℝ)) : eval₂ u Y = eval u Y := by
    simpa using (eval₂_algebraMap (S := ℝ) u Y)
  rw [heval, heval]
  exact ⟨hEeval u, hQeval u⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_separated_data
    (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (M : ℕ) (hM : 0 < M)
      (D : RationalFilteredNilmanifold L t e) (htd : t < d)
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      ∀ (retained : Fin d → Submodule ℝ (Fin m → ℝ)),
      (∀ h, HasLayerSamplingRank (h.val + 1) (fun i => (lengths i : ℝ))
        (Real.exp ((p + C)^C)) (retained h)
        (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i)))) →
      (∀ α, coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i))) α ∈
        ⨆ h, retained h) →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      let orbit := majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
        (fractionalCoefficientPolynomial_mem_weightedSupportLE F
          (Sum.elim (fun _ : U => 1) w) d hF) A hA
      let partner := D.raiseStepRealOrbit htd.le R.orbit
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C)^C) ∧
      ∃ (l : ℕ) (E P S : N.filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
        (W : LieSubalgebra ℚ N.filtration.AssociatedGraded)
        (v : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → N.filtration.AssociatedGraded)
        (Vfast : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial (Fin m) ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C)^C) ∧
        E * P * S = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          (D.raiseStep htd.le) orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1)
          (fun i => (lengths i : ℝ)) (Real.exp ((p + C)^C)) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l S ∧
        (∀ t : U → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
              (fun _ : U => 1)) P.coord)) ∈ realificationLieSubalgebra Vfast) ∧
        Vfast = W.map (weightedTranslationGradedProjection N.filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered
            (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))) ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (N.filtration.associatedGradedBasis b ω hLayers) ω W.toSubmodule ∧
        (∀ i j, rationalLogHeight ((N.filtration.associatedGradedBasis b ω hLayers).repr (v i) j) ≤ (p+C)^C) ∧
        P.coord ∈ realificationLieSubalgebra
          (N.filtration.symbolPointwiseSubalgebra b ω hLayers (fun _ : U => 1) W) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ Vfast, ∀ z ∈ Vfast.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤ Real.exp ((p + C)^C) ∧
        (∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + C)^C)) ∧
        (∀ h, retained h ≤ (Vfast.toSubmodule.baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
        ∀ u : U → ℝ,
          (detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u E).base ∈
            (Vfast.toSubmodule.baseChange ℝ).map
              (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) ∧
          (detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u S).base ∈
            (Vfast.toSubmodule.baseChange ℝ).map
              (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) := by
  obtain ⟨a, ha, hdata⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_potential_data d hd
  obtain ⟨c, hc, hcontain⟩ := exists_majorTranslation_samplingRank_le_real_base_image
  obtain ⟨s, hs, hsep⟩ := exists_detectedTranslation_separated_base
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajorSeparated_budget a c s
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
    retained hrank hAret N orbit partner
  let p₁ : ℝ := (p + a)^a
  have hp₁ : 0 ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).1
  have hpp₁ : p ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).2.1
  obtain ⟨hb₁, hb₂, hb₃⟩ := hbudget p hp
  have hlarge₁ (i : U) : Real.exp ((p + a)^a) ≤ (lengths i : ℝ) :=
    (Real.exp_le_exp.mpr hb₁).trans (hlarge i)
  obtain ⟨b, ω, hLayers, hb, l, E, P, S, W, v, Vfast, V, q,
      hl, hlp, hprod, hE, hS, hfast, hVfast, hv, hW, hh, hP, hV,
      hderiv, hq, hqp, hgrid, hmass, hcoeff⟩ :=
    hdata w hw hwd M hM D htd Ψ F hF A hA K T hT hLip R p hp hgeometry hbound hR hRcap
      origin lengths hlengths hU hlarge₁ β hβ hcorr
  have hdim : (Fintype.card (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L))) : ℝ) ≤ p₁ := by
    simpa only [Fintype.card_fin] using
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_pair_finrank_le_budget
        (D.raiseStep htd.le) hgeometry (D.raiseStep_geometry htd.le hR.1) ha
  have hbase : (Fintype.card (Fin m) : ℝ) ≤ p₁ :=
    (weightedTranslationResidueNilmanifold_base_card_le w d hw hwd M hM hgeometry).trans hpp₁
  let Kfast := (Vfast.toSubmodule.baseChange ℝ).map
    (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))
  have hspan : Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM (D.raiseStep htd.le) (v j) i : ℝ))) = Kfast := by
    dsimp only [Kfast]
    rw [hVfast]
    exact detectedTranslationBase_span_eq_real_image w d hw hwd M hM (D.raiseStep htd.le) W v hv
  have hTpos (i : U) : 0 < (lengths i : ℝ) := by exact_mod_cast hlengths i
  have hret : ∀ h, retained h ≤ Kfast := by
    intro h
    dsimp only [Kfast]
    rw [hVfast]
    apply hcontain w d hw hwd M hM (D.raiseStep htd.le) b ω hLayers hd hp₁ hbase hdim hdim
      hb W v hv hh (fractionalCoefficientPolynomial F)
      (fractionalCoefficientPolynomial_mem_weightedSupportLE F (Sum.elim (fun _ : U => 1) w) d hF)
      A hA partner E P S hprod (fun i => (lengths i : ℝ)) hTpos hE hP l hl hlp hS
      (h.val + 1) (Real.exp ((p + C)^C)) (retained h) (hrank h)
    exact Real.exp_le_exp.mpr hb₂
  let X := pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
    (D.raiseStep htd.le) orbit partner b ω hLayers
  have hX : ∀ α, coefficients
      (detectedTranslationBasePolynomial w d hw hwd M hM (D.raiseStep htd.le) b ω hLayers X) α ∈
        ⨆ h, retained h := by
    intro α
    rw [detectedTranslationBasePolynomial_majorOrbitSymbol w d hw hwd M hM (D.raiseStep htd.le)
      b ω hLayers (fractionalCoefficientPolynomial F)
      (fractionalCoefficientPolynomial_mem_weightedSupportLE F (Sum.elim (fun _ : U => 1) w) d hF)
      A hA partner]
    exact hAret α
  have hjoin : (⨆ h, retained h) ≤ Submodule.span ℝ (Set.range (fun j i =>
      (detectedTranslationBaseMap w d hw hwd M hM (D.raiseStep htd.le) (v j) i : ℝ))) := by
    rw [hspan]
    exact iSup_le hret
  obtain ⟨_, _, hgroup⟩ := hsep w d hw hwd M hM (D.raiseStep htd.le) b ω hLayers
    hd hp₁ hbase hdim hdim hb W v hv hh E P S X hprod (fun i => (lengths i : ℝ))
    (fun i => (Real.exp_le_exp.mpr hb₃).trans (hlarge i)) hE hP l hl hlp hS
    (⨆ h, retained h) hX hjoin
  have hexp := Real.exp_le_exp.mpr hb₁
  refine ⟨b, ω, hLayers, fun i j => (hb i j).trans hb₁, ?_⟩
  refine ⟨l, E, P, S, W, v, Vfast, V, q, hl, hlp.trans hexp, hprod, ?_⟩
  refine ⟨?_, hS, ?_⟩
  · exact N.filtration.symbolSlowBound_mono b ω hLayers (fun _ : U => 1)
      (fun i => (lengths i : ℝ)) hTpos hexp E hE
  refine ⟨?_, hVfast, hv, ?_⟩
  · convert hfast using 1
  refine ⟨hW, ?_, ?_, hV, hderiv, ?_⟩
  · exact fun i j => (hh i j).trans hb₁
  · convert hP using 1
  refine ⟨hq, hqp.trans hexp, hgrid, hmass.trans hexp, ?_, hret, ?_⟩
  · intro α
    exact ⟨(hcoeff α).1.trans hexp, (hcoeff α).2.trans hexp⟩
  · intro u
    have hu := hgroup u
    rw [hspan] at hu
    exact hu

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_identity
    (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (M : ℕ) (hM : 0 < M)
      (D : RationalFilteredNilmanifold L t e) (htd : t < d)
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      ∀ (retained : Fin d → Submodule ℝ (Fin m → ℝ)),
      (∀ h, HasLayerSamplingRank (h.val + 1) (fun i => (lengths i : ℝ))
        (Real.exp ((p + C)^C)) (retained h)
        (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i)))) →
      (∀ α, coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i))) α ∈
        ⨆ h, retained h) →
      let N := pi (pairModels
        (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
      let orbit := majorTranslationPolynomialOrbit w d hw hwd (fractionalCoefficientPolynomial F)
        (fractionalCoefficientPolynomial_mem_weightedSupportLE F
          (Sum.elim (fun _ : U => 1) w) d hF) A hA
      let partner := D.raiseStepRealOrbit htd.le R.orbit
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)))
          ℚ (PairAlgebra (weightedSubalgebra w d) L))
        (ω : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → ℕ)
        (hLayers : ∀ j, N.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})),
        (∀ i j, rationalLogHeight (N.basis.repr (b i) j) ≤ (p + C)^C) ∧
      ∃ (l : ℕ) (E P S : N.filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
        (W : LieSubalgebra ℚ N.filtration.AssociatedGraded)
        (v : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → N.filtration.AssociatedGraded)
        (Vfast : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial (Fin m) ℚ) (q : ℕ),
        0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C)^C) ∧
        E * P * S = pairOrbitSymbol (weightedTranslationResidueNilmanifold w d hw hwd M hM)
          (D.raiseStep htd.le) orbit partner b ω hLayers ∧
        N.filtration.SymbolSlowBound b ω hLayers (fun _ => 1)
          (fun i => (lengths i : ℝ)) (Real.exp ((p + C)^C)) E ∧
        N.filtration.SymbolRationalGrid b ω hLayers (fun _ => 1) l S ∧
        (∀ t : U → ℝ,
          eval₂ t ((weightedFiltration w d hwd).realSymbolRepresentative
            (weightedBasis w d hw) (weightedBasisGrade w d)
            (weightedFiltration_layer_eq_span w d hw hwd) (fun _ : U => 1)
            (realificationLieHom (N.filtration.filteredPolynomialSymbolMap
              (weightedFiltration w d hwd) (liePiEval (R := ℚ) true)
              (pairFirstProjection_filtered
                (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
              (fun _ : U => 1)) P.coord)) ∈ realificationLieSubalgebra Vfast) ∧
        Vfast = W.map (weightedTranslationGradedProjection N.filtration w d hw hwd
          (liePiEval (R := ℚ) true) (pairFirstProjection_filtered
            (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))) ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (N.filtration.associatedGradedBasis b ω hLayers) ω W.toSubmodule ∧
        (∀ i j, rationalLogHeight ((N.filtration.associatedGradedBasis b ω hLayers).repr (v i) j) ≤ (p+C)^C) ∧
        P.coord ∈ realificationLieSubalgebra
          (N.filtration.symbolPointwiseSubalgebra b ω hLayers (fun _ : U => 1) W) ∧
        V.IsWeightedHomogeneous w d ∧
        (∀ x ∈ Vfast, ∀ z ∈ Vfast.toSubmodule.map
            (baseLinear.comp (weightedSubalgebra w d).subtype),
          eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) ∧
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C)^C) ∧
        (fun α => V.coeff α) ∈ denominatorGrid q ∧
        realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤ Real.exp ((p + C)^C) ∧
        (∀ α, ((V.coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C)^C) ∧
          ((V.coeff α).den : ℝ) ≤ Real.exp ((p + C)^C)) ∧
        (∀ h, retained h ≤ (Vfast.toSubmodule.baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
        (∀ u : U → ℝ,
          (detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u E).base ∈
            (Vfast.toSubmodule.baseChange ℝ).map
              (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) ∧
          (detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u S).base ∈
            (Vfast.toSubmodule.baseChange ℝ).map
              (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
        ∀ (u : U → ℝ) (z : Fin m → ℝ),
          z ∈ (Vfast.toSubmodule.baseChange ℝ).map
            (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) →
          let Ftop := weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
            (fractionalCoefficientPolynomial F)
          let F₀ := specializeMajorParameters (RingHom.id ℝ) Ftop 0
          let shift := z - fun j => eval u (majorTranslationTopCoordinates w A j)
          let left := detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u E
          let right := detectedTranslationGroupEval w d hw hwd M hM (D.raiseStep htd.le) u S
          eval (Sum.elim u z) Ftop =
            eval shift F₀ + eval (shift + left.base) left.polynomial -
              eval₂ (algebraMap ℚ ℝ) (shift + left.base) V + eval z right.polynomial +
                eval₂ (algebraMap ℚ ℝ) (z - right.base) V := by
  obtain ⟨C, hC, hdata⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_separated_data d hd
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
    retained hrank hAret N orbit partner
  obtain ⟨b, ω, hLayers, hb, l, E, P, S, W, v, Vfast, V, q,
      hl, hlp, hprod, hE, hS, hfast, hVfast, hv, hW, hh, hP, hV,
      hderiv, hq, hqp, hgrid, hmass, hcoeff, hret, hgroup⟩ :=
    hdata w hw hwd M hM D htd Ψ F hF A hA K T hT hLip R p hp hgeometry hbound hR hRcap
      origin lengths hlengths hU hlarge β hβ hcorr retained hrank hAret
  refine ⟨b, ω, hLayers, hb, ?_⟩
  refine ⟨l, E, P, S, W, v, Vfast, V, q, hl, hlp, hprod, hE, hS, ?_⟩
  refine ⟨?_, hVfast, hv, hW, hh, ?_⟩
  · convert hfast using 1
  refine ⟨?_, hV, hderiv, hq, hqp, hgrid, hmass, hcoeff, hret, hgroup, ?_⟩
  · convert hP using 1
  intro u z hz
  have hid := detectedTranslationGroupEval_major_identity w d hw hwd M hM (D.raiseStep htd.le)
    b ω hLayers hd (fractionalCoefficientPolynomial F)
    (fractionalCoefficientPolynomial_mem_weightedSupportLE F (Sum.elim (fun _ : U => 1) w) d hF)
    A hA partner E P S hprod W hP V
  dsimp only at hid
  rw [← hVfast] at hid
  exact hid hderiv (fun x => (hgroup x).2) u z hz

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DetectedTranslationLogCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def realSymbolCoordinate (x : F.RealPolynomialSymbol w) (i : ι) :
    MvPolynomial σ ℝ :=
  coordinate ((b.baseChange ℝ).coord i).toAddMonoidHom
    (F.realSymbolRepresentative b ω hlayers w x)

@[simp] theorem coeff_realSymbolCoordinate (x : F.RealPolynomialSymbol w)
    (α : σ →₀ ℕ) (i : ι) :
    (F.realSymbolCoordinate b ω hlayers w x i).coeff α =
      (b.baseChange ℝ).repr
        (coefficients (F.realSymbolRepresentative b ω hlayers w x) α) i := by
  simp only [realSymbolCoordinate, coeff_coordinate, LinearMap.toAddMonoidHom_coe,
    Basis.coord_apply]

theorem realSymbolCoordinate_coeff_of_ne (x : F.RealPolynomialSymbol w)
    (α : σ →₀ ℕ) (i : ι) (h : Finsupp.weight w α ≠ ω i) :
    (F.realSymbolCoordinate b ω hlayers w x i).coeff α = 0 := by
  rw [F.coeff_realSymbolCoordinate]
  exact F.realSymbolRepresentative_coefficient_of_ne b ω hlayers w x α i h

@[simp] theorem realSymbolCoordinate_coeff_symbol (x : F.RealPolynomialSymbol w)
    (z : SymbolBasisIndex w ω) :
    (F.realSymbolCoordinate b ω hlayers w x z.val.2).coeff z.val.1 =
      ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x z := by
  rw [F.coeff_realSymbolCoordinate]
  exact F.realSymbolRepresentative_coefficient b ω hlayers w x z

theorem realSymbolCoordinate_isWeightedHomogeneous (x : F.RealPolynomialSymbol w)
    (i : ι) :
    (F.realSymbolCoordinate b ω hlayers w x i).IsWeightedHomogeneous w (ω i) := by
  intro α hα
  by_contra h
  exact hα (F.realSymbolCoordinate_coeff_of_ne b ω hlayers w x α i h)

@[simp] theorem realSymbolCoordinate_coeff_zero (x : F.RealPolynomialSymbol w) (i : ι) :
    (F.realSymbolCoordinate b ω hlayers w x i).coeff 0 = 0 := by
  rw [F.coeff_realSymbolCoordinate, F.realSymbolRepresentative_constant b ω hlayers w x,
    map_zero, Finsupp.zero_apply]

@[simp] theorem realSymbolCoordinate_constantCoeff (x : F.RealPolynomialSymbol w) (i : ι) :
    MvPolynomial.constantCoeff (F.realSymbolCoordinate b ω hlayers w x i) = 0 := by
  exact F.realSymbolCoordinate_coeff_zero b ω hlayers w x i

theorem realSymbolCoordinate_slow_coefficients (T : σ → ℝ)
    (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hlayers w T M g)
    (α : σ →₀ ℕ) (i : ι) :
    |(F.realSymbolCoordinate b ω hlayers w g.coord i).coeff α| ≤
      M / monomialScale T α := by
  rw [F.coeff_realSymbolCoordinate]
  exact F.realSymbolRepresentative_slow_coefficients b ω hlayers w T hT hM g hg α i

theorem realSymbolCoordinate_rational_coefficients (l : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hlayers w l g) :
    (fun z : (σ →₀ ℕ) × ι =>
      (F.realSymbolCoordinate b ω hlayers w g.coord z.2).coeff z.1)
        ∈ realDenominatorGrid l := by
  simpa only [F.coeff_realSymbolCoordinate] using
    F.realSymbolRepresentative_rational_coefficients b ω hlayers w l g hg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.PolynomialTranslationLie

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators TensorProduct

variable {U B κ : Type*} [Fintype B] [Fintype κ]

noncomputable def nativeTranslationLogCoordinate (w : B → ℕ) (d : ℕ)
    (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d)) (k : κ) :
    MvPolynomial U ℝ :=
  VectorPolynomial.coordinate ((b.baseChange ℝ).coord k).toAddMonoidHom p

omit [Fintype κ] in
@[simp] theorem nativeTranslationLogCoordinate_coeff (w : B → ℕ) (d : ℕ)
    (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d))
    (k : κ) (α : U →₀ ℕ) :
    (nativeTranslationLogCoordinate w d b p k).coeff α =
      (b.baseChange ℝ).repr (VectorPolynomial.coefficients p α) k :=
  VectorPolynomial.coeff_coordinate _ _ _

theorem nativeTranslationLogCoordinate_eval (w : B → ℕ) (d : ℕ)
    (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d)) (u : U → ℝ) :
    VectorPolynomial.eval₂ u p =
      ∑ k, (eval u (nativeTranslationLogCoordinate w d b p k)) ⊗ₜ[ℚ] b k := by
  calc
    VectorPolynomial.eval₂ u p =
        ∑ k, (b.baseChange ℝ).repr (VectorPolynomial.eval₂ u p) k •
          (b.baseChange ℝ) k := ((b.baseChange ℝ).sum_repr _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      change ((b.baseChange ℝ).coord k) (VectorPolynomial.eval₂ u p) •
        (b.baseChange ℝ) k = _
      rw [VectorPolynomial.coordinate_eval₂, Basis.baseChange_apply]
      simp only [nativeTranslationLogCoordinate, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

noncomputable def nativeTranslationGroupPolynomial (w : B → ℕ) (d : ℕ)
    (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d)) :
    PolynomialTranslationGroupOver (MvPolynomial U ℝ) B :=
  translationLogGroupPolynomial w d b (nativeTranslationLogCoordinate w d b p)

theorem nativeTranslationGroupPolynomial_specialize (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d)) (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u) (nativeTranslationGroupPolynomial w d b p) =
      bchRealTranslationHom w d hwd ⟨VectorPolynomial.eval₂ u p⟩ := by
  rw [nativeTranslationGroupPolynomial, translationLogGroupPolynomial_specialize,
    ← nativeTranslationLogCoordinate_eval]

theorem nativeTranslationGroupPolynomial_orbit (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (v : U → ℕ) (g : (weightedFiltration w d hwd).realification.PolynomialOrbit v)
    (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u) (nativeTranslationGroupPolynomial w d b g.log) =
      bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval v u g) :=
  nativeTranslationGroupPolynomial_specialize w d hwd b g.log u

theorem nativeTranslationGroupPolynomial_native (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (v : U → ℕ)
    (g : ((weightedFiltration w d hwd).realification.adaptedPolynomialFiltration v).Group)
    (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u)
        (nativeTranslationGroupPolynomial w d b g.coord.val) =
      bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).adaptedPolynomialRealValueHom v u g) :=
  nativeTranslationGroupPolynomial_specialize w d hwd b g.coord.val u

omit [Fintype κ] in

theorem nativeTranslationLogCoordinate_degree (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (ω : κ → ℕ)
    (hb : ∀ j, (weightedFiltration w d hwd).layer j =
      Submodule.span ℚ (b '' {k | j ≤ ω k}))
    (v : U → ℕ)
    (g : ((weightedFiltration w d hwd).realification.adaptedPolynomialFiltration v).Group)
    (k : κ) :
    nativeTranslationLogCoordinate w d b g.coord.val k ∈ weightedSupportLE v (ω k) :=
  (weightedFiltration w d hwd).real_adapted_coordinate_degree b ω hb
    ((weightedFiltration w d hwd).realification.adaptedBCHToOrbit v g) k

omit [Fintype κ] in

theorem nativeTranslationLogCoordinate_constant (w : B → ℕ) (d : ℕ)
    (b : Basis κ ℚ (weightedSubalgebra w d))
    (p : VectorPolynomial U ℚ (ℝ ⊗[ℚ] weightedSubalgebra w d))
    (hp : VectorPolynomial.coefficients p 0 = 0) (k : κ) :
    (nativeTranslationLogCoordinate w d b p k).coeff 0 = 0 := by
  rw [nativeTranslationLogCoordinate_coeff, hp, map_zero, Finsupp.zero_apply]

theorem nativeTranslationGroupPolynomial_realified (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (v : U → ℕ) (g : (weightedFiltration w d hwd).RealAdaptedPolynomialGroup v)
    (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u)
        (nativeTranslationGroupPolynomial w d b
          ((weightedFiltration w d hwd).realAdaptedPolynomialMap v g.coord)) =
      bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).adaptedPolynomialRealValueHom v u
          ((weightedFiltration w d hwd).realAdaptedPolynomialGroupHom v g)) :=
  nativeTranslationGroupPolynomial_native w d hwd b v
    ((weightedFiltration w d hwd).realAdaptedPolynomialGroupHom v g) u

omit [Fintype κ] in
@[simp] theorem nativeTranslationLogCoordinate_symbol (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (ω : κ → ℕ)
    (hb : ∀ j, (weightedFiltration w d hwd).layer j =
      Submodule.span ℚ (b '' {k | j ≤ ω k}))
    (v : U → ℕ) (g : (weightedFiltration w d hwd).RealPolynomialSymbolGroup v)
    (k : κ) :
    nativeTranslationLogCoordinate w d b
        ((weightedFiltration w d hwd).realPolynomialSymbolLift b ω hb v g).coord.val k =
      (weightedFiltration w d hwd).realSymbolCoordinate b ω hb v g.coord k := rfl

theorem nativeTranslationGroupPolynomial_symbol (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (ω : κ → ℕ)
    (hb : ∀ j, (weightedFiltration w d hwd).layer j =
      Submodule.span ℚ (b '' {k | j ≤ ω k}))
    (v : U → ℕ) (g : (weightedFiltration w d hwd).RealPolynomialSymbolGroup v)
    (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u)
        (nativeTranslationGroupPolynomial w d b
          ((weightedFiltration w d hwd).realSymbolRepresentative b ω hb v g.coord)) =
      bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).adaptedPolynomialRealValueHom v u
          ((weightedFiltration w d hwd).realPolynomialSymbolLift b ω hb v g)) :=
  nativeTranslationGroupPolynomial_native w d hwd b v
    ((weightedFiltration w d hwd).realPolynomialSymbolLift b ω hb v g) u

omit [Fintype B] in
private theorem translationPolynomial_ext_eval
    (g h : PolynomialTranslationGroupOver (MvPolynomial U ℝ) B)
    (hgh : ∀ u : U → ℝ,
      PolynomialTranslationGroupOver.map (eval u) g =
        PolynomialTranslationGroupOver.map (eval u) h) : g = h := by
  apply PolynomialTranslationGroupOver.ext
  · funext i
    apply MvPolynomial.funext
    intro u
    exact congrArg (fun a => a.base i) (hgh u)
  · apply MvPolynomial.ext
    intro α
    apply MvPolynomial.funext
    intro u
    have he := congrArg (fun element => element.polynomial.coeff α) (hgh u)
    simpa only [PolynomialTranslationGroupOver.map_polynomial, coeff_map] using he

theorem nativeTranslationGroupPolynomial_mul (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (v : U → ℕ)
    (g h : ((weightedFiltration w d hwd).realification.adaptedPolynomialFiltration v).Group) :
    nativeTranslationGroupPolynomial w d b (g * h).coord.val =
      nativeTranslationGroupPolynomial w d b g.coord.val *
        nativeTranslationGroupPolynomial w d b h.coord.val := by
  apply translationPolynomial_ext_eval
  intro u
  rw [map_mul, nativeTranslationGroupPolynomial_native,
    nativeTranslationGroupPolynomial_native, nativeTranslationGroupPolynomial_native,
    map_mul, map_mul]

theorem nativeTranslationGroupPolynomial_factorization (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (b : Basis κ ℚ (weightedSubalgebra w d))
    (v : U → ℕ)
    (e p r g : ((weightedFiltration w d hwd).realification.adaptedPolynomialFiltration v).Group)
    (hprod : e * p * r = g) :
    nativeTranslationGroupPolynomial w d b e.coord.val *
        nativeTranslationGroupPolynomial w d b p.coord.val *
          nativeTranslationGroupPolynomial w d b r.coord.val =
      nativeTranslationGroupPolynomial w d b g.coord.val := by
  rw [← nativeTranslationGroupPolynomial_mul w d hwd b v,
    ← nativeTranslationGroupPolynomial_mul w d hwd b v, hprod]

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct BigOperators

theorem realifyFunctional_basis_coord {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (i : ι) :
    realifyFunctional (b.coord i) = (b.baseChange ℝ).coord i := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [realifyFunctional_tmul]
    change a * (b.repr x i : ℝ) = (b.baseChange ℝ).repr (a ⊗ₜ[ℚ] x) i
    rw [Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace NilpotentLieFiltration

theorem scalarSymbolPolynomial_eq_sum_realSymbolCoordinates
    {σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (θ : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (g : F.RealPolynomialSymbolGroup w) :
    F.scalarSymbolPolynomial b ω hF w θ g =
      ∑ i, MvPolynomial.C (θ (F.associatedGradedBasis b ω hF i) : ℝ) *
        F.realSymbolCoordinate b ω hF w g.coord i := by
  classical
  ext α
  rw [F.coeff_scalarSymbolPolynomial,
    realifyFunctional_eq_sum_basis (F.associatedGradedBasis b ω hF)]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, F.coeff_realSymbolCoordinate]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Finsupp.weight w α = ω i
  · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w g.coord ⟨(α, i), h⟩,
      F.realSymbolRepresentative_coefficient b ω hF w g.coord ⟨(α, i), h⟩,
      mul_comm]
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord α i h,
      F.realSymbolRepresentative_coefficient_of_ne b ω hF w g.coord α i h,
      zero_mul, mul_zero]

theorem scalarSymbolPolynomial_joint_grid
    {σ ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (θ : κ → F.AssociatedGraded →ₗ[ℚ] ℚ) (m : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w m g) :
    (fun z : (σ →₀ ℕ) × κ =>
      (F.scalarSymbolPolynomial b ω hF w (θ z.2) g).coeff z.1) ∈
        realDenominatorGrid (matrixDenominator (fun k i => θ k (F.associatedGradedBasis b ω hF i)) * m) := by
  classical
  let ℓ : F.AssociatedGraded →ₗ[ℚ] (κ → ℚ) := LinearMap.pi θ
  have hval (α : σ →₀ ℕ) :
      realifyCoordinateMap ℓ
        (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) =
        fun k => (F.scalarSymbolPolynomial b ω hF w (θ k) g).coeff α := by
    funext k
    rw [F.coeff_scalarSymbolPolynomial]
    rfl
  have hgrid (α : σ →₀ ℕ) :
      (fun k => (F.scalarSymbolPolynomial b ω hF w (θ k) g).coeff α) ∈
        realDenominatorGrid (matrixDenominator (fun k i => θ k (F.associatedGradedBasis b ω hF i)) * m) := by
    have h := realifyCoordinateMap_grid (F.associatedGradedBasis b ω hF) ℓ m _
      (F.realGradedSymbolPolynomial_rational_coordinates b ω hF w m g hg α)
    rw [hval] at h
    exact h
  choose a ha using hgrid
  refine ⟨fun z => a z.1 z.2, ?_⟩
  funext z
  exact congrFun (ha z.1) z.2

end NilpotentLieFiltration

namespace PolynomialTranslationLie

open RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationLogCoordinatePolynomial
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) : MvPolynomial U ℝ :=
  coordinate (((weightedBasis w d hw).baseChange ℝ).coord k).toAddMonoidHom
    (detectedTranslationSymbolLift w d hw hwd M hM D E).log

theorem detectedTranslationLogCoordinate_eq_canonical
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k =
      (weightedFiltration w d hwd).realSymbolCoordinate (weightedBasis w d hw)
        (weightedBasisGrade w d) (weightedFiltration_layer_eq_span w d hw hwd)
        (fun _ : U => 1) (detectedTranslationSymbolProjection w d hw hwd M hM D E).coord k := by
  simp only [detectedTranslationLogCoordinatePolynomial, detectedTranslationSymbolLift_log,
    NilpotentLieFiltration.realSymbolCoordinate, detectedTranslationSymbolProjection_coord]

theorem detectedTranslationLogCoordinate_homogeneous
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k).IsWeightedHomogeneous
      (fun _ : U => 1) (weightedBasisGrade w d k) := by
  rw [detectedTranslationLogCoordinate_eq_canonical]
  exact (weightedFiltration w d hwd).realSymbolCoordinate_isWeightedHomogeneous
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) _ _ k

@[simp] theorem detectedTranslationLogCoordinate_constant
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k).coeff 0 = 0 := by
  rw [detectedTranslationLogCoordinate_eq_canonical]
  exact (weightedFiltration w d hwd).realSymbolCoordinate_coeff_zero
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) _ _ k

noncomputable def detectedTranslationLogFunctional (k : WeightedBasisIndex w d) :
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded →ₗ[ℚ] ℚ :=
  ((weightedBasis w d hw).coord k).comp
    (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
      w d hw hwd (liePiEval (R := ℚ) true)
      (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).toLinearMap

variable (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationLogCoordinate_eq_scalar
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k =
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
        b ω hN (fun _ : U => 1) (detectedTranslationLogFunctional w d hw hwd M hM D k) E := by
  rw [detectedTranslationLogCoordinatePolynomial, detectedTranslationSymbolLift_log]
  have h := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.homogeneousProjected_scalar_coordinate
    (weightedFiltration w d hwd) b ω hN
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    (fun _ : U => 1) ((weightedBasis w d hw).coord k) E.coord
  rw [realifyFunctional_basis_coord] at h
  change (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
    b ω hN (fun _ : U => 1) (detectedTranslationLogFunctional w d hw hwd M hM D k) E = _ at h
  convert h.symm using 1

noncomputable def detectedTranslationLogProjectionMatrix : Matrix (WeightedBasisIndex w d) ι ℚ :=
  fun k i => if ω i = weightedBasisGrade w d k then (weightedBasis w d hw).repr (b i true) k else 0

theorem detectedTranslationLogFunctional_basis (k : WeightedBasisIndex w d) (i : ι) :
    detectedTranslationLogFunctional w d hw hwd M hM D k
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.associatedGradedBasis b ω hN i) =
      detectedTranslationLogProjectionMatrix w d hw b ω k i := by
  exact (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.homogeneousGradedProjection_basis_repr
    (weightedFiltration w d hwd) (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd) (weightedBasis_homogeneous_brackets w d hw)
    (liePiEval (R := ℚ) true)
    (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)
    b ω hN i k

theorem detectedTranslationLogCoordinate_eq_sum [Fintype ι]
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k =
      ∑ i, MvPolynomial.C (detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ) *
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.realSymbolCoordinate
          b ω hN (fun _ : U => 1) E.coord i := by
  rw [detectedTranslationLogCoordinate_eq_scalar w d hw hwd M hM D b ω hN]
  rw [NilpotentLieFiltration.scalarSymbolPolynomial_eq_sum_realSymbolCoordinates]
  simp only [detectedTranslationLogFunctional_basis w d hw hwd M hM D b ω hN]

theorem detectedTranslationLogCoordinate_slow_coefficients [Fintype ι]
    (T : U → ℝ) (hT : ∀ i, 0 < T i) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (k : WeightedBasisIndex w d)
    (hproj : ∀ i, |(detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ)| ≤ H)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T A E) (α : U →₀ ℕ) :
    |(detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k).coeff α| ≤
      (Fintype.card ι : ℝ) * H * A / monomialScale T α := by
  rw [detectedTranslationLogCoordinate_eq_scalar w d hw hwd M hM D b ω hN]
  apply NilpotentLieFiltration.scalarSymbolPolynomial_slow_coefficients
    _ b ω hN _ _ T hT hA hH _ E hE α
  intro i
  simpa only [detectedTranslationLogFunctional_basis w d hw hwd M hM D b ω hN] using hproj i

theorem detectedTranslationLogCoordinate_joint_grid [Fintype ι]
    (m : ℕ)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m E) :
    (fun z : (U →₀ ℕ) × WeightedBasisIndex w d =>
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E z.2).coeff z.1)
        ∈ realDenominatorGrid (matrixDenominator (detectedTranslationLogProjectionMatrix w d hw b ω) * m) := by
  have h := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial_joint_grid
    b ω hN (fun _ : U => 1) (detectedTranslationLogFunctional w d hw hwd M hM D) m E hE
  simpa only [detectedTranslationLogFunctional_basis w d hw hwd M hM D b ω hN,
    ← detectedTranslationLogCoordinate_eq_scalar w d hw hwd M hM D b ω hN] using h

theorem detectedTranslationLogCoordinate_rational_coefficients [Fintype ι]
    (m : ℕ)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m E) (k : WeightedBasisIndex w d) :
    realPolynomialCoefficientGrid
      (matrixDenominator (fun (_ : Unit) i => detectedTranslationLogProjectionMatrix w d hw b ω k i) * m)
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) := by
  rw [detectedTranslationLogCoordinate_eq_scalar w d hw hwd M hM D b ω hN]
  have h := (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial_rational_coefficients
    b ω hN (fun _ : U => 1) (detectedTranslationLogFunctional w d hw hwd M hM D k) m E hE
  simpa only [detectedTranslationLogFunctional_basis w d hw hwd M hM D b ω hN] using h

theorem detectedTranslationLogCoordinate_exists_coefficient_grid [Fintype ι]
    (k : WeightedBasisIndex w d) {H : ℕ}
    (hproj : ∀ i, RationalHeightLE (detectedTranslationLogProjectionMatrix w d hw b ω k i) H)
    (m : ℕ) (hm : 0 < m)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m E) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ Fintype.card ι * m ∧
      realPolynomialCoefficientGrid q (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) := by
  rw [detectedTranslationLogCoordinate_eq_scalar w d hw hwd M hM D b ω hN]
  apply NilpotentLieFiltration.scalarSymbolPolynomial_exists_coefficient_grid
    _ b ω hN _ _ _ m hm E hE
  intro i
  simpa only [detectedTranslationLogFunctional_basis w d hw hwd M hM D b ω hN] using hproj i

theorem detectedTranslationLogCoordinate_common_coefficient_grid [Fintype ι]
    (m : ℕ)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m E) (k : WeightedBasisIndex w d) :
    realPolynomialCoefficientGrid
      (matrixDenominator (detectedTranslationLogProjectionMatrix w d hw b ω) * m)
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) := by
  obtain ⟨a, ha⟩ := detectedTranslationLogCoordinate_joint_grid w d hw hwd M hM D b ω hN m E hE
  refine ⟨fun α => a (α, k), ?_⟩
  funext α
  exact congrFun ha (α, k)

theorem exists_detectedTranslationLogCoordinate_common_grid [Fintype ι]
    {H : ℕ}
    (hproj : ∀ k i, RationalHeightLE (detectedTranslationLogProjectionMatrix w d hw b ω k i) H)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ H ^ (Fintype.card (WeightedBasisIndex w d) * Fintype.card ι) * m ∧
      ∀ E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1),
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
          b ω hN (fun _ : U => 1) m E →
        ∀ k, realPolynomialCoefficientGrid q
          (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) := by
  refine ⟨matrixDenominator (detectedTranslationLogProjectionMatrix w d hw b ω) * m,
    Nat.mul_pos (matrixDenominator_pos _) hm,
    Nat.mul_le_mul_right m (matrixDenominator_le _ hproj), ?_⟩
  intro E hE k
  exact detectedTranslationLogCoordinate_common_coefficient_grid w d hw hwd M hM D b ω hN m E hE k

omit [Fintype (WeightedBasisIndex w d)] in
theorem detectedTranslationLogProjectionMatrix_height {H : ℕ} (hH : 1 ≤ H)
    (hproj : ∀ k i, RationalHeightLE ((weightedBasis w d hw).repr (b i true) k) H)
    (k : WeightedBasisIndex w d) (i : ι) :
    RationalHeightLE (detectedTranslationLogProjectionMatrix w d hw b ω k i) H := by
  classical
  unfold detectedTranslationLogProjectionMatrix
  split_ifs
  · exact hproj k i
  · exact rationalHeightLE_zero hH

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DetectedTranslationNormalizedLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scaleMvPolynomialAxes_mass_le_of_totalDegree {U : Type*} [Fintype U]
    (T : U → ℝ) (hT : ∀ i, 0 < T i) (P : MvPolynomial U ℝ)
    {d : ℕ} (hd : P.totalDegree ≤ d) {A : ℝ} (hA : 0 ≤ A)
    (hcoeff : ∀ α, |P.coeff α| ≤ A / monomialScale T α) :
    realPolynomialMass (scaleMvPolynomialAxes T P) ≤
      ((Fintype.card U : ℝ) + 1) ^ d * A := by
  apply (scaleMvPolynomialAxes_mass_le T hT P hcoeff).trans
  apply mul_le_mul_of_nonneg_right _ hA
  exact_mod_cast mvPolynomial_support_card_le_totalDegree P hd

namespace PolynomialTranslationLie

open Module VectorPolynomial RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

theorem detectedTranslationLogCoordinate_totalDegree
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (k : WeightedBasisIndex w d) :
    (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k).totalDegree ≤ d :=
  (degreeLE_one_iff_basis_totalDegree ((weightedBasis w d hw).baseChange ℝ) d
    (detectedTranslationSymbolLift w d hw hwd M hM D E).log).mp
      (detectedTranslationSymbolLift w d hw hwd M hM D E).degreeLE k

theorem detectedTranslationLogCoordinate_normalized_mass [Fintype U] [Fintype ι]
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (T : U → ℝ) (hT : ∀ i, 0 < T i) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (k : WeightedBasisIndex w d)
    (hproj : ∀ i, |(detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ)| ≤ H)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T A E) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k)) ≤
        ((Fintype.card U : ℝ) + 1) ^ d * ((Fintype.card ι : ℝ) * H * A) := by
  apply scaleMvPolynomialAxes_mass_le_of_totalDegree T hT _
    (detectedTranslationLogCoordinate_totalDegree w d hw hwd M hM D E k)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) hA)
  exact detectedTranslationLogCoordinate_slow_coefficients w d hw hwd M hM D b ω hN
    T hT hA hH k hproj E hE

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DetectedTranslationLogProjectionHeight
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)

theorem detectedTranslationLogProjectionMatrix_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (k : WeightedBasisIndex w d) (i : ι) :
    rationalLogHeight (detectedTranslationLogProjectionMatrix w d hw b ω k i) ≤ p := by
  unfold detectedTranslationLogProjectionMatrix
  split_ifs
  · exact pairResidueTranslationProjection_coordinate_logHeight w d hw hwd M hM D
      (b i) (hb i) k
  · simpa [rationalLogHeight] using hp

theorem detectedTranslationLogProjectionMatrix_height_of_basis {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (k : WeightedBasisIndex w d) (i : ι) :
    RationalHeightLE (detectedTranslationLogProjectionMatrix w d hw b ω k i) ⌈Real.exp p⌉₊ :=
  rationalHeightLE_ceil_exp
    (detectedTranslationLogProjectionMatrix_logHeight w d hw hwd M hM D b ω hp hb k i)

variable (hN : ∀ j,
    (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
      Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem exists_detectedTranslationLogCoordinate_grid_of_basis_height [Fintype ι]
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ ⌈Real.exp p⌉₊ ^ (Fintype.card (WeightedBasisIndex w d) * Fintype.card ι) * m ∧
      ∀ E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1),
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
          b ω hN (fun _ : U => 1) m E →
        ∀ k, realPolynomialCoefficientGrid q
          (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) :=
  exists_detectedTranslationLogCoordinate_common_grid w d hw hwd M hM D b ω hN
    (detectedTranslationLogProjectionMatrix_height_of_basis w d hw hwd M hM D b ω hp hb) m hm

theorem detectedTranslationLogCoordinate_normalized_mass_of_basis_height [Fintype U] [Fintype ι]
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (T : U → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T A E) (k : WeightedBasisIndex w d) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k)) ≤
        ((Fintype.card U : ℝ) + 1) ^ d *
          ((Fintype.card ι : ℝ) * (⌈Real.exp p⌉₊ : ℝ) * A) :=
  detectedTranslationLogCoordinate_normalized_mass w d hw hwd M hM D b ω hN
    T hT hA (Nat.cast_nonneg _) k
    (fun i => (detectedTranslationLogProjectionMatrix_height_of_basis
      w d hw hwd M hM D b ω hp hb k i).abs_real_le) E hE

theorem exists_detectedTranslationLogCoordinate_exp_grid_of_basis_height [Fintype ι]
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp p) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∀ E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1),
        (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
          b ω hN (fun _ : U => 1) m E →
        ∀ k, realPolynomialCoefficientGrid q
          (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k) := by
  obtain ⟨q, hq, hbound, hgrid⟩ :=
    exists_detectedTranslationLogCoordinate_grid_of_basis_height
      w d hw hwd M hM D b ω hN hp hb m hm
  refine ⟨q, hq, ?_, hgrid⟩
  apply detectedTranslationCoordinate_denominator_le_exp
    (Fintype.card (WeightedBasisIndex w d)) (Fintype.card ι) m q hp _ hι hmp hbound
  exact (Nat.cast_le.mpr (weightedBasisIndex_card_le_pair_basis w d hw b)).trans hι

theorem detectedTranslationLogCoordinate_normalized_mass_exp_of_basis_height
    [Fintype U] [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (T : U → ℝ) (hT : ∀ i, 0 < T i)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T (Real.exp p) E) (k : WeightedBasisIndex w d) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k)) ≤
        ((Fintype.card U : ℝ) + 1) ^ d * Real.exp ((p + 3) ^ 3) := by
  apply (detectedTranslationLogCoordinate_normalized_mass_of_basis_height
    w d hw hwd M hM D b ω hN hp hb T hT (Real.exp_nonneg p) E hE k).trans
  exact mul_le_mul_of_nonneg_left
    (detectedTranslationCoordinate_slow_factor_le_exp (Fintype.card ι) hp hι) (by positivity)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DetectedTranslationPhaseDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem weightedSupportDrop_pderiv {w : σ → ℕ} {n r : ℕ}
    {P : MvPolynomial σ R} (hP : P ∈ weightedSupportDrop w n r) (i : σ) :
    pderiv i P ∈ weightedSupportDrop w n (r + w i) := by
  classical
  intro a ha
  have ha' : a + Finsupp.single i 1 ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    have hn : (pderiv i P).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    rw [coeff_pderiv, hz, zero_mul] at hn
    exact hn rfl
  have hh := hP ha'
  change Finsupp.weight w (a + Finsupp.single i 1) + r ≤ n at hh
  rw [map_add, Finsupp.weight_single, one_smul] at hh
  change Finsupp.weight w a + (r + w i) ≤ n
  omega

variable {U B : Type*} [Fintype B]

theorem translationDirectionalDerivative_mem_weightedSupportDrop
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d r : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportDrop (Sum.elim v w) d r) :
    translationDirectionalDerivative b P ∈ weightedSupportDrop (Sum.elim v w) d r := by
  rw [translationDirectionalDerivative_apply]
  apply (weightedSupportDrop (Sum.elim v w) d r).sum_mem
  intro i _
  have hb' : rename Sum.inl (b i) ∈ weightedSupportLE (Sum.elim v w) (w i) := by
    rw [← weightedSupportDrop_zero] at ⊢
    exact weightedSupportDrop_rename Sum.inl (fun _ => rfl)
      (by rw [weightedSupportDrop_zero]; exact hb i)
  have hder := weightedSupportDrop_pderiv hP (Sum.inr i)
  have hmul := weightedSupportLE_mul_drop hb' hder
  intro a ha
  have hh := hmul ha
  change Finsupp.weight (Sum.elim v w) a + (r + w i) ≤ w i + d at hh
  change Finsupp.weight (Sum.elim v w) a + r ≤ d
  omega

theorem translationDirectionalDerivative_pow_mem_weightedSupportDrop
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d r : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportDrop (Sum.elim v w) d r) (k : ℕ) :
    (translationDirectionalDerivative b ^ k) P ∈
      weightedSupportDrop (Sum.elim v w) d r := by
  induction k with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact translationDirectionalDerivative_mem_weightedSupportDrop v w b hb ih

theorem translationDirectionalSeries_mem_weightedSupportDrop
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d r : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportDrop (Sum.elim v w) d r) (N : ℕ) :
    translationDirectionalSeries N b P ∈ weightedSupportDrop (Sum.elim v w) d r := by
  unfold translationDirectionalSeries
  apply (weightedSupportDrop (Sum.elim v w) d r).sum_mem
  intro k _
  exact (weightedSupportDrop (Sum.elim v w) d r).smul_mem _
    (translationDirectionalDerivative_pow_mem_weightedSupportDrop v w b hb hP k)

theorem translationDirectionalDerivative_mem_weightedSupportLE
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim v w) d) :
    translationDirectionalDerivative b P ∈ weightedSupportLE (Sum.elim v w) d := by
  rw [← weightedSupportDrop_zero] at hP ⊢
  exact translationDirectionalDerivative_mem_weightedSupportDrop v w b hb hP

theorem translationDirectionalSeries_mem_weightedSupportLE
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim v w) d) (N : ℕ) :
    translationDirectionalSeries N b P ∈ weightedSupportLE (Sum.elim v w) d := by
  rw [← weightedSupportDrop_zero] at hP ⊢
  exact translationDirectionalSeries_mem_weightedSupportDrop v w b hb hP N

theorem translationDirectionalSeries_mem_weightedSupportLT
    (v : U → ℕ) (w : B → ℕ) (b : B → MvPolynomial U ℝ)
    (hb : ∀ i, b i ∈ weightedSupportLE v (w i))
    {d : ℕ} {P : MvPolynomial (U ⊕ B) ℝ}
    (hP : P ∈ weightedSupportLT (Sum.elim v w) d) (N : ℕ) :
    translationDirectionalSeries N b P ∈ weightedSupportLT (Sum.elim v w) d := by
  rw [← weightedSupportDrop_one] at hP ⊢
  exact translationDirectionalSeries_mem_weightedSupportDrop v w b hb hP N

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)

theorem weightedBasis_base_abs_le_one (a : WeightedBasisIndex w d) (i : σ) :
    |((weightedBasis w d hw a).val.base i : ℝ)| ≤ 1 := by
  classical
  cases a with
  | inl j =>
    rw [weightedBasis_inl_base]
    by_cases h : i = j <;> simp [h]
  | inr a => simp

theorem weightedBasis_polynomial_mass_le_one (a : WeightedBasisIndex w d) :
    realPolynomialMass
      (MvPolynomial.map (Rat.castHom ℝ) (weightedBasis w d hw a).val.polynomial) ≤ 1 := by
  cases a with
  | inl i => simp [realPolynomialMass_zero]
  | inr a => simp [realPolynomialMass_monomial]

theorem weightedBasis_base_integer (a : WeightedBasisIndex w d) (i : σ) :
    ∃ z : ℤ, (z : ℚ) = (weightedBasis w d hw a).val.base i := by
  classical
  cases a with
  | inl j =>
    rw [weightedBasis_inl_base]
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  | inr a => exact ⟨0, by simp⟩

theorem weightedBasis_base_real_grid (a : WeightedBasisIndex w d) :
    (fun i => ((weightedBasis w d hw a).val.base i : ℝ)) ∈ realDenominatorGrid 1 := by
  choose z hz using weightedBasis_base_integer w d hw a
  refine ⟨z, funext (fun i => ?_)⟩
  change (z i : ℝ) = ((1 : ℕ) : ℝ) * ((weightedBasis w d hw a).val.base i : ℝ)
  rw [Nat.cast_one, one_mul]
  exact_mod_cast hz i

theorem weightedBasis_polynomial_real_grid (a : WeightedBasisIndex w d) :
    realPolynomialCoefficientGrid 1
      (MvPolynomial.map (Rat.castHom ℝ) (weightedBasis w d hw a).val.polynomial) := by
  apply (realPolynomialCoefficientGrid_iff 1 _).mpr
  simp only [Nat.cast_one, map_one, one_mul]
  cases a with
  | inl i =>
    simp only [weightedBasis_inl_polynomial, map_zero]
    exact (integralRealPolynomialSubring σ).zero_mem
  | inr a =>
    simp only [weightedBasis_inr_polynomial, map_monomial, map_one]
    exact ⟨monomial a.val (1 : ℤ), by simp⟩

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationGroupPolynomial
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    PolynomialTranslationGroupOver (MvPolynomial U ℝ) B :=
  nativeTranslationGroupPolynomial w d (weightedBasis w d hw)
    (detectedTranslationSymbolLift w d hw hwd M hM D E).log

noncomputable def detectedTranslationBaseCoordinatePolynomial
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (i : B) : MvPolynomial U ℝ :=
  (detectedTranslationGroupPolynomial w d hw hwd M hM D E).base i

noncomputable def detectedTranslationPhasePolynomial
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    MvPolynomial (U ⊕ B) ℝ :=
  packTranslationPolynomial
    (detectedTranslationGroupPolynomial w d hw hwd M hM D E).polynomial

theorem detectedTranslationGroupPolynomial_eq_logGroup
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    detectedTranslationGroupPolynomial w d hw hwd M hM D E =
      translationLogGroupPolynomial w d (weightedBasis w d hw)
        (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E) := rfl

theorem detectedTranslationPhasePolynomial_eq_logMixed
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    detectedTranslationPhasePolynomial w d hw hwd M hM D E =
      translationLogMixedGroupPolynomial w d (weightedBasis w d hw)
        (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E) := rfl

theorem detectedTranslationGroupPolynomial_specialize
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (eval u)
        (detectedTranslationGroupPolynomial w d hw hwd M hM D E) =
      detectedTranslationGroupEval w d hw hwd M hM D u E :=
  nativeTranslationGroupPolynomial_orbit w d hwd (weightedBasis w d hw)
    (fun _ : U => 1) (detectedTranslationSymbolLift w d hw hwd M hM D E) u

theorem detectedTranslationBaseCoordinatePolynomial_eval
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (u : U → ℝ) (i : B) :
    eval u (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i) =
      (detectedTranslationGroupEval w d hw hwd M hM D u E).base i :=
  congrArg (fun g => g.base i)
    (detectedTranslationGroupPolynomial_specialize w d hw hwd M hM D E u)

theorem detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (i : B) :
    detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i =
      nativeTranslationLogCoordinate w d (weightedBasis w d hw)
        (detectedTranslationSymbolLift w d hw hwd M hM D E).log (Sum.inl i) := by
  apply MvPolynomial.funext
  intro u
  rw [detectedTranslationBaseCoordinatePolynomial_eval]
  change (bchRealTranslationHom w d hwd
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval (fun _ : U => 1) u
      (detectedTranslationSymbolLift w d hw hwd M hM D E))).base i = _
  rw [bchRealTranslationHom_base_coordinate w d hw hwd]
  exact VectorPolynomial.coordinate_eval₂
    (((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i)) u _

theorem detectedTranslationBaseCoordinatePolynomial_eq_scalarSymbol
    {ι : Type*} (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (i : B) :
    detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i =
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.scalarSymbolPolynomial
        b ω hN (fun _ : U => 1) (detectedTranslationBaseFunctional w d hw hwd M hM D i) E := by
  rw [detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate]
  exact detectedTranslationSymbolLift_base_coordinate w d hw hwd M hM D b ω hN E i

theorem detectedTranslationPhasePolynomial_specialize
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (u : U → ℝ) :
    aeval (Sum.elim (fun i => C (u i)) X)
        (detectedTranslationPhasePolynomial w d hw hwd M hM D E) =
      (detectedTranslationGroupEval w d hw hwd M hM D u E).polynomial := by
  rw [detectedTranslationPhasePolynomial, packTranslationPolynomial_specialize]
  exact congrArg PolynomialTranslationGroupOver.polynomial
    (detectedTranslationGroupPolynomial_specialize w d hw hwd M hM D E u)

theorem detectedTranslationPhasePolynomial_eval
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (u : U → ℝ) (a : B → ℝ) :
    eval (Sum.elim u a) (detectedTranslationPhasePolynomial w d hw hwd M hM D E) =
      eval a (detectedTranslationGroupEval w d hw hwd M hM D u E).polynomial := by
  rw [detectedTranslationPhasePolynomial, packTranslationPolynomial_eval]
  exact congrArg (fun g => eval a g.polynomial)
    (detectedTranslationGroupPolynomial_specialize w d hw hwd M hM D E u)

theorem detectedTranslationPhasePolynomial_coeff
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (α : U →₀ ℕ) (β : B →₀ ℕ) :
    (detectedTranslationPhasePolynomial w d hw hwd M hM D E).coeff (α.sumElim β) =
      ((detectedTranslationGroupPolynomial w d hw hwd M hM D E).polynomial.coeff β).coeff α :=
  coeff_packTranslationPolynomial _ α β

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
variable {B L : Type} {U : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

theorem detectedTranslationPhasePolynomial_normalized_mass
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k, realPolynomialMass (scaleMvPolynomialAxes H
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k)) ≤ A) :
    realPolynomialMass (scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E)) ≤
      ((d : ℝ) + 1) * ((Fintype.card (WeightedBasisIndex w d) : ℝ) * A) *
        (1 + (Fintype.card B : ℝ) * d * ((Fintype.card (WeightedBasisIndex w d) : ℝ) * A)) ^ d := by
  have h := realPolynomialMass_translationLogMixedGroupPolynomial_scale w d hw hwd
    (weightedBasis w d hw) (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E) H hA (by norm_num : (0 : ℝ) ≤ 1)
    hf (weightedBasis_base_abs_le_one w d hw) (weightedBasis_polynomial_mass_le_one w d hw)
  rw [detectedTranslationPhasePolynomial_eq_logMixed]
  simpa only [mul_one] using h

theorem detectedTranslationPhasePolynomial_coefficientGrid
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    {q : ℕ} (hf : ∀ k, realPolynomialCoefficientGrid q
      (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E k)) :
    realPolynomialCoefficientGrid (d.factorial * q ^ (d + 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E) := by
  have hbase (k : WeightedBasisIndex w d) (i : B) :
      ∃ z : ℤ, (z : ℝ) = ((1 : ℕ) : ℝ) * ((weightedBasis w d hw k).val.base i : ℝ) := by
    obtain ⟨z, hz⟩ := weightedBasis_base_integer w d hw k i
    refine ⟨z, ?_⟩
    simp only [Nat.cast_one, one_mul]
    exact_mod_cast hz
  have h := translationLogMixedGroupPolynomial_coefficientGrid_of_inputs w d hwd
    (weightedBasis w d hw) (detectedTranslationLogCoordinatePolynomial w d hw hwd M hM D E)
    hf hbase (weightedBasis_polynomial_real_grid w d hw)
  rw [detectedTranslationPhasePolynomial_eq_logMixed]
  simpa only [mul_one] using h

variable {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationPhasePolynomial_mass_of_slow [Fintype U]
    (T : U → ℝ) (hT : ∀ i, 0 < T i) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hproj : ∀ k i, |(detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ)| ≤ H)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T A E) :
    let Z := ((Fintype.card U : ℝ) + 1) ^ d * ((Fintype.card ι : ℝ) * H * A)
    realPolynomialMass (scaleMvPolynomialAxes (Sum.elim T (fun _ : B => 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E)) ≤
      ((d : ℝ) + 1) * ((Fintype.card (WeightedBasisIndex w d) : ℝ) * Z) *
        (1 + (Fintype.card B : ℝ) * d * ((Fintype.card (WeightedBasisIndex w d) : ℝ) * Z)) ^ d := by
  dsimp only
  apply detectedTranslationPhasePolynomial_normalized_mass w d hw hwd M hM D E T (by positivity)
  intro k
  exact detectedTranslationLogCoordinate_normalized_mass w d hw hwd M hM D b ω hN
    T hT hA hH k (hproj k) E hE

theorem detectedTranslationBaseCoordinatePolynomial_mass_of_slow [Fintype U]
    (T : U → ℝ) (hT : ∀ i, 0 < T i) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hproj : ∀ k i, |(detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ)| ≤ H)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T A E) (i : B) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i)) ≤
      ((Fintype.card U : ℝ) + 1) ^ d * ((Fintype.card ι : ℝ) * H * A) := by
  rw [detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate]
  exact detectedTranslationLogCoordinate_normalized_mass w d hw hwd M hM D b ω hN
    T hT hA hH (Sum.inl i) (hproj (Sum.inl i)) E hE

theorem detectedTranslationGroupPolynomials_grid_of_symbol
    (m : ℕ)
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m E) :
    let q := matrixDenominator (detectedTranslationLogProjectionMatrix w d hw b ω) * m
    realPolynomialCoefficientGrid (d.factorial * q ^ (d + 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E) ∧
    ∀ i, realPolynomialCoefficientGrid (d.factorial * q ^ (d + 1))
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i) := by
  let q := matrixDenominator (detectedTranslationLogProjectionMatrix w d hw b ω) * m
  have hf := detectedTranslationLogCoordinate_common_coefficient_grid w d hw hwd M hM D b ω hN m E hE
  constructor
  · exact detectedTranslationPhasePolynomial_coefficientGrid w d hw hwd M hM D E hf
  · intro i
    apply realPolynomialCoefficientGrid_mono (show q ∣ d.factorial * q ^ (d + 1) from ?_)
    · rw [detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate]
      exact hf (Sum.inl i)
    · exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega : d + 1 ≠ 0)) _

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
variable {B L : Type} {U : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

theorem detectedTranslationPhasePolynomial_isWeightedHomogeneous
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (detectedTranslationPhasePolynomial w d hw hwd M hM D E).IsWeightedHomogeneous
      (Sum.elim (fun _ : U => 1) w) d := by
  rw [detectedTranslationPhasePolynomial_eq_logMixed,
    translationLogMixedGroupPolynomial_eq_series w d hwd]
  have hf := detectedTranslationLogCoordinate_homogeneous w d hw hwd M hM D E
  exact translationDirectionalSeries_isWeightedHomogeneous (fun _ : U => 1) w d _
    (translationLogBasePolynomial_weightedBasis_isWeightedHomogeneous (fun _ : U => 1) w d hw _ hf)
    (pack_translationLogPhasePolynomial_weightedBasis_isWeightedHomogeneous (fun _ : U => 1) w d hw _ hf)

theorem detectedTranslationPhasePolynomial_weightedSupportLE
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    detectedTranslationPhasePolynomial w d hw hwd M hM D E ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) d := by
  intro α hα
  exact (detectedTranslationPhasePolynomial_isWeightedHomogeneous w d hw hwd M hM D E
    (mem_support_iff.mp hα)).le

theorem detectedTranslationPhasePolynomial_totalDegree
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) :
    (detectedTranslationPhasePolynomial w d hw hwd M hM D E).totalDegree ≤ d := by
  have hP := detectedTranslationPhasePolynomial_weightedSupportLE w d hw hwd M hM D E
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro α hα
  have hweight : α.sum (fun _ n => n) ≤ Finsupp.weight (Sum.elim (fun _ : U => 1) w) α := by
    change (∑ i ∈ α.support, α i) ≤ ∑ i ∈ α.support, α i • Sum.elim (fun _ : U => 1) w i
    apply Finset.sum_le_sum
    intro i _
    cases i with
    | inl i => simp
    | inr i => simpa only [Sum.elim_inr, smul_eq_mul] using Nat.le_mul_of_pos_right (α (Sum.inr i)) (hw i)
  rw [Finsupp.card_toMultiset]
  change (α.sum fun _ n => n) ≤ d
  exact hweight.trans (hP hα)

theorem detectedTranslationPhasePolynomial_scaled_totalDegree
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) :
    (scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E)).totalDegree ≤ d :=
  (scaleMvPolynomialAxes_totalDegree_le _ _).trans
    (detectedTranslationPhasePolynomial_totalDegree w d hw hwd M hM D E)

theorem detectedTranslationBaseCoordinatePolynomial_totalDegree
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1)) (i : B) :
    (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i).totalDegree ≤ w i := by
  rw [detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate]
  have h := detectedTranslationLogCoordinate_homogeneous w d hw hwd M hM D E (Sum.inl i)
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro α hα
  have hh := h (mem_support_iff.mp hα)
  rw [Finsupp.card_toMultiset]
  change (α.sum fun _ n => n) ≤ w i
  simpa only [Finsupp.weight_apply, smul_eq_mul, mul_one, weightedBasisGrade, Sum.elim_inl] using hh.le

theorem detectedTranslationBaseCoordinatePolynomial_scaled_totalDegree
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) (i : B) :
    (scaleMvPolynomialAxes H
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i)).totalDegree ≤ w i :=
  (scaleMvPolynomialAxes_totalDegree_le _ _).trans
    (detectedTranslationBaseCoordinatePolynomial_totalDegree w d hw hwd M hM D E i)

theorem detectedTranslationPhasePolynomial_scaled_weightedSupportLE
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) :
    scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
      (detectedTranslationPhasePolynomial w d hw hwd M hM D E) ∈
        weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
  scaleMvPolynomialAxes_mem_weightedSupportLE _ _ _
    (detectedTranslationPhasePolynomial_weightedSupportLE w d hw hwd M hM D E)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DetectedTranslationUniformCoordinateBounds
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def detectedTranslationCoordinateConstant (d : ℕ) : ℕ :=
  (exists_detectedTranslationPhase_budget d).choose

theorem detectedTranslationCoordinateConstant_ge_two (d : ℕ) :
    2 ≤ detectedTranslationCoordinateConstant d :=
  (exists_detectedTranslationPhase_budget d).choose_spec.1

namespace PolynomialTranslationLie
open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
variable {B L : Type} {U ι : Type*} [Fintype B] [Fintype U] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j,
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j =
        Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem detectedTranslationGroupCoordinates_uniform_bounds
    {p : ℝ} (hp : 0 ≤ p)
    (hU : (Fintype.card U : ℝ) ≤ p) (hB : (Fintype.card B : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).basis.repr (b i) j) ≤ p)
    (T : U → ℝ) (hT : ∀ i, 0 < T i)
    (E Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hE : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolSlowBound
      b ω hN (fun _ : U => 1) T (Real.exp p) E)
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp p)
    (hQ : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.SymbolRationalGrid
      b ω hN (fun _ : U => 1) m Q) :
    let C := detectedTranslationCoordinateConstant d
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      realPolynomialMass (scaleMvPolynomialAxes (Sum.elim T (fun _ : B => 1))
        (detectedTranslationPhasePolynomial w d hw hwd M hM D E)) ≤ Real.exp ((p + C) ^ C) ∧
      (∀ i, realPolynomialMass (scaleMvPolynomialAxes T
        (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i)) ≤ Real.exp ((p + C) ^ C)) ∧
      realPolynomialCoefficientGrid q (detectedTranslationPhasePolynomial w d hw hwd M hM D Q) ∧
      (∀ i, realPolynomialCoefficientGrid q
        (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D Q i)) := by
  have hκ : (Fintype.card (WeightedBasisIndex w d) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (weightedBasisIndex_card_le_pair_basis w d hw b)).trans hι
  have hproj : ∀ k i, |(detectedTranslationLogProjectionMatrix w d hw b ω k i : ℝ)| ≤ Real.exp p := by
    intro k i
    exact (rational_abs_real_le_numerator _).trans
      ((rationalLogHeight_le_iff _ p).mp
        (detectedTranslationLogProjectionMatrix_logHeight w d hw hwd M hM D b ω hp hb k i)).1
  obtain ⟨q₀, hq₀, hq₀bound, hq₀grid⟩ :=
    exists_detectedTranslationLogCoordinate_grid_of_basis_height w d hw hwd M hM D b ω hN hp hb m hm
  have hbudget := (exists_detectedTranslationPhase_budget d).choose_spec.2
    (Fintype.card U) (Fintype.card (WeightedBasisIndex w d)) (Fintype.card ι)
    (Fintype.card B) m q₀ p (Real.exp p) (Real.exp p) hp hU hκ hι hB
    (Real.exp_pos p).le le_rfl (Real.exp_pos p).le le_rfl hmp hq₀bound
  obtain ⟨hbase, hphase, hden⟩ := hbudget
  refine ⟨d.factorial * q₀ ^ (d + 1), by positivity, hden, ?_, ?_, ?_, ?_⟩
  · have h := detectedTranslationPhasePolynomial_mass_of_slow w d hw hwd M hM D b ω hN T hT
      (Real.exp_pos p).le (Real.exp_pos p).le hproj E hE
    exact h.trans (by simpa only [mul_assoc, detectedTranslationCoordinateConstant] using hphase)
  · intro i
    have h := detectedTranslationBaseCoordinatePolynomial_mass_of_slow w d hw hwd M hM D b ω hN T hT
      (Real.exp_pos p).le (Real.exp_pos p).le hproj E hE i
    exact h.trans (by simpa only [mul_assoc, detectedTranslationCoordinateConstant] using hbase)
  · exact detectedTranslationPhasePolynomial_coefficientGrid w d hw hwd M hM D Q (hq₀grid Q hQ)
  · intro i
    apply realPolynomialCoefficientGrid_mono (show q₀ ∣ d.factorial * q₀ ^ (d + 1) from
      dvd_mul_of_dvd_right (dvd_pow_self q₀ (by omega : d + 1 ≠ 0)) _)
    rw [detectedTranslationBaseCoordinatePolynomial_eq_logCoordinate]
    exact hq₀grid Q hQ (Sum.inl i)

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslationMajorCorrelationDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem realPolynomialMass_weightedHomogeneousComponent_le
    {σ : Type*} (P : MvPolynomial σ ℝ) (w : σ → ℕ) (d : ℕ) :
    realPolynomialMass (weightedHomogeneousComponent w d P) ≤ realPolynomialMass P := by
  classical
  have hs : (weightedHomogeneousComponent w d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  rw [realPolynomialMass_eq_sum_of_support_subset _ P.support hs]
  apply Finset.sum_le_sum
  intro α _
  rw [coeff_weightedHomogeneousComponent]
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (P.coeff α)

theorem realPolynomialMass_specializeMajorParameters_zero_le
    {U B : Type*} (P : MvPolynomial (U ⊕ B) ℝ) :
    realPolynomialMass (specializeMajorParameters (RingHom.id ℝ) P 0) ≤ realPolynomialMass P := by
  have h := realPolynomialMass_substitution_le P
    (Sum.elim (fun _ : U => (0 : MvPolynomial B ℝ)) X)
    (M := 1) le_rfl (fun i => by
      cases i with
      | inl i => simpa only [Sum.elim_inl, realPolynomialMass_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
      | inr i => exact (realPolynomialMass_X i).le) (d := P.totalDegree) le_rfl
  simpa only [specializeMajorParameters, RingHomCompTriple.comp_eq, RingHom.coe_comp,
    Function.comp_apply, RingHom.id_apply, Pi.zero_apply, map_zero, one_pow, mul_one] using h

theorem reducedMajorZeroSlice_mass_le
    {U B : Type*} [Fintype U] [Fintype B]
    (w : B → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d) :
    realPolynomialMass (specializeMajorParameters (RingHom.id ℝ)
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (fractionalCoefficientPolynomial F)) 0) ≤
      ((Fintype.card U : ℝ) + (Fintype.card B : ℝ) + 1)^d := by
  apply (realPolynomialMass_specializeMajorParameters_zero_le _).trans
  apply (realPolynomialMass_weightedHomogeneousComponent_le _ _ _).trans
  have h := fractionalCoefficientPolynomial_mass_le_of_weightedSupportLE F
    (Sum.elim (fun _ : U => 1) w) (fun i => by cases i <;> simp_all) d hF
  simpa only [Fintype.card_sum, Nat.cast_add] using h

theorem positiveWeightedSupport_totalDegree_le
    {σ : Type*} {R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (w : σ → ℕ) (hw : ∀ i, 0 < w i) {d : ℕ}
    (hP : P ∈ weightedSupportLE w d) : P.totalDegree ≤ d := by
  unfold totalDegree
  apply Finset.sup_le
  intro α hα
  exact (exponentSum_le_positive_weight w hw α).trans (hP hα)

theorem specializeMajorParameters_zero_totalDegree_le
    {U B : Type*} (P : MvPolynomial (U ⊕ B) ℝ) :
    (specializeMajorParameters (RingHom.id ℝ) P 0).totalDegree ≤ P.totalDegree := by
  have h := polynomial_substitution_totalDegree_le_ring P
    (Sum.elim (fun _ : U => (0 : MvPolynomial B ℝ)) X)
    (k := 1) (fun i => by cases i <;> simp) le_rfl
  simpa only [specializeMajorParameters, RingHomCompTriple.comp_eq, RingHom.coe_comp,
    Function.comp_apply, RingHom.id_apply, Pi.zero_apply, map_zero, Nat.mul_one] using h

theorem reducedMajorZeroSlice_totalDegree_le
    {U B : Type*} (w : B → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (F : MvPolynomial (U ⊕ B) ℝ) :
    (specializeMajorParameters (RingHom.id ℝ)
      (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d
        (fractionalCoefficientPolynomial F)) 0).totalDegree ≤ d := by
  apply (specializeMajorParameters_zero_totalDegree_le _).trans
  apply positiveWeightedSupport_totalDegree_le _ (Sum.elim (fun _ : U => 1) w)
    (fun i => by cases i <;> simp_all)
  intro α hα
  exact ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    (mem_support_iff.mp hα)).le

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie
open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)

noncomputable def detectedTranslationNormalizedBase
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) (i : B) : MvPolynomial U ℝ :=
  scaleMvPolynomialAxes H (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D E i)

noncomputable def detectedTranslationNormalizedPhase
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) : MvPolynomial (U ⊕ B) ℝ :=
  scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
    (detectedTranslationPhasePolynomial w d hw hwd M hM D E)

theorem detectedTranslationNormalizedBase_eval
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) (hH : ∀ i, H i ≠ 0) (u : U → ℝ) (i : B) :
    eval (fun j => u j / H j) (detectedTranslationNormalizedBase w d hw hwd M hM D E H i) =
      (detectedTranslationGroupEval w d hw hwd M hM D u E).base i := by
  rw [detectedTranslationNormalizedBase, scaleMvPolynomialAxes_eval]
  have hc : (fun j => H j * (u j / H j)) = u := by
    funext j
    exact mul_div_cancel₀ (u j) (hH j)
  rw [hc, detectedTranslationBaseCoordinatePolynomial_eval]

theorem detectedTranslationNormalizedPhase_eval
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) (hH : ∀ i, H i ≠ 0) (u : U → ℝ) (z : B → ℝ) :
    eval (Sum.elim (fun j => u j / H j) z)
      (detectedTranslationNormalizedPhase w d hw hwd M hM D E H) =
      eval z (detectedTranslationGroupEval w d hw hwd M hM D u E).polynomial := by
  rw [detectedTranslationNormalizedPhase, scaleMvPolynomialAxes_eval]
  have hc : (fun j => Sum.elim H (fun _ : B => 1) j *
      Sum.elim (fun i => u i / H i) z j) = Sum.elim u z := by
    funext j
    cases j with
    | inl i => exact mul_div_cancel₀ (u i) (hH i)
    | inr i => exact one_mul _
  rw [hc, detectedTranslationPhasePolynomial_eval]

theorem detectedTranslationGroupEval_normalized_left
    (E : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (H : U → ℝ) (hH : ∀ i, H i ≠ 0) (u : U → ℝ) :
    normalizedMajorLeft
      (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H) H u =
      detectedTranslationGroupEval w d hw hwd M hM D u E := by
  apply PolynomialTranslationGroupOver.ext
  · funext i
    exact detectedTranslationNormalizedBase_eval w d hw hwd M hM D E H hH u i
  · apply MvPolynomial.funext
    intro z
    change eval z (specializeMajorParameters (RingHom.id ℝ) _ _) = _
    rw [specializeMajorParameters_eval, eval₂_id]
    exact detectedTranslationNormalizedPhase_eval w d hw hwd M hM D E H hH u z

theorem exists_detectedTranslation_rational_right
    (Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (q : ℕ) (hq : 0 < q)
    (hphase : realPolynomialCoefficientGrid q
      (detectedTranslationPhasePolynomial w d hw hwd M hM D Q))
    (hbase : ∀ i, realPolynomialCoefficientGrid q
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D Q i)) :
    ∃ (Qrat : MvPolynomial (U ⊕ B) ℚ) (a : B → MvPolynomial U ℚ),
      map (algebraMap ℚ ℝ) Qrat = detectedTranslationPhasePolynomial w d hw hwd M hM D Q ∧
      (∀ i, map (algebraMap ℚ ℝ) (a i) =
        detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D Q i) ∧
      (fun α => Qrat.coeff α) ∈ denominatorGrid q ∧
      (∀ i, (fun α => (a i).coeff α) ∈ denominatorGrid q) ∧
      Qrat.totalDegree = (detectedTranslationPhasePolynomial w d hw hwd M hM D Q).totalDegree ∧
      ∀ u, rationalMajorRight Qrat a u = detectedTranslationGroupEval w d hw hwd M hM D u Q := by
  obtain ⟨Qrat, hQrat, hQgrid, hQdegree⟩ :=
    exists_rationalPolynomial_of_realCoefficientGrid _ hq hphase
  choose a ha hagrid _hadegree using fun i =>
    exists_rationalPolynomial_of_realCoefficientGrid _ hq (hbase i)
  refine ⟨Qrat, a, hQrat, ha, hQgrid, hagrid, hQdegree, ?_⟩
  intro u
  apply PolynomialTranslationGroupOver.ext
  · funext i
    change eval₂ (algebraMap ℚ ℝ) u (a i) = _
    rw [← eval_map, ha i]
    exact detectedTranslationBaseCoordinatePolynomial_eval w d hw hwd M hM D Q u i
  · apply MvPolynomial.funext
    intro z
    change eval z (specializeMajorParameters (algebraMap ℚ ℝ) Qrat u) = _
    rw [specializeMajorParameters_eval, ← eval_map, hQrat]
    exact detectedTranslationPhasePolynomial_eval w d hw hwd M hM D Q u z

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem exists_detectedTranslation_normalized_decomposition
    (hd : 0 < d)
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (partner : D.filtration.realification.PolynomialOrbit (fun _ : U => 1))
    (E P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hprod : E * P * Q = pairOrbitSymbol
      (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner b ω hN)
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W))
    (V : MvPolynomial B ℚ) (H : U → ℝ) (hH : ∀ i, H i ≠ 0)
    (q r : ℕ) (hq : 0 < q) (Cbase : ℝ) (hCbase : 0 ≤ Cbase)
    (hphaseGrid : realPolynomialCoefficientGrid q
      (detectedTranslationPhasePolynomial w d hw hwd M hM D Q))
    (hbaseGrid : ∀ i, realPolynomialCoefficientGrid q
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D Q i))
    (hVgrid : (fun α => V.coeff α) ∈ denominatorGrid q)
    (hEdegree : (detectedTranslationNormalizedPhase w d hw hwd M hM D E H).totalDegree ≤ r)
    (hVdegree : V.totalDegree ≤ r)
    (heMass : ∀ i, realPolynomialMass
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H i) ≤ Cbase) :
    let fast := W.map (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))
    let K := (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))
    let Ftop := weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F
    let F₀ := specializeMajorParameters (RingHom.id ℝ) Ftop 0
    (∀ x ∈ fast, ∀ z ∈ fast.toSubmodule.map
      (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) →
    (∀ u, (detectedTranslationGroupEval w d hw hwd M hM D u Q).base ∈ K) →
    ∃ (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ),
      (∀ u z, z ∈ K → eval (Sum.elim u z) Ftop =
        eval (Sum.elim (fun i => u i / H i)
          (fun j => z j - eval u (majorTranslationTopCoordinates w A j))) S +
        eval₂ (algebraMap ℚ ℝ) (Sum.elim u z) R) ∧
      realPolynomialMass S ≤ realPolynomialMass F₀ +
        (realPolynomialMass (detectedTranslationNormalizedPhase w d hw hwd M hM D E H) +
          realPolynomialMass (map (algebraMap ℚ ℝ) V)) * (1 + Cbase)^r ∧
      (fun α => R.coeff α) ∈ denominatorGrid (q^(r+1)) := by
  intro fast K Ftop F₀ hderiv hright
  obtain ⟨Qrat, a, _, _, hQgrid, hagrid, _, hQeval⟩ :=
    exists_detectedTranslation_rational_right w d hw hwd M hM D Q q hq hphaseGrid hbaseGrid
  have hfactor (u : U → ℝ) : algebraicMajorSymbol Ftop F₀
      (majorTranslationTopCoordinates w A) u =
        normalizedMajorLeft (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
          (detectedTranslationNormalizedBase w d hw hwd M hM D E H) H u *
        detectedTranslationGroupEval w d hw hwd M hM D u P * rationalMajorRight Qrat a u := by
    rw [detectedTranslationGroupEval_normalized_left w d hw hwd M hM D E H hH,
      hQeval]
    exact detectedTranslationGroupEval_major_factorization w d hw hwd M hM D b ω hN
      F hF A hA partner E P Q hprod u
  apply algebraic_major_normalized_decomposition_on_subspace K Ftop F₀
    (majorTranslationTopCoordinates w A)
    (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
    (detectedTranslationNormalizedBase w d hw hwd M hM D E H) Qrat a V H
    (fun u => detectedTranslationGroupEval w d hw hwd M hM D u P) hfactor
  · exact detectedTranslationGroupEval_fast_potential w d hw hwd M hM D b ω hN
      hd W P hP V hderiv
  · intro u
    have heq := congrArg PolynomialTranslationGroupOver.base (hQeval u)
    change (fun i => eval₂ (algebraMap ℚ ℝ) u (a i)) = _ at heq
    rw [heq]
    exact hright u
  · exact hCbase
  · exact heMass
  · exact hEdegree
  · exact hVdegree
  · exact hQgrid
  · exact hVgrid
  · exact hagrid

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold

variable {B L : Type} {U ι : Type*} [Fintype B] [LieRing L] [LieAlgebra ℚ L]
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)] (M : ℕ) (hM : 0 < M)
    {e : ℕ} (D : RationalFilteredNilmanifold L d e)
    (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra w d) L)) (ω : ι → ℕ)
    (hN : ∀ j, (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem exists_detectedTranslation_normalized_weighted_decomposition
    (hd : 0 < d)
    (F : MvPolynomial (U ⊕ B) ℝ)
    (hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i)
    (partner : D.filtration.realification.PolynomialOrbit (fun _ : U => 1))
    (E P Q : (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hprod : E * P * Q = pairOrbitSymbol
      (weightedTranslationResidueNilmanifold w d hw hwd M hM) D
      (majorTranslationPolynomialOrbit w d hw hwd F hF A hA) partner b ω hN)
    (W : LieSubalgebra ℚ (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.AssociatedGraded)
    (hP : P.coord ∈ realificationLieSubalgebra
      ((pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration.symbolPointwiseSubalgebra b ω hN (fun _ : U => 1) W))
    (V : MvPolynomial B ℚ) (H : U → ℝ) (hH : ∀ i, H i ≠ 0)
    (q : ℕ) (hq : 0 < q) (Cbase : ℝ) (hCbase : 0 ≤ Cbase)
    (hphaseGrid : realPolynomialCoefficientGrid q
      (detectedTranslationPhasePolynomial w d hw hwd M hM D Q))
    (hbaseGrid : ∀ i, realPolynomialCoefficientGrid q
      (detectedTranslationBaseCoordinatePolynomial w d hw hwd M hM D Q i))
    (hVgrid : (fun α => V.coeff α) ∈ denominatorGrid q)
    (hVweight : V ∈ weightedSupportLE w d)
    (heMass : ∀ i, realPolynomialMass
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H i) ≤ Cbase) :
    let fast := W.map (weightedTranslationGradedProjection
      (pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) D)).filtration
        w d hw hwd (liePiEval (R := ℚ) true)
        (pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) D))
    let K := (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))
    let Ftop := weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F
    let F₀ := specializeMajorParameters (RingHom.id ℝ) Ftop 0
    (∀ x ∈ fast, ∀ z ∈ fast.toSubmodule.map
      (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial) →
    (∀ u, (detectedTranslationGroupEval w d hw hwd M hM D u Q).base ∈ K) →
    ∃ (S : MvPolynomial (U ⊕ B) ℝ) (R : MvPolynomial (U ⊕ B) ℚ),
      (∀ u z, z ∈ K → eval (Sum.elim u z) Ftop =
        eval (Sum.elim (fun i => u i / H i)
          (fun j => z j - eval u (majorTranslationTopCoordinates w A j))) S +
        eval₂ (algebraMap ℚ ℝ) (Sum.elim u z) R) ∧
      realPolynomialMass S ≤ realPolynomialMass F₀ +
        (realPolynomialMass (detectedTranslationNormalizedPhase w d hw hwd M hM D E H) +
          realPolynomialMass (map (algebraMap ℚ ℝ) V)) * (1 + Cbase)^d ∧
      (fun α => R.coeff α) ∈ denominatorGrid (q^(d+1)) ∧
      S ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      R ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
      S.totalDegree ≤ d ∧ R.totalDegree ≤ d := by
  intro fast K Ftop F₀ hderiv hright
  obtain ⟨Qrat, a, hQmap, hamap, hQgrid, hagrid, _hQratDegree, hQeval⟩ :=
    exists_detectedTranslation_rational_right w d hw hwd M hM D Q q hq hphaseGrid hbaseGrid
  have hfactor (u : U → ℝ) : algebraicMajorSymbol Ftop F₀
      (majorTranslationTopCoordinates w A) u =
        normalizedMajorLeft (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
          (detectedTranslationNormalizedBase w d hw hwd M hM D E H) H u *
        detectedTranslationGroupEval w d hw hwd M hM D u P * rationalMajorRight Qrat a u := by
    rw [detectedTranslationGroupEval_normalized_left w d hw hwd M hM D E H hH,
      hQeval]
    exact detectedTranslationGroupEval_major_factorization w d hw hwd M hM D b ω hN
      F hF A hA partner E P Q hprod u
  have hpotential := detectedTranslationGroupEval_fast_potential w d hw hwd M hM D b ω hN
    hd W P hP V hderiv
  have haright (u : U → ℝ) : (fun j => eval₂ (algebraMap ℚ ℝ) u (a j)) ∈ K := by
    have heq := congrArg PolynomialTranslationGroupOver.base (hQeval u)
    change (fun i => eval₂ (algebraMap ℚ ℝ) u (a i)) = _ at heq
    rw [heq]
    exact hright u
  have hFtopweight : Ftop ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d := by
    intro α hα
    exact ((weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      (mem_support_iff.mp hα)).le
  have hF₀weight : F₀ ∈ weightedSupportLE w d :=
    specializeMajorParameters_zero_weightedSupportLE w hFtopweight
  have hEweight : detectedTranslationNormalizedPhase w d hw hwd M hM D E H ∈
      weightedSupportLE (Sum.elim (fun _ : U => 1) w) d :=
    detectedTranslationPhasePolynomial_scaled_weightedSupportLE w d hw hwd M hM D E H
  have heweight (i : B) : detectedTranslationNormalizedBase w d hw hwd M hM D E H i ∈
      weightedSupportLE (fun _ : U => 1) (w i) :=
    (mem_weightedSupportLE_one_iff _ _).mpr
      (detectedTranslationBaseCoordinatePolynomial_scaled_totalDegree w d hw hwd M hM D E H i)
  have hQweight : Qrat ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d := by
    apply weightedSupportLE_of_map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [hQmap]
    exact detectedTranslationPhasePolynomial_weightedSupportLE w d hw hwd M hM D Q
  have haweight (i : B) : a i ∈ weightedSupportLE (fun _ : U => 1) (w i) := by
    apply weightedSupportLE_of_map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [hamap i]
    exact (mem_weightedSupportLE_one_iff _ _).mpr
      (detectedTranslationBaseCoordinatePolynomial_totalDegree w d hw hwd M hM D Q i)
  have hVrealweight : map (algebraMap ℚ ℝ) V ∈ weightedSupportLE w d := by
    intro α hα
    exact hVweight (support_map_subset (algebraMap ℚ ℝ) V hα)
  have hVdegree : V.totalDegree ≤ d := weightedSupportLE_totalDegree_le_of_pos hw hVweight
  have hVrealDegree : (map (algebraMap ℚ ℝ) V).totalDegree ≤ d :=
    weightedSupportLE_totalDegree_le_of_pos hw hVrealweight
  have hEdegree : (detectedTranslationNormalizedPhase w d hw hwd M hM D E H).totalDegree ≤ d :=
    detectedTranslationPhasePolynomial_scaled_totalDegree w d hw hwd M hM D E H
  have hSweight := majorSlowPolynomial_weightedSupportLE (fun _ : U => 1) w F₀
    (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
    (map (algebraMap ℚ ℝ) V)
    (detectedTranslationNormalizedBase w d hw hwd M hM D E H)
    hF₀weight hEweight hVrealweight heweight
  have hRweight := majorRationalPolynomial_weightedSupportLE (fun _ : U => 1) w
    Qrat V a hQweight hVweight haweight
  have hpos (i : U ⊕ B) : 0 < Sum.elim (fun _ : U => 1) w i := by
    cases i with
    | inl i => exact Nat.zero_lt_one
    | inr i => exact hw i
  refine ⟨majorSlowPolynomial F₀
      (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
      (map (algebraMap ℚ ℝ) V)
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H),
    majorRationalPolynomial Qrat V a, ?_, ?_, ?_, hSweight, hRweight,
    weightedSupportLE_totalDegree_le_of_pos hpos hSweight,
    weightedSupportLE_totalDegree_le_of_pos hpos hRweight⟩
  · exact algebraic_major_normalized_identity_on_subspace K Ftop F₀
      (majorTranslationTopCoordinates w A)
      (detectedTranslationNormalizedPhase w d hw hwd M hM D E H)
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H) Qrat a V H
      (fun u => detectedTranslationGroupEval w d hw hwd M hM D u P)
      hfactor hpotential haright
  · exact algebraic_major_normalized_slow_mass F₀
      (detectedTranslationNormalizedPhase w d hw hwd M hM D E H) V
      (detectedTranslationNormalizedBase w d hw hwd M hM D E H)
      hCbase heMass hEdegree hVrealDegree
  · exact majorRationalPolynomial_denominatorGrid Qrat V a q d hVdegree hQgrid hVgrid hagrid

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

theorem exists_reduced_majorPolynomial_degree_twisted_correlation_decomposition
    (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [DecidableEq U]
      [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
      (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (M : ℕ) (hM : 0 < M)
      (D : RationalFilteredNilmanifold L t e) (_htd : t < d)
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (_hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (_hA : ∀ i, (A i).totalDegree ≤ w i)
      (K : ℝ≥0) (T : (Fin m → ℝ) → (Fin m → ZMod M) → ℂ)
      (_hT : ∀ x r, ‖T x r‖ ≤ 1) (_hLip : ∀ r, LipschitzWith K (fun x => T x r))
      (R : D.Niltest (fun _ : U => 1)) (p : ℝ), 0 ≤ p →
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).GeometryComplexityLE p →
      Real.log (3 + (2 * twistedBufferedTranslationTermLip w d Ψ
        (((Fintype.card U + m + 1 : ℕ) : ℝ≥0) ^ d) K : ℝ≥0)) ≤ p →
      R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ∀ (origin : U → ℤ) (lengths : U → ℕ), (∀ i, 0 < lengths i) →
      (Fintype.card U : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      ∀ (β : (U → ℤ) → Fin m → ℤ),
      (∀ x ∈ translatedIntegerBox origin lengths, ∀ i,
        |eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)| ≤ 1 / 2) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        T (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
            (fun i => (β x i : ZMod M)) *
          (Ψ.value (fun i => eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
          (Real.fourierChar (eval (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) *
          R.eval x‖ →
      ∀ (retained : Fin d → Submodule ℝ (Fin m → ℝ)),
      (∀ h, HasLayerSamplingRank (h.val + 1) (fun i => (lengths i : ℝ))
        (Real.exp ((p + C)^C)) (retained h)
        (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i)))) →
      (∀ α, coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin m))
          (fun i => weightedHomogeneousComponent (fun _ : U => 1) (w i) (A i))) α ∈
        ⨆ h, retained h) →
      ∃ (fast : LieSubalgebra ℚ (weightedSubalgebra w d))
        (g : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → weightedSubalgebra w d)
        (Slow : MvPolynomial (U ⊕ Fin m) ℝ)
        (RatPart : MvPolynomial (U ⊕ Fin m) ℚ) (qOut : ℕ),
        (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L) : ℝ) ≤ (p+C)^C ∧
        Submodule.span ℚ (Set.range g) = fast.toSubmodule ∧
        BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) fast.toSubmodule ∧
        (∀ j i, rationalLogHeight ((weightedBasis w d hw).repr (g j) i) ≤ (p+C)^C) ∧
        BasisGradedSubmodule (Pi.basisFun ℝ (Fin m)) w
          ((fast.toSubmodule.baseChange ℝ).map
            (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
        (∀ h, retained h ≤ (fast.toSubmodule.baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
        realPolynomialMass Slow ≤ Real.exp ((p+C)^C) ∧
        (∀ α, |Slow.coeff α| ≤ Real.exp ((p+C)^C)) ∧
        0 < qOut ∧ (qOut : ℝ) ≤ Real.exp ((p+C)^C) ∧
        (fun α => RatPart.coeff α) ∈ denominatorGrid qOut ∧
        (∀ α, (RatPart.coeff α).den ≤ qOut) ∧
        Slow ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
        RatPart ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d ∧
        ∀ (u : U → ℝ) (z : Fin m → ℝ),
          z ∈ (fast.toSubmodule.baseChange ℝ).map
            (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) →
          eval (Sum.elim u z) (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d F) =
            eval (Sum.elim (fun i => u i / (lengths i : ℝ))
              (fun j => z j - eval u (majorTranslationTopCoordinates w A j))) Slow +
              eval₂ (algebraMap ℚ ℝ) (Sum.elim u z) RatPart := by
  obtain ⟨a, ha, hdata⟩ := exists_reduced_majorPolynomial_degree_twisted_correlation_separated_data d hd
  let c := detectedTranslationCoordinateConstant d
  obtain ⟨C, hC, hbudget⟩ := exists_translationMajorDecomposition_budget d a c
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ M hM D htd Ψ F hF A hA
    K T hT hLip R p hp hgeometry hbound hR hRcap origin lengths hlengths hU hlarge β hβ hcorr
    retained hrank hAret
  let p₁ : ℝ := (p+a)^a
  let B : ℝ := p₁ + (p₁+c)^c + (2*p+2)^d + 1
  have hp₁ : 0 ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).1
  have hpp₁ : p ≤ p₁ := (translationMajor_initial_budget_bounds a ha p hp).2.1
  obtain ⟨hb₁, hb₂, hbmass, hbden⟩ := hbudget p hp
  have hTpos (i : U) : 0 < (lengths i : ℝ) := by exact_mod_cast hlengths i
  have hlarge₁ (i : U) : Real.exp ((p+a)^a) ≤ (lengths i : ℝ) :=
    (Real.exp_le_exp.mpr hb₁).trans (hlarge i)
  have hrank₁ h := (hrank h).mono (Real.exp_le_exp.mpr hb₁) hTpos
  obtain ⟨b, ω, hLayers, hb, l, E, P, Q, W, v, fast, V, qV,
      hl, hlp, hprod, hE, hQ, hfast, hfastdef, hv, hW, hh, hP, hV,
      hderiv, hqV, hqVp, hVgrid, hVmass, hVcoeff, hret, hgroup⟩ :=
    hdata w hw hwd M hM D htd Ψ F hF A hA K T hT hLip R p hp hgeometry hbound hR hRcap
      origin lengths hlengths hU hlarge₁ β hβ hcorr retained hrank₁ hAret
  let N := pi (pairModels (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le))
  let partner := D.raiseStepRealOrbit htd.le R.orbit
  have hdim : (Fintype.card (Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L))) : ℝ) ≤ p₁ := by
    simpa only [Fintype.card_fin] using
      (weightedTranslationResidueNilmanifold w d hw hwd M hM).geometry_pair_finrank_le_budget
        (D.raiseStep htd.le) hgeometry (D.raiseStep_geometry htd.le hR.1) ha
  have hbase₀ : (Fintype.card (Fin m) : ℝ) ≤ p :=
    weightedTranslationResidueNilmanifold_base_card_le w d hw hwd M hM hgeometry
  have hbase := hbase₀.trans hpp₁
  obtain ⟨qNat, hqNat, hqNatp, hEmass, hebase, hphaseGrid, hbaseGrid⟩ :=
    detectedTranslationGroupCoordinates_uniform_bounds w d hw hwd M hM (D.raiseStep htd.le)
      b ω hLayers hp₁ (hU.trans hpp₁) hbase hdim hb (fun i => (lengths i : ℝ)) hTpos E Q hE l hl hlp hQ
  have hcpow : 0 ≤ (p₁+c)^c := by positivity
  have hdpow : 0 ≤ (2*p+2)^d := by positivity
  have hpB : p₁ ≤ B := by dsimp only [B]; linarith only [hcpow, hdpow]
  have hcB : (p₁+c)^c ≤ B := by dsimp only [B]; linarith only [hp₁, hdpow]
  have hB : 0 ≤ B := hp₁.trans hpB
  let F₀ := specializeMajorParameters (RingHom.id ℝ)
    (weightedHomogeneousComponent (Sum.elim (fun _ : U => 1) w) d (fractionalCoefficientPolynomial F)) 0
  have hF₀mass : realPolynomialMass F₀ ≤ Real.exp B := by
    apply (reducedMajorZeroSlice_mass_le w hw d F hF).trans
    apply (pow_le_pow_left₀ (by positivity)
      (show (Fintype.card U : ℝ) + (Fintype.card (Fin m) : ℝ) + 1 ≤ 2*p+2 by linarith) d).trans
    have hb : (2*p+2)^d ≤ B := by dsimp only [B]; linarith only [hp₁, hcpow]
    exact hb.trans (by linarith only [Real.add_one_le_exp B])
  have hVm : realPolynomialMass (MvPolynomial.map (algebraMap ℚ ℝ) V) ≤ Real.exp B :=
    hVmass.trans (Real.exp_le_exp.mpr hpB)
  have hEm : realPolynomialMass
      (detectedTranslationNormalizedPhase w d hw hwd M hM (D.raiseStep htd.le) E (fun i => (lengths i : ℝ))) ≤ Real.exp B :=
    hEmass.trans (Real.exp_le_exp.mpr hcB)
  have heb (i : Fin m) : realPolynomialMass
      (detectedTranslationNormalizedBase w d hw hwd M hM (D.raiseStep htd.le) E (fun i => (lengths i : ℝ)) i) ≤ Real.exp B :=
    (hebase i).trans (Real.exp_le_exp.mpr hcB)
  have hqVm : (qV : ℝ) ≤ Real.exp B := hqVp.trans (Real.exp_le_exp.mpr hpB)
  have hqNm : (qNat : ℝ) ≤ Real.exp B := hqNatp.trans (Real.exp_le_exp.mpr hcB)
  have hphaseGrid' := realPolynomialCoefficientGrid_mono (dvd_mul_left qNat qV) hphaseGrid
  have hbaseGrid' i := realPolynomialCoefficientGrid_mono (dvd_mul_left qNat qV) (hbaseGrid i)
  have hVgrid' := denominatorGrid_subset_of_dvd (dvd_mul_right qV qNat) hVgrid
  let φ : PairAlgebra (weightedSubalgebra w d) L →ₗ⁅ℚ⁆ weightedSubalgebra w d := liePiEval true
  let hφ := pairFirstProjection_filtered (weightedTranslationResidueNilmanifold w d hw hwd M hM) (D.raiseStep htd.le)
  let g := detectedTranslationProjectedGenerators N.filtration w d hw hwd φ hφ v
  have hgspan : Submodule.span ℚ (Set.range g) = fast.toSubmodule := by
    rw [hfastdef]
    exact detectedTranslationProjectedGenerators_span N.filtration w d hw hwd φ hφ W v hv
  have hgdata := residuePairProjectedGenerators_data w d hw hwd M hM (D.raiseStep htd.le)
    b ω hLayers W v hv hp₁ hdim hb hh
  have hgheight : ∀ j i, rationalLogHeight ((weightedBasis w d hw).repr (g j) i) ≤ (p+C)^C :=
    fun j i => (hgdata.2.2.1 j i).trans hb₂
  have hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) fast.toSubmodule := by
    rw [hfastdef]
    exact weightedTranslationGradedProjection_image_graded N.filtration w d hw hwd φ hφ b ω hLayers W hW
  have hVweight : V ∈ weightedSupportLE w d :=
    fun _ hα => (hV (mem_support_iff.mp hα)).le
  have hnormal := exists_detectedTranslation_normalized_weighted_decomposition w d hw hwd M hM
    (D.raiseStep htd.le) b ω hLayers hd (fractionalCoefficientPolynomial F)
    (fractionalCoefficientPolynomial_mem_weightedSupportLE F (Sum.elim (fun _ : U => 1) w) d hF)
    A hA partner E P Q hprod W hP V (fun i => (lengths i : ℝ)) (fun i => (hTpos i).ne')
    (qV*qNat) (Nat.mul_pos hqV hqNat) (Real.exp B) (Real.exp_pos B).le
    hphaseGrid' hbaseGrid' hVgrid' hVweight heb
  dsimp only at hnormal
  rw [← hfastdef] at hnormal
  obtain ⟨Slow, RatPart, hidentity, hSlowMass, hRatGrid, hSlowW, hRatW, _, _⟩ :=
    hnormal hderiv (fun u => (hgroup u).2)
  let qOut := (qV*qNat)^(d+1)
  have hqOut : 0 < qOut := pow_pos (Nat.mul_pos hqV hqNat) _
  have hdsq : (d : ℝ) ≤ ((d+1 : ℕ) : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]
  have hmassBudget : ((d : ℝ)+3)*(B+2) ≤ (p+C)^C :=
    (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ)+3 ≤ ((d+1 : ℕ) : ℝ)^2+3)
      (by positivity : 0 ≤ B+2)).trans hbmass
  have hdenBudget : 2*((d : ℝ)+1)*B ≤ (p+C)^C :=
    (mul_le_mul_of_nonneg_right (by linarith : 2*((d : ℝ)+1) ≤ 2*(((d+1 : ℕ) : ℝ)^2+1)) hB).trans hbden
  have hSlowFinal : realPolynomialMass Slow ≤ Real.exp ((p+C)^C) := by
    apply hSlowMass.trans
    apply (algebraicMajor_mass_le_exp d hB (realPolynomialMass_nonneg _)
      (realPolynomialMass_nonneg _) (realPolynomialMass_nonneg _) (Real.exp_pos B).le
      hF₀mass hEm hVm le_rfl).trans
    exact Real.exp_le_exp.mpr hmassBudget
  have hqFinal : (qOut : ℝ) ≤ Real.exp ((p+C)^C) :=
    (algebraicMajor_denominator_le_exp d qV qNat hqVm hqNm).trans (Real.exp_le_exp.mpr hdenBudget)
  obtain ⟨hrestGrid, hrestW, hrestIdentity⟩ := algebraic_major_restore_integer_coefficients
    F (Sum.elim (fun _ : U => 1) w) d
    ((fast.toSubmodule.baseChange ℝ).map (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)))
    (majorTranslationTopCoordinates w A) (fun i => (lengths i : ℝ)) Slow RatPart qOut hRatGrid hRatW hidentity
  refine ⟨fast, g, Slow, restoredMajorRemainder F (Sum.elim (fun _ : U => 1) w) d RatPart,
    qOut, ?_, hgspan, hgraded, hgheight,
    weightedTranslationBase_real_image_graded w d hw fast.toSubmodule hgraded g hgspan,
    hret, hSlowFinal, ?_, hqOut, hqFinal,
    hrestGrid, (fun α => den_le_of_mem_denominatorGrid hqOut hrestGrid α), hSlowW, hrestW, hrestIdentity⟩
  · simpa only [Fintype.card_fin] using hdim.trans hb₁
  · intro α
    exact (realPolynomialMass_coeff_le Slow α).trans hSlowFinal

end Erdos3.PolynomialTranslationLie

end

end OAI
end


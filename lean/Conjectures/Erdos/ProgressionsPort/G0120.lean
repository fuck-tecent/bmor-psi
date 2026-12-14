import Conjectures.Erdos.ProgressionsPort.G0117

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.OrdinaryPhasePairFunctionalBounds
noncomputable section
namespace OAI

section

namespace Erdos3.OrdinaryPolynomialPhase

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial PolynomialTranslationLie

theorem polynomial_eq_constant (P : MvPolynomial (Fin 0) ℚ) :
    P = C (P.coeff 0) := by
  ext α
  have hα : α = 0 := Subsingleton.elim _ _
  subst α
  simp

noncomputable def constantCoefficient (s : ℕ) : weightedSubalgebra weight s →ₗ[ℚ] ℚ where
  toFun x := x.val.polynomial.coeff 0
  map_add' x y := by change (x.val.polynomial + y.val.polynomial).coeff 0 = _; simp
  map_smul' r x := by change (r • x.val.polynomial).coeff 0 = _; simp

@[simp] theorem constantCoefficient_apply (s : ℕ) (x : weightedSubalgebra weight s) :
    constantCoefficient s x = x.val.polynomial.coeff 0 := rfl

theorem constantCoefficient_injective (s : ℕ) : Function.Injective (constantCoefficient s) := by
  intro x y hxy
  apply Subtype.ext
  apply PolynomialTranslationLie.ext
  · exact Subsingleton.elim _ _
  · rw [polynomial_eq_constant x.val.polynomial, polynomial_eq_constant y.val.polynomial]
    exact congrArg C hxy

theorem constantCoefficient_eq_zero_iff (s : ℕ) (x : weightedSubalgebra weight s) :
    constantCoefficient s x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact constantCoefficient_injective s (hx.trans (map_zero (constantCoefficient s)).symm)
  · rintro rfl
    exact map_zero _

theorem lie_eq_zero (s : ℕ) (x y : weightedSubalgebra weight s) : ⁅x, y⁆ = 0 := by
  apply Subtype.ext
  apply PolynomialTranslationLie.ext
  · rfl
  · change scalarDirectionalDerivative x.val.base y.val.polynomial -
      scalarDirectionalDerivative y.val.base x.val.polynomial = 0
    simp [scalarDirectionalDerivative_apply]

theorem constantCoefficient_lie (s : ℕ) (x y : weightedSubalgebra weight s) :
    constantCoefficient s ⁅x, y⁆ = 0 := by
  rw [lie_eq_zero, map_zero]

section ScalarLieHom

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def constantCoefficientLie (s : ℕ) : weightedSubalgebra weight s →ₗ⁅ℚ⁆ ℚ where
  toLinearMap := constantCoefficient s
  map_lie' {x y} := by
    change constantCoefficient s ⁅x, y⁆ = ⁅constantCoefficient s x, constantCoefficient s y⁆
    rw [constantCoefficient_lie]
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

@[simp] theorem constantCoefficientLie_apply (s : ℕ) (x : weightedSubalgebra weight s) :
    constantCoefficientLie s x = constantCoefficient s x := rfl

end ScalarLieHom

theorem mem_top (s : ℕ) (x : weightedSubalgebra weight s) :
    x ∈ (weightedFiltration weight s (weight_le s)).layer s := by
  change (∀ i, weight i < s → x.val.base i = 0) ∧
    x.val.polynomial ∈ weightedSupportDrop weight s s
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro α _
  have hα : α = 0 := Subsingleton.elim _ _
  change Finsupp.weight weight α + s ≤ s
  simp only [hα, map_zero, zero_add, le_refl]

theorem top_layer_eq_top (s : ℕ) : (nilmanifold s).filtration.layer s = ⊤ := by
  apply top_unique
  intro x _
  exact mem_top s x

@[simp] theorem constantCoefficient_centralRationalElement (s : ℕ) (hs : 0 < s) (q : ℚ) :
    constantCoefficient s (centralRationalElement weight s hs q) = q := by
  change (C q : MvPolynomial (Fin 0) ℚ).coeff 0 = q
  simp

theorem eq_constantCoefficient_smul_central (s : ℕ) (hs : 0 < s)
    (x : weightedSubalgebra weight s) :
    x = constantCoefficient s x • centralRationalElement weight s hs 1 := by
  apply constantCoefficient_injective s
  rw [map_smul, constantCoefficient_centralRationalElement, smul_eq_mul, mul_one]

theorem frequency_eq_constantCoefficient (s : ℕ) (hs : 0 < s)
    (η : weightedSubalgebra weight s →ₗ[ℚ] ℚ)
    (hη : η (centralRationalElement weight s hs 1) = 1) :
    η = constantCoefficient s := by
  ext x
  conv_lhs => rw [eq_constantCoefficient_smul_central s hs x]
  rw [map_smul, hη, smul_eq_mul, mul_one]

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem projection_filtered (F : NilpotentLieFiltration L s)
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) :
    ∀ j, ∀ x ∈ F.layer j, φ x ∈ (weightedFiltration weight s (weight_le s)).layer j := by
  intro j x hx
  by_cases hj : j ≤ s
  · exact (weightedFiltration weight s (weight_le s)).antitone hj (mem_top s (φ x))
  · have hz : x ∈ F.layer (s + 1) := F.antitone (by omega) hx
    rw [F.terminal] at hz
    have hx0 : x = 0 := hz
    rw [hx0, map_zero]
    exact Submodule.zero_mem _

noncomputable def gradedProjection (F : NilpotentLieFiltration L s)
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) :
    F.AssociatedGraded →ₗ⁅ℚ⁆ weightedSubalgebra weight s :=
  F.homogeneousGradedProjection (weightedFiltration weight s (weight_le s))
    (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
    (weightedFiltration_layer_eq_span weight s weight_pos (weight_le s))
    (weightedBasis_homogeneous_brackets weight s weight_pos) φ (projection_filtered F φ)

theorem gradedProjection_image_eq_bot
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hη : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF ((constantCoefficient s).comp φ.toLinearMap) x = 0) :
    W.map (gradedProjection F φ) = ⊥ := by
  apply bot_unique
  intro y hy
  change y = 0
  apply (constantCoefficient_eq_zero_iff s y).mp
  exact F.homogeneousGradedProjection_top_frequency_zero
    (weightedFiltration weight s (weight_le s))
    (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
    (weightedFiltration_layer_eq_span weight s weight_pos (weight_le s))
    (weightedBasis_homogeneous_brackets weight s weight_pos) φ (projection_filtered F φ)
    b ω hF W hW (constantCoefficient s) hη hy (mem_top s y)

theorem gradedProjection_eq_zero
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hη : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF ((constantCoefficient s).comp φ.toLinearMap) x = 0)
    (x : F.AssociatedGraded) (hx : x ∈ W) : gradedProjection F φ x = 0 := by
  have hm : gradedProjection F φ x ∈ W.map (gradedProjection F φ) := ⟨x, hx, rfl⟩
  rw [gradedProjection_image_eq_bot F b ω hF φ W hW hη] at hm
  exact (LieSubalgebra.mem_bot _).mp hm

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open Module PolynomialTranslationLie

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

noncomputable def projectedScalarFunctional
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) : F.AssociatedGraded →ₗ[ℚ] ℚ :=
  (constantCoefficient s).comp (gradedProjection F φ).toLinearMap

theorem projectedScalarFunctional_lie
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) (x y : F.AssociatedGraded) :
    projectedScalarFunctional F φ ⁅x, y⁆ = 0 := by
  change constantCoefficient s (gradedProjection F φ ⁅x, y⁆) = 0
  rw [(gradedProjection F φ).map_lie, constantCoefficient_lie]

theorem controlledFactorization_approximation [Fintype ι]
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) (hs : 0 < s)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ)
    (hp : 0 ≤ p) (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hθ : ∀ i, rationalLogHeight
      (projectedScalarFunctional F φ (F.associatedGradedBasis b ω hF i)) ≤ p)
    (hfactor : F.ControlledSymbolFactorization b ω hF
      ((constantCoefficient s).comp φ.toLinearMap) T X p) :
    PolynomialRationalApproximation T (Real.exp ((p + 3) ^ 3))
      (F.scalarSymbolPolynomial b ω hF (fun _ : σ => 1) (projectedScalarFunctional F φ) X) := by
  obtain ⟨m, E, P, Q, W, v, hm, hmp, hprod, hE, hQ, _, hW, _, hη, hP⟩ := hfactor
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hθH : ∀ i, RationalHeightLE
      (projectedScalarFunctional F φ (F.associatedGradedBasis b ω hF i)) H :=
    fun i => rationalHeightLE_ceil_exp (hθ i)
  have hc : (Fintype.card ι : ℝ) ≤ Real.exp p :=
    hdim.trans (by linarith [Real.add_one_le_exp p])
  have hcube : 0 ≤ p ^ 3 := by positivity
  have hden : ((H ^ Fintype.card ι * m : ℕ) : ℝ) ≤ Real.exp ((p + 3) ^ 3) := by
    calc
      _ ≤ (Real.exp (p + 1)) ^ Fintype.card ι * Real.exp p := by
        push_cast
        gcongr
      _ = Real.exp ((Fintype.card ι : ℝ) * (p + 1) + p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hn := mul_le_mul_of_nonneg_right hdim (show 0 ≤ p + 1 by linarith)
        nlinarith [sq_nonneg p]
  have hslow : (Fintype.card ι : ℝ) * H * Real.exp p ≤ Real.exp ((p + 3) ^ 3) := by
    calc
      _ ≤ Real.exp p * Real.exp (p + 1) * Real.exp p := by gcongr
      _ = Real.exp (3 * p + 1) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  apply F.scalarSymbolPolynomial_approximation_of_factorization b ω hF (fun _ : σ => 1)
    (projectedScalarFunctional F φ) (projectedScalarFunctional_lie F φ) hs T hT
    (Real.exp ((p + 3) ^ 3)) (Real.exp p) (Real.exp_nonneg p) hm hθH hden hslow
    E P Q X hprod hE hQ W _ hP
  intro x hx
  change constantCoefficient s (gradedProjection F φ x) = 0
  rw [gradedProjection_eq_zero F b ω hF φ W hW hη x hx, map_zero]

theorem controlledFactorization_approximation_of_normalized_frequency [Fintype ι]
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra weight s) (hs : 0 < s)
    (η : weightedSubalgebra weight s →ₗ[ℚ] ℚ)
    (hη : η (centralRationalElement weight s hs 1) = 1)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ)
    (hp : 0 ≤ p) (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hθ : ∀ i, rationalLogHeight
      (projectedScalarFunctional F φ (F.associatedGradedBasis b ω hF i)) ≤ p)
    (hfactor : F.ControlledSymbolFactorization b ω hF (η.comp φ.toLinearMap) T X p) :
    PolynomialRationalApproximation T (Real.exp ((p + 3) ^ 3))
      (F.scalarSymbolPolynomial b ω hF (fun _ : σ => 1) (projectedScalarFunctional F φ) X) := by
  rw [frequency_eq_constantCoefficient s hs η hη] at hfactor
  exact controlledFactorization_approximation F b ω hF φ hs T hT X p hp hdim hθ hfactor

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial PolynomialTranslationLie VectorPolynomial
open scoped TensorProduct

def constantBasisIndex (s : ℕ) (hs : 0 < s) : WeightedBasisIndex weight s :=
  Sum.inr ⟨0, by change Finsupp.weight weight 0 < s; simpa only [map_zero] using hs⟩

theorem constantBasisIndex_unique (s : ℕ) (hs : 0 < s)
    (i : WeightedBasisIndex weight s) : i = constantBasisIndex s hs := by
  cases i with
  | inl i => exact Fin.elim0 i
  | inr a =>
    apply congrArg Sum.inr
    exact Subtype.ext (Subsingleton.elim _ _)

@[simp] theorem constantBasisIndex_grade (s : ℕ) (hs : 0 < s) :
    weightedBasisGrade weight s (constantBasisIndex s hs) = s := by
  simp only [constantBasisIndex, weightedBasisGrade_inr, map_zero, Nat.sub_zero]

theorem constantCoefficient_eq_basis_coord (s : ℕ) (hs : 0 < s) :
    constantCoefficient s = (weightedBasis weight s weight_pos).coord (constantBasisIndex s hs) :=
  rfl

theorem constantCoefficient_eq_basis_repr (s : ℕ) (hs : 0 < s)
    (x : weightedSubalgebra weight s) :
    constantCoefficient s x =
      (weightedBasis weight s weight_pos).repr x (constantBasisIndex s hs) := rfl

theorem realify_constantCoefficient_eq_basis_coord (s : ℕ) (hs : 0 < s) :
    realifyFunctional (constantCoefficient s) =
      ((weightedBasis weight s weight_pos).baseChange ℝ).coord (constantBasisIndex s hs) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realifyFunctional_tmul, Basis.coord_apply, Basis.baseChange_repr_tmul]
    rw [constantCoefficient_eq_basis_repr s hs]
    simp [Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realify_constantCoefficient_eq_basis_repr (s : ℕ) (hs : 0 < s)
    (x : ℝ ⊗[ℚ] weightedSubalgebra weight s) :
    realifyFunctional (constantCoefficient s) x =
      ((weightedBasis weight s weight_pos).baseChange ℝ).repr x (constantBasisIndex s hs) := by
  rw [realify_constantCoefficient_eq_basis_coord s hs]
  rfl

theorem constantCoefficient_coordinate_ofCoordinates {U : Type*}
    (s : ℕ) (hs : 0 < s) [Fintype (WeightedBasisIndex weight s)]
    (P : WeightedBasisIndex weight s → MvPolynomial U ℝ) :
    coordinate (realifyFunctional (constantCoefficient s)).toAddMonoidHom
        (ofCoordinates (R := ℚ) ((weightedBasis weight s weight_pos).baseChange ℝ) P) =
      P (constantBasisIndex s hs) := by
  rw [realify_constantCoefficient_eq_basis_coord s hs, coordinate_ofCoordinates]

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open Module PolynomialTranslationLie RationalFilteredNilmanifold

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {e : ℕ}

noncomputable def pairScalarFunctional (s : ℕ)
    (D : RationalFilteredNilmanifold L s e) :
    (pi (pairModels (nilmanifold s) D)).filtration.AssociatedGraded →ₗ[ℚ] ℚ :=
  (constantCoefficient s).comp
    (gradedProjection (pi (pairModels (nilmanifold s) D)).filtration
      (liePiEval (R := ℚ) (M := BoolLieFamily (weightedSubalgebra weight s) L) true)).toLinearMap

theorem pairScalarFunctional_basis_logHeight
    (s : ℕ) (hs : 0 < s) (D : RationalFilteredNilmanifold L s e)
    {ι : Type*} (b : Basis ι ℚ (PairAlgebra (weightedSubalgebra weight s) L))
    (ω : ι → ℕ)
    (hF : ∀ j, (pi (pairModels (nilmanifold s) D)).filtration.layer j =
      Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ i j, rationalLogHeight
      ((pi (pairModels (nilmanifold s) D)).basis.repr (b i) j) ≤ p) (i : ι) :
    rationalLogHeight (pairScalarFunctional s D
      ((pi (pairModels (nilmanifold s) D)).filtration.associatedGradedBasis b ω hF i)) ≤ p := by
  let := weightedBasisIndex_finite weight s weight_pos
  let : Fintype (WeightedBasisIndex weight s) := Fintype.ofFinite _
  let a : {a : Fin 0 →₀ ℕ | Finsupp.weight weight a < s} :=
    ⟨0, by change Finsupp.weight weight 0 < s; simpa only [map_zero] using hs⟩
  let N := (pi (pairModels (nilmanifold s) D)).filtration
  let φ : PairAlgebra (weightedSubalgebra weight s) L →ₗ⁅ℚ⁆ weightedSubalgebra weight s :=
    liePiEval (R := ℚ) (M := BoolLieFamily (weightedSubalgebra weight s) L) true
  change rationalLogHeight ((weightedBasis weight s weight_pos).repr
    (N.homogeneousGradedProjection (weightedFiltration weight s (weight_le s))
      (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
      (weightedFiltration_layer_eq_span weight s weight_pos (weight_le s))
      (weightedBasis_homogeneous_brackets weight s weight_pos) φ
      (projection_filtered N φ) (N.associatedGradedBasis b ω hF i)) (Sum.inr a)) ≤ p
  rw [N.homogeneousGradedProjection_basis_repr (weightedFiltration weight s (weight_le s))
    (weightedBasis weight s weight_pos) (weightedBasisGrade weight s)
    (weightedFiltration_layer_eq_span weight s weight_pos (weight_le s))
    (weightedBasis_homogeneous_brackets weight s weight_pos) φ (projection_filtered N φ)
    b ω hF i (Sum.inr a)]
  split_ifs
  · exact pairTranslationProjection_coordinate_logHeight weight s weight_pos
      (weight_le s) D (b i) (hb i) (Sum.inr a)
  · simpa [rationalLogHeight] using hp

end Erdos3.OrdinaryPolynomialPhase

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.MajorTranslationPartnerNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold
open scoped NNReal TensorProduct

noncomputable abbrev majorTranslationPartnerModel {L : Type}
    [LieRing L] [LieAlgebra ℚ L] {m t e : ℕ}
    (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    [Fintype (WeightedBasisIndex w d)]
    (D : RationalFilteredNilmanifold L t e) (htd : t ≤ d) :=
  pi (pairModels (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd))

theorem exists_majorTranslation_partner_niltest (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {U L : Type} [Fintype U] [LieRing L] [LieAlgebra ℚ L]
      {m t e : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
      [Fintype (WeightedBasisIndex w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L t e) (htd : t ≤ d)
      (R : D.Niltest (fun _ : U => 1)) (_hd : 0 < d)
      (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
      (_hF : F ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
      (A : Fin m → MvPolynomial U ℝ) (_hA : ∀ i, (A i).totalDegree ≤ w i)
      (p : ℝ), 0 ≤ p → (Fintype.card U + m : ℕ) ≤ p →
      (Ψ.lip : ℝ) ≤ Real.exp p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      let N := majorTranslationPartnerModel w d hw hwd D htd
      letI : FiniteDimensional ℚ (PairAlgebra (weightedSubalgebra w d) L) :=
        N.basis.finiteDimensional_of_finite
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L)
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI : T2Space (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
        realification_moduleTopology_t2 N.basis
      ∃ S : N.Niltest (fun _ : U => 1), S.normBound = 1 ∧ S.ComplexityLE ((p + C) ^ C) ∧
        ∀ u : U → ℤ, ∀ β : Fin m → ℤ,
          (∀ i, |eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)| ≤ 1 / 2) →
          S.eval u =
            ((Ψ.value (fun i => eval (fun j => (u j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
              (Real.fourierChar (eval (fun j => ((Sum.elim u β j : ℤ) : ℝ)) F) : ℂ)) *
                R.eval u := by
  obtain ⟨a, ha, hmajor⟩ := exists_majorTranslation_degree_reduced_niltest d
  obtain ⟨C, hC, hbudget⟩ := exists_majorTranslationPartnerBudget_bound a
  refine ⟨C, hC, ?_⟩
  intro U L _ _ _ m t e w hw hwd _ _ _ _ _ _ _ _ _ D htd R hd Ψ F hF A hA p
    hp hdim hΨ hR hcap
  let N := majorTranslationPartnerModel w d hw hwd D htd
  let : FiniteDimensional ℚ (PairAlgebra (weightedSubalgebra w d) L) :=
    N.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] PairAlgebra (weightedSubalgebra w d) L) :=
    realification_moduleTopology_t2 N.basis
  obtain ⟨V, hVnorm, hV, _, hVeval⟩ := hmajor w hw hwd hd Ψ F hF A hA hp hdim hΨ
  let q : ℝ := (p + a) ^ a + raisedNiltestBudget p + 2
  have hraise : 0 ≤ raisedNiltestBudget p := hp.trans (le_raisedNiltestBudget p)
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hVq : V.ComplexityLE q := hV.mono (by dsimp [q]; linarith)
  have hRq : (R.raiseStep htd).ComplexityLE q :=
    (R.raiseStep_complexity htd hp hR).mono (by dsimp [q]; linarith)
  let models := pairModels (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd)
  let tests := pairTests (weightedTranslationNilmanifold w d hw hwd) (D.raiseStep htd)
    V (R.raiseStep htd)
  have htests : ∀ i, (tests i).ComplexityLE q :=
    pairTests_complexity _ _ V (R.raiseStep htd) hVq hRq
  have hcaps : ∀ i, (tests i).normBound ≤ 1 := by
    intro i
    cases i
    · change R.normBound ≤ 1
      exact_mod_cast hcap
    · change V.normBound ≤ 1
      exact hVnorm.le
  have hcard : (Fintype.card Bool : ℝ) ≤ q := by simpa using hq
  let S := unitBoundedPiNiltest models tests (by linarith : 0 ≤ q) hcard htests hcaps
  refine ⟨S, rfl, ?_, ?_⟩
  · exact (unitBoundedPiNiltest_complexity models tests (by linarith : 0 ≤ q)
      hcard htests hcaps).mono (hbudget p hp)
  · intro u β hβ
    change (unitBoundedPiNiltest models tests _ _ _ _).eval u = _
    rw [unitBoundedPiNiltest_eval, Fintype.prod_bool]
    change V.eval u * (R.raiseStep htd).eval u = _
    rw [hVeval u β hβ, R.raiseStep_eval]

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorPhaseVectorDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

def MajorPhaseDetectedConclusion {m : ℕ} {X L : Type}
    [Fintype X] [LieRing L] [LieAlgebra ℚ L]
    (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (N : X → ℕ) (B : ℝ) : Prop :=
  let w := lowTaggedWeight J d
  ∃ (fast : LieSubalgebra ℚ (weightedSubalgebra w d))
    (g : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → weightedSubalgebra w d)
    (S : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (R : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℚ) (q : ℕ),
    (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L) : ℝ) ≤ B ∧
    Submodule.span ℚ (Set.range g) = fast.toSubmodule ∧
    BasisGradedSubmodule (weightedBasis w d (lowTaggedWeight_pos J d))
      (weightedBasisGrade w d) fast.toSubmodule ∧
    (∀ j i, rationalLogHeight ((weightedBasis w d (lowTaggedWeight_pos J d)).repr (g j) i) ≤ B) ∧
    BasisGradedSubmodule (Pi.basisFun ℝ _) w ((fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
    (∀ h, lowTaggedRetained J d U h ≤ (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) ∧
    realPolynomialMass S ≤ Real.exp B ∧
    (∀ α, |S.coeff α| ≤ Real.exp B) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp B ∧
    (fun α => R.coeff α) ∈ denominatorGrid q ∧
    (∀ α, (R.coeff α).den ≤ q) ∧
    S ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) w) d ∧
    R ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) w) d ∧
    ∀ (u : X → ℝ) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ),
      z ∈ (fast.toSubmodule.baseChange ℝ).map
        (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype)) →
      MvPolynomial.eval (Sum.elim u z)
          (weightedHomogeneousComponent (Sum.elim (fun _ : X => 1) w) d F) =
        MvPolynomial.eval (Sum.elim (fun i => u i / (N i : ℝ))
          (fun j => z j - MvPolynomial.eval u
            (majorTranslationTopCoordinates w
              (fun i => lowTaggedPolynomial J d poly i - MvPolynomial.C (c i)) j))) S +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim u z) R

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module RationalFilteredNilmanifold PolynomialTranslationLie

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)] (d : ℕ)

noncomputable def majorPhaseTaggedGenerators {A : Type*}
    (g : A → weightedSubalgebra (lowTaggedWeight J d) d)
    (j : Fin m) (hj : j.val + 1 ≤ d) (a : A) (i : J j) : ℚ :=
  (g a).val.base (lowTaggedSlot J d j hj i)

 theorem majorPhaseTaggedGenerators_span {A : Type*}
    (fast : LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J d) d))
    (g : A → weightedSubalgebra (lowTaggedWeight J d) d)
    (hg : Submodule.span ℚ (Set.range g) = fast.toSubmodule)
    (hgraded : BasisGradedSubmodule
      (weightedBasis (lowTaggedWeight J d) d (lowTaggedWeight_pos J d))
      (weightedBasisGrade (lowTaggedWeight J d) d) fast.toSubmodule)
    (j : Fin m) (hj : j.val + 1 ≤ d) :
    lowTaggedSubspaceFamily J d
      ((fast.toSubmodule.baseChange ℝ).map
        (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype))) j =
      Submodule.span ℝ (Set.range (fun a i => (majorPhaseTaggedGenerators J d g j hj a i : ℝ))) := by
  have hK := weightedTranslationBase_real_image_graded (lowTaggedWeight J d) d
    (lowTaggedWeight_pos J d) fast.toSubmodule hgraded g hg
  have hspan := realifyCoordinateMap_image_eq_span fast.toSubmodule g hg
    (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype)
  rw [hspan] at hK ⊢
  exact lowTaggedSubspaceFamily_span J d _ hK j hj

 theorem majorPhaseTaggedGenerators_logHeight {A : Type*}
    (g : A → weightedSubalgebra (lowTaggedWeight J d) d) {B : ℝ}
    (hheight : ∀ a i, rationalLogHeight
      ((weightedBasis (lowTaggedWeight J d) d (lowTaggedWeight_pos J d)).repr (g a) i) ≤ B)
    (j : Fin m) (hj : j.val + 1 ≤ d) (a : A) (i : J j) :
    rationalLogHeight (majorPhaseTaggedGenerators J d g j hj a i) ≤ B := by
  have h := hheight a (Sum.inl (lowTaggedSlot J d j hj i))
  simpa only [weightedBasis_repr_inl, majorPhaseTaggedGenerators] using h

theorem majorPhaseTaggedGenerators_mem_iff {A : Type*}
    (fast : LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J d) d))
    (g : A → weightedSubalgebra (lowTaggedWeight J d) d)
    (hg : Submodule.span ℚ (Set.range g) = fast.toSubmodule)
    (hgraded : BasisGradedSubmodule
      (weightedBasis (lowTaggedWeight J d) d (lowTaggedWeight_pos J d))
      (weightedBasisGrade (lowTaggedWeight J d) d) fast.toSubmodule)
    (x : ∀ j, J j → ℝ) :
    lowTaggedCoordinates J d x ∈ (fast.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype)) ↔
      ∀ j (hj : j.val + 1 ≤ d), x j ∈
        Submodule.span ℝ (Set.range (fun a i => (majorPhaseTaggedGenerators J d g j hj a i : ℝ))) := by
  have hK := weightedTranslationBase_real_image_graded (lowTaggedWeight J d) d
    (lowTaggedWeight_pos J d) fast.toSubmodule hgraded g hg
  rw [lowTaggedCoordinates_mem_iff_low J d _ hK x]
  constructor
  · intro hx j hj
    rw [← majorPhaseTaggedGenerators_span J d fast g hg hgraded j hj]
    exact hx j hj
  · intro hx j hj
    rw [majorPhaseTaggedGenerators_span J d fast g hg hgraded j hj]
    exact hx j hj

theorem MajorPhaseDetectedConclusion.exists_tagged_generators
    {X L : Type} [Fintype X] [LieRing L] [LieAlgebra ℚ L]
    (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (N : X → ℕ) (B : ℝ)
    (h : MajorPhaseDetectedConclusion (L := L) J d U poly c F N B) :
    ∃ (n : ℕ) (V : ∀ j, Submodule ℝ (J j → ℝ))
      (v : ∀ j : Fin m, j.val + 1 ≤ d → Fin n → J j → ℚ),
      (n : ℝ) ≤ B ∧ (∀ j, U j ≤ V j) ∧
      (∀ j (hj : j.val + 1 ≤ d), V j =
        Submodule.span ℝ (Set.range (fun a i => (v j hj a i : ℝ)))) ∧
      (∀ j (hj : j.val + 1 ≤ d) a i, rationalLogHeight (v j hj a i) ≤ B) ∧
      ∀ j, d < j.val + 1 → V j = ⊤ := by
  obtain ⟨fast, g, S, R, q, hn, hg, hgraded, hheight, hKgraded, hret, _⟩ := h
  let K := (fast.toSubmodule.baseChange ℝ).map
    (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype))
  refine ⟨_, lowTaggedSubspaceFamily J d K, majorPhaseTaggedGenerators J d g, hn,
    le_lowTaggedSubspaceFamily J d U K hret, ?_, ?_, ?_⟩
  · exact majorPhaseTaggedGenerators_span J d fast g hg hgraded
  · exact majorPhaseTaggedGenerators_logHeight J d g hheight
  · exact lowTaggedSubspaceFamily_of_high J d K

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module PolynomialTranslationLie RationalFilteredNilmanifold
open scoped BigOperators TensorProduct

variable {m : ℕ} {X L : Type} [Fintype X] [LieRing L] [LieAlgebra ℚ L]
variable (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)

noncomputable def majorPhaseDetectedRealBase
    (fast : LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J d) d)) :
    Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) :=
  (fast.toSubmodule.baseChange ℝ).map
    (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype))

variable {η V : Type*} [Fintype η] [AddCommGroup V] [Module ℚ V] [Module ℝ V]
  [IsScalarTower ℚ ℝ V]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
variable (N : X → ℕ) (B : ℝ) (eV : Basis η ℝ V)
variable (p : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℚ V)

def MajorPhaseVectorDetectedConclusion : Prop :=
  let w := lowTaggedWeight J d
  let wt := Sum.elim (fun _ : X => 1) w
  ∃ (fast : η → LieSubalgebra ℚ (weightedSubalgebra w d))
    (g : η → Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L)) → weightedSubalgebra w d)
    (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℚ V) (q : ℕ),
    (∀ i, (finrank ℚ (PairAlgebra (weightedSubalgebra w d) L) : ℝ) ≤ B ∧
      Submodule.span ℚ (Set.range (g i)) = (fast i).toSubmodule ∧
      BasisGradedSubmodule (weightedBasis w d (lowTaggedWeight_pos J d))
        (weightedBasisGrade w d) (fast i).toSubmodule ∧
      ∀ j a, rationalLogHeight ((weightedBasis w d (lowTaggedWeight_pos J d)).repr (g i j) a) ≤ B) ∧
    (∀ i, BasisGradedSubmodule (Pi.basisFun ℝ _) w (majorPhaseDetectedRealBase J d (fast i))) ∧
    (∀ i h, lowTaggedRetained J d U h ≤ majorPhaseDetectedRealBase J d (fast i)) ∧
    (∀ i, realPolynomialMass (coordinate (eV.coord i).toAddMonoidHom slow) ≤ Real.exp B) ∧
    (∀ i α, |eV.coord i (coefficients slow α)| ≤ Real.exp B) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * B) ∧
    (∀ i, realPolynomialCoefficientGrid q (coordinate (eV.coord i).toAddMonoidHom rat)) ∧
    (∀ i, coordinate (eV.coord i).toAddMonoidHom slow ∈ weightedSupportLE wt d) ∧
    (∀ i, coordinate (eV.coord i).toAddMonoidHom rat ∈ weightedSupportLE wt d) ∧
    ∀ (u : X → ℝ) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ),
      (∀ i, z ∈ majorPhaseDetectedRealBase J d (fast i)) →
      eval₂ (Sum.elim u z) p =
        eval₂ (Sum.elim u z) (realChartSubstitute
          (normalizedRealPolynomialChart (fun i => (N i : ℝ))
            (majorTranslationTopCoordinates w
              (fun i => lowTaggedPolynomial J d poly i - MvPolynomial.C (c i)))) slow) +
        eval₂ (Sum.elim u z) rat

theorem majorPhaseVectorDetectedConclusion_of_coordinates
    (hp : ∀ α, Finsupp.weight (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) α ≠ d →
      coefficients p α = 0)
    (hscalar : ∀ i, MajorPhaseDetectedConclusion (L := L) J d U poly c
      (coordinate (eV.coord i).toAddMonoidHom p) N B) :
    MajorPhaseVectorDetectedConclusion (L := L) J d U poly c N B eV p := by
  classical
  simp only [MajorPhaseDetectedConclusion] at hscalar
  choose fast g S Q q hdim hspan hgrade hheight hbase hretain hmass hcoeff
    hq hqB hgrid hden hS hQ hvalue using hscalar
  let slow := ofCoordinates (R := ℚ) eV S
  let rat := ofCoordinates (R := ℚ) eV (fun i => MvPolynomial.map (algebraMap ℚ ℝ) (Q i))
  refine ⟨fast, g, slow, rat, ∏ i, q i,
    (fun i => ⟨hdim i, hspan i, hgrade i, hheight i⟩), hbase, hretain, ?_, ?_,
    majorPhaseCoordinateDenominator_pos q hq,
    majorPhaseCoordinateDenominator_le_exp q B hqB, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [slow, coordinate_ofCoordinates] using hmass i
  · intro i α
    have h := congrArg (fun polynomial : MvPolynomial _ _ => polynomial.coeff α)
      (coordinate_ofCoordinates (R := ℚ) eV S i)
    rw [coeff_coordinate] at h
    exact h ▸ hcoeff i α
  · intro i
    dsimp only [rat]
    rw [coordinate_ofCoordinates]
    exact (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr
      (majorPhaseCoordinateDenominator_grid q Q hgrid i)
  · intro i
    simpa only [slow, coordinate_ofCoordinates] using hS i
  · intro i
    dsimp only [rat]
    rw [coordinate_ofCoordinates]
    intro α hα
    apply hQ i
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    apply MvPolynomial.mem_support_iff.mp hα
    change (Q i).coeff α = 0 at hz
    change (MvPolynomial.map (algebraMap ℚ ℝ) (Q i)).coeff α = 0
    rw [MvPolynomial.coeff_map, hz, map_zero]
  · intro u z hz
    rw [eval₂_normalizedRealPolynomialChart]
    apply eV.equivFun.injective
    funext i
    change eV.coord i (eval₂ (Sum.elim u z) p) = eV.coord i (_ + _)
    rw [map_add, coordinate_eval₂, coordinate_eval₂, coordinate_eval₂]
    simp only [slow, rat, coordinate_ofCoordinates, MvPolynomial.eval_map]
    have hhom : (coordinate (eV.coord i).toAddMonoidHom p).IsWeightedHomogeneous
        (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d := by
      intro α hα
      by_contra hweight
      apply hα
      rw [coeff_coordinate, hp α hweight, map_zero]
    simpa only [weightedHomogeneousComponent_eq_self hhom] using hvalue i u z (hz i)

omit [Fintype X] in

theorem majorPhaseVectorDetectedConclusion_grade_data
    (h : MajorPhaseVectorDetectedConclusion (L := L) J d U poly c N B eV p) :
    ∃ (K : η → Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
      (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℚ V) (q : ℕ),
      (∀ i, BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d) (K i)) ∧
      (∀ i h, lowTaggedRetained J d U h ≤ K i) ∧
      (∀ i α, |eV.coord i (coefficients slow α)| ≤ Real.exp B) ∧
      0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * B) ∧
      (∀ i, realPolynomialCoefficientGrid q (coordinate (eV.coord i).toAddMonoidHom rat)) ∧
      (∀ i, coordinate (eV.coord i).toAddMonoidHom slow ∈
        weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d) ∧
      (∀ i, coordinate (eV.coord i).toAddMonoidHom rat ∈
        weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d) ∧
      ∀ (u : X → ℝ) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ),
        (∀ i, z ∈ K i) →
        eval₂ (Sum.elim u z) p =
          eval₂ (Sum.elim u z) (realChartSubstitute
            (normalizedRealPolynomialChart (fun i => (N i : ℝ))
              (majorTranslationTopCoordinates (lowTaggedWeight J d)
                (fun i => lowTaggedPolynomial J d poly i - MvPolynomial.C (c i)))) slow) +
          eval₂ (Sum.elim u z) rat := by
  obtain ⟨fast, g, slow, rat, q, _, hgrade, hretain, _, hcoeff, hq, hqB,
    hgrid, hslow, hrat, hvalue⟩ := h
  exact ⟨fun i => majorPhaseDetectedRealBase J d (fast i), slow, rat, q,
    hgrade, hretain, hcoeff, hq, hqB, hgrid, hslow, hrat, hvalue⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSymbolBasisIndependence
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.NilpotentLieFiltration
open Module
open scoped TensorProduct

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)
  (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (c : Basis κ ℚ L) (ν : κ → ℕ)
  (hC : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
  (w : σ → ℕ)

theorem realPolynomialSymbolMap_basis_independent
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolMap b ω hF w p = F.realPolynomialSymbolMap c ν hC w p := by
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  change F.realSymbolOfPolynomial b ω hF w (F.realAdaptedPolynomialMap w x) =
    F.realSymbolOfPolynomial c ν hC w (F.realAdaptedPolynomialMap w x)
  rw [F.realSymbolOfPolynomial_realAdaptedPolynomialMap,
    F.realSymbolOfPolynomial_realAdaptedPolynomialMap]

theorem realPolynomialSymbolHom_basis_independent
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialSymbolHom b ω hF w g = F.realPolynomialSymbolHom c ν hC w g := by
  apply NilpotentLieBCHGroup.ext
  exact F.realPolynomialSymbolMap_basis_independent b ω hF c ν hC w g.coord

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold
open Module

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e : ℕ} {σ ι κ : Type*} {w : σ → ℕ}

theorem pairOrbitSymbol_basis_independent
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (c : Basis κ ℚ (PairAlgebra L M)) (ν : κ → ℕ)
    (hC : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (c '' {i | k ≤ ν i})) :
    pairOrbitSymbol D E p q b ω hF = pairOrbitSymbol D E p q c ν hC :=
  (pi (pairModels D E)).filtration.realPolynomialSymbolHom_basis_independent
    b ω hF c ν hC w _

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end


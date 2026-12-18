import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CenteredRamanujanKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseResidueMatrix.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def sparseResidueMatrix {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (u v : ℂ) : Option (ZMod p) → Option (ZMod p) → ℂ :=
  finiteBlockMatrix (polydiscSparseScalar S E (u + v) (u * v))
    (polydiscSparseSide (Finset.univ \ S) S E (conj (u + v)) (conj (u * v)))
    (polydiscSparseSide S (Finset.univ \ S) E (u + v) (u * v))
    (polydiscLowerLinearMap S (Finset.univ \ S) E (u + v) (u * v))

noncomputable def residuePointCoordinates {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (a : ZMod p) : Option (ZMod p) → ℂ
  | none => 1
  | some x => centeredSupportProjection S (residuePointVector a) x

theorem sparseResidueMatrix_energy_le {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hp : (100 : ℝ) ≤ p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ ε ^ 2)
    (u v : ℂ) (hu : ‖u‖ ≤ 103 / 100) (hv : ‖v‖ ≤ 103 / 100)
    (f : Option (ZMod p) → ℂ) :
    let E := largeTransformSpectrum (normalizedResidueTransform S)
    (∑ x, ‖∑ y, sparseResidueMatrix S E u v x y * f y‖ ^ 2) ≤
      (1 + 3 / (p : ℝ)) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  intro E
  rw [sparseResidueMatrix, finiteBlockMatrix_energy]
  simp only [polydiscLowerLinearMap_apply]
  have hh := local_sparse_polydisc S hS hSp hp hlo hhi ε hε hεsmall hL1 u v hu hv
    (f none) (fun y => f (some y))
  simpa only [Fintype.sum_option, ← residueVectorNorm_sq] using hh

theorem sparseResidueMatrix_point_identity {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (a b : ZMod p) (ha : a ∈ S) (hb : b ∈ Finset.univ \ S)
    (u v : ℂ) :
    (∑ x, conj (residuePointCoordinates S a x) *
      ∑ y, sparseResidueMatrix S E u v x y * residuePointCoordinates (Finset.univ \ S) b y) =
      (1 + u * localSparseKernel E (a - b)) * (1 + v * localSparseKernel E (a - b)) := by
  rw [sparseResidueMatrix, Fintype.sum_option, finiteBlockMatrix_apply_none]
  simp only [residuePointCoordinates, map_one, one_mul, mul_one]
  simp_rw [finiteBlockMatrix_apply_some, polydiscLowerLinearMap_apply]
  simp only [one_mul, mul_add, Finset.sum_add_distrib]
  linear_combination (polynomial_kernel_coordinate_identity S E a b ha hb u v).symm

theorem sparseResidueMatrix_contraction {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hp : (100 : ℝ) ≤ p)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity S) (hhi : residueDensity S ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ ε ^ 2)
    (f : Option (ZMod p) → ℂ) :
    let E := largeTransformSpectrum (normalizedResidueTransform S)
    let U := sparseKernelUnitFactor p ((E.card : ℝ) / p)
    (∑ x, ‖∑ y, sparseResidueMatrix S E 1 1 x y * f y‖ ^ 2) ≤
      (U * (1 - (8 / 5) / p)) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  intro E U
  rw [sparseResidueMatrix, finiteBlockMatrix_energy]
  simp only [polydiscLowerLinearMap_apply]
  have hh := (local_sparse_kernel_contraction S hS hSp hp hlo hhi ε hε hεsmall hL1).2.2
    (f none) (fun y => f (some y))
  simpa only [polydiscSparseScalar, polydiscSparseSide, polydiscSparseLower,
    one_add_one_eq_two, one_mul, map_ofNat, map_one, localSparseScalar, localSparseSide,
    localSparseLower, Fintype.sum_option, ← residueVectorNorm_sq] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseMatrixPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem sparseResidueMatrix_polynomial {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (u v : ℂ) (x y : Option (ZMod p)) :
    sparseResidueMatrix S E u v x y =
      sparseResidueMatrix S E 0 0 x y +
      u * (sparseResidueMatrix S E 1 0 x y - sparseResidueMatrix S E 0 0 x y) +
      v * (sparseResidueMatrix S E 0 1 x y - sparseResidueMatrix S E 0 0 x y) +
      u * v * (sparseResidueMatrix S E 1 1 x y - sparseResidueMatrix S E 1 0 x y -
        sparseResidueMatrix S E 0 1 x y + sparseResidueMatrix S E 0 0 x y) := by
  cases x <;> cases y <;>
    simp only [sparseResidueMatrix, finiteBlockMatrix, polydiscLowerLinearMap_apply,
      polydiscSparseScalar, polydiscSparseSide, polydiscSparseLower, map_add, map_mul,
      starRingEnd_apply, star_star, map_one, map_zero] <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTensorKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def sparseTensorKernel {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (u v : ℂ) :
    (∀ i, Option (ZMod (p i))) → (∀ i, Option (ZMod (p i))) → ℂ :=
  finiteTensorKernel (fun i => sparseResidueMatrix (S i)
    (largeTransformSpectrum (normalizedResidueTransform (S i))) u v)

theorem product_one_add_le_exp_sum {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ 1 + a i) :
    (∏ i, (1 + a i)) ≤ Real.exp (∑ i, a i) := by
  calc
    _ ≤ ∏ i, Real.exp (a i) := Finset.prod_le_prod₀ (by intro i _; exact ha i)
      (by intro i _; linarith [Real.add_one_le_exp (a i)])
    _ = _ := (Real.exp_sum _ _).symm

theorem sparseTensorKernel_energy_le {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (u v : ℂ) (hu : ‖u‖ ≤ 103 / 100) (hv : ‖v‖ ≤ 103 / 100)
    (f : (∀ i, Option (ZMod (p i))) → ℂ) :
    (∑ x, ‖∑ y, sparseTensorKernel p S u v x y * f y‖ ^ 2) ≤
      Real.exp (3 * ∑ i, (p i : ℝ)⁻¹) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  have hlocal := fun i => sparseResidueMatrix_energy_le (S i) (hS i) (hSp i) (hp i)
    (hlo i) (hhi i) ε hε hεsmall (hL1 i) u v hu hv
  have ht := finiteTensorKernel_energy_le (fun i => Option (ZMod (p i)))
    (fun i => Option (ZMod (p i))) _ (fun i => 1 + 3 / (p i : ℝ)) hlocal f
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (by intro y _; positivity))
  have hprod := product_one_add_le_exp_sum (fun i => 3 / (p i : ℝ))
    (by intro i; positivity)
  rw [show (∑ i, 3 / (p i : ℝ)) = 3 * ∑ i, (p i : ℝ)⁻¹ by
    simp only [div_eq_mul_inv, Finset.mul_sum]] at hprod
  exact pow_le_pow_left₀ (Finset.prod_nonneg (by intro i _; positivity)) hprod 2

theorem sparseTensorKernel_contraction {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (f : (∀ i, Option (ZMod (p i))) → ℂ) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    (∑ x, ‖∑ y, sparseTensorKernel p S 1 1 x y * f y‖ ^ 2) ≤
      (U * Real.exp (-(8 / 5) * ∑ i, (p i : ℝ)⁻¹)) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
  intro U
  let a : Fin n → ℝ := fun i => sparseKernelUnitFactor (p i)
    (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
  have ha (i) : 0 < a i :=
    (local_sparse_kernel_contraction (S i) (hS i) (hSp i) (hp i) (hlo i) (hhi i)
      ε hε hεsmall (hL1 i)).1
  have hd (i) : 0 ≤ 1 - (8 / 5) / (p i : ℝ) := by
    have hpos : (0 : ℝ) < p i := lt_of_lt_of_le (by norm_num) (hp i)
    have hh : (8 / 5 : ℝ) / p i ≤ 1 := (div_le_one hpos).mpr (by linarith [hp i])
    linarith
  have ht := finiteTensorKernel_energy_le (fun i => Option (ZMod (p i)))
    (fun i => Option (ZMod (p i))) _ (fun i => a i * (1 - (8 / 5) / (p i : ℝ)))
    (fun i => sparseResidueMatrix_contraction (S i) (hS i) (hSp i) (hp i)
      (hlo i) (hhi i) ε hε hεsmall (hL1 i)) f
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (by intro y _; positivity))
  apply pow_le_pow_left₀ (Finset.prod_nonneg (by intro i _; exact mul_nonneg (ha i).le (hd i)))
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (by intro i _; exact (ha i).le))
  have he := product_one_add_le_exp_sum (fun i => -(8 / 5) / (p i : ℝ))
    (by intro i; simpa only [neg_div, sub_eq_add_neg] using hd i)
  simpa only [neg_div, ← sub_eq_add_neg, div_eq_mul_inv, neg_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum] using he

theorem sparseTensorKernel_point_identity {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (a b : ∀ i, ZMod (p i))
    (ha : ∀ i, a i ∈ S i) (hb : ∀ i, b i ∈ Finset.univ \ S i) (u v : ℂ) :
    (∑ x, conj (∏ i, residuePointCoordinates (S i) (a i) (x i)) *
      ∑ y, sparseTensorKernel p S u v x y *
        ∏ i, residuePointCoordinates (Finset.univ \ S i) (b i) (y i)) =
      ∏ i, (1 + u * localSparseKernel
        (largeTransformSpectrum (normalizedResidueTransform (S i))) (a i - b i)) *
        (1 + v * localSparseKernel
          (largeTransformSpectrum (normalizedResidueTransform (S i))) (a i - b i)) := by
  have he := @finiteTensorKernel_pairing (Fin n) inferInstance
    (fun i => Option (ZMod (p i))) (fun i => Option (ZMod (p i))) inferInstance inferInstance
    (fun (i : Fin n) => sparseResidueMatrix (S i)
      (largeTransformSpectrum (normalizedResidueTransform (S i))) u v)
    (fun (i : Fin n) => residuePointCoordinates (S i) (a i))
    (fun (i : Fin n) => residuePointCoordinates (Finset.univ \ S i) (b i))
  unfold sparseTensorKernel
  have hp := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun (i : Fin n) _ => sparseResidueMatrix_point_identity (S i)
      (largeTransformSpectrum (normalizedResidueTransform (S i)))
      (a i) (b i) (ha i) (hb i) u v)
  convert he.trans hp using 1
  apply Finset.sum_congr
  · ext x
    simp
  · intro x _
    congr 1
    apply Finset.sum_congr
    · ext y
      simp
    · intro y _
      rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTensorPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def localSparseCoefficient {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (b : Bool × Bool) (x y : Option (ZMod p)) : ℂ :=
  match b with
  | (false, false) => sparseResidueMatrix S E 0 0 x y
  | (true, false) => sparseResidueMatrix S E 1 0 x y - sparseResidueMatrix S E 0 0 x y
  | (false, true) => sparseResidueMatrix S E 0 1 x y - sparseResidueMatrix S E 0 0 x y
  | (true, true) => sparseResidueMatrix S E 1 1 x y - sparseResidueMatrix S E 1 0 x y -
      sparseResidueMatrix S E 0 1 x y + sparseResidueMatrix S E 0 0 x y

noncomputable def sparseTensorCoefficient {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (j k : ℕ) :
    (∀ i, Option (ZMod (p i))) → (∀ i, Option (ZMod (p i))) → ℂ :=
  cubeCoefficient (fun t => fun x y => ∏ i, localSparseCoefficient (S i)
    (largeTransformSpectrum (normalizedResidueTransform (S i))) (t i) (x i) (y i)) j k

theorem sparseTensorKernel_polynomial {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (u v : ℂ) :
    sparseTensorKernel p S u v = finitePolynomial₂ (sparseTensorCoefficient p S) (n + 1) u v := by
  funext x y
  have he := bilinear_product_expansion
    (fun i b => localSparseCoefficient (S i)
      (largeTransformSpectrum (normalizedResidueTransform (S i))) b (x i) (y i)) u v
  change (∏ i, sparseResidueMatrix (S i)
    (largeTransformSpectrum (normalizedResidueTransform (S i))) u v (x i) (y i)) = _
  have hl (i : Fin n) : sparseResidueMatrix (S i)
      (largeTransformSpectrum (normalizedResidueTransform (S i))) u v (x i) (y i) =
      localSparseCoefficient (S i) _ (false, false) (x i) (y i) +
      u * localSparseCoefficient (S i) _ (true, false) (x i) (y i) +
      v * localSparseCoefficient (S i) _ (false, true) (x i) (y i) +
      u * v * localSparseCoefficient (S i) _ (true, true) (x i) (y i) :=
    sparseResidueMatrix_polynomial (S i)
      (largeTransformSpectrum (normalizedResidueTransform (S i))) u v (x i) (y i)
  calc
    _ = _ := Finset.prod_congr rfl (fun i _ => hl i)
    _ = _ := by
      simpa only [sparseTensorCoefficient, finitePolynomial₂, finitePolynomial,
        cubeCoefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he

theorem finiteKernelOperator_polynomial {α β : Type*} [Fintype α] [Fintype β]
    (c : ℕ → ℕ → α → β → ℂ) (N : ℕ) (u v : ℂ) :
    finiteKernelOperator (finitePolynomial₂ c N u v) =
      finitePolynomial₂ (fun i j => finiteKernelOperator (c i j)) N u v := by
  let L := (finiteKernelOperatorLinearMap :
    (α → β → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ α))
  change L (finitePolynomial₂ c N u v) = _
  simp only [finitePolynomial₂, finitePolynomial, map_sum, map_smul]
  rfl

theorem sparseTensorOperator_polynomial {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (u v : ℂ) :
    finiteKernelOperator (sparseTensorKernel p S u v) =
      finitePolynomial₂ (fun i j => finiteKernelOperator (sparseTensorCoefficient p S i j))
        (n + 1) u v := by
  rw [sparseTensorKernel_polynomial, finiteKernelOperator_polynomial]


theorem sparseTensorOperator_truncation_error {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (K : ℕ) :
    ‖finiteKernelOperator (sparseTensorKernel p S 1 1) -
      rectangularPolynomialSum (fun i j => finiteKernelOperator (sparseTensorCoefficient p S i j))
        (n + 1) K‖ ≤
      2 * Real.exp (3 * ∑ i, (p i : ℝ)⁻¹) * (100 / 103 : ℝ) ^ (K + 1) /
        (1 - 100 / 103) ^ 2 := by
  rw [sparseTensorOperator_polynomial]
  have hbound (u v : ℂ) (hu : ‖u‖ = 103 / 100) (hv : ‖v‖ = 103 / 100) :
      ‖finitePolynomial₂ (fun i j => finiteKernelOperator (sparseTensorCoefficient p S i j))
        (n + 1) u v‖ ≤ Real.exp (3 * ∑ i, (p i : ℝ)⁻¹) := by
    rw [← sparseTensorOperator_polynomial]
    apply finiteKernelOperator_norm_le _ _ (Real.exp_pos _).le
    exact sparseTensorKernel_energy_le p S hS hSp hp hlo hhi ε hε hεsmall hL1 u v hu.le hv.le
  have ht := finitePolynomial₂_truncation_error
    (fun i j => finiteKernelOperator (sparseTensorCoefficient p S i j))
    (103 / 100) _ (by norm_num) (Real.exp_pos _).le hbound K
  simpa only [show (103 / 100 : ℝ)⁻¹ = 100 / 103 by norm_num] using ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTensorModes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def centeredCoordinateSupport {n : ℕ} {p : Fin n → ℕ}
    (x : ∀ i, Option (ZMod (p i))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ none)

theorem localSparseCoefficient_constant {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (x y : Option (ZMod p)) :
    localSparseCoefficient S E (false, false) x y =
      if x = none ∧ y = none then 1 else 0 := by
  cases x <;> cases y <;>
    simp [localSparseCoefficient, sparseResidueMatrix, finiteBlockMatrix,
      polydiscSparseScalar, polydiscSparseSide, polydiscLowerLinearMap,
      residueLowerLinearMap]


theorem sparseTensorCoefficient_mode_support {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (j k : ℕ)
    (x y : ∀ i, Option (ZMod (p i)))
    (h : j + k < (centeredCoordinateSupport x).card ∨
      j + k < (centeredCoordinateSupport y).card) :
    sparseTensorCoefficient p S j k x y = 0 := by
  simp only [sparseTensorCoefficient, cubeCoefficient, Finset.sum_apply]
  change cubeCoefficient (fun t => ∏ i, localSparseCoefficient (S i)
    (largeTransformSpectrum (normalizedResidueTransform (S i))) (t i) (x i) (y i)) j k = 0
  rcases h with h | h
  · apply cubeCoefficient_eq_zero_of_many_coordinates
      (fun i b => localSparseCoefficient (S i)
        (largeTransformSpectrum (normalizedResidueTransform (S i))) b (x i) (y i))
      (centeredCoordinateSupport x) _ j k h
    intro i hi
    have hx : x i ≠ none := (Finset.mem_filter.mp hi).2
    rw [localSparseCoefficient_constant]
    simp [hx]
  · apply cubeCoefficient_eq_zero_of_many_coordinates
      (fun i b => localSparseCoefficient (S i)
        (largeTransformSpectrum (normalizedResidueTransform (S i))) b (x i) (y i))
      (centeredCoordinateSupport y) _ j k h
    intro i hi
    have hy : y i ≠ none := (Finset.mem_filter.mp hi).2
    rw [localSparseCoefficient_constant]
    simp [hy]

noncomputable def truncatedSparseTensorKernel {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) :=
  rectangularPolynomialSum (sparseTensorCoefficient p S) (n + 1) K

theorem truncatedSparseTensorKernel_mode_support {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ)
    (x y : ∀ i, Option (ZMod (p i)))
    (h : 2 * K < (centeredCoordinateSupport x).card ∨
      2 * K < (centeredCoordinateSupport y).card) :
    truncatedSparseTensorKernel p S K x y = 0 := by
  simp only [truncatedSparseTensorKernel, rectangularPolynomialSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  by_cases hjk : j ≤ K ∧ k ≤ K
  · simp only [hjk]
    apply sparseTensorCoefficient_mode_support p S j k x y
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · simp only [hjk, ite_false, Pi.zero_apply]

theorem truncatedSparseTensorKernel_projected {n : ℕ}
    (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ)
    (x y : ∀ i, Option (ZMod (p i))) :
    truncatedSparseTensorKernel p S K x y =
      if (centeredCoordinateSupport x).card ≤ 2 * K ∧
        (centeredCoordinateSupport y).card ≤ 2 * K then
        truncatedSparseTensorKernel p S K x y else 0 := by
  by_cases h : (centeredCoordinateSupport x).card ≤ 2 * K ∧
      (centeredCoordinateSupport y).card ≤ 2 * K
  · simp [h]
  · simp only [h, ite_false]
    apply truncatedSparseTensorKernel_mode_support
    omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTruncatedOperator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem finiteKernelOperator_rectangular {α β : Type*} [Fintype α] [Fintype β]
    (c : ℕ → ℕ → α → β → ℂ) (N K : ℕ) :
    finiteKernelOperator (rectangularPolynomialSum c N K) =
      rectangularPolynomialSum (fun i j => finiteKernelOperator (c i j)) N K := by
  let L := (finiteKernelOperatorLinearMap :
    (α → β → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ α))
  change L (rectangularPolynomialSum c N K) = _
  unfold rectangularPolynomialSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [map_zero]
  rfl

theorem truncatedSparseTensorKernel_norm_le {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i)))
    (hS : ∀ i, (S i).Nonempty) (hSp : ∀ i, (S i).card < p i)
    (hp : ∀ i, (100 : ℝ) ≤ p i)
    (hlo : ∀ i, (1 / 3 : ℝ) ≤ residueDensity (S i))
    (hhi : ∀ i, residueDensity (S i) ≤ 2 / 3)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (K : ℕ) :
    let U := ∏ i, sparseKernelUnitFactor (p i)
      (((largeTransformSpectrum (normalizedResidueTransform (S i))).card : ℝ) / p i)
    let H := ∑ i, (p i : ℝ)⁻¹
    ‖finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ ≤
      U * Real.exp (-(8 / 5) * H) +
        2 * Real.exp (3 * H) * (100 / 103 : ℝ) ^ (K + 1) / (1 - 100 / 103) ^ 2 := by
  intro U H
  have hU : 0 < U := Finset.prod_pos (fun i _ =>
    (local_sparse_kernel_contraction (S i) (hS i) (hSp i) (hp i) (hlo i) (hhi i)
      ε hε hεsmall (hL1 i)).1)
  have hf : ‖finiteKernelOperator (sparseTensorKernel p S 1 1)‖ ≤
      U * Real.exp (-(8 / 5) * H) := by
    apply finiteKernelOperator_norm_le _ _ (mul_nonneg hU.le (Real.exp_pos _).le)
    exact sparseTensorKernel_contraction p S hS hSp hp hlo hhi ε hε hεsmall hL1
  have he := sparseTensorOperator_truncation_error p S hS hSp hp hlo hhi ε hε hεsmall hL1 K
  rw [← finiteKernelOperator_rectangular] at he
  change ‖finiteKernelOperator (sparseTensorKernel p S 1 1) -
    finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ ≤ _ at he
  calc
    _ ≤ ‖finiteKernelOperator (sparseTensorKernel p S 1 1)‖ +
        ‖finiteKernelOperator (sparseTensorKernel p S 1 1) -
          finiteKernelOperator (truncatedSparseTensorKernel p S K)‖ :=
      norm_le_insert _ _
    _ ≤ _ := add_le_add hf he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TensorUnitMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev NonzeroResidue (p : ℕ) [NeZero p] := ↥(Finset.univ.erase (0 : ZMod p))

noncomputable def tensorUnitMean {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (f : (∀ i, ZMod (p i)) → ℂ) : ℂ :=
  (∏ i, ((p i : ℂ) - 1)⁻¹) *
    ∑ x : (∀ i, NonzeroResidue (p i)), f (fun i => x i)

theorem tensorUnitMean_product {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (f : ∀ i, ZMod (p i) → ℂ) :
    tensorUnitMean p (fun x => ∏ i, f i (x i)) =
      ∏ i, ((p i : ℂ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase 0, f i x := by
  unfold tensorUnitMean
  change (∏ i, ((p i : ℂ) - 1)⁻¹) *
    (∑ x : (∀ i, NonzeroResidue (p i)), ∏ i, f i (x i)) = _
  rw [← Fintype.prod_sum (fun i (x : NonzeroResidue (p i)) => f i x)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_coe_sort]

noncomputable def tensorUnitMeanLinearMap {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)] :
    ((∀ i, ZMod (p i)) → ℂ) →ₗ[ℂ] ℂ where
  toFun := tensorUnitMean p
  map_add' f g := by simp [tensorUnitMean, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [tensorUnitMean, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem tensorUnitMean_polydisc {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : ∀ i, Finset (ZMod (p i)))
    (hE : ∀ i, 0 ∉ E i) (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : ∀ i, ((E i).card : ℝ) ≤ ε * p i)
    (u v : ℂ) (hu : ‖u‖ ≤ 103 / 100) (hv : ‖v‖ ≤ 103 / 100) :
    ‖tensorUnitMean p (fun x => ∏ i,
      (1 + u * localSparseKernel (E i) (x i)) * (1 + v * localSparseKernel (E i) (x i)))‖ ≤
        Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) := by
  rw [tensorUnitMean_product p
    (fun i x => (1 + u * localSparseKernel (E i) x) * (1 + v * localSparseKernel (E i) x)), norm_prod]
  calc
    _ ≤ ∏ i, (1 + 6 / (p i : ℝ)) := Finset.prod_le_prod₀
      (fun i _ => norm_nonneg _)
      (fun i _ => sparse_unit_polydisc_bound (E i) (hE i) (hsym i) ε hε hε1 (hc i) u v hu hv)
    _ ≤ _ := by
      have hh := product_one_add_le_exp_sum (fun i => 6 / (p i : ℝ)) (by intro i; positivity)
      simpa only [div_eq_mul_inv, ← Finset.mul_sum] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TensorUnitPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def tensorUnitCoefficient {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (E : ∀ i, Finset (ZMod (p i))) (j k : ℕ) : ℂ :=
  tensorUnitMean p (fun x =>
    elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) j *
      elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) k)

theorem tensorUnitCoefficient_polynomial {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (E : ∀ i, Finset (ZMod (p i))) (u v : ℂ) :
    finitePolynomial₂ (tensorUnitCoefficient p E) (n + 1) u v =
      tensorUnitMean p (fun x => ∏ i,
        (1 + u * localSparseKernel (E i) (x i)) * (1 + v * localSparseKernel (E i) (x i))) := by
  let C : ℕ → ℕ → (∀ i, ZMod (p i)) → ℂ := fun j k x =>
    elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) j *
      elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) k
  have hm : tensorUnitMeanLinearMap p (finitePolynomial₂ C (n + 1) u v) =
      finitePolynomial₂ (tensorUnitCoefficient p E) (n + 1) u v := by
    simp only [finitePolynomial₂, finitePolynomial, map_sum, map_smul]
    rfl
  rw [← hm]
  change tensorUnitMean p (finitePolynomial₂ C (n + 1) u v) = _
  apply congrArg (tensorUnitMean p)
  funext x
  have he := elementaryCoefficient_product (fun i => localSparseKernel (E i) (x i)) u v
  simpa only [finitePolynomial₂, finitePolynomial, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, C, Finset.prod_mul_distrib] using he

theorem tensorUnitCoefficient_truncation {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (E : ∀ i, Finset (ZMod (p i))) (K : ℕ) :
    rectangularPolynomialSum (tensorUnitCoefficient p E) (n + 1) K =
      tensorUnitMean p (fun x => elementaryTruncation
        (fun i => localSparseKernel (E i) (x i)) K ^ 2) := by
  let C : ℕ → ℕ → (∀ i, ZMod (p i)) → ℂ := fun j k x =>
    elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) j *
      elementaryCoefficient (fun i => localSparseKernel (E i) (x i)) k
  have hm : tensorUnitMeanLinearMap p (rectangularPolynomialSum C (n + 1) K) =
      rectangularPolynomialSum (tensorUnitCoefficient p E) (n + 1) K := by
    unfold rectangularPolynomialSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · rfl
    · exact map_zero _
  rw [← hm]
  change tensorUnitMean p (rectangularPolynomialSum C (n + 1) K) = _
  apply congrArg (tensorUnitMean p)
  funext x
  have he := elementaryTruncation_square (fun i => localSparseKernel (E i) (x i)) K
  simpa only [rectangularPolynomialSum, Finset.sum_apply, ite_apply, Pi.zero_apply, C] using he

theorem tensorUnitMean_truncation_error {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : ∀ i, Finset (ZMod (p i)))
    (hE : ∀ i, 0 ∉ E i) (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : ∀ i, ((E i).card : ℝ) ≤ ε * p i)
    (K : ℕ) :
    ‖tensorUnitMean p (fun x => ∏ i, (1 + localSparseKernel (E i) (x i)) ^ 2) -
      tensorUnitMean p (fun x => elementaryTruncation
        (fun i => localSparseKernel (E i) (x i)) K ^ 2)‖ ≤
        2 * Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) * (100 / 103 : ℝ) ^ (K + 1) /
          (1 - 100 / 103) ^ 2 := by
  have hb (u v : ℂ) (hu : ‖u‖ = 103 / 100) (hv : ‖v‖ = 103 / 100) :
      ‖finitePolynomial₂ (tensorUnitCoefficient p E) (n + 1) u v‖ ≤
        Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) := by
    rw [tensorUnitCoefficient_polynomial]
    exact tensorUnitMean_polydisc p E hE hsym ε hε hε1 hc u v hu.le hv.le
  have ht := finitePolynomial₂_truncation_error (tensorUnitCoefficient p E)
    (103 / 100) _ (by norm_num) (Real.exp_pos _).le hb K
  rw [tensorUnitCoefficient_polynomial, tensorUnitCoefficient_truncation] at ht
  simpa only [one_mul, ← pow_two, show (103 / 100 : ℝ)⁻¹ = 100 / 103 by norm_num] using ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseUnitMassBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem exp_neg_two_le_one_sub (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have hi : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  have hl := Real.one_sub_inv_le_log_of_pos hp
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem sparseKernelUnitFactor_upper (p e : ℝ) (hp : 1 < p) (he : 0 ≤ e) :
    sparseKernelUnitFactor p e ≤ 1 := by
  unfold sparseKernelUnitFactor
  have hn : (17 / 20 : ℝ) ^ 2 * (e - e ^ 2) - (17 / 10) * e ≤ 0 := by
    nlinarith [sq_nonneg e]
  have hh := div_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ p - 1 by linarith)
  linarith

theorem sparseKernelUnitFactor_exp_lower (p e ε : ℝ) (hp : 100 ≤ p)
    (he : 0 ≤ e) (heε : e ≤ ε) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000) :
    Real.exp (-8 * ε / p) ≤ sparseKernelUnitFactor p e := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 ≤ 4 * ε / p := by positivity
  have hx1 : 4 * ε / p ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hh := exp_neg_two_le_one_sub (4 * ε / p) hx0 hx1
  have hl := sparseKernelUnitFactor_lower p e ε (by linarith) he heε hε (by linarith)
  apply le_trans _ hl
  convert hh using 1
  congr 1
  ring

theorem sparse_unit_mass_range {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (E : ∀ i, Finset (ZMod (p i))) (hp : ∀ i, (100 : ℝ) ≤ p i)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (hc : ∀ i, ((E i).card : ℝ) ≤ ε * p i) :
    let U := ∏ i, sparseKernelUnitFactor (p i) (((E i).card : ℝ) / p i)
    Real.exp (-8 * ε * ∑ i, (p i : ℝ)⁻¹) ≤ U ∧ U ≤ 1 := by
  intro U
  have hratio (i : Fin n) : ((E i).card : ℝ) / p i ≤ ε :=
    (div_le_iff₀ (show (0 : ℝ) < p i by linarith [hp i])).mpr (hc i)
  constructor
  · have hh := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (i : Fin n) _ => (Real.exp_pos (-8 * ε / p i)).le)
      (fun (i : Fin n) _ => sparseKernelUnitFactor_exp_lower (p i) _ ε (hp i)
        (by positivity) (hratio i) hε hεsmall)
    rw [← Real.exp_sum] at hh
    simpa only [U, div_eq_mul_inv, ← Finset.mul_sum] using hh
  · apply Finset.prod_le_one₀
    · intro i _
      exact (sparseKernelUnitFactor_positive (p i) _ ε (hp i) (by positivity)
        (hratio i) hε hεsmall).le
    · intro i _
      exact sparseKernelUnitFactor_upper _ _ (by linarith [hp i]) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TensorUnitFullMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem tensorUnitMean_full_square {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : ∀ i, Finset (ZMod (p i)))
    (hE : ∀ i, 0 ∉ E i) (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i) :
    tensorUnitMean p (fun x => ∏ i, (1 + localSparseKernel (E i) (x i)) ^ 2) =
      ((∏ i, sparseKernelUnitFactor (p i) (((E i).card : ℝ) / p i) : ℝ) : ℂ) := by
  rw [tensorUnitMean_product p (fun i x => (1 + localSparseKernel (E i) x) ^ 2)]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  exact (sparseKernelUnitFactor_mean (E i) (hE i) (hsym i) (Fact.out : (p i).Prime).one_lt).symm

theorem tensorUnitMean_truncated_close {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : ∀ i, Finset (ZMod (p i)))
    (hE : ∀ i, 0 ∉ E i) (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : ∀ i, ((E i).card : ℝ) ≤ ε * p i)
    (K : ℕ) :
    ‖tensorUnitMean p (fun x => elementaryTruncation
        (fun i => localSparseKernel (E i) (x i)) K ^ 2) -
      ((∏ i, sparseKernelUnitFactor (p i) (((E i).card : ℝ) / p i) : ℝ) : ℂ)‖ ≤
        2 * Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) * (100 / 103 : ℝ) ^ (K + 1) /
          (1 - 100 / 103) ^ 2 := by
  rw [norm_sub_rev]
  rw [← tensorUnitMean_full_square p E hE hsym]
  exact tensorUnitMean_truncation_error p E hE hsym ε hε hε1 hc K

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseTruncationRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem sparse_grid_ratio_le_exp : (100 / 103 : ℝ) ≤ Real.exp (-1 / 40) := by
  have hh := Real.add_one_le_exp (-1 / 40 : ℝ)
  linarith

theorem sparse_truncation_constant_le_exp :
    (2 / (1 - 100 / 103) ^ 2 : ℝ) ≤ Real.exp 14 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 4)
    (show (11 / 4 : ℝ) ≤ Real.exp (7 / 4) by linarith [Real.add_one_le_exp (7 / 4 : ℝ)]) 8
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh ⊢
  linarith


theorem sparse_truncation_error_rate (L H : ℝ) (K : ℕ)
    (hL : 1 ≤ L) (hH : H ≤ L) (hK : 1000 * L ≤ K) :
    2 * Real.exp (6 * H) * (100 / 103 : ℝ) ^ (K + 1) / (1 - 100 / 103) ^ 2 ≤
      Real.exp (-5 * L) := by
  have hq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100 / 103) sparse_grid_ratio_le_exp (K + 1)
  rw [← Real.exp_nat_mul] at hq
  have hc := sparse_truncation_constant_le_exp
  calc
    _ = (2 / (1 - 100 / 103) ^ 2 : ℝ) * Real.exp (6 * H) * (100 / 103 : ℝ) ^ (K + 1) := by ring
    _ ≤ Real.exp 14 * Real.exp (6 * H) * Real.exp ((K + 1 : ℕ) * (-1 / 40 : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) hq (by positivity) (by positivity)
    _ = Real.exp (14 + 6 * H + (K + 1 : ℕ) * (-1 / 40 : ℝ)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-5 * L) := Real.exp_le_exp.mpr (by push_cast; linarith)

end Ostmann

end OAI

end

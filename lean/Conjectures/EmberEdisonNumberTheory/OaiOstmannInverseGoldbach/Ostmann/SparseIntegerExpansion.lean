import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CenteredRamanujanKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseProductCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePolydiscScalar.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem residueKernelScalar_sparse_norm_le {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖residueKernelScalar S (sparseAdditiveKernel E t)‖ ≤ t / p := by
  let a := residueKernelScalar S (sparseAdditiveKernel E t)
  have hreal : a = (a.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im, a] using residueKernelScalar_sparse_real S E hS hSp hE t
  have hlo := residueKernelScalar_sparse_lower S E hS hSp hE t ht
  have hhi := residueKernelScalar_sparse_re_le S E hS hSp hE t 1 ht (by norm_num; positivity)
  have hhi' : a.re ≤ 0 := by simpa only [one_pow, sub_self, mul_zero, neg_zero, zero_div] using hhi
  change ‖a‖ ≤ _
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hhi']
  change -t / p ≤ a.re at hlo
  simpa only [neg_div, neg_neg] using neg_le_neg hlo

theorem polydisc_scalar_error_bound (p ε : ℝ) (a b c d : ℂ) (hp : 0 < p)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (ha : ‖a‖ ≤ (17 / 20) / p) (hb : ‖b‖ ≤ (289 / 100) * ε / p)
    (hc : ‖c‖ ≤ 103 / 50) (hd : ‖d‖ ≤ 10609 / 10000) :
    ‖c * a + d * b‖ ≤ 2 / p := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  apply (add_le_add (mul_le_mul hc ha (norm_nonneg _) (by norm_num))
    (mul_le_mul hd hb (norm_nonneg _) (by norm_num))).trans
  apply (le_div_iff₀ hp).mpr
  have he : ((103 / 50) * ((17 / 20) / p) +
      (10609 / 10000) * ((289 / 100) * ε / p)) * p =
      (103 / 50) * (17 / 20) + (10609 / 10000) * ((289 / 100) * ε) := by
    field_simp
  rw [he]
  linarith

theorem polydisc_scalar_norm_bounds (p ε : ℝ) (a b c d : ℂ) (hp : 100 ≤ p)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000)
    (ha : ‖a‖ ≤ (17 / 20) / p) (hb : ‖b‖ ≤ (289 / 100) * ε / p)
    (hc : ‖c‖ ≤ 103 / 50) (hd : ‖d‖ ≤ 10609 / 10000) :
    (19 / 20 : ℝ) ≤ ‖1 + c * a + d * b‖ ∧ ‖1 + c * a + d * b‖ ≤ 1 + 2 / p := by
  have hp0 : 0 < p := by linarith
  have he := polydisc_scalar_error_bound p ε a b c d hp0 hε hεsmall ha hb hc hd
  have hrewrite : 1 + c * a + d * b = 1 + (c * a + d * b) := by ring
  rw [hrewrite]
  constructor
  · have hh := norm_add_le (1 + (c * a + d * b)) (-(c * a + d * b))
    simp only [add_neg_cancel_right, norm_one, norm_neg] at hh
    have hpbound : 2 / p ≤ (1 / 20 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  · exact (norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add le_rfl he)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePolydiscBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def polydiscSparseScalar {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (c d : ℂ) : ℂ :=
  1 + c * residueKernelScalar S (localSparseKernel E) +
    d * residueKernelScalar S (localSparseSquare E)

noncomputable def polydiscSparseSide {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (c d : ℂ) (x : ZMod p) : ℂ :=
  c * residueKernelSide S T (localSparseKernel E) x +
    d * residueKernelSide S T (localSparseSquare E) x

noncomputable def polydiscSparseLower {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (c d : ℂ) (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  c * residueKernelLower S T (localSparseKernel E) f x +
    d * residueKernelLower S T (localSparseSquare E) f x

theorem polydiscSparseSide_norm_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (ε : ℝ) (hε : 0 ≤ ε) (hE : (E.card : ℝ) ≤ ε * p)
    (c d : ℂ) (hc : ‖c‖ ≤ 103 / 50) (hd : ‖d‖ ≤ 10609 / 10000)
    (hproj : residueVectorNorm (centeredSupportProjection S
      (finiteSpectralProjection E (uniformResidueVector T))) ≤ 2 * ε / Real.sqrt (p : ℝ))
    (hu : residueVectorNorm (uniformResidueVector T) ≤ 2 / Real.sqrt (p : ℝ)) :
    residueVectorNorm (polydiscSparseSide S T E c d) ≤ 6 * ε / Real.sqrt (p : ℝ) := by
  apply (residueVectorNorm_add_le _ _).trans
  rw [residueVectorNorm_smul, residueVectorNorm_smul]
  let q := ε / Real.sqrt (p : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h1 : residueVectorNorm (residueKernelSide S T (localSparseKernel E)) ≤ (17 / 10) * q := by
    rw [localSparseKernel, residueKernelSide_sparse_norm]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 17 / 20)]
    apply (mul_le_mul_of_nonneg_left hproj (by norm_num : (0 : ℝ) ≤ 17 / 20)).trans_eq
    dsimp [q]
    ring
  have h2 : residueVectorNorm (residueKernelSide S T (localSparseSquare E)) ≤ (289 / 200) * q := by
    apply (residueKernelSide_square_norm_le S T E (17 / 20) ε hε hE).trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ (17 / 20) ^ 2 * ε)).trans_eq
    dsimp [q]
    ring
  have hh := add_le_add (mul_le_mul hc h1 (residueVectorNorm_nonneg _) (by norm_num))
    (mul_le_mul hd h2 (residueVectorNorm_nonneg _) (by norm_num))
  have hlast : (103 / 50) * ((17 / 10) * q) +
      (10609 / 10000) * ((289 / 200) * q) ≤ 6 * ε / Real.sqrt (p : ℝ) := by
    have he : 6 * ε / Real.sqrt (p : ℝ) = 6 * q := by dsimp [q]; ring
    rw [he]
    nlinarith only [hq]
  exact hh.trans hlast

theorem polydiscSparseLower_norm_le {p : ℕ} [NeZero p]
    (S T E : Finset (ZMod p)) (hST : Disjoint S T)
    (ε : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 1000000) (hE : (E.card : ℝ) ≤ ε * p)
    (c d : ℂ) (hc : ‖c‖ ≤ 103 / 50) (hd : ‖d‖ ≤ 10609 / 10000)
    (f : ZMod p → ℂ) :
    residueVectorNorm (polydiscSparseLower S T E c d f) ≤ (9 / 10 : ℝ) * residueVectorNorm f := by
  apply (residueVectorNorm_add_le _ _).trans
  rw [residueVectorNorm_smul, residueVectorNorm_smul]
  have h1 := residueVectorNorm_cross_kernel_le S T E hST (17 / 20) (by norm_num) f
  have h2 := residueVectorNorm_square_kernel_le S T E (17 / 20) ε hε hE f
  have hh := add_le_add (mul_le_mul hc h1 (residueVectorNorm_nonneg _) (by norm_num))
    (mul_le_mul hd h2 (residueVectorNorm_nonneg _) (by norm_num))
  have hcoef : (103 / 50) * ((17 / 20) / 2) +
      (10609 / 10000) * ((17 / 20) ^ 2 * ε) ≤ (9 / 10 : ℝ) := by linarith
  apply hh.trans
  have he : (103 / 50) * ((17 / 20 / 2) * residueVectorNorm f) +
      (10609 / 10000) * ((17 / 20) ^ 2 * ε * residueVectorNorm f) =
      ((103 / 50) * ((17 / 20) / 2) + (10609 / 10000) * ((17 / 20) ^ 2 * ε)) *
        residueVectorNorm f := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hcoef (residueVectorNorm_nonneg f)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseUnitPolydisc.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def sparseUnitPolynomial (p e : ℝ) (c d : ℂ) : ℂ :=
  1 + c * ((-(17 / 20) * e / (p - 1) : ℝ) : ℂ) +
    d * (((17 / 20) ^ 2 * (e - e ^ 2) / (p - 1) : ℝ) : ℂ)

theorem small_unit_ratio (p x ε : ℝ) (hp : 2 ≤ p) (hx : x ≤ ε) (hε : 0 ≤ ε) :
    x / (p - 1) ≤ 2 * ε / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  apply (div_le_div_iff₀ hp1 hp0).mpr
  have hh := mul_le_mul_of_nonneg_right hx hp0.le
  nlinarith [mul_nonneg hε (sub_nonneg.mpr hp)]

theorem sparseUnitPolynomial_norm_le (p e ε : ℝ) (c d : ℂ)
    (hp : 2 ≤ p) (he : 0 ≤ e) (heε : e ≤ ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : ‖c‖ ≤ 103 / 50) (hd : ‖d‖ ≤ 10609 / 10000) :
    ‖sparseUnitPolynomial p e c d‖ ≤ 1 + 6 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have he1 : e ≤ 1 := heε.trans hε1
  have hv : 0 ≤ e - e ^ 2 := by nlinarith
  have hve : e - e ^ 2 ≤ ε := by nlinarith [sq_nonneg e]
  have hr1 := small_unit_ratio p e ε hp heε hε
  have hr2 := small_unit_ratio p (e - e ^ 2) ε hp hve hε
  have h1 : ‖((-(17 / 20) * e / (p - 1) : ℝ) : ℂ)‖ ≤ (17 / 10) * ε / p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg he,
      abs_of_pos hp1]
    norm_num
    have hh := mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 17 / 20)
    convert hh using 1 <;> ring
  have h2 : ‖(((17 / 20) ^ 2 * (e - e ^ 2) / (p - 1) : ℝ) : ℂ)‖ ≤ (289 / 200) * ε / p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ (17 / 20) ^ 2)
    convert hh using 1 <;> ring
  unfold sparseUnitPolynomial
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_one, norm_mul, norm_mul]
  have hh := add_le_add (mul_le_mul hc h1 (norm_nonneg _) (by norm_num))
    (mul_le_mul hd h2 (norm_nonneg _) (by norm_num))
  have hfrac : ((103 / 50) * ((17 / 10) * ε / p) +
      (10609 / 10000) * ((289 / 200) * ε / p)) ≤ 6 / p := by
    apply (le_div_iff₀ hp0).mpr
    have heq : ((103 / 50) * ((17 / 10) * ε / p) +
        (10609 / 10000) * ((289 / 200) * ε / p)) * p =
        ((103 / 50) * (17 / 10) + (10609 / 10000) * (289 / 200)) * ε := by
      field_simp
    rw [heq]
    linarith
  linarith

theorem sparseUnitPolynomial_mean {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (hsym : ∀ b, -b ∈ E ↔ b ∈ E)
    (hp : 1 < p) (c d : ℂ) :
    sparseUnitPolynomial p ((E.card : ℝ) / p) c d =
      ((p : ℂ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase 0,
        (1 + c * localSparseKernel E x + d * localSparseSquare E x) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hc : ((Finset.univ.erase (0 : ZMod p)).card : ℂ) = (p : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  simp only [localSparseKernel, localSparseSquare]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sparseAdditiveKernel_sum_nonzero E hE, sparseAdditiveKernel_square_sum_nonzero E hsym]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc]
  unfold sparseUnitPolynomial
  push_cast
  field_simp


theorem sparse_unit_polydisc_bound {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (hsym : ∀ b, -b ∈ E ↔ b ∈ E)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hcard : (E.card : ℝ) ≤ ε * p)
    (u v : ℂ) (hu : ‖u‖ ≤ 103 / 100) (hv : ‖v‖ ≤ 103 / 100) :
    ‖((p : ℂ) - 1)⁻¹ * ∑ x ∈ Finset.univ.erase 0,
      (1 + u * localSparseKernel E x) * (1 + v * localSparseKernel E x)‖ ≤
      1 + 6 / (p : ℝ) := by
  have hpNat : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he (x : ZMod p) : (1 + u * localSparseKernel E x) * (1 + v * localSparseKernel E x) =
      1 + (u + v) * localSparseKernel E x + (u * v) * localSparseSquare E x := by
    unfold localSparseSquare
    ring
  simp_rw [he]
  rw [← sparseUnitPolynomial_mean E hE hsym hpNat]
  apply sparseUnitPolynomial_norm_le p ((E.card : ℝ) / p) ε (u + v) (u * v)
    (by exact_mod_cast (Fact.out : p.Prime).two_le) (by positivity)
    ((div_le_iff₀ hp0).mpr hcard) hε hε1
  · linarith [norm_add_le u v]
  · rw [norm_mul]
    have hh := mul_le_mul hu hv (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 103 / 100)
    norm_num at hh ⊢
    exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FiniteKernelOperator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open WithLp
open scoped Classical BigOperators

noncomputable def finiteKernelOperator {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℂ) : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ α :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem finiteKernelOperator_apply {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℂ) (f : EuclideanSpace ℂ β) (x : α) :
    finiteKernelOperator M f x = ∑ y, M x y * f y := rfl

theorem finiteKernelOperator_norm_le {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hM : ∀ f : β → ℂ, (∑ x, ‖∑ y, M x y * f y‖ ^ 2) ≤ B ^ 2 * ∑ y, ‖f y‖ ^ 2) :
    ‖finiteKernelOperator M‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg f))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [finiteKernelOperator_apply] using hM (fun y => f y)

theorem finiteKernelOperator_add {α β : Type*} [Fintype α] [Fintype β]
    (M N : α → β → ℂ) :
    finiteKernelOperator (fun x y => M x y + N x y) = finiteKernelOperator M + finiteKernelOperator N := by
  ext f x
  change (∑ y, (M x y + N x y) * f y) =
    (finiteKernelOperator M f) x + (finiteKernelOperator N f) x
  simp only [finiteKernelOperator_apply, add_mul, Finset.sum_add_distrib]

theorem finiteKernelOperator_smul {α β : Type*} [Fintype α] [Fintype β]
    (a : ℂ) (M : α → β → ℂ) :
    finiteKernelOperator (fun x y => a * M x y) = a • finiteKernelOperator M := by
  ext f x
  change (∑ y, (a * M x y) * f y) = a * (finiteKernelOperator M f) x
  simp only [finiteKernelOperator_apply, Finset.mul_sum, mul_assoc]

noncomputable def finiteKernelOperatorLinearMap {α β : Type*} [Fintype α] [Fintype β] :
    (α → β → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ α) where
  toFun := finiteKernelOperator
  map_add' M N := finiteKernelOperator_add M N
  map_smul' a M := finiteKernelOperator_smul a M

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPrimeFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem transferErrorScale_linear_bound (k j : ℕ) (d m : ℝ)
    (hj : j ≤ k) (hd : 0 ≤ d) (hm : 1 ≤ m) :
    transferErrorScale (d * m) m j ≤ ((2 : ℝ) ^ k * d + 2 * (4 : ℝ) ^ k) * m := by
  have hs : Real.sqrt m ≤ m := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have htwo : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  have hfour : (4 : ℝ) ^ j ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hj
  have hfirst := mul_le_mul_of_nonneg_right htwo (mul_nonneg hd (by linarith : 0 ≤ m))
  have hsecond := mul_le_mul hfour hs (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ 4 ^ k)
  unfold transferErrorScale
  nlinarith only [hfirst, hsecond]


theorem eventual_natural_cutoff_power_lt (k r : ℕ) (d z α c : ℝ)
    (hd : 0 ≤ d) (_hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ z * L → ∀ j ≤ k,
      (((naturalTransferCutoff (d * m) m j) ^ r : ℕ) : ℝ) <
        Real.exp (c * Real.exp (α * L)) := by
  let D := (2 : ℝ) ^ k * d + 2 * (4 : ℝ) ^ k
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb := ((isLittleO_pow_exp_pos_mul_atTop 1 hα).const_mul_left ((r : ℝ) * D * z)).bound
    (by positivity : 0 < c / 2)
  filter_upwards [hb] with L hL m hm hmL j hj
  have hlin : (r : ℝ) * D * z * L < c * Real.exp (α * L) := by
    have hh : |(r : ℝ) * D * z * L| ≤ c / 2 * Real.exp (α * L) := by
      simpa only [Real.norm_eq_abs, pow_one, abs_of_pos (Real.exp_pos _)] using hL
    have hn := le_abs_self ((r : ℝ) * D * z * L)
    nlinarith only [hh, hn, Real.exp_pos (α * L), hc]
  have hscale := transferErrorScale_linear_bound k j d m hj hd hm
  have hm' := mul_le_mul_of_nonneg_left hmL (mul_nonneg (Nat.cast_nonneg r) hD)
  have he : (r : ℝ) * transferErrorScale (d * m) m j < c * Real.exp (α * L) := by
    change transferErrorScale (d * m) m j ≤ D * m at hscale
    have hs := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) r)
    nlinarith only [hs, hm', hlin]
  calc
    _ = (naturalTransferCutoff (d * m) m j : ℝ) ^ r := by simp only [Nat.cast_pow]
    _ ≤ (Real.exp (transferErrorScale (d * m) m j)) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (Real.exp_pos _).le) r
    _ = Real.exp ((r : ℝ) * transferErrorScale (d * m) m j) := (Real.exp_nat_mul _ _).symm
    _ < _ := Real.exp_lt_exp.mpr he

theorem eventual_natural_cutoff_below_primes (k : ℕ) (d z α c : ℝ)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ z * L →
      ∀ p : ℕ, Real.exp (c * Real.exp (α * L)) ≤ p →
        ∀ j ≤ k, naturalTransferCutoff (d * m) m j < p := by
  filter_upwards [eventual_natural_cutoff_power_lt k 1 d z α c hd hz hα hc] with L hL
  intro m hm hmL p hp j hj
  have hh := (hL m hm hmL j hj).trans_le hp
  simpa only [pow_one, Nat.cast_lt] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterEnergyPrimeRange.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

 theorem naturalTransferCutoff_pos (d m : ℝ) (hd : 0 ≤ d) (hm : 0 ≤ m) (j : ℕ) :
    0 < naturalTransferCutoff (d * m) m j := by
  apply Nat.floor_pos.mpr
  apply Real.one_le_exp_iff.mpr
  unfold transferErrorScale
  positivity

theorem eventual_twice_natural_cutoff_power_le (k r : ℕ) (d z α : ℝ)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ z * L →
      ∀ A : ℕ, Real.exp (Real.exp (α * L)) ≤ A → ∀ j ≤ k,
        2 * naturalTransferCutoff (d * m) m j ^ r ≤ A := by
  have hg : ∀ᶠ L : ℝ in atTop, 2 * Real.log 2 ≤ Real.exp (α * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hg, eventual_natural_cutoff_power_lt k r d z α (1 / 2)
    hd hz hα (by norm_num)] with L hg hcut
  intro m hm hmL A hA j hj
  have he : 2 * Real.exp ((1 / 2 : ℝ) * Real.exp (α * L)) ≤
      Real.exp (Real.exp (α * L)) := by
    calc
      _ = Real.exp (Real.log 2 + (1 / 2 : ℝ) * Real.exp (α * L)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hc := mul_le_mul_of_nonneg_left (hcut m hm hmL j hj).le (by norm_num : (0 : ℝ) ≤ 2)
  have hf := hc.trans (he.trans hA)
  exact_mod_cast hf


theorem eventual_character_energy_prime_range (k r : ℕ) (d z α β : ℝ)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hα : 0 < α) (hβ : 0 ≤ β) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ z * L →
      ∀ S : Finset ℕ,
      (∀ p ∈ S, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (β * L))) →
      ∃ h J : ℕ,
        (∀ j ≤ k, naturalTransferCutoff (d * m) m j ^ r ≤ 2 ^ h) ∧
        (∀ p ∈ S, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) ∧
        (J : ℝ) ≤ Real.exp ((β + Real.log ((Real.log 2)⁻¹ + 1)) * L) := by
  filter_upwards [eventual_twice_natural_cutoff_power_le k r d z α hd hz hα,
    eventually_ge_atTop (1 : ℝ)] with L hcut hL
  intro m hm hmL S hS
  let A : ℕ := ⌈Real.exp (Real.exp (α * L))⌉₊
  let B : ℕ := ⌊Real.exp (Real.exp (β * L))⌋₊
  have hbounds : ∀ p ∈ S, A ≤ p ∧ p ≤ B := by
    intro p hp
    exact ⟨Nat.ceil_le.mpr (hS p hp).1, Nat.le_floor (hS p hp).2⟩
  have hA : Real.exp (Real.exp (α * L)) ≤ (A : ℝ) := Nat.le_ceil _
  have hq (j : ℕ) : 0 < naturalTransferCutoff (d * m) m j ^ r :=
    pow_pos (naturalTransferCutoff_pos d m hd (by linarith) j) r
  have hranges (j : ℕ) (hj : j ≤ k) := dyadic_prime_range_cover A B
    (naturalTransferCutoff (d * m) m j ^ r) (hq j) (hcut m hm hmL A hA j hj) S hbounds
  refine ⟨Nat.log 2 A, Nat.log 2 B + 1, fun j hj => (hranges j hj).1,
    (hranges 0 (Nat.zero_le _)).2, ?_⟩
  exact dyadic_prime_range_count B β L hβ hL (Nat.floor_le (Real.exp_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFourierBudgets.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical
open scoped FourierTransform SchwartzMap

theorem naturalTransferCutoff_linear_bound (k j : ℕ) (d m : ℝ)
    (hj : j ≤ k) (hd : 0 ≤ d) (hm : 1 ≤ m) :
    (naturalTransferCutoff (d * m) m j : ℝ) ≤
      Real.exp (((2 : ℝ) ^ k * d + 2 * (4 : ℝ) ^ k) * m) := by
  exact (Nat.floor_le (Real.exp_nonneg _)).trans
    (Real.exp_le_exp.mpr (transferErrorScale_linear_bound k j d m hj hd hm))

theorem character_initial_window_bounds (d C m : ℝ)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hC : 0 ≤ C) (hCm : C ≤ m) :
    1 ≤ Real.exp (d * m - C) ∧
      Real.exp (d * m - C) ≤ Real.exp (d * m + C) ∧
      Real.exp (d * m + C) - Real.exp (d * m - C) ≤ Real.exp ((d + 1) * m) := by
  have hm0 : 0 ≤ m := by linarith
  have hdm : m ≤ d * m := by nlinarith only [hd, hm0]
  refine ⟨Real.one_le_exp_iff.mpr (by linarith),
    Real.exp_le_exp.mpr (by linarith), ?_⟩
  apply (sub_le_self _ (Real.exp_nonneg _)).trans
  exact Real.exp_le_exp.mpr (by nlinarith only [hCm])

theorem character_uniform_profile_bounds (n : ℕ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi S : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hs₀ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ S)
    (hs₁ : SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ S) :
    let FP := WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S ∧
      SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S := ⟨hs₀, hs₁⟩

theorem character_prime_band_log_ratio (α β L M H : ℝ)
    (hL : 0 ≤ L) (hLM : L ≤ M) (_hβ : 0 ≤ β) (hH : β - α ≤ H) (hH0 : 0 ≤ H) :
    Real.log (Real.exp (Real.exp (β * L))) / Real.exp (α * L) ≤
      Real.exp (H * (1 + M)) := by
  rw [Real.log_exp, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hH hL
  have h₂ := mul_le_mul_of_nonneg_left hLM hH0
  nlinarith only [h₁, h₂, hH0]

theorem character_prime_band_dyadic_budget (E : ℕ) (β L M H : ℝ)
    (hβ : 0 ≤ β) (hL : 1 ≤ L) (hLM : L ≤ M)
    (hH : β + Real.log ((Real.log 2)⁻¹ + 1) ≤ H) (hH0 : 0 ≤ H)
    (hE : (E : ℝ) ≤ Real.exp (Real.exp (β * L))) :
    ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)) := by
  apply (dyadic_prime_range_count E β L hβ hL hE).trans
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ L)
  have h₂ := mul_le_mul_of_nonneg_left hLM hH0
  nlinarith only [h₁, h₂, hH0]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterBandCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_double_exp_integer_margin (α β : ℝ) (hβ : 0 < β) (hαβ : α < β) :
    ∀ᶠ L : ℝ in atTop,
      2 * (⌈Real.exp (Real.exp (α * L))⌉₊ : ℝ) ≤ Real.exp (Real.exp (β * L)) := by
  filter_upwards [arithmetic_exponent_absorption α β 0 4 1 0 hβ hαβ hβ (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hgap hL
  simp only [pow_zero, zero_mul, Real.exp_zero, one_mul] at hgap
  have hlog4 : Real.log 4 ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hm := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg (α * L))
  have he : Real.log 4 + Real.exp (α * L) ≤ Real.exp (β * L) := by
    nlinarith only [hgap, hm, Real.exp_nonneg (α * L), hlog4]
  have hceil := (Nat.ceil_lt_add_one (Real.exp_nonneg (Real.exp (α * L)))).le
  have hexp : 1 ≤ Real.exp (Real.exp (α * L)) :=
    Real.one_le_exp (Real.exp_nonneg _)
  calc
    _ ≤ 4 * Real.exp (Real.exp (α * L)) := by linarith
    _ = Real.exp (Real.log 4 + Real.exp (α * L)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr he

theorem eventual_character_band_lower (α β : ℝ) (hβ : 0 < β) (hαβ : α < β) :
    ∀ᶠ L : ℝ in atTop,
      let A := ⌈Real.exp (Real.exp (α * L))⌉₊
      0 < A ∧ Real.exp (Real.exp (α * L)) ≤ A ∧
        ∀ p : ℕ, Real.exp (Real.exp (β * L)) ≤ p → 2 * A ≤ p := by
  filter_upwards [eventual_double_exp_integer_margin α β hβ hαβ] with L hL
  refine ⟨Nat.ceil_pos.mpr (Real.exp_pos _), Nat.le_ceil _, ?_⟩
  intro p hp
  exact_mod_cast hL.trans hp

theorem character_band_upper (β L : ℝ) (p : ℕ)
    (hp : (p : ℝ) ≤ Real.exp (Real.exp (β * L))) :
    p ≤ ⌊Real.exp (Real.exp (β * L))⌋₊ ∧
      (⌊Real.exp (Real.exp (β * L))⌋₊ : ℝ) ≤ Real.exp (Real.exp (β * L)) :=
  ⟨Nat.le_floor hp, Nat.floor_le (Real.exp_nonneg _)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/FourierWindowDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate

theorem normalizedFourierProfile_norm_window (ψ : ℝ → ℂ) (v B lo z : ℝ)
    (hψ : ∀ t, ‖ψ t‖ ≤ B) (hlo : 0 < lo) (hz : lo ≤ z) :
    ‖normalizedFourierProfile ψ v z‖ ≤ B / Real.sqrt lo := by
  have hs := Real.sqrt_pos.mpr hlo
  have hz' := Real.sqrt_le_sqrt hz
  rw [normalizedFourierProfile, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc
    _ ≤ (Real.sqrt z)⁻¹ * B :=
      mul_le_mul_of_nonneg_left (hψ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ (Real.sqrt lo)⁻¹ * B :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hs hz') ((norm_nonneg (ψ 0)).trans (hψ 0))
    _ = _ := by ring

theorem fourierPolynomialFactor_norm_window (P : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (v lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (x : ℝ) :
    ‖(fourierPolynomialFactor P ψ v lo hi hlo hhi).value x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo := by
  apply normalizedFourierProfile_norm_window ψ v _ lo _
    (fun t => ψ.norm_le_seminorm ℝ t) (by linarith)
  exact (clipRealInterval_bounds lo hi (P.eval x) hhi).1

theorem realValueFourierWeight_norm_window {σ : Type*} (value : σ → ℝ) {n : ℕ}
    (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (L R : ℝ) :
    ‖realValueFourierWeight value T ψ X lo hi hlo hhi L R‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) := by
  have he : (SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) =
      ∏ _i : TreeLeafIndex n, SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo := by
    simp only [Finset.prod_const, Finset.card_univ, card_treeLeafIndex]
  rw [he, realValueFourierWeight, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have hb := fourierPolynomialFactor_norm_window Polynomial.X ψ (T.leafFrequencies i)
    lo hi hlo hhi (T.realValueLeafModuli value L R i / X)
  split_ifs
  · simpa only [Complex.norm_conj] using hb
  · exact hb

theorem realValueNodeCutoff_norm_bound {σ : Type*} (value : σ → ℝ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B)
    {n : ℕ} (T : MovingSlotData σ n) (L R : ℝ) :
    ‖realValueNodeCutoff value φ G T L R‖ ≤ B ^ (2 ^ n - 1) := by
  have hb (G x : ℝ) : ‖(positiveLogCutoff φ G x : ℂ)‖ ≤ B := by
    unfold positiveLogCutoff
    split_ifs
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hφ _
    · simpa only [Complex.ofReal_zero, norm_zero] using hB
  induction T generalizing L R with
  | leaf => simp [realValueNodeCutoff]
  | @node n s CL CR u left right ihL ihR =>
    simp only [realValueNodeCutoff, norm_mul]
    calc
      _ ≤ (B * B ^ (2 ^ n - 1)) * B ^ (2 ^ n - 1) := by
        apply mul_le_mul _ (ihR _ _) (norm_nonneg _) (mul_nonneg hB (pow_nonneg hB _))
        exact mul_le_mul (hb _ _) (ihL _ _) (norm_nonneg _) hB
      _ = B ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        have := Nat.one_le_two_pow (n := n)
        rw [pow_succ]
        omega

theorem realValueKernel_norm_window {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖realValueKernel value childBound pivotBound T ψ X lo hi hlo hhi φ G L R‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * B ^ (2 ^ n - 1) := by
  have hψ : 0 ≤ SchwartzMap.seminorm ℝ 0 0 ψ :=
    (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  rw [realValueKernel, norm_mul]
  apply (mul_le_mul_of_nonneg_right
    (realValueSupportFlag_norm value childBound pivotBound T X lo hi L R) (norm_nonneg _)).trans
  rw [one_mul, realValueSmoothWeight, norm_mul]
  exact mul_le_mul (realValueFourierWeight_norm_window value T ψ X lo hi hlo hhi L R)
    (realValueNodeCutoff_norm_bound value φ G B hB hφ T L R) (norm_nonneg _)
    (by positivity)

theorem realValueKernelPair_norm_window {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖realValueKernelPair value childBound pivotBound T ψ X lo hi hlo hhi φ G L R‖ ≤
      ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 := by
  have hb b := realValueKernel_norm_window value childBound pivotBound (T b)
    ψ X lo hi hlo hhi φ G B hB hφ L R
  rw [realValueKernelPair, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul (hb false) (hb true) (norm_nonneg _) ((norm_nonneg _).trans (hb false))

theorem fourier_window_pair_exp (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) (B Δ : ℝ) :
    ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt (Real.exp Δ)) ^ (2 ^ n) *
      B ^ (2 ^ n - 1)) ^ 2 =
      ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        Real.exp (-(2 ^ n : ℕ) * Δ) := by
  have hd : (Real.sqrt (Real.exp Δ) ^ (2 ^ n)) ^ 2 = Real.exp ((2 ^ n : ℕ) * Δ) := by
    rw [← pow_mul, Nat.mul_comm (2 ^ n) 2, pow_mul,
      Real.sq_sqrt (Real.exp_pos Δ).le, ← Real.exp_nat_mul]
  rw [div_pow, mul_pow, div_pow, hd, div_eq_mul_inv, ← Real.exp_neg]
  simp only [neg_mul]
  ring

theorem realValueKernelPair_norm_exp {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (ψ : 𝓢(ℝ, ℂ)) (X Δ hi : ℝ) (hΔ : 0 ≤ Δ) (hhi : Real.exp Δ ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖realValueKernelPair value childBound pivotBound T ψ X (Real.exp Δ) hi
      (Real.one_le_exp hΔ) hhi φ G L R‖ ≤
      ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        Real.exp (-(2 ^ n : ℕ) * Δ) := by
  have h := realValueKernelPair_norm_window value childBound pivotBound T ψ X (Real.exp Δ) hi
    (Real.one_le_exp hΔ) hhi φ G B hB hφ L R
  exact h.trans_eq (fourier_window_pair_exp ψ n B Δ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseCoefficientMajorant.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def sparsePatternMellin {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (t : ℝ) (χ : MulChar (ZMod p) ℂ) : Bool × Bool → ℂ
  | (false, false) => if χ = 1 then 1 else 0
  | (true, false) => mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x) χ
  | (false, true) => mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x) χ
  | (true, true) => mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ 2) χ

theorem sparsePatternMellin_norm_sum {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (hsym : ∀ b, -b ∈ E ↔ b ∈ E)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : (36 : ℝ) ≤ p)
    (χ : MulChar (ZMod p) ℂ) :
    (∑ b : Bool × Bool, ‖sparsePatternMellin E t χ b‖) ≤ 1 + 6 / p := by
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sparsePatternMellin]
  by_cases hχ : χ = 1
  · subst χ
    have h₁ := sparse_principal_coefficients_le E hE hsym t ht ht1 1 (Or.inl rfl)
    have h₂ := sparse_principal_coefficients_le E hE hsym t ht ht1 2 (Or.inr rfl)
    simp only [pow_one] at h₁
    simp only [ite_true, norm_one]
    ring_nf at h₁ h₂ ⊢
    linarith
  · have h₁ := sparse_power_mellin_le E t ht ht1 1 (Or.inl rfl) χ
    have h₂ := sparse_power_mellin_le E t ht ht1 2 (Or.inr rfl) χ
    simp only [pow_one] at h₁
    simp only [hχ, ite_false, norm_zero]
    have hs : 6 ≤ Real.sqrt (p : ℝ) := (Real.le_sqrt (by norm_num) hp0.le).mpr (by nlinarith)
    have hs0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hh : 6 / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one hs0).mpr hs
    have hh' : 0 ≤ 6 / (p : ℝ) := by positivity
    ring_nf at h₁ h₂ hh hh' ⊢
    linarith

noncomputable def sparseTruncatedMellinCoefficient {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] (E : ∀ i, Finset (ZMod (p i)))
    (t : ℝ) (K : ℕ) (χ : ∀ i, MulChar (ZMod (p i)) ℂ) : ℂ :=
  ∑ v ∈ (Finset.univ : Finset (BilinearCube n)).filter
    (fun v => cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K),
      ∏ i, sparsePatternMellin (E i) t (χ i) (v i)


theorem sparseTruncatedMellinCoefficient_norm_le {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] (E : ∀ i, Finset (ZMod (p i)))
    (hE : ∀ i, 0 ∉ E i) (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : ∀ i, (36 : ℝ) ≤ p i)
    (K : ℕ) (χ : ∀ i, MulChar (ZMod (p i)) ℂ) :
    ‖sparseTruncatedMellinCoefficient p E t K χ‖ ≤
      Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) := by
  unfold sparseTruncatedMellinCoefficient
  calc
    _ ≤ ∑ v ∈ (Finset.univ : Finset (BilinearCube n)).filter
        (fun v => cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K),
        ∏ i, ‖sparsePatternMellin (E i) t (χ i) (v i)‖ := by
      simpa only [norm_prod] using norm_sum_le
        ((Finset.univ : Finset (BilinearCube n)).filter
          (fun v => cubeDegree v false ≤ K ∧ cubeDegree v true ≤ K))
        (fun v => ∏ i, sparsePatternMellin (E i) t (χ i) (v i))
    _ ≤ ∑ v : BilinearCube n, ∏ i, ‖sparsePatternMellin (E i) t (χ i) (v i)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = ∏ i, ∑ b : Bool × Bool, ‖sparsePatternMellin (E i) t (χ i) b‖ :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool × Bool) =>
        ‖sparsePatternMellin (E i) t (χ i) b‖)).symm
    _ ≤ ∏ i, (1 + 6 / (p i : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      · intro i _
        exact sparsePatternMellin_norm_sum (E i) (hE i) (hsym i) t ht ht1 (hp i) (χ i)
    _ ≤ ∏ i, Real.exp (6 / (p i : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        linarith [Real.add_one_le_exp (6 / (p i : ℝ))]
    _ = _ := by rw [← Real.exp_sum]; simp only [div_eq_mul_inv, ← Finset.mul_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseCoefficientSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem sparseTruncatedMellinCoefficient_support_card {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] (E : ∀ i, Finset (ZMod (p i)))
    (t : ℝ) (K : ℕ) (χ : ∀ i, MulChar (ZMod (p i)) ℂ)
    (hc : sparseTruncatedMellinCoefficient p E t K χ ≠ 0) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => χ i ≠ 1)).card ≤ 2 * K := by
  unfold sparseTruncatedMellinCoefficient at hc
  obtain ⟨v, hv, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hvK := (Finset.mem_filter.mp hv).2
  have hn (i : Fin n) := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ _)
  have hb (i : Fin n) : χ i ≠ 1 → (v i).1 = true ∨ (v i).2 = true := by
    intro hχ
    by_contra h
    have h₁ : (v i).1 = false := by cases hh : (v i).1 <;> simp_all
    have h₂ : (v i).2 = false := by cases hh : (v i).2 <;> simp_all
    have he : v i = (false, false) := Prod.ext h₁ h₂
    have hh := hn i
    simp only [he, sparsePatternMellin, hχ, ite_false, ne_eq, not_true_eq_false] at hh
  have hsum : ((Finset.univ : Finset (Fin n)).filter (fun i => χ i ≠ 1)).card ≤
      cubeDegree v false + cubeDegree v true := by
    rw [Finset.card_filter]
    unfold cubeDegree
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hχ : χ i = 1
    · simp [hχ]
    · have hh := hb i hχ
      rcases hh with hh | hh <;> simp [hχ, hh]
  omega

theorem sparse_coefficient_primitive_modulus_le {n : ℕ}
    (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (C L t : ℝ)
    (χ : ∀ i, MulChar (ZMod (p i)) ℂ)
    (hc : sparseTruncatedMellinCoefficient p E t (sparseTruncationDegree C L) χ ≠ 0)
    (hlog : ∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L))
    (ρ : PrimitiveComplexCharacter)
    (hρ : primitiveCharacterReduction (sparseProductCharacter p χ) = some ρ) :
    ρ.modulus ≤ sparseConductorCutoff C L := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => χ i ≠ 1)
  have hthrough := sparseProductCharacter_factorsThrough p χ S (by
    intro i hi
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  apply (primitiveCharacterReduction_modulus_le _ hthrough ρ hρ).trans
  apply sparse_product_le_conductor_cutoff S p C L
  · intro i _
    exact (Fact.out : (p i).Prime).pos
  · intro i _
    exact hlog i
  · exact sparseTruncatedMellinCoefficient_support_card p E t _ χ hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseWeightMellinExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem sparsePatternMellin_inversion {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (t : ℝ) (v : Bool × Bool) (x : (ZMod p)ˣ) :
    subsetPairFactor (sparseAdditiveKernel E t x) v =
      ∑ χ : MulChar (ZMod p) ℂ, sparsePatternMellin E t χ v * χ x := by
  rcases v with ⟨v, w⟩
  cases v <;> cases w
  · simp only [subsetPairFactor, sparsePatternMellin, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, MulChar.one_apply_coe]
  · exact (mellin_inversion (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x) x).symm
  · exact (mellin_inversion (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x) x).symm
  · exact (mellin_inversion (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ 2) x).symm

theorem sparseWeight_mellin_expansion {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ)
    (x : ∀ i, (ZMod (p i))ˣ) :
    elementaryTruncation (fun i => sparseAdditiveKernel (E i) t (x i)) K ^ 2 =
      ∑ χ : (∀ i, MulChar (ZMod (p i)) ℂ),
        sparseTruncatedMellinCoefficient p E t K χ * ∏ i, χ i (x i) := by
  rw [elementaryTruncation_square_cube]
  simp_rw [sparsePatternMellin_inversion]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  unfold sparseTruncatedMellinCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.prod_mul_distrib

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePrimitiveExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def sparsePrimitiveLabel {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (χ : ∀ i, MulChar (ZMod (p i)) ℂ) : Option PrimitiveComplexCharacter :=
  primitiveCharacterReduction (sparseProductCharacter p χ)

noncomputable def sparsePrimitiveCoefficient {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) :
    Option PrimitiveComplexCharacter → ℂ :=
  injectiveCoefficient (sparsePrimitiveLabel p) (sparseTruncatedMellinCoefficient p E t K)

noncomputable def sparsePrimitiveSupport {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) : Finset (Option PrimitiveComplexCharacter) :=
  ((Finset.univ : Finset (∀ i, MulChar (ZMod (p i)) ℂ)).filter
    (fun χ => sparseTruncatedMellinCoefficient p E t K χ ≠ 0)).image (sparsePrimitiveLabel p)

theorem sparsePrimitiveLabel_injective {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    Function.Injective (sparsePrimitiveLabel p) :=
  (primitiveCharacterReduction_injective _).comp (sparseProductCharacter_injective p hc)

theorem sparsePrimitiveCoefficient_norm_le {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (hE : ∀ i, 0 ∉ E i)
    (hsym : ∀ i b, -b ∈ E i ↔ b ∈ E i) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : ∀ i, (36 : ℝ) ≤ p i) (K : ℕ) (e : Option PrimitiveComplexCharacter) :
    ‖sparsePrimitiveCoefficient p E t K e‖ ≤ Real.exp (6 * ∑ i, (p i : ℝ)⁻¹) :=
  injectiveCoefficient_norm_le _ _ _ (Real.exp_nonneg _)
    (sparseTruncatedMellinCoefficient_norm_le p E hE hsym t ht ht1 hp K) e

theorem sparsePrimitiveSupport_modulus_le {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (C L t : ℝ)
    (hlog : ∀ i, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L))
    (ρ : PrimitiveComplexCharacter)
    (hρ : ρ ∈ (sparsePrimitiveSupport p E t (sparseTruncationDegree C L)).eraseNone) :
    ρ.modulus ≤ sparseConductorCutoff C L := by
  obtain ⟨χ, hχ, he⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp hρ)
  exact sparse_coefficient_primitive_modulus_le p E C L t χ (Finset.mem_filter.mp hχ).2 hlog ρ he

theorem sparseWeight_primitive_expansion {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) (u : (ZMod (∏ i, p i))ˣ) :
    elementaryTruncation
        (fun i => sparseAdditiveKernel (E i) t (crtUnitEquiv p hc u i)) K ^ 2 =
      sparsePrimitiveCoefficient p E t K none +
      ∑ ρ ∈ (sparsePrimitiveSupport p E t K).eraseNone,
        sparsePrimitiveCoefficient p E t K (some ρ) *
          liftPrimitiveCharacter (∏ i, p i) (some ρ) u := by
  let f := sparsePrimitiveLabel p
  let w := sparseTruncatedMellinCoefficient p E t K
  let g : Option PrimitiveComplexCharacter → ℂ := fun e => liftPrimitiveCharacter (∏ i, p i) e u
  have hf := sparsePrimitiveLabel_injective p hc
  have hsum := injectiveCoefficient_sum f hf w g
  have hsplit := sum_option_support (sparsePrimitiveSupport p E t K)
    (fun e => sparsePrimitiveCoefficient p E t K e * g e) (by
      intro he
      have hz : sparsePrimitiveCoefficient p E t K none = 0 := by
        by_contra hh
        obtain ⟨χ, hχ, hw⟩ := injectiveCoefficient_ne_zero f w none hh
        exact he (Finset.mem_image.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hχ⟩)
      rw [hz, zero_mul])
  have hlabel (χ : ∀ i, MulChar (ZMod (p i)) ℂ) :
      g (f χ) = sparseProductCharacter p χ u := by
    exact congrArg (fun z : DirichletCharacter ℂ (∏ i, p i) => z u)
      (lift_primitiveCharacterReduction (sparseProductCharacter p χ))
  calc
    _ = ∑ χ : (∀ i, MulChar (ZMod (p i)) ℂ), w χ * sparseProductCharacter p χ u := by
      rw [sparseWeight_mellin_expansion]
      apply Finset.sum_congr rfl
      intro χ _
      rw [sparseProductCharacter_apply p hc]
    _ = ∑ χ, w χ * g (f χ) := by simp only [hlabel]
    _ = ∑ e ∈ sparsePrimitiveSupport p E t K, sparsePrimitiveCoefficient p E t K e * g e :=
      by
        dsimp only [f, w, sparsePrimitiveSupport, sparsePrimitiveCoefficient] at hsum ⊢
        convert hsum.symm using 2
        ext e
        simp only [Finset.mem_image]
    _ = _ := by
      rw [hsplit]
      simp only [g, liftPrimitiveCharacter, MulChar.one_apply_coe, mul_one]

theorem sparsePrimitiveSupport_modulus_dvd {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ)
    (ρ : PrimitiveComplexCharacter)
    (hρ : ρ ∈ (sparsePrimitiveSupport p E t K).eraseNone) : ρ.modulus ∣ ∏ i, p i := by
  obtain ⟨χ, _, he⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp hρ)
  rw [primitiveCharacterReduction_modulus (sparseProductCharacter p χ) ρ he]
  exact DirichletCharacter.conductor_dvd_level _

theorem sparsePrimitiveSupport_avoids {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ)
    (exception : Option PrimitiveComplexCharacter)
    (havoid : ∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ i, p i) :
    ∀ ρ ∈ (sparsePrimitiveSupport p E t K).eraseNone, some ρ ≠ exception := by
  intro ρ hρ he
  exact havoid ρ he.symm (sparsePrimitiveSupport_modulus_dvd p E t K ρ hρ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseIntegerExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem liftPrimitiveCharacter_apply_nat (N a : ℕ) (ρ : PrimitiveComplexCharacter)
    (hd : ρ.modulus ∣ N) (ha : a.Coprime N) :
    liftPrimitiveCharacter N (some ρ) (a : ZMod N) = ρ.character (a : ZMod ρ.modulus) := by
  rw [liftPrimitiveCharacter, dite_eq_left hd]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a N).mpr ha
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_natCast hd]

theorem sparseWeight_integer_expansion {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K a : ℕ) (ha : a.Coprime (∏ i, p i)) :
    elementaryTruncation (fun i => sparseAdditiveKernel (E i) t (a : ZMod (p i))) K ^ 2 =
      sparsePrimitiveCoefficient p E t K none +
      ∑ ρ ∈ (sparsePrimitiveSupport p E t K).eraseNone,
        sparsePrimitiveCoefficient p E t K (some ρ) * ρ.character (a : ZMod ρ.modulus) := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a (∏ i, p i)).mpr ha
  have hv (i : Fin n) : (crtUnitEquiv p hc u i : ZMod (p i)) = a := by
    rw [crtUnitEquiv_apply]
    change ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
      (ZMod (p i)) (u : ZMod (∏ i, p i)) = _
    rw [hu, map_natCast]
  have hh := sparseWeight_primitive_expansion p hc E t K u
  have hl : (fun i => sparseAdditiveKernel (E i) t (crtUnitEquiv p hc u i)) =
      (fun i => sparseAdditiveKernel (E i) t (a : ZMod (p i))) := by
    funext i
    rw [hv]
  rw [hl] at hh
  apply hh.trans
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [hu, liftPrimitiveCharacter_apply_nat _ _ ρ
    (sparsePrimitiveSupport_modulus_dvd p E t K ρ hρ) ha]

end Ostmann

end OAI

end

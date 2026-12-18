import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothActualZeroSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityBlockCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensitySquareTerms

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityBlockWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_block_weight_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j) ≤ 4 := by
  have h := (summable_geometric_of_abs_lt_one (by norm_num : |(3 / 4 : ℝ)| < 1)).sum_le_tsum
    (Finset.range J) (fun _ _ => by positivity)
  have he : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
    rw [tsum_geometric_of_abs_lt_one (by norm_num : |(3 / 4 : ℝ)| < 1)]
    norm_num
  exact h.trans_eq he

 theorem density_block_energy_summable :
    Summable (fun j : ℕ => (j + 2 : ℝ) ^ 3 * (2 / 3 : ℝ) ^ j) := by
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)
  have h0 := summable_geometric_of_abs_lt_one (by norm_num : |(2 / 3 : ℝ)| < 1)
  convert ((h3.add (h2.mul_left 6)).add (h1.mul_left 12)).add (h0.mul_left 8) using 1
  funext j
  ring

noncomputable def densityBlockEnergyConstant : ℝ :=
  ∑' j : ℕ, (j + 2 : ℝ) ^ 3 * (2 / 3 : ℝ) ^ j

 theorem densityBlockEnergyConstant_pos : 0 < densityBlockEnergyConstant := by
  unfold densityBlockEnergyConstant
  have h := density_block_energy_summable.le_tsum 0 (fun _ _ => by positivity)
  norm_num at h
  linarith

 theorem density_block_energy_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, ((j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j) / (3 / 4 : ℝ) ^ j) ≤
      densityBlockEnergyConstant := by
  have he (j : ℕ) : ((j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j) / (3 / 4 : ℝ) ^ j =
      (j + 2 : ℝ) ^ 3 * (2 / 3 : ℝ) ^ j := by
    rw [div_div, ← mul_pow]
    have hmul : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
    rw [hmul, div_eq_mul_inv, ← inv_pow]
    norm_num
  simp_rw [he]
  exact density_block_energy_summable.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityTailAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityFiniteSquare_tail_assembly :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      10 * (Q : ℝ) * T ≤ N → ∀ J : ℕ,
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
          densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log N) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := densityFiniteSquare_dyadic_mean
  refine ⟨4 * C * densityBlockEnergyConstant, by
    have := densityBlockEnergyConstant_pos
    positivity, ?_⟩
  intro N Q hN hQ T hT hscale J F hF
  let K := ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log N) ^ 3
  have hK : 0 ≤ K := by
    have hNl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    dsimp [K]
    positivity
  let f := fun (χ : PrimitiveComplexCharacter) (j : ℕ) (t : ℝ) =>
    ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n
  have hf (χ : PrimitiveComplexCharacter) (j : ℕ) : ContinuousOn (f χ j) (Icc (-T) T) := by
    apply densityFiniteSquare_continuousOn χ _ _ T hT
    intro n hn
    have hnp : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    omega
  have hs : (∑ j ∈ Finset.range J,
      (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖f χ j t‖ ^ 2) / (3 / 4 : ℝ) ^ j) ≤
      C * K * densityBlockEnergyConstant := by
    calc
      _ ≤ ∑ j ∈ Finset.range J,
          (C * K * (j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j) / (3 / 4 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖f χ j t‖ ^ 2) ≤
            C * K * (j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j := by
          simpa only [f, K, mul_assoc] using hb N Q hN hQ T hT hscale j F hF
        exact div_le_div_of_nonneg_right hj (by positivity)
      _ = C * K * ∑ j ∈ Finset.range J,
          ((j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j) / (3 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (density_block_energy_sum J) (mul_nonneg hC.le hK)
  have h := density_weighted_block_mean F (Finset.range J) f (fun j => (3 / 4 : ℝ) ^ j)
    (fun j _ => by positivity) T (fun χ _ j _ => hf χ j)
  apply h.trans
  calc
    _ ≤ (∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j) * (C * K * densityBlockEnergyConstant) :=
      mul_le_mul_of_nonneg_left hs (Finset.sum_nonneg (fun _ _ => by positivity))
    _ ≤ 4 * (C * K * densityBlockEnergyConstant) :=
      mul_le_mul_of_nonneg_right (density_block_weight_sum J)
        (mul_nonneg (mul_nonneg hC.le hK) densityBlockEnergyConstant_pos.le)
    _ = _ := by dsimp [K]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

noncomputable def densityDetectorCharacterCoefficient (χ : PrimitiveComplexCharacter)
    (X n : ℕ) : ℂ := χ.character (n : ZMod χ.modulus) * densityDetectorCoefficient X n

noncomputable def densityDetectorMean (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, LSeries.term (densityDetectorCharacterCoefficient χ X) s n *
    densityDetectorWeight (n / Y)

 theorem densityDetectorCharacterCoefficient_norm (χ : PrimitiveComplexCharacter) (X n : ℕ) :
    ‖densityDetectorCharacterCoefficient χ X n‖ ≤ n.divisors.card := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [densityDetectorCharacterCoefficient, norm_mul]
  apply (mul_le_mul (χ.character.norm_le_one _) (densityDetectorCoefficient_norm X n)
    (norm_nonneg _) zero_le_one).trans_eq
  ring

 theorem densityDetectorMean_split (χ : PrimitiveComplexCharacter) (X : ℕ) (hX : 1 ≤ X)
    (s : ℂ) (Y : ℝ) (hY : 1 ≤ Y) :
    densityDetectorMean χ X s Y = densityDetectorWeight (1 / Y) +
      ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
        LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y) := by
  let U := Finset.Icc 1 ⌊Y⌋₊
  have h1 : 1 ∈ U := Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mpr (by simpa using hY)⟩
  have hf : ∑ n ∈ U, LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y) =
      ∑ n ∈ U, ((if n = 1 then densityDetectorWeight (1 / Y) else 0) +
        (if X < n then LSeries.term (densityDetectorCharacterCoefficient χ X) s n *
          densityDetectorWeight (n / Y) else 0)) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      simp [densityDetectorCharacterCoefficient, densityDetectorCoefficient_one hX,
        LSeries.term_of_ne_zero, show ¬ X < 1 by omega]
    · by_cases hnX : X < n
      · simp [hn1, hnX]
      · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hz := densityDetectorCoefficient_small hn2 (by omega : n ≤ X)
        simp [hn1, hnX, LSeries.term_of_ne_zero (show n ≠ 0 by omega),
          densityDetectorCharacterCoefficient, hz]
  unfold densityDetectorMean
  rw [hf, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', h1, ↓reduceIte, Finset.sum_filter]
  rfl

end Ostmann

namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityDetectorCharacterCoefficient_summable (χ : PrimitiveComplexCharacter)
    (X : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (densityDetectorCharacterCoefficient χ X) s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have h := (χ.character.LSeriesSummable_of_one_lt_re hs).convolution
    (LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => densityMollifierCoefficient_norm X n χ.character) hs)
  rw [density_detector_convolution] at h
  exact h

 theorem densityDetectorMean_tsum (χ : PrimitiveComplexCharacter) (X : ℕ) (s : ℂ)
    (Y : ℝ) (hY : 0 < Y) :
    densityDetectorMean χ X s Y = ∑' n : ℕ,
      LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y) := by
  symm
  apply tsum_eq_sum
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hnY : Y < n := by
      have hnN : ⌊Y⌋₊ < n := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (Nat.floor_lt (by positivity : 0 ≤ Y)).mp hnN
    rw [densityDetectorWeight_zero _ ((le_div_iff₀ hY).mpr (by simpa using hnY.le)), mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators Classical

noncomputable def densityDetectorVerticalTerm (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (densityDetectorCharacterCoefficient χ X) (s + (2 + (t : ℂ) * I)) n *
    (Y : ℂ) ^ (2 + (t : ℂ) * I) * densityDetectorKernel (2 + (t : ℂ) * I)

 theorem densityDetectorVerticalTerm_norm (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) (t : ℝ) :
    ‖densityDetectorVerticalTerm χ X s Y n t‖ =
      (‖LSeries.term (densityDetectorCharacterCoefficient χ X) (s + 2) n‖ * Y ^ 2) *
        ‖densityDetectorKernel (2 + (t : ℂ) * I)‖ := by
  unfold densityDetectorVerticalTerm
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
  have he : (2 + (t : ℂ) * I).re = (2 : ℝ) := by simp
  rw [he, Real.rpow_two]
  have hn : ‖LSeries.term (densityDetectorCharacterCoefficient χ X) (s + (2 + (t : ℂ) * I)) n‖ =
      ‖LSeries.term (densityDetectorCharacterCoefficient χ X) (s + 2) n‖ := by
    simp only [LSeries.norm_term_eq]
    congr 2
    simp
  rw [hn]

 theorem densityDetectorVerticalTerm_continuous (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    Continuous (densityDetectorVerticalTerm χ X s Y n) := by
  have hline : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul_const I)
  have hk : Continuous (fun t : ℝ => densityDetectorKernel (2 + (t : ℂ) * I)) := by
    change Continuous (fun t : ℝ => (1 : ℂ) /
      (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1) *
        ((2 : ℂ) + (t : ℂ) * I + 2)))
    have hd := (hline.mul (hline.add_const 1)).mul (hline.add_const 2)
    exact (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ))).div hd (fun t => by
      apply mul_ne_zero
      · apply mul_ne_zero <;> norm_num [Complex.ext_iff]
      · norm_num [Complex.ext_iff])
  have hpow : Continuous (fun t : ℝ => (Y : ℂ) ^ (2 + (t : ℂ) * I)) :=
    hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hterm : Continuous (fun t : ℝ =>
      LSeries.term (densityDetectorCharacterCoefficient χ X) (s + (2 + (t : ℂ) * I)) n) := by
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      have hexponent : Continuous (fun t : ℝ => s + (2 + (t : ℂ) * I)) :=
        continuous_const.add hline
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hden : Continuous (fun t : ℝ => (n : ℂ) ^ (s + (2 + (t : ℂ) * I))) :=
        hexponent.const_cpow (Or.inl hnC)
      exact (continuous_const : Continuous (fun _ : ℝ => densityDetectorCharacterCoefficient χ X n)).div
        hden (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))
  exact (hterm.mul hpow).mul hk

 theorem densityDetectorVerticalTerm_integrable (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    Integrable (densityDetectorVerticalTerm χ X s Y n) := by
  have hk := (densityDetectorKernel_verticalIntegrable 2 (by norm_num)).norm
  apply (hk.const_mul (‖LSeries.term (densityDetectorCharacterCoefficient χ X) (s + 2) n‖ * Y ^ 2)).mono'
    (densityDetectorVerticalTerm_continuous χ X s Y hY n).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (densityDetectorVerticalTerm_norm χ X s Y hY n t).le)

 theorem densityDetectorVerticalTerm_summable_norm (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 0 ≤ s.re) (Y : ℝ) (hY : 0 < Y) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖densityDetectorVerticalTerm χ X s Y n t‖) := by
  have hsum := (densityDetectorCharacterCoefficient_summable χ X (s + 2)
    (by simp; linarith)).norm
  have h := (hsum.mul_right (Y ^ 2)).mul_right
    (∫ t : ℝ, ‖densityDetectorKernel (2 + (t : ℂ) * I)‖)
  apply h.congr
  intro n
  simp only [densityDetectorVerticalTerm_norm χ X s Y hY, integral_const_mul]

 theorem densityDetectorVerticalTerm_inversion (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, densityDetectorVerticalTerm χ X s Y n t) =
      LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y) := by
  by_cases hn : n = 0
  · subst n
    simp [densityDetectorVerticalTerm]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he (t : ℝ) : densityDetectorVerticalTerm χ X s Y n t =
      LSeries.term (densityDetectorCharacterCoefficient χ X) s n *
        (((n : ℝ) / Y : ℝ) : ℂ) ^ (-(2 + (t : ℂ) * I)) *
          densityDetectorKernel (2 + (t : ℂ) * I) := by
    rw [densityDetectorVerticalTerm, density_LSeries_term_add, Complex.cpow_neg,
      Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hY.le, inv_div]
    push_cast
    ring
  simp_rw [he, mul_assoc]
  rw [integral_const_mul]
  have hinv := densityDetectorWeight_mellin_inversion 2 ((n : ℝ) / Y) (by norm_num) (div_pos hnR hY)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / Y : ℝ) : ℂ) ^ (-(2 + (t : ℂ) * I)) *
      densityDetectorKernel (2 + (t : ℂ) * I)) = _ at hinv
  rw [← hinv]
  ring

 theorem densityDetectorMean_eq_integral (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 0 ≤ s.re) (Y : ℝ) (hY : 0 < Y) :
    densityDetectorMean χ X s Y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      χ.L (s + (2 + (t : ℂ) * I)) *
        densityMollifier X χ.character (s + (2 + (t : ℂ) * I)) *
          (Y : ℂ) ^ (2 + (t : ℂ) * I) * densityDetectorKernel (2 + (t : ℂ) * I) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [densityDetectorMean_tsum χ X s Y hY]
  simp_rw [← densityDetectorVerticalTerm_inversion χ X s Y hY]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
    (fun n => densityDetectorVerticalTerm_integrable χ X s Y hY n)
    (densityDetectorVerticalTerm_summable_norm χ X s hs Y hY)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [densityDetectorVerticalTerm, tsum_mul_right]
  rw [show (∑' n, LSeries.term (densityDetectorCharacterCoefficient χ X)
      (s + (2 + (t : ℂ) * I)) n) =
      χ.L (s + (2 + (t : ℂ) * I)) * densityMollifier X χ.character (s + (2 + (t : ℂ) * I)) from
    density_mollifier_L_product X χ.character _ (by simp; linarith)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorAnalytic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped BigOperators

noncomputable def densityDetectorFactor (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  χ.L (s + w) * densityMollifier X χ.character (s + w) * (Y : ℂ) ^ w /
    ((w + 1) * (w + 2))

noncomputable def densityDetectorIntegrand (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  χ.L (s + w) * densityMollifier X χ.character (s + w) * (Y : ℂ) ^ w *
    densityDetectorKernel w

 theorem densityMollifier_shift_analytic (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s w : ℂ) : AnalyticAt ℂ (fun z => densityMollifier X χ.character (s + z)) w := by
  unfold densityMollifier
  apply Finset.analyticAt_fun_sum
  intro n hn
  have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  have hp := ((differentiable_id.const_cpow (Or.inl hnC)).analyticAt (s + w)).comp
    (analyticAt_const.add analyticAt_id : AnalyticAt ℂ (fun z : ℂ => s + z) w)
  exact analyticAt_const.div hp (Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))

 theorem densityDetectorFactor_analytic (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (w : ℂ) (hw : -1 < w.re) :
    AnalyticAt ℂ (densityDetectorFactor χ X s Y) w := by
  have hy : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have h1 : w + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  have h2 : w + 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  exact ((((χ.L_analytic (s + w)).comp (analyticAt_const.add analyticAt_id)).mul
    (densityMollifier_shift_analytic χ X s w)).mul
      ((differentiable_id.const_cpow (Or.inl hy)).analyticAt w)).div
        ((analyticAt_id.add analyticAt_const).mul (analyticAt_id.add analyticAt_const))
        (mul_ne_zero h1 h2)

 theorem densityDetectorIntegrand_eq (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (w : ℂ) :
    densityDetectorIntegrand χ X s Y w = densityDetectorFactor χ X s Y w / w := by
  unfold densityDetectorIntegrand densityDetectorFactor densityDetectorKernel
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

 theorem densityDetector_rectangle_zero (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hz : χ.L s = 0) (Y : ℝ) (hY : 0 < Y)
    (a b c d : ℝ) (ha0 : a < 0) (ha : -1 < a) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectangleBoundaryIntegral (densityDetectorIntegrand χ X s Y) a b c d = 0 := by
  have hf : ∀ w ∈ uIcc a b ×ℂ uIcc c d,
      AnalyticAt ℂ (densityDetectorFactor χ X s Y) w := by
    intro w hw
    have hr : a ≤ w.re := by
      have h := hw.1
      exact (show w.re ∈ Icc a b from by simpa only [uIcc_of_le (ha0.trans hb).le, mem_preimage] using h).1
    exact densityDetectorFactor_analytic χ X s Y hY w (ha.trans_le hr)
  have h := rectangle_analytic_pole (densityDetectorFactor χ X s Y) a b c d ha0 hb hc hd hf
  have he : densityDetectorFactor χ X s Y 0 = 0 := by simp [densityDetectorFactor, hz]
  simp only [he, mul_zero] at h
  convert h using 1
  exact congrArg (fun f => rectangleBoundaryIntegral f a b c d)
    (funext (densityDetectorIntegrand_eq χ X s Y))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityMollifierBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

 theorem densityMollifier_norm_le (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 0 ≤ s.re) : ‖densityMollifier X χ.character s‖ ≤ X := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnp
      have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        norm_cast
        exact ArithmeticFunction.abs_moebius_le_one
      rw [norm_div, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      apply (div_le_div_of_nonneg_right
        (mul_le_mul (χ.character.norm_le_one _) hμ (norm_nonneg _) zero_le_one)
        (Real.rpow_nonneg (by positivity) s.re)).trans
      rw [one_mul]
      exact (div_le_one (Real.rpow_pos_of_pos (by positivity) s.re)).mpr
        (Real.one_le_rpow hnR hs)
    _ = _ := by simp [Nat.card_Icc]

 theorem density_L_short_positive_bound (χ : PrimitiveComplexCharacter) (z : ℂ)
    (hz : 1 / 2 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖χ.L z‖ ≤ 2 * ((χ.modulus : ℝ) + 1) * (3 + |z.im|) := by
  have hzp : 0 < z.re := by linarith
  have hn : ‖z‖ ≤ 3 + |z.im| := by
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_pos hzp]
    linarith
  apply (χ.L_norm_bound_positive z hzp).trans
  apply (div_le_iff₀ hzp).mpr
  have h1 := mul_le_mul_of_nonneg_right hn (show 0 ≤ (χ.modulus : ℝ) + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2 * ((χ.modulus : ℝ) + 1) * (3 + |z.im|) by positivity)
  nlinarith

 theorem densityDetector_numerator_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (_hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y)
    (x u : ℝ) (hx : 1 / 2 - s.re ≤ x) (hx2 : x ≤ 2) :
    ‖χ.L (s + ((x : ℂ) + u * I)) * densityMollifier X χ.character (s + ((x : ℂ) + u * I)) *
      (Y : ℂ) ^ ((x : ℂ) + u * I)‖ ≤
        (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) * (1 + |u|) := by
  have hz : 1 / 2 ≤ (s + ((x : ℂ) + u * I)).re := by simp; linarith
  have hz3 : (s + ((x : ℂ) + u * I)).re ≤ 3 := by simp; linarith
  have hL := density_L_short_positive_bound χ _ hz hz3
  have hM := densityMollifier_norm_le χ X _ (by linarith)
  have hpow : ‖(Y : ℂ) ^ ((x : ℂ) + u * I)‖ ≤ Y ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
    have he : (((x : ℂ) + u * I).re) = x := by simp
    rw [he, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hY hx2
  have him : |(s + ((x : ℂ) + u * I)).im| ≤ |s.im| + |u| := by
    simpa using abs_add_le s.im u
  rw [norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul hL hM (norm_nonneg _) (by positivity)) hpow
    (norm_nonneg _) (by positivity)).trans
  have hsimple : 3 + |(s + ((x : ℂ) + u * I)).im| ≤ (3 + |s.im|) * (1 + |u|) := by
    nlinarith [abs_nonneg s.im, abs_nonneg u]
  have h := mul_le_mul_of_nonneg_left hsimple
    (show 0 ≤ 2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 by positivity)
  convert h using 1 <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorVertical.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

 theorem densityDetectorIntegrand_line_continuous (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (Y : ℝ) (hY : 0 < Y) (x : ℝ) (hx : -1 < x) (hx0 : x ≠ 0) :
    Continuous (fun u : ℝ => densityDetectorIntegrand χ X s Y ((x : ℂ) + u * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hw : (x : ℂ) + u * I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    exact hx0 (by simpa using hr)
  have ha : AnalyticAt ℂ (fun w => densityDetectorFactor χ X s Y w / w) ((x : ℂ) + u * I) :=
    (densityDetectorFactor_analytic χ X s Y hY _ (by simpa using hx)).div analyticAt_id hw
  have he : densityDetectorIntegrand χ X s Y = fun w => densityDetectorFactor χ X s Y w / w :=
    funext (densityDetectorIntegrand_eq χ X s Y)
  rw [he]
  exact ContinuousAt.comp (g := fun w : ℂ => densityDetectorFactor χ X s Y w / w)
    (f := fun v : ℝ => (x : ℂ) + v * I) ha.continuousAt (by fun_prop)

 theorem densityDetector_left_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y) (u : ℝ) :
    ‖densityDetectorIntegrand χ X s Y (((1 / 2 - s.re : ℝ) : ℂ) + u * I)‖ ≤
      (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) *
        (16 / (s.re - 1 / 2)) * (1 + |u|) ^ (-(2 : ℝ)) := by
  have hn := densityDetector_numerator_bound χ X s hs.le hs1 Y hY (1 / 2 - s.re) u le_rfl (by linarith)
  have hk := densityDetectorKernel_left_bound (s.re - 1 / 2) u (by linarith) (by linarith)
  have hx : (-(s.re - 1 / 2) : ℝ) = 1 / 2 - s.re := by ring
  rw [← Complex.ofReal_neg, hx] at hk
  rw [densityDetectorIntegrand, norm_mul]
  apply (mul_le_mul hn hk (norm_nonneg _) (by positivity)).trans_eq
  have he : (1 + |u|) * (1 + |u|) ^ (-(3 : ℝ)) = (1 + |u|) ^ (-(2 : ℝ)) := by
    rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by ring,
      Real.rpow_add (by positivity : 0 < 1 + |u|), Real.rpow_one]
  calc
    _ = (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) *
        (16 / (s.re - 1 / 2)) * ((1 + |u|) * (1 + |u|) ^ (-(3 : ℝ))) := by ring
    _ = _ := by rw [he]

 theorem densityDetector_left_integrable (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y) :
    Integrable (fun u : ℝ => densityDetectorIntegrand χ X s Y
      (((1 / 2 - s.re : ℝ) : ℂ) + u * I)) := by
  have hg : Integrable (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2))
  apply (hg.const_mul ((2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) *
    (16 / (s.re - 1 / 2)))).mono'
  · exact (densityDetectorIntegrand_line_continuous χ X s Y (by linarith) _
      (by linarith) (by linarith)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (densityDetector_left_bound χ X s hs hs1 Y hY)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDyadicPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_dyadic_partition (N J : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 (2 ^ J * N), a n) =
      (∑ n ∈ Finset.Icc 1 N, a n) +
        ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N), a n := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hM : 1 ≤ 2 ^ J * N := one_le_mul (one_le_pow₀ (by norm_num)) hN
    have hE : 2 ^ J * N ≤ 2 ^ (J + 1) * N := by rw [pow_succ]; nlinarith
    have he : Finset.Icc 1 (2 ^ (J + 1) * N) =
        Finset.Icc 1 (2 ^ J * N) ∪ Finset.Ioc (2 ^ J * N) (2 ^ (J + 1) * N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hd : Disjoint (Finset.Icc 1 (2 ^ J * N))
        (Finset.Ioc (2 ^ J * N) (2 ^ (J + 1) * N)) := by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      have hn' := (Finset.mem_Icc.mp hn).2
      have hm' := (Finset.mem_Ioc.mp hm).1
      omega
    rw [he, Finset.sum_union hd, ih, Finset.sum_range_succ]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter
open scoped BigOperators Topology Classical

 theorem densitySquareIntegralTerm_summable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) : Summable (densitySquareIntegralTerm χ s) := by
  have h := hasSum_integral_of_summable_integral_norm
    (fun n => densitySquareSeriesTerm_integrable χ s hs n)
    (densitySquareSeriesTerm_integral_summable χ s hs)
  exact h.summable.mul_left (2 * (Real.pi : ℂ))⁻¹

 @[simp] theorem densitySquareIntegralTerm_zero (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densitySquareIntegralTerm χ s 0 = 0 := by
  simp [densitySquareIntegralTerm, densitySquareSeriesTerm]

 theorem densitySquare_partial_limit (χ : PrimitiveComplexCharacter) (N : ℕ) (hN : 1 ≤ N)
    (t : ℝ) :
    Tendsto (fun J : ℕ => ∑ n ∈ Finset.Icc 1 (2 ^ J * N),
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n) atTop
        (𝓝 (densitySmoothedSquare χ (densityVerticalPoint (1 / 2) t))) := by
  let s := densityVerticalPoint (1 / 2) t
  have hs : s.re = 1 / 2 := by simp [s, densityVerticalPoint]
  have hc : Tendsto (fun J : ℕ => 2 ^ J * N + 1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
    intro J
    have h := Nat.le_mul_of_pos_right (2 ^ J) (by omega : 0 < N)
    omega
  have he (K : ℕ) : (∑ n ∈ Finset.Icc 1 K, densitySquareIntegralTerm χ s n) =
      ∑ n ∈ Finset.range (K + 1), densitySquareIntegralTerm χ s n := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    · intro n hn hnot
      have hn' := Finset.mem_range.mp hn
      have hzero : n = 0 := by
        by_contra hz
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [hzero]
  have h := ((densitySquareIntegralTerm_summable χ s hs).hasSum.tendsto_sum_nat).comp hc
  rw [← densitySmoothedSquare_series χ s hs] at h
  change Tendsto (fun J => ∑ n ∈ Finset.range (2 ^ J * N + 1), densitySquareIntegralTerm χ s n)
    atTop (𝓝 (densitySmoothedSquare χ s)) at h
  exact h.congr' (Filter.Eventually.of_forall (fun J => (he (2 ^ J * N)).symm))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFatou.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter MeasureTheory
open scoped Topology

 theorem density_integral_limit_bound (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (μ : Measure ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ n, Integrable (g n) μ) (hg0 : ∀ n t, 0 ≤ g n t)
    (hf : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t)))
    (hb : ∀ n, ∫ t, g n t ∂μ ≤ B) :
    Integrable f μ ∧ (∫ t, f t ∂μ) ≤ B := by
  have hf0 (t : ℝ) : 0 ≤ f t := ge_of_tendsto (hf t) (Filter.Eventually.of_forall (fun n => hg0 n t))
  have hfn : ∀ᵐ t ∂μ, Tendsto (fun n => g n t) atTop (𝓝 (f t)) := Filter.Eventually.of_forall hf
  have hn (n : ℕ) : (∫⁻ t, ‖g n t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, g n t ∂μ) := by
    simp_rw [Real.enorm_eq_ofReal (hg0 n _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hg n) (Filter.Eventually.of_forall (hg0 n))).symm
  have hlim : Filter.liminf (fun n => ∫⁻ t, ‖g n t‖ₑ ∂μ) atTop ≤ ENNReal.ofReal B := by
    apply liminf_le_of_frequently_le'
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => by
      rw [hn n]
      exact ENNReal.ofReal_le_ofReal (hb n)))
  have hint : Integrable f μ := integrable_of_tendsto hfn (fun n => (hg n).aestronglyMeasurable)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  refine ⟨hint, ?_⟩
  have hfat := (lintegral_enorm_le_liminf_of_tendsto hfn
    (fun n => (hg n).aestronglyMeasurable.aemeasurable.enorm)).trans hlim
  simp_rw [Real.enorm_eq_ofReal (hf0 _)] at hfat
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hfat

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDyadicShells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set Filter
open scoped Topology

noncomputable def densityHeightBall (T : ℝ) (j : ℕ) : Set ℝ :=
  Icc (-((2 : ℝ) ^ j * T)) ((2 : ℝ) ^ j * T)

noncomputable def densityHeightShell (T : ℝ) : ℕ → Set ℝ
  | 0 => densityHeightBall T 0
  | j + 1 => densityHeightBall T (j + 1) \ densityHeightBall T j

 theorem densityHeightBall_mem (T : ℝ) (j : ℕ) (x : ℝ) :
    x ∈ densityHeightBall T j ↔ |x| ≤ (2 : ℝ) ^ j * T := by
  exact abs_le.symm

 theorem densityHeightBall_mono (T : ℝ) (hT : 0 ≤ T) {i j : ℕ} (hij : i ≤ j) :
    densityHeightBall T i ⊆ densityHeightBall T j := by
  intro x hx
  rw [densityHeightBall_mem] at hx ⊢
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hT)

 theorem densityHeightShell_measurable (T : ℝ) (j : ℕ) : MeasurableSet (densityHeightShell T j) := by
  cases j with
  | zero => exact measurableSet_Icc
  | succ j => exact measurableSet_Icc.diff measurableSet_Icc

 theorem densityHeightShell_subset (T : ℝ) (j : ℕ) :
    densityHeightShell T j ⊆ densityHeightBall T j := by
  cases j with
  | zero => exact Set.Subset.rfl
  | succ j => exact Set.sdiff_subset

 theorem densityHeightShell_disjoint (T : ℝ) (hT : 0 ≤ T) :
    Pairwise (fun i j => Disjoint (densityHeightShell T i) (densityHeightShell T j)) := by
  have hd (i j : ℕ) (hij : i < j) : Disjoint (densityHeightShell T i) (densityHeightShell T j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2 (densityHeightBall_mono T hT (by omega) (densityHeightShell_subset T i hx))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hd i j h
  · exact (hd j i h).symm

 theorem densityHeightShell_cover (T : ℝ) (hT : 0 < T) :
    (⋃ j : ℕ, densityHeightShell T j) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hex : ∃ j : ℕ, |x| ≤ (2 : ℝ) ^ j * T := by
    have ht : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * T) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hT
    obtain ⟨j, hj⟩ := (ht.eventually (eventually_ge_atTop |x|)).exists
    exact ⟨j, hj⟩
  let j := Nat.find hex
  have hj : |x| ≤ (2 : ℝ) ^ j * T := Nat.find_spec hex
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  cases he : j with
  | zero => exact (densityHeightBall_mem T 0 x).mpr (by simpa only [he] using hj)
  | succ k =>
    change x ∈ densityHeightBall T (k + 1) \ densityHeightBall T k
    refine ⟨(densityHeightBall_mem T (k + 1) x).mpr (by simpa only [he] using hj), ?_⟩
    rw [densityHeightBall_mem]
    exact Nat.find_min hex (by omega : k < Nat.find hex)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityHeightWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set

noncomputable def densityHeightWeight (T x : ℝ) : ℝ := densityCubicWeight (x / T)

 theorem densityHeightWeight_nonneg (T x : ℝ) : 0 ≤ densityHeightWeight T x :=
  densityCubicWeight_nonneg _

 theorem densityHeightWeight_continuous (T : ℝ) : Continuous (densityHeightWeight T) := by
  unfold densityHeightWeight densityCubicWeight
  have hd : Continuous (fun x : ℝ => (1 + |x / T|) ^ 3) :=
    ((continuous_const.add (continuous_id.div_const T).abs).pow 3)
  exact (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).div hd (fun x =>
    pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (abs_nonneg (x / T))))))

 theorem densityHeightWeight_shell (T : ℝ) (hT : 0 < T) (j : ℕ) (x : ℝ)
    (hx : x ∈ densityHeightShell T (j + 1)) :
    densityHeightWeight T x ≤ (1 / 8 : ℝ) ^ j := by
  have ha : (2 : ℝ) ^ j * T < |x| := by
    have h := hx.2
    rw [densityHeightBall_mem] at h
    exact lt_of_not_ge h
  have hd : (2 : ℝ) ^ j ≤ 1 + |x / T| := by
    rw [abs_div, abs_of_pos hT]
    have hh : (2 : ℝ) ^ j < |x| / T := (lt_div_iff₀ hT).mpr ha
    linarith
  calc
    densityHeightWeight T x ≤ 1 / ((2 : ℝ) ^ j) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) hd 3
    _ = (1 / 8 : ℝ) ^ j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, one_div_pow]
      norm_num

 theorem density_height_energy_summable (k : ℕ) :
    Summable (fun j : ℕ => (j + 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ j) := by
  have h0 : Summable (fun j : ℕ => (j : ℝ) ^ k * (1 / 4 : ℝ) ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
  have h : Summable (fun j : ℕ => ((j + 2 : ℕ) : ℝ) ^ k * (1 / 4 : ℝ) ^ (j + 2)) :=
    (summable_nat_add_iff 2).mpr h0
  have hm := h.mul_right (16 : ℝ)
  convert hm using 1
  funext j
  push_cast
  rw [pow_add]
  ring

noncomputable def densityHeightEnergyConstant (k : ℕ) : ℝ :=
  1 + 2 * ∑' j : ℕ, (j + 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ j

 theorem densityHeightEnergyConstant_pos (k : ℕ) : 0 < densityHeightEnergyConstant k := by
  have hh : 0 ≤ ∑' j : ℕ, (j + 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ j := tsum_nonneg (fun _ => by positivity)
  unfold densityHeightEnergyConstant
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWeightedMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators

noncomputable def densityShellBudget (A : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => A
  | j + 1 => 2 * A * ((j + 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ j)

 theorem densityShellBudget_nonneg (A : ℝ) (hA : 0 ≤ A) (k j : ℕ) :
    0 ≤ densityShellBudget A k j := by
  cases j <;> simp only [densityShellBudget] <;> positivity

 theorem densityShellBudget_summable (A : ℝ) (k : ℕ) : Summable (densityShellBudget A k) := by
  apply (summable_nat_add_iff 1).mp
  exact (density_height_energy_summable k).mul_left (2 * A)

 theorem densityShellBudget_sum (A : ℝ) (k : ℕ) :
    (∑' j, densityShellBudget A k j) = A * densityHeightEnergyConstant k := by
  rw [(densityShellBudget_summable A k).tsum_eq_zero_add]
  simp only [densityShellBudget]
  rw [tsum_mul_left]
  unfold densityHeightEnergyConstant
  ring

 theorem density_weighted_shell_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (T : ℝ) (hT : 0 < T) (A : ℝ) (k : ℕ)
    (hball : ∀ j : ℕ, (∫ x in densityHeightBall T j, f x) ≤
      A * (2 : ℝ) ^ j * (j + 1 : ℝ) ^ k) (j : ℕ) :
    (∫ x in densityHeightShell T j, densityHeightWeight T x * f x) ≤
      densityShellBudget A k j := by
  have hi (j : ℕ) : IntegrableOn f (densityHeightBall T j) := hf.continuousOn.integrableOn_Icc
  have hiw (j : ℕ) : IntegrableOn (fun x => densityHeightWeight T x * f x) (densityHeightShell T j) :=
    (((densityHeightWeight_continuous T).mul hf).continuousOn.integrableOn_Icc).mono_set
      (densityHeightShell_subset T j)
  cases j with
  | zero =>
    apply (integral_mono (hiw 0) (hi 0) (fun x => ?_)).trans
    · simpa only [densityHeightShell, densityShellBudget, pow_zero, mul_one, Nat.cast_zero, zero_add, one_pow] using hball 0
    · exact mul_le_of_le_one_left (hf0 x) (densityCubicWeight_le_one _)
  | succ j =>
    have hsub : (∫ x in densityHeightShell T (j + 1), f x) ≤
        ∫ x in densityHeightBall T (j + 1), f x :=
      setIntegral_mono_set (hi (j + 1)) (Filter.Eventually.of_forall hf0)
        (Filter.Eventually.of_forall (fun _ hx => densityHeightShell_subset T (j + 1) hx))
    calc
      _ ≤ (1 / 8 : ℝ) ^ j * ∫ x in densityHeightShell T (j + 1), f x := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on (hiw (j + 1))
          (((hi (j + 1)).mono_set (densityHeightShell_subset T (j + 1))).const_mul _)
          (densityHeightShell_measurable T (j + 1))
        intro x hx
        exact mul_le_mul_of_nonneg_right (densityHeightWeight_shell T hT j x hx) (hf0 x)
      _ ≤ (1 / 8 : ℝ) ^ j * (A * (2 : ℝ) ^ (j + 1) * (j + 1 + 1 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (hsub.trans (by
          simpa only [Nat.cast_add, Nat.cast_one] using hball (j + 1))) (by positivity)
      _ = densityShellBudget A k (j + 1) := by
        simp only [densityShellBudget, pow_succ]
        have he : (1 / 8 : ℝ) ^ j * (2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
          rw [← mul_pow]
          norm_num
        rw [show (j + 1 + 1 : ℝ) = j + 2 by ring]
        calc
          _ = 2 * A * (j + 2 : ℝ) ^ k * ((1 / 8 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
          _ = _ := by rw [he]; ring

 theorem density_weighted_moment (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (T : ℝ) (hT : 0 < T) (A : ℝ) (_hA : 0 ≤ A) (k : ℕ)
    (hball : ∀ j : ℕ, (∫ x in densityHeightBall T j, f x) ≤
      A * (2 : ℝ) ^ j * (j + 1 : ℝ) ^ k) :
    Integrable (fun x => densityHeightWeight T x * f x) ∧
      (∫ x, densityHeightWeight T x * f x) ≤ A * densityHeightEnergyConstant k := by
  let g := fun x => densityHeightWeight T x * f x
  have hg0 (x : ℝ) : 0 ≤ g x := mul_nonneg (densityHeightWeight_nonneg T x) (hf0 x)
  have hi (j : ℕ) : IntegrableOn g (densityHeightShell T j) :=
    (((densityHeightWeight_continuous T).mul hf).continuousOn.integrableOn_Icc).mono_set
      (densityHeightShell_subset T j)
  have hb (j : ℕ) : (∫ x in densityHeightShell T j, g x) ≤ densityShellBudget A k j :=
    density_weighted_shell_bound f hf hf0 T hT A k hball j
  have hsum : Summable (fun j => ∫ x in densityHeightShell T j, g x) :=
    (densityShellBudget_summable A k).of_nonneg_of_le
      (fun j => integral_nonneg (fun x => hg0 x)) hb
  have hnorm : Summable (fun j => ∫ x in densityHeightShell T j, ‖g x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hsum
  have hgi := integrableOn_iUnion_of_summable_integral_norm hi hnorm
  rw [densityHeightShell_cover T hT, integrableOn_univ] at hgi
  refine ⟨hgi, ?_⟩
  have he := integral_iUnion (densityHeightShell_measurable T)
    (densityHeightShell_disjoint T hT.le) (show IntegrableOn g (⋃ j, densityHeightShell T j) by
      rwa [densityHeightShell_cover T hT, integrableOn_univ])
  rw [densityHeightShell_cover T hT, setIntegral_univ] at he
  change (∫ x, g x) ≤ _
  rw [he, ← densityShellBudget_sum A k]
  exact hsum.tsum_le_tsum hb (densityShellBudget_summable A k)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityHeadCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityKernelCost_log (N Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 1 ≤ T)
    (hN : 1 ≤ Real.log N) (hscale : 10 * (Q : ℝ) * T ≤ N) :
    densityKernelCost Q T (1 / Real.log N) ≤
      densityKernelConstant * Real.exp 1 * Real.log N := by
  have hNp : (0 : ℝ) < N := by
    have hq : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hB : 0 < 10 * (Q : ℝ) * T := by positivity
    exact hB.trans_le hscale
  have hc : 0 < 1 / Real.log N := div_pos zero_lt_one (by linarith)
  have hpow : (N : ℝ) ^ (1 / Real.log N) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hNp]
    congr 1
    field_simp
  unfold densityKernelCost
  calc
    _ ≤ densityKernelConstant * (N : ℝ) ^ (1 / Real.log N) / (1 / Real.log N) := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hscale hc.le) densityKernelConstant_pos.le
    _ = _ := by rw [hpow]; field_simp

 theorem densityFiniteSquare_head_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      1 ≤ Real.log N → 10 * (Q : ℝ) * T ≤ N →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ n ∈ Finset.Icc 1 N,
          densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6 := by
  obtain ⟨C, hC, hb⟩ := densityFiniteSquare_mean
  refine ⟨16 * C * (densityKernelConstant * Real.exp 1) ^ 2, by
    have := densityKernelConstant_pos
    positivity, ?_⟩
  intro N Q hQ T hT hN hscale F hF
  let c : ℝ := 1 / Real.log N
  have hc : 0 < c := div_pos zero_lt_one (by linarith)
  have hc1 : c ≤ 1 := by dsimp [c]; exact (div_le_one (by linarith)).mpr hN
  have h := hb N Q hQ T c hT hc hc1 (Finset.Icc 1 N) (fun _ hn => hn) F hF
  have he := density_divisor_shifted_head N c hc.le
  have hk := densityKernelCost_log N Q hQ T hT hN hscale
  have hlog : (1 + Real.log N) ^ 4 ≤ 16 * (Real.log N) ^ 4 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N)
      (by linarith : 1 + Real.log N ≤ 2 * Real.log N) 4
    nlinarith
  calc
    _ ≤ C * (densityKernelCost Q T c) ^ 2 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) *
        (1 + Real.log N) ^ 4 := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ ≤ C * (densityKernelConstant * Real.exp 1 * Real.log N) ^ 2 *
        ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (16 * (Real.log N) ^ 4) := by
      apply mul_le_mul _ hlog (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (densityKernelCost_pos Q hQ T c hT hc).le hk 2) hC.le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPartialMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityFiniteSquare_partial_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q → ∀ T : ℝ,
      1 ≤ T → 1 ≤ Real.log N → 10 * (Q : ℝ) * T ≤ N → ∀ J : ℕ,
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ n ∈ Finset.Icc 1 (2 ^ J * N),
          densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6 := by
  obtain ⟨CH, hCH, hhead⟩ := densityFiniteSquare_head_mean
  obtain ⟨CT, hCT, htail⟩ := densityFiniteSquare_tail_assembly
  refine ⟨2 * CH + 16 * CT, by positivity, ?_⟩
  intro N Q hN hQ T hT hL hscale J F hF
  let H := fun (χ : PrimitiveComplexCharacter) (t : ℝ) =>
    ∑ n ∈ Finset.Icc 1 N, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n
  let R := fun (χ : PrimitiveComplexCharacter) (t : ℝ) =>
    ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n
  have hH (χ : PrimitiveComplexCharacter) : ContinuousOn (H χ) (Icc (-T) T) :=
    densityFiniteSquare_continuousOn χ _ (fun n hn => (Finset.mem_Icc.mp hn).1) T hT
  have hR (χ : PrimitiveComplexCharacter) : ContinuousOn (R χ) (Icc (-T) T) := by
    apply continuousOn_finsetSum
    intro j _
    apply densityFiniteSquare_continuousOn χ _ _ T hT
    intro n hn
    have hn' := (Finset.mem_Ioc.mp hn).1
    omega
  have hpoint (χ : PrimitiveComplexCharacter) (t : ℝ) :
      ‖H χ t + R χ t‖ ^ 2 ≤ 2 * ‖H χ t‖ ^ 2 + 2 * ‖R χ t‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (H χ t) (R χ t)) 2
    nlinarith [sq_nonneg (‖H χ t‖ - ‖R χ t‖)]
  have hm (χ : PrimitiveComplexCharacter) :
      (∫ t in Icc (-T) T, ‖H χ t + R χ t‖ ^ 2) ≤
        2 * (∫ t in Icc (-T) T, ‖H χ t‖ ^ 2) +
          2 * (∫ t in Icc (-T) T, ‖R χ t‖ ^ 2) := by
    have hh : Integrable (fun t => ‖H χ t‖ ^ 2) (volume.restrict (Icc (-T) T)) :=
      ((hH χ).norm.pow 2).integrableOn_Icc
    have hr : Integrable (fun t => ‖R χ t‖ ^ 2) (volume.restrict (Icc (-T) T)) :=
      ((hR χ).norm.pow 2).integrableOn_Icc
    have hi := (hh.const_mul 2).add (hr.const_mul 2)
    have hb := integral_mono (((hH χ).add (hR χ)).norm.pow 2).integrableOn_Icc hi (hpoint χ)
    simp only [Pi.add_apply, Pi.pow_apply] at hb
    have hadd := integral_add (hh.const_mul 2) (hr.const_mul 2)
    rw [hadd, integral_const_mul, integral_const_mul] at hb
    exact hb
  have hlog : (1 + Real.log N) ^ 3 ≤ 8 * (Real.log N) ^ 6 := by
    have hbase : 1 + Real.log N ≤ 2 * (Real.log N) ^ 2 := by nlinarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N) hbase 3
    nlinarith
  calc
    _ = ∑ χ ∈ F, ∫ t in Icc (-T) T, ‖H χ t + R χ t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro χ _
      apply integral_congr_ae
      filter_upwards with t
      rw [density_dyadic_partition N J hN]
    _ ≤ ∑ χ ∈ F, (2 * (∫ t in Icc (-T) T, ‖H χ t‖ ^ 2) +
        2 * (∫ t in Icc (-T) T, ‖R χ t‖ ^ 2)) := Finset.sum_le_sum (fun χ _ => hm χ)
    _ = 2 * (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖H χ t‖ ^ 2) +
        2 * (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖R χ t‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (CH * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6) +
        2 * (CT * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log N) ^ 3) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hhead N Q hQ T hT hL hscale F hF) (by norm_num))
        (mul_le_mul_of_nonneg_left (htail N Q hN hQ T hT hscale J F hF) (by norm_num))
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ 2 * CT * ((N : ℝ) + (Q : ℝ) ^ 2 * T) by positivity)
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySmoothedMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter Set
open scoped BigOperators Topology Classical

 theorem densitySmoothedSquare_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q → ∀ T : ℝ,
      1 ≤ T → 1 ≤ Real.log N → 10 * (Q : ℝ) * T ≤ N →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∀ χ ∈ F, Integrable (fun t =>
        ‖densitySmoothedSquare χ (densityVerticalPoint (1 / 2) t)‖ ^ 2)
          (volume.restrict (Icc (-T) T))) ∧
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖densitySmoothedSquare χ (densityVerticalPoint (1 / 2) t)‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6 := by
  obtain ⟨C, hC, hb⟩ := densityFiniteSquare_partial_mean
  refine ⟨C, hC, ?_⟩
  intro N Q hN hQ T hT hL hscale F hF
  let p := fun (J : ℕ) (χ : PrimitiveComplexCharacter) (t : ℝ) =>
    ‖∑ n ∈ Finset.Icc 1 (2 ^ J * N),
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2
  let f := fun (χ : PrimitiveComplexCharacter) (t : ℝ) =>
    ‖densitySmoothedSquare χ (densityVerticalPoint (1 / 2) t)‖ ^ 2
  have hp (J : ℕ) (χ : PrimitiveComplexCharacter) :
      Integrable (p J χ) (volume.restrict (Icc (-T) T)) :=
    ((densityFiniteSquare_continuousOn χ _ (fun n hn => (Finset.mem_Icc.mp hn).1) T hT).norm.pow 2).integrableOn_Icc
  have ht (χ : PrimitiveComplexCharacter) (t : ℝ) :
      Tendsto (fun J => p J χ t) atTop (𝓝 (f χ t)) :=
    ((densitySquare_partial_limit χ N hN t).norm).pow 2
  have hsum : Integrable (fun t => ∑ χ ∈ F, f χ t) (volume.restrict (Icc (-T) T)) ∧
      (∫ t in Icc (-T) T, ∑ χ ∈ F, f χ t) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6 := by
    apply density_integral_limit_bound (fun J t => ∑ χ ∈ F, p J χ t)
      (fun t => ∑ χ ∈ F, f χ t) _ _ (by positivity)
    · intro J
      exact integrable_finsetSum F (fun χ _ => hp J χ)
    · intro J t
      exact Finset.sum_nonneg (fun χ _ => sq_nonneg _)
    · intro t
      exact tendsto_finsetSum F (fun χ _ => ht χ t)
    · intro J
      rw [integral_finsetSum F (fun χ _ => hp J χ)]
      exact hb N Q hN hQ T hT hL hscale J F hF
  have hi (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      Integrable (f χ) (volume.restrict (Icc (-T) T)) := by
    apply hsum.1.mono'
    · exact aestronglyMeasurable_of_tendsto_ae atTop (fun J => (hp J χ).aestronglyMeasurable)
        (Filter.Eventually.of_forall (ht χ))
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun ψ => f ψ t) (fun ψ _ => sq_nonneg _) hχ
  refine ⟨hi, ?_⟩
  simpa only [integral_finsetSum F hi] using hsum.2

end Ostmann

end OAI

end

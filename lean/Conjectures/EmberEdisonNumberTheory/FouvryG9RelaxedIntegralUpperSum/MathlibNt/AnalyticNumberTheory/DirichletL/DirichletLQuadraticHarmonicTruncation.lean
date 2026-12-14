import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConjugation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticHarmonicTruncation (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex Finset

namespace DirichletCharacter

open DirichletLAbelWeightVariation DirichletLConditionalValueSeries

variable {q : ℕ} [NeZero q]

noncomputable def quadraticHarmonicTruncation
    (χ : DirichletCharacter ℂ q) (m : ℕ) : ℝ :=
  (∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n).re

theorem norm_LFunction_one_sub_harmonic_sum_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n‖ ≤
      2 * (q : ℝ) / (m : ℝ) := by
  have htail := norm_orderedValueSeries_sub_sum_range_le
    χ hχ (1 : ℂ) (by norm_num) hm
  rw [orderedValueSeries_eq_LFunction_of_re_pos χ hχ (1 : ℂ) (by norm_num)] at htail
  calc
    _ ≤ (q : ℝ) * ((m : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
      simpa [Real.rpow_neg_one] using htail
    _ = 2 * (q : ℝ) / (m : ℝ) := by
      rw [div_eq_mul_inv]
      ring

theorem abs_LFunction_one_re_sub_quadraticHarmonicTruncation_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(χ.LFunction 1).re - quadraticHarmonicTruncation χ m| ≤
      2 * (q : ℝ) / (m : ℝ) := by
  have hnorm := norm_LFunction_one_sub_harmonic_sum_le χ hχ hm
  have hre := Complex.abs_re_le_norm
    (χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n)
  have hre' :
      |(χ.LFunction 1).re - quadraticHarmonicTruncation χ m| ≤
        ‖χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n‖ := by
    simpa [quadraticHarmonicTruncation] using hre
  exact hre'.trans hnorm

end DirichletCharacter

import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveActiveCellIntegral

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/paper/landau_lpf_1_323.tex#L942
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveStrictIntegralThreshold : ((by
  exact ∀ (active : Finset ℕ) (H : ℝ → ℝ),
    (∀ i ∈ active, i < 1200) →
    IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α)) MeasureTheory.volume (7 / 6) (5 / 4) →
    (∀ i ∈ active, ∀ α ∈ Set.Icc (7 / 6 + (i : ℝ) / 14400)
        (7 / 6 + ((i : ℝ) + 1) / 14400),
      ((Landau.recursiveCellData 1200 300 160 i).saving : ℝ) / 10^12 ≤ max 0 (4 * α - H α)) →
    460800000000000 < ∑ i ∈ active, (Landau.recursiveCellData 1200 300 160 i).saving →
    (4 / 125 : ℝ) < ∫ α in (7 / 6 : ℝ)..(5 / 4 : ℝ), max 0 (4 * α - H α))) := by
  intro active H hactive hint hlo hbudget
  let h : ℝ := 1 / (12 * (1200 : ℝ))
  have hw : h = (1 : ℝ) / 14400 := by norm_num [h]
  have hend : (7 / 6 : ℝ) + (1200 : ℝ) * h = 5 / 4 := by norm_num [h]
  have hint' : IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α))
      MeasureTheory.volume (7 / 6) (7 / 6 + (1200 : ℝ) * h) := by
    rw [hend]
    exact hint
  have hlo' (i : ℕ) (hi : i ∈ active)
      (α : ℝ) (hα : α ∈ Set.Icc (7 / 6 + (i : ℝ) * h) (7 / 6 + ((i : ℝ) + 1) * h)) :
      ((Landau.recursiveCellData 1200 300 160 i).saving : ℝ) / 10^12 ≤ max 0 (4 * α - H α) := by
    apply hlo i hi α
    simpa only [hw, div_eq_mul_inv, one_mul] using hα
  have hInt := Conjectures.EmberEdisonNumberTheory.LandauRecursiveActiveCellIntegral
    1200 300 160 active H (by norm_num) hactive hint' hlo'
  change h * ((∑ i ∈ active, ((Landau.recursiveCellData 1200 300 160 i).saving : ℝ)) / 10^12)
    ≤ ∫ α in (7 / 6 : ℝ)..(7 / 6 + 1200 * h), max 0 (4 * α - H α) at hInt
  rw [hend] at hInt
  refine lt_of_lt_of_le ?_ hInt
  have hcast : (460800000000000 : ℝ) <
      ∑ i ∈ active, ((Landau.recursiveCellData 1200 300 160 i).saving : ℝ) := by
    exact_mod_cast hbudget
  calc
    (4 / 125 : ℝ) = h * ((460800000000000 : ℝ) / 10^12) := by norm_num [h]
    _ < _ := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hcast (by norm_num)) (by positivity)

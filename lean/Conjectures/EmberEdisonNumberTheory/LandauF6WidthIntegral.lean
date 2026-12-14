import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanF6Midpoint.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauF6WidthIntegral : (by
  exact
    let W : ℝ := ∫ x in (7 / 6 : ℝ)..(5 / 4 : ℝ), 1 / (x - 1) + 4 - 6 / (2 - x)
    W = Real.log (3 / 2) + 1 / 3 - 6 * Real.log (10 / 9) ∧
      (149403 / 2500000 : ℝ) < (5607 / 10000 : ℝ) * W) := by
  dsimp only
  let a : ℝ := 7 / 6
  let b : ℝ := 5 / 4
  let width := fun x : ℝ => 1 / (x - 1) + 4 - 6 / (2 - x)
  let F := fun x : ℝ => Real.log (x - 1) + 4 * x + 6 * Real.log (2 - x)
  have hab : a ≤ b := by norm_num [a, b]
  have integrable : IntervalIntegrable width MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have left : ∀ x ∈ Set.Icc a b, x - 1 ≠ 0 := by
      intro x hx
      dsimp [a] at hx
      linarith [hx.1]
    have right : ∀ x ∈ Set.Icc a b, 2 - x ≠ 0 := by
      intro x hx
      dsimp [b] at hx
      linarith [hx.2]
    unfold width
    exact ((continuousOn_const.div (continuous_id.sub continuous_const).continuousOn left).add
      continuousOn_const).sub (continuousOn_const.div
        (continuous_const.sub continuous_id).continuousOn right)
  have derivative : ∀ x ∈ Set.uIcc a b, HasDerivAt F (width x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hleft : x - 1 ≠ 0 := by dsimp [a] at hx; linarith [hx.1]
    have hright : 2 - x ≠ 0 := by dsimp [b] at hx; linarith [hx.2]
    have first := ((hasDerivAt_id x).sub_const 1).log hleft
    have second := ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).log hright
    have linear := (hasDerivAt_id x).const_mul (4 : ℝ)
    convert (first.add linear).add (second.const_mul (6 : ℝ)) using 1
    · rfl
    · simp only [width, id_eq, Pi.sub_apply, mul_one, zero_sub, neg_div]
      ring
  have evaluation : (∫ x in a..b, width x) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt derivative integrable
  have logLeft : Real.log (b - 1) - Real.log (a - 1) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num [b]) (by norm_num [a])]
    norm_num [a, b]
  have logRight : Real.log (2 - a) - Real.log (2 - b) = Real.log (10 / 9) := by
    rw [← Real.log_div (by norm_num [a]) (by norm_num [b])]
    norm_num [a, b]
  have hba : b - a = 1 / 12 := by norm_num [a, b]
  have closedForm : (∫ x in a..b, width x) = Real.log (3 / 2) + 1 / 3 - 6 * Real.log (10 / 9) := by
    rw [evaluation]
    dsimp only [F]
    linarith only [logLeft, logRight, hba]
  change _ ∧ (149403 / 2500000 : ℝ) < (5607 / 10000 : ℝ) * (∫ x in a..b, width x)
  refine ⟨closedForm, ?_⟩
  rw [closedForm]
  have lower := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 3
  have upper := Real.log_div_le_sum_range_add (x := (1 / 19 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at lower upper
  linarith only [lower, upper]

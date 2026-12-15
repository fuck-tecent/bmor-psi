import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.TriangleLogSaving.R02a : (∀ u : ℝ, |u| ≤ 1 → 2 * Real.cosh (2*u) ≤ 8) := by
  intro u hu
  have h1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  have h2u_le : 2 * u ≤ 2 := by linarith
  have h2u_ge : -2 ≤ 2 * u := by linarith
  have hcosh : 2 * Real.cosh (2 * u) = Real.exp (2 * u) + (Real.exp (2 * u))⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg]
    ring
  rw [hcosh]
  set t : ℝ := Real.exp (2 * u)
  have ht_pos : 0 < t := Real.exp_pos (2 * u)
  have he2_eq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hle_e2 : t ≤ Real.exp 2 := Real.exp_le_exp.mpr h2u_le
  have hge_em2 : (Real.exp 2)⁻¹ ≤ t := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr h2u_ge
  have hprod : 0 ≤ (Real.exp 2 - t) * (t - (Real.exp 2)⁻¹) :=
    mul_nonneg (sub_nonneg.mpr hle_e2) (sub_nonneg.mpr hge_em2)
  have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hbound : t + t⁻¹ ≤ Real.exp 2 + (Real.exp 2)⁻¹ := by
    have hmul : (t + t⁻¹) * t ≤ (Real.exp 2 + (Real.exp 2)⁻¹) * t := by
      have hne : Real.exp 2 ≠ 0 := he2_pos.ne'
      have htne : t ≠ 0 := ht_pos.ne'
      have h1' : (t + t⁻¹) * t = t * t + 1 := by field_simp
      have h2' : (Real.exp 2 + (Real.exp 2)⁻¹) * t = Real.exp 2 * t + (Real.exp 2)⁻¹ * t := by ring
      have hexp : (Real.exp 2 - t) * (t - (Real.exp 2)⁻¹) =
          Real.exp 2 * t + (Real.exp 2)⁻¹ * t - (t * t + 1) := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_right hmul ht_pos
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2_lt : Real.exp 2 < 7.4 := by
    rw [he2_eq]
    nlinarith
  have he2_gt : (4 : ℝ) < Real.exp 2 := by
    rw [he2_eq]
    nlinarith
  have hem2_lt : (Real.exp 2)⁻¹ < (1 / 4 : ℝ) := by
    have hinv : (Real.exp 2)⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he2_gt
    linarith
  linarith

import Mathlib

theorem Conjectures.Goldbach.SynthB47SierpinskiGaussCircleAnnulusThreshold : (letI := Classical.propDecidable;
∀ (R2 : ℝ → ℝ) (C_S X H : ℝ),
  0 < C_S → 1 ≤ X → 0 < H → H ≤ X →
  (∀ x : ℝ, 1 ≤ x → |R2 x - Real.pi * x| ≤ C_S * x ^ ((1 : ℝ) / 3)) →
  (|(R2 (X + H) - R2 X) - Real.pi * H| ≤ 3 * C_S * X ^ ((1 : ℝ) / 3)) ∧
  ((3 * C_S / Real.pi) * X ^ ((1 : ℝ) / 3) < H → 0 < R2 (X + H) - R2 X)) := by
  intro R2 C X H hC hX hH hHX hR
  have h1 := hR (X + H) (by linarith)
  have h2 := hR X hX
  have ha : 0 ≤ X ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hb : (X + H) ^ ((1 : ℝ) / 3) ≤ 2 * X ^ ((1 : ℝ) / 3) := by
    have e1 : (X + H) ^ ((1 : ℝ) / 3) ≤ (2 * X) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have e2 : (2 * X) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 3) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have e3 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
        (show (1 : ℝ) / 3 ≤ 1 by norm_num)
      simpa using this
    rw [e2] at e1
    nlinarith
  have hCb : C * (X + H) ^ ((1 : ℝ) / 3) ≤ C * (2 * X ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hb hC.le
  have hi : |(R2 (X + H) - R2 X) - Real.pi * H| ≤ 3 * C * X ^ ((1 : ℝ) / 3) := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨hi, fun hlt => ?_⟩
  have hp := Real.pi_pos
  have h3 : 3 * C * X ^ ((1 : ℝ) / 3) < Real.pi * H := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at hlt
    linarith
  rw [abs_le] at hi
  linarith [hi.1]

import Mathlib

namespace TpT

theorem decay (q T : ℕ) (hT : 1 ≤ T) (ht : T < q) (σ δ C g x : ℝ)
    (hσ : 0 < σ) (hx : 0 ≤ x) (h : x*(q:ℝ)^2 ≤ C*(q:ℝ)^δ*g) :
    x ≤ C * (T:ℝ)^(-σ) * (g/(q:ℝ)^(2-δ-σ)) := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht' : (T : ℝ) < q := by exact_mod_cast ht
  have hq : 0 < (q : ℝ) := hT'.trans ht'
  calc
    x ≤ C*g / ((T:ℝ)^σ * (q:ℝ)^(2-δ-σ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ x * ((q:ℝ)^σ * (q:ℝ)^(2-δ-σ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hT'.le ht'.le hσ.le) (by positivity)) hx
        _ = x * (q:ℝ)^2 / (q:ℝ)^δ := by
          rw [← Real.rpow_add hq, show σ + (2-δ-σ) = 2-δ by ring,
            Real.rpow_sub hq, Real.rpow_two, mul_div_assoc]
        _ ≤ C*g := by
          apply (div_le_iff₀ (by positivity)).mpr
          exact h.trans_eq (by ring)
    _ = C * (T:ℝ)^(-σ) * (g/(q:ℝ)^(2-δ-σ)) := by
      rw [Real.rpow_neg hT'.le]
      ring

end TpT

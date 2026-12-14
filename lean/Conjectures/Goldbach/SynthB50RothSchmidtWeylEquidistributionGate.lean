import Mathlib

namespace Conjectures.Goldbach.SynthB50RothSchmidtWeylEquidistributionGateAux

theorem logN (N : ℝ) (hN : 3 ≤ N) : 1 < Real.log N := by
  have hN0 : 0 < N := by linarith
  have he3 : Real.exp 1 < 3 := by
    first
      | exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      | exact Real.exp_one_lt_three
  exact (Real.lt_log_iff_exp_lt hN0).mpr (by linarith)

theorem cross (N c_S c_R : ℝ) (hN : 3 ≤ N) (hcS : 0 < c_S) (hcR : 0 < c_R)
    (h : Real.exp ((c_R / c_S) ^ 2) < N) :
    c_R * Real.sqrt (Real.log N) / N < c_S * Real.log N / N := by
  have hN0 : 0 < N := by linarith
  have hL1 := logN N hN
  have hL0 : 0 < Real.log N := by linarith
  have hsL : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hL0
  have h1 : (c_R / c_S) ^ 2 < Real.log N := (Real.lt_log_iff_exp_lt hN0).mpr h
  have h2 : c_R / c_S < Real.sqrt (Real.log N) := (Real.lt_sqrt (by positivity)).mpr h1
  rw [div_lt_iff₀ hcS] at h2
  apply div_lt_div_of_pos_right _ hN0
  nlinarith [Real.mul_self_sqrt hL0.le, mul_lt_mul_of_pos_right h2 hsL]

end Conjectures.Goldbach.SynthB50RothSchmidtWeylEquidistributionGateAux

theorem Conjectures.Goldbach.SynthB50RothSchmidtWeylEquidistributionGate : (letI := Classical.propDecidable;
∀ (N D_N D_star c_S c_R eps p : ℝ),
  3 ≤ N → 0 < c_S → 0 < c_R → 0 < eps → 0 ≤ D_star →
  (Real.exp ((c_R / c_S) ^ 2) < N) →
  (c_S * Real.log N / N ≤ D_N ∧ D_N ≤ eps) →
  (c_R * Real.sqrt (Real.log N) ≤ N * D_star) →
  (c_R * Real.sqrt (Real.log N) / N < c_S * Real.log N / N) ∧
  (c_R * Real.sqrt (Real.log N) / N ≤ D_star) ∧
  (c_S / eps ≤ N / Real.log N) ∧
  (p * (1 - p) ≤ (1 : ℝ) / 4)) := by
  intro N D_N D_star c_S c_R eps p hN hcS hcR heps hDs hexp hD hR
  have hN0 : 0 < N := by linarith
  have hL1 := Conjectures.Goldbach.SynthB50RothSchmidtWeylEquidistributionGateAux.logN N hN
  have hL0 : 0 < Real.log N := by linarith
  refine ⟨Conjectures.Goldbach.SynthB50RothSchmidtWeylEquidistributionGateAux.cross N c_S c_R hN hcS hcR hexp, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN0]
    linarith [mul_comm N D_star]
  · have h1 : c_S * Real.log N / N ≤ eps := le_trans hD.1 hD.2
    rw [div_le_iff₀ hN0] at h1
    rw [div_le_div_iff₀ heps hL0]
    linarith [mul_comm N eps]
  · nlinarith [sq_nonneg (p - 1 / 2)]

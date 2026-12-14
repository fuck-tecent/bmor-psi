import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

namespace Slim

/-- The reciprocal strip meets the error and support conditions for concentration. -/
theorem strip_loss (N c C : ℝ) (H Z : ℕ) (hN : 3 ≤ N) (hc : 0 < c) (hH : 5 ≤ H)
    (hC : 1 ≤ C) (hZ : 2 ≤ (Z:ℝ)) (hlo : (Z:ℝ)^16 ≤ N) (hhi : N ≤ (Z:ℝ)^32)
    (hw : 2 * (H:ℝ) ≤ c * (Z:ℝ)^2) :
    (1 + C * (2*H*N/c) * Real.sqrt (2*H*N/c) / N) * (Z:ℝ)^2 ≤ C * (c*N) ∧
      2*(2*H*N/c) ≤ (Z:ℝ)^64 := by
  let z := (Z:ℝ)
  let Y := 2*(H:ℝ)*N/c
  have hz : 1 ≤ z := by unfold z; linarith
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hN0 : 0 < N := by linarith
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hYN : Y ≤ z^2*N := by
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ c*z^2*N := mul_le_mul_of_nonneg_right hw hN0.le
      _ = _ := by ring
  have hsY : Real.sqrt Y ≤ z * Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [Real.sq_sqrt hY, mul_pow, Real.sq_sqrt hN0.le]
  have hsN : z^8 ≤ Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hN0.le, ← pow_mul]
    exact hlo
  have h1 : 1 ≤ C*z^3*Real.sqrt N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hz))
      ((show 1 ≤ z^8 from one_le_pow₀ hz).trans hsN)
  have h2 : C * Y * Real.sqrt Y / N ≤ C*z^3*Real.sqrt N := by
    apply (div_le_iff₀ hN0).mpr
    calc
      _ ≤ C * (z^2*N) * (z * Real.sqrt N) := by gcongr
      _ = _ := by ring
  have h3 : 2*z^5 ≤ c*Real.sqrt N := by
    have hcz : 2 ≤ c*z^2 := le_trans (by
      have : (5:ℝ) ≤ H := by exact_mod_cast hH
      linarith) hw
    have hz7 : z^7 ≤ Real.sqrt N := (pow_le_pow_right₀ hz (by norm_num : 7 ≤ 8)).trans hsN
    apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    calc
      _ = 2*z^7 := by ring
      _ ≤ (c*z^2)*Real.sqrt N := by gcongr
      _ = _ := by ring
  constructor
  · calc
      _ ≤ (C*z^3*Real.sqrt N + C*z^3*Real.sqrt N)*z^2 :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg z)
      _ = C*(2*z^5)*Real.sqrt N := by ring
      _ ≤ C*(c*Real.sqrt N)*Real.sqrt N := by gcongr
      _ = C*(c*N) := by rw [mul_assoc, mul_assoc c, ← sq, Real.sq_sqrt hN0.le]
  · calc
      _ ≤ 2*(z^2*N) := by gcongr
      _ ≤ z*(z^2*z^32) := by gcongr
      _ = z^35 := by ring
      _ ≤ z^64 := pow_le_pow_right₀ hz (by norm_num)

end Slim

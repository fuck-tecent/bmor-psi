import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryKernelPositive

namespace Goldbach.IsolatedLoggap

open Filter IsolatedGoldbach.TernaryMajor
open scoped Topology

theorem eventually_singularIntegral_re_lower :
    ∀ᶠ B : ℝ in atTop, 1/2304 ≤ (singularIntegral B).re := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_singularIntegral
  exact (h.eventually_const_lt (show (1/2304 : ℝ) < (∫ t : ℝ, singularIntegrand t).re by
    exact (by norm_num : (1/2304 : ℝ) < 1/1152).trans_le singular_integral_positive)).mono
      fun _ hb => hb.le

theorem coveringWeight_main_scale {N W : ℕ} {κ : ℝ} (hN : 0 < N) (hW : 0 < W)
    (hWκ : (W : ℝ) ≤ (N : ℝ)^κ) :
    (N : ℝ)^(2-2*κ : ℝ) ≤ (W : ℝ)/(W.totient : ℝ)^3 * (N : ℝ)^2 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hφ : 0 < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)
  have hφW : (W.totient : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  calc
    (N : ℝ)^(2-2*κ : ℝ) = (N : ℝ)^2 / ((N : ℝ)^κ)^2 := by
      rw [Real.rpow_sub hn, Real.rpow_two, mul_comm (2 : ℝ) κ, Real.rpow_mul hn.le, Real.rpow_two]
    _ ≤ (N : ℝ)^2 / (W : ℝ)^2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hw) (pow_le_pow_left₀ hw.le hWκ _)
    _ = W / ((W : ℝ)^3) * (N : ℝ)^2 := by field_simp
    _ ≤ (W : ℝ)/(W.totient : ℝ)^3 * (N : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hw.le (pow_pos hφ _)
        (pow_le_pow_left₀ hφ.le hφW _)) (sq_nonneg _)

end Goldbach.IsolatedLoggap

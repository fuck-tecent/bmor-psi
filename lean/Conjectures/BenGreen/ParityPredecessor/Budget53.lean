import Conjectures.BenGreen.ParityPredecessor.Base53

noncomputable section
open Filter

namespace BG53

theorem budget53_exp :
    ∀ᶠ L : ℝ in atTop, L ^ (22:ℕ) ≤ Real.exp (L ^ ((1:ℝ) / 2 / 8)) := by
  have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2 / 8)).bound
    (by norm_num : (0:ℝ) < 1/22)
  filter_upwards [eventually_ge_atTop 1, hb] with L hL h
  have hl := zero_lt_one.trans_le hL
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (by positivity : 0 ≤ L ^ ((1:ℝ) / 2 / 8))] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  norm_num
  linarith only [h]

theorem budget53_bound (L H : ℝ) (k : ℕ) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (he : L ^ (22:ℕ) ≤ Real.exp (L ^ ((1:ℝ) / 2 / 8)))
    (hk : 30 * (3:ℝ) ^ k + 8 * (k:ℝ) + 1 ≤ L) :
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * H * L ^ (-(100:ℝ) / 2) +
      8 * (k : ℝ) * L ^ (1:ℝ) * H / Real.exp (L ^ ((1:ℝ) / 2 / 8)) +
      H * L ^ ((1:ℝ) - 100 - 5) ≤ H / L^20 := by
  have hl := zero_lt_one.trans_le hL
  have hf : ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) ≤ 5 * L := by
    push_cast
    linarith only [hL, Nat.floor_le (show 0 ≤ 2 * L by positivity)]
  have h₁ : L ^ (-(100:ℝ) / 2) ≤ (L ^ (22:ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hl.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : L ^ ((1:ℝ) - 100 - 5) ≤ (L ^ (22:ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hl.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  rw [Real.rpow_one]
  refine (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 6))
      (by positivity : 0 ≤ (3:ℝ)^k)) hH) h₁ (by positivity) (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) he))
    (mul_le_mul (show H ≤ L * H by simpa using mul_le_mul_of_nonneg_right hL hH)
      h₂ (by positivity) (by positivity))).trans ?_
  calc
    _ = (30 * (3:ℝ) ^ k + 8 * (k:ℝ) + 1) * (L * H) / L ^ 22 := by ring
    _ ≤ L * (L * H) / L ^ 22 := by gcongr
    _ = H / L ^ 20 := by field_simp

theorem budget53 (k : ℕ) : ∀ᶠ H : ℕ in atTop,
    let L := Real.log (H:ℝ)
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ) ^ k * (H : ℝ) * L ^ (-(100:ℝ) / 2) +
      8 * (k : ℝ) * L ^ (1:ℝ) * (H : ℝ) / Real.exp (L ^ ((1:ℝ) / 2 / 8)) +
      (H : ℝ) * L ^ ((1:ℝ) - 100 - 5) ≤ (H:ℝ) / L^20 := by
  have hL : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    hL.eventually budget53_exp,
    hL.eventually (eventually_ge_atTop (30 * (3:ℝ) ^ k + 8 * (k:ℝ) + 1))] with H hl he hk
  exact budget53_bound _ _ k (Nat.cast_nonneg _) hl he hk

end BG53
end

import Mathlib

namespace Rough
open Filter Real

theorem decay (A B D : ℝ) (hb : 0 < B) (hd : 0 < D) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, Y ≤ 5*X →
      (Y:ℝ)^(1/24:ℝ)*((Y:ℝ)^(9/20:ℝ)*
        (B*(Y:ℝ)^(1/240:ℝ) * (D*Real.sqrt Y*Real.log Y^2))) ≤
      (5*B*D)*X/(Real.log Y)^A := by
  have little := (isLittleO_log_rpow_rpow_atTop (2+A)
    (show (0:ℝ)<1/240 by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually little,eventually_gt_atTop 1]
    with Y h hy X x
  have u : (1:ℝ) < Y := by exact_mod_cast hy
  have p := Real.log_pos u
  have t : (0:ℝ) < Y := by linarith
  have v : Real.log Y ^ (2+A) ≤ (Y:ℝ)^(1/240:ℝ) := by
    simpa only [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg p.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg t.le _)] using h
  have m : (Y:ℝ)^(1/24:ℝ)*(Y:ℝ)^(9/20:ℝ)*(Y:ℝ)^(1/240:ℝ)*
      Real.sqrt Y*(Y:ℝ)^(1/240:ℝ) = Y := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add t,← Real.rpow_add t,
      ← Real.rpow_add t,← Real.rpow_add t]
    norm_num
  have g : (Y:ℝ) ≤ 5*X := by exact_mod_cast x
  apply (le_div_iff₀ (Real.rpow_pos_of_pos p _)).mpr
  calc
    _ = B*D*((Y:ℝ)^(1/24:ℝ)*(Y:ℝ)^(9/20:ℝ)*(Y:ℝ)^(1/240:ℝ)*
        Real.sqrt Y)*Real.log Y^(2+A) := by
      rw [Real.rpow_add p,Real.rpow_ofNat]
      ring
    _ ≤ B*D*((Y:ℝ)^(1/24:ℝ)*(Y:ℝ)^(9/20:ℝ)*(Y:ℝ)^(1/240:ℝ)*
        Real.sqrt Y)*(Y:ℝ)^(1/240:ℝ) := mul_le_mul_of_nonneg_left v (by positivity)
    _ = B*D*Y := by rw [mul_assoc (B*D),m]
    _ ≤ B*D*(5*X) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

end Rough


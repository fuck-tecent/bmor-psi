import Conjectures.Tfc.Tf022Part01.UnitIntegral
open MeasureTheory TfcTf000
namespace HardCap
theorem power_row_scale {N : ℕ} (k d : ℝ) {R : ℝ} (hR : 0 < R) (e y : Space N) :
    powerRow k d (R • e) y = R^(-(k+d))*powerRow k d e (R⁻¹ • y) := by
  have hsub : R • e-y = R • (e-R⁻¹ • y) := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  have hy : ‖y‖ = R*‖R⁻¹ • y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  unfold powerRow
  rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,Real.mul_rpow hR.le (norm_nonneg _)]
  conv_lhs => rhs; rw [hy,Real.mul_rpow hR.le (norm_nonneg _)]
  rw [neg_add,Real.rpow_add hR]
  ring
theorem scaled_row_integral {N : ℕ} (hn : 1 ≤ N) {k d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hkN : k < N) (hdN : d < N) (ht : (N:ℝ) < k+d) {x : Space N} (hx : x≠0) :
    Integrable (powerRow k d x) volume ∧
    (∫ y, powerRow k d x y) ≤ ‖x‖^((N:ℝ)-k-d)*massMajorant N k d := by
  let R := ‖x‖
  let e := R⁻¹ • x
  have hp : 0 < R := norm_pos_iff.mpr hx
  have he : ‖e‖=1 := by
    dsimp [e]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]; exact inv_mul_cancel₀ hp.ne'
  have hh : R • e=x := by simp [e,smul_smul,hp.ne']
  have eqn : powerRow k d x = fun y => R^(-(k+d))*powerRow k d e (R⁻¹ • y) := by
    funext y
    simpa only [hh] using power_row_scale k d hp e y
  obtain ⟨hi,hb⟩ := unit_row_integral hn hk hd hkN hdN ht he
  rw [eqn]
  refine ⟨((integrable_comp_smul_iff volume _ (inv_ne_zero hp.ne')).2 hi).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume _ hp.le]
  have dim : Module.finrank ℝ (Space N)=N := by simp [Space]
  rw [dim,smul_eq_mul,←mul_assoc,←Real.rpow_natCast R N,←Real.rpow_add hp]
  have r : -(k+d)+(N:ℝ)=(N:ℝ)-k-d := by ring
  rw [r]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le _)
end HardCap

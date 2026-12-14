import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWt

/- Adapted from Goldbach-Proofs contributors, Apache-2.0,
   MoebiusShiftedPrimesSubexpShift, GoldbachSubexpMajor.inv_sq_full_integral.
   Use only scaling and integrability of the fixed weight. -/
namespace CU.MA
open MeasureTheory

theorem w_integrable {R : ℝ} (hR : 1 ≤ R) : Integrable (w R) := by
  have hr := zero_lt_one.trans_le hR
  let c := 2 * Real.pi * R
  have hc : 0 < c := by unfold c; positivity
  have h1 : Integrable (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) := by
    have h2 : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(2 : ℝ))) := by
      simpa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖(_ : ℝ)‖)] using
        (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ)) (by norm_num))
    simpa only [Real.norm_eq_abs] using h2
  have h : w R = fun x => (1 + |c⁻¹ * x|) ^ (-(2 : ℝ)) := by
    funext x
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), mul_comm, ← div_eq_mul_inv]
    rfl
  rw [h]
  exact h1.comp_mul_left' (inv_ne_zero hc.ne')

theorem w_nonneg {R : ℝ} (hR : 1 ≤ R) (t : ℝ) : 0 ≤ w R t := by
  have := zero_lt_one.trans_le hR
  unfold w
  positivity

theorem w_continuous {R : ℝ} (hR : 1 ≤ R) : Continuous (w R) := by
  have := zero_lt_one.trans_le hR
  unfold w
  exact (continuous_const.add (continuous_abs.div_const _)).rpow_const
    (fun t => Or.inl (by change 1 + |t| / (2 * Real.pi * R) ≠ 0; positivity))

end CU.MA

import Mathlib
namespace TF85
open Filter Topology Real

theorem dEnt (x : ℝ) : HasDerivAt (fun t : ℝ => t^2*log t) (x*(2*log x+1)) x := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [hasDerivAt_iff_tendsto_slope_zero, zero_mul]
    have h : Tendsto (fun t : ℝ => t * log t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_mul_log.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    simp only [smul_eq_mul,zero_add,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero]
    field_simp
  convert (hasDerivAt_id' x).mul (hasDerivAt_mul_log hx) using 1
  · funext y
    simp only [Pi.mul_apply]
    ring
  · ring

theorem dMom (x : ℝ) : HasDerivAt (fun t : ℝ => (t*log t)^2) (2*x*((log x)^2+log x)) x := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [hasDerivAt_iff_tendsto_slope_zero,mul_zero,zero_mul,zero_mul]
    have h : Continuous (fun t : ℝ => 4*(√|t| * log (√|t|))^2) := by fun_prop
    have ht : Tendsto (fun t : ℝ => 4*(√|t| * log (√|t|))^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    simp only [smul_eq_mul,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero,
      norm_mul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y), abs_of_nonneg (sq_nonneg (log y)),log_sqrt (abs_nonneg _),
      log_abs,mul_pow,Real.sq_sqrt (abs_nonneg _)]
    rw [← sq_abs y]
    field_simp
    ring
  convert (hasDerivAt_mul_log hx).pow 2 using 1
  ring

end TF85

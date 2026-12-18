import Conjectures.TriangleLogSaving.Am114.LayerLimit
import Conjectures.TriangleLogSaving.Am114.DWeight
namespace MEdge
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

theorem diag_limit : Tendsto (fun x => diag x/Real.log x) atTop (𝓝 1) := by
  have small : Tendsto (fun x => (heavy x-diag x)/Real.log x) atTop (𝓝 0) := by
    have hm (n : ℕ) : Tendsto (fun x => Real.log x^n/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
    have h := ((hm 1).const_mul 8).add ((hm 2).const_mul 16)
    norm_num at h
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_gt_atTop 1] with x hx
    have h1 : 0 < x := by linarith
    have h2 := Real.log_pos hx
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h2]
    apply (div_le_div_of_nonneg_right (total_error hx.le) h2.le).trans
    exact le_of_eq (by field_simp; ring)
  have h := heavy_limit.sub small
  rw [sub_zero] at h
  exact h.congr fun x => by ring

end
end MEdge

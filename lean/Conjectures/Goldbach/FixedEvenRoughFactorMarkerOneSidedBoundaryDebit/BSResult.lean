import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSWeight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit

lemma repeated_limit : Tendsto (fun x => (∑ n ∈ repeated x, W x n)/PrimeSimplex.Z x)
    atTop (𝓝 0) := by
  have hh := ((isLittleO_log_rpow_atTop Boundary.η_pos).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul 772
  rw [mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [Boundary.good,eventually_context] with x hx hc
  have hpos := hx.hx
  have hz := PrimeSimplex.Z_pos hpos
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hz]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hz.le).trans
  have h := sum_le_card_nsmul (repeated x) (fun n => |W x n|) (193:ℝ)
    (fun n hn => W_bound (hc n (mem_filter.mp hn).1))
  rw [nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right (repeat_count hx hc)
    (by norm_num : (0:ℝ) ≤ 193))) hz.le).trans
  change _ ≤ 772 * (log x / (x:ℝ)^Boundary.η)
  have hL := hx.hl
  unfold PrimeSimplex.Z
  exact le_of_eq (by field_simp;ring)

theorem plain_limit : Tendsto Boundary.plain atTop (𝓝 value) := by
  have h := clean_limit.add repeated_limit
  rw [add_zero] at h
  apply h.congr
  intro x
  rw [← add_div,clean,repeated,sum_filter_add_sum_filter_not]
  rfl

theorem model_limit : Tendsto Boundary.model atTop (𝓝 value) :=
  Boundary.transfer_limit plain_limit

theorem model_floor {m : ℝ} (h : m ≤ value) : Boundary.Lower Boundary.model m := by
  intro ε he
  exact (model_limit.eventually (lt_mem_nhds (show m-ε < value by linarith))).mono
    (fun x hx => le_of_lt hx)

end Marker
end

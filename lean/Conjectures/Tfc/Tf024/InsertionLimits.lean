import Mathlib
open Filter
open scoped Topology
namespace HardCap
theorem small_positive_power {a : ℝ} (ha : 0<a) :
    Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 0) := by
  have hh := (Real.continuousAt_rpow_const (0:ℝ) a (Or.inr ha.le)).tendsto
  simpa [Real.zero_rpow ha.ne'] using hh.mono_left (nhdsWithin_le_nhds)
theorem insertion_cost_limit {p q A : ℝ} (hp : p<2) (hq : p<q) :
    Tendsto (fun t : ℝ => A*(t^2/2+t^q/q)/t^p) (𝓝[>] 0) (𝓝 0) := by
  have hh := ((small_positive_power (sub_pos.mpr hp)).div_const 2).add
    ((small_positive_power (sub_pos.mpr hq)).div_const q)
  apply (show Tendsto (fun t : ℝ => A*(t^((2:ℝ)-p)/2+t^(q-p)/q)) _ (𝓝 0) by
    simpa using hh.const_mul A).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  rw [Real.rpow_sub ht,Real.rpow_sub ht,Real.rpow_two]
  ring
theorem insertion_interaction_limit {p I D : ℝ} (hp : 0<p) :
    Tendsto (fun t : ℝ => (2*t^p*I+(t^p)^2*D)/t^p) (𝓝[>] 0) (𝓝 (2*I)) := by
  have hh := (small_positive_power hp).mul_const D
  apply (show Tendsto (fun t : ℝ => 2*I+t^p*D) _ (𝓝 (2*I)) by
    simpa using hh.const_add (2*I)).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  field_simp [(Real.rpow_pos_of_pos ht p).ne']
end HardCap

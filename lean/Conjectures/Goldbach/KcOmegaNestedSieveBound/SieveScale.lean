import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions

namespace KcNestedSieve

open Filter
open scoped Topology

noncomputable section

lemma zLower_eq {X : ℝ} (hX : 0 ≤ X) :
    zLower X = X ^ (theta * (4 / 13)) := by
  unfold zLower sieveLevel
  rw [Real.rpow_mul hX]

lemma zUpper_eq {X : ℝ} (hX : 0 ≤ X) :
    zUpper X = X ^ (theta * (4 / 11)) := by
  unfold zUpper sieveLevel
  rw [Real.rpow_mul hX]

lemma const_rpow_lt_rpow {a c : ℝ} (ha : a < c) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, A * (X : ℝ) ^ a < (X : ℝ) ^ c := by
  have hh : Tendsto (fun X : ℝ => X ^ (c - a)) atTop atTop := tendsto_rpow_atTop (sub_pos.mpr ha)
  filter_upwards [(hh.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop A),
    eventually_gt_atTop (0 : ℕ)] with X hX hpos
  change A < (X : ℝ) ^ (c - a) at hX
  have hp : 0 < (X : ℝ) := Nat.cast_pos.mpr hpos
  have hMul := mul_lt_mul_of_pos_right hX (Real.rpow_pos_of_pos hp a)
  rw [← Real.rpow_add hp, sub_add_cancel] at hMul
  exact hMul

lemma log_power_over_power_tendsto (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ k / (X : ℝ) ^ a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := a) (k : ℝ) ha).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast, Function.comp_def] using h.comp tendsto_natCast_atTop_atTop

end
end KcNestedSieve

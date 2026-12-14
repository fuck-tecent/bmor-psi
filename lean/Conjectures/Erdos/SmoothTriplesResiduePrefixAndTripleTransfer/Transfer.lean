import Mathlib
namespace ST
open Filter Topology

theorem transfer (f g e : ℝ → ℤ) (k b : ℤ) (c : ℝ)
    (he : Tendsto (fun X : ℝ => (e X : ℝ)/X) atTop (𝓝 0))
    (hg : Tendsto (fun X : ℝ => (g X : ℝ)/X) atTop (𝓝 c))
    (h : ∀ X, |f X - g X| ≤ k*e X + b) :
    Tendsto (fun X : ℝ => (f X : ℝ)/X) atTop (𝓝 c) := by
  have hz : Tendsto (fun X : ℝ => ((f X:ℝ) - (g X:ℝ))/X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hu : Tendsto (fun X : ℝ => (k:ℝ)*((e X:ℝ)/X)+(b:ℝ)/X) atTop (𝓝 0) := by
      have hb : Tendsto (fun X : ℝ => (b:ℝ)/X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (he.const_mul (k:ℝ)).add hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun X => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h X) hx.le
  simpa only [← add_div, sub_add_cancel, zero_add] using hz.add hg

theorem scale (f : ℝ → ℤ) (a : ℝ) (ha : 0 < a) (c : ℝ)
    (h : Tendsto (fun X : ℝ => (f X:ℝ)/X) atTop (𝓝 (c/12))) :
    Tendsto (fun X : ℝ => (f (X/a):ℝ)/X) atTop (𝓝 (c/(12*a))) := by
  have hy := (tendsto_id : Tendsto (fun X : ℝ => X) atTop atTop).atTop_div_const ha
  rw [← div_div]
  exact ((h.comp hy).div_const a).congr' (Eventually.of_forall fun X => by
    dsimp
    field_simp)

end ST

import Conjectures.Tfc.Tf052.Prior45Taylor

open MeasureTheory Real Filter Set Topology

namespace TF45

theorem secondIntegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m : ℝ} {f h : X → ℝ} (hm : 1 < m) (hu : m < 2)
    (hp : ∀ᵐ x ∂μ, 0 < f x)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) μ)
    (hb : ∀ t : ℝ, Integrable (fun x => |f x+t*h x|^m) μ) :
    let B := fun t : ℝ => ∫ x, |f x+t*h x|^m ∂μ
    Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0)
      (𝓝 (m*(m-1)*(∫ x, f x^(m-2)*h x^2 ∂μ))) := by
  obtain ⟨R,C,hR,h0,hC,hr⟩ := scalarTaylor hm hu
  let F := fun t x => |f x+t*h x|^m
  let D := fun (t : ℝ) x => (F t x + F (-t) x - 2*F 0 x)/t^2
  let W := fun x => f x^(m-2)*h x^2
  have eq (x) (hx : 0 < f x) (t : ℝ) (ht : t ≠ 0) :
      D t x = R (t*h x/f x)*W x := by
    have h1 : f x + t*h x = f x * (1+t*h x/f x) := by field_simp
    have h2 : f x + -t*h x = f x * (1-t*h x/f x) := by field_simp; ring
    unfold D F W
    rw [h1,h2,abs_mul,abs_mul,zero_mul,add_zero,abs_of_pos hx,
      Real.mul_rpow hx.le (abs_nonneg _),Real.mul_rpow hx.le (abs_nonneg _),
      Real.rpow_sub hx,Real.rpow_two]
    have e := hr (t*h x/f x)
    rw [show f x^m*|1+t*h x/f x|^m+f x^m*|1-t*h x/f x|^m-2*f x^m =
      f x^m*(|1+t*h x/f x|^m+|1-t*h x/f x|^m-2) by ring,e]
    field_simp
  have hm' (t) : Integrable (D t) μ :=
    (((hb t).add (hb (-t)) : Integrable (fun x => |f x+t*h x|^m + |f x+ -t*h x|^m) μ).sub ((hb 0).const_mul 2)).div_const _
  have lim : Tendsto (fun t => ∫ x, D t x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, m*(m-1)*W x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C*‖W x‖)
      (.of_forall fun t => (hm' t).aestronglyMeasurable) ?_ (hi.norm.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hp] with x hx
      rw [eq x hx t ht,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    filter_upwards [hp] with x hx
    have ht : Tendsto (fun t : ℝ => t*h x/f x) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht0.mul_const (h x)).div_const (f x)
    rw [← h0]
    apply ((hR.tendsto.comp ht).mul_const (W x)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (eq x hx t ht').symm
  rw [integral_const_mul] at lim
  apply lim.congr'
  refine .of_forall fun t => ?_
  dsimp only [D,F]
  rw [integral_div,← integral_add (hb t) (hb (-t)),← integral_const_mul,
    ← integral_sub (show Integrable (fun x => |f x+t*h x|^m + |f x+ -t*h x|^m) μ from
      (hb t).add (hb (-t))) ((hb 0).const_mul 2)]

end TF45

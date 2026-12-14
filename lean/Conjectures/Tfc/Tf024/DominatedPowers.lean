import Mathlib
open MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem bound_limit_powers {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : ℕ → X → ℝ} {u G : X → ℝ} (hv : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x) :
    ∀ᵐ x ∂μ, |u x|^p ≤ G x ∧ |u x|^2 ≤ G x := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hb
  have hh : ∀ᵐ x ∂μ, ∀ j, J≤j → |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x := by
    apply ae_all_iff.2
    intro j
    by_cases h : J≤j
    · exact (hJ j h).mono fun _ h' _ => h'
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [hh,hv] with x hx hlim
  exact ⟨le_of_tendsto (hlim.abs.rpow_const (Or.inr hp.le)) ((eventually_ge_atTop J).mono fun j hj => (hx j hj).1),
    le_of_tendsto (hlim.abs.pow 2) ((eventually_ge_atTop J).mono fun j hj => (hx j hj).2)⟩
theorem integral_power_differences {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : ℕ → X → ℝ} {u G : X → ℝ} (hG : Integrable G μ) (hm : ∀ j, AEStronglyMeasurable (v j) μ)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, |v j x|^p ≤ G x ∧ |v j x|^2 ≤ G x) :
    Tendsto (fun j => ∫ x, |v j x-u x|^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, |(|v j x|^p)-(|u x|^p)| ∂μ) atTop (𝓝 0) := by
  have hu := aestronglyMeasurable_of_tendsto_ae atTop hm hv
  have hbu := bound_limit_powers hp hv hb
  constructor
  · have H := tendsto_integral_filter_of_dominated_convergence (fun x => 4*G x)
      (Eventually.of_forall (fun j => ((((hm j).sub hu).aemeasurable.abs.pow_const (2:ℕ)).aestronglyMeasurable)))
      (by
        filter_upwards [hb] with j hj
        filter_upwards [hj,hbu] with x h1 h2
        change ‖|v j x-u x|^2‖ ≤ 4*G x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |v j x-u x|), sq_abs]
        simp only [sq_abs] at h1 h2
        nlinarith [h1.2,h2.2,sq_nonneg (v j x+u x)])
      (hG.const_mul 4) (f := fun _ => (0:ℝ)) (by
        filter_upwards [hv] with x hx
        simpa only [Pi.sub_apply,sub_self,abs_zero,zero_pow (by decide : (2:ℕ)≠0)] using (hx.sub_const (u x)).abs.pow 2)
    simpa using H
  · have H := tendsto_integral_filter_of_dominated_convergence (fun x => 2*G x)
      (Eventually.of_forall fun j => (((hm j).aemeasurable.abs.pow_const p).sub
        (hu.aemeasurable.abs.pow_const p)).abs.aestronglyMeasurable)
      (by
        filter_upwards [hb] with j hj
        filter_upwards [hj,hbu] with x h1 h2
        change ‖|(|v j x|^p)-(|u x|^p)|‖ ≤ 2*G x
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        constructor <;> linarith [h1.1,h2.1,Real.rpow_nonneg (abs_nonneg (v j x)) p,Real.rpow_nonneg (abs_nonneg (u x)) p])
      (hG.const_mul 2) (f := fun _ => (0:ℝ)) (by
        filter_upwards [hv] with x hx
        simpa using ((hx.abs.rpow_const (Or.inr hp.le)).sub_const (|u x|^p)).abs)
    simpa using H
end HardCap

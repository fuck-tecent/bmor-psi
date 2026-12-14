import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.BumpFull
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped FourierTransform
namespace FrozenPeakWeight

noncomputable def Wsch : SchwartzMap ℝ ℂ := 𝓕⁻ (wc_support.toSchwartzMap wc_smooth)

theorem Wsch_coe : (Wsch : ℝ → ℂ) = Wfun := by
  rw [Wsch, SchwartzMap.fourierInv_coe]
  rfl

theorem integrable_norm_Wfun : Integrable (fun x => ‖Wfun x‖) := by
  rw [← Wsch_coe]
  exact Wsch.integrable.norm

theorem Wfun_pow_abs_mul_le (k : ℕ) (x : ℝ) :
    |x|^k*‖Wfun x‖≤SchwartzMap.seminorm ℝ k 0 Wsch := by
  rw [← Wsch_coe,← Real.norm_eq_abs]
  exact Wsch.norm_pow_mul_le_seminorm ℝ k x

theorem Wfun_quadratic_tail (k : ℕ) : ∃ C : ℝ, 0≤C ∧
    ∀ {R : ℝ}, 0<R → (∫ x in {x : ℝ | R≤|x|}, ‖Wfun x‖^2) ≤ C/R^k := by
  let D := SchwartzMap.seminorm ℝ k 0 Wsch
  have hD : 0≤D := (mul_nonneg (pow_nonneg (abs_nonneg (0:ℝ)) k) (norm_nonneg _)).trans (Wfun_pow_abs_mul_le k 0)
  have h0 (x : ℝ) : ‖Wfun x‖≤SchwartzMap.seminorm ℝ 0 0 Wsch := by
    simpa only [pow_zero,one_mul] using Wfun_pow_abs_mul_le 0 x
  have hcont : Continuous Wfun := by rw [← Wsch_coe]; exact Wsch.continuous
  have hs : Integrable (fun x => ‖Wfun x‖^2) := by
    apply (integrable_norm_Wfun.const_mul (SchwartzMap.seminorm ℝ 0 0 Wsch)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _)
  let C := D * (∫ x, ‖Wfun x‖)
  have hCI : 0 ≤ ∫ x, ‖Wfun x‖ := integral_nonneg (fun x => norm_nonneg _)
  refine ⟨C, mul_nonneg hD hCI, ?_⟩
  intro R hR
  let U := {x : ℝ | R≤|x|}
  have hU : MeasurableSet U := measurableSet_le measurable_const continuous_abs.measurable
  have hd : 0≤D/R^k := div_nonneg hD (by positivity)
  have HI : IntegrableOn (fun x => (D/R^k)*‖Wfun x‖) U :=
    (integrable_norm_Wfun.const_mul _).integrableOn
  calc
    _ ≤ ∫ x in U, (D/R^k)*‖Wfun x‖ := by
      apply setIntegral_mono_on hs.integrableOn HI hU
      intro x hx
      have hp : R^k≤|x|^k := pow_le_pow_left₀ hR.le hx _
      have hh : ‖Wfun x‖≤D/R^k := by
        apply (le_div_iff₀ (pow_pos hR _)).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (Wfun_pow_abs_mul_le k x)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = (D/R^k)*(∫ x in U, ‖Wfun x‖) := integral_const_mul ..
    _ ≤ (D/R^k)*(∫ x, ‖Wfun x‖) := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact setIntegral_le_integral integrable_norm_Wfun (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ = C/R^k := by unfold C; ring

end FrozenPeakWeight

open scoped Interval
namespace FrozenPeakWeight
theorem Wfun_kernel_completion (k : ℕ) : ∃ C : ℝ, 0≤C ∧
    ∀ (phase : ℝ → ℂ), Continuous phase → (∀ x, ‖phase x‖=1) →
    ∀ {R : ℝ}, 0<R →
    ‖(∫ v in (-R)..R, Wfun v^2*phase v)-(∫ v, Wfun v^2*phase v)‖≤C/R^k := by
  obtain ⟨C,hC,ht⟩ := Wfun_quadratic_tail k
  refine ⟨C,hC,?_⟩
  intro phase hphase hn R hR
  let f : ℝ → ℂ := fun x => Wfun x^2*phase x
  have hW : Continuous Wfun := by rw [← Wsch_coe]; exact Wsch.continuous
  have hnorm (x : ℝ) : ‖f x‖=‖Wfun x‖^2 := by simp [f,norm_mul,norm_pow,hn]
  have hD : Integrable (fun x => ‖Wfun x‖^2) := by
    apply (integrable_norm_Wfun.const_mul (SchwartzMap.seminorm ℝ 0 0 Wsch)).mono'
      (hW.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),pow_two]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [pow_zero,one_mul] using Wfun_pow_abs_mul_le 0 x
  have hcontF : Continuous f := (hW.pow 2).mul hphase
  have hf : Integrable f := hD.mono' hcontF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hnorm x).le)
  change ‖(∫ x in (-R)..R,f x)-(∫ x,f x)‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -R≤R)]
  have hm : MeasurableSet (Set.Ioc (-R) R) := measurableSet_Ioc
  rw [← integral_add_compl hm hf, sub_add_cancel_left, norm_neg]
  refine (norm_integral_le_integral_norm f).trans ?_
  simp_rw [hnorm]
  apply le_trans _ (ht hR)
  apply setIntegral_mono_set hD.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  apply Filter.Eventually.of_forall
  intro x hx
  change ¬(-R<x ∧ x≤R) at hx
  change R≤|x|
  rcases not_and_or.mp hx with h|h
  · exact (by linarith [le_of_not_gt h] : R≤-x).trans (neg_le_abs _)
  · exact (le_of_lt (lt_of_not_ge h)).trans (le_abs_self _)

end FrozenPeakWeight

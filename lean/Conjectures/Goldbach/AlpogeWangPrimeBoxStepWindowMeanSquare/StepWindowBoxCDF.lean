import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowLogRectangles

open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowBoxCDF

open StepWindowLogRectangles

set_option maxHeartbeats 2000000 in
private def exps {k : ℕ} (z : Fin k → ℝ) : Fin k → ℝ := fun i => Real.exp (z i)

set_option maxHeartbeats 2000000 in
private def jac {k : ℕ} (z : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (z i))).comp
    (ContinuousLinearMap.proj i)

set_option maxHeartbeats 2000000 in
private theorem exp_substitution {k : ℕ} {S : Set (Fin k → ℝ)} (hS : MeasurableSet S)
    (f : (Fin k → ℝ) → ℂ) :
    (∫ p in exps '' S, f p) =
      ∫ x in S, (∏ i, (Real.exp (x i) : ℂ))*f (exps x) := by
  have hd (z : Fin k → ℝ) : HasFDerivAt exps (jac z) z := by
    rw [jac,hasFDerivAt_pi]
    intro i
    exact (Real.hasDerivAt_exp (z i)).hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) i z)
  have hinj : Function.Injective (exps (k := k)) := fun _ _ h =>
    funext fun i => Real.exp_injective (congrFun h i)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun z _=> (hd z).hasFDerivWithinAt) hinj.injOn]
  apply setIntegral_congr_fun hS
  intro z _
  simp only [jac,ContinuousLinearMap.det_pi,ContinuousLinearMap.det_toSpanSingleton]
  rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)), Complex.real_smul]
  push_cast
  rfl

set_option maxHeartbeats 2000000 in
theorem rect_product_test (k : ℕ) (J : Fin (k+1) → Set ℝ) (M : ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hM : 2 ≤ M) (hsub : ∀ i, J i ⊆ Icc 2 M)
    (w : ℝ → ℂ) (D : ℝ) (hw : Measurable w) (hD : ∀ x, ‖w x‖ ≤ D) :
    (∫ s : ℝ, StepWindowSumPushforward.productDensity k
      (fun i => coordinateFactor (J i)) s*w (Real.exp s)) =
    ∫ p in Set.univ.pi J, (∏ i, (Real.log (p i) : ℂ)⁻¹)*w (∏ i, p i) := by
  classical
  let f (i : Fin (k+1)) := coordinateFactor (J i)
  let S := Set.univ.pi (fun i : Fin (k+1) => Real.exp ⁻¹' J i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun i => (hJ i).preimage Real.continuous_exp.measurable)
  have hS' : exps '' S = Set.univ.pi J := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact Set.mem_univ_pi.mpr (fun i => Set.mem_univ_pi.mp hz i)
    · intro hp
      let z (i : Fin (k+1)) := Real.log (p i)
      have hpi (i) : 0 < p i := (by norm_num : (0:ℝ) < 2).trans_le
        ((hsub i) (Set.mem_univ_pi.mp hp i)).1
      have hez : exps z = p := funext (fun i => Real.exp_log (hpi i))
      refine ⟨z,Set.mem_univ_pi.mpr (fun i => ?_),hez⟩
      change exps z i ∈ J i
      rw [hez]
      exact Set.mem_univ_pi.mp hp i
  have hm (i : Fin (k+1)) : Measurable (f i) := factor_measurable (hJ i)
  have hi (i : Fin (k+1)) : Integrable (f i) := factor_integrable (hJ i) hM (hsub i)
  have h := (StepWindowSumPushforward.productDensity_identity k f hm hi).2
    (w ∘ Real.exp) D (hw.comp Real.continuous_exp.measurable) (fun s => hD (Real.exp s))
  change (∫ s : ℝ, StepWindowSumPushforward.productDensity k f s*w (Real.exp s)) = _
  simp only [Function.comp_apply] at h
  rw [h, ← hS', exp_substitution hS, ← integral_indicator hS]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have hpE : (∏ i, exps p i) = Real.exp (∑ i, p i) := by
    rw [Real.exp_sum]
    rfl
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, hpE]
    have hpf (i : Fin (k+1)) : p i ∈ Real.exp ⁻¹' J i := Set.mem_univ_pi.mp hp i
    have hterm (i : Fin (k+1)) : f i (p i) = (Real.exp (p i) : ℂ)*(p i : ℂ)⁻¹ := by
      dsimp only [f, coordinateFactor]
      rw [Set.indicator_of_mem (hpf i), div_eq_mul_inv]
    simp only [Function.comp_apply,hterm,exps,Real.log_exp,Finset.prod_mul_distrib,mul_assoc]
  · rw [Set.indicator_of_notMem hp]
    obtain ⟨i,hi⟩ := not_forall.mp (fun hh : ∀ i, p i ∈ Real.exp ⁻¹' J i => hp (Set.mem_univ_pi.mpr hh))
    have hz : f i (p i) = 0 := by
      dsimp only [f,coordinateFactor]
      exact Set.indicator_of_notMem hi _
    change (∏ j, f j (p j))*w (Real.exp (∑ j, p j)) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,zero_mul]

set_option maxHeartbeats 2000000 in
theorem rect_interval (k : ℕ) (J : Fin (k+1) → Set ℝ) (M : ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hM : 2 ≤ M) (hsub : ∀ i, J i ⊆ Icc 2 M)
    (lo hi : ℝ) :
    (∫ s in Real.exp ⁻¹' Ioc lo hi,
      StepWindowSumPushforward.productDensity k (fun i => coordinateFactor (J i)) s) =
    ∫ p in (Set.univ.pi J) ∩ ((fun p => ∏ i, p i) ⁻¹' Ioc lo hi),
      ∏ i, (Real.log (p i) : ℂ)⁻¹ := by
  let w := (Ioc lo hi).indicator (fun _ => (1 : ℂ))
  have hw : Measurable w := measurable_const.indicator measurableSet_Ioc
  have hpoint (x : ℝ) : ‖w x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioc lo hi <;> simp [w,hx]
  have h := rect_product_test k J M hJ hM hsub w 1 hw hpoint
  rw [← integral_indicator (measurableSet_Ioc.preimage Real.continuous_exp.measurable),
    ← setIntegral_indicator (measurableSet_Ioc.preimage (by fun_prop : Measurable (fun p : Fin (k+1) → ℝ => ∏ i,p i)))]
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with s
    by_cases hs : Real.exp s ∈ Ioc lo hi <;> simp [w,Set.indicator,hs]
  · apply integral_congr_ae
    filter_upwards with p
    by_cases hp : (∏ i, p i) ∈ Ioc lo hi <;> simp [w,Set.indicator,hp]

end StepWindowBoxCDF
end

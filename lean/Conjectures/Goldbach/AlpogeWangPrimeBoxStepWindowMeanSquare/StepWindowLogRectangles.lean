import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSumPushforward
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRectangularMellin

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowLogRectangles

set_option maxHeartbeats 4000000 in
def coordinateFactor (J : Set ℝ) (s : ℝ) : ℂ :=
  (Real.exp ⁻¹' J).indicator (fun s => (Real.exp s : ℂ)/(s : ℂ)) s

set_option maxHeartbeats 4000000 in
theorem factor_measurable {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable (coordinateFactor J) := by
  apply Measurable.indicator _ (hJ.preimage Real.continuous_exp.measurable)
  fun_prop

set_option maxHeartbeats 4000000 in
theorem factor_integrable {J : Set ℝ} {Y : ℝ} (hJ : MeasurableSet J) (hY : 2 ≤ Y)
    (hsub : J ⊆ Icc 2 Y) : Integrable (coordinateFactor J) := by
  unfold coordinateFactor
  rw [integrable_indicator_iff (hJ.preimage Real.continuous_exp.measurable)]
  have hsub' : Real.exp ⁻¹' J ⊆ Icc (Real.log 2) (Real.log Y) := by
    intro x hx
    have h := hsub hx
    exact ⟨(Real.log_le_iff_le_exp (by norm_num)).2 h.1,
      (Real.le_log_iff_exp_le (by linarith : 0 < Y)).2 h.2⟩
  have hco : ContinuousOn (fun x : ℝ => (Real.exp x : ℂ)/(x : ℂ))
      (Icc (Real.log 2) (Real.log Y)) := by
    apply (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.div
      Complex.continuous_ofReal.continuousOn
    intro x hx
    exact Complex.ofReal_ne_zero.mpr ((Real.log_pos one_lt_two).trans_le hx.1).ne'
  exact hco.integrableOn_Icc.mono_set hsub'

set_option maxHeartbeats 4000000 in
theorem exp_image_preimage {J : Set ℝ} (hpos : ∀ y ∈ J, 0 < y) :
    Real.exp '' (Real.exp ⁻¹' J) = J := by
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro hy
    exact ⟨Real.log y, show Real.exp (Real.log y) ∈ J from by rwa [Real.exp_log (hpos y hy)],
      Real.exp_log (hpos y hy)⟩

set_option maxHeartbeats 4000000 in
theorem factor_integral {J : Set ℝ} (hJ : MeasurableSet J) (hpos : ∀ y ∈ J, 0 < y)
    (w : ℝ → ℂ) :
    (∫ s : ℝ, coordinateFactor J s*w s) =
      ∫ y in J, w (Real.log y)/(Real.log y : ℂ) := by
  let S := Real.exp ⁻¹' J
  have hS : MeasurableSet S := hJ.preimage Real.continuous_exp.measurable
  conv_rhs => rw [← exp_image_preimage hpos]
  rw [integral_image_eq_integral_abs_deriv_smul hS
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  by_cases hs : s ∈ S
  · have h : s ∈ Real.exp ⁻¹' J := hs
    simp only [coordinateFactor, Set.indicator_of_mem hs, Set.indicator_of_mem h,
      Real.log_exp, abs_of_pos (Real.exp_pos s), Complex.real_smul]
    ring
  · have h : s ∉ Real.exp ⁻¹' J := hs
    simp only [coordinateFactor, Set.indicator_of_notMem hs, Set.indicator_of_notMem h, zero_mul]

set_option maxHeartbeats 4000000 in
def phase (t u : ℝ) : ℂ := Complex.exp (((-t*u : ℝ) : ℂ)*Complex.I)

set_option maxHeartbeats 4000000 in
theorem phase_prod {ι : Type*} [Fintype ι] (t : ℝ) (p : ι → ℝ) :
    phase t (∑ i, p i) = ∏ i, phase t (p i) := by
  unfold phase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

set_option maxHeartbeats 4000000 in
theorem rect_mellin (k : ℕ) (J : Fin (k+1) → Set ℝ) (Y : ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hY : 2 ≤ Y) (hsub : ∀ i, J i ⊆ Icc 2 Y)
    (t : ℝ) :
    (∫ u : ℝ, StepWindowSumPushforward.productDensity k
      (fun i => coordinateFactor (J i)) u * phase t u) =
      ∏ i, ∫ y in J i, StepWindowRectangularMellin.twist t y / (Real.log y : ℂ) := by
  have hme : Measurable (phase t) := by unfold phase; fun_prop
  have hnorm (u : ℝ) : ‖phase t u‖ ≤ 1 := by
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
  let f (i : Fin (k+1)) := coordinateFactor (J i)
  have hm (i : Fin (k+1)) : Measurable (f i) := factor_measurable (hJ i)
  have hi (i : Fin (k+1)) : Integrable (f i) := factor_integrable (hJ i) hY (hsub i)
  have h := (StepWindowSumPushforward.productDensity_identity k f hm hi).2
    (phase t) 1 hme hnorm
  change (∫ u : ℝ, StepWindowSumPushforward.productDensity k f u * phase t u) = _
  rw [h]
  calc
    _ = ∫ p : Fin (k+1) → ℝ, ∏ i, coordinateFactor (J i) (p i)*phase t (p i) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun p => ?_
      change (∏ i, f i (p i))*phase t (∑ i,p i) = ∏ i, f i (p i)*phase t (p i)
      rw [phase_prod, Finset.prod_mul_distrib]
    _ = ∏ i, ∫ x : ℝ, coordinateFactor (J i) x * phase t x :=
      integral_fintype_prod_volume_eq_prod (fun i x => coordinateFactor (J i) x * phase t x)
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      change (∫ x : ℝ, coordinateFactor (J i) x * phase t x) =
        ∫ y in J i, phase t (Real.log y) / (Real.log y : ℂ)
      exact factor_integral (hJ i) (fun y hy => (by norm_num : (0 : ℝ)<2).trans_le ((hsub i) hy).1) _

end StepWindowLogRectangles
end

import Conjectures.TriangleLogSaving.SM12.Update

noncomputable section

open MeasureTheory Set Function
namespace Mesh12

lemma cont_mem2 {ι : Type} [Fintype ι] {X : (ι → ℝ) → ℝ}
    (hX : ContinuousOn X (cube ι)) : MemLp X 2 (cubeMeasure ι) := by
  have hc : IsCompact (cube ι) := isCompact_Icc
  let _ : IsFiniteMeasure (cubeMeasure ι) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hX
  exact MemLp.of_bound (hX.aemeasurable hc.measurableSet).aestronglyMeasurable C
    ((ae_restrict_mem hc.measurableSet).mono hC)

lemma partial_cont {ι : Type} [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (p : ι) :
    Continuous (fun x : ι → ℝ => deriv (fun u : ℝ => H (Function.update x p u)) (x p)) := by
  have e (x : ι → ℝ) : deriv (fun u : ℝ => H (Function.update x p u)) (x p) =
      fderiv ℝ H x (Pi.single p 1) := by
    have hd := (hH.differentiable one_ne_zero (Function.update x p (x p))).hasFDerivAt
    have h := (hd.comp_hasDerivAt (x p) (hasDerivAt_update x p (x p))).deriv
    rw [Function.update_eq_self] at h
    exact h
  simp_rw [e]
  exact (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma partial_meas {ι : Type} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → ℝ}
    (hX : Continuous X) (p : ι) :
    Measurable (fun x : ι → ℝ => deriv (fun u : ℝ => X (Function.update x p u)) (x p)) := by
  have hf := measurable_deriv_with_param
    (f := fun (x : ι → ℝ) (u : ℝ) => X (Function.update x p u))
    (hX.comp (continuous_update p))
  exact hf.comp (measurable_id.prodMk (measurable_pi_apply p))

end Mesh12

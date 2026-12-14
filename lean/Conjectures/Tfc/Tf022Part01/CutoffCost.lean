import Conjectures.Tfc.Tf022Part01.CutoffInteraction
open TfcTf000 MeasureTheory Filter Topology Set
namespace CriticalScale
theorem cutoff_cost {N : ℕ} {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N))
    {r : ℝ} (hr : 0<r) (hi : Integrable (absPow r b) (lebesgue N)) :
    Tendsto (fun n => localLq r (ballCut n b)) atTop (𝓝 (localLq r b)) := by
  apply tendsto_integral_filter_of_dominated_convergence (absPow r b)
  · exact Eventually.of_forall fun n => ((hm.indicator measurableSet_ball).aemeasurable.abs.pow_const r).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro x
    change ‖|(ballCut n b) x|^r‖≤|b x|^r
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases h : x∈Metric.ball (0:Space N) (n:ℝ)
    · simp [ballCut,indicator_of_mem h]
    · simp only [ballCut,indicator_of_notMem h,abs_zero,Real.zero_rpow hr.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  · exact hi
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((ballCut_eventually b x).mono fun n h => congrArg (fun z : ℝ => |z|^r) h.symm)
theorem cutoff_mem_two {N : ℕ} {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N))
    (hb : ∀ x, |b x|≤1) (n : ℕ) : MemLp (ballCut n b) 2 (lebesgue N) := by
  let S := Metric.ball (0:Space N) (n:ℝ)
  have H : MemLp (S.indicator (fun _ : Space N => (1:ℝ))) 2 (volume : Measure (Space N)) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
  apply H.mono' (hm.indicator measurableSet_ball) (ae_of_all _ fun x => ?_)
  by_cases h : x∈S
  · simpa [ballCut,S,show x∈Metric.ball 0 (n:ℝ) from h,Real.norm_eq_abs] using hb x
  · simp [ballCut,S,show x∉Metric.ball 0 (n:ℝ) from h]
end CriticalScale

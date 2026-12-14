import Conjectures.Tfc.Tf039.AlphaZeroBallLimit

open MeasureTheory Set Filter Topology Real TfcTf000 TfcTf000.AlphaZero
namespace TF47
noncomputable section
variable {N : ℕ} {α b : ℕ → ℝ} {A : ℝ}

theorem kernelBall (hN : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N)
    (x : Space N) {r : ℝ} (hr : 0<r) :
    IntegrableOn (fun z => rieszKernel N α (x-z)) (Metric.ball x r) volume ∧
    (∫ z in Metric.ball x r, rieszKernel N α (x-z)) = kernelMassFactor N α * r^α := by
  have he : (Metric.ball x r).indicator (fun z => rieszKernel N α (x-z)) =
      fun z => cutoffKernel N α r (x-z) := by
    funext z
    have hm : x-z ∈ Metric.ball (0 : Space N) r ↔ z ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_zero_right,Metric.mem_ball,dist_comm,dist_eq_norm]
    by_cases hz : z ∈ Metric.ball x r
    · simp only [cutoffKernel, indicator_of_mem hz,indicator_of_mem (hm.mpr hz)]
    · simp only [cutoffKernel, indicator_of_notMem hz,indicator_of_notMem (mt hm.mp hz)]
  rw [← integrable_indicator_iff measurableSet_ball,← integral_indicator measurableSet_ball,
    he,integral_sub_left_eq_self, mul_comm]
  have hi : Integrable (cutoffKernel N α r) volume := cutoffKernel_integrable hN ha han
  exact ⟨hi.comp_sub_left x,cutoffKernel_integral hN ha han hr⟩

theorem kernelLimit (hN : 1≤N) (ha : ∀ i, 0<α i) (ta : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, 0<b i) (tb : Tendsto (fun i => b i ^ α i) atTop (𝓝 A))
    (x : ℕ → Space N) {M : ℝ} (hm : 0<M) :
    Tendsto (fun i => ∫ z in Metric.ball (x i) (M*b i), rieszKernel N (α i) (x i-z))
      atTop (𝓝 A) := by
  have ht : Tendsto (fun i => M^α i) atTop (𝓝 1) := by
    simpa only [rpow_zero,Function.comp_def] using (Real.continuousAt_const_rpow (b := (0:ℝ)) hm.ne').tendsto.comp ta
  have hl := ((kernelMassFactor_tendsto_zero hN).comp ta).mul (ht.mul tb)
  rw [one_mul,one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [ta.eventually (gt_mem_nhds (show 0<(N:ℝ) by exact_mod_cast hN))] with i hi
  rw [(kernelBall hN (ha i) hi _ (mul_pos hm (hb i))).2,mul_rpow hm.le (hb i).le]
  rfl

end
end TF47

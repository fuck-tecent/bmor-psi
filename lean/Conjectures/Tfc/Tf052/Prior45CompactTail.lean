import Conjectures.Tfc.Tf052.Prior45CompactLoss

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
noncomputable section
namespace TF45
variable {N : ℕ}

theorem truncateUniform {γ C ε : ℝ} (hg : 0 < γ) (hc : 0 < C) (he : 0 < ε) :
    ∃ R : ℝ, ∀ f : Profile N, MemLp f 2 volume → massL2 f = 1 →
      Integrable (fun x => (1+‖x‖)^γ*(f x)^2) volume →
      (∫ x, (1+‖x‖)^γ*(f x)^2) ≤ C →
      ∀ z, correlation f z ≤ ε + correlation ((ball 0 R).indicator f) z := by
  let R := (C / (ε/2)^2)^(γ⁻¹)
  have hr : 0 < R := by unfold R; positivity
  have hR : R^γ * (ε/2)^2 = C := by
    unfold R
    rw [Real.rpow_inv_rpow (by positivity) hg.ne', div_mul_cancel₀ _ (by positivity)]
  refine ⟨R, ?_⟩
  intro f hf hu hi hw z
  let g := (ball 0 R).indicator f
  have hg' : MemLp g 2 volume := hf.indicator measurableSet_ball.nullMeasurableSet
  have htail : massL2 (f-g) ≤ (ε/2)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < R^γ)
    rw [hR, massL2, ← integral_const_mul]
    have hfg : Integrable (fun x => |(f-g) x| ^ 2) (lebesgue N) := by
      simpa only [Real.norm_eq_abs,lebesgue] using (hf.sub hg').integrable_norm_pow (p := 2) (by decide)
    refine le_trans (integral_mono (hfg.const_mul _) hi ?_) hw
    intro x
    simp only [Pi.sub_apply, g]
    by_cases hx : x ∈ ball (0 : Space N) R
    · rw [indicator_of_mem hx,sub_self,abs_zero]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity
    · rw [indicator_of_notMem hx, sub_zero, sq_abs]
      simp only [Metric.mem_ball,dist_zero_right,not_lt] at hx
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le (by linarith) hg.le) (sq_nonneg _)
  have hc' := (massL2_indicator_le hf (show MeasurableSet (ball (0:Space N) R) from measurableSet_ball)).trans_eq hu
  have h := correlation_difference_bound hf hg' z
  simp only [← Real.sqrt_eq_rpow,hu,Real.sqrt_one] at h
  have h1 : √(massL2 (f-g)) ≤ ε/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,htail⟩
  have h2 : √(massL2 g) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hc'⟩
  have h3 := mul_le_mul h1 (add_le_add_right h2 1) (by positivity) (by positivity)
  linarith [le_abs_self (correlation f z - correlation g z)]

theorem pairTrunc {f g : Profile N} {δ ε : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hb : ∀ z, correlation f z ≤ ε + correlation g z) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * ε + pairEnergy (cutoffNearKernel N δ) g g := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hq := pairIntegrable_L2_L1 hg hk
  rw [pairEnergy_eq_correlation hp,pairEnergy_eq_correlation hq,← integral_mul_const,
    ← integral_add (hk.mul_const ε) (weighted_correlation_integrable hq)]
  refine integral_mono (weighted_correlation_integrable hp)
    ((hk.mul_const ε).add (weighted_correlation_integrable hq)) ?_
  intro z
  simp only [←mul_add]
  exact mul_le_mul_of_nonneg_left (hb z) (kernelNN δ z)

theorem pairCeil {f : Profile N} {δ : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * massL2 f := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  rw [pairEnergy_eq_correlation hp,← integral_mul_const]
  exact integral_mono (weighted_correlation_integrable hp) (hk.mul_const _) fun z =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (correlation_abs_le hf z)) (kernelNN δ z)

end TF45

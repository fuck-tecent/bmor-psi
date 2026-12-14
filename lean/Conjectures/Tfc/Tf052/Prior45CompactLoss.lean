import Conjectures.Tfc.Tf039.CriticalProfileAttainment

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem kernelNN (δ : ℝ) (z : Space N) : 0 ≤ cutoffNearKernel N δ z := by
  unfold cutoffNearKernel criticalNearKernel
  simp only [Set.indicator]
  split_ifs <;> positivity

theorem pairLower {δ α C : ℝ} (hd : 0 < δ) (hc : 0 < C) (ha : 1/2 ≤ δ^|α|)
    {f : Profile N} (hf : MemLp f 2 volume) (hu : massL2 f = 1)
    (he : (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α-(N:ℝ)) * (∫ x, |f (x-z) - f x|^2)) else 0) ≤ ENNReal.ofReal C) :
    (∫ z, cutoffNearKernel N δ z ∂lebesgue N) - pairEnergy (cutoffNearKernel N δ) f f ≤ C := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hi := weighted_correlation_integrable hp
  have hle (z : Space N) : correlation f z ≤ 1 :=
    (le_abs_self _).trans ((correlation_abs_le hf z).trans_eq hu)
  rw [pairEnergy_eq_correlation hp, ← integral_sub hk hi]
  apply (ENNReal.ofReal_le_ofReal_iff hc.le).mp
  erw [ofReal_integral_eq_lintegral_ofReal (hk.sub hi) (Eventually.of_forall fun z =>
    sub_nonneg.mpr (mul_le_of_le_one_right (kernelNN δ z) (hle z)))]
  refine le_trans (lintegral_mono ?_) he
  intro z
  simp only [Pi.sub_apply]
  by_cases h : δ < ‖z‖ ∧ ‖z‖ < 1
  · have hz := hd.trans h.1
    simp only [hz, h.2, and_self, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    have hK : cutoffNearKernel N δ z = ‖z‖^(-(N:ℝ)) := by
      simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,h.1,h.2]
    have hE : (∫ x, |f (x-z) - f x|^2) = 2*1 - 2*correlation f z := by
      rw [← hu, ← translationError_eq hf]
      exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (abs_sub_comm _ _))
    have hpow := ha.trans ((rpow_le_rpow hd.le h.1.le (abs_nonneg α)).trans
      (rpow_le_rpow_of_exponent_ge hz h.2.le (le_abs_self _)))
    rw [hE,hK,sub_eq_add_neg α,rpow_add hz]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow)
      (mul_nonneg (rpow_nonneg (norm_nonneg z) (-(N:ℝ))) (sub_nonneg.mpr (hle z)))]
  · have hK : cutoffNearKernel N δ z = 0 := by
      by_cases hz : δ < ‖z‖
      · simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,hz,show ¬ ‖z‖ < 1 from fun hh => h ⟨hz,hh⟩]
      · simp [cutoffNearKernel,hz]
    simp [hK]
end TF45

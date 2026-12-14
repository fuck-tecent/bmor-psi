import Conjectures.Tfc.Tf022Part01.BoundaryRows
import Conjectures.Tfc.Tf000.RieszSplitLp
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set
namespace CriticalScale
theorem clipped_memLp {N : ℕ} (hn : 1≤N) {α d s : ℝ} (ha : 0<α) (han : α<N) (hd : 0<d) (hs : 0<s)
    (hfar : (N:ℝ)<((N:ℝ)-α)*s) : MemLp (clippedKernel N α d) (ENNReal.ofReal s) (lebesgue N) := by
  let B := Metric.ball (0 : Space N) 1
  let C := rieszConstant N α*d^(α-(N:ℝ))
  have hI : MemLp (B.indicator (fun _ : Space N => C)) (ENNReal.ofReal s) (volume : Measure (Space N)) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet C (Or.inr measure_ball_lt_top.ne)
  have hF := rieszFarKernel_memLp hn ha han hs hfar
  apply (hI.add hF).mono' (clippedKernel_continuous hd).aestronglyMeasurable
  apply ae_of_all
  intro y
  by_cases hy : y∈B
  · simpa [B,rieszFarKernel,hy,show y∈Metric.ball (0:Space N) 1 from hy,Pi.add_apply] using clippedKernel_norm_le ha han hd y
  · have hnorm : 0<‖y‖ := zero_lt_one.trans_le (show 1≤‖y‖ by simpa [B] using hy)
    change ‖clippedKernel N α d y‖≤B.indicator (fun _ => C) y+rieszFarKernel N α y
    rw [indicator_of_notMem hy,zero_add,rieszFarKernel,indicator_of_mem (show y∈(Metric.ball (0:Space N) 1)ᶜ from hy),
      Real.norm_of_nonneg (clippedKernel_nonneg ha han hd y),rieszKernel_eq_of_ne_zero N α (norm_pos_iff.mp hnorm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnorm (le_max_right _ _) (sub_nonpos.mpr han.le)) (rieszConstant_pos ha han).le

theorem clipped_holder {N : ℕ} (hn : 1≤N) {α d s t : ℝ} (ha : 0<α) (han : α<N) (hd : 0<d)
    (hs : 0<s) (hfar : (N:ℝ)<((N:ℝ)-α)*s) (hst : s.HolderConjugate t) {ρ : Profile N}
    (hρ : MemLp ρ (ENNReal.ofReal t) (lebesgue N)) (hnn : ∀ᵐ x ∂lebesgue N, 0≤ρ x) (x : Space N) :
    clippedPotential N α d ρ x≤(∫ y, (clippedKernel N α d y)^s ∂lebesgue N)^(1/s)*
      (∫ y, (ρ y)^t ∂lebesgue N)^(1/t) := by
  let K := clippedKernel N α d
  have hK := clipped_memLp hn ha han hd hs hfar
  have hm := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hst (ae_of_all _ fun y => clippedKernel_nonneg ha han hd (x-y))
    hnn (hK.comp_measurePreserving hm) hρ
  have htrans : (∫ y, (K (x-y))^s ∂lebesgue N)=∫ y, (K y)^s ∂lebesgue N :=
    integral_sub_left_eq_self (fun y => (K y)^s) (volume : Measure (Space N)) x
  simpa only [clippedPotential,one_div,Function.comp_apply,htrans,K] using hi
end CriticalScale

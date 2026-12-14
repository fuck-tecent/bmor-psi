import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridIntegral
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VariationBound
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ConstantValues
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NormalEvent

noncomputable section

open MeasureTheory Set

namespace AquilaSpline
namespace Fit

theorem none_bound (ht : Mesh.EndpointBounds) :
    spectralNone ≤ spectrumConstant*((Mesh.fiveQ*Mesh.tickQ Mesh.noneTick:ℚ):ℝ) := by
  rw [spectralNone_node,Rat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul Mesh.five_power ht.none (nodeSize_nonneg ..)
    (le_trans (Real.rpow_nonneg (by norm_num) _) Mesh.five_power)) spectrumConstant_pos.le

theorem one_bound (ht : Mesh.EndpointBounds) :
    spectralOne ≤ spectrumConstant*((Mesh.fiveQ*(Mesh.tickQ Mesh.oneTick+Mesh.oneErrQ):ℚ):ℝ) := by
  apply (spectralOne_mesh 31).trans
  rw [Rat.cast_mul,Rat.cast_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ spectrumConstant_pos.le
  have hop : nodeOp 5 ≤ 203/100 := Mesh.op_bound (by norm_num) le_rfl
  have he : nodeOp 5*5^2*‖B2vec‖*Mesh.hatLoss 31 ≤ (Mesh.oneErrQ:ℝ) := by
    have hh := Mesh.hatLoss_cap
    have hb := Mesh.B2_cap
    have hx := Mesh.hatLoss_nonneg 31
    unfold Mesh.oneErrQ
    push_cast
    gcongr
  have hn : 0 ≤ oneNodes 31 5 := Mesh.hatSum_nonneg _ (fun j ↦ nodeSize_nonneg ..)
  have hl := Mesh.hatLoss_nonneg 31
  have ho : 0 ≤ nodeOp 5 := Real.sqrt_nonneg _
  apply mul_le_mul Mesh.five_power (add_le_add ht.one he) (by positivity)
  exact (Real.rpow_nonneg (by norm_num) _).trans Mesh.five_power

theorem two_bound (ht : Mesh.EndpointBounds) : spectralTwo ≤ spectrumConstant*
    ((Mesh.tailQ+(Mesh.gridTotalTicks:ℚ)/Mesh.costUnit:ℚ):ℝ) :=
  mul_le_mul_of_nonneg_left (Mesh.two_integral_bound ht) spectrumConstant_pos.le

theorem spectrum_budget (ht : Mesh.EndpointBounds) :
    spectralNone+spectralOne+spectralTwo ≤ (Mesh.globalQ:ℝ) := by
  let a := Mesh.fiveQ*Mesh.tickQ Mesh.noneTick
  let b := Mesh.fiveQ*(Mesh.tickQ Mesh.oneTick+Mesh.oneErrQ)
  let c := Mesh.tailQ+(Mesh.gridTotalTicks:ℚ)/Mesh.costUnit
  have hc : 0 ≤ ((a+b+c:ℚ):ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  calc
    _ ≤ spectrumConstant*(a:ℝ)+spectrumConstant*(b:ℝ)+spectrumConstant*(c:ℝ) := by
      exact add_le_add (add_le_add (none_bound ht) (one_bound ht)) (two_bound ht)
    _ = spectrumConstant*((a+b+c:ℚ):ℝ) := by push_cast; ring
    _ ≤ (96/1000)*((a+b+c:ℚ):ℝ) := mul_le_mul_of_nonneg_right KernelCert.spectrum_constant_upper hc
    _ = (Mesh.globalQ:ℝ) := by
      dsimp only [a,b,c,Mesh.globalQ]
      push_cast
      ring

theorem variation_checked (ht : Mesh.EndpointBounds) :
    ∑' k, variation 1 profile k ≤ (Mesh.globalQ:ℝ) :=
  (variation_le_spectrum HardFloor.fit_event_estimate).trans (spectrum_budget ht)

theorem variation_receipt (ht : Mesh.EndpointBounds) :
    2*(∑' k, variation 1 profile k) < (999414938/1000000000:ℝ) := by
  have h := variation_checked ht
  have hq : (((2*Mesh.globalQ):ℚ):ℝ) < ((999414938/1000000000:ℚ):ℝ) := Rat.cast_lt.mpr Mesh.global_margin
  push_cast at hq
  linarith only [h,hq]

end Fit
end AquilaSpline

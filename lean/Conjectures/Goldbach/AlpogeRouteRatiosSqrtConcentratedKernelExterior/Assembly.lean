import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Envelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Normalize

open AnchorExteriorMoment Set MeasureTheory
namespace ConcentratedExterior
noncomputable section

def A (q η x : ℝ) := Real.log (2*q)/η*(16+|x|)
def f (q : ℕ) (η : ℝ) (p : ℝ × ℝ) := (q:ℝ)*A q η p.1*A q η p.2*
  ‖W (point η p.1) (point η p.2)‖

theorem bound {q : ℕ} {η : ℝ} (hq : 3 ≤ q) (he : 0 < η) (he' : η ≤ 1/16) :
    Integrable (f q η) ∧
    (∫ p in outside (height q), f q η p) ≤ 1/((2:ℝ)^90*(q:ℝ)^2*η^2) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hL := Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)
  have hA (x : ℝ) : 0 ≤ A q η x := by unfold A;positivity
  have hf (p) : 0 ≤ f q η p := by unfold f;positivity [hA p.1,hA p.2]
  have hs : 0 ≤ scale q η := by unfold scale;positivity
  have hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2 := by norm_num [coeff]
  have hk : 0 < rate := by norm_num [rate]
  have hd (p : ℝ × ℝ) : f q η p ≤ scale q η * product rate coeff p := by
    unfold f
    apply (mul_le_mul_of_nonneg_left (envelope η p.1 p.2 he he') (by positivity [hA p.1,hA p.2])).trans_eq
    dsimp [scale,product,profile,poly,A,coeff,rate]; ring
  have hint := (product_integrable hk hc).const_mul (scale q η)
  have hm : Measurable (f q η) := by
    have hW := (measurable_W η he).norm
    unfold f A
    fun_prop
  refine ⟨hint.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun p =>
    by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf p)] using hd p)),?_⟩
  have hH : 0 ≤ height q := by unfold height;linarith
  calc
    _ ≤ ∫ p in outside (height q), scale q η * product rate coeff p :=
      integral_mono_of_nonneg (.of_forall hf) hint.integrableOn (.of_forall hd)
    _ = scale q η * (∫ p in outside (height q), product rate coeff p) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (outside_bound hk hc hH) hs).trans (tail_budget _ _ hq' he)

theorem finish {η : ℝ} (he : 0 < η) (he' : η ≤ 1/16) (N : ℕ)
    (hN : 4000000000000000000 ≤ N) :
    (N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2) *
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ∫ p in outside (height q), f q η p) ≤
      (2:ℝ)^(-90:ℝ)/η^2 := by
  let D := N.divisors.filter (fun q => 3 ≤ q)
  let C := 1/((2:ℝ)^90*η^2)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hsum : (∑ q ∈ D, ∫ p in outside (height q), f q η p) ≤ C*2 := by
    calc
      _ ≤ ∑ q ∈ D, C*((q:ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        exact (bound (Finset.mem_filter.mp hq).2 he he').2.trans_eq (by dsimp [C];ring)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ C*2 := mul_le_mul_of_nonneg_left (ShortCutConductor.inv_sq_sum N (by omega)) hc
  calc
    _ ≤ ((N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2))*(C*2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1/65536)*(C*2) := mul_le_mul_of_nonneg_right (AnchorExterior.normal hN he') (by positivity)
    _ ≤ _ := by
      dsimp [C]
      rw [show (-90:ℝ) = -(90:ℕ) by norm_num, Real.rpow_neg (by norm_num),Real.rpow_natCast]
      field_simp
      norm_num
end
end ConcentratedExterior

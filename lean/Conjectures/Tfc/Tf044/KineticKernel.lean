import Conjectures.Tfc.Tf044.Laplace
import Conjectures.Tfc.Tf044.Mult

noncomputable section
open MeasureTheory Filter Set Real
namespace TF44

def kinK (ν x : ℝ) := exp (-ν*|x|)/(1-exp (-2*|x|))
def osc (ξ x : ℝ) := 2*(1-cos (ξ*x))

lemma kinK_nn (ν x : ℝ) : 0 ≤ kinK ν x := by
  unfold kinK
  exact div_nonneg (exp_pos _).le (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [abs_nonneg x])))

lemma osc_nn (ξ x : ℝ) : 0 ≤ osc ξ x := by
  unfold osc
  linarith [cos_le_one (ξ*x)]

private theorem expandKin (ν ξ x : ℝ) (hx : x ≠ 0) :
    ENNReal.ofReal (kinK ν x * osc ξ x) =
      ∑' n : ℕ, ENNReal.ofReal (exp (-(ν+2*(n:ℝ))*|x|)*osc ξ x) := by
  let r := exp (-2*|x|)
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hx])
  have he (n : ℕ) : exp (-(ν+2*(n:ℝ))*|x|) = exp (-ν*|x|)*r^n := by
    unfold r
    rw [←exp_nat_mul,←exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr i)) (osc_nn ξ x))
    (((summable_geometric_of_lt_one hr hr').mul_left _).mul_right _),
    tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr hr']
  simp only [kinK,div_eq_mul_inv,r]

theorem kinK_transform {ν : ℝ} (hn : 0 < ν) (ξ : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (kinK ν x * osc ξ x)) = ENNReal.ofReal (mult ν ξ) := by
  let F (n : ℕ) (x : ℝ) := ENNReal.ofReal (exp (-(ν+2*(n:ℝ))*|x|)*osc ξ x)
  have he : (∫⁻ x : ℝ, ENNReal.ofReal (kinK ν x * osc ξ x)) =
      ∫⁻ x, ∑' n, F n x := by
    refine lintegral_congr_ae ?_
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    exact expandKin ν ξ x hx
  have hm (n : ℕ) : AEMeasurable (F n) volume := by
    apply Measurable.aemeasurable
    unfold F osc
    fun_prop
  rw [he,lintegral_tsum hm,mult,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (mult_sum hn ξ)]
  exact tsum_congr fun n => laplaceTerm (a:=ν+2*(n:ℝ)) (by positivity) ξ
end TF44

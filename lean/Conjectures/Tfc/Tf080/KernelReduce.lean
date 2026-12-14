import Conjectures.Tfc.Tf080.KernelRest

open MeasureTheory Filter Real Topology TfcTf000 TfcTf000.AlphaZero Set
noncomputable section
namespace TF080

private def massCore (a u : ℝ) := (1-u)^(a-1) + rest a u

private theorem coreInt {a : ℝ} (ha : 0<a) (ha' : a ≤ 1/2) :
    IntegrableOn (massCore a) (Ioo 0 1) ∧
    (∫ u in Ioo (0:ℝ) 1, massCore a u) = 1/a + (∫ u in Ioo (0:ℝ) 1, rest a u) := by
  have h : (∫ u in Ioo (0:ℝ) 1, (1-u)^(a-1)) = 1/a := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun x => x^(a-1)) 1,sub_self,sub_zero,
        integral_rpow (Or.inl (by linarith : -1 < a-1)),sub_add_cancel,
        Real.one_rpow,Real.zero_rpow ha.ne',sub_zero]
  have hi : IntegrableOn (fun u : ℝ => (1-u)^(a-1)) (Ioo 0 1) := by
    by_contra hh
    rw [integral_undef hh] at h
    exact (one_div_pos.mpr ha).ne h
  have hr := rest_int ha.le ha'
  exact ⟨hi.add hr,(integral_add hi hr).trans (congrArg (· + _) h)⟩

private def halfKernel (a x : ℝ) :=
  exp x * (Ioo (0:ℝ) 1).indicator (massCore a) (exp x)

set_option maxHeartbeats 800000 in
private theorem halfInt {a : ℝ} (ha : 0<a) (ha' : a ≤ 1/2) :
    Integrable (halfKernel a) volume ∧
    (∫ d, halfKernel a d) = 1/a + (∫ u in Ioo (0:ℝ) 1, rest a u) := by
  obtain ⟨hi,he⟩ := coreInt ha ha'
  have hm := hi.integrable_indicator measurableSet_Ioo
  constructor
  · exact (integrable_comp_exp ((Ioo (0:ℝ) 1).indicator (massCore a))).mpr hm.integrableOn
  · unfold halfKernel
    simp_rw [← smul_eq_mul]
    rw [integral_comp_exp,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
    exact he

private theorem halfPos {x : ℝ} (a : ℝ) (hx : 0<x) : halfKernel a x = 0 := by
  have h : exp x ∉ Ioo (0:ℝ) 1 := fun he => (Real.one_lt_exp_iff.mpr hx).not_ge he.2.le
  simp [halfKernel,h]

private theorem kernelNeg {x : ℝ} (a : ℝ) (hx : x<0) :
    K a x = 2*π*rieszConstant 3 a/(1-a)*halfKernel a x := by
  have hu : exp x ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr hx⟩
  have he : exp (-x/2) * exp x = exp (x/2) := by rw [← exp_add]; congr 1; ring
  have hs : |exp (x/2)-exp (-x/2)| = exp (-x/2) * (1-exp x) := by
    rw [abs_of_neg (sub_neg.mpr (exp_lt_exp.mpr (by linarith))),mul_sub,mul_one,he,neg_sub]
  have ht : exp (x/2)+exp (-x/2) = exp (-x/2)*(1+exp x) := by
    rw [mul_add,mul_one,he,add_comm]
  have hp : exp (-x/2)^(a-1) = exp x * exp x^(-(1+a)/2) := by
    rw [← exp_mul,← exp_mul,← exp_add]; congr 1; ring
  simp only [K,hx.ne,↓reduceIte,halfKernel,indicator_of_mem hu,massCore,rest,hs,ht,
    Real.mul_rpow (exp_pos _).le (sub_nonneg.mpr hu.2.le),
    Real.mul_rpow (exp_pos _).le (show 0 ≤ 1+exp x by positivity),hp]
  ring

private theorem kernelEq (a x : ℝ) :
    K a x = 2*π*rieszConstant 3 a/(1-a)*(halfKernel a x + halfKernel a (-x)) := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [halfPos a (neg_pos.mpr h),add_zero,kernelNeg a h]
  · simp [K,halfKernel]
  · rw [halfPos a h,zero_add,← K_even a x,kernelNeg a (neg_neg_of_pos h)]

theorem K_int {a : ℝ} (ha : 0<a) (ha' : a ≤ 1/2) : Integrable (K a) volume := by
  have hi := (halfInt ha ha').1
  rw [funext (kernelEq a)]
  exact (hi.add hi.comp_neg).const_mul _

theorem K_eval {a : ℝ} (ha : 0<a) (ha' : a ≤ 1/2) :
    (∫ x, K a x) = kernelMassFactor 3 a / (1-a) *
      (1 + a*(∫ u in Ioo (0:ℝ) 1, rest a u)) := by
  obtain ⟨hi,he⟩ := halfInt ha ha'
  simp_rw [kernelEq]
  rw [integral_const_mul,integral_add hi hi.comp_neg,integral_neg_eq_self,he,
    kernelMassFactor_eq_rieszConstant (by decide) ha,TF082Q.sphere_eq,TF082Q.σ]
  field_simp
  ring

end TF080
end

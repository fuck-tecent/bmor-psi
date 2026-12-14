import Conjectures.Tfc.Tf082SmoothTests.Estimates
/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf082SmoothTests.Estimates to the variable
kernel exponent k e², uniformly for 1/2 ≤ k ≤ 2. -/
open MeasureTheory Filter Set Topology Real TF082 TF082.Seq
open TF082Q (profile)
open TfcTf000.AlphaZero
open TF086transfer (μ)
noncomputable section
namespace TF081
lemma perturb_scalar {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) (hsmall : 8*e ≤ c) (a : ℝ) :
    (1 + 2 * |log a|) * (exp (4*e^2*|log a|) - 1) ≤
      12*exp 2*e^2 + 96/c^2 * error e s a := by
  let r := |log a|
  have hr : 0 ≤ r := abs_nonneg _
  have he' := rem_both he hc h1 hs a
  have hp := mul_le_mul_of_nonneg_left (exp_sub_le (4*e^2*r)) (by positivity : 0 ≤ 1+2*r)
  refine hp.trans ?_
  by_cases h : r ≤ 1
  · have he1 : e ≤ 1/2 := by linarith
    have he2 : 4*e^2*r ≤ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg e),mul_self_le_mul_self he.le he1]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) ((rem_nn _).trans he'))
    calc
      _ ≤ (1+2*1) * (4*e^2*1 * exp 2) := by gcongr
      _ = _ := by ring
  · have hgt : 1 ≤ r := (not_le.mp h).le
    have hb : 4*e^2*r ≤ c*e*r/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg he.le hr)]
    have hx : exp (c*e*r/2) * ((c*e*r)^2/8) ≤ error e s a :=
      (rem_half (by positivity : 0 ≤ c*e*r)).trans he'
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 96/c^2))
    calc
      _ ≤ (3*r) * (4*e^2*r * exp (c*e*r/2)) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by positivity)
      _ = _ := by field_simp; ring

lemma price_diff {e s c : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1)
    (hs : c ≤ s) {k : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hsmall : 8*e ≤ c) (a : ℝ) :
    price (k*e^2) a ≤ entropyCost a + (σ * (12*exp 2*e^2) * a^2 +
      (σ * (96/c^2)) * (a^2 * error e s a)) := by
  have _ := hk
  have hb : 2*(k*e^2)*|log a| ≤ 4*e^2*|log a| := by
    linarith only [mul_le_mul_of_nonneg_right hk' (show 0 ≤ e^2*|log a| by positivity)]
  have aux := mul_le_mul_of_nonneg_left (sub_le_sub (exp_le_exp.mpr hb) (le_refl 1))
    (by positivity : 0 ≤ 1 + 2 * |log a|)
  have hh := mul_le_mul_of_nonneg_left (aux.trans (perturb_scalar he hc h1 hs hsmall a))
    (mul_nonneg sigma_pos.le (sq_nonneg a))
  rw [price_repr,entropyCost,ent,abs_mul,abs_of_nonneg (sq_nonneg a),factor]
  linarith only [hh]

lemma price_int {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) {k : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hsmall : 8*e ≤ c) :
    Integrable (fun x => price (k*e^2) (f x)) volume ∧
    (∫ x, price (k*e^2) (f x)) ≤ (∫ x, entropyCost (f x)) +
      (σ * (12*exp 2*e^2) + (σ * (96/c^2)) * (excess e s f - 1)) := by
  obtain ⟨hi,hj,_⟩ := error_int hf hp
  have hu := hf.mem.integrable_sq.const_mul (σ * (12*exp 2*e^2))
  have hv := hi.const_mul (σ * (96/c^2))
  have hw := entropyCost_int hf
  have hm : Measurable (price (k*e^2)) := by unfold price factor entropyCost ent; fun_prop
  have h : Integrable (fun x => price (k*e^2) (f x)) volume := by
    apply (hw.add (hu.add hv)).mono' (hm.comp_aemeasurable hf.1).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (price_nn _ _)]
    exact price_diff he hc h1 hs hk hk' hsmall _
  refine ⟨h,?_⟩
  have h' := integral_mono h (hw.add (hu.add hv))
    (fun x => price_diff he hc h1 hs hk hk' hsmall (f x))
  rw [integral_add' hw (hu.add hv),integral_add' hu hv,integral_const_mul,integral_const_mul,
    hj] at h'
  have ha : (∫ x, (f x)^2) = 1 := hf.2.2.2.2.1
  rwa [ha,mul_one] at h'

end TF081
end

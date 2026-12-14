import Conjectures.Tfc.Tf081.BudgetPrice
/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf082SmoothTests.Estimates to the variable
kernel exponent k e², uniformly for 1/2 ≤ k ≤ 2. -/
open MeasureTheory Filter Set Topology Real TF082 TF082.Seq
open TF082Q (profile)
open TfcTf000.AlphaZero
open TF086transfer (μ)
noncomputable section
namespace TF081
lemma price_tangent {e s c m : ℝ} (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s)
    {k : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hsm : 12*e ≤ c) (hm : 0 < m) (a : ℝ) :
    (1 + (k*e^2)/σ)*a^2 + (2*((k*e^2)/σ)) * price ((k*e^2)) a ≤
      ((1 + (k*e^2)/σ + 2*(k*e^2)) * exp (12*e/c * log m)) *
        ((1 - 12*e/c)*a^2 + (12*e/c/m) * proxy e s c a) := by
  have hk0 : 0<k := by linarith
  have hσ := sigma_pos
  have h := exp_tangent hm (by positivity : 0 ≤ 12*e/c) ((div_le_one hc).mpr hsm)
    (c*e*|log a|)
  rw [show 12*e/c*(c*e*|log a|) = 12*e^2*|log a| by field_simp] at h
  apply (six_envelope (show 0 ≤ k*e^2 by positivity) a).trans
  rw [mul_assoc (1 + (k*e^2)/σ + 2*(k*e^2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcomp : exp (6*(k*e^2)*|log a|) ≤ exp (12*e^2*|log a|) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hk' (show 0 ≤ e^2*|log a| by positivity)])
  apply le_trans (mul_le_mul_of_nonneg_left (hcomp.trans h) (sq_nonneg a))
  apply le_trans (le_of_eq (show a^2 * (exp (12*e/c*log m) *
      ((1-12*e/c) + 12*e/c/m * exp (c*e*|log a|))) =
    exp (12*e/c*log m) * ((1-12*e/c)*a^2 + (12*e/c/m) * (a^2 * exp (c*e*|log a|))) by ring))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (proxy_lower he hc h1 hs a) (by positivity))) (exp_pos _).le

set_option maxHeartbeats 700000 in
lemma tangent_integral {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) {k : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hsm : 12*e ≤ c) :
    (1 + (k*e^2)/σ) + (2*((k*e^2)/σ)) * (∫ x, price ((k*e^2)) (f x)) ≤
      (1 + (k*e^2)/σ + 2*(k*e^2)) * exp (12*e/c * log (spread e s c f)) := by
  have hm := spread_pos hf hp he hc
  have hi := (price_int hf hp he hc h1 hs hk hk' (by linarith)).1
  obtain ⟨hu,hv⟩ := proxy_int hf hp c
  let q := (1 + (k*e^2)/σ + 2*(k*e^2)) * exp (12*e/c * log (spread e s c f))
  have hL := hf.mem.integrable_sq.const_mul (1+(k*e^2)/σ)
  have hR := hi.const_mul (2*((k*e^2)/σ))
  have hA := hf.mem.integrable_sq.const_mul (1-12*e/c)
  have hB := hu.const_mul (12*e/c/spread e s c f)
  have h := integral_mono (hL.add hR) ((hA.add hB).const_mul q)
    (fun x => price_tangent he hc h1 hs hk hk' hsm hm (f x))
  rw [integral_add' hL hR,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' hA hB,integral_const_mul,integral_const_mul,hv] at h
  have hA1 : (∫ x, f x ^ 2) = 1 := hf.2.2.2.2.1
  rw [hA1,mul_one,mul_one,div_mul_cancel₀ _ hm.ne',sub_add_cancel,mul_one] at h
  exact h

lemma far_tangent {f : X → ℝ} (hf : valid f) {e s c : ℝ} (hp : caps e s f)
    (he : 0 < e) (hc : 0 < c) (h1 : c ≤ 1) (hs : c ≤ s) {k : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (hsm : 12*e ≤ c)
    (hi : Integrable (hiFar ((k*e^2)) f) μ) :
    1 + (k*e^2)/σ * (∫ z, hiFar ((k*e^2)) f z ∂μ) ≤
      (1 + (k*e^2)/σ + 2*(k*e^2)) * exp (12*e/c * log (spread e s c f)) := by
  have hσ := sigma_pos
  have hk0 : 0<k := by linarith
  have hF := hiFar_upper (by positivity : 0 ≤ k*e^2) (by nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg e)] : (k*e^2) ≤ 1) hf
    (price_int hf hp he hc h1 hs hk hk' (by linarith)).1 hi
  apply le_trans _ (tangent_integral hf hp he hc h1 hs hk hk' hsm)
  linarith only [mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (k*e^2)/σ)]
end TF081
end

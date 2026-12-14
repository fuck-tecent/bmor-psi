import Conjectures.Tfc.Tf081.GroundDefs
/- SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf082SmoothTests.Estimates to the variable
kernel exponent k e², uniformly for 1/2 ≤ k ≤ 2. -/
open MeasureTheory Filter Set Topology Real TF082 TF082.Seq
open TF082Q (profile)
open TfcTf000.AlphaZero
open TF086transfer (μ)
noncomputable section
namespace TF081
def den (k e s : ℝ) (f : X → ℝ) :=
  (mass (-e) f)^(ea k e s) * (mass (s*e) f)^(eb k e s)
theorem den_pos (k : ℝ) {e s : ℝ} {f : X → ℝ} (hf : valid f) (hc : caps e s f) :
    0 < den k e s f :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (bump_int hf hc.1).2.2) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (bump_int hf hc.2).2.2) _)

theorem den_log (k : ℝ) {e s : ℝ} {f : X → ℝ} (hf : valid f) (hc : caps e s f) :
    Real.log (den k e s f) =
    ea k e s * Real.log (mass (-e) f) + eb k e s * Real.log (mass (s*e) f) := by
  have hm := zero_lt_one.trans_le (bump_int hf hc.1).2.2
  have hn := zero_lt_one.trans_le (bump_int hf hc.2).2.2
  rw [den,Real.log_mul (by positivity) (by positivity),Real.log_rpow hm,Real.log_rpow hn]

lemma den_ge {k e s : ℝ} {f : X → ℝ} (hf : valid f) (hp : caps e s f)
    (h1 : 0 ≤ ea k e s) (h2 : 0 ≤ eb k e s) : 1 ≤ den k e s f :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow (bump_int hf hp.1).2.2 h1)
    (one_le_rpow (bump_int hf hp.2).2.2 h2)

lemma den_log_floor {k e s d : ℝ} {f : X → ℝ} (hf : valid f) (hp : caps e s f)
    (hd : 0 < d) (h1 : d ≤ ea k e s) (h2 : d ≤ eb k e s) :
    d * log (excess e s f) ≤ log (den k e s f) := by
  have ha := (bump_int hf hp.1).2.2
  have hb := (bump_int hf hp.2).2.2
  have hA := zero_lt_one.trans_le ha
  have hB := zero_lt_one.trans_le hb
  have hm : excess e s f ≤ mass (-e) f * mass (s*e) f := by
    rw [excess]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le (error_int hf hp).2.2) hm) hd.le)
  rw [Real.log_mul hA.ne' hB.ne',den,Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hA,Real.log_rpow hB,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg ha))
    (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hb))

lemma weight_floor {k e s c b : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he1 : e < 1/2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hs : c ≤ s) (hb : s ≤ b) :
    c / (3*(1+b)) ≤ ea k e s ∧ c / (3*(1+b)) ≤ eb k e s := by
  have hsp := hc.trans_le hs
  have hbp := hsp.trans_le hb
  have h : c/(3*(1+b)) ≤ c/(3*(1+s)) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr)
  constructor
  · apply h.trans
    rw [ea]
    field_simp
    linarith only [hc,hs, mul_nonneg (by linarith : 0 ≤ k) (by positivity : 0 ≤ 2*e+s*e^2)]
  · apply h.trans
    rw [eb]
    field_simp
    linarith only [hc1,he1,mul_le_mul_of_nonneg_right hk' he.le,mul_nonneg (by linarith : 0 ≤ k) (sq_nonneg e)]

lemma quotient_den (k : ℝ) {e s : ℝ} (he : 0 < e) (h1 : e < 1) (hs : 0 < s) (f : X → ℝ) :
    quotient k e s f = TF082Q.interact (k*e^2) f / den k e s f := by
  rw [quotient,den,mass,mass]
  simp_rw [tilt_eq (show 0 < 2 + -e by linarith),tilt_eq (show 0 < 2 + s*e by positivity),
    ← sub_eq_add_neg]

end TF081
end

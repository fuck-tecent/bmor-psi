import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Support
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.PaidCellMass
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual.Actual
open Real Set MeasureTheory NodeExtension FirstFeedbackIntegrals
open WuHf4Actual.TerminalE WuHf4Actual.Envelope WuHf4Actual.Payment
open WuHf4Actual.Zero WuHf4Actual.Compact WuHf4Actual.KernelData
open scoped Interval BigOperators

def argument (t v : ℝ) : ℝ := (t + 1) / (v - 1)
def density (t v : ℝ) : ℝ := Envelope.basicLower (argument t v) / v
def innerPrimitive (t v : ℝ) : ℝ :=
  -Zero.zeroPrimitive (argument t v) + TerminalE.primitive (-(t + 1)) (argument t v)

theorem pole_quadratic {t : ℝ} (ht : t ∈ Icc 1 3) :
    TerminalE.q (-(t + 1)) < 0 := by
  unfold TerminalE.q
  have hm : 0 ≤ t * (3 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  nlinarith [ht.1]

theorem argument_bounds {t v : ℝ} (ht : 1 ≤ t) (hv : v ∈ Icc 3 (t + 2)) :
    1 ≤ argument t v ∧ argument t v ≤ (t + 1) / 2 := by
  have hv1 : 0 < v - 1 := by linarith [hv.1]
  constructor
  · exact (one_le_div hv1).mpr (by linarith [hv.2])
  · apply (div_le_div_iff₀ hv1 (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [hv.1]

theorem argument_deriv {t v : ℝ} (hv : 3 ≤ v) :
    HasDerivAt (argument t) (-(t + 1) / (v - 1) ^ 2) v := by
  have hv1 : v - 1 ≠ 0 := by linarith
  convert (((hasDerivAt_id v).sub_const 1).inv hv1).const_mul (t + 1) using 1 <;>
    first | rfl | (dsimp; ring)

theorem innerPrimitive_deriv {t v : ℝ} (ht : t ∈ Icc 1 3)
    (hv : v ∈ Icc 3 (t + 2)) :
    HasDerivAt (innerPrimitive t) (density t v) v := by
  have hx := (argument_bounds ht.1 hv).1
  have hp : -(t + 1) ≠ 0 := by linarith [ht.1]
  have hp1 : -(t + 1) + 1 ≠ 0 := by linarith [ht.1]
  have hxp : argument t v - (-(t + 1)) ≠ 0 := by linarith [ht.1, hx]
  have hv0 : v ≠ 0 := by linarith [hv.1]
  have hv1 : v - 1 ≠ 0 := by linarith [hv.1]
  have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
  have h0 := (Zero.zeroPrimitive_deriv hx).comp v (argument_deriv hv.1)
  have hpole := (TerminalE.primitive_deriv hp hp1 (pole_quadratic ht).ne hx hxp).comp v
    (argument_deriv hv.1)
  convert h0.neg.add hpole using 1 <;> first | rfl | skip
  have he : argument t v - (-(t + 1)) = (t + 1) * v / (v - 1) := by
    unfold argument
    field_simp
    ring
  rw [he]
  unfold density argument
  field_simp [hv0, hv1, ht1]
  ring

theorem basicLower_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt Envelope.basicLower x := by
  unfold Envelope.basicLower Recovery.lowerGapPayment Residual.payment Residual.denom
    Log.lowerLog Log.upperLog
  fun_prop (disch := positivity)

theorem density_continuousOn {t : ℝ} (ht : 1 ≤ t) :
    ContinuousOn (density t) (uIcc 3 (t + 2)) := by
  rw [uIcc_of_le (by linarith : (3 : ℝ) ≤ t + 2)]
  intro v hv
  have hv0 : v ≠ 0 := by linarith [hv.1]
  have harg : 0 < argument t v := by
    unfold argument
    exact div_pos (by linarith [ht]) (by linarith [hv.1])
  have hcont : ContinuousAt (argument t) v := by
    unfold argument
    fun_prop (disch := first | positivity | linarith [hv.1])
  have hd : ContinuousAt (density t) v :=
    ((basicLower_continuousAt harg).comp hcont).div continuousAt_id hv0
  exact hd.continuousWithinAt

theorem density_integrable {t : ℝ} (ht : 1 ≤ t) :
    IntervalIntegrable (density t) volume 3 (t + 2) :=
  (density_continuousOn ht).intervalIntegrable

def innerMass (t : ℝ) : ℝ := innerPrimitive t (t + 2) - innerPrimitive t 3

theorem density_integral {t : ℝ} (ht : t ∈ Icc 1 3) :
    (∫ v in (3 : ℝ)..t + 2, density t v) = innerMass t := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v hv
    rw [uIcc_of_le (by linarith [ht.1] : (3 : ℝ) ≤ t + 2)] at hv
    exact innerPrimitive_deriv ht hv
  · exact density_integrable ht.1

theorem innerMass_le_sigma {t : ℝ} (ht : t ∈ Icc 1 3) :
    innerMass t ≤ NodeExtension.sigma 3 (t + 2) (t + 1) := by
  rw [← density_integral ht]
  have hi := NodeExtension.sigma_integrable (a := 3) (b := t + 2) (c := t + 1)
    (by norm_num) (by linarith [ht.1]) (by linarith [ht.1])
  apply intervalIntegral.integral_mono_on (by linarith [ht.1] : (3 : ℝ) ≤ t + 2)
    (density_integrable ht.1) hi
  intro v hv
  have hx := (argument_bounds ht.1 hv).1
  exact div_le_div_of_nonneg_right (Envelope.basicLower_le hx) (by linarith [hv.1])

theorem innerMass_endpoints {t : ℝ} (ht : t ∈ Icc 1 3) :
    innerMass t = -Zero.zeroPrimitive 1 + TerminalE.primitive (-(t + 1)) 1 +
      Zero.zeroPrimitive ((t + 1) / 2) - TerminalE.primitive (-(t + 1)) ((t + 1) / 2) := by
  have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
  have he : argument t (t + 2) = 1 := by
    unfold argument
    rw [show t + 2 - 1 = t + 1 by ring, div_self ht1]
  unfold innerMass innerPrimitive
  rw [he]
  unfold argument
  norm_num
  ring

def endpointMass (t : ℝ) : ℝ :=
  -Zero.zeroPrimitive 1 + TerminalE.primitive (-(t + 1)) 1 +
    Zero.zeroPrimitive ((t + 1) / 2) - TerminalE.primitive (-(t + 1)) ((t + 1) / 2)

theorem endpointMass_eq {t : ℝ} (ht : t ∈ Icc 1 3) : endpointMass t = innerMass t :=
  (innerMass_endpoints ht).symm

def logZeroCoeff (p : ℝ) : ℝ := k + c + d + TerminalE.e + f + h - zeroOne p
def logNegCoeff (p : ℝ) : ℝ := -c - d - TerminalE.e - f - negOne p
def logQuadCoeff (p : ℝ) : ℝ := (-h - quadOne p) / 2
def logRadCoeff (p : ℝ) : ℝ :=
  ((g - 8 * h - quadZero p) - 4 * (-h - quadOne p)) / (2 * radical)

def jointRational (p x : ℝ) : ℝ :=
  (-a + zeroTwo p) / x - b / (2 * x ^ 2) +
  (d + TerminalE.e + f + negTwo p) / (x + 1) +
  (TerminalE.e + f + negThree p) / (2 * (x + 1) ^ 2) +
  (f + negFour p) / (3 * (x + 1) ^ 3)

def jointPrimitive (p x : ℝ) : ℝ :=
  logZeroCoeff p * log x + logNegCoeff p * log (x + 1) - mainCoeff p * log (x - p) +
  logQuadCoeff p * log (q x) +
  logRadCoeff p * (log (x + 4 - radical) - log (x + 4 + radical)) + jointRational p x

theorem jointPrimitive_identity (p x : ℝ) :
    jointPrimitive p x = Zero.zeroPrimitive x - TerminalE.primitive p x := by
  unfold jointPrimitive logZeroCoeff logNegCoeff logQuadCoeff logRadCoeff jointRational
    Zero.zeroPrimitive TerminalE.primitive TerminalE.quadraticPrimitive Payment.polePrimitive
  simp only [sub_zero, sub_neg_eq_add, zero_div, sub_zero]
  ring

theorem endpointMass_collected (t : ℝ) :
    endpointMass t = jointPrimitive (-(t + 1)) ((t + 1) / 2) -
      jointPrimitive (-(t + 1)) 1 := by
  rw [jointPrimitive_identity, jointPrimitive_identity]
  unfold endpointMass
  ring

def collectedMass (t : ℝ) : ℝ :=
  logZeroCoeff (-(t + 1)) * log ((t + 1) / 2) +
  logNegCoeff (-(t + 1)) * (log ((t + 1) / 2 + 1) - log 2) -
  mainCoeff (-(t + 1)) * (log ((t + 1) / 2 - (-(t + 1))) - log (1 - (-(t + 1)))) +
  logQuadCoeff (-(t + 1)) * (log (q ((t + 1) / 2)) - log (q 1)) +
  logRadCoeff (-(t + 1)) * (log ((t + 1) / 2 + 4 - radical) -
    log ((t + 1) / 2 + 4 + radical) - log (1 + 4 - radical) + log (1 + 4 + radical)) +
  jointRational (-(t + 1)) ((t + 1) / 2) - jointRational (-(t + 1)) 1

theorem collectedMass_identity (t : ℝ) : collectedMass t = endpointMass t := by
  rw [endpointMass_collected]
  unfold collectedMass jointPrimitive
  simp only [log_one, mul_zero]
  norm_num
  ring

theorem joint_coefficient_balance (p : ℝ) :
    logZeroCoeff p + logNegCoeff p + 2 * logQuadCoeff p = mainCoeff p := by
  unfold logZeroCoeff logNegCoeff logQuadCoeff mainCoeff zeroOne negOne quadOne
  ring

theorem zero_coefficient_formula {t : ℝ} (ht : 1 ≤ t) :
    logZeroCoeff (-(t + 1)) = -(2145 * t ^ 2 + 4418 * t + 2280) / (210 * (t + 1) ^ 2) := by
  have ht1 : t + 1 ≠ 0 := by linarith
  unfold logZeroCoeff zeroOne TerminalE.h k a b c d TerminalE.e f g
  field_simp
  ring

theorem zero_coefficient_neg {t : ℝ} (ht : 1 ≤ t) : logZeroCoeff (-(t + 1)) < 0 := by
  rw [zero_coefficient_formula ht]
  have h : 0 < t := by linarith
  apply div_neg_of_neg_of_pos
  · apply neg_neg_of_pos
    positivity
  · positivity

theorem neg_coefficient_formula {t : ℝ} (ht : 1 ≤ t) :
    logNegCoeff (-(t + 1)) =
      64 * (10 * t ^ 4 + 18 * t ^ 3 - t ^ 2 - 6 * t + 3) / (945 * t ^ 4) := by
  have ht0 : t ≠ 0 := by linarith
  unfold logNegCoeff negOne c d TerminalE.e f
  rw [show -(t + 1) + 1 = -t by ring]
  field_simp [ht0]
  ring

theorem neg_coefficient_pos {t : ℝ} (ht : 1 ≤ t) : 0 < logNegCoeff (-(t + 1)) := by
  rw [neg_coefficient_formula ht]
  have ht0 : 0 < t := by linarith
  have hn : 10 * t ^ 4 + 18 * t ^ 3 - t ^ 2 - 6 * t + 3 =
      10 * (t - 1) ^ 4 + 58 * (t - 1) ^ 3 + 113 * (t - 1) ^ 2 + 86 * (t - 1) + 24 := by ring
  rw [hn]
  positivity

theorem quad_coefficient_formula {t : ℝ} (ht : t ∈ Icc 1 3) :
    logQuadCoeff (-(t + 1)) =
      250 * (-5 * t ^ 2 + 21 * t + 26) / (189 * (-t ^ 2 + 6 * t + 6)) := by
  have hq := (pole_quadratic ht).ne
  unfold q at hq
  have hd : -t ^ 2 + 6 * t + 6 ≠ 0 := by
    intro he
    apply hq
    nlinarith only [he]
  unfold logQuadCoeff quadOne TerminalE.residue TerminalE.h k a b c d TerminalE.e f g q
  rw [show (-(t + 1)) ^ 2 + 8 * -(t + 1) + 1 = -(-t ^ 2 + 6 * t + 6) by ring]
  generalize hs : -t ^ 2 + 6 * t + 6 = s at *
  field_simp [hd]
  nlinarith only [hs]

theorem quad_coefficient_pos {t : ℝ} (ht : t ∈ Icc 1 3) :
    0 < logQuadCoeff (-(t + 1)) := by
  rw [quad_coefficient_formula ht]
  have hp := pole_quadratic ht
  unfold q at hp
  have hd : 0 < -t ^ 2 + 6 * t + 6 := by nlinarith
  have hn : 0 < -5 * t ^ 2 + 21 * t + 26 := by
    have hm : 0 ≤ t * (3 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith [ht.1]
  exact div_pos (mul_pos (by norm_num) hn) (mul_pos (by norm_num) hd)

theorem rad_coefficient_formula {t : ℝ} (ht : t ∈ Icc 1 3) :
    logRadCoeff (-(t + 1)) =
      250 * (-11 * t ^ 2 + 97 * t + 108) / (189 * radical * (-t ^ 2 + 6 * t + 6)) := by
  have hq := (pole_quadratic ht).ne
  have hr := radical_pos.ne'
  unfold q at hq
  have hd : -t ^ 2 + 6 * t + 6 ≠ 0 := by
    intro he
    apply hq
    nlinarith only [he]
  unfold logRadCoeff quadZero quadOne TerminalE.residue TerminalE.h k a b c d TerminalE.e f g q
  rw [show (-(t + 1)) ^ 2 + 8 * -(t + 1) + 1 = -(-t ^ 2 + 6 * t + 6) by ring]
  generalize hs : -t ^ 2 + 6 * t + 6 = s at *
  field_simp [hd, hr]
  nlinarith only [hs]

theorem rad_coefficient_pos {t : ℝ} (ht : t ∈ Icc 1 3) :
    0 < logRadCoeff (-(t + 1)) := by
  rw [rad_coefficient_formula ht]
  have hp := pole_quadratic ht
  unfold q at hp
  have hd : 0 < -t ^ 2 + 6 * t + 6 := by nlinarith
  have hn : 0 < -11 * t ^ 2 + 97 * t + 108 := by
    have hm : 0 ≤ t * (3 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith [ht.1]
  exact div_pos (mul_pos (by norm_num) hn)
    (mul_pos (mul_pos (by norm_num) radical_pos) hd)

def zeroRatio (t : ℝ) : ℝ := (t + 2) / 3
def negRatio (t : ℝ) : ℝ := (t + 3) * (t + 2) / (6 * (t + 1))
def quadRatio (t : ℝ) : ℝ := (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2)
def radRatio (t : ℝ) : ℝ :=
  ((t + 9 - 2 * radical) * (5 + radical)) / ((t + 9 + 2 * radical) * (5 - radical))

theorem zeroRatio_ge {t : ℝ} (ht : 1 ≤ t) : 1 ≤ zeroRatio t := by
  unfold zeroRatio
  linarith

theorem negRatio_ge {t : ℝ} (ht : 1 ≤ t) : 1 ≤ negRatio t := by
  unfold negRatio
  apply (one_le_div (by positivity : 0 < 6 * (t + 1))).mpr
  have h : 0 ≤ (t - 1) * (t + 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h]

theorem quadRatio_ge {t : ℝ} (ht : 1 ≤ t) : 1 ≤ quadRatio t := by
  unfold quadRatio
  apply (one_le_div (by positivity : 0 < 90 * (t + 1) ^ 2)).mpr
  have he : (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 - 90 * (t + 1) ^ 2 =
      (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 + 60 * (t - 1) := by ring
  have h : 0 ≤ t - 1 := by linarith
  have hn : 0 ≤ (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 + 60 * (t - 1) := by
    positivity
  linarith only [he, hn]

theorem radRatio_ge {t : ℝ} (ht : 1 ≤ t) : 1 ≤ radRatio t := by
  have h5 : 0 < 5 - radical := by linarith [radical_lt_four]
  have hp : 0 < t + 9 + 2 * radical := by linarith [radical_pos]
  unfold radRatio
  apply (one_le_div (mul_pos hp h5)).mpr
  have h : 0 ≤ radical * (t - 1) := mul_nonneg radical_pos.le (by linarith)
  nlinarith only [h]

theorem mass_regrouped {t : ℝ} (ht : 1 ≤ t) :
    collectedMass t =
      logZeroCoeff (-(t + 1)) * log (zeroRatio t) +
      logNegCoeff (-(t + 1)) * log (negRatio t) +
      logQuadCoeff (-(t + 1)) * log (quadRatio t) +
      logRadCoeff (-(t + 1)) * log (radRatio t) +
      jointRational (-(t + 1)) ((t + 1) / 2) - jointRational (-(t + 1)) 1 := by
  let x := (t + 1) / 2
  let m := (x - (-(t + 1))) / (1 - (-(t + 1)))
  have hx : 0 < x := by dsimp [x]; linarith
  have hxp : 0 < x - (-(t + 1)) := by dsimp [x]; linarith
  have h1p : 0 < 1 - (-(t + 1)) := by linarith
  have hm : 0 < m := div_pos hxp h1p
  have hq : 0 < q x := by unfold q; positivity
  have hq1 : 0 < q 1 := by norm_num [q]
  have hxm : 0 < x + 4 - radical := by dsimp [x]; linarith [radical_lt_four]
  have hxp4 : 0 < x + 4 + radical := by linarith [radical_pos]
  have h5m : 0 < 1 + 4 - radical := by linarith [radical_lt_four]
  have h5p : 0 < 1 + 4 + radical := by linarith [radical_pos]
  have ht1 : t + 1 ≠ 0 := by linarith
  have ht2 : t + 2 ≠ 0 := by linarith
  have ht2' : 1 - (-(t + 1)) ≠ 0 := h1p.ne'
  have he0 : zeroRatio t = x / m := by
    dsimp [zeroRatio, m, x]
    field_simp
    ring
  have he1 : negRatio t = ((x + 1) / 2) / m := by
    dsimp [negRatio, m, x]
    field_simp
    ring
  have heq : quadRatio t = (q x / q 1) / m ^ 2 := by
    dsimp [quadRatio, m, x, q]
    field_simp
    ring
  have her : radRatio t = ((x + 4 - radical) * (1 + 4 + radical)) /
      ((x + 4 + radical) * (1 + 4 - radical)) := by
    have hd : (t + 9 + 2 * radical) * (5 - radical) ≠ 0 := by
      apply mul_ne_zero
      · have hp : 0 < t + 9 + 2 * radical := by linarith [radical_pos]
        exact hp.ne'
      · have hm5 : 0 < 5 - radical := by linarith [radical_lt_four]
        exact hm5.ne'
    apply (div_eq_div_iff hd (mul_pos hxp4 h5m).ne').mpr
    dsimp [radRatio, x]
    ring
  have hl0 : log (zeroRatio t) = log x - log m := by
    rw [he0, log_div hx.ne' hm.ne']
  have hl1 : log (negRatio t) = log (x + 1) - log 2 - log m := by
    rw [he1, log_div (div_pos (by positivity) (by norm_num)).ne' hm.ne',
      log_div (by positivity : x + 1 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  have hlq : log (quadRatio t) = log (q x) - log (q 1) - 2 * log m := by
    rw [heq, log_div (div_pos hq hq1).ne' (pow_ne_zero 2 hm.ne'),
      log_div hq.ne' hq1.ne', log_pow]
    norm_num
  have hlr : log (radRatio t) =
      log (x + 4 - radical) - log (x + 4 + radical) -
      log (1 + 4 - radical) + log (1 + 4 + radical) := by
    rw [her, log_div (mul_pos hxm h5p).ne' (mul_pos hxp4 h5m).ne',
      log_mul hxm.ne' h5p.ne', log_mul hxp4.ne' h5m.ne']
    ring
  have hlm : log m = log (x - (-(t + 1))) - log (1 - (-(t + 1))) :=
    log_div hxp.ne' h1p.ne'
  rw [hl0, hl1, hlq, hlr]
  unfold collectedMass
  change _ = _
  dsimp [x] at hlm ⊢
  rw [← hlm]
  have hb := joint_coefficient_balance (-(t + 1))
  rw [← hb]
  ring

def paidMass (t : ℝ) : ℝ :=
  logZeroCoeff (-(t + 1)) * Envelope.splitUpper (zeroRatio t) +
  logNegCoeff (-(t + 1)) * Envelope.splitLower (negRatio t) +
  logQuadCoeff (-(t + 1)) * Envelope.splitLower (quadRatio t) +
  logRadCoeff (-(t + 1)) * Envelope.splitLower (radRatio t) +
  jointRational (-(t + 1)) ((t + 1) / 2) - jointRational (-(t + 1)) 1

theorem paidMass_le_collected {t : ℝ} (ht : t ∈ Icc 1 3) : paidMass t ≤ collectedMass t := by
  have h0 := mul_le_mul_of_nonpos_left (Envelope.le_splitUpper (zeroRatio_ge ht.1))
    (zero_coefficient_neg ht.1).le
  have h1 := mul_le_mul_of_nonneg_left (Envelope.splitLower_le (negRatio_ge ht.1))
    (neg_coefficient_pos ht.1).le
  have hq := mul_le_mul_of_nonneg_left (Envelope.splitLower_le (quadRatio_ge ht.1))
    (quad_coefficient_pos ht).le
  have hr := mul_le_mul_of_nonneg_left (Envelope.splitLower_le (radRatio_ge ht.1))
    (rad_coefficient_pos ht).le
  rw [mass_regrouped ht.1]
  unfold paidMass
  linarith only [h0, h1, hq, hr]

theorem jointRational_endpoint {t : ℝ} (ht : 1 ≤ t) :
    jointRational (-(t + 1)) ((t + 1) / 2) - jointRational (-(t + 1)) 1 =
      t * OuterFTC.jointNum t / OuterFTC.jointDen t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have ht3 : t + 3 ≠ 0 := by linarith
  unfold jointRational OuterFTC.jointNum OuterFTC.jointDen
  unfold zeroTwo negTwo negThree negFour a b d TerminalE.e f
  rw [show -(t + 1) + 1 = -t by ring]
  field_simp [ht0, ht1, ht3]
  ring

theorem compactKernel_mul_eq_paidMass {t : ℝ} (ht : t ∈ Icc 1 3) :
    Compact.compactKernel t * t = paidMass t := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
  have ht3 : t + 3 ≠ 0 := by linarith [ht.1]
  have hrad : TerminalE.radical ≠ 0 := TerminalE.radical_pos.ne'
  have hquad : -t ^ 2 + 6 * t + 6 ≠ 0 := by
    have h : 0 < -t ^ 2 + 6 * t + 6 := by nlinarith [ht.1, ht.2]
    exact h.ne'
  have harg0 : (t + 2) / 3 = zeroRatio t := rfl
  have harg1 : (t + 3) * (t + 2) / (6 * (t + 1)) = negRatio t := rfl
  have harg2 : (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2) = quadRatio t := rfl
  have harg3 : ((t + 9 - 2 * radical) * (5 + radical)) /
      ((t + 9 + 2 * radical) * (5 - radical)) = radRatio t := rfl
  have hsu0 : Compact.suCompact (zeroRatio t) = Envelope.splitUpper (zeroRatio t) :=
    (Compact.suCompact_eq (zeroRatio_ge ht.1)).trans (KernelData.su_eq (zeroRatio_ge ht.1))
  have hsl1 : Compact.slCompact (negRatio t) = Envelope.splitLower (negRatio t) :=
    (Compact.slCompact_eq (negRatio_ge ht.1)).trans (KernelData.sl_eq (negRatio_ge ht.1))
  have hslq : Compact.slCompact (quadRatio t) = Envelope.splitLower (quadRatio t) :=
    (Compact.slCompact_eq (quadRatio_ge ht.1)).trans (KernelData.sl_eq (quadRatio_ge ht.1))
  have hslr : Compact.slCompact (radRatio t) = Envelope.splitLower (radRatio t) :=
    (Compact.slCompact_eq (radRatio_ge ht.1)).trans (KernelData.sl_eq (radRatio_ge ht.1))
  unfold Compact.compactKernel paidMass
  rw [harg0, harg1, harg2, harg3]
  rw [hsu0, hsl1, hslq, hslr]
  have hrat := jointRational_endpoint ht.1
  have hcoeff0 := zero_coefficient_formula ht.1
  have hcoeff1 := neg_coefficient_formula ht.1
  have hcoeffq := quad_coefficient_formula ht
  have hcoeffr := rad_coefficient_formula ht
  rw [hcoeff0, hcoeff1, hcoeffq, hcoeffr]
  have hrat_context :
      jointRational (-(t + 1)) ((t + 1) / 2) =
        (jointRational (-(t + 1)) ((t + 1) / 2) - jointRational (-(t + 1)) 1) +
        jointRational (-(t + 1)) 1 := by ring
  rw [hrat_context, hrat]
  unfold OuterFTC.jointNum OuterFTC.jointDen
  field_simp [ht0, ht1, ht3, hrad, hquad] <;> ring

theorem compactKernel_le_sigma_div {t : ℝ} (ht : t ∈ Icc 1 3) :
    Compact.compactKernel t ≤ NodeExtension.sigma 3 (t + 2) (t + 1) / t := by
  have ht0 : 0 < t := by linarith [ht.1]
  calc
    Compact.compactKernel t = paidMass t / t :=
      (eq_div_iff ht0.ne').mpr (compactKernel_mul_eq_paidMass ht)
    _ ≤ collectedMass t / t := div_le_div_of_nonneg_right (paidMass_le_collected ht) ht0.le
    _ = endpointMass t / t := by rw [collectedMass_identity]
    _ = innerMass t / t := by rw [endpointMass_eq ht]
    _ ≤ NodeExtension.sigma 3 (t + 2) (t + 1) / t :=
      div_le_div_of_nonneg_right (innerMass_le_sigma ht) ht0.le

theorem original_sigma_continuous :
    ContinuousOn (fun t : ℝ => NodeExtension.sigma 3 (t + 2) (t + 1)) (uIcc 1 3) := by
  have hq : IntervalIntegrable (fun v : ℝ => log (v - 1) / v) volume 3 5 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := by norm_num)
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hv1 : v - 1 ≠ 0 := by linarith [hv.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have hc := intervalIntegral.continuousOn_primitive_interval' hq
    (show (3 : ℝ) ∈ uIcc 3 5 from left_mem_uIcc)
  have hm : MapsTo (fun t : ℝ => t + 2) (uIcc 1 3) (uIcc 3 5) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hp := hc.comp (continuousOn_id.add continuousOn_const) hm
  have hl : ContinuousOn (fun t : ℝ => log (t + 1) * log ((t + 2) / 3))
      (uIcc 1 3) := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    have h1 : t + 1 ≠ 0 := by linarith [ht.1]
    have h2 : (t + 2) / 3 ≠ 0 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  apply (hl.sub hp).congr
  intro t ht
  rw [uIcc_of_le (by norm_num)] at ht
  have ht0 : 0 < t + 1 := by linarith [ht.1]
  have ht2 : 0 < t + 2 := by linarith [ht.1]
  have hab : (3 : ℝ) ≤ t + 2 := by linarith [ht.1]
  have hir := (reciprocal_continuous (by norm_num : (0 : ℝ) < 3) hab).intervalIntegrable
    (μ := volume)
  have hiq : IntervalIntegrable (fun v : ℝ => log (v - 1) / v) volume 3 (t + 2) := by
    apply hq.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by linarith [ht.2])
  have he : NodeExtension.sigma 3 (t + 2) (t + 1) =
      ∫ v in (3 : ℝ)..(t + 2), log (t + 1) * (1 / v) - log (v - 1) / v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hab] at hv
    have hv1 : v - 1 ≠ 0 := by linarith [hv.1]
    dsimp only
    rw [log_div ht0.ne' hv1]
    ring
  dsimp only [Pi.sub_apply, Function.comp_apply, Pi.add_apply, id]
  rw [he, intervalIntegral.integral_sub (hir.const_mul _) hiq,
    intervalIntegral.integral_const_mul, integral_one_div_of_pos (by norm_num) ht2]

def endpointNumerator (z : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 9, z k * WuHf4Actual.endpointCellMass (upperLeft k) (upperNode k)

theorem endpointNumerator_eq_integral (z : Fin 9 → ℝ) :
    endpointNumerator z = ∫ t in (1 : ℝ)..3, nineProfile z t * Compact.compactKernel t := by
  have hw : ContinuousOn Compact.compactKernel (uIcc (1 : ℝ) 3) := by
    rw [uIcc_of_le (by norm_num)]
    exact WuHf4Actual.compactKernel_continuousOn
  rw [profile_integral_cells z le_rfl (by norm_num [upperNode]) hw]
  unfold endpointNumerator
  apply Finset.sum_congr rfl
  intro k _
  have he : cellLeft 1 k = upperLeft k := by
    unfold cellLeft upperLeft
    split_ifs <;> rfl
  have hb := cell_bounds (a := 1) le_rfl (by norm_num [upperNode]) k
  have hleft : 1 ≤ upperLeft k := by
    rw [← he]
    exact hb.1
  have horder : upperLeft k ≤ upperNode k := by
    rw [← he]
    exact hb.2.1
  have hright : upperNode k ≤ 3 := hb.2.2.1
  rw [endpointCellMass_eq_integral hleft horder hright, he]

theorem endpointNumerator_le_actual {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    endpointNumerator z ≤
      ∫ t in (1 : ℝ)..3, nineProfile z t / t * NodeExtension.sigma 3 (t + 2) (t + 1) := by
  rw [endpointNumerator_eq_integral]
  have hp := nineProfile_integrable z
  have hw : ContinuousOn Compact.compactKernel (uIcc (1 : ℝ) 3) := by
    rw [uIcc_of_le (by norm_num)]
    exact WuHf4Actual.compactKernel_continuousOn
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hp.mul_continuousOn hw)
    ((profile_div_integrable hp).mul_continuousOn original_sigma_continuous)
  intro t ht
  have h := mul_le_mul_of_nonneg_left (compactKernel_le_sigma_div ht) (nineProfile_nonneg hz t)
  convert h using 1
  ring

end WuHf4Actual.Actual

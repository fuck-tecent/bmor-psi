import Mathlib
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

/-!
The support layer for the sixth-panel Hf4 certificate.  It contains only the
small rational model, the fixed logarithm envelopes, and the selected pole
primitives needed by the direct certificate.  The names are deliberately
placed below `WuHf4Actual` so that the archived declarations remain untouched.
-/

noncomputable section
namespace WuHf4Actual

namespace TerminalE
open Real

def radical : ℝ := sqrt 15

theorem radical_pos : 0 < radical := by
  unfold radical
  positivity

theorem radical_sq : radical ^ 2 = 15 := by
  unfold radical
  exact sq_sqrt (by norm_num)

theorem radical_lt_four : radical < 4 := by
  nlinarith only [radical_pos, radical_sq]

def q (x : ℝ) : ℝ := x ^ 2 + 8 * x + 1
def k : ℝ := 155 / 42
def a : ℝ := 64 / 105
def b : ℝ := -1 / 30
def c : ℝ := -128 / 105
def d : ℝ := -64 / 945
def e : ℝ := 128 / 315
def f : ℝ := 64 / 315
def g : ℝ := -500 / 21
def h : ℝ := -10 * (k + a + b + c / 2 + d / 4 + e / 8 + f / 16) - g

def basicPartial (x : ℝ) : ℝ :=
  k + a / x + b / x ^ 2 + c / (x + 1) + d / (x + 1) ^ 2 +
    e / (x + 1) ^ 3 + f / (x + 1) ^ 4 + (g * x + h) / q x

end TerminalE

namespace Log
open Real Set

def lowerLog (t : ℝ) : ℝ :=
  2 * ((t - 1) / (t + 1)) + 2 * ((t - 1) / (t + 1)) ^ 3 / 3

def upperLog (t : ℝ) : ℝ :=
  (t - 1) * (t ^ 2 + 10 * t + 1) / (6 * t * (t + 1))

def V (t : ℝ) : ℝ := (3 * upperLog t + 2 * lowerLog t) / 5

theorem anchored_nonnegative {f d : ℝ → ℝ}
    (hd : ∀ t, 1 ≤ t → HasDerivAt f (d t) t)
    (hn : ∀ t, 1 ≤ t → 0 ≤ d t) {t : ℝ} (ht : 1 ≤ t) : f 1 ≤ f t := by
  have hm : MonotoneOn f (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  exact hm (by simp) ht ht

theorem lower_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => log t - lowerLog t) ((t - 1) ^ 4 / (t * (t + 1) ^ 4)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have hq := ((hasDerivAt_id t).sub_const 1).div ((hasDerivAt_id t).add_const 1) ht1
  have h := (hasDerivAt_log ht0).sub ((hq.const_mul 2).add ((hq.pow 3).const_mul 2 |>.div_const 3))
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem upper_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => upperLog t - log t) ((t - 1) ^ 4 / (6 * t ^ 2 * (t + 1) ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have hd : 6 * t * (t + 1) ≠ 0 := by positivity
  have hn := ((hasDerivAt_id t).sub_const 1).mul
    ((((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 10)).add_const 1)
  have hh := ((hasDerivAt_id t).const_mul 6).mul ((hasDerivAt_id t).add_const 1)
  have h := (hn.div hh hd).sub (hasDerivAt_log ht0)
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem log_lower {t : ℝ} (ht : 1 ≤ t) : lowerLog t ≤ log t := by
  have h := anchored_nonnegative (fun x hx => lower_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) ht
  norm_num [lowerLog] at h
  exact h

theorem log_upper {t : ℝ} (ht : 1 ≤ t) : log t ≤ upperLog t := by
  have h := anchored_nonnegative (fun x hx => upper_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) ht
  norm_num [upperLog] at h
  exact h

end Log

namespace Recovery
open Real Set Log TerminalE

def lowerGapPayment (x : ℝ) : ℝ :=
  (6 * x / (x ^ 2 + 8 * x + 1)) * (upperLog x - lowerLog x)

theorem lower_gap_comparison_deriv {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    HasDerivAt (fun t => (log t - lowerLog t) -
      (6 * x / (x ^ 2 + 8 * x + 1)) * ((upperLog t - log t) + (log t - lowerLog t)))
      ((t - 1) ^ 4 * (x - t) * (x * t - 1) /
        (t ^ 2 * (t + 1) ^ 4 * (x ^ 2 + 8 * x + 1))) t := by
  have h := (lower_gap_derivative ht).sub
    (((upper_gap_derivative ht).add (lower_gap_derivative ht)).const_mul
      (6 * x / (x ^ 2 + 8 * x + 1)))
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have hx0 : x ^ 2 + 8 * x + 1 ≠ 0 := by positivity
  convert h using 1 <;> first | rfl | (field_simp [ht0, ht1, hx0]; ring)

theorem lowerGapPayment_le {x : ℝ} (hx : 1 ≤ x) :
    lowerGapPayment x ≤ log x - lowerLog x := by
  let f : ℝ → ℝ := fun t => (log t - lowerLog t) -
    (6 * x / (x ^ 2 + 8 * x + 1)) * ((upperLog t - log t) + (log t - lowerLog t))
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) := lower_gap_comparison_deriv hx ht.1
  have hm : MonotoneOn f (Icc 1 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have htI : t ∈ Icc 1 x := interior_subset ht
    have ht0 : 0 < t := by linarith [htI.1]
    have hx0 : 0 < x := by linarith
    have hxt : 0 ≤ x * t - 1 := by
      nlinarith [htI.1, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr htI.1)]
    have hn : 0 ≤ (t - 1) ^ 4 * (x - t) * (x * t - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr htI.2)) hxt
    have hq : 0 < t ^ 2 * (t + 1) ^ 4 * (x ^ 2 + 8 * x + 1) := by positivity
    exact div_nonneg hn hq.le
  have h := hm (show (1 : ℝ) ∈ Icc 1 x from ⟨le_rfl, hx⟩)
    (show x ∈ Icc 1 x from ⟨hx, le_rfl⟩) hx
  have hbase : f 1 = 0 := by norm_num [f, lowerLog, upperLog]
  have hend : f x = log x - lowerLog x - lowerGapPayment x := by
    dsimp only [f]
    unfold lowerGapPayment
    ring
  rw [hbase, hend] at h
  linarith only [h]

def upperGapPayment (x : ℝ) : ℝ := (x - 1) ^ 7 / (70 * x ^ 2 * (x + 1) ^ 4)

theorem upper_gap_deriv {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => Log.V t - log t) ((t - 1) ^ 6 / (10 * t ^ 2 * (t + 1) ^ 4)) t := by
  have h := (((upper_gap_derivative ht).const_mul 3).sub
    ((lower_gap_derivative ht).const_mul 2)).div_const 5
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  convert h using 1 <;> first
    | (funext z; dsimp [Log.V]; ring)
    | (field_simp [ht0, ht1]; ring)

theorem upper_gap_comparison_deriv {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    HasDerivAt (fun t => (Log.V t - log t) - (t - 1) ^ 7 / (70 * x ^ 2 * (x + 1) ^ 4))
      ((t - 1) ^ 6 / (10 * t ^ 2 * (t + 1) ^ 4) -
        (t - 1) ^ 6 / (10 * x ^ 2 * (x + 1) ^ 4)) t := by
  have h := (upper_gap_deriv ht).sub
    ((((hasDerivAt_id t).sub_const 1).pow 7).div_const (70 * x ^ 2 * (x + 1) ^ 4))
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  convert h using 1 <;> first | rfl | (dsimp; norm_num; field_simp [hx0, hx1]; ring)

theorem upperGapPayment_le {x : ℝ} (hx : 1 ≤ x) :
    upperGapPayment x ≤ Log.V x - log x := by
  let f : ℝ → ℝ := fun t => Log.V t - log t -
    (t - 1) ^ 7 / (70 * x ^ 2 * (x + 1) ^ 4)
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) := upper_gap_comparison_deriv hx ht.1
  have hm : MonotoneOn f (Icc 1 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have htI : t ∈ Icc 1 x := interior_subset ht
    have ht0 : 0 < t := by linarith [htI.1]
    have ht1 : 0 < t + 1 := by linarith
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr <;> linarith [htI.2]
  have h := hm (show (1 : ℝ) ∈ Icc 1 x from ⟨le_rfl, hx⟩)
    (show x ∈ Icc 1 x from ⟨hx, le_rfl⟩) hx
  have hf : f 1 = 0 := by norm_num [f, Log.V, upperLog, lowerLog]
  rw [hf] at h
  exact sub_nonneg.mp h

end Recovery

namespace Residual
open Real Set Log Recovery TerminalE

def denom (x : ℝ) : ℝ := x ^ 2 * (x + 1) ^ 4 * (x ^ 2 + 8 * x + 1)

def primitive (x t : ℝ) : ℝ :=
  (x - 1) ^ 2 * (t - 1) ^ 5 / 5 + (x - 1) ^ 2 * (t - 1) ^ 6 / 6 -
    x * (t - 1) ^ 7 / 7

def payment (x : ℝ) : ℝ := (x - 1) ^ 7 * (5 * x + 7) / (210 * denom x)

theorem primitive_deriv (x t : ℝ) :
    HasDerivAt (primitive x) ((t - 1) ^ 4 * (x - t) * (x * t - 1)) t := by
  have h := (hasDerivAt_id t).sub_const 1
  convert ((((h.pow 5).const_mul ((x - 1) ^ 2)).div_const 5).add
    (((h.pow 6).const_mul ((x - 1) ^ 2)).div_const 6)).sub
    (((h.pow 7).const_mul x).div_const 7) using 1 <;>
    first | rfl | (dsimp [primitive]; ring)

theorem endpoint (x : ℝ) : primitive x x / denom x = payment x := by
  unfold primitive payment
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem payment_le {x : ℝ} (hx : 1 ≤ x) :
    payment x ≤ log x - lowerLog x - Recovery.lowerGapPayment x := by
  let f : ℝ → ℝ := fun t => (log t - lowerLog t) -
    (6 * x / (x ^ 2 + 8 * x + 1)) * ((upperLog t - log t) + (log t - lowerLog t)) -
    primitive x t / denom x
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) :=
    (Recovery.lower_gap_comparison_deriv hx ht.1).sub
      ((primitive_deriv x t).div_const (denom x))
  have hm : MonotoneOn f (Icc 1 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have htI : t ∈ Icc 1 x := interior_subset ht
    have ht0 : 0 < t := by linarith [htI.1]
    have hx0 : 0 < x := by linarith
    have hxt : 0 ≤ x * t - 1 := by
      nlinarith [htI.1, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr htI.1)]
    have hn : 0 ≤ (t - 1) ^ 4 * (x - t) * (x * t - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr htI.2)) hxt
    have hq : 0 < t ^ 2 * (t + 1) ^ 4 * (x ^ 2 + 8 * x + 1) := by positivity
    have hden : t ^ 2 * (t + 1) ^ 4 * (x ^ 2 + 8 * x + 1) ≤ denom x := by
      unfold denom
      gcongr <;> linarith [htI.1, htI.2]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hn hq hden)
  have h := hm (show (1 : ℝ) ∈ Icc 1 x from ⟨le_rfl, hx⟩)
    (show x ∈ Icc 1 x from ⟨hx, le_rfl⟩) hx
  have hbase : f 1 = 0 := by norm_num [f, primitive, lowerLog, upperLog]
  have hend : f x = log x - lowerLog x - Recovery.lowerGapPayment x - payment x := by
    dsimp only [f]
    rw [endpoint]
    unfold Recovery.lowerGapPayment
    ring
  rw [hbase, hend] at h
  linarith only [h]

end Residual

namespace Envelope
open Real Set Log Recovery Residual TerminalE

def V (x : ℝ) : ℝ := Log.V x

theorem envelope_error_comparison {x : ℝ} (hx : 1 ≤ x) :
    (2 / 5) * (upperLog x - lowerLog x) ≤ upperLog x - log x := by
  have hd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun t => (upperLog t - log t) - (2 / 3) * (log t - lowerLog t))
        ((t - 1) ^ 6 / (6 * t ^ 2 * (t + 1) ^ 4)) t := by
    have h := (upper_gap_derivative ht).sub ((lower_gap_derivative ht).const_mul (2 / 3))
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    convert h using 1
    field_simp [ht0, ht1]
    ring
  have h := Log.anchored_nonnegative hd (fun t ht => by positivity) hx
  have hzero : upperLog 1 - log 1 - (2 / 3) * (log 1 - lowerLog 1) = 0 := by
    norm_num [upperLog, lowerLog]
  rw [hzero] at h
  linarith only [h]

theorem log_le_V {x : ℝ} (hx : 1 ≤ x) : log x ≤ V x := by
  have h := envelope_error_comparison hx
  unfold V Log.V
  linarith only [h]

def leftFactor (x : ℝ) : ℝ := (1 + x) / 2
def rightFactor (x : ℝ) : ℝ := 2 * x / (1 + x)

theorem factors {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ leftFactor x ∧ 1 ≤ rightFactor x ∧ leftFactor x * rightFactor x = x := by
  have hp : 0 < 1 + x := by linarith
  refine ⟨by unfold leftFactor; linarith, ?_, ?_⟩
  · unfold rightFactor
    exact (one_le_div hp).2 (by linarith)
  · unfold leftFactor rightFactor
    field_simp

theorem exact_log {x : ℝ} (hx : 1 ≤ x) :
    log x = log (leftFactor x) + log (rightFactor x) := by
  obtain ⟨ha, hb, he⟩ := factors hx
  calc
    log x = log (leftFactor x * rightFactor x) := congrArg log he.symm
    _ = _ := log_mul (by linarith : leftFactor x ≠ 0) (by linarith : rightFactor x ≠ 0)

def basicLower (x : ℝ) : ℝ :=
  lowerLog x + Recovery.lowerGapPayment x + Residual.payment x

def basicUpper (x : ℝ) : ℝ := V x - upperGapPayment x

theorem basicLower_le {x : ℝ} (hx : 1 ≤ x) : basicLower x ≤ log x := by
  have h := Residual.payment_le hx
  unfold basicLower
  linarith only [h]

theorem le_basicUpper {x : ℝ} (hx : 1 ≤ x) : log x ≤ basicUpper x := by
  have h := upperGapPayment_le hx
  change log x ≤ Log.V x - upperGapPayment x
  linarith only [h]

def splitLower (x : ℝ) : ℝ := basicLower (leftFactor x) + basicLower (rightFactor x)
def splitUpper (x : ℝ) : ℝ := basicUpper (leftFactor x) + basicUpper (rightFactor x)

theorem splitLower_le {x : ℝ} (hx : 1 ≤ x) : splitLower x ≤ log x := by
  rw [exact_log hx]
  exact add_le_add (basicLower_le (factors hx).1) (basicLower_le (factors hx).2.1)

theorem le_splitUpper {x : ℝ} (hx : 1 ≤ x) : log x ≤ splitUpper x := by
  rw [exact_log hx]
  exact add_le_add (le_basicUpper (factors hx).1) (le_basicUpper (factors hx).2.1)

end Envelope

namespace TerminalE
open Real Envelope

theorem basic_partial {x : ℝ} (hx : 1 ≤ x) :
    Envelope.basicLower x = basicPartial x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hq : q x ≠ 0 := by unfold q; positivity
  simp only [Envelope.basicLower, Recovery.lowerGapPayment, Residual.payment,
    Residual.denom, Log.lowerLog, Log.upperLog, basicPartial, h, k, a, b, c, d, e, f, g, q]
    at *
  field_simp [hx0, hx1, hq]
  ring

def residue (p : ℝ) : ℝ := (g * p + h) / q p
def mainCoeff (p : ℝ) : ℝ := k + a / p + b / p ^ 2 + c / (p + 1) + d / (p + 1) ^ 2 +
  e / (p + 1) ^ 3 + f / (p + 1) ^ 4 + residue p
def zeroOne (p : ℝ) : ℝ := -a / p - b / p ^ 2
def zeroTwo (p : ℝ) : ℝ := -b / p
def negOne (p : ℝ) : ℝ := -c / (p + 1) - d / (p + 1) ^ 2 - e / (p + 1) ^ 3 - f / (p + 1) ^ 4
def negTwo (p : ℝ) : ℝ := -d / (p + 1) - e / (p + 1) ^ 2 - f / (p + 1) ^ 3
def negThree (p : ℝ) : ℝ := -e / (p + 1) - f / (p + 1) ^ 2
def negFour (p : ℝ) : ℝ := -f / (p + 1)
def quadOne (p : ℝ) : ℝ := -residue p
def quadZero (p : ℝ) : ℝ := g - residue p * (p + 8)

def dividedPartial (p x : ℝ) : ℝ :=
  mainCoeff p / (x - p) + zeroOne p / x + zeroTwo p / x ^ 2 +
    negOne p / (x + 1) + negTwo p / (x + 1) ^ 2 + negThree p / (x + 1) ^ 3 +
    negFour p / (x + 1) ^ 4 + (quadOne p * x + quadZero p) / q x

theorem pole_division (A B C D p x : ℝ) (hp : p ≠ 0) (hx : x ≠ 0) (hxp : x - p ≠ 0) :
    (A / x + B / x ^ 2 + C / x ^ 3 + D / x ^ 4) / (x - p) =
      (A / p + B / p ^ 2 + C / p ^ 3 + D / p ^ 4) / (x - p) +
      (-A / p - B / p ^ 2 - C / p ^ 3 - D / p ^ 4) / x +
      (-B / p - C / p ^ 2 - D / p ^ 3) / x ^ 2 +
      (-C / p - D / p ^ 2) / x ^ 3 + (-D / p) / x ^ 4 := by
  field_simp
  ring

theorem quadratic_division (p x : ℝ) (hp : q p ≠ 0) (hx : q x ≠ 0) (hxp : x - p ≠ 0) :
    ((g * x + h) / q x) / (x - p) = residue p / (x - p) +
      (quadOne p * x + quadZero p) / q x := by
  unfold residue quadOne quadZero
  unfold residue
  unfold q at *
  have hp' : p * (p + 8) + 1 ≠ 0 := by convert hp using 1; ring
  have hx' : x * (x + 8) + 1 ≠ 0 := by convert hx using 1; ring
  field_simp [hp', hx']
  ring

theorem divided_partial {p x : ℝ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0)
    (hqp : q p ≠ 0) (hx : 1 ≤ x) (hxp : x - p ≠ 0) :
    Envelope.basicLower x / (x - p) = dividedPartial p x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hqx : q x ≠ 0 := by unfold q; positivity
  have hz := pole_division a b 0 0 p x hp hx0 hxp
  have hn := pole_division c d e f (p + 1) (x + 1) hp1 hx1
    (by simpa only [add_sub_add_right_eq_sub] using hxp)
  have hq := quadratic_division p x hqp hqx hxp
  rw [basic_partial hx]
  dsimp [basicPartial, dividedPartial, mainCoeff, zeroOne, zeroTwo, negOne, negTwo,
    negThree, negFour]
  simp only [add_sub_add_right_eq_sub, zero_div, add_zero, sub_zero] at hz hn
  simp only [add_div]
  linear_combination hz + hn + hq

end TerminalE

namespace Payment
open Real

def polePrimitive (a c₁ c₂ c₃ u : ℝ) : ℝ :=
  c₁ * log (u - a) - c₂ / (u - a) - c₃ / (2 * (u - a) ^ 2)

def poleKernel (a c₁ c₂ c₃ u : ℝ) : ℝ :=
  c₁ / (u - a) + c₂ / (u - a) ^ 2 + c₃ / (u - a) ^ 3

theorem polePrimitive_hasDerivAt (a c₁ c₂ c₃ u : ℝ) (h : u - a ≠ 0) :
    HasDerivAt (polePrimitive a c₁ c₂ c₃) (poleKernel a c₁ c₂ c₃ u) u := by
  have hd := (hasDerivAt_id u).sub_const a
  have hl := (Real.hasDerivAt_log h).comp u hd
  have hi := hd.inv h
  have hp := (hd.pow 2).inv (pow_ne_zero 2 h)
  have hh := ((hl.const_mul c₁).sub (hi.const_mul c₂)).sub (hp.const_mul (c₃ / 2))
  convert hh using 1 <;> first
  | (funext x
     simp only [polePrimitive, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply,
       Function.comp_apply, id_eq, div_eq_mul_inv, mul_inv_rev]
     ring)
  | (dsimp [poleKernel]; field_simp; ring)

end Payment

namespace TerminalE
open Real Payment

def quadraticPrimitive (A B x : ℝ) : ℝ :=
  (A / 2) * log (q x) + ((B - 4 * A) / (2 * radical)) *
    (log (x + 4 - radical) - log (x + 4 + radical))

theorem quadraticPrimitive_deriv (A B : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (quadraticPrimitive A B) ((A * x + B) / q x) x := by
  have hm : 0 < x + 4 - radical := by linarith only [hx, radical_lt_four]
  have hp : 0 < x + 4 + radical := by linarith only [hx, radical_pos]
  have hq : 0 < q x := by unfold q; positivity
  have he : (x + 4 - radical) * (x + 4 + radical) = q x := by
    unfold q
    nlinarith only [radical_sq]
  have hr : 1 / (x + 4 - radical) - 1 / (x + 4 + radical) = 2 * radical / q x := by
    rw [← he]
    field_simp
    ring
  have hlog1 := (hasDerivAt_log hm.ne').comp x
    (((hasDerivAt_id x).add_const 4).sub_const radical)
  have hlog2 := (hasDerivAt_log hp.ne').comp x
    (((hasDerivAt_id x).add_const 4).add_const radical)
  have hdq : HasDerivAt q (2 * x + 8) x := by
    convert (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 8)).add_const 1 using 1 <;>
      first | rfl | (dsimp; ring)
  have hlogq := (hasDerivAt_log hq.ne').comp x hdq
  have hd := (hlogq.const_mul (A / 2)).add ((hlog1.sub hlog2).const_mul ((B - 4 * A) / (2 * radical)))
  convert hd using 1 <;> try rfl
  simp only [mul_one]
  simp only [one_div] at hr
  rw [hr]
  field_simp [radical_pos.ne']
  ring

def primitive (p x : ℝ) : ℝ :=
  mainCoeff p * log (x - p) + polePrimitive 0 (zeroOne p) (zeroTwo p) 0 x +
    polePrimitive (-1) (negOne p) (negTwo p) (negThree p) x -
    negFour p / (3 * (x + 1) ^ 3) + quadraticPrimitive (quadOne p) (quadZero p) x

theorem primitive_deriv {p x : ℝ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0)
    (hqp : q p ≠ 0) (hx : 1 ≤ x) (hxp : x - p ≠ 0) :
    HasDerivAt (primitive p) (Envelope.basicLower x / (x - p)) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hm := ((hasDerivAt_log hxp).comp x ((hasDerivAt_id x).sub_const p)).const_mul (mainCoeff p)
  have hz := polePrimitive_hasDerivAt 0 (zeroOne p) (zeroTwo p) 0 x (by simpa using hx0)
  have hn := polePrimitive_hasDerivAt (-1) (negOne p) (negTwo p) (negThree p) x
    (by simpa using hx1)
  have hf := ((((hasDerivAt_id x).add_const 1).pow 3).inv (pow_ne_zero 3 hx1)).const_mul (negFour p / 3)
  have hq := quadraticPrimitive_deriv (quadOne p) (quadZero p) hx
  rw [divided_partial hp hp1 hqp hx hxp]
  convert (((hm.add hz).add hn).sub hf).add hq using 1
  · funext t
    dsimp [primitive]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · dsimp [dividedPartial, poleKernel]
    simp only [sub_zero, sub_neg_eq_add, zero_div, add_zero, mul_one]
    field_simp
    ring

end TerminalE

namespace Zero
open Real Payment TerminalE

def zeroPartial (x : ℝ) : ℝ :=
  (k + c + d + e + f + h) / x + a / x ^ 2 + b / x ^ 3 +
    (-c - d - e - f) / (x + 1) + (-d - e - f) / (x + 1) ^ 2 +
    (-e - f) / (x + 1) ^ 3 - f / (x + 1) ^ 4 + ((-h) * x + (g - 8 * h)) / q x

theorem zero_partial {x : ℝ} (hx : 1 ≤ x) :
    Envelope.basicLower x / x = zeroPartial x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hqx : q x ≠ 0 := by unfold q; positivity
  rw [TerminalE.basic_partial hx]
  unfold basicPartial zeroPartial
  field_simp
  unfold q
  ring

def zeroPrimitive (x : ℝ) : ℝ :=
  polePrimitive 0 (k + c + d + e + f + h) a b x +
    polePrimitive (-1) (-c - d - e - f) (-d - e - f) (-e - f) x +
    f / (3 * (x + 1) ^ 3) + quadraticPrimitive (-h) (g - 8 * h) x

theorem zeroPrimitive_deriv {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt zeroPrimitive (Envelope.basicLower x / x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hz := polePrimitive_hasDerivAt 0 (k + c + d + e + f + h) a b x (by simpa using hx0)
  have hn := polePrimitive_hasDerivAt (-1) (-c - d - e - f) (-d - e - f) (-e - f) x
    (by simpa using hx1)
  have hf := ((((hasDerivAt_id x).add_const 1).pow 3).inv (pow_ne_zero 3 hx1)).const_mul (f / 3)
  have hq := quadraticPrimitive_deriv (-h) (g - 8 * h) hx
  rw [zero_partial hx]
  convert (((hz.add hn).add hf).add hq) using 1
  · funext t
    dsimp [zeroPrimitive]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · dsimp [zeroPartial, poleKernel]
    simp only [sub_zero, sub_neg_eq_add, mul_one]
    field_simp
    ring

end Zero

namespace OuterFTC

def jointNum (t : ℝ) : ℝ :=
  32 / 35 - (184 / 105) * t - (1144 / 945) * t ^ 2 - (5261 / 540) * t ^ 3 +
    (176 / 63) * t ^ 4 + (1759 / 270) * t ^ 5 + (2122 / 945) * t ^ 6 +
    (299 / 1260) * t ^ 7

def jointDen (t : ℝ) : ℝ := t ^ 4 * (t + 1) * (t + 3) ^ 3

end OuterFTC

structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Cubic.eval (p : Cubic) (x : ℝ) : ℝ := p.a + p.b * x + p.c * x ^ 2 + p.d * x ^ 3
def Cubic.norm (p : Cubic) : ℝ := |p.a| + |p.b| + |p.c| + |p.d|

def Model (f : ℝ → ℝ) (p : Cubic) (e : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → |f x - p.eval x| ≤ e

theorem abs_monomial (a x : ℝ) (n : ℕ) (hx : |x| ≤ 1) : |a * x ^ n| ≤ |a| := by
  rw [abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (abs_nonneg a)).trans_eq (mul_one _)

theorem abs_poly6 (a b c d e f g x : ℝ) (hx : |x| ≤ 1) :
    |a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5 + g * x ^ 6| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  have hb : |b * x| ≤ |b| := by simpa using abs_monomial b x 1 hx
  have hc := abs_monomial c x 2 hx
  have hd := abs_monomial d x 3 hx
  have he := abs_monomial e x 4 hx
  have hf := abs_monomial f x 5 hx
  have hg := abs_monomial g x 6 hx
  calc
    _ ≤ |a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5| + |g * x ^ 6| := abs_add_le _ _
    _ ≤ (|a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4| + |f * x ^ 5|) + |g * x ^ 6| := by
      gcongr; exact abs_add_le _ _
    _ ≤ ((|a + b * x + c * x ^ 2 + d * x ^ 3| + |e * x ^ 4|) + |f * x ^ 5|) + |g * x ^ 6| := by
      gcongr; exact abs_add_le _ _
    _ ≤ (((|a + b * x + c * x ^ 2| + |d * x ^ 3|) + |e * x ^ 4|) + |f * x ^ 5|) + |g * x ^ 6| := by
      gcongr; exact abs_add_le _ _
    _ ≤ ((((|a + b * x| + |c * x ^ 2|) + |d * x ^ 3|) + |e * x ^ 4|) + |f * x ^ 5|) + |g * x ^ 6| := by
      gcongr; exact abs_add_le _ _
    _ ≤ (((((|a| + |b * x|) + |c * x ^ 2|) + |d * x ^ 3|) + |e * x ^ 4|) + |f * x ^ 5|) + |g * x ^ 6| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith only [hb, hc, hd, he, hf, hg]

theorem Cubic.abs_eval (p : Cubic) (x : ℝ) (hx : |x| ≤ 1) : |p.eval x| ≤ p.norm := by
  simpa [Cubic.eval, Cubic.norm] using abs_poly6 p.a p.b p.c p.d 0 0 0 x hx

def mulError (p q r : Cubic) : ℝ :=
  |p.a * q.a - r.a| + |p.a * q.b + p.b * q.a - r.b| +
  |p.a * q.c + p.b * q.b + p.c * q.a - r.c| +
  |p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a - r.d| +
  |p.b * q.d + p.c * q.c + p.d * q.b| + |p.c * q.d + p.d * q.c| + |p.d * q.d|

theorem mul_residual (p q r : Cubic) (x : ℝ) (hx : |x| ≤ 1) :
    |p.eval x * q.eval x - r.eval x| ≤ mulError p q r := by
  have he : p.eval x * q.eval x - r.eval x =
      (p.a * q.a - r.a) + (p.a * q.b + p.b * q.a - r.b) * x +
      (p.a * q.c + p.b * q.b + p.c * q.a - r.c) * x ^ 2 +
      (p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a - r.d) * x ^ 3 +
      (p.b * q.d + p.c * q.c + p.d * q.b) * x ^ 4 + (p.c * q.d + p.d * q.c) * x ^ 5 +
      (p.d * q.d) * x ^ 6 := by simp only [Cubic.eval]; ring
  rw [he]
  exact abs_poly6 _ _ _ _ _ _ _ x hx

theorem Model.nonneg {f : ℝ → ℝ} {p : Cubic} {e : ℝ} (h : Model f p e) : 0 ≤ e :=
  (abs_nonneg _).trans (h 0 (by norm_num))

theorem Model.exact (p : Cubic) : Model p.eval p 0 := by
  intro x _
  simp

theorem Model.widen {f : ℝ → ℝ} {p q : Cubic} {e E : ℝ}
    (h : Model f p e) (hE : e + |p.a - q.a| + |p.b - q.b| + |p.c - q.c| + |p.d - q.d| ≤ E) :
    Model f q E := by
  intro x hx
  have hpq : |p.eval x - q.eval x| ≤ |p.a - q.a| + |p.b - q.b| + |p.c - q.c| + |p.d - q.d| := by
    have hh := (Cubic.abs_eval (⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩ : Cubic) x hx)
    convert hh using 1
    · congr 1
      simp only [Cubic.eval]
      ring
    · rfl
  have hh := abs_add_le (f x - p.eval x) (p.eval x - q.eval x)
  rw [sub_add_sub_cancel] at hh
  linarith only [hh, h x hx, hpq, hE]

theorem Model.add {f g : ℝ → ℝ} {p q r : Cubic} {e d E : ℝ}
    (hf : Model f p e) (hg : Model g q d)
    (hE : e + d + |p.a + q.a - r.a| + |p.b + q.b - r.b| + |p.c + q.c - r.c| +
      |p.d + q.d - r.d| ≤ E) :
    Model (fun x => f x + g x) r E := by
  apply Model.widen (p := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩) (e := e + d) _ hE
  intro x hx
  have he : f x + g x - (Cubic.eval ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩ x) =
      (f x - p.eval x) + (g x - q.eval x) := by simp only [Cubic.eval]; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem Model.mul {f g : ℝ → ℝ} {p q r : Cubic} {e d E : ℝ}
    (hf : Model f p e) (hg : Model g q d)
    (hE : e * q.norm + d * p.norm + e * d + mulError p q r ≤ E) :
    Model (fun x => f x * g x) r E := by
  intro x hx
  have he : f x * g x - r.eval x =
      (f x - p.eval x) * q.eval x + (g x - q.eval x) * p.eval x +
      (f x - p.eval x) * (g x - q.eval x) + (p.eval x * q.eval x - r.eval x) := by ring
  rw [he]
  have h1 : |(f x - p.eval x) * q.eval x| ≤ e * q.norm := by
    rw [abs_mul]
    exact mul_le_mul (hf x hx) (q.abs_eval x hx) (abs_nonneg _) hf.nonneg
  have h2 : |(g x - q.eval x) * p.eval x| ≤ d * p.norm := by
    rw [abs_mul]
    exact mul_le_mul (hg x hx) (p.abs_eval x hx) (abs_nonneg _) hg.nonneg
  have h3 : |(f x - p.eval x) * (g x - q.eval x)| ≤ e * d := by
    rw [abs_mul]
    exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) hf.nonneg
  calc
    _ ≤ |(f x - p.eval x) * q.eval x + (g x - q.eval x) * p.eval x +
      (f x - p.eval x) * (g x - q.eval x)| + |p.eval x * q.eval x - r.eval x| := abs_add_le _ _
    _ ≤ (|(f x - p.eval x) * q.eval x + (g x - q.eval x) * p.eval x| +
      |(f x - p.eval x) * (g x - q.eval x)|) + |p.eval x * q.eval x - r.eval x| := by
      gcongr; exact abs_add_le _ _
    _ ≤ ((|(f x - p.eval x) * q.eval x| + |(g x - q.eval x) * p.eval x|) +
      |(f x - p.eval x) * (g x - q.eval x)|) + |p.eval x * q.eval x - r.eval x| := by
      gcongr; exact abs_add_le _ _
    _ ≤ E := by linarith only [h1, h2, h3, mul_residual p q r x hx, hE]

theorem Model.inv {f : ℝ → ℝ} {p q : Cubic} {e L E : ℝ}
    (hf : Model f p e) (hL : 0 < L)
    (hlower : L ≤ |p.a| - |p.b| - |p.c| - |p.d| - e)
    (hE : mulError p q ⟨1, 0, 0, 0⟩ + q.norm * e ≤ L * E) :
    Model (fun x => (f x)⁻¹) q E := by
  intro x hx
  have ht : |p.eval x - p.a| ≤ |p.b| + |p.c| + |p.d| := by
    have hh := (Cubic.abs_eval (⟨0, p.b, p.c, p.d⟩ : Cubic) x hx)
    have he : p.eval x - p.a = (Cubic.eval ⟨0, p.b, p.c, p.d⟩ x) := by
      simp only [Cubic.eval]
      ring
    rw [he]
    simpa [Cubic.norm] using hh
  have hl : L ≤ |f x| := by
    have h := abs_sub_abs_le_abs_sub p.a (p.eval x)
    have ha := abs_sub_abs_le_abs_sub (p.eval x) (f x)
    rw [abs_sub_comm p.a] at h
    rw [abs_sub_comm (p.eval x)] at ha
    linarith only [h, ha, ht, hf x hx, hlower]
  have hn : f x ≠ 0 := abs_pos.mp (hL.trans_le hl)
  have hres : |1 - f x * q.eval x| ≤ mulError p q ⟨1, 0, 0, 0⟩ + q.norm * e := by
    have he : 1 - f x * q.eval x = -(p.eval x * q.eval x - 1) - q.eval x * (f x - p.eval x) := by ring
    rw [he]
    have hh : |q.eval x * (f x - p.eval x)| ≤ q.norm * e := by
      rw [abs_mul]
      exact mul_le_mul (q.abs_eval x hx) (hf x hx) (abs_nonneg _)
        (by unfold Cubic.norm; positivity)
    have hr := mul_residual p q ⟨1, 0, 0, 0⟩ x hx
    simp only [Cubic.eval, zero_mul, add_zero] at hr
    calc
      _ ≤ |-(p.eval x * q.eval x - 1)| + |q.eval x * (f x - p.eval x)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (-(p.eval x * q.eval x - 1)) (-(q.eval x * (f x - p.eval x)))
      _ ≤ _ := by rw [abs_neg]; exact add_le_add hr hh
  have hE0 : 0 ≤ E := by
    have hnn : 0 ≤ mulError p q ⟨1, 0, 0, 0⟩ + q.norm * e := (abs_nonneg _).trans hres
    nlinarith only [hE, hnn, hL]
  have he : (f x)⁻¹ - q.eval x = (1 - f x * q.eval x) / f x := by field_simp
  rw [he, abs_div]
  apply (div_le_iff₀ (hL.trans_le hl)).mpr
  exact hres.trans (hE.trans (by nlinarith only [hl, hE0]))

theorem Model.neg {f : ℝ → ℝ} {p : Cubic} {e : ℝ} (hf : Model f p e) :
    Model (fun x => -f x) ⟨-p.a, -p.b, -p.c, -p.d⟩ e := by
  intro x hx
  have he : -f x - Cubic.eval ⟨-p.a, -p.b, -p.c, -p.d⟩ x = -(f x - p.eval x) := by
    simp only [Cubic.eval]
    ring
  rw [he, abs_neg]
  exact hf x hx

theorem Model.constant (a : ℝ) : Model (fun _ => a) ⟨a, 0, 0, 0⟩ 0 := by
  intro x _
  simp [Cubic.eval]

theorem Model.variable (m h : ℝ) : Model (fun x => m + h * x) ⟨m, h, 0, 0⟩ 0 := by
  intro x _
  simp [Cubic.eval]

theorem Model.radical : Model (fun _ => TerminalE.radical)
    ⟨7745966692415 / 2000000000000, 0, 0, 0⟩ (1 / 2000000000000) := by
  intro x _
  simp only [Cubic.eval, zero_mul, add_zero]
  apply abs_le.mpr
  constructor <;> nlinarith only [TerminalE.radical_pos, TerminalE.radical_sq]

namespace RationalModel

structure Certificate where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  error : ℚ
  deriving DecidableEq

def Certificate.norm (p : Certificate) : ℚ := |p.a| + |p.b| + |p.c| + |p.d|

def addCondition (p q r : Certificate) : Prop :=
  p.error + q.error + |p.a + q.a - r.a| + |p.b + q.b - r.b| +
    |p.c + q.c - r.c| + |p.d + q.d - r.d| ≤ r.error

def residual (p q r : Certificate) : ℚ :=
  |p.a * q.a - r.a| + |p.a * q.b + p.b * q.a - r.b| +
  |p.a * q.c + p.b * q.b + p.c * q.a - r.c| +
  |p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a - r.d| +
  |p.b * q.d + p.c * q.c + p.d * q.b| + |p.c * q.d + p.d * q.c| + |p.d * q.d|

def mulCondition (p q r : Certificate) : Prop :=
  p.error * q.norm + q.error * p.norm + p.error * q.error + residual p q r ≤ r.error

def lower (p : Certificate) : ℚ := |p.a| - |p.b| - |p.c| - |p.d| - p.error

def invCondition (p q : Certificate) : Prop :=
  0 < lower p ∧ residual p q ⟨1, 0, 0, 0, 0⟩ + q.norm * p.error ≤ lower p * q.error

instance (p q r : Certificate) : Decidable (addCondition p q r) :=
  inferInstanceAs (Decidable (_ ≤ _))
instance (p q r : Certificate) : Decidable (mulCondition p q r) :=
  inferInstanceAs (Decidable (_ ≤ _))
instance (p q : Certificate) : Decidable (invCondition p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

def neg (p : Certificate) : Certificate := ⟨-p.a, -p.b, -p.c, -p.d, p.error⟩

def addExact (p q : Certificate) : Certificate :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, p.error + q.error⟩

def scale (s : ℚ) (p : Certificate) : Certificate :=
  ⟨s * p.a, s * p.b, s * p.c, s * p.d, |s| * p.error⟩

def Certificate.cubic (p : Certificate) : Cubic := ⟨p.a, p.b, p.c, p.d⟩

def Certificate.Valid (p : Certificate) (f : ℝ → ℝ) : Prop :=
  Model f p.cubic (p.error : ℝ)

@[simp] theorem cast_norm (p : Certificate) : (p.norm : ℝ) = p.cubic.norm := by
  simp [Certificate.norm, Certificate.cubic, Cubic.norm]

@[simp] theorem cast_residual (p q r : Certificate) :
    (residual p q r : ℝ) = mulError p.cubic q.cubic r.cubic := by
  simp [residual, Certificate.cubic, mulError]

theorem Certificate.Valid.add {p q r : Certificate} {f g : ℝ → ℝ}
    (hf : p.Valid f) (hg : q.Valid g) (h : addCondition p q r) :
    r.Valid (fun x => f x + g x) := by
  apply Model.add hf hg
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  simpa [Certificate.cubic] using hh

theorem Certificate.Valid.mul {p q r : Certificate} {f g : ℝ → ℝ}
    (hf : p.Valid f) (hg : q.Valid g) (h : mulCondition p q r) :
    r.Valid (fun x => f x * g x) := by
  apply Model.mul hf hg
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  simpa using hh

theorem Certificate.Valid.inv {p q : Certificate} {f : ℝ → ℝ}
    (hf : p.Valid f) (h : invCondition p q) : q.Valid (fun x => (f x)⁻¹) := by
  apply Model.inv hf (L := (lower p : ℝ))
  · exact Rat.cast_pos.mpr h.1
  · simp [lower, Certificate.cubic]
  · have hh := (Rat.cast_le (K := ℝ)).mpr h.2
    simpa [Certificate.cubic] using hh

theorem Certificate.Valid.neg {p : Certificate} {f : ℝ → ℝ}
    (hf : p.Valid f) : (RationalModel.neg p).Valid (fun x => -f x) := by
  simpa [Certificate.Valid, Certificate.cubic, RationalModel.neg] using Model.neg hf

theorem Certificate.Valid.negTo {p q : Certificate} {f : ℝ → ℝ}
    (hf : p.Valid f) (h : q = RationalModel.neg p) : q.Valid (fun x => -f x) := by
  rw [h]
  exact hf.neg

theorem constant (a : ℚ) : (⟨a, 0, 0, 0, 0⟩ : Certificate).Valid (fun _ => (a : ℝ)) := by
  simpa [Certificate.Valid, Certificate.cubic] using Model.constant (a : ℝ)

theorem variableModel (m h : ℚ) :
    (⟨m, h, 0, 0, 0⟩ : Certificate).Valid (fun x => (m : ℝ) + (h : ℝ) * x) := by
  simpa [Certificate.Valid, Certificate.cubic] using Model.variable (m : ℝ) (h : ℝ)

theorem Certificate.Valid.addExact {p q : Certificate} {f g : ℝ → ℝ}
    (hf : p.Valid f) (hg : q.Valid g) :
    (RationalModel.addExact p q).Valid (fun x => f x + g x) := by
  apply hf.add hg
  simp [addCondition, RationalModel.addExact]

theorem Certificate.Valid.scale {p : Certificate} {f : ℝ → ℝ}
    (hf : p.Valid f) (s : ℚ) :
    (RationalModel.scale s p).Valid (fun x => (s : ℝ) * f x) := by
  apply (constant s).mul hf
  simp [mulCondition, residual, Certificate.norm, RationalModel.scale, mul_comm]

theorem radical :
    (⟨7745966692415 / 2000000000000, 0, 0, 0, 1 / 2000000000000⟩ : Certificate).Valid
      (fun _ => TerminalE.radical) := by
  simpa [Certificate.Valid, Certificate.cubic] using Model.radical

end RationalModel

namespace KernelData
open Real Set TerminalE Envelope OuterFTC

def low (x : ℝ) : ℝ :=
  (x - 1) * ((1 / 30) + x * ((-37 / 210) + x * ((169 / 42) + x * ((327 / 14) +
    x * ((2213 / 42) + x * ((11093 / 210) + x * ((1649 / 70) + x * (155 / 42)))))))) /
    (x ^ 2 * (x + 1) ^ 4 * (x ^ 2 + 8 * x + 1))

def up (x : ℝ) : ℝ :=
  (21 * x * (x - 1) * (x ^ 2 + 10 * x + 1) * (x + 1) ^ 3 +
    168 * x ^ 2 * (x - 1) * (x + 1) ^ 3 + 56 * x ^ 2 * (x - 1) ^ 3 * (x + 1) -
    3 * (x - 1) ^ 7) / (210 * x ^ 2 * (x + 1) ^ 4)

def sl (x : ℝ) : ℝ := low ((x + 1) / 2) + low (2 * x / (x + 1))
def su (x : ℝ) : ℝ := up ((x + 1) / 2) + up (2 * x / (x + 1))

def kernel (t : ℝ) : ℝ :=
  (-(2145 * t ^ 2 + 4418 * t + 2280) / (210 * (t + 1) ^ 2)) * su ((t + 2) / 3) / t +
  (64 * (10 * t ^ 4 + 18 * t ^ 3 - t ^ 2 - 6 * t + 3) / (945 * t ^ 4)) *
    sl ((t + 3) * (t + 2) / (6 * (t + 1))) / t +
  (250 * (-5 * t ^ 2 + 21 * t + 26) / (189 * (-t ^ 2 + 6 * t + 6))) *
    sl ((t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2)) / t +
  (250 * (-11 * t ^ 2 + 97 * t + 108) / (189 * radical * (-t ^ 2 + 6 * t + 6))) *
    sl ((t + 9 - 2 * radical) * (5 + radical) /
      ((t + 9 + 2 * radical) * (5 - radical))) / t +
  OuterFTC.jointNum t / OuterFTC.jointDen t

theorem low_eq {x : ℝ} (hx : 1 ≤ x) : low x = Envelope.basicLower x := by
  rw [TerminalE.basic_partial hx]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hq : x ^ 2 + 8 * x + 1 ≠ 0 := by positivity
  unfold low basicPartial TerminalE.h TerminalE.k TerminalE.a TerminalE.b TerminalE.c
    TerminalE.d TerminalE.e TerminalE.f TerminalE.g TerminalE.q
  field_simp [hx0, hx1, hq]
  ring

theorem up_eq {x : ℝ} (hx : 1 ≤ x) : up x = Envelope.basicUpper x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  unfold up Envelope.basicUpper Envelope.V Recovery.upperGapPayment
  unfold Log.V Log.upperLog Log.lowerLog
  field_simp [hx0, hx1]
  ring

theorem sl_eq {x : ℝ} (hx : 1 ≤ x) : sl x = Envelope.splitLower x := by
  unfold sl Envelope.splitLower Envelope.leftFactor Envelope.rightFactor
  rw [low_eq (by linarith : 1 ≤ (x + 1) / 2), low_eq]
  · simp only [add_comm x 1]
  · apply (le_div_iff₀ (by linarith : 0 < x + 1)).mpr
    linarith

theorem su_eq {x : ℝ} (hx : 1 ≤ x) : su x = Envelope.splitUpper x := by
  unfold su Envelope.splitUpper Envelope.leftFactor Envelope.rightFactor
  rw [up_eq (by linarith : 1 ≤ (x + 1) / 2), up_eq]
  · simp only [add_comm x 1]
  · apply (le_div_iff₀ (by linarith : 0 < x + 1)).mpr
    linarith

theorem low_continuousAt {x : ℝ} (hx : 1 ≤ x) : ContinuousAt low x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hq : x ^ 2 + 8 * x + 1 ≠ 0 := by positivity
  have hnum : ContinuousAt (fun y : ℝ =>
      (y - 1) * ((1 / 30) + y * ((-37 / 210) + y * ((169 / 42) +
        y * ((327 / 14) + y * ((2213 / 42) + y * ((11093 / 210) +
          y * ((1649 / 70) + y * (155 / 42))))))))) x := by fun_prop
  have hlinear : Continuous (fun y : ℝ => y + 1) := continuous_id.add continuous_const
  have hquadratic : Continuous (fun y : ℝ => y ^ 2 + 8 * y + 1) :=
    (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const)
  have hden : ContinuousAt (fun y : ℝ =>
      y ^ 2 * (y + 1) ^ 4 * (y ^ 2 + 8 * y + 1)) x :=
    (((continuous_id.pow 2).mul (hlinear.pow 4)).mul hquadratic).continuousAt
  have hne : x ^ 2 * (x + 1) ^ 4 * (x ^ 2 + 8 * x + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 4 hx1)) hq
  unfold low
  exact hnum.div hden hne

theorem up_continuousAt {x : ℝ} (hx : 1 ≤ x) : ContinuousAt up x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hnum : ContinuousAt (fun y : ℝ =>
      21 * y * (y - 1) * (y ^ 2 + 10 * y + 1) * (y + 1) ^ 3 +
        168 * y ^ 2 * (y - 1) * (y + 1) ^ 3 +
        56 * y ^ 2 * (y - 1) ^ 3 * (y + 1) - 3 * (y - 1) ^ 7) x := by fun_prop
  have hlinear : Continuous (fun y : ℝ => y + 1) := continuous_id.add continuous_const
  have hquad : Continuous (fun y : ℝ => 210 * y ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  have hden : ContinuousAt (fun y : ℝ => 210 * y ^ 2 * (y + 1) ^ 4) x :=
    (hquad.mul (hlinear.pow 4)).continuousAt
  have hne : 210 * x ^ 2 * (x + 1) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)) (pow_ne_zero 4 hx1)
  unfold up
  exact hnum.div hden hne

private theorem continuousAt_split_rational {f : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x)
    (hf : ∀ {y : ℝ}, 1 ≤ y → ContinuousAt f y) :
    ContinuousAt (fun y => f ((y + 1) / 2) + f (2 * y / (y + 1))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hl : 1 ≤ (x + 1) / 2 := by linarith
  have hr : 1 ≤ 2 * x / (x + 1) := (le_div_iff₀ hx1).mpr (by linarith)
  have hlinear : ContinuousAt (fun y : ℝ => y + 1) x :=
    continuousAt_id.add continuousAt_const
  have hcL := hlinear.div_const (2 : ℝ)
  have hnum : ContinuousAt (fun y : ℝ => 2 * y) x :=
    continuousAt_const.mul continuousAt_id
  have hcR := hnum.div hlinear hx1.ne'
  have hfL := ContinuousAt.comp_of_eq (hf hl) hcL rfl
  have hfR := ContinuousAt.comp_of_eq (hf hr) hcR rfl
  exact hfL.add hfR

theorem sl_continuousAt {x : ℝ} (hx : 1 ≤ x) : ContinuousAt sl x := by
  exact continuousAt_split_rational (f := low) hx low_continuousAt

theorem su_continuousAt {x : ℝ} (hx : 1 ≤ x) : ContinuousAt su x := by
  exact continuousAt_split_rational (f := up) hx up_continuousAt

private theorem kernelQuadratic_continuous :
    Continuous (fun x : ℝ => -x ^ 2 + 6 * x + 6) := by
  exact ((continuous_id.pow 2).neg.add (continuous_const.mul continuous_id)).add
    continuous_const

private theorem kernelCoeff0Num_continuous :
    Continuous (fun x : ℝ => -(2145 * x ^ 2 + 4418 * x + 2280)) := by
  exact (((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const).neg

private theorem kernelCoeff0Den_continuous :
    Continuous (fun x : ℝ => 210 * (x + 1) ^ 2) := by
  exact continuous_const.mul ((continuous_id.add continuous_const).pow 2)

private theorem kernelCoeff0_continuousAt {t : ℝ} (ht1 : t + 1 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      -(2145 * x ^ 2 + 4418 * x + 2280) / (210 * (x + 1) ^ 2)) t := by
  exact kernelCoeff0Num_continuous.continuousAt.div kernelCoeff0Den_continuous.continuousAt
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))

private theorem kernelCoeff1Inner_continuous :
    Continuous (fun x : ℝ => 10 * x ^ 4 + 18 * x ^ 3 - x ^ 2 - 6 * x + 3) := by
  exact (((((continuous_const.mul (continuous_id.pow 4)).add
    (continuous_const.mul (continuous_id.pow 3))).sub
    (continuous_id.pow 2)).sub
    (continuous_const.mul continuous_id)).add continuous_const)

private theorem kernelCoeff1Num_continuous :
    Continuous (fun x : ℝ => 64 * (10 * x ^ 4 + 18 * x ^ 3 - x ^ 2 - 6 * x + 3)) := by
  exact continuous_const.mul kernelCoeff1Inner_continuous

private theorem kernelCoeff1Den_continuous :
    Continuous (fun x : ℝ => 945 * x ^ 4) := by
  exact continuous_const.mul (continuous_id.pow 4)

private theorem kernelCoeff1_continuousAt {t : ℝ} (ht0 : t ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      64 * (10 * x ^ 4 + 18 * x ^ 3 - x ^ 2 - 6 * x + 3) / (945 * x ^ 4)) t := by
  exact kernelCoeff1Num_continuous.continuousAt.div kernelCoeff1Den_continuous.continuousAt
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 ht0))

private theorem kernelCoeff2Num_continuous :
    Continuous (fun x : ℝ => 250 * (-5 * x ^ 2 + 21 * x + 26)) := by
  exact continuous_const.mul
    (((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const)

private theorem kernelCoeff2Den_continuous :
    Continuous (fun x : ℝ => 189 * (-x ^ 2 + 6 * x + 6)) := by
  exact continuous_const.mul kernelQuadratic_continuous

private theorem kernelCoeff2_continuousAt {t : ℝ}
    (hquad : -t ^ 2 + 6 * t + 6 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      250 * (-5 * x ^ 2 + 21 * x + 26) / (189 * (-x ^ 2 + 6 * x + 6))) t := by
  exact kernelCoeff2Num_continuous.continuousAt.div kernelCoeff2Den_continuous.continuousAt
    (mul_ne_zero (by norm_num) hquad)

private theorem kernelCoeff3Num_continuous :
    Continuous (fun x : ℝ => 250 * (-11 * x ^ 2 + 97 * x + 108)) := by
  exact continuous_const.mul
    (((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const)

private theorem kernelCoeff3Den_continuous :
    Continuous (fun x : ℝ => 189 * radical * (-x ^ 2 + 6 * x + 6)) := by
  exact continuous_const.mul kernelQuadratic_continuous

private theorem kernelCoeff3_continuousAt {t : ℝ} (hrad : radical ≠ 0)
    (hquad : -t ^ 2 + 6 * t + 6 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      250 * (-11 * x ^ 2 + 97 * x + 108) /
        (189 * radical * (-x ^ 2 + 6 * x + 6))) t := by
  exact kernelCoeff3Num_continuous.continuousAt.div kernelCoeff3Den_continuous.continuousAt
    (mul_ne_zero (mul_ne_zero (by norm_num) hrad) hquad)

private theorem kernelQuadratic_ne_zero {t : ℝ} (ht : t ∈ Icc 1 3) :
    -t ^ 2 + 6 * t + 6 ≠ 0 := by
  have h : 0 < -t ^ 2 + 6 * t + 6 := by nlinarith [ht.1, ht.2]
  exact h.ne'

private theorem kernelArg0_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ (t + 2) / 3 := by
  linarith

private theorem kernelArg1_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ (t + 3) * (t + 2) / (6 * (t + 1)) := by
  have hplus : 0 < t + 1 := by linarith
  have hden : 0 < 6 * (t + 1) := mul_pos (by norm_num) hplus
  apply (one_le_div hden).mpr
  have hsub : (t + 3) * (t + 2) - 6 * (t + 1) = t * (t - 1) := by ring
  have hnonneg : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
  have hdiff : 0 ≤ (t + 3) * (t + 2) - 6 * (t + 1) := by
    rw [hsub]
    exact hnonneg
  exact sub_nonneg.mp hdiff

private theorem kernelArg2_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2) := by
  have hplus : 0 < t + 1 := by linarith
  have hden : 0 < 90 * (t + 1) ^ 2 := mul_pos (by norm_num) (pow_pos hplus 2)
  apply (one_le_div hden).mpr
  have he : (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 - 90 * (t + 1) ^ 2 =
      (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 + 60 * (t - 1) := by ring
  have h : 0 ≤ t - 1 := by linarith
  have hn : 0 ≤ (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 +
      60 * (t - 1) := by positivity
  have hdiff : 0 ≤ (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 -
      90 * (t + 1) ^ 2 := by
    rw [he]
    exact hn
  exact sub_nonneg.mp hdiff

private theorem kernelRadicalSum_ne_zero {t : ℝ} (ht : 1 ≤ t) :
    t + 9 + 2 * radical ≠ 0 := by
  have h : 0 < t + 9 + 2 * radical := by linarith [radical_pos]
  exact h.ne'

private theorem kernelArg3_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ (t + 9 - 2 * radical) * (5 + radical) /
      ((t + 9 + 2 * radical) * (5 - radical)) := by
  have hp : 0 < t + 9 + 2 * radical := by linarith [radical_pos]
  have hm : 0 < 5 - radical := by linarith [radical_lt_four]
  apply (one_le_div (mul_pos hp hm)).mpr
  have hsub : (t + 9 - 2 * radical) * (5 + radical) -
      (t + 9 + 2 * radical) * (5 - radical) = 2 * radical * (t - 1) := by ring
  have hnonneg : 0 ≤ 2 * radical * (t - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) radical_pos.le) (by linarith)
  have hdiff : 0 ≤ (t + 9 - 2 * radical) * (5 + radical) -
      (t + 9 + 2 * radical) * (5 - radical) := by
    rw [hsub]
    exact hnonneg
  exact sub_nonneg.mp hdiff

private theorem kernelArg0_continuousAt (t : ℝ) :
    ContinuousAt (fun x : ℝ => (x + 2) / 3) t := by
  have hnum : Continuous (fun x : ℝ => x + 2) := continuous_id.add continuous_const
  exact (hnum.div_const (3 : ℝ)).continuousAt

private theorem kernelArg1Num_continuous :
    Continuous (fun x : ℝ => (x + 3) * (x + 2)) := by
  exact (continuous_id.add continuous_const).mul (continuous_id.add continuous_const)

private theorem kernelArg1Den_continuous :
    Continuous (fun x : ℝ => 6 * (x + 1)) := by
  exact continuous_const.mul (continuous_id.add continuous_const)

private theorem kernelArg1_continuousAt {t : ℝ} (ht1 : t + 1 ≠ 0) :
    ContinuousAt (fun x : ℝ => (x + 3) * (x + 2) / (6 * (x + 1))) t := by
  exact kernelArg1Num_continuous.continuousAt.div kernelArg1Den_continuous.continuousAt
    (mul_ne_zero (by norm_num) ht1)

private theorem kernelArg2Num_continuous :
    Continuous (fun x : ℝ => (x ^ 2 + 18 * x + 21) * (x + 2) ^ 2) := by
  exact (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add
    continuous_const).mul ((continuous_id.add continuous_const).pow 2)

private theorem kernelArg2Den_continuous :
    Continuous (fun x : ℝ => 90 * (x + 1) ^ 2) := by
  exact continuous_const.mul ((continuous_id.add continuous_const).pow 2)

private theorem kernelArg2_continuousAt {t : ℝ} (ht1 : t + 1 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      (x ^ 2 + 18 * x + 21) * (x + 2) ^ 2 / (90 * (x + 1) ^ 2)) t := by
  exact kernelArg2Num_continuous.continuousAt.div kernelArg2Den_continuous.continuousAt
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))

private theorem kernelArg3Num_continuous :
    Continuous (fun x : ℝ => (x + 9 - 2 * radical) * (5 + radical)) := by
  exact ((continuous_id.add continuous_const).sub continuous_const).mul continuous_const

private theorem kernelArg3Den_continuous :
    Continuous (fun x : ℝ => (x + 9 + 2 * radical) * (5 - radical)) := by
  exact ((continuous_id.add continuous_const).add continuous_const).mul continuous_const

private theorem kernelArg3_continuousAt {t : ℝ} (h9 : t + 9 + 2 * radical ≠ 0)
    (h5 : 5 - radical ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      (x + 9 - 2 * radical) * (5 + radical) /
        ((x + 9 + 2 * radical) * (5 - radical))) t := by
  exact kernelArg3Num_continuous.continuousAt.div kernelArg3Den_continuous.continuousAt
    (mul_ne_zero h9 h5)

private theorem kernelJointNum_continuous :
    Continuous (fun x : ℝ => OuterFTC.jointNum x) := by
  unfold OuterFTC.jointNum
  have h0 : Continuous (fun x : ℝ => 32 / 35 - (184 / 105) * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h1 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2) :=
    h0.sub (continuous_const.mul (continuous_id.pow 2))
  have h2 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2 -
        (5261 / 540) * x ^ 3) :=
    h1.sub (continuous_const.mul (continuous_id.pow 3))
  have h3 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2 -
        (5261 / 540) * x ^ 3 + (176 / 63) * x ^ 4) :=
    h2.add (continuous_const.mul (continuous_id.pow 4))
  have h4 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2 -
        (5261 / 540) * x ^ 3 + (176 / 63) * x ^ 4 +
        (1759 / 270) * x ^ 5) :=
    h3.add (continuous_const.mul (continuous_id.pow 5))
  have h5 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2 -
        (5261 / 540) * x ^ 3 + (176 / 63) * x ^ 4 +
        (1759 / 270) * x ^ 5 + (2122 / 945) * x ^ 6) :=
    h4.add (continuous_const.mul (continuous_id.pow 6))
  have h6 : Continuous (fun x : ℝ =>
      32 / 35 - (184 / 105) * x - (1144 / 945) * x ^ 2 -
        (5261 / 540) * x ^ 3 + (176 / 63) * x ^ 4 +
        (1759 / 270) * x ^ 5 + (2122 / 945) * x ^ 6 +
        (299 / 1260) * x ^ 7) :=
    h5.add (continuous_const.mul (continuous_id.pow 7))
  exact h6

private theorem kernelJointDen_continuous :
    Continuous (fun x : ℝ => OuterFTC.jointDen x) := by
  unfold OuterFTC.jointDen
  exact ((continuous_id.pow 4).mul (continuous_id.add continuous_const)).mul
    ((continuous_id.add continuous_const).pow 3)

private theorem kernelJoint_continuousAt {t : ℝ} (ht : t ∈ Icc 1 3) :
    ContinuousAt (fun x : ℝ => OuterFTC.jointNum x / OuterFTC.jointDen x) t := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
  have ht3 : t + 3 ≠ 0 := by linarith [ht.1]
  exact kernelJointNum_continuous.continuousAt.div kernelJointDen_continuous.continuousAt
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ht0) ht1) (pow_ne_zero 3 ht3))

private theorem kernelTerm0_continuousAt {t : ℝ} (ht : 1 ≤ t) :
    ContinuousAt (fun x : ℝ =>
      (-(2145 * x ^ 2 + 4418 * x + 2280) / (210 * (x + 1) ^ 2)) *
        su ((x + 2) / 3) / x) t := by
  have ht0 : t ≠ 0 := by linarith
  have hplus : 0 < t + 1 := by linarith
  have hx0 := kernelArg0_ge_one ht
  have hcomp := ContinuousAt.comp_of_eq (su_continuousAt hx0)
    (kernelArg0_continuousAt t) rfl
  have hterm := ((kernelCoeff0_continuousAt hplus.ne').mul hcomp).div continuousAt_id ht0
  convert hterm using 1 <;> rfl

private theorem kernelTerm1_continuousAt {t : ℝ} (ht : 1 ≤ t) :
    ContinuousAt (fun x : ℝ =>
      (64 * (10 * x ^ 4 + 18 * x ^ 3 - x ^ 2 - 6 * x + 3) / (945 * x ^ 4)) *
        sl ((x + 3) * (x + 2) / (6 * (x + 1))) / x) t := by
  have ht0 : t ≠ 0 := by linarith
  have hplus : 0 < t + 1 := by linarith
  have hx1 := kernelArg1_ge_one ht
  have hcomp := ContinuousAt.comp_of_eq (sl_continuousAt hx1)
    (kernelArg1_continuousAt hplus.ne') rfl
  have hterm := ((kernelCoeff1_continuousAt ht0).mul hcomp).div continuousAt_id ht0
  convert hterm using 1 <;> rfl

private theorem kernelTerm2_continuousAt {t : ℝ} (ht : 1 ≤ t)
    (hquad : -t ^ 2 + 6 * t + 6 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      (250 * (-5 * x ^ 2 + 21 * x + 26) / (189 * (-x ^ 2 + 6 * x + 6))) *
        sl ((x ^ 2 + 18 * x + 21) * (x + 2) ^ 2 / (90 * (x + 1) ^ 2)) / x) t := by
  have ht0 : t ≠ 0 := by linarith
  have hplus : 0 < t + 1 := by linarith
  have hx2 := kernelArg2_ge_one ht
  have hcomp := ContinuousAt.comp_of_eq (sl_continuousAt hx2)
    (kernelArg2_continuousAt hplus.ne') rfl
  have hterm := ((kernelCoeff2_continuousAt hquad).mul hcomp).div continuousAt_id ht0
  convert hterm using 1 <;> rfl

private theorem kernelTerm3_continuousAt {t : ℝ} (ht : 1 ≤ t)
    (hquad : -t ^ 2 + 6 * t + 6 ≠ 0) :
    ContinuousAt (fun x : ℝ =>
      (250 * (-11 * x ^ 2 + 97 * x + 108) /
        (189 * radical * (-x ^ 2 + 6 * x + 6))) *
        sl ((x + 9 - 2 * radical) * (5 + radical) /
          ((x + 9 + 2 * radical) * (5 - radical))) / x) t := by
  have ht0 : t ≠ 0 := by linarith
  have hrad : radical ≠ 0 := radical_pos.ne'
  have h5 : 5 - radical ≠ 0 := by linarith [radical_lt_four]
  have h9 := kernelRadicalSum_ne_zero ht
  have hx3 := kernelArg3_ge_one ht
  have hcomp := ContinuousAt.comp_of_eq (sl_continuousAt hx3)
    (kernelArg3_continuousAt h9 h5) rfl
  have hterm := ((kernelCoeff3_continuousAt hrad hquad).mul hcomp).div
    continuousAt_id ht0
  convert hterm using 1 <;> rfl

theorem kernel_continuousAt {t : ℝ} (ht : t ∈ Icc 1 3) : ContinuousAt kernel t := by
  have hquad := kernelQuadratic_ne_zero ht
  have hterm0 := kernelTerm0_continuousAt ht.1
  have hterm1 := kernelTerm1_continuousAt ht.1
  have hterm2 := kernelTerm2_continuousAt ht.1 hquad
  have hterm3 := kernelTerm3_continuousAt ht.1 hquad
  have hjoint := kernelJoint_continuousAt ht
  unfold kernel
  convert ((((hterm0.add hterm1).add hterm2).add hterm3).add hjoint) using 1 <;> rfl

end KernelData

namespace Compact
open Real Set TerminalE Envelope KernelData OuterFTC

def lowZ (z : ℝ) : ℝ :=
  2 * z * (525 + z * (1050 + z * (385 + z * (-280 + z * (-140 + z ^ 2 * (12 - 2 * z)))))) /
    (105 * (1 + z) ^ 2 * (5 - 3 * z ^ 2))

def upZ (z : ℝ) : ℝ :=
  2 * z * (105 + z * (105 + z * (-70 + z * (-70 + z * (-14 + z * (-14 - 6 * z)))))) /
    (105 * (1 - z) * (1 + z) ^ 2)

theorem lowZ_eq {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    lowZ z = low ((1 + z) / (1 - z)) := by
  have hm : 1 - z ≠ 0 := by linarith
  have hp : 1 + z ≠ 0 := by linarith
  have hq : 5 - 3 * z ^ 2 ≠ 0 := by
    nlinarith [mul_pos (by linarith : 0 < 1 - z) (by linarith : 0 < 1 + z)]
  have hq' : 10 - z ^ 2 * 6 ≠ 0 := by
    nlinarith [mul_pos (by linarith : 0 < 1 - z) (by linarith : 0 < 1 + z)]
  have hq'' : 5 - z ^ 2 * 3 ≠ 0 := by
    nlinarith [mul_pos (by linarith : 0 < 1 - z) (by linarith : 0 < 1 + z)]
  unfold lowZ low
  field_simp
  ring_nf

theorem upZ_eq {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    upZ z = KernelData.up ((1 + z) / (1 - z)) := by
  have hm : 1 - z ≠ 0 := by linarith
  have hp : 1 + z ≠ 0 := by linarith
  unfold upZ KernelData.up
  field_simp
  ring

def slCompact (x : ℝ) : ℝ :=
  lowZ ((x - 1) / (x + 3)) + lowZ ((x - 1) / (3 * x + 1))

def suCompact (x : ℝ) : ℝ :=
  upZ ((x - 1) / (x + 3)) + upZ ((x - 1) / (3 * x + 1))

theorem lowZ_ratio {x : ℝ} (hx : 1 ≤ x) : lowZ ((x - 1) / (x + 1)) = low x := by
  have hp : 0 < x + 1 := by linarith
  have hz : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hp.le
  have hz' : (x - 1) / (x + 1) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by field_simp; ring
  simpa only [he] using lowZ_eq hz hz'

theorem upZ_ratio {x : ℝ} (hx : 1 ≤ x) : upZ ((x - 1) / (x + 1)) = up x := by
  have hp : 0 < x + 1 := by linarith
  have hz : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hp.le
  have hz' : (x - 1) / (x + 1) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by field_simp; ring
  simpa only [he] using upZ_eq hz hz'

theorem split_coordinate_left (x : ℝ) :
    (((x + 1) / 2 - 1) / (((x + 1) / 2) + 1) = (x - 1) / (x + 3)) := by
  field_simp
  ring

theorem split_coordinate_right {x : ℝ} (hx : 1 ≤ x) :
    (2 * x / (x + 1) - 1) / (2 * x / (x + 1) + 1) = (x - 1) / (3 * x + 1) := by
  have hp : x + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem slCompact_eq {x : ℝ} (hx : 1 ≤ x) : slCompact x = sl x := by
  have hl : 1 ≤ (x + 1) / 2 := by linarith
  have hr : 1 ≤ 2 * x / (x + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simpa only [slCompact, sl, suCompact, su, split_coordinate_left, split_coordinate_right hx]
    using congrArg₂ (fun a b : ℝ => a + b) (lowZ_ratio hl) (lowZ_ratio hr)

theorem suCompact_eq {x : ℝ} (hx : 1 ≤ x) : suCompact x = su x := by
  have hl : 1 ≤ (x + 1) / 2 := by linarith
  have hr : 1 ≤ 2 * x / (x + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simpa only [slCompact, sl, suCompact, su, split_coordinate_left, split_coordinate_right hx]
    using congrArg₂ (fun a b : ℝ => a + b) (upZ_ratio hl) (upZ_ratio hr)

def compactKernel (t : ℝ) : ℝ :=
  (-(2145 * t ^ 2 + 4418 * t + 2280) / (210 * (t + 1) ^ 2)) * suCompact ((t + 2) / 3) / t +
  (64 * (10 * t ^ 4 + 18 * t ^ 3 - t ^ 2 - 6 * t + 3) / (945 * t ^ 4)) *
    slCompact ((t + 3) * (t + 2) / (6 * (t + 1))) / t +
  (250 * (-5 * t ^ 2 + 21 * t + 26) / (189 * (-t ^ 2 + 6 * t + 6))) *
    slCompact ((t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2)) / t +
  (250 * (-11 * t ^ 2 + 97 * t + 108) / (189 * radical * (-t ^ 2 + 6 * t + 6))) *
    slCompact ((t + 9 - 2 * radical) * (5 + radical) /
      ((t + 9 + 2 * radical) * (5 - radical))) / t +
  OuterFTC.jointNum t / OuterFTC.jointDen t

theorem compactKernel_eq_kernel {t : ℝ} (ht : t ∈ Icc 1 3) :
    compactKernel t = kernel t := by
  have h0 : 1 ≤ (t + 2) / 3 := by linarith [ht.1]
  have h1 : 1 ≤ (t + 3) * (t + 2) / (6 * (t + 1)) := by
    have hden : 0 < 6 * (t + 1) := mul_pos (by norm_num) (by linarith [ht.1])
    apply (one_le_div hden).mpr
    have h : 0 ≤ (t - 1) * (t + 2) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
    nlinarith only [h]
  have h2 : 1 ≤ (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 / (90 * (t + 1) ^ 2) := by
    have htp : 0 < t + 1 := by linarith [ht.1]
    have hden : 0 < 90 * (t + 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos htp)
    apply (one_le_div hden).mpr
    have he : (t ^ 2 + 18 * t + 21) * (t + 2) ^ 2 - 90 * (t + 1) ^ 2 =
        (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 + 60 * (t - 1) := by ring
    have h : 0 ≤ t - 1 := by linarith [ht.1]
    have hn : 0 ≤ (t - 1) ^ 4 + 26 * (t - 1) ^ 3 + 79 * (t - 1) ^ 2 +
        60 * (t - 1) := by positivity
    linarith only [he, hn]
  have h3 : 1 ≤ (t + 9 - 2 * radical) * (5 + radical) /
      ((t + 9 + 2 * radical) * (5 - radical)) := by
    have h5 : 0 < 5 - radical := by linarith [radical_lt_four]
    have hp : 0 < t + 9 + 2 * radical := by linarith [radical_pos]
    apply (one_le_div (mul_pos hp h5)).mpr
    have h : 0 ≤ radical * (t - 1) := mul_nonneg radical_pos.le (by linarith [ht.1])
    nlinarith only [h]
  have hs0 := suCompact_eq h0
  have hs1 := slCompact_eq h1
  have hsq := slCompact_eq h2
  have hsr := slCompact_eq h3
  unfold compactKernel kernel
  rw [hs0, hs1, hsq, hsr]

end Compact

end WuHf4Actual

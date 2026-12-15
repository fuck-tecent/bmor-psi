import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Support
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual.D0Lower
open Real Set MeasureTheory NodeExtension
open scoped Interval

def ratio (t : ℝ) : ℝ := (t - 1) / (t + 1)

def lowerLog6 (t : ℝ) : ℝ :=
  2 * (ratio t + ratio t ^ 3 / 3 + ratio t ^ 5 / 5 + ratio t ^ 7 / 7 +
    ratio t ^ 9 / 9 + ratio t ^ 11 / 11)

def lowerLog7 (t : ℝ) : ℝ := lowerLog6 t + 2 * ratio t ^ 13 / 13

def upperLog6 (t : ℝ) : ℝ :=
  lowerLog6 t + 2 * ratio t ^ 13 / (13 * (1 - ratio t ^ 2))

/-! ### Gap derivatives

The derivative of `lowerLog7` and `upperLog6` is assembled from the derivative of
`ratio` alone.  The six summands of `lowerLog6` are grouped exactly as in the
definition of `lowerLog6`, so that the function part of the `HasDerivAt`
statement is the statement's own function (the intermediate statements below
carry `lowerLog6`, `lowerLog7` and `upperLog6` explicitly), so `convert` only
leaves the derivative *value* to be compared; that value is discharged with
rational arithmetic.  The `first | rfl | ...` alternative keeps the proof
independent of the order in which `convert` reports function and value goals. -/

theorem lower_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => log t - lowerLog7 t)
      ((t - 1) ^ 14 / (t * (t + 1) ^ 14)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have hminus : HasDerivAt (fun x : ℝ => x - 1) (1 : ℝ) t := (hasDerivAt_id t).sub_const 1
  have hplus : HasDerivAt (fun x : ℝ => x + 1) (1 : ℝ) t := (hasDerivAt_id t).add_const 1
  have hq : HasDerivAt ratio (2 / (t + 1) ^ 2) t := by
    convert hminus.div hplus ht1 using 1
    · funext x; rfl
    · field_simp [ht1]; ring
  have h3 := (hq.pow 3).div_const 3
  have h5 := (hq.pow 5).div_const 5
  have h7 := (hq.pow 7).div_const 7
  have h9 := (hq.pow 9).div_const 9
  have h11 := (hq.pow 11).div_const 11
  have hs : HasDerivAt (fun x : ℝ => ratio x + ratio x ^ 3 / 3 + ratio x ^ 5 / 5 +
      ratio x ^ 7 / 7 + ratio x ^ 9 / 9 + ratio x ^ 11 / 11) _ t :=
    ((((hq.add h3).add h5).add h7).add h9).add h11
  have h6 : HasDerivAt lowerLog6 _ t := hs.const_mul 2
  have h13 : HasDerivAt (fun x : ℝ => 2 * ratio x ^ 13 / 13) _ t :=
    (hq.pow 13).const_mul 2 |>.div_const 13
  have hlow : HasDerivAt lowerLog7 _ t := h6.add h13
  have h : HasDerivAt (fun t => log t - lowerLog7 t) _ t := (hasDerivAt_log ht0).sub hlow
  convert h using 1 <;> first | rfl | (dsimp [ratio]; field_simp [ht0, ht1]; ring)

theorem upper_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => upperLog6 t - log t)
      ((t - 1) ^ 14 / (26 * t ^ 2 * (t + 1) ^ 12)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have hminus : HasDerivAt (fun x : ℝ => x - 1) (1 : ℝ) t := (hasDerivAt_id t).sub_const 1
  have hplus : HasDerivAt (fun x : ℝ => x + 1) (1 : ℝ) t := (hasDerivAt_id t).add_const 1
  have hq : HasDerivAt ratio (2 / (t + 1) ^ 2) t := by
    convert hminus.div hplus ht1 using 1
    · funext x; rfl
    · field_simp [ht1]; ring
  have hone : 1 - ratio t ^ 2 = 4 * t / (t + 1) ^ 2 := by
    dsimp [ratio]
    field_simp [ht1]
    ring
  have hz : 0 ≤ ratio t := div_nonneg (by linarith) (by linarith)
  have hz' : ratio t < 1 := by
    unfold ratio
    exact (div_lt_iff₀ (by linarith : 0 < t + 1)).mpr (by linarith)
  have hden : 13 * (1 - ratio t ^ 2) ≠ 0 := by
    have hsq : ratio t ^ 2 < 1 := by nlinarith
    exact mul_ne_zero (by norm_num) (by linarith)
  have h3 := (hq.pow 3).div_const 3
  have h5 := (hq.pow 5).div_const 5
  have h7 := (hq.pow 7).div_const 7
  have h9 := (hq.pow 9).div_const 9
  have h11 := (hq.pow 11).div_const 11
  have hs : HasDerivAt (fun x : ℝ => ratio x + ratio x ^ 3 / 3 + ratio x ^ 5 / 5 +
      ratio x ^ 7 / 7 + ratio x ^ 9 / 9 + ratio x ^ 11 / 11) _ t :=
    ((((hq.add h3).add h5).add h7).add h9).add h11
  have hlow : HasDerivAt lowerLog6 _ t := hs.const_mul 2
  have hrem : HasDerivAt (fun x : ℝ => 2 * ratio x ^ 13 / (13 * (1 - ratio x ^ 2))) _ t :=
    ((hq.pow 13).const_mul 2).div
      (((hasDerivAt_const t (1 : ℝ)).sub (hq.pow 2)).const_mul 13) hden
  have hup : HasDerivAt upperLog6 _ t := hlow.add hrem
  have h : HasDerivAt (fun t => upperLog6 t - log t) _ t := hup.sub (hasDerivAt_log ht0)
  convert h using 1 <;>
    first | rfl | (rw [hone]; dsimp [ratio]; field_simp [ht0, ht1]; ring)

theorem lowerLog7_le {t : ℝ} (ht : 1 ≤ t) : lowerLog7 t ≤ log t := by
  have h := Log.anchored_nonnegative (fun x hx => lower_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) ht
  norm_num [lowerLog7, lowerLog6, ratio] at h
  exact h

theorem lowerLog6_le {t : ℝ} (ht : 1 ≤ t) : lowerLog6 t ≤ log t := by
  have hz : 0 ≤ ratio t := div_nonneg (by linarith) (by linarith)
  have hle : lowerLog6 t ≤ lowerLog7 t := by
    unfold lowerLog7
    have hterm : 0 ≤ 2 * ratio t ^ 13 / 13 :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz 13)) (by norm_num)
    linarith only [hterm]
  exact hle.trans (lowerLog7_le ht)

theorem log_le_upperLog6 {t : ℝ} (ht : 1 ≤ t) : log t ≤ upperLog6 t := by
  have h := Log.anchored_nonnegative (fun x hx => upper_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _)
      (by positivity)) ht
  norm_num [upperLog6, lowerLog6, ratio] at h
  exact h

def lowerDensity (v : ℝ) : ℝ := lowerLog6 (4 / (v - 1)) / v

def lowerMassRational (v : ℝ) : ℝ :=
  497820032 / (2525985 * (v + 3)) +
  1057225216 / (841995 * (v + 3) ^ 2) -
  6986579968 / (841995 * (v + 3) ^ 3) +
  7833387008 / (93555 * (v + 3) ^ 4) -
  17931173888 / (31185 * (v + 3) ^ 5) +
  19555942400 / (6237 * (v + 3) ^ 6) -
  8589934592 / (693 * (v + 3) ^ 7) +
  1140850688 / (33 * (v + 3) ^ 8) -
  53687091200 / (891 * (v + 3) ^ 9) +
  8589934592 / (165 * (v + 3) ^ 10)

def lowerMassPrimitive (v : ℝ) : ℝ :=
  (142369720 / 1515591) * log v -
  (740314592 / 7577955) * log (v + 3) + lowerMassRational v

/-! ### Rational part of the primitive

`ratio (4 / (v - 1))` is rewritten as `(5 - v) / (v + 3)`; this is the key
denominator rewrite used by the derivative proof below. -/

private lemma ratio_at (v : ℝ) (hv1 : v - 1 ≠ 0) (hv3 : v + 3 ≠ 0) :
    ratio (4 / (v - 1)) = (5 - v) / (v + 3) := by
  have hsub : 4 / (v - 1) - 1 = (5 - v) / (v - 1) := by
    field_simp [hv1]
    ring
  have hadd : 4 / (v - 1) + 1 = (v + 3) / (v - 1) := by
    field_simp [hv1]
    ring
  unfold ratio
  rw [hsub, hadd]
  field_simp [hv1, hv3]

/-! ### Derivative of a rational summand

`const_div_pow_deriv` is stated for a term `num / (den * (x + 3) ^ k)`, i.e. with
exactly the shape of the summands of `lowerMassRational`; the derivative is given
in the shape `-num * k / den / (v + 3) ^ (k + 1)`, which matches the common
denominator `(v + 3) ^ 11` used later.

Every intermediate `HasDerivAt` statement below pins down its function
explicitly, so `convert` never has to compare two different functions: the
function part is discharged by `rfl` and only the derivative *value* is left as
a goal.  That value goal is closed with two precalculated power identities,
`(den * (v + 3) ^ k) ^ 2 = den ^ 2 * (v + 3) ^ (k * 2)` and
`(v + 3) ^ (k + 1) * (v + 3) ^ (k - 1) = (v + 3) ^ (k * 2)`, so that after
clearing denominators the rational identity is a plain polynomial one. -/

private theorem const_div_pow_deriv (num den : ℝ) (k : ℕ) {v : ℝ}
    (hk : 1 ≤ k) (hv3pos : 0 < v + 3) (hdenpos : 0 < den) :
    HasDerivAt (fun x : ℝ => num / (den * (x + 3) ^ k))
      (-(num * (k : ℝ) / den) / (v + 3) ^ (k + 1)) v := by
  have hv3 : v + 3 ≠ 0 := ne_of_gt hv3pos
  have hden : den ≠ 0 := ne_of_gt hdenpos
  have hp0 : (v + 3) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hv3
  have hp1 : (v + 3) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hv3
  have hden2 : den ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hplus3 : HasDerivAt (fun x : ℝ => x + 3) (1 : ℝ) v := (hasDerivAt_id v).add_const 3
  have hpow : HasDerivAt (fun x : ℝ => (x + 3) ^ k) ((k : ℝ) * (v + 3) ^ (k - 1)) v := by
    convert hplus3.pow k using 1 <;> first | rfl | ring
  have hmul : HasDerivAt (fun x : ℝ => den * (x + 3) ^ k)
      (den * ((k : ℝ) * (v + 3) ^ (k - 1))) v := by
    convert hpow.const_mul den using 1 <;> first | rfl | ring
  have hden' : den * (v + 3) ^ k ≠ 0 := mul_ne_zero hden (pow_ne_zero k hv3)
  have hh : HasDerivAt (fun x : ℝ => num / (den * (x + 3) ^ k))
      ((0 * (den * (v + 3) ^ k) - num * (den * ((k : ℝ) * (v + 3) ^ (k - 1))))
        / (den * (v + 3) ^ k) ^ 2) v :=
    (hasDerivAt_const v num).div hmul hden'
  have hsq2 : (den * (v + 3) ^ k) ^ 2 = den ^ 2 * (v + 3) ^ (k * 2) := by
    rw [mul_pow, pow_mul (v + 3) k 2]
  have hrel : (v + 3) ^ (k + 1) * (v + 3) ^ (k - 1) = (v + 3) ^ (k * 2) := by
    have hsum : (k + 1) + (k - 1) = k * 2 := by omega
    rw [← pow_add, hsum]
  have hvalue :
      (0 * (den * (v + 3) ^ k) - num * (den * ((k : ℝ) * (v + 3) ^ (k - 1)))) /
        (den * (v + 3) ^ k) ^ 2 = -(num * (k : ℝ) / den) / (v + 3) ^ (k + 1) := by
    rw [hsq2, ← hrel, zero_mul, zero_sub]
    field_simp [hden, hp0, hp1, hden2] <;> ring
  rw [← hvalue]
  exact hh

theorem lowerMassPrimitive_deriv {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    HasDerivAt lowerMassPrimitive (lowerDensity v) v := by
  have hv0 : v ≠ 0 := by linarith
  have hv1 : v - 1 ≠ 0 := by linarith
  have hv3 : v + 3 ≠ 0 := by linarith
  have hv3pos : 0 < v + 3 := by linarith
  have hlog : HasDerivAt (fun x : ℝ => (142369720 / 1515591 : ℝ) * log x)
      ((142369720 / 1515591 : ℝ) * (1 / v)) v := by
    simpa only [one_div] using (hasDerivAt_log hv0).const_mul (142369720 / 1515591 : ℝ)
  have hlog3 : HasDerivAt (fun x : ℝ => (740314592 / 7577955 : ℝ) * log (x + 3))
      ((740314592 / 7577955 : ℝ) / (v + 3)) v := by
    convert ((hasDerivAt_log hv3).comp v ((hasDerivAt_id v).add_const 3)).const_mul
      (740314592 / 7577955 : ℝ) using 1
    · funext x; rfl
    · ring
  have h1 := const_div_pow_deriv (497820032 : ℝ) 2525985 1 (by norm_num) hv3pos (by norm_num)
  have h2 := const_div_pow_deriv (1057225216 : ℝ) 841995 2 (by norm_num) hv3pos (by norm_num)
  have h3 := const_div_pow_deriv (6986579968 : ℝ) 841995 3 (by norm_num) hv3pos (by norm_num)
  have h4 := const_div_pow_deriv (7833387008 : ℝ) 93555 4 (by norm_num) hv3pos (by norm_num)
  have h5 := const_div_pow_deriv (17931173888 : ℝ) 31185 5 (by norm_num) hv3pos (by norm_num)
  have h6 := const_div_pow_deriv (19555942400 : ℝ) 6237 6 (by norm_num) hv3pos (by norm_num)
  have h7 := const_div_pow_deriv (8589934592 : ℝ) 693 7 (by norm_num) hv3pos (by norm_num)
  have h8 := const_div_pow_deriv (1140850688 : ℝ) 33 8 (by norm_num) hv3pos (by norm_num)
  have h9 := const_div_pow_deriv (53687091200 : ℝ) 891 9 (by norm_num) hv3pos (by norm_num)
  have h10 := const_div_pow_deriv (8589934592 : ℝ) 165 10 (by norm_num) hv3pos (by norm_num)
  have hrat := ((((((((h1.add h2).sub h3).add h4).sub h5).add h6).sub h7).add h8).sub h9).add h10
  have h := (hlog.sub hlog3).add hrat
  unfold lowerMassPrimitive lowerMassRational
  simp only [pow_one] at h ⊢
  convert h using 1
  unfold lowerDensity lowerLog6
  rw [ratio_at v hv1 hv3]
  field_simp [hv0, hv3] <;> ring

theorem lowerDensity_continuousOn : ContinuousOn lowerDensity (uIcc (3 : ℝ) 5) := by
  rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
  intro v hv
  refine ContinuousAt.continuousWithinAt ?_
  have hv0 : v ≠ 0 := by linarith [hv.1]
  have hv1' : v - 1 ≠ 0 := by linarith [hv.1]
  have hden : 4 / (v - 1) + 1 ≠ 0 := by
    have he : 4 / (v - 1) + 1 = (v + 3) / (v - 1) := by
      field_simp [hv1']
      ring
    rw [he]
    exact div_ne_zero (by linarith [hv.1]) hv1'
  have hratio : ContinuousAt ratio (4 / (v - 1)) := by
    have hOne : ContinuousAt (fun _ : ℝ => (1 : ℝ)) (4 / (v - 1)) := continuousAt_const
    unfold ratio
    exact (continuousAt_id.sub hOne).div (continuousAt_id.add hOne) hden
  have h3 : ContinuousAt (fun x : ℝ => ratio x ^ 3 / 3) (4 / (v - 1)) :=
    (hratio.pow 3).div_const 3
  have h5 : ContinuousAt (fun x : ℝ => ratio x ^ 5 / 5) (4 / (v - 1)) :=
    (hratio.pow 5).div_const 5
  have h7 : ContinuousAt (fun x : ℝ => ratio x ^ 7 / 7) (4 / (v - 1)) :=
    (hratio.pow 7).div_const 7
  have h9 : ContinuousAt (fun x : ℝ => ratio x ^ 9 / 9) (4 / (v - 1)) :=
    (hratio.pow 9).div_const 9
  have h11 : ContinuousAt (fun x : ℝ => ratio x ^ 11 / 11) (4 / (v - 1)) :=
    (hratio.pow 11).div_const 11
  have hsum : ContinuousAt (fun x : ℝ => ratio x + ratio x ^ 3 / 3 + ratio x ^ 5 / 5 +
      ratio x ^ 7 / 7 + ratio x ^ 9 / 9 + ratio x ^ 11 / 11) (4 / (v - 1)) :=
    ((((hratio.add h3).add h5).add h7).add h9).add h11
  have hlog6 : ContinuousAt lowerLog6 (4 / (v - 1)) := by
    unfold lowerLog6
    exact (continuousAt_const (y := (2 : ℝ))).mul hsum
  have hcomp : ContinuousAt (fun w : ℝ => 4 / (w - 1)) v := by
    exact (continuousAt_const (y := (4 : ℝ))).div
      (continuousAt_id.sub (continuousAt_const (y := (1 : ℝ)))) hv1'
  have hinner : ContinuousAt (fun w : ℝ => lowerLog6 (4 / (w - 1))) v :=
    ContinuousAt.comp' (f := fun w : ℝ => 4 / (w - 1)) (g := lowerLog6) hlog6 hcomp
  unfold lowerDensity
  exact hinner.div continuousAt_id hv0

theorem lowerDensity_integral :
    (∫ v in (3 : ℝ)..5, lowerDensity v) =
      lowerMassPrimitive 5 - lowerMassPrimitive 3 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v hv
    rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)] at hv
    exact lowerMassPrimitive_deriv hv.1 hv.2
  · exact lowerDensity_continuousOn.intervalIntegrable

theorem lowerMass_le_D0 : lowerMassPrimitive 5 - lowerMassPrimitive 3 ≤ D0 := by
  rw [← lowerDensity_integral]
  change (∫ v in (3 : ℝ)..5, lowerDensity v) ≤
    ∫ v in (3 : ℝ)..5, log (4 / (v - 1)) / v
  have hi := sigma_integrable (a := 3) (b := 5) (c := 4)
    (by norm_num) (by norm_num) (by norm_num)
  apply intervalIntegral.integral_mono_on (by norm_num : (3 : ℝ) ≤ 5)
    lowerDensity_continuousOn.intervalIntegrable hi
  intro v hv
  have hv1 : 0 < v - 1 := by linarith [hv.1]
  have hx : 1 ≤ 4 / (v - 1) := (one_le_div hv1).mpr (by linarith [hv.2])
  exact div_le_div_of_nonneg_right (lowerLog6_le hx) (by linarith [hv.1])

theorem denominatorLower_le_D0 : (858467 / 5000000 : ℝ) ≤ D0 := by
  have h53 : lowerLog7 (5 / 3) ≤ log (5 / 3) := lowerLog7_le (by norm_num)
  have h43 : log (4 / 3) ≤ upperLog6 (4 / 3) := log_le_upperLog6 (by norm_num)
  have h53' : lowerLog7 (5 / 3) ≤ log 5 - log 3 := by
    rw [log_div (by norm_num) (by norm_num)] at h53
    exact h53
  have h43' : log 8 - log 6 ≤ upperLog6 (4 / 3) := by
    rw [show log 8 - log 6 = log (4 / 3) by
      rw [← log_div (by norm_num) (by norm_num)]
      norm_num]
    exact h43
  have hA := mul_le_mul_of_nonneg_left h53'
    (by norm_num : (0 : ℝ) ≤ 142369720 / 1515591)
  have hC := mul_le_mul_of_nonpos_left h43'
    (by norm_num : (-(740314592 / 7577955) : ℝ) ≤ 0)
  have hlogs := add_le_add hA hC
  have hlogs' :
      (142369720 / 1515591) * lowerLog7 (5 / 3) -
        (740314592 / 7577955) * upperLog6 (4 / 3) +
        lowerMassRational 5 - lowerMassRational 3 ≤
      (142369720 / 1515591) * (log 5 - log 3) -
        (740314592 / 7577955) * (log 8 - log 6) +
        lowerMassRational 5 - lowerMassRational 3 := by
    linarith only [hlogs]
  have hrat : (858467 / 5000000 : ℝ) ≤
      (142369720 / 1515591) * lowerLog7 (5 / 3) -
        (740314592 / 7577955) * upperLog6 (4 / 3) +
        lowerMassRational 5 - lowerMassRational 3 := by
    norm_num [lowerLog7, lowerLog6, upperLog6, ratio, lowerMassRational]
  have hprim : lowerMassPrimitive 5 - lowerMassPrimitive 3 =
      (142369720 / 1515591) * (log 5 - log 3) -
        (740314592 / 7577955) * (log 8 - log 6) +
        lowerMassRational 5 - lowerMassRational 3 := by
    unfold lowerMassPrimitive
    norm_num
    ring
  have hmass : (858467 / 5000000 : ℝ) ≤ lowerMassPrimitive 5 - lowerMassPrimitive 3 := by
    rw [hprim]
    exact hrat.trans hlogs'
  exact hmass.trans lowerMass_le_D0

end WuHf4Actual.D0Lower

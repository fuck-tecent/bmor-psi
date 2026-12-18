import Conjectures.Erdos.P364.Height
import Conjectures.Erdos.P364.SpectralData
import Conjectures.Erdos.P364.JetFlags
import Conjectures.Erdos.P364.Conclusion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
SPDX-License-Identifier: Apache-2.0
Proof of Theorem 1.2(ii) (three-term simple-prime product bound with
denominator 1173) from the Dec 14, 2026 EMW preprint, built directly on
Conjectures.Erdos.P364.Conclusion (OAI.NumberTheory.Beal.quadratic_inequality).
Also exports Oai14Neighbors.cubic_bound (denominator 2345).
-/

namespace Oai14Neighbors

section ParamsSection
open Real MeasureTheory Filter Topology Set
open BealWork.Triples OAI.NumberTheory.Beal
noncomputable section

def bStar : ℝ := 1 + √(5 / 8)
def aStar : ℝ := 3 / (8 * bStar)
def qStar : ℝ := 8 * bStar ^ 2 / 3
def RStar : ℝ := 8 * bStar / 3 - 1 / bStar
def YStar : ℝ := 2 - 2 / bStar
def AStar : ℝ := YStar - RStar / 6

lemma sqrt_five_eighths_bounds : 0.7905694 < √(5 / 8) ∧ √(5 / 8) < 0.7905695 := by
  have hsq : (√(5 / 8)) ^ 2 = 5 / 8 := sq_sqrt (by norm_num)
  have hnn : 0 ≤ √(5 / 8) := sqrt_nonneg _
  constructor <;> nlinarith

lemma bStar_bounds : 1.7905694 < bStar ∧ bStar < 1.7905695 := by
  unfold bStar
  constructor <;> linarith [sqrt_five_eighths_bounds.1, sqrt_five_eighths_bounds.2]

lemma bStar_pos : 0 < bStar := by linarith [bStar_bounds.1]

lemma aStar_pos : 0 < aStar := by
  unfold aStar
  have := bStar_pos
  positivity

lemma qStar_eq : qStar = bStar / aStar := by
  unfold qStar aStar
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

lemma qStar_bounds : 8.54970 < qStar ∧ qStar < 8.55 := by
  unfold qStar
  have h1 := bStar_bounds.1
  have h2 := bStar_bounds.2
  constructor <;> nlinarith

lemma qStar_gt_one : 1 < qStar := by linarith [qStar_bounds.1]

lemma RStar_bounds : 4.21637 < RStar ∧ RStar < 4.216371 := by
  unfold RStar
  have hb : 0 < bStar := bStar_pos
  have h1 := bStar_bounds.1
  have h2 := bStar_bounds.2
  have hi1 : 1 / 1.7905695 < 1 / bStar := one_div_lt_one_div_of_lt hb h2
  have hi2 : 1 / bStar < 1 / 1.7905694 := one_div_lt_one_div_of_lt (by norm_num) h1
  constructor <;> linarith

lemma RStar_pos : 0 < RStar := by linarith [RStar_bounds.1]

lemma YStar_bounds : 0.883036 < YStar ∧ YStar < 0.883038 := by
  unfold YStar
  have hb : 0 < bStar := bStar_pos
  have h1 := bStar_bounds.1
  have h2 := bStar_bounds.2
  have hi1 : 2 / 1.7905695 < 2 / bStar := div_lt_div_of_pos_left (by norm_num) hb h2
  have hi2 : 2 / bStar < 2 / 1.7905694 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h1
  constructor <;> linarith

lemma YStar_pos : 0 < YStar := by linarith [YStar_bounds.1]

lemma AStar_bounds : 0.18030 < AStar ∧ AStar < 0.18031 := by
  unfold AStar
  constructor <;> linarith [YStar_bounds.1, YStar_bounds.2, RStar_bounds.1, RStar_bounds.2]

lemma AStar_pos : 0 < AStar := by linarith [AStar_bounds.1]

lemma two_AStar_div_RStar : 2 * AStar / RStar = 5 / 3 - √(5 / 2) := by
  have hb : bStar ≠ 0 := bStar_pos.ne'
  have hR : RStar ≠ 0 := RStar_pos.ne'
  have hs1 : √(5 / 2) = 2 * √(5 / 8) := by
    have hnn : 0 ≤ √(5 / 8) := sqrt_nonneg _
    have hnn2 : 0 ≤ √(5 / 2) := sqrt_nonneg _
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 / 8 by norm_num),
      sq_sqrt (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
  have hsq : (√(5 / 8)) ^ 2 = 5 / 8 := sq_sqrt (by norm_num)
  rw [div_eq_iff hR]
  unfold AStar YStar RStar
  rw [hs1]
  have heq : 2 * (2 - 2 / bStar - (8 * bStar / 3 - 1 / bStar) / 6) -
      (5 / 3 - 2 * √(5 / 8)) * (8 * bStar / 3 - 1 / bStar) =
      (1 / bStar) * (4 * bStar - 4 - (8 * bStar ^ 2 - 3) / 9 -
        (5 / 3 - 2 * √(5 / 8)) * (8 * bStar ^ 2 / 3 - 1)) := by
    field_simp
    ring
  apply sub_eq_zero.mp
  rw [heq]
  have hzero : 4 * bStar - 4 - (8 * bStar ^ 2 - 3) / 9 -
      (5 / 3 - 2 * √(5 / 8)) * (8 * bStar ^ 2 / 3 - 1) = 0 := by
    unfold bStar
    nlinarith [hsq]
  rw [hzero, mul_zero]

def qBandStar : Band := ⟨aStar, bStar, aStar_pos, by
  unfold aStar
  have := bStar_pos
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [bStar_bounds.1]⟩

lemma qBandStar_ratio : qBandStar.hi / qBandStar.lo = qStar := qStar_eq.symm

lemma qBandStar_len : qBandStar.len = log qStar := by
  rw [Band.len, qBandStar_ratio]

lemma qBandStar_width : qBandStar.width = RStar := by
  rw [Band.width]
  unfold qBandStar aStar RStar
  dsimp
  have hb : bStar ≠ 0 := bStar_pos.ne'
  field_simp

private lemma log_step_aux {x : ℝ} (hx : 0 < x) :
    log (x + 1) - log x ≤ (x⁻¹ + (x + 1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

lemma euler_lower_star : 0.57720 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n : ℝ)⁻¹ / 2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 128] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 5.433147 ≤ (harmonic 128 : ℝ) := by norm_num
    have hl := log_pow (2 : ℝ) 7
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step_aux (x := n) (by positivity)

lemma log_two_pi_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2 : ℝ) ^ 37 * (1 + 0.08743)) ≤ log ((2 * π) ^ 14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318 : ℝ) ^ 14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

lemma log_qStar_le : log qStar ≤ 2.1482 := by
  have hq : qStar ≤ (2 : ℝ) ^ 3 * (1 + 11 / 160) := by linarith [qStar_bounds.2]
  have h1 : log qStar ≤ log ((2 : ℝ) ^ 3 * (1 + 11 / 160)) :=
    log_le_log (by linarith [qStar_gt_one]) hq
  rw [log_mul (by positivity) (by positivity), log_pow] at h1
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 11 / 160 by norm_num)
  norm_num at h1 h2
  linarith only [h1, h2, log_two_lt_d9]

lemma log_qStar_sub_one_ge : 2.02148 ≤ log (qStar - 1) := by
  have hq1 : 7.54970 < qStar - 1 := by linarith [qStar_bounds.1]
  have hp : 0 < qStar - 1 := by linarith
  have hrat : (243 / 32 : ℝ) / (qStar - 1) ≤ 1 + 0.00584 := by
    rw [div_le_iff₀ hp]
    linarith
  have hl := (log_le_log (by positivity) hrat).trans
    (log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 0.00584 by norm_num))
  rw [log_div (by norm_num) hp.ne'] at hl
  have h243 : log (243 / 32 : ℝ) = 5 * log 3 - 5 * log 2 := by
    rw [show (243 / 32 : ℝ) = (3 : ℝ) ^ 5 / (2 : ℝ) ^ 5 by norm_num,
      log_div (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  rw [h243] at hl
  linarith only [hl, log_two_lt_d9, log_three_gt_d9]

theorem thetaStar_le : Spectral.theta qBandStar ≤ -1.001 := by
  unfold Spectral.theta
  rw [qBandStar_ratio]
  have hq1 : 7.54970 < qStar - 1 := by linarith [qStar_bounds.1]
  have hp : 0 < qStar - 1 := by linarith
  have hfrac : qStar / (qStar - 1) ≤ 1.13246 := by
    rw [div_le_iff₀ hp]
    linarith [qStar_bounds.1, qStar_bounds.2]
  have hlog_nn : 0 ≤ log qStar := log_nonneg qStar_gt_one.le
  have hmul : qStar / (qStar - 1) * log qStar ≤ 1.13246 * 2.1482 :=
    mul_le_mul hfrac log_qStar_le hlog_nn (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith only [hmul, log_qStar_sub_one_ge, euler_lower_star, log_two_pi_lower]

def envelopeStar (c d w : ℝ) : ℝ :=
  ∫ t in -log qStar..0, min w (min (2 * (c / bStar) * exp (-t) - w) ((d / bStar) * exp (-t)))

lemma qBandStar_gain (F : Spectral.Flag) :
    F.psi qBandStar = envelopeStar F.c F.d F.w := by
  have hb : 0 < bStar := bStar_pos
  have hq : 0 < qStar := zero_lt_one.trans qStar_gt_one
  have hpre : exp ⁻¹' (qBandStar : Set ℝ) = Set.Ico (-log qStar + log bStar) (0 + log bStar) := by
    ext t
    change (aStar ≤ exp t ∧ exp t < bStar) ↔ -log qStar + log bStar ≤ t ∧ t < 0 + log bStar
    rw [← exp_le_exp (x := -log qStar + log bStar), ← exp_lt_exp (x := t),
      exp_add, exp_neg, exp_log hq, zero_add, exp_log hb, qStar_eq]
    have ha : aStar ≠ 0 := aStar_pos.ne'
    have hinv : (bStar / aStar)⁻¹ * bStar = aStar := by field_simp
    rw [hinv]
  rw [Spectral.Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc, envelopeStar,
    ← intervalIntegral.integral_of_le (by linarith [log_pos qStar_gt_one]),
    ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [exp_add, exp_log hb, exp_neg]
  apply congrArg (min F.w)
  apply congrArg₂ min <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem integral_exp_neg_star (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

private theorem up_to_crossing_star (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht => h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht => h₂ t ht.1)

private theorem integral_min_star (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a) * w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t => min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing_star a b f (fun _ => w) hf continuous_const
    (fun _ ht => le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ => min_le_left ..)
  have h₂ := up_to_crossing_star 0 b (fun t => x * exp (-t)) f (by fun_prop) hf
    (fun _ _ => min_le_right ..)
    (fun _ ht => le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg_star, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a) * w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)

private lemma split_integral_star (c d w : ℝ) (hd : d ≤ c) :
    envelopeStar c d w =
      ((∫ t in -log qStar..0, min w ((d / bStar) * exp (-t))) +
       ∫ t in -log qStar..0, min w (((2 * c - d) / bStar) * exp (-t))) - log qStar * w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (-log qStar) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [envelopeStar, ← intervalIntegral.integral_add (hi _) (hi _),
    show log qStar * w = ∫ _t in -log qStar..0, w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [show (2 * c - d) / bStar = 2 * (c / bStar) - d / bStar by ring, sub_mul]
  have h := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd bStar_pos.le) (exp_pos (-t)).le
  grind

lemma envelopeStar_active {c d : ℝ} (hp : 0 < d) (hd : d ≤ c) :
    2 * weight c d - (2 / bStar) * c ≤ envelopeStar c d (weight c d) - weight c d * log 2 := by
  have he : 0 < 2 * c - d := by linarith
  have hw : 0 < weight c d := mul_pos sStar_pos (by positivity)
  have hb : 0 < bStar := bStar_pos
  have hsq3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hq_log : log qStar = 3 * log 2 + 2 * log bStar - log 3 := by
    unfold qStar
    rw [log_div (by positivity) (by norm_num),
      log_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, log_pow, log_pow]
    norm_num
  have hs_log : log sStar = log 2 - log 3 / 2 := by
    rw [sStar, log_div (by norm_num) (by positivity), log_sqrt (by norm_num)]
  have hl : 2 * log (weight c d) =
      log qStar - log 2 + log (d / bStar) + log ((2 * c - d) / bStar) := by
    rw [weight, log_mul sStar_pos.ne' (by positivity),
      Real.log_sqrt (by positivity), log_mul hp.ne' he.ne',
      log_div hp.ne' hb.ne', log_div he.ne' hb.ne', hs_log, hq_log]
    ring
  have h1 := integral_min_star (-log qStar) (div_pos hp hb) hw
  have h2 := integral_min_star (-log qStar) (div_pos he hb) hw
  rw [split_integral_star c d _ hd]
  have hlin : (2 / bStar) * c = d / bStar + (2 * c - d) / bStar := by ring
  rw [hlin]
  linarith only [h1, h2, congrArg (fun x : ℝ => x * weight c d) hl]

lemma envelopeStar_inactive {d : ℝ} (h : d ≤ 0) :
    envelopeStar 0 d 0 = RStar * d := by
  have hm (t : ℝ) :
      min 0 (min (2 * ((0 : ℝ) / bStar) * exp (-t) - 0) (d / bStar * exp (-t))) =
        d / bStar * exp (-t) := by
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg h bStar_pos.le) (exp_pos (-t)).le
    simp only [zero_div, mul_zero, zero_mul, sub_zero, min_eq_right hn]
  unfold envelopeStar
  simp_rw [hm]
  rw [integral_exp_neg_star, neg_neg, exp_log (zero_lt_one.trans qStar_gt_one), neg_zero, exp_zero]
  have hR : (qStar - 1) / bStar = RStar := by
    unfold qStar RStar
    have hb : bStar ≠ 0 := bStar_pos.ne'
    field_simp
  rw [← hR]
  ring

def defectStar (p m r : ℕ) : ℝ :=
  if p = 2 then (if m = 0 then 1 else 0)
  else if p = 3 then (if m = 1 then 1 / 2 else max 0 (3 / 2 - (r : ℝ) / 2))
  else if r = 1 then 1 / 2 else 0

lemma defectStar_nonneg (p m r : ℕ) : 0 ≤ defectStar p m r := by
  unfold defectStar
  split_ifs <;> first | exact le_max_left 0 _ | norm_num

def slopeStar (p m r : ℕ) : ℝ :=
  if 2 ≤ m then BealWork.Triples.slope p m r else -defectStar p m r

lemma slopeStar_eq_slope {p m r : ℕ} (hm : 2 ≤ m) :
    slopeStar p m r = BealWork.Triples.slope p m r := if_pos hm

lemma slopeStar_inactive {p m r : ℕ} (hm : ¬ 2 ≤ m) :
    slopeStar p m r = -defectStar p m r := if_neg hm

lemma slopeStar_upper (p m r : ℕ) : slopeStar p m r ≤ proximity p m := by
  by_cases h : 2 ≤ m
  · rw [slopeStar_eq_slope h]
    exact slope_upper p m r
  · rw [slopeStar_inactive h, proximity, if_neg h]
    exact neg_nonpos.mpr (defectStar_nonneg p m r)

def activeStar (p m : ℕ) : ℝ :=
  if p = 2 then ((m : ℝ) - 1) * (2 * sStar - 2 / bStar)
  else if p = 3 then 2 * weight ((m : ℝ) - 1) ((m : ℝ) - 3 / 2) - (2 / bStar) * ((m : ℝ) - 1)
  else 2 * weight (m : ℝ) ((m : ℝ) - 1) - (2 / bStar) * (m : ℝ)

def creditStar (p m r : ℕ) : ℝ :=
  if 2 ≤ m then activeStar p m else -RStar * defectStar p m r

lemma price_active_star (p m r : ℕ) (h : 2 ≤ m) :
    2 * mass p m r - (2 / bStar) * proximity p m = activeStar p m := by
  simp only [mass, proximity, BealWork.Triples.slope, activeStar, if_pos h]
  by_cases h2 : p = 2
  · subst p
    norm_num
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [weight, show ((m : ℝ) - 1) * (2 * ((m : ℝ) - 1) - ((m : ℝ) - 1)) = ((m : ℝ) - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  by_cases h3 : p = 3
  · subst p; norm_num
  simp only [h2, h3, or_self, ite_false]

def localValueStar (p m r : ℕ) : ℝ :=
  envelopeStar (proximity p m * log p) (slopeStar p m r * log p) (mass p m r * log p) -
    mass p m r * log p * log 2

lemma localValueStar_lower (p m r : ℕ) (hp : Nat.Prime p) :
    creditStar p m r * log p ≤ localValueStar p m r := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  by_cases ha : 2 ≤ m
  · obtain ⟨hc, hd, hq⟩ := prox_active p r ha
    have ht := envelopeStar_active (mul_pos (show 0 < BealWork.Triples.slope p m r by linarith) hl)
      (mul_le_mul_of_nonneg_right hq hl.le)
    rw [weight_scale _ _ _ hl.le] at ht
    rw [creditStar, if_pos ha, ← price_active_star p m r ha, localValueStar,
      slopeStar_eq_slope ha, mass, if_pos ha]
    linarith only [ht]
  · have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (defectStar_nonneg p m r)) hl.le
    simp only [creditStar, localValueStar, mass, proximity, slopeStar, if_neg ha, zero_mul,
      envelopeStar_inactive h, sub_zero]
    exact le_of_eq (by ring)

def localTotalStar (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, localValueStar p (n.factorization p) ((n ^ 2 - 1).factorization p)

def totalStar (n : ℕ) : ℝ :=
  ∑ p ∈ primesFor n, creditStar p (n.factorization p) ((n ^ 2 - 1).factorization p) * log p

theorem totalStar_le (n : ℕ) : totalStar n ≤ localTotalStar n :=
  Finset.sum_le_sum fun p hp => localValueStar_lower p _ _ (primesFor_prime hp)

def lamTwoStar (m : ℕ) : ℝ :=
  if m = 0 then RStar
  else if m = 1 then 0
  else 2 * YStar - (2 * sStar - 2 / bStar)

lemma lamTwoStar_even {m : ℕ} (hm : 1 ≤ m) : lamTwoStar m ≤ 0.5737 := by
  unfold lamTwoStar
  rw [if_neg (by omega : m ≠ 0)]
  split_ifs
  · norm_num
  · have h1 := YStar_bounds.2
    have h2 := star_bounds.1
    have h3 : 2 / bStar < 1.1170 := by
      rw [div_lt_iff₀ bStar_pos]
      linarith [bStar_bounds.1]
    linarith

def allowanceStar (p m r : ℕ) : ℝ :=
  (if m = 1 then YStar else 0) +
  (if r = 1 then RStar / 2 else 0) +
  (if p = 2 then lamTwoStar m else 0) +
  (if p = 3 then RStar / 2 else 0)

lemma active_lower_star {p m r : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * YStar - allowanceStar p m r ≤ creditStar p m r := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hrnn : 0 ≤ (if r = 1 then RStar / 2 else 0) := by
    split_ifs <;> linarith [RStar_pos]
  rw [creditStar, if_pos hm, activeStar, allowanceStar, if_neg (by omega : m ≠ 1), zero_add]
  by_cases h2 : p = 2
  · subst p
    simp only [ite_true, show (2 : ℕ) ≠ 3 by decide, ite_false, add_zero]
    rw [lamTwoStar, if_neg (by omega : m ≠ 0), if_neg (by omega : m ≠ 1)]
    have hdiff : YStar ≤ 2 * sStar - 2 / bStar := by
      have h1 := YStar_bounds.2
      have h2' := star_bounds.1
      have h3 : 2 / bStar < 1.1170 := by
        rw [div_lt_iff₀ bStar_pos]
        linarith [bStar_bounds.1]
      linarith
    have hmul : ((m : ℝ) - 2) * YStar ≤ ((m : ℝ) - 2) * (2 * sStar - 2 / bStar) :=
      mul_le_mul_of_nonneg_left hdiff (by linarith)
    linarith
  by_cases h3 : p = 3
  · subst p
    simp only [h2, ite_false, ite_true, add_zero]
    have hquad : (3 / 4 : ℝ) * ((m : ℝ) - 1) ^ 2 ≤
        ((m : ℝ) - 3 / 2) * (2 * ((m : ℝ) - 1) - ((m : ℝ) - 3 / 2)) := by
      nlinarith
    have hsqrt : √3 / 2 * ((m : ℝ) - 1) ≤
        √(((m : ℝ) - 3 / 2) * (2 * ((m : ℝ) - 1) - ((m : ℝ) - 3 / 2))) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, div_pow, sq_sqrt (by norm_num)]
      nlinarith
    have hw : (m : ℝ) - 1 ≤ weight ((m : ℝ) - 1) ((m : ℝ) - 3 / 2) := by
      rw [weight, sStar]
      have hs3 : (0 : ℝ) < √3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 / √3 by positivity)
      have hsimp : 2 / √3 * (√3 / 2 * ((m : ℝ) - 1)) = (m : ℝ) - 1 := by field_simp
      linarith
    have hYR : YStar ≤ RStar / 2 := by linarith [YStar_bounds.2, RStar_bounds.1]
    have hYdef : YStar = 2 - 2 / bStar := rfl
    have hstep : ((m : ℝ) - 1) * YStar ≤ 2 * weight ((m : ℝ) - 1) ((m : ℝ) - 3 / 2) -
        2 / bStar * ((m : ℝ) - 1) := by
      rw [hYdef]
      linarith
    linarith
  · simp only [h2, h3, ite_false, add_zero]
    have hquad : (3 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ ((m : ℝ) - 1) * (2 * (m : ℝ) - ((m : ℝ) - 1)) := by
      nlinarith
    have hsqrt : √3 / 2 * (m : ℝ) ≤ √(((m : ℝ) - 1) * (2 * (m : ℝ) - ((m : ℝ) - 1))) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, div_pow, sq_sqrt (by norm_num)]
      nlinarith
    have hw : (m : ℝ) ≤ weight (m : ℝ) ((m : ℝ) - 1) := by
      rw [weight, sStar]
      have hs3 : (0 : ℝ) < √3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 / √3 by positivity)
      have hsimp : 2 / √3 * (√3 / 2 * (m : ℝ)) = (m : ℝ) := by field_simp
      linarith
    have hYdef : YStar = 2 - 2 / bStar := rfl
    have hstep : (m : ℝ) * YStar ≤ 2 * weight (m : ℝ) ((m : ℝ) - 1) - 2 / bStar * (m : ℝ) := by
      rw [hYdef]
      linarith
    linarith

lemma inactive_lower_star {p m r : ℕ} (hm : m < 2) (h3 : p = 3 → m = 0 → 1 ≤ r) :
    (m : ℝ) * YStar - allowanceStar p m r ≤ creditStar p m r := by
  have hm2 : ¬ 2 ≤ m := by omega
  rw [creditStar, ite_eq_right hm2, allowanceStar, defectStar]
  have hR := RStar_pos
  have hY := YStar_pos
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true, show (2 : ℕ) ≠ 3 by decide, ite_false, add_zero]
    have hrnn : 0 ≤ (if r = 1 then RStar / 2 else 0) := by split_ifs <;> linarith
    interval_cases m <;> simp [lamTwoStar] <;> linarith
  by_cases hp3 : p = 3
  · subst p
    simp only [hp2, ite_false, ite_true, add_zero]
    interval_cases m
    · simp only [Nat.cast_zero, zero_mul, show (0 : ℕ) ≠ 1 by decide, ite_false, zero_add]
      have hr1 : 1 ≤ r := h3 rfl rfl
      by_cases he : r = 1
      · subst r; simp only [ite_true, Nat.cast_one]; norm_num
      · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
        simp only [he, ite_false, zero_add]
        have hmax : max (0 : ℝ) (3 / 2 - (r : ℝ) / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
        nlinarith
    · simp only [Nat.cast_one, one_mul, ite_true]
      have hrnn : 0 ≤ (if r = 1 then RStar / 2 else 0) := by split_ifs <;> linarith
      linarith
  · simp only [hp2, hp3, ite_false, add_zero]
    interval_cases m <;> simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
      ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, zero_add] <;> split_ifs <;> linarith

lemma sum_allowanceStar (n : ℕ) :
    (∑ p ∈ primesFor n, allowanceStar p (n.factorization p) ((n ^ 2 - 1).factorization p) * log p) =
      YStar * log (simplePart n) + RStar / 2 * log (simplePart (n ^ 2 - 1)) +
        lamTwoStar (n.factorization 2) * log 2 + RStar / 2 * log 3 := by
  simp only [allowanceStar, add_mul, Finset.sum_add_distrib]
  rw [sum_simple YStar (primesFor_near n), sum_simple (RStar / 2) (primesFor_far n)]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left (primesFor_two n),
    ite_eq_left (primesFor_three n), Nat.cast_ofNat]

theorem totalStar_lower {n : ℕ} (hn : 1 < n) :
    YStar * log n -
      (YStar * log (simplePart n) + RStar / 2 * log (simplePart (n ^ 2 - 1)) +
        lamTwoStar (n.factorization 2) * log 2 + RStar / 2 * log 3) ≤ totalStar n := by
  have hlog : (∑ p ∈ primesFor n, (n.factorization p : ℝ) * YStar * log p) = YStar * log n := by
    rw [← sum_log (by omega : 0 < n) (primesFor_near n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [← hlog, ← sum_allowanceStar, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  rcases le_or_gt 2 (n.factorization p) with h | h
  · exact active_lower_star h
  · exact inactive_lower_star h (fun hp3 h0 => by subst p; exact three_neighbor hn h0)

def DesiredStar (n : ℕ) : Prop :=
  AStar * log n <
    (if 2 ∣ n then (13.42 : ℝ) else 15.95) +
      YStar * log (simplePart n) + RStar / 2 * log (simplePart (n ^ 2 - 1))

theorem regular_of_failure_star {n : ℕ} (h : ¬ DesiredStar n) : Regular n := by
  have hge : 13.42 + YStar * log (simplePart n) ≤ AStar * log n := by
    unfold DesiredStar at h
    have hp := mul_nonneg (half_pos RStar_pos).le (log_natCast_nonneg (simplePart (n ^ 2 - 1)))
    split_ifs at h <;> linarith only [h, hp]
  have hln := log_natCast_nonneg n
  have hls := log_natCast_nonneg (simplePart n)
  have hu : 13.42 + 0.88303 * log (simplePart n) ≤ 0.18031 * log n := by
    nlinarith [hge, AStar_bounds.2, YStar_bounds.1]
  exact ⟨by linarith, by linarith⟩

lemma degree_saving_star {k : ℕ} (hk : 2 ≤ k) (hl : k ≤ 8) :
    RStar * log ((k : ℝ) / 2) + 1.58 ≤ RStar * log 6 := by
  have h1 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h2 : (k : ℝ) ≤ 8 := by exact_mod_cast hl
  have h3 := Real.log_le_log (show 0 < (k : ℝ) / 2 by positivity)
    (show (k : ℝ) / 2 ≤ 4 by linarith)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h3
  have h4 : 0.40546 ≤ log 6 - log ((k : ℝ) / 2) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h3
    linarith only [h3, log_two_lt_d9, log_three_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 RStar_pos.le, RStar_bounds.1]

lemma bandConstantStar_lt :
    RStar * (log 2 / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001)) + RStar / 2 * log 3 <
      13.02 := by
  have h72 : log 72 = 3 * log 2 + 2 * log 3 := by
    rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num, log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num
  have hinner : log 2 / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001) + log 3 / 2 < 3.086 := by
    rw [h72]
    linarith only [log_two_lt_d9, log_three_lt_d9, log_qStar_le]
  have heq : RStar * (log 2 / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001)) + RStar / 2 * log 3 =
      RStar * (log 2 / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001) + log 3 / 2) := by ring
  rw [heq]
  nlinarith [RStar_bounds.2, RStar_pos, hinner]

lemma constant_rounding_star {n : ℕ} (hn0 : n ≠ 0) :
    RStar * (log 2 / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001)) + RStar / 2 * log 3 +
      lamTwoStar (n.factorization 2) * log 2 <
      if 2 ∣ n then (13.42 : ℝ) else 15.95 := by
  have hbc := bandConstantStar_lt
  by_cases hn : 2 ∣ n
  · rw [if_pos hn]
    have hm1 : 1 ≤ n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 hn
    have hl := lamTwoStar_even hm1
    have hmul : lamTwoStar (n.factorization 2) * log 2 < 0.5737 * 0.6931471808 := by
      have hlog : log 2 < 0.6931471808 := log_two_lt_d9
      have hlog_pos : 0 < log 2 := log_pos (by norm_num)
      nlinarith
    linarith
  · rw [if_neg hn]
    have hm0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn
    rw [hm0, lamTwoStar, if_pos rfl]
    have hlog : log 2 < 0.6931471808 := log_two_lt_d9
    have hlog_pos : 0 < log 2 := log_pos (by norm_num)
    nlinarith [RStar_bounds.2, RStar_pos]

end
end ParamsSection

section TwoAdicSection
open Real NumberField BealWork.Triples BealWork.Cover
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {s i z : PadicAlgCl p} {J : Jet p} {n : ℕ}

private lemma eight_dvd_sq_sub_one {n : ℕ} (hodd : ¬ 2 ∣ n) :
    2 ^ 3 ∣ n ^ 2 - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have h1 : n ^ 2 - 1 = 4 * (k * (k + 1)) := by
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  rw [h1]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

lemma inactive_two_odd (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp2 : p = 2) (hm0 : n.factorization p = 0) :
    Guard J z 0 (-1) := by
  have hodd : ¬ 2 ∣ n := by
    intro hd
    have hpos := Nat.prime_two.factorization_pos_of_dvd (by have := h.large; omega) hd
    rw [← hp2] at hpos
    omega
  have h8 : p ^ 3 ∣ n ^ 2 - 1 := hp2 ▸ eight_dvd_sq_sub_one hodd
  have hr3 : 3 ≤ rVal p n :=
    (hp.out.pow_dvd_iff_le_factorization (n_sq_ne h.large)).mp h8
  have hloss : loss p = 0 := by simp [loss, hp2]
  have he := ((base_prime_guard a.real_sq hJ).nat_factor (loss_nonneg _) (n ^ 2 - 1)).neg
    (by linarith [loss_nonneg p])
  rw [sq_sub_cast p h.large, neg_sub, ← h.eta_sq, hloss, sub_zero] at he
  let r : ℝ := rVal p n
  have hr_eq : 2 * (r / 2) = (rVal p n : ℝ) := by dsimp [r]; ring
  have hg : Guard J (eta i z n ^ 2) (2 * (r / 2)) r := by rw [hr_eq]; exact he
  have hsq := Guard.square_root h.eta_val hg (by rw [hr_eq])
  have hr3' : (3 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast hr3
  have h2val : twoVal p = 1 := by simp [twoVal, hp2]
  have heta : Guard J (eta i z n) 0 0 := by
    apply hsq.mono (by linarith)
    rw [h2val]
    linarith
  have hy : Guard J (z ^ 6) 0 0 := by
    have hn := (imag_guard a hJ).mul_zero (Guard.nat n)
    exact (heta.add hn le_rfl).congr (sub_add_cancel _ _)
  have h6 : VExact p ((6 : ℕ) : PadicAlgCl p) 1 := by
    have hf := (two_exact (p := p)).mul three_exact
    have h3val : threeVal p = 0 := by simp [threeVal, hp2]
    rw [h2val, h3val, add_zero] at hf
    rw [show ((6 : ℕ) : PadicAlgCl p) = 2 * 3 by norm_num]
    exact hf
  simpa using Guard.power_root h.exact_unit hy le_rfl h6

private lemma shift_two_near (hp2 : p = 2) {x : PadicAlgCl p}
    (hy : VBound p (x ^ 2 - 1) 1) : VBound p (x - 1) (1 / 2) := by
  by_cases h0 : x - 1 = 0
  · rw [h0]; exact VBound.zero
  obtain ⟨a, ha⟩ := VExact.exists (p := p) h0
  apply ha.bound_iff.mpr
  by_contra! hh
  have h2 : VExact p (2 : PadicAlgCl p) 1 := by simpa [twoVal, hp2] using two_exact (p := p)
  have h1 := (ha.pow 2).add_of_lt (h2.mul ha).bound (by norm_num; linarith)
  rw [show (x - 1) ^ 2 + 2 * (x - 1) = x ^ 2 - 1 by ring] at h1
  have h2' := h1.bound_iff.mp hy
  norm_num at h2'
  linarith

lemma inactive_two_single (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp2 : p = 2) (hm1 : n.factorization p = 1) :
    Guard J z 0 0 := by
  have h2val : twoVal p = 1 := by simp [twoVal, hp2]
  have h3val : threeVal p = 0 := by simp [threeVal, hp2]
  have hd2 : 2 ∣ n := by
    have : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization
      (by have := h.large; omega)).mpr (by rw [← hp2, hm1])
    simpa using this
  obtain ⟨k, hk⟩ := hd2
  have hk_pos : 0 < k := by have := h.large; omega
  have h2_ne : (2 : PadicAlgCl p) ≠ 0 := by norm_num
  let u : PadicAlgCl p := (eta i z n - 1) / 2
  have hu_eq : u ^ 2 + u + (k : PadicAlgCl p) ^ 2 = 0 := by
    have h4 : (4 : PadicAlgCl p) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    have hcast : (n : PadicAlgCl p) = 2 * (k : PadicAlgCl p) := by
      rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    have hsq := h.eta_sq
    rw [hcast] at hsq
    have h2u : 2 * u = eta i z n - 1 := mul_div_cancel₀ _ h2_ne
    have h4u2 : 4 * u ^ 2 = (eta i z n - 1) ^ 2 := by
      rw [show (4 : PadicAlgCl p) * u ^ 2 = (2 * u) ^ 2 by ring, h2u]
    linear_combination h4u2 + 2 * h2u + hsq
  have hu_val : VBound p u 0 := by
    rw [VBound, neg_zero, rpow_zero]
    by_contra! hgt
    have hk_le : ‖(k : PadicAlgCl p) ^ 2‖ ≤ 1 := by
      have hk1 : ‖(k : PadicAlgCl p)‖ ≤ 1 := by
        simpa [VBound] using (VBound.natCast (p := p) k)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hk1
    have hsum : ‖u ^ 2 + u‖ ≤ 1 := by
      have he : u ^ 2 + u = -((k : PadicAlgCl p) ^ 2) := by linear_combination hu_eq
      rw [he, norm_neg]
      exact hk_le
    have htri : ‖u ^ 2‖ ≤ max ‖u ^ 2 + u‖ ‖-u‖ := by
      calc ‖u ^ 2‖ = ‖(u ^ 2 + u) + (-u)‖ := by congr 1; ring
        _ ≤ max ‖u ^ 2 + u‖ ‖-u‖ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_pow, norm_neg] at htri
    have hmax : max ‖u ^ 2 + u‖ ‖u‖ ≤ ‖u‖ := max_le (hsum.trans hgt.le) le_rfl
    have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ := htri.trans hmax
    nlinarith
  have h2e : VExact p (2 : PadicAlgCl p) 1 := by simpa [h2val] using two_exact (p := p)
  have h2u1 : VExact p (2 * u + 1) 0 := by
    have hlt := VExact.one.add_of_lt (h2e.bound.mul hu_val) (by norm_num : (0 : ℝ) < 1 + 0)
    simpa [add_comm] using hlt
  have hu_guard : Guard J u 0 0 := by
    have hp_u := J.proxy hu_val
    have hsq := hp_u.mul hp_u
    rw [zero_add] at hsq
    have htot := (hsq.add hp_u).add ((Guard.nat (k ^ 2)).flat)
    have hd := proxy_zero htot (by simpa [sq] using hu_eq)
    refine ⟨hu_val, h2u1.coe.cancel_left ?_⟩
    change VBound p (((2 * u + 1 : PadicAlgCl p) : ℂ_[p]) * J.D u) (0 + 0)
    rw [zero_add]
    apply hd.congr
    simp only [PadicComplex.coe_eq, map_add, map_mul, map_ofNat, map_one]
    ring
  have h2g : Guard J (2 : PadicAlgCl p) 1 1 := by simpa [h2val] using two_guard a.real_sq hJ
  have heta1 : Guard J (eta i z n - 1) 1 1 := by
    have hmul := h2g.mul hu_guard (c := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at hmul
    exact hmul.congr (mul_div_cancel₀ _ h2_ne)
  have hin : Guard J (i * (n : PadicAlgCl p)) 1 1 := by
    have hik : Guard J (i * (k : PadicAlgCl p)) 0 0 := (imag_guard a hJ).mul_zero (Guard.nat k)
    have hmul := h2g.mul hik (c := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at hmul
    exact hmul.congr (by rw [hk, Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hz6 : Guard J (z ^ 6 - 1) 1 1 :=
    (heta1.add hin le_rfl).congr (by unfold eta; ring)
  let x : PadicAlgCl p := z ^ 3
  have hx_unit : VExact p x 0 := by simpa [x] using h.exact_unit.pow 3
  have hx2 : Guard J (x ^ 2 - 1) 1 1 := hz6.congr (by dsimp [x]; ring)
  have hx_near : VBound p (x - 1) (1 / 2) := shift_two_near hp2 hx2.val
  have hsh := shift_square (J.proxy hx_near) h2g.flat (c := 1) (by norm_num) (by norm_num)
  have hdx : VBound p (J.D (x - 1)) 0 := by
    have hd := (hsh.der_iff le_rfl).mp hx2.der
    have hcoeff := h2e.coe.mul hx_unit.coe
    rw [PadicComplex.coe_eq, map_ofNat, add_zero] at hcoeff
    apply hcoeff.cancel_left
    rw [add_zero]
    simpa [mul_assoc] using hd
  have hx_guard : Guard J (z ^ 3) 0 0 := by
    have h1 : Guard J (x - 1) 0 0 := ⟨hx_unit.bound.sub VExact.one.bound, hdx⟩
    exact (h1.add Guard.one le_rfl).congr (by dsimp [x]; ring)
  have h3e : VExact p ((3 : ℕ) : PadicAlgCl p) 0 := by
    simpa [h3val, Nat.cast_ofNat] using three_exact (p := p)
  simpa using Guard.power_root h.exact_unit hx_guard le_rfl h3e

theorem inactive_guard_all (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hm : ¬ 2 ≤ n.factorization p) :
    Guard J z 0 (slopeStar p (n.factorization p) (rVal p n)) := by
  rw [slopeStar_inactive hm]
  by_cases hp2 : p = 2
  · rw [defectStar, if_pos hp2]
    have hlt : n.factorization p = 0 ∨ n.factorization p = 1 := by omega
    rcases hlt with h0 | h1
    · rw [if_pos h0]
      exact inactive_two_odd a hJ h hp2 h0
    · rw [if_neg (by omega : n.factorization p ≠ 0), neg_zero]
      exact inactive_two_single a hJ h hp2 h1
  · have hdef : defectStar p (n.factorization p) (rVal p n) =
        defect p (n.factorization p) (rVal p n) := by
      unfold defectStar defect
      rw [if_neg hp2]
    rw [hdef]
    by_cases hp3 : p = 3
    · exact inactive_three a hJ h hp3
    · exact inactive_large a hJ h hp2 hp3

def slopeAtStar (p n : ℕ) : ℝ :=
  slopeStar p (n.factorization p) (rVal p n)

theorem slope_guard_all (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    {j : ℕ} (he : Ordinary s i z n j) :
    Guard J (ratioLocal s i z j) (proxAt p n) (slopeAtStar p n) := by
  obtain ⟨hu, hv⟩ := good_pivot a h he
  by_cases hm : 2 ≤ n.factorization p
  · have hseq : slopeAtStar p n = slopeAt p n := by
      unfold slopeAtStar slopeAt
      exact slopeStar_eq_slope hm
    rw [hseq]
    have hc : 0 ≤ proxAt p n := (prox_value_bounds _ _).1
    have hq : 0 ≤ slopeAt p n := by
      unfold slopeAt
      have ht := prox_active p (rVal p n) hm
      linarith [ht.1, ht.2.1]
    have hs : slopeAt p n ≤ proxAt p n := slope_upper _ _ _
    have hx : VBound p (z - phase s i ^ j) (proxAt p n) := by
      rwa [VBound, diff_norm a] at hv
    have hk := active_root_guard a hJ h hm j (rVal p n) hx
    have hz : Guard J z 0 0 := by
      simpa using (hk.mono hc hq).add ((phase_guard a hJ).pow_unit j)
    have hp' := (guard_coords a hJ hz le_rfl j).1
    have hf : Guard J (diff s i z j) (proxAt p n) (slopeAt p n) := by
      rw [diff_eq a]
      exact hk.mul_left (guard_factor a hJ j) hs
    exact hf.div_unit hp' hu hs le_rfl (by simpa using hs)
  · have hc : proxAt p n = 0 := by simp [proxAt, proximity, hm]
    have hs : slopeAtStar p n ≤ 0 := (slopeStar_upper _ _ _).trans_eq hc
    have hz := inactive_guard_all a hJ h hm
    obtain ⟨hx, hy⟩ := guard_coords a hJ hz hs j
    rw [hc]
    exact hy.div_unit hx hu hs hs (by simp)

def LocalJetStar (s i z : Ω) (n : ℕ) (v : FinPlace (pointField s i z)) (j : ℕ) : Prop :=
  ∀ σ : pointField s i z →+* PadicAlgCl v.resPrime.val, (∀ x, ‖σ x‖ = v.abv x) →
    ∀ J : Jet v.resPrime.val, VBound v.resPrime.val (J.D (σ (realEntry s i z))) 0 →
      Guard J (σ (baseSlope s i z j)) (proxAt v.resPrime.val n) (slopeAtStar v.resPrime.val n)

theorem fit_derivative_all {s i z : Ω} (a : Axis s i) (h : Point i n z)
    (σ : pointField s i z →+* PadicAlgCl p) {j : ℕ}
    (hl : baseLead s i z j ≠ 0) (hc : VBound p (σ (baseSlope s i z j)) (proxAt p n))
    (J : Jet p) (hJ : VBound p (J.D (σ (realEntry s i z))) 0) :
    Guard J (σ (baseSlope s i z j)) (proxAt p n) (slopeAtStar p n) := by
  obtain ⟨v, w, ha, hw, he⟩ := chart_image a h σ
  have hg := (fit_transport σ hw he j).mp ⟨hl, hc⟩
  rw [base_ratio σ hw he]
  exact slope_guard_all ha (axis_guard ha.real_sq hJ) hw hg

theorem fixed_flags_all {s i z : Ω} (a : Axis s i) (h : Point i n z) :
    ∃ l : FinPlace (pointField s i z) → ℕ,
      (∀ v, l v < 12) ∧ (∀ v, AtPrime s i z n v (l v)) ∧ (∀ v, LocalJetStar s i z n v (l v)) := by
  have hv (v : FinPlace (pointField s i z)) : ∃ j, j < 12 ∧ AtPrime s i z n v j := by
    obtain ⟨j, hj, hl, hv⟩ := fit_exists a h v.embedding
    rw [VBound, FinPlace.norm_embedding] at hv
    exact ⟨j, hj, hl, hv⟩
  choose l hl ha using hv
  refine ⟨l, hl, ha, ?_⟩
  intro v σ he J hJ
  apply fit_derivative_all a h σ (ha v).1 _ J hJ
  rw [VBound, he]
  exact (ha v).2

end
end TwoAdicSection

section BridgeSection
open Real Filter Topology NumberField
open BealWork.Triples BealWork.Cover BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix ComplexOrder
noncomputable section

variable {E : Type*} [Field E] [NumberField E]
variable {s i z : Ω} {n : ℕ}

def jetStar (n p : ℕ) : ℝ :=
  slopeStar p (n.factorization p) ((n ^ 2 - 1).factorization p) * log p

def psiStar (n p : ℕ) : ℝ :=
  envelopeStar (near n p) (jetStar n p) (charge n p)

lemma jetStar_le (n p : ℕ) : jetStar n p ≤ near n p :=
  mul_le_mul_of_nonneg_right (slopeStar_upper _ _ _) (log_natCast_nonneg _)

lemma outside_star {p : ℕ} (hp : p ∉ primesFor n) :
    charge n p = 0 ∧ near n p = 0 ∧ jetStar n p = 0 ∧ psiStar n p = 0 := by
  have hm := factor_zero (fun h => hp (primesFor_near n h))
  have hr := factor_zero (fun h => hp (primesFor_far n h))
  have hp2 : p ≠ 2 := by intro e; exact hp (e.symm ▸ primesFor_two n)
  have hp3 : p ≠ 3 := by intro e; exact hp (e.symm ▸ primesFor_three n)
  have hdef : defectStar p 0 0 = 0 := by simp [defectStar, hp2, hp3]
  have hsl : slopeStar p 0 0 = 0 := by simp [slopeStar, hdef]
  simp [psiStar, charge, near, jetStar, hm, hr, mass, proximity, hsl,
    envelopeStar_inactive le_rfl]

theorem psiStar_total (n : ℕ) :
    Total (fun v : FinPlace E => psiStar n v.resPrime.val - log 2 * charge n v.resPrime.val)
      (localTotalStar n) := by
  have ht := lift_prime (E := E) (n := n)
    (fun p => psiStar n p - charge n p * log 2)
    (fun p hp => by rw [(outside_star hp).2.2.2, (outside_star hp).1]; ring)
  exact ht.congr fun v => by rw [mul_comm]

theorem bareStar_total (n : ℕ) :
    Total (fun v : FinPlace E => psiStar n v.resPrime.val)
      (localTotalStar n + log 2 * weightTotal n) :=
  ((psiStar_total n).add ((charge_total n).mul (log 2))).congr fun _ => sub_add_cancel _ _

def qFlagStar (a : Axis s i) (z : Ω) (n p j : ℕ) : QFlag (pointField s i z) where
  mat :=
    let r := flag (realEntry s i z) j
    let H := integral_flag (int_sqrt (entry_sq a z)) j
    !![⟨r.x, H.1⟩, ⟨r.y, H.2.1⟩; ⟨r.u, H.2.2.1⟩, ⟨r.v, H.2.2.2⟩]
  det := by
    rw [Matrix.det_fin_two]
    exact Subtype.ext (flag_det (entry_sq a z) j)
  w := charge n p
  c := near n p
  d := jetStar n p
  w_nonneg := charge_nonneg _ _
  c_nonneg := (charge_bounds _ _).1
  d_le := jetStar_le _ _

theorem qFlagStar_fixed (a : Axis s i) (h : Point i n z) (p j : ℕ)
    (g : (qBase a h).H) (u v : Fin 2) :
    g.val ((qFlagStar a z n p j).mat u v : pointField s i z) =
      (qFlagStar a z n p j).mat u v := by
  have he : (flag (realEntry s i z) j).map g.val.toAlgHom.toRingHom =
      flag (realEntry s i z) j := by
    rw [map_flag, show g.val.toAlgHom.toRingHom (realEntry s i z) = realEntry s i z from
      (qBase a h).fixed g]
  fin_cases u <;> fin_cases v
  · exact congrArg BasisRow.x he
  · exact congrArg BasisRow.y he
  · exact congrArg BasisRow.u he
  · exact congrArg BasisRow.v he

lemma slopeStar_scaled (n : ℕ) (v : FinPlace (pointField s i z)) :
    (v.resPrime.val : ℝ) ^ (-proxAt v.resPrime.val n) = exp (-near n v.resPrime.val) ∧
    (v.resPrime.val : ℝ) ^ (-slopeAtStar v.resPrime.val n) = exp (-jetStar n v.resPrime.val) := by
  have hp : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [rpow_def_of_pos hp, rpow_def_of_pos hp]
  unfold near jetStar proxAt slopeAtStar rVal
  constructor <;> congr 1 <;> ring

theorem qFlagStar_fits (a : Axis s i) (h : Point i n z) (m : ℕ)
    (v : FinPlace (pointField s i z)) {j : ℕ} (hv : AtPrime s i z n v j)
    (hd : LocalJetStar s i z n v j) :
    (qFlagStar a z n v.resPrime.val j).Fits (qBase a h) v (qPair a h m) := by
  have hp : rowLead s i z m j ≠ 0 := by
    rw [rowLead_eq]
    exact mul_ne_zero (reprX_ne h _ _) hv.1
  refine ⟨fun e => hp (congrArg (fun x : 𝓞 (pointField s i z) => (x : pointField s i z)) e),
    lead_eq a m v hv, v.embedding (baseSlope s i z j), ?_, ?_, ?_⟩
  · change v.embedding (wedge s i z m j) =
      v.embedding (rowLead s i z m j) * v.embedding (baseSlope s i z j)
    rw [wedge_factored hv.1, map_mul]
  · rw [FinPlace.norm_embedding]
    exact hv.2.trans_eq (slopeStar_scaled n v).1
  intro J hJ
  have hg := hd v.embedding v.norm_embedding J (by
    rw [VBound, neg_zero, rpow_zero]
    exact hJ)
  exact hg.der.trans_eq (slopeStar_scaled n v).2

lemma q_finite_star (a : Axis s i) (l : FinPlace (pointField s i z) → ℕ) (n : ℕ) :
    {v : FinPlace (pointField s i z) | ¬ (qFlagStar a z n v.resPrime.val (l v)).Null}.Finite := by
  have hjet := lift_prime (E := pointField s i z) (n := n) (jetStar n)
    (fun _ h => (outside_star h).2.2.1)
  have hev : ∀ᶠ v in cofinite, (qFlagStar a z n v.resPrime.val (l v)).Null := by
    filter_upwards [(charge_total (E := pointField s i z) n).eventually,
      (near_total (E := pointField s i z) n).eventually, hjet.eventually] with v hc hn hj
    exact ⟨hc, hn, hj⟩
  exact eventually_cofinite.mp hev

lemma stable_threshold_star {n : ℕ} (hn : 1 < n) (hr : Regular n) : RStar / 2 < margin n := by
  linarith only [margin_bound hn hr, RStar_bounds.2]

theorem q_stable_star (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ}
    (hm : RStar / 2 < margin n) (hl : ∀ v, l v < 12) (hi : Improved s i z n 0 l) :
    QStable qBandStar (fun v => qFlagStar a z n v.resPrime.val (l v)) := by
  refine ⟨margin n, by rwa [qBandStar_width], fun w hw => ?_⟩
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hn
    apply hw
    funext j
    fin_cases j
    · exact hn.1
    · exact hn.2
  have hst : margin n ≤ wsum (fun p => charge n p.resPrime.val / 2 - onLine n l (w 0) (w 1) p) := by
    rw [((charge_total n).div 2 |>.sub (line_total n l (w 0) (w 1))).eq, margin]
    exact sub_le_sub_left (concentration a h hl hi hw') _
  refine hst.trans_eq ?_
  apply congrArg finsum
  funext p
  apply congrArg (p.place.weight * ·)
  by_cases hc : cross (flag (realEntry s i z) (l p)) (w 0) (w 1) = 0
  · have he : (qFlagStar a z n p.resPrime.val (l p)).wedge w = 0 := hc
    rw [if_pos he]
    change charge n p.resPrime.val / 2 - onLine n l (w 0) (w 1) p = -charge n p.resPrime.val / 2
    rw [onLine, if_pos hc]
    ring
  · have he : (qFlagStar a z n p.resPrime.val (l p)).wedge w ≠ 0 := hc
    rw [if_neg he]
    change charge n p.resPrime.val / 2 - onLine n l (w 0) (w 1) p = charge n p.resPrime.val / 2
    rw [onLine, if_neg hc, sub_zero]

structure PlacementStar (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) : Prop where
  lt12 : ∀ v, l v < 12
  ordinary : ∀ v, AtPrime s i z n v (l v)
  relative : ∀ v, LocalJetStar s i z n v (l v)
  margin_gt : RStar / 2 < margin n

def qDataStar (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ) :
    QInput (pointField s i z) where
  B := qBase a h
  band := qBandStar
  x := qPair a h m
  x_ne_zero := qPair_ne a h m
  flag v := qFlagStar a z n v.resPrime.val (l v)
  fixed v := qFlagStar_fixed a h v.resPrime.val (l v)
  fits v := qFlagStar_fits a h m v (hl.ordinary v) (hl.relative v)
  stable := q_stable_star a h hl.margin_gt hl.lt12 (improved_all a h hl.ordinary 0)
  finite := q_finite_star a l n
  m := nSlots s i z
  L := qRows a h m
  slot g := .inl (qIndex s i z (asRelative a h g))
  slot_eq := qRows_slot a h m
  Ldummy _ _ := rfl

lemma qDataStar_Xi (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ)
    (σ : pointField s i z →+* ℂ) :
    let B := Metric.changeBasis (σ (realEntry s i z))
    (Metric.actual s i z σ 1 m).matrix = Bᴴ * (qDataStar a h l hl m).Xi σ * B := by
  let _ := Fintype.ofFinite (GroupE s i z)
  let T := (qRows a h m).map (fun x => σ x)
  let x := fun (τ : GroupE s i z) (j : Fin 2) => σ (τ (qPair a h m j : pointField s i z))
  apply Metric.change_graph (σ (realEntry s i z)) x (qIndex s i z) T
  · intro g j
    change σ (qRows a h m (.inl (qIndex s i z g)) j) = _
    rw [qRows_apply]
  intro u j
  change σ (0 : 𝓞 (pointField s i z)) = 0
  simp

lemma qDataStar_j (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ) :
    (qDataStar a h l hl m).j = Metric.unitJ s i z m := by
  apply Finset.expect_congr rfl
  intro σ _
  have he := Metric.det_pullback ((qDataStar a h l hl m).Xi σ)
    (Metric.changeBasis_norm (σ (realEntry s i z)))
  rw [← qDataStar_Xi a h l hl m σ, Metric.matrix_det] at he
  rw [← he, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rfl

lemma qFlagStar_nonzero (a : Axis s i) (p j : ℕ) (σ : pointField s i z →+* ℂ) :
    (fun u => σ ((qFlagStar a z n p j).α u)) ≠ 0 := by
  intro he
  let F := qFlagStar a z n p j
  have hx (u : Fin 2) : F.α u = 0 := by
    apply Subtype.ext
    have e : σ (F.α u : pointField s i z) = 0 := congrFun he u
    exact σ.injective (e.trans (map_zero σ).symm)
  have ht := F.det_eq
  rw [hx, hx, zero_mul, zero_mul, sub_zero] at ht
  exact zero_ne_one ht

lemma qDataStar_S (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    (qDataStar a h l hl m).S v = Metric.unitS s i z m (l v) := by
  apply Finset.expect_congr rfl
  intro σ _
  let M := (qDataStar a h l hl m).Xi σ
  have hp : M.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  let u := realEntry s i z
  let x : Fin 2 → ℂ := fun j => σ ((qFlagStar a z n v.resPrime.val (l v)).α j)
  have hx : x ≠ 0 := qFlagStar_nonzero a (n := n) _ _ σ
  have h0 : x 0 = (flag (σ u) (l v)).x := congrArg BasisRow.x (map_flag u σ (l v))
  have h1 : x 1 = (flag (σ u) (l v)).y := congrArg BasisRow.y (map_flag u σ (l v))
  have he := Metric.pull_fee hp (Metric.changeBasis_norm (σ u)) (qDataStar_Xi a h l hl m σ) hx
  rw [Metric.change_fst, Metric.change_snd, h0, h1] at he
  exact he

lemma qDataStar_psi (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    ((qDataStar a h l hl m).flag v).psi (qDataStar a h l hl m).band =
      psiStar n v.resPrime.val :=
  qBandStar_gain ((qDataStar a h l hl m).flag v).numbers

lemma qDataStar_delta (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    (qDataStar a h l hl m).δ v = delta s i z m v := rfl

def UnitRowBoundStar (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (m : ℕ) : Prop :=
  wsum (fun v : FinPlace (pointField s i z) =>
      psiStar n v.resPrime.val + 2 * RStar * delta s i z m v -
        2 * charge n v.resPrime.val * Metric.unitS s i z m (l v)) ≤
    RStar * (Metric.unitJ s i z m + log qStar + log 12 + 4 * (-1.001))

theorem unit_test_inequality_star (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementStar s i z n l) (m : ℕ) :
    UnitRowBoundStar s i z n l m := by
  have := point_galois a h
  have := point_totally_complex s h
  have hb := quadratic_inequality (qDataStar a h l hl m)
  unfold QInput.Bound at hb
  have hw : (qDataStar a h l hl m).band.width = RStar := qBandStar_width
  have he : (qDataStar a h l hl m).band.len = log qStar := qBandStar_len
  simp only [qDataStar_j, qDataStar_S, qDataStar_psi, qDataStar_delta, hw, he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ RStar_pos.le
  have ht : Spectral.theta (qDataStar a h l hl m).band ≤ -1.001 := thetaStar_le
  linarith

private lemma unit_row_rearrange_star (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : UnitRowBoundStar s i z n l m) :
    localTotalStar n + log 2 * weightTotal n ≤
      RStar * (Metric.unitJ s i z m - 2 * wsum (delta s i z m) +
        log qStar + log 12 + 4 * (-1.001)) +
      wsum (penalty n l (Metric.unitS s i z m)) := by
  have ht := (((bareStar_total n).add ((total_wsum (split_height a h m).finite).mul (2 * RStar))).sub
    (penalty_total n l (Metric.unitS s i z m))).eq
  unfold UnitRowBoundStar at hi
  unfold penalty at ht ⊢
  rw [ht] at hi
  linarith only [hi]

theorem unit_row_limit_star (a : Axis s i) (h : Point i n z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)
    (l : FinPlace (pointField s i z) → ℕ)
    (hi : ∀ m, UnitRowBoundStar s i z n l m) :
    localTotalStar n ≤ RStar * (2 * splitHeight n + log ((degree s i z : ℝ) / 2) +
      log qStar + log 12 + 4 * (-1.001)) + 2 * ε * weightTotal n := by
  have hv := Metric.unitHeight_limit a h he ha
  have hf := penalty_limit n l (f := Metric.unitS s i z) (Metric.unitS_limit a h he ha)
  have hc := (((((hv.add_const (log qStar)).add_const (log 12)).add_const (4 * (-1.001))).const_mul RStar).add hf)
  have hh := ge_of_tendsto' hc (fun m => unit_row_rearrange_star a h (hi m))
  have h1 := penalty_upper n l (Metric.S_upper a h he ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos RStar_pos.le (Metric.j_upper h he ha)
  linarith only [hh, h1, h2]

theorem totalBoundStar {n : ℕ} (hn : 1 < n) (hr : Regular n) :
    totalStar n ≤ RStar * ((log n + log 2) / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001)) := by
  obtain ⟨s, i, z, a, h⟩ := cover_exists hn
  obtain ⟨h1, h2, h3⟩ := degree_bounds a h
  obtain ⟨e1, e2, e3, e4⟩ := err_bounds (degree s i z) hn hr
  obtain ⟨l, hlt, hord, hrel⟩ := fixed_flags_all a h
  have hpl : PlacementStar s i z n l := ⟨hlt, hord, hrel, stable_threshold_star hn hr⟩
  have hframe := unit_row_limit_star a h e4 (arch_frame a h) l
    (fun m => unit_test_inequality_star a h l hpl m)
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfee : RStar * log ((degree s i z : ℝ) / 2) + 2 * err n (degree s i z) * weightTotal n ≤
      RStar * log 6 := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e3 e, e, show ((12 : ℕ) : ℝ) / 2 = 6 by norm_num]
      simp
    have herr := off_diagonal hx hr.1 (weightTotal_le (by omega : 0 < n))
      (weightTotal_nonneg n) e2
    exact le_trans (add_le_add_right herr _) (degree_saving_star h1 (small_degree h3 e))
  have hh := mul_le_mul_of_nonneg_left (split_height_bound hx hr.1) RStar_pos.le
  rw [log_product_band]
  linarith only [hh, hfee, hframe, totalStar_le n]

theorem desiredStar_all {n : ℕ} (hn : 1 < n) : DesiredStar n := by
  by_contra hf
  have hr := regular_of_failure_star hf
  have ht := (totalStar_lower hn).trans (totalBoundStar hn hr)
  have hc := constant_rounding_star (show n ≠ 0 by omega)
  have hdes : DesiredStar n := by
    unfold DesiredStar AStar
    linarith only [ht, hc]
  exact hf hdes

end
end BridgeSection

section AssemblySection
open Real BealWork.Triples
noncomputable section

lemma simplePart_pos (n : ℕ) : 0 < simplePart n := by
  unfold simplePart
  exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

private lemma rpow_bound_of_log_bound {n C P : ℕ} (hn : 2 ≤ n) (hC : 0 < C) (hP : 0 < P)
    (hlog : (5 / 3 - √(5 / 2)) * log n < log (C : ℝ) + log (P : ℝ)) :
    (n : ℝ) ^ (5 / 3 - √(5 / 2)) / (C : ℝ) < (P : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  rw [div_lt_iff₀ hC_pos]
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log hC_pos, Real.exp_log hP_pos,
    mul_comm (5 / 3 - √(5 / 2)), ← Real.rpow_def_of_pos hn_pos] at hexp
  linarith

theorem cubic_bound_even {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) :
    (n : ℝ) ^ (5 / 3 - √(5 / 2)) / 1024 <
      ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) := by
  have hdes := desiredStar_all (show 1 < n by omega)
  rw [DesiredStar, if_pos he] at hdes
  have hR := RStar_pos
  have hdiv : (2 * AStar / RStar) * log n <
      2 * 13.42 / RStar + (2 * YStar / RStar) * log (simplePart n) +
        log (simplePart (n ^ 2 - 1)) := by
    have hmul := mul_lt_mul_of_pos_left hdes (show 0 < 2 / RStar by positivity)
    have h1 : 2 / RStar * (AStar * log n) = (2 * AStar / RStar) * log n := by ring
    have h2 : 2 / RStar * (13.42 + YStar * log (simplePart n) +
        RStar / 2 * log (simplePart (n ^ 2 - 1))) =
        2 * 13.42 / RStar + (2 * YStar / RStar) * log (simplePart n) +
        log (simplePart (n ^ 2 - 1)) := by
      field_simp
    linarith
  rw [two_AStar_div_RStar] at hdiv
  have hYR : 2 * YStar / RStar ≤ 1 := by
    rw [div_le_one hR]
    linarith [YStar_bounds.2, RStar_bounds.1]
  have hP1 : (2 * YStar / RStar) * log (simplePart n) ≤ log (simplePart n) := by
    have hnn := log_natCast_nonneg (simplePart n)
    nlinarith
  have h1024 : 2 * 13.42 / RStar < log (1024 : ℝ) := by
    have hl : log (1024 : ℝ) = 10 * log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, log_pow]
      norm_num
    rw [hl, div_lt_iff₀ hR]
    nlinarith [RStar_bounds.1, log_two_gt_d9]
  have hprod_log : log ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) =
      log (simplePart n) + log (simplePart (n ^ 2 - 1)) := by
    push_cast
    exact log_mul (by exact_mod_cast (simplePart_pos n).ne')
      (by exact_mod_cast (simplePart_pos (n ^ 2 - 1)).ne')
  have hlog : (5 / 3 - √(5 / 2)) * log n <
      log (1024 : ℝ) + log ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) := by
    rw [hprod_log]
    linarith
  simpa using rpow_bound_of_log_bound hn (by decide : 0 < 1024)
    (mul_pos (simplePart_pos n) (simplePart_pos (n ^ 2 - 1))) hlog

theorem cubic_bound_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) :
    (n : ℝ) ^ (5 / 3 - √(5 / 2)) / 2048 <
      ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) := by
  have hdes := desiredStar_all (show 1 < n by omega)
  rw [DesiredStar, if_neg ho] at hdes
  have hR := RStar_pos
  have hdiv : (2 * AStar / RStar) * log n <
      2 * 15.95 / RStar + (2 * YStar / RStar) * log (simplePart n) +
        log (simplePart (n ^ 2 - 1)) := by
    have hmul := mul_lt_mul_of_pos_left hdes (show 0 < 2 / RStar by positivity)
    have h1 : 2 / RStar * (AStar * log n) = (2 * AStar / RStar) * log n := by ring
    have h2 : 2 / RStar * (15.95 + YStar * log (simplePart n) +
        RStar / 2 * log (simplePart (n ^ 2 - 1))) =
        2 * 15.95 / RStar + (2 * YStar / RStar) * log (simplePart n) +
        log (simplePart (n ^ 2 - 1)) := by
      field_simp
    linarith
  rw [two_AStar_div_RStar] at hdiv
  have hYR : 2 * YStar / RStar ≤ 1 := by
    rw [div_le_one hR]
    linarith [YStar_bounds.2, RStar_bounds.1]
  have hP1 : (2 * YStar / RStar) * log (simplePart n) ≤ log (simplePart n) := by
    have hnn := log_natCast_nonneg (simplePart n)
    nlinarith
  have h2048 : 2 * 15.95 / RStar < log (2048 : ℝ) := by
    have hl : log (2048 : ℝ) = 11 * log 2 := by
      rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, log_pow]
      norm_num
    rw [hl, div_lt_iff₀ hR]
    nlinarith [RStar_bounds.1, log_two_gt_d9]
  have hprod_log : log ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) =
      log (simplePart n) + log (simplePart (n ^ 2 - 1)) := by
    push_cast
    exact log_mul (by exact_mod_cast (simplePart_pos n).ne')
      (by exact_mod_cast (simplePart_pos (n ^ 2 - 1)).ne')
  have hlog : (5 / 3 - √(5 / 2)) * log n <
      log (2048 : ℝ) + log ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) := by
    rw [hprod_log]
    linarith
  simpa using rpow_bound_of_log_bound hn (by decide : 0 < 2048)
    (mul_pos (simplePart_pos n) (simplePart_pos (n ^ 2 - 1))) hlog

theorem cubic_bound (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ (5 / 3 - √(5 / 2)) / 2345 <
      ((simplePart n * simplePart (n ^ 2 - 1) : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) ^ (5 / 3 - √(5 / 2)) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < n by omega)
  by_cases he : 2 ∣ n
  · exact lt_trans (div_lt_div_of_pos_left hpos (by norm_num) (by norm_num))
      (cubic_bound_even hn he)
  · exact lt_trans (div_lt_div_of_pos_left hpos (by norm_num) (by norm_num))
      (cubic_bound_odd hn he)

private lemma sq_sub_one_eq_mul {n : ℕ} (hn : 2 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  have h : (n - 1) * (n + 1) + 1 = n ^ 2 := by
    zify [show 1 ≤ n by omega]
    ring
  omega

private lemma mem_simple_iff {m p : ℕ} (hm : m ≠ 0) :
    p ∈ m.primeFactors.filter (fun q => m.factorization q = 1) ↔
      p.Prime ∧ m.factorization p = 1 := by
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, -, -⟩, hf⟩
    exact ⟨hp, hf⟩
  · rintro ⟨hp, hf⟩
    refine ⟨⟨hp, ?_, hm⟩, hf⟩
    exact (hp.dvd_iff_one_le_factorization hm).mpr (by omega)

private lemma odd_prime_not_both {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (h1 : p ∣ n - 1) (h2 : p ∣ n + 1) : False := by
  have hd : p ∣ (n + 1) - (n - 1) := Nat.dvd_sub h2 h1
  have hdiff : (n + 1) - (n - 1) = 2 := by omega
  rw [hdiff] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hge := hp.two_le
  omega

lemma simplePart_neighbors_even {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) :
    simplePart (n - 1) * simplePart (n + 1) = simplePart (n ^ 2 - 1) := by
  have hm1 : n - 1 ≠ 0 := by omega
  have hp1 : n + 1 ≠ 0 := by omega
  have hprod : n ^ 2 - 1 = (n - 1) * (n + 1) := sq_sub_one_eq_mul hn
  let S1 := (n - 1).primeFactors.filter (fun p => (n - 1).factorization p = 1)
  let S2 := (n + 1).primeFactors.filter (fun p => (n + 1).factorization p = 1)
  let S := (n ^ 2 - 1).primeFactors.filter (fun p => (n ^ 2 - 1).factorization p = 1)
  have hcop : Nat.Coprime (n - 1) (n + 1) := by
    refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨k, rfl⟩ := he
      omega
    · exact odd_prime_not_both hn hp hp2 h1 h2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1' hp2'
    rw [mem_simple_iff hm1] at hp1'
    rw [mem_simple_iff hp1] at hp2'
    have d1 : p ∣ n - 1 := (hp1'.1.dvd_iff_one_le_factorization hm1).mpr (by omega)
    have d2 : p ∣ n + 1 := (hp2'.1.dvd_iff_one_le_factorization hp1).mpr (by omega)
    exact hp1'.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
  have hsq_ne : n ^ 2 - 1 ≠ 0 := by rw [hprod]; exact Nat.mul_ne_zero hm1 hp1
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, S1, S2, S, mem_simple_iff hm1, mem_simple_iff hp1,
      mem_simple_iff hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    constructor
    · rintro (⟨hp, hf⟩ | ⟨hp, hf⟩)
      · refine ⟨hp, ?_⟩
        have d1 : p ∣ n - 1 := (hp.dvd_iff_one_le_factorization hm1).mpr (by omega)
        have nd2 : ¬ p ∣ n + 1 := fun d2 =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
        rw [Nat.factorization_eq_zero_of_not_dvd nd2, hf]
      · refine ⟨hp, ?_⟩
        have d2 : p ∣ n + 1 := (hp.dvd_iff_one_le_factorization hp1).mpr (by omega)
        have nd1 : ¬ p ∣ n - 1 := fun d1 =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
        rw [Nat.factorization_eq_zero_of_not_dvd nd1, hf]
    · rintro ⟨hp, hf⟩
      have hcases : ((n - 1).factorization p = 1 ∧ (n + 1).factorization p = 0) ∨
          ((n - 1).factorization p = 0 ∧ (n + 1).factorization p = 1) := by omega
      rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
  unfold simplePart
  rw [← Finset.prod_union hdisj, hunion]

lemma simplePart_neighbors_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) :
    simplePart (n - 1) * simplePart (n + 1) = 2 * simplePart (n ^ 2 - 1) := by
  have hm1 : n - 1 ≠ 0 := by omega
  have hp1 : n + 1 ≠ 0 := by omega
  have hprod : n ^ 2 - 1 = (n - 1) * (n + 1) := sq_sub_one_eq_mul hn
  have hsq_ne : n ^ 2 - 1 ≠ 0 := by rw [hprod]; exact Nat.mul_ne_zero hm1 hp1
  let S1 := (n - 1).primeFactors.filter (fun p => (n - 1).factorization p = 1)
  let S2 := (n + 1).primeFactors.filter (fun p => (n + 1).factorization p = 1)
  let S := (n ^ 2 - 1).primeFactors.filter (fun p => (n ^ 2 - 1).factorization p = 1)
  have h2_cases : ((n - 1).factorization 2 = 1 ∧ 2 ≤ (n + 1).factorization 2) ∨
      (2 ≤ (n - 1).factorization 2 ∧ (n + 1).factorization 2 = 1) := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hm_eq : n - 1 = 2 * k := by omega
    have hp_eq : n + 1 = 2 * (k + 1) := by omega
    have hk_ne : k ≠ 0 := by omega
    rw [hm_eq, hp_eq, Nat.factorization_mul (by decide) hk_ne,
      Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · right
      have h2k : 1 ≤ (m + m).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hk_ne ⟨m, by ring⟩
      have hnd : ¬ 2 ∣ (m + m + 1) := by omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      omega
    · left
      have hnd : ¬ 2 ∣ (2 * m + 1) := by omega
      have h2k : 1 ≤ (2 * m + 1 + 1).factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨m + 1, by ring⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1' hp2'
    rw [mem_simple_iff hm1] at hp1'
    rw [mem_simple_iff hp1] at hp2'
    by_cases hp2 : p = 2
    · subst p
      rcases h2_cases with ⟨_, hge⟩ | ⟨hge, _⟩ <;> omega
    · have d1 : p ∣ n - 1 := (hp1'.1.dvd_iff_one_le_factorization hm1).mpr (by omega)
      have d2 : p ∣ n + 1 := (hp2'.1.dvd_iff_one_le_factorization hp1).mpr (by omega)
      exact odd_prime_not_both hn hp1'.1 hp2 d1 d2
  have h2_not_S : 2 ∉ S := by
    rw [show 2 ∈ S ↔ Nat.Prime 2 ∧ (n ^ 2 - 1).factorization 2 = 1 from mem_simple_iff hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    rintro ⟨_, hf⟩
    rcases h2_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hunion : S1 ∪ S2 = insert 2 S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, S1, S2, S, mem_simple_iff hm1,
      mem_simple_iff hp1, mem_simple_iff hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst p
      constructor
      · intro _; exact Or.inl rfl
      · intro _
        rcases h2_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨Nat.prime_two, h1⟩
        · exact Or.inr ⟨Nat.prime_two, h2⟩
    · simp only [hp2, false_or]
      constructor
      · rintro (⟨hp, hf⟩ | ⟨hp, hf⟩)
        · refine ⟨hp, ?_⟩
          have d1 : p ∣ n - 1 := (hp.dvd_iff_one_le_factorization hm1).mpr (by omega)
          have nd2 : ¬ p ∣ n + 1 := fun d2 => odd_prime_not_both hn hp hp2 d1 d2
          rw [Nat.factorization_eq_zero_of_not_dvd nd2, hf]
        · refine ⟨hp, ?_⟩
          have d2 : p ∣ n + 1 := (hp.dvd_iff_one_le_factorization hp1).mpr (by omega)
          have nd1 : ¬ p ∣ n - 1 := fun d1 => odd_prime_not_both hn hp hp2 d1 d2
          rw [Nat.factorization_eq_zero_of_not_dvd nd1, hf]
      · rintro ⟨hp, hf⟩
        have hcases : ((n - 1).factorization p = 1 ∧ (n + 1).factorization p = 0) ∨
            ((n - 1).factorization p = 0 ∧ (n + 1).factorization p = 1) := by omega
        rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h2⟩
  unfold simplePart
  rw [← Finset.prod_union hdisj, hunion, Finset.prod_insert h2_not_S]

theorem neighbors_bound (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ (5 / 3 - √(5 / 2)) / 1173 <
      ((simplePart (n - 1) * simplePart n * simplePart (n + 1) : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) ^ (5 / 3 - √(5 / 2)) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < n by omega)
  by_cases he : 2 ∣ n
  · have hmul : simplePart (n - 1) * simplePart n * simplePart (n + 1) =
        simplePart n * simplePart (n ^ 2 - 1) := by
      rw [← simplePart_neighbors_even hn he]
      ring
    rw [hmul]
    exact lt_trans (div_lt_div_of_pos_left hpos (by norm_num) (by norm_num))
      (cubic_bound_even hn he)
  · have hmul : simplePart (n - 1) * simplePart n * simplePart (n + 1) =
        2 * (simplePart n * simplePart (n ^ 2 - 1)) := by
      rw [show simplePart (n - 1) * simplePart n * simplePart (n + 1) =
          simplePart n * (simplePart (n - 1) * simplePart (n + 1)) by ring,
        simplePart_neighbors_odd hn he]
      ring
    rw [hmul, Nat.cast_mul, Nat.cast_ofNat]
    have hodd := cubic_bound_odd hn he
    have h1 : (n : ℝ) ^ (5 / 3 - √(5 / 2)) / 1173 <
        2 * ((n : ℝ) ^ (5 / 3 - √(5 / 2)) / 2048) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    linarith

end
end AssemblySection

end Oai14Neighbors

theorem Conjectures.Erdos.Oai14Neighbors : (by
  classical
  exact
    let P := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
    ∀ n : ℕ, 2 ≤ n →
    (n : ℝ) ^ (5/3 - Real.sqrt (5/2)) / 1173 < ((P (n-1) * P n * P (n+1) : ℕ) : ℝ)) := by
  classical
  exact Oai14Neighbors.neighbors_bound

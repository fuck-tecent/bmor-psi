import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Filter

noncomputable section

/-- Degree-9 smoothstep on `[0, 1]`, equal to `0` on `(-∞, 0]` and `1` on `[1, ∞)`.
Its derivative is `630 * t^4 * (1 - t)^4`, giving `C^4` regularity everywhere on `ℝ`. -/
def smoothStep9 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if 1 ≤ t then 1
  else t ^ 5 * (126 - 420 * t + 540 * t ^ 2 - 315 * t ^ 3 + 70 * t ^ 4)

lemma smoothStep9_of_le_zero {t : ℝ} (ht : t ≤ 0) : smoothStep9 t = 0 := by
  unfold smoothStep9; simp [ht]

lemma smoothStep9_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothStep9 t = 1 := by
  unfold smoothStep9
  have h0 : ¬(t ≤ 0) := by linarith
  simp [h0, ht]

lemma smoothStep9_add_one_sub (t : ℝ) : smoothStep9 t + smoothStep9 (1 - t) = 1 := by
  unfold smoothStep9
  by_cases h0 : t ≤ 0
  · have h1 : 1 ≤ 1 - t := by linarith
    have h2 : ¬(1 - t ≤ 0) := by linarith
    simp [h0, h1, h2]
  · by_cases h1 : 1 ≤ t
    · have h2 : 1 - t ≤ 0 := by linarith
      simp [h0, h1, h2]
    · have h2 : ¬(1 - t ≤ 0) := by linarith
      have h3 : ¬(1 ≤ 1 - t) := by linarith
      simp only [h0, h1, h2, h3, ↓reduceIte]
      ring

lemma smoothStep9_deriv_poly (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4))
      (630 * t ^ 4 * (1 - t) ^ 4) t := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hd1 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * t ^ 4) t := by
    simpa using hasDerivAt_pow 5 t
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ 1) t := by simpa using hasDerivAt_pow 2 t
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have hd2 : HasDerivAt (fun x : ℝ => 126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4)
      (0 - 420 * 1 + 540 * (2 * t ^ 1) - 315 * (3 * t ^ 2) + 70 * (4 * t ^ 3)) t := by
    have h1a : HasDerivAt (fun x : ℝ => 126 - 420 * x) (0 - 420 * 1) t :=
      (hasDerivAt_const t 126).sub (hx.const_mul 420)
    have h1b : HasDerivAt (fun x : ℝ => 126 - 420 * x + 540 * x ^ 2)
        (0 - 420 * 1 + 540 * (2 * t ^ 1)) t := h1a.add (h2.const_mul 540)
    have h1c : HasDerivAt (fun x : ℝ => 126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3)
        (0 - 420 * 1 + 540 * (2 * t ^ 1) - 315 * (3 * t ^ 2)) t := h1b.sub (h3.const_mul 315)
    exact h1c.add (h4.const_mul 70)
  refine (hd1.mul hd2).congr_deriv ?_
  ring

private lemma hasDerivAt_smoothStep9_zero : HasDerivAt smoothStep9 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h0 : smoothStep9 0 = 0 := smoothStep9_of_le_zero le_rfl
  simp only [zero_add, h0, sub_zero, smul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (1 / 2) (c / 2000) by positivity)] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  have hx_half : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_c : |x| < c / 2000 := lt_of_lt_of_le hx (min_le_right _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx0 : x ≤ 0
  · rw [smoothStep9_of_le_zero hx0, abs_zero]; positivity
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    have hx_lt1 : x < 1 := by linarith [(abs_lt.mp hx_half).2]
    unfold smoothStep9
    simp only [hx0, not_le.mpr hx_lt1, ↓reduceIte]
    rw [abs_mul, abs_pow, abs_of_pos hx_pos]
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hx3 : x ^ 3 ≤ x := by nlinarith
    have hx4 : x ^ 4 ≤ x := by nlinarith
    have hpoly : |126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4| ≤ 2000 := by
      rw [abs_le]; constructor <;> nlinarith
    have hx_c' : x ≤ c / 2000 := by linarith [(abs_lt.mp hx_c).2]
    calc x ^ 5 * |126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4|
        ≤ x ^ 5 * 2000 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (2000 * x ^ 4) * x := by ring
      _ ≤ (2000 * x) * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
      _ ≤ c * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le

lemma hasDerivAt_smoothStep9 (t : ℝ) :
    HasDerivAt smoothStep9 (if t ≤ 0 ∨ 1 ≤ t then 0 else 630 * t ^ 4 * (1 - t) ^ 4) t := by
  by_cases hlt0 : t < 0
  · have hev : smoothStep9 =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hlt0] with x hx
      exact smoothStep9_of_le_zero hx.le
    have hcond : t ≤ 0 ∨ 1 ≤ t := Or.inl hlt0.le
    simp only [hcond, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < t
    · have hev : smoothStep9 =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
        filter_upwards [lt_mem_nhds hgt1] with x hx
        exact smoothStep9_of_one_le hx.le
      have hcond : t ≤ 0 ∨ 1 ≤ t := Or.inr hgt1.le
      simp only [hcond, ↓reduceIte]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [le_refl, true_or, ↓reduceIte]
        exact hasDerivAt_smoothStep9_zero
      · by_cases ht1 : t = 1
        · subst ht1
          simp only [le_refl, or_true, ↓reduceIte]
          have hrel : smoothStep9 = fun x => 1 - smoothStep9 (1 - x) := by
            funext x; linarith [smoothStep9_add_one_sub x]
          rw [hrel]
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 1 := by
            have := (hasDerivAt_id' (1 : ℝ)).const_sub (1 : ℝ)
            simpa using this
          have h0' : HasDerivAt smoothStep9 0 (1 - 1) := by
            simpa only [sub_self] using hasDerivAt_smoothStep9_zero
          have hcomp : HasDerivAt (fun x : ℝ => smoothStep9 (1 - x)) (0 * (-1)) 1 :=
            h0'.comp 1 h1
          have hfin := hcomp.const_sub (1 : ℝ)
          simpa using hfin
        · have ht_pos : 0 < t := lt_of_le_of_ne (le_of_not_gt hlt0) (Ne.symm ht0)
          have ht_lt1 : t < 1 := lt_of_le_of_ne (le_of_not_gt hgt1) ht1
          have hcond : ¬(t ≤ 0 ∨ 1 ≤ t) := by push Not; exact ⟨ht_pos, ht_lt1⟩
          simp only [hcond, ↓reduceIte]
          have hev : smoothStep9 =ᶠ[nhds t]
              (fun x => x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4)) := by
            filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with x hx
            unfold smoothStep9
            simp [not_le.mpr hx.1, not_le.mpr hx.2]
          exact (smoothStep9_deriv_poly t).congr_of_eventuallyEq hev

lemma smoothStep9_bounds (t : ℝ) : 0 ≤ smoothStep9 t ∧ smoothStep9 t ≤ 1 := by
  have hmono : Monotone smoothStep9 := by
    refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_smoothStep9 x).differentiableAt) (fun x => ?_)
    rw [(hasDerivAt_smoothStep9 x).deriv]
    split_ifs
    · exact le_rfl
    · positivity
  by_cases h0 : t ≤ 0
  · rw [smoothStep9_of_le_zero h0]; norm_num
  · by_cases h1 : 1 ≤ t
    · rw [smoothStep9_of_one_le h1]; norm_num
    · constructor
      · rw [← smoothStep9_of_le_zero le_rfl]; exact hmono (le_of_not_ge h0)
      · rw [← smoothStep9_of_one_le le_rfl]; exact hmono (le_of_not_ge h1)

/-- Compactly supported bump on `[-1, 1]` whose integer translates sum to `1`. -/
def hatBump (s : ℝ) : ℝ := smoothStep9 (s + 1) - smoothStep9 s

lemma hatBump_nonneg (s : ℝ) : 0 ≤ hatBump s := by
  have hmono : Monotone smoothStep9 := by
    refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_smoothStep9 x).differentiableAt) (fun x => ?_)
    rw [(hasDerivAt_smoothStep9 x).deriv]
    split_ifs
    · exact le_rfl
    · positivity
  unfold hatBump
  linarith [hmono (by linarith : s ≤ s + 1)]

lemma hatBump_le_one (s : ℝ) : hatBump s ≤ 1 := by
  unfold hatBump
  linarith [(smoothStep9_bounds (s + 1)).2, (smoothStep9_bounds s).1]

lemma hatBump_eq_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : hatBump s = 0 := by
  unfold hatBump
  rw [smoothStep9_of_le_zero (by linarith), smoothStep9_of_le_zero (by linarith), sub_self]

lemma hatBump_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : hatBump s = 0 := by
  unfold hatBump
  rw [smoothStep9_of_one_le (by linarith), smoothStep9_of_one_le hs, sub_self]

lemma sum_hatBump_eq_one (J : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsJ : s ≤ (J : ℝ)) :
    ∑ j ∈ Finset.range (J + 1), hatBump (s - (j : ℝ)) = 1 := by
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, hatBump (s - (j : ℝ)) =
      smoothStep9 (s + 1) - smoothStep9 (s - (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold hatBump
      push_cast; ring
  rw [htel (J + 1), smoothStep9_of_one_le (by linarith)]
  have hle0 : s - ((J + 1 : ℕ) : ℝ) + 1 ≤ 0 := by push_cast; linarith
  rw [smoothStep9_of_le_zero hle0, sub_zero]

/-- Smooth dyadic partition of unity: `∑_{j=0}^J dyadicBump j x = 1` for `1 ≤ x ≤ 2^J`,
with `dyadicBump j x = 0` outside `(2^j / 2, 2^j * 2)`. -/
def dyadicBump (j : ℕ) (x : ℝ) : ℝ :=
  hatBump (Real.log x / Real.log 2 - (j : ℝ))

lemma sum_dyadicBump_eq_one (J : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hxJ : x ≤ (2 : ℝ) ^ J) :
    ∑ j ∈ Finset.range (J + 1), dyadicBump j x = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : 0 ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_nonneg hx1) hlog2.le
  have hsJ : Real.log x / Real.log 2 ≤ (J : ℝ) := by
    rw [div_le_iff₀ hlog2]
    calc Real.log x ≤ Real.log ((2 : ℝ) ^ J) := Real.log_le_log (by linarith) hxJ
      _ = (J : ℝ) * Real.log 2 := Real.log_pow 2 J
  exact sum_hatBump_eq_one J hs0 hsJ

lemma dyadicBump_eq_zero_of_le_half {j : ℕ} {x : ℝ} (hx0 : 0 < x) (hx : x ≤ (2 : ℝ) ^ j / 2) :
    dyadicBump j x = 0 := by
  unfold dyadicBump
  apply hatBump_eq_zero_of_le_neg_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log x ≤ ((j : ℝ) - 1) * Real.log 2 := by
    calc Real.log x ≤ Real.log ((2 : ℝ) ^ j / 2) := Real.log_le_log hx0 hx
      _ = (j : ℝ) * Real.log 2 - Real.log 2 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      _ = ((j : ℝ) - 1) * Real.log 2 := by ring
  have h2 : Real.log x / Real.log 2 ≤ (j : ℝ) - 1 := (div_le_iff₀ hlog2).mpr h1
  linarith

lemma dyadicBump_eq_zero_of_two_mul_le {j : ℕ} {x : ℝ} (hx : 2 * (2 : ℝ) ^ j ≤ x) :
    dyadicBump j x = 0 := by
  unfold dyadicBump
  apply hatBump_eq_zero_of_one_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((j : ℝ) + 1) * Real.log 2 ≤ Real.log x := by
    calc ((j : ℝ) + 1) * Real.log 2
        = Real.log 2 + (j : ℝ) * Real.log 2 := by ring
      _ = Real.log (2 * (2 : ℝ) ^ j) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have h2 : (j : ℝ) + 1 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2).mpr h1
  linarith

/-- One-step integration by parts for oscillatory complex integrals `∫_a^b F(t) exp(i ω t) dt`. -/
lemma ibp_osc_one {F F' : ℝ → ℂ} {a b ω : ℝ} (_hab : a ≤ b) (hω : ω ≠ 0)
    (hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t)
    (hF'_int : IntervalIntegrable F' volume a b) :
    (∫ t in a..b, F t * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) =
      (F b * Complex.exp (((ω * b : ℝ) : ℂ) * Complex.I) -
        F a * Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) -
      (1 / ((ω : ℂ) * Complex.I)) *
        ∫ t in a..b, F' t * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
  let E : ℝ → ℂ := fun t => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I)
  have hωI : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hE : ∀ t ∈ Set.uIcc a b, HasDerivAt E (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => (((ω * x : ℝ) : ℂ) * Complex.I)) ((ω : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul (ω : ℂ)).mul_const Complex.I
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by push_cast; ring) |>.congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) t :=
      hlin.cexp
    have hdiv := hexp.div_const ((ω : ℂ) * Complex.I)
    exact hdiv.congr_deriv (mul_div_cancel_right₀ _ hωI)
  have hE'_int : IntervalIntegrable (fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) volume a b := by
    have hc : Continuous (fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact hc.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hE hF'_int hE'_int
  rw [hibp]
  dsimp only [E]
  have hr1 : F b * (Complex.exp (((ω * b : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I)) -
      F a * (Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I)) =
      (F b * Complex.exp (((ω * b : ℝ) : ℂ) * Complex.I) -
        F a * Complex.exp (((ω * a : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) := by
    ring
  have hr2 : (∫ t in a..b, F' t * (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) / ((ω : ℂ) * Complex.I))) =
      (1 / ((ω : ℂ) * Complex.I)) * ∫ t in a..b, F' t * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hr1, hr2]

/-- Phase Taylor approximation `‖((m + h) / m)^(i t) - exp(i t h / m)‖ ≤ t * (h / m)^2`. -/
lemma norm_ratio_cpow_I_sub_exp_le {m h t : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖(((m + h) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) -
      Complex.exp (((t * h / m : ℝ) : ℂ) * Complex.I)‖ ≤ t * (h / m) ^ 2 := by
  have hpos : 0 < (m + h) / m := div_pos (by linarith) hm
  have hcpow : (((m + h) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
      Complex.exp (((t * Real.log ((m + h) / m) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le]
    congr 1; push_cast; ring
  rw [hcpow]
  have hlip : ∀ α β : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
    intro α β
    have hfact : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp ((β : ℂ) * Complex.I) * (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have harg : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1 =
        (((Real.cos (α - β) - 1 : ℝ) : ℂ) + ((Real.sin (α - β) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    have hsq : ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ (α - β) ^ 2 := by
      rw [harg, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hsc := Real.sin_sq_add_cos_sq (α - β)
      have hcos : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
        have h2 := Real.cos_two_mul ((α - β) / 2)
        have hsc2 := Real.sin_sq_add_cos_sq ((α - β) / 2)
        rw [show 2 * ((α - β) / 2) = α - β by ring] at h2
        nlinarith
      have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
      have hsin2 : Real.sin ((α - β) / 2) ^ 2 ≤ ((α - β) / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs ((α - β) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      nlinarith
    have hsq2 : ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |α - β| ^ 2 := by
      rwa [sq_abs]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _) hsq2
  refine (hlip (t * Real.log ((m + h) / m)) (t * h / m)).trans ?_
  have hu : (m + h) / m = 1 + h / m := by field_simp [hm.ne']
  rw [hu, show t * Real.log (1 + h / m) - t * h / m = t * (Real.log (1 + h / m) - h / m) by ring,
    abs_mul, abs_of_nonneg ht]
  have hx : 0 ≤ h / m := div_nonneg hh hm.le
  have hlog_ub : Real.log (1 + h / m) ≤ h / m := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + h / m); linarith
  have hlog_lb : h / m - (h / m) ^ 2 ≤ Real.log (1 + h / m) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + h / m))
    rw [Real.log_inv] at h1
    have h2 : (1 + h / m)⁻¹ - 1 = -(h / m / (1 + h / m)) := by
      field_simp [(by linarith : 1 + h / m ≠ 0)]; ring
    have h3 : h / m / (1 + h / m) ≥ h / m - (h / m) ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by linarith : 0 < 1 + h / m)]
      nlinarith [sq_nonneg (h / m)]
    linarith
  have habs : |Real.log (1 + h / m) - h / m| ≤ (h / m) ^ 2 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_left habs ht

end

end HeathBrown1979

import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace AlpogeAquilaSmoothTail

open Finset BigOperators Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The prime weight used in Regimes A and B. -/
def markedWeight (N : ℕ) (ρ ξ : ℝ) (p : ℕ) : ℝ :=
  if |ξ| * ρ ≤ 1 ∧ (p : ℝ) ≤ (N : ℝ) ^ ρ then
    (11 / 10 : ℝ) * Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)))
  else
    (11 / 10 : ℝ) * (2 * |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)

lemma markedWeight_nonneg (N : ℕ) (ρ ξ : ℝ) (p : ℕ) :
    0 ≤ markedWeight N ρ ξ p := by
  unfold markedWeight
  split_ifs <;> positivity

lemma markedWeight_le (N : ℕ) (hN : 2 ≤ N) {ρ : ℝ} (_hρ0 : 0 < ρ) (ξ : ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    markedWeight N ρ ξ p ≤ 11 / 5 := by
  unfold markedWeight
  split_ifs with h
  · obtain ⟨hξρ, hpN⟩ := h
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp : Real.log (p : ℝ) ≤ ρ * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hppos hpN
      rwa [Real.log_rpow hNpos] at h1
    have hratio : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ ρ :=
      (div_le_iff₀ hlogN).mpr hlogp
    have hprod : |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans hξρ
    have hsq : Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ))) ≤ 1 := by
      calc Real.sqrt (|ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)))
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod
        _ = 1 := Real.sqrt_one
    linarith
  · have hsin : |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| ≤ 1 :=
      Real.abs_sin_le_one _
    linarith

lemma norm_one_sub_cexp_neg_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : (1 : ℂ) - Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
         Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : -Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    have hb : -Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) := by push_cast; ring
    rw [ha, hb, Complex.exp_zero]
  rw [h1, norm_mul]
  have hn1 : ‖Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = (((-(θ / 2)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
      show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [hn1, one_mul, h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma two_abs_sin_half_le_abs (θ : ℝ) : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
  have h := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- Key degree-4 sum-of-squares trig polynomial upper bound:
`2 |sin u| ≤ 4/3 - 7/9 cos(2u) - 1/9 cos(4u)` with constant term `4/3`. -/
lemma two_abs_sin_le_trig (u : ℝ) :
    2 * |Real.sin u| ≤ 4 / 3 - 7 / 9 * Real.cos (2 * u) - 1 / 9 * Real.cos (4 * u) := by
  set s : ℝ := |Real.sin u|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one u
  have hsq : s ^ 2 = Real.sin u ^ 2 := sq_abs _
  have hc2 : Real.cos (2 * u) = 1 - 2 * s ^ 2 := by
    rw [Real.cos_two_mul', hsq]
    have := Real.sin_sq_add_cos_sq u
    linarith
  have hc4 : Real.cos (4 * u) = 1 - 8 * s ^ 2 + 8 * s ^ 4 := by
    rw [show 4 * u = 2 * (2 * u) by ring, Real.cos_two_mul, hc2]
    ring
  have hdiff : (4 / 3 - 7 / 9 * Real.cos (2 * u) - 1 / 9 * Real.cos (4 * u)) - 2 * s =
      (2 / 9 : ℝ) * (2 * s - 1) ^ 2 * (1 - s) * (2 + s) := by
    rw [hc2, hc4]; ring
  have hnn : 0 ≤ (2 / 9 : ℝ) * (2 * s - 1) ^ 2 * (1 - s) * (2 + s) := by
    have h1 : 0 ≤ 1 - s := by linarith
    have h2 : 0 ≤ 2 + s := by linarith
    positivity
  linarith

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (B : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion B, f x ≤ ∑ i ∈ s, ∑ x ∈ B i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hat]
    have h1 : ∑ x ∈ B a ∪ t.biUnion B, f x ≤ (∑ x ∈ B a, f x) + ∑ x ∈ t.biUnion B, f x := by
      have hdisj := Finset.sum_union_inter (s₁ := B a) (s₂ := t.biUnion B) (f := f)
      have hnn : 0 ≤ ∑ x ∈ B a ∩ t.biUnion B, f x := Finset.sum_nonneg (fun x _ => hf x)
      linarith
    linarith

/-- Integration by parts bound on `∫_a^b cos(v)/v dv`. -/
lemma abs_integral_cos_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ v in a..b, Real.cos v / v| ≤ 2 / a := by
  have hsub : ∀ v ∈ Set.uIcc a b, v ≠ 0 := by
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    linarith [hv.1]
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.sin x / x)
        (Real.cos v / v - Real.sin v / v ^ 2) v := by
    intro v hv
    have hv0 := hsub v hv
    have h1 := (Real.hasDerivAt_sin v).div (hasDerivAt_id v) hv0
    refine h1.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  have hcont1 : ContinuousOn (fun v : ℝ => Real.cos v / v) (Set.uIcc a b) :=
    ContinuousOn.div Real.continuous_cos.continuousOn continuousOn_id hsub
  have hcont2 : ContinuousOn (fun v : ℝ => Real.sin v / v ^ 2) (Set.uIcc a b) :=
    ContinuousOn.div Real.continuous_sin.continuousOn (continuousOn_pow 2)
      (fun v hv => pow_ne_zero 2 (hsub v hv))
  have hint1 : IntervalIntegrable (fun v : ℝ => Real.cos v / v) volume a b :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun v : ℝ => Real.sin v / v ^ 2) volume a b :=
    hcont2.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have heq : ∫ v in a..b, Real.cos v / v =
      Real.sin b / b - Real.sin a / a + ∫ v in a..b, Real.sin v / v ^ 2 := by linarith
  rw [heq]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbd_int : |∫ v in a..b, Real.sin v / v ^ 2| ≤ 1 / a - 1 / b := by
    have hle : |∫ v in a..b, Real.sin v / v ^ 2| ≤ ∫ v in a..b, 1 / v ^ 2 := by
      calc |∫ v in a..b, Real.sin v / v ^ 2|
          = ‖∫ v in a..b, Real.sin v / v ^ 2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ v in a..b, ‖Real.sin v / v ^ 2‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ v in a..b, 1 / v ^ 2 := by
            apply intervalIntegral.integral_mono_on hab hint2.norm
              ((ContinuousOn.div continuousOn_const (continuousOn_pow 2)
                (fun v hv => pow_ne_zero 2 (hsub v hv))).intervalIntegrable)
            intro v hv
            rw [Real.norm_eq_abs, abs_div,
              abs_of_pos (sq_pos_of_ne_zero (hsub v (Set.uIcc_of_le hab ▸ hv)))]
            exact div_le_div_of_nonneg_right (Real.abs_sin_le_one v) (sq_nonneg v)
    have hftc2 : ∫ v in a..b, (1 : ℝ) / v ^ 2 = 1 / a - 1 / b := by
      have hd2 : ∀ v ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ => -(1 / x)) (1 / v ^ 2) v := by
        intro v hv
        have hv0 := hsub v hv
        have h1 := (hasDerivAt_const v (-1 : ℝ)).div (hasDerivAt_id v) hv0
        have h2 : (fun x : ℝ => -(1 / x)) = (fun x : ℝ => (-1 : ℝ) / x) := by
          ext x; ring
        rw [h2]
        refine h1.congr_deriv ?_
        simp only [id_eq, zero_mul, mul_one, zero_sub, neg_neg]
      have hi2 : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / v ^ 2) volume a b :=
        (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
          (fun v hv => pow_ne_zero 2 (hsub v hv))).intervalIntegrable
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2
      linarith
    linarith
  have hbd_b : |Real.sin b / b| ≤ 1 / b := by
    rw [abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one b) hb.le
  have hbd_a : |Real.sin a / a| ≤ 1 / a := by
    rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one a) ha.le
  calc |Real.sin b / b - Real.sin a / a + ∫ v in a..b, Real.sin v / v ^ 2|
      ≤ |Real.sin b / b - Real.sin a / a| + |∫ v in a..b, Real.sin v / v ^ 2| := abs_add_le _ _
    _ ≤ (|Real.sin b / b| + |Real.sin a / a|) + (1 / a - 1 / b) := by
        have htri : |Real.sin b / b - Real.sin a / a| ≤ |Real.sin b / b| + |Real.sin a / a| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Real.sin b / b) (-(Real.sin a / a))
        linarith
    _ ≤ (1 / b + 1 / a) + (1 / a - 1 / b) := by linarith
    _ = 2 / a := by ring

/-- Change of variables `∫_a^b cos(t log x)/(x log x) dx = ∫_{t log a}^{t log b} cos(v)/v dv`. -/
lemma integral_cos_log_div_xlogx_eq {a b t : ℝ} (ha : 1 < a) (hab : a ≤ b) (ht : 0 < t) :
    ∫ x in a..b, Real.cos (t * Real.log x) / (x * Real.log x) =
      ∫ v in (t * Real.log a)..(t * Real.log b), Real.cos v / v := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := (Real.hasDerivAt_log hx0).const_mul t
    refine this.congr_deriv ?_
    ring
  have hcont_d : ContinuousOn (fun x : ℝ => t / x) (Set.uIcc a b) :=
    ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by
      rw [Set.uIcc_of_le hab] at hx; linarith [hx.1])
  have hcont_f : ContinuousOn (fun v : ℝ => Real.cos v / v)
      ((fun y : ℝ => t * Real.log y) '' Set.uIcc a b) := by
    apply ContinuousOn.div Real.continuous_cos.continuousOn continuousOn_id
    rintro v ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
    exact (mul_pos ht (Real.log_pos hx1)).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_f
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hx0 : x ≠ 0 := by linarith
  simp only [Function.comp_apply]
  field_simp [ht.ne', hlogx, hx0]

/-- Bound on `∫_a^b cos(t log x)/(x log x) dx` for any `1 < a ≤ b` and `t > 0`. -/
lemma abs_integral_cos_log_div_xlogx_le {a b t : ℝ} (ha : 1 < a) (hab : a ≤ b) (ht : 0 < t) :
    |∫ x in a..b, Real.cos (t * Real.log x) / (x * Real.log x)| ≤
      2 / (t * Real.log a) := by
  rw [integral_cos_log_div_xlogx_eq ha hab ht]
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  exact abs_integral_cos_div_le (mul_pos ht hloga) (mul_le_mul_of_nonneg_left hlogab ht.le)

/-- Uniform bound even when `t * log a` is small. -/
lemma abs_integral_cos_log_div_xlogx_le_log {a b t : ℝ} (ha : 1 < a) (hab : a ≤ b) (ht : 0 < t) :
    |∫ x in a..b, Real.cos (t * Real.log x) / (x * Real.log x)| ≤
      2 + max 0 (Real.log (1 / (t * Real.log a))) := by
  rw [integral_cos_log_div_xlogx_eq ha hab ht]
  set u := t * Real.log a
  set w := t * Real.log b
  have hu : 0 < u := mul_pos ht (Real.log_pos ha)
  have huw : u ≤ w := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hab) ht.le
  by_cases h1 : 1 ≤ u
  · have hbd := abs_integral_cos_div_le hu huw
    have h2 : 2 / u ≤ 2 := by rw [div_le_iff₀ hu]; linarith
    have hnn : 0 ≤ max 0 (Real.log (1 / u)) := le_max_left _ _
    linarith
  · push Not at h1
    by_cases hw1 : w ≤ 1
    · have hcont : ContinuousOn (fun v : ℝ => Real.cos v / v) (Set.uIcc u w) :=
        ContinuousOn.div Real.continuous_cos.continuousOn continuousOn_id (fun v hv => by
          rw [Set.uIcc_of_le huw] at hv; linarith [hv.1])
      have hcont_inv : ContinuousOn (fun v : ℝ => (1 : ℝ) / v) (Set.uIcc u w) :=
        ContinuousOn.div continuousOn_const continuousOn_id (fun v hv => by
          rw [Set.uIcc_of_le huw] at hv; linarith [hv.1])
      have hle : |∫ v in u..w, Real.cos v / v| ≤ ∫ v in u..w, (1 : ℝ) / v := by
        calc |∫ v in u..w, Real.cos v / v|
            = ‖∫ v in u..w, Real.cos v / v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ v in u..w, ‖Real.cos v / v‖ :=
              intervalIntegral.norm_integral_le_integral_norm huw
          _ ≤ ∫ v in u..w, (1 : ℝ) / v := by
              apply intervalIntegral.integral_mono_on huw hcont.intervalIntegrable.norm
                hcont_inv.intervalIntegrable
              intro v hv
              have hvpos : 0 < v := lt_of_lt_of_le hu hv.1
              rw [Real.norm_eq_abs, abs_div, abs_of_pos hvpos]
              exact div_le_div_of_nonneg_right (Real.abs_cos_le_one v) hvpos.le
      have hint_inv : ∫ v in u..w, (1 : ℝ) / v = Real.log (w / u) := by
        simpa [one_div] using integral_inv_of_pos hu (lt_of_lt_of_le hu huw)
      have hlog_le : Real.log (w / u) ≤ Real.log (1 / u) :=
        Real.log_le_log (div_pos (lt_of_lt_of_le hu huw) hu)
          (div_le_div_of_nonneg_right hw1 hu.le)
      have hmax : Real.log (1 / u) ≤ max 0 (Real.log (1 / u)) := le_max_right _ _
      linarith
    · push Not at hw1
      have hcont1 : IntervalIntegrable (fun v : ℝ => Real.cos v / v) volume u 1 :=
        (ContinuousOn.div Real.continuous_cos.continuousOn continuousOn_id (fun v hv => by
          rw [Set.uIcc_of_le h1.le] at hv; simp only [id_eq]; linarith [hv.1])).intervalIntegrable
      have hcont2 : IntervalIntegrable (fun v : ℝ => Real.cos v / v) volume 1 w :=
        (ContinuousOn.div Real.continuous_cos.continuousOn continuousOn_id (fun v hv => by
          rw [Set.uIcc_of_le hw1.le] at hv; simp only [id_eq]; linarith [hv.1])).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hcont1 hcont2).symm
      rw [hsplit]
      have hpart2 : |∫ v in (1 : ℝ)..w, Real.cos v / v| ≤ 2 := by
        simpa using abs_integral_cos_div_le zero_lt_one hw1.le
      have hcont_inv : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / v) volume u 1 :=
        (ContinuousOn.div continuousOn_const continuousOn_id (fun v hv => by
          rw [Set.uIcc_of_le h1.le] at hv; simp only [id_eq]; linarith [hv.1])).intervalIntegrable
      have hpart1 : |∫ v in u..(1 : ℝ), Real.cos v / v| ≤ Real.log (1 / u) := by
        have hle : |∫ v in u..(1 : ℝ), Real.cos v / v| ≤ ∫ v in u..(1 : ℝ), (1 : ℝ) / v := by
          calc |∫ v in u..(1 : ℝ), Real.cos v / v|
              = ‖∫ v in u..(1 : ℝ), Real.cos v / v‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ v in u..(1 : ℝ), ‖Real.cos v / v‖ :=
                intervalIntegral.norm_integral_le_integral_norm h1.le
            _ ≤ ∫ v in u..(1 : ℝ), (1 : ℝ) / v := by
                apply intervalIntegral.integral_mono_on h1.le hcont1.norm hcont_inv
                intro v hv
                have hvpos : 0 < v := lt_of_lt_of_le hu hv.1
                rw [Real.norm_eq_abs, abs_div, abs_of_pos hvpos]
                exact div_le_div_of_nonneg_right (Real.abs_cos_le_one v) hvpos.le
        have hint_inv : ∫ v in u..(1 : ℝ), (1 : ℝ) / v = Real.log (1 / u) := by
          simpa [one_div] using integral_inv_of_pos hu zero_lt_one
        linarith
      have htri := abs_add_le (∫ v in u..(1 : ℝ), Real.cos v / v)
        (∫ v in (1 : ℝ)..w, Real.cos v / v)
      have hmax : Real.log (1 / u) ≤ max 0 (Real.log (1 / u)) := le_max_right _ _
      linarith

/-- Dyadic-in-log bound: `∑_{p ≤ x} √(log p) / p ≤ 12 √(log x)` for `x ≥ 2`. -/
lemma sum_sqrt_log_div_prime_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) ≤
      12 * Real.sqrt (Real.log x) := by
  classical
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := ⌊Real.log (Real.log x / Real.log 2) / Real.log 2⌋₊ + 1
  have hKpos : 1 ≤ K := Nat.le_add_left 1 _
  have h2K : Real.log x / Real.log 2 < (2 : ℝ) ^ K := by
    have h1 : Real.log (Real.log x / Real.log 2) / Real.log 2 < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : Real.log (Real.log x / Real.log 2) < (K : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp h1
    have h3 := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log (div_pos hlogx_pos hlog2_pos)] at h3
    have hpow : Real.exp ((K : ℝ) * Real.log 2) = (2 : ℝ) ^ K := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [hpow] at h3
  let B : ℕ → Finset ℕ := fun k =>
    ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ =>
      Real.log x / (2 : ℝ) ^ (k + 1) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log x / (2 : ℝ) ^ k)
  have hcov : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.range K).biUnion B := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpx : (p : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le hxpos.le)
    have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hpx
    have hex : ∃ k < K, Real.log x / (2 : ℝ) ^ (k + 1) < Real.log (p : ℝ) := by
      refine ⟨K - 1, Nat.sub_lt hKpos zero_lt_one, ?_⟩
      rw [Nat.sub_add_cancel hKpos, div_lt_iff₀ (by positivity)]
      have hmul : Real.log x < (2 : ℝ) ^ K * Real.log 2 := by
        have := (div_lt_iff₀ hlog2_pos).mp h2K
        linarith
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
    set k := Nat.find hex
    have hk_spec : k < K ∧ Real.log x / (2 : ℝ) ^ (k + 1) < Real.log (p : ℝ) := Nat.find_spec hex
    have hk_ub : Real.log (p : ℝ) ≤ Real.log x / (2 : ℝ) ^ k := by
      cases hk : k with
      | zero => simpa using hlogp_le
      | succ k' =>
        by_contra hgt
        push Not at hgt
        have hlt : k' < k := by omega
        have hk'K : k' < K := lt_trans hlt hk_spec.1
        exact Nat.find_min hex hlt ⟨hk'K, hgt⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_spec.1,
      Finset.mem_filter.mpr ⟨hp, hk_spec.2, hk_ub⟩⟩
  have hterm : ∀ k : ℕ,
      ∑ p ∈ B k, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) ≤
        2 * Real.sqrt 2 * ((1 / Real.sqrt 2) ^ k) * Real.sqrt (Real.log x) := by
    intro k
    have hden_pos : 0 < Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1)) :=
      Real.sqrt_pos.mpr (div_pos hlogx_pos (by positivity))
    have hsub_le : ∑ p ∈ B k, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) ≤
        (1 / Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1))) *
          ∑ p ∈ B k, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpF, hlo, _⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpF).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have hsq_le : Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1)) ≤ Real.sqrt (Real.log (p : ℝ)) :=
        Real.sqrt_le_sqrt hlo.le
      have h1 : Real.sqrt (Real.log (p : ℝ)) = Real.log (p : ℝ) / Real.sqrt (Real.log (p : ℝ)) := by
        rw [eq_div_iff (Real.sqrt_pos.mpr hlogp_pos).ne', Real.mul_self_sqrt hlogp_pos.le]
      calc Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)
          = (1 / Real.sqrt (Real.log (p : ℝ))) * (Real.log (p : ℝ) / (p : ℝ)) := by
            nth_rw 1 [h1]; ring
        _ ≤ (1 / Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1))) * (Real.log (p : ℝ) / (p : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (div_nonneg hlogp_pos.le hppos.le)
            exact one_div_le_one_div_of_le hden_pos hsq_le
    set yk : ℝ := Real.exp (Real.log x / (2 : ℝ) ^ k)
    have hyk1 : 1 ≤ yk := Real.one_le_exp (div_nonneg hlogx_pos.le (by positivity))
    have hBsub : B k ⊆ (Finset.Icc 1 ⌊yk⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpF, _, hhi⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpr⟩ := Finset.mem_filter.mp hpF
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_yk : (p : ℝ) ≤ yk := by
        have := Real.exp_le_exp.mpr hhi
        rwa [Real.exp_log hppos] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hp_le_yk⟩, hpr⟩
    have hsum_log : ∑ p ∈ B k, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * (Real.log x / (2 : ℝ) ^ k) := by
      calc ∑ p ∈ B k, Real.log (p : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 ⌊yk⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun p hp _ =>
              div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
                (Nat.cast_nonneg p))
        _ ≤ 2 * Real.log yk := AlpogeAquilaHingeAux.sum_log_div_prime_le_real yk hyk1
        _ = 2 * (Real.log x / (2 : ℝ) ^ k) := by rw [Real.log_exp]
    calc ∑ p ∈ B k, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)
        ≤ (1 / Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1))) * (2 * (Real.log x / (2 : ℝ) ^ k)) :=
          hsub_le.trans (mul_le_mul_of_nonneg_left hsum_log (by positivity))
      _ = 2 * Real.sqrt 2 * ((1 / Real.sqrt 2) ^ k) * Real.sqrt (Real.log x) := by
          have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have hsq_div : Real.sqrt (Real.log x / (2 : ℝ) ^ (k + 1)) =
              Real.sqrt (Real.log x) / (Real.sqrt 2) ^ (k + 1) := by
            rw [Real.sqrt_div hlogx_pos.le, sqrt_two_pow]
          have h2k_eq : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
            rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
          have hlog_eq : Real.log x = Real.sqrt (Real.log x) * Real.sqrt (Real.log x) :=
            (Real.mul_self_sqrt hlogx_pos.le).symm
          rw [hsq_div, one_div_pow, pow_succ, h2k_eq]
          nth_rw 2 [hlog_eq]
          field_simp [hsq2_pos.ne', (Real.sqrt_pos.mpr hlogx_pos).ne']
  have hgeom : ∑ k ∈ Finset.range K, (1 / Real.sqrt 2) ^ k ≤ 4 := by
    have hr : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [geom_sum_eq hr.ne]
    have heq : ((1 / Real.sqrt 2) ^ K - 1) / ((1 / Real.sqrt 2) - 1) =
        (1 - (1 / Real.sqrt 2) ^ K) / (1 - 1 / Real.sqrt 2) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [heq]
    have h1r : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
      have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have : 1 / Real.sqrt 2 ≤ 3 / 4 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        linarith
      linarith
    calc (1 - (1 / Real.sqrt 2) ^ K) / (1 - 1 / Real.sqrt 2)
        ≤ 1 / (1 - 1 / Real.sqrt 2) :=
          div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (by linarith)
      _ ≤ 1 / (1 / 4) := one_div_le_one_div_of_le (by norm_num) h1r
      _ = 4 := by norm_num
  have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.range K).biUnion B, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => by positivity)
    _ ≤ ∑ k ∈ Finset.range K, ∑ p ∈ B k, Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) :=
        sum_biUnion_le_of_nonneg (Finset.range K) B
          (fun p => Real.sqrt (Real.log (p : ℝ)) / (p : ℝ)) (fun p => by positivity)
    _ ≤ ∑ k ∈ Finset.range K, (2 * Real.sqrt 2 * ((1 / Real.sqrt 2) ^ k) * Real.sqrt (Real.log x)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (2 * Real.sqrt 2 * Real.sqrt (Real.log x)) * ∑ k ∈ Finset.range K, (1 / Real.sqrt 2) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (2 * Real.sqrt 2 * Real.sqrt (Real.log x)) * 4 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 12 * Real.sqrt (Real.log x) := by
        nlinarith [Real.sqrt_nonneg (Real.log x)]

/-- Discrete summation by parts on `Ioc a b` for `a < b`. -/
lemma abel_sum_Ioc (S F : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ k ∈ Finset.Ioc a b, (S k - S (k - 1)) * F k =
      S b * F b - S a * F (a + 1) + ∑ k ∈ Finset.Ioc a (b - 1), S k * (F k - F (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m + 1 := ⟨b - a - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.add_sub_cancel]
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have h2 : Finset.Ioc a a = ∅ := by ext x; simp
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]
    ring
  | succ m ih =>
    have hIoc1 : Finset.Ioc a (a + (m + 1) + 1) =
        insert (a + m + 2) (Finset.Ioc a (a + m + 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : a + m + 2 ∉ Finset.Ioc a (a + m + 1) := by
      simp only [Finset.mem_Ioc]; omega
    have hIoc2 : Finset.Ioc a (a + (m + 1) + 1 - 1) =
        insert (a + m + 1) (Finset.Ioc a (a + m + 1 - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot2 : a + m + 1 ∉ Finset.Ioc a (a + m + 1 - 1) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc1, Finset.sum_insert hnot1, ih (by omega), hIoc2, Finset.sum_insert hnot2]
    have hsub1 : a + m + 2 - 1 = a + m + 1 := by omega
    have hadd1 : a + (m + 1) + 1 = a + m + 2 := by omega
    rw [hsub1, hadd1]
    ring

/-- Lipschitz bound on `cos (t * log x)` on `[x, y]`. -/
lemma abs_cos_log_sub_le (t : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |Real.cos (t * Real.log x) - Real.cos (t * Real.log y)| ≤ |t| * (y - x) / x := by
  have h1 : |Real.cos (t * Real.log x) - Real.cos (t * Real.log y)| ≤
      |t * Real.log x - t * Real.log y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (t * Real.log x) (t * Real.log y)
  have h2 : |t * Real.log x - t * Real.log y| = |t| * (Real.log y - Real.log x) := by
    rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy))]
    ring
  have h3 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div (by linarith) (by linarith)]
    calc Real.log (y / x) ≤ y / x - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      _ = (y - x) / x := by field_simp
  calc |Real.cos (t * Real.log x) - Real.cos (t * Real.log y)|
      ≤ |t| * (Real.log y - Real.log x) := h1.trans_eq h2
    _ ≤ |t| * ((y - x) / x) := mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
    _ = |t| * (y - x) / x := by ring

/-- Derivative-based oscillation bound for `cos(t log x)/(x log x)` on `[k-1, k]` (`k ≥ 4`). -/
lemma abs_cos_log_div_xlogx_sub_le (t : ℝ) {k : ℕ} (hk : 4 ≤ k) {x : ℝ}
    (hxlo : (k : ℝ) - 1 ≤ x) (hxhi : x ≤ (k : ℝ)) :
    |Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
      Real.cos (t * Real.log x) / (x * Real.log x)| ≤ (|t| + 2) / ((k : ℝ) - 1) ^ 2 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (3 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hlogx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hx3)
    rwa [Real.log_exp] at h
  have hlogk1 : 1 ≤ Real.log (k : ℝ) :=
    hlogx1.trans (Real.log_le_log (by linarith) hxhi)
  have h1 : |Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)| ≤ |t| / ((k : ℝ) - 1) := by
    have := abs_cos_log_sub_le t (by linarith : (1 : ℝ) ≤ x) hxhi
    rw [abs_sub_comm] at this
    calc |Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)|
        ≤ |t| * ((k : ℝ) - x) / x := this
      _ ≤ |t| * 1 / ((k : ℝ) - 1) := by
          apply div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) (by linarith) hxlo
      _ = |t| / ((k : ℝ) - 1) := by ring
  have h2 : |(1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (x * Real.log x)| ≤
      2 / ((k : ℝ) - 1) ^ 2 := by
    have hxl_le : x * Real.log x ≤ (k : ℝ) * Real.log (k : ℝ) :=
      mul_le_mul hxhi (Real.log_le_log (by linarith) hxhi) (by linarith) (by linarith)
    have hdiff_xl : (k : ℝ) * Real.log (k : ℝ) - x * Real.log x ≤ 2 * Real.log (k : ℝ) := by
      have hlog_diff : Real.log (k : ℝ) - Real.log x ≤ ((k : ℝ) - x) / x := by
        rw [← Real.log_div (by linarith) (by linarith)]
        calc Real.log ((k : ℝ) / x) ≤ (k : ℝ) / x - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
          _ = ((k : ℝ) - x) / x := by field_simp
      have hxl_eq : (k : ℝ) * Real.log (k : ℝ) - x * Real.log x =
          ((k : ℝ) - x) * Real.log (k : ℝ) + x * (Real.log (k : ℝ) - Real.log x) := by ring
      rw [hxl_eq]
      have hx_mul : x * (Real.log (k : ℝ) - Real.log x) ≤ (k : ℝ) - x := by
        calc x * (Real.log (k : ℝ) - Real.log x) ≤ x * (((k : ℝ) - x) / x) :=
              mul_le_mul_of_nonneg_left hlog_diff (by linarith)
          _ = (k : ℝ) - x := by field_simp
      have hkx1 : (k : ℝ) - x ≤ 1 := by linarith
      nlinarith only [hx_mul, hkx1, hlogk1]
    have hpos1 : 0 < (k : ℝ) * Real.log (k : ℝ) := by positivity
    have hpos2 : 0 < x * Real.log x := by positivity
    have hsub_eq : (1 : ℝ) / (x * Real.log x) - 1 / ((k : ℝ) * Real.log (k : ℝ)) =
        ((k : ℝ) * Real.log (k : ℝ) - x * Real.log x) /
          ((x * Real.log x) * ((k : ℝ) * Real.log (k : ℝ))) := by
      field_simp
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hpos2 hxl_le)),
      hsub_eq]
    have hden_ge : ((k : ℝ) - 1) ^ 2 * Real.log (k : ℝ) ≤
        (x * Real.log x) * ((k : ℝ) * Real.log (k : ℝ)) := by
      have hsq : ((k : ℝ) - 1) ^ 2 ≤ x * (k : ℝ) := by nlinarith only [hk1, hxlo, hk4]
      have hxlog_ge : x ≤ x * Real.log x := by nlinarith only [hx3, hlogx1]
      have h1' : x * (k : ℝ) ≤ (x * Real.log x) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hxlog_ge (by linarith)
      have h2' : ((k : ℝ) - 1) ^ 2 * Real.log (k : ℝ) ≤
          ((x * Real.log x) * (k : ℝ)) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right (hsq.trans h1') (by linarith)
      linarith only [h2']
    calc ((k : ℝ) * Real.log (k : ℝ) - x * Real.log x) /
          ((x * Real.log x) * ((k : ℝ) * Real.log (k : ℝ)))
        ≤ (2 * Real.log (k : ℝ)) / (((k : ℝ) - 1) ^ 2 * Real.log (k : ℝ)) :=
          div_le_div₀ (by positivity) hdiff_xl (by positivity) hden_ge
      _ = 2 / ((k : ℝ) - 1) ^ 2 := by
          have hlk0 : Real.log (k : ℝ) ≠ 0 := by linarith
          field_simp [hlk0]
  have hsplit : Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
      Real.cos (t * Real.log x) / (x * Real.log x) =
      (Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)) / ((k : ℝ) * Real.log (k : ℝ)) +
      Real.cos (t * Real.log x) *
        (1 / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (x * Real.log x)) := by ring
  rw [hsplit]
  have hpart1 : |(Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)) /
      ((k : ℝ) * Real.log (k : ℝ))| ≤ |t| / ((k : ℝ) - 1) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) * Real.log (k : ℝ))]
    have hden : (k : ℝ) - 1 ≤ (k : ℝ) * Real.log (k : ℝ) := by nlinarith only [hk4, hlogk1]
    calc |Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)| / ((k : ℝ) * Real.log (k : ℝ))
        ≤ (|t| / ((k : ℝ) - 1)) / ((k : ℝ) - 1) :=
          div_le_div₀ (by positivity) h1 (by linarith) hden
      _ = |t| / ((k : ℝ) - 1) ^ 2 := by rw [div_div, sq]
  have hpart2 : |Real.cos (t * Real.log x) *
      (1 / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (x * Real.log x))| ≤ 2 / ((k : ℝ) - 1) ^ 2 := by
    rw [abs_mul]
    calc |Real.cos (t * Real.log x)| * |1 / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (x * Real.log x)|
        ≤ 1 * (2 / ((k : ℝ) - 1) ^ 2) :=
          mul_le_mul (Real.abs_cos_le_one _) h2 (abs_nonneg _) zero_le_one
      _ = 2 / ((k : ℝ) - 1) ^ 2 := one_mul _
  calc |(Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log x)) / ((k : ℝ) * Real.log (k : ℝ)) +
        Real.cos (t * Real.log x) * (1 / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (x * Real.log x))|
      ≤ _ + _ := abs_add_le _ _
    _ ≤ |t| / ((k : ℝ) - 1) ^ 2 + 2 / ((k : ℝ) - 1) ^ 2 := by exact add_le_add hpart1 hpart2
    _ = (|t| + 2) / ((k : ℝ) - 1) ^ 2 := by ring

/-- Telescoping bound `∑_{k=a+1}^b 1 / (k - 1)^2 ≤ 1` for `a ≥ 3`. -/
lemma sum_inv_pred_sq_le {a b : ℕ} (ha : 3 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 := by
  have hterm : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
    intro k hk
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
      have : a < k := (Finset.mem_Ioc.mp hk).1
      exact_mod_cast (by omega : 4 ≤ k)
    have hdiff : (1 : ℝ) / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) =
        1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
      have h1 : (k : ℝ) - 2 ≠ 0 := by linarith
      have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith only [hk4]) (by nlinarith only [hk4])
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) - 1) ^ 2
      ≤ ∑ k ∈ Finset.Ioc a b, (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) := Finset.sum_le_sum hterm
    _ ≤ 1 := by
        by_cases hab : a < b
        · obtain ⟨m, rfl⟩ : ∃ m, b = a + m + 1 := ⟨b - a - 1, by omega⟩
          have htele : ∀ n : ℕ,
              ∑ k ∈ Finset.Ioc a (a + n + 1), (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
                1 / ((a : ℝ) - 1) - 1 / (((a + n + 1 : ℕ) : ℝ) - 1) := by
            intro n
            induction n with
            | zero =>
              have h1 : Finset.Ioc a (a + 0 + 1) = {a + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [h1, Finset.sum_singleton]
              push_cast; ring
            | succ n ih =>
              have hIoc : Finset.Ioc a (a + (n + 1) + 1) =
                  insert (a + n + 2) (Finset.Ioc a (a + n + 1)) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnot : a + n + 2 ∉ Finset.Ioc a (a + n + 1) := by
                simp only [Finset.mem_Ioc]; omega
              rw [hIoc, Finset.sum_insert hnot, ih]
              push_cast; ring
          rw [htele m]
          have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have h1 : 1 / ((a : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have h2 : 0 ≤ 1 / (((a + m + 1 : ℕ) : ℝ) - 1) := by
            apply one_div_nonneg.mpr
            have : (4 : ℝ) ≤ ((a + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ a + m + 1)
            linarith
          linarith
        · have hemp : Finset.Ioc a b = ∅ := by
            ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty]; norm_num

private lemma intervalIntegrable_cos_log_div (t : ℝ) {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun x : ℝ => Real.cos (t * Real.log x) / (x * Real.log x)) volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · exact Real.continuous_cos.continuousOn.comp
      (continuousOn_const.mul (Real.continuousOn_log.mono (fun x hx => by
        rw [Set.uIcc_of_le huv] at hx
        have : (3 : ℝ) ≤ x := le_trans hu hx.1
        exact ne_of_gt (by linarith))))
      (fun _ _ => Set.mem_univ _)
  · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun x hx => by
      rw [Set.uIcc_of_le huv] at hx
      have : (3 : ℝ) ≤ x := le_trans hu hx.1
      exact ne_of_gt (by linarith)))
  · intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx3 : (3 : ℝ) ≤ x := le_trans hu hx.1
    exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'

private lemma intervalIntegrable_inv_xlogx {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (x * Real.log x)) volume u v := by
  have h := intervalIntegrable_cos_log_div 0 hu huv
  simpa using h

/-- Comparison between `∑_{k=a+1}^b cos(t log k)/(k log k)` and `∫_a^b cos(t log x)/(x log x) dx`. -/
lemma abs_sum_cos_log_div_klogk_sub_integral (t : ℝ) {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    |(∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) -
      ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| ≤ |t| + 2 := by
  have hint_eq : ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x) =
      ∑ k ∈ Finset.Ioc a b,
        ∫ x in ((k : ℝ) - 1)..(k : ℝ), Real.cos (t * Real.log x) / (x * Real.log x) := by
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    induction m with
    | zero =>
      simp only [Nat.add_zero, intervalIntegral.integral_same]
      have hemp : Finset.Ioc a a = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty]
    | succ m ih =>
      have hIoc : Finset.Ioc a (a + (m + 1)) = insert (a + m + 1) (Finset.Ioc a (a + m)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : a + m + 1 ∉ Finset.Ioc a (a + m) := by simp
      rw [hIoc, Finset.sum_insert hnot, ← ih (by omega)]
      have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have ham : (a : ℝ) ≤ ((a + m : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ a + m)
      have hstep : (((a + m + 1 : ℕ) : ℝ) - 1) = ((a + m : ℕ) : ℝ) := by push_cast; ring
      have heq_add : a + (m + 1) = a + m + 1 := by omega
      rw [hstep, heq_add]
      rw [add_comm (∫ x in ((a + m : ℕ) : ℝ)..((a + m + 1 : ℕ) : ℝ),
        Real.cos (t * Real.log x) / (x * Real.log x))]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cos_log_div t ha3 ham)
        (intervalIntegrable_cos_log_div t (by linarith)
          (by exact_mod_cast (by omega : a + m ≤ a + m + 1) :
            ((a + m : ℕ) : ℝ) ≤ ((a + m + 1 : ℕ) : ℝ)))).symm
  rw [hint_eq, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.Ioc a b,
        (Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
          ∫ x in ((k : ℝ) - 1)..(k : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))|
      ≤ ∑ k ∈ Finset.Ioc a b,
        |Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
          ∫ x in ((k : ℝ) - 1)..(k : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc a b, (|t| + 2) / ((k : ℝ) - 1) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hk3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          linarith
        have hc_eq : Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) =
            ∫ _x in ((k : ℝ) - 1)..(k : ℝ),
              Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) := by simp
        have hcont := intervalIntegrable_cos_log_div t hk3 (by linarith : (k : ℝ) - 1 ≤ (k : ℝ))
        rw [hc_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hcont]
        calc |∫ x in ((k : ℝ) - 1)..(k : ℝ),
              (Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
                Real.cos (t * Real.log x) / (x * Real.log x))|
            = ‖∫ x in ((k : ℝ) - 1)..(k : ℝ),
              (Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
                Real.cos (t * Real.log x) / (x * Real.log x))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in ((k : ℝ) - 1)..(k : ℝ),
              ‖Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) -
                Real.cos (t * Real.log x) / (x * Real.log x)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _x in ((k : ℝ) - 1)..(k : ℝ), (|t| + 2) / ((k : ℝ) - 1) ^ 2 := by
              apply intervalIntegral.integral_mono_on (by linarith)
                (intervalIntegrable_const.sub hcont).norm intervalIntegrable_const
              intro x hx
              rw [Real.norm_eq_abs]
              exact abs_cos_log_div_xlogx_sub_le t hk4 hx.1 hx.2
          _ = (|t| + 2) / ((k : ℝ) - 1) ^ 2 := by simp
    _ = (|t| + 2) * ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (|t| + 2) * 1 := mul_le_mul_of_nonneg_left (sum_inv_pred_sq_le ha) (by positivity)
    _ = |t| + 2 := mul_one _

private lemma integral_inv_xlogx_unit {k : ℕ} (hk : 4 ≤ k) :
    ∫ x in ((k : ℝ) - 1)..(k : ℝ), (1 : ℝ) / (x * Real.log x) =
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1)) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : ∀ x ∈ Set.uIcc ((k : ℝ) - 1) (k : ℝ),
      HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 := (Real.hasDerivAt_log hlogx).comp x (Real.hasDerivAt_log hx0)
    refine h1.congr_deriv ?_
    field_simp [hx0, hlogx]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_inv_xlogx (by linarith) (by linarith))

/-- Elementary bound `∑_{k=a+1}^b 1 / (k * log k) ≤ log(log b) + 2` for `3 ≤ a ≤ b`. -/
lemma sum_inv_klogk_le {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (b : ℝ)) + 2 := by
  have hterm : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
        Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1)) := by
    intro k hk
    have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    rw [← integral_inv_xlogx_unit hk4]
    have hc_eq : (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) =
        ∫ _x in ((k : ℝ) - 1)..(k : ℝ), (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by simp
    rw [hc_eq]
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_inv_xlogx (by linarith) (by linarith))
    intro x hx
    have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
      (mul_le_mul hx.2 (Real.log_le_log (by linarith) hx.2) (Real.log_nonneg (by linarith)) (by linarith))
  have htele : ∑ k ∈ Finset.Ioc a b,
      (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1))) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    clear hterm
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    induction m with
    | zero =>
      have hemp : Finset.Ioc a a = ∅ := by ext x; simp
      rw [Nat.add_zero, hemp, Finset.sum_empty, sub_self]
    | succ m ih =>
      have hIoc : Finset.Ioc a (a + (m + 1)) = insert (a + m + 1) (Finset.Ioc a (a + m)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : a + m + 1 ∉ Finset.Ioc a (a + m) := by simp
      rw [hIoc, Finset.sum_insert hnot, ih (by omega)]
      have hstep : (((a + m + 1 : ℕ) : ℝ) - 1) = ((a + m : ℕ) : ℝ) := by push_cast; ring
      have hstep2 : ((a + (m + 1) : ℕ) : ℝ) = ((a + m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hstep, hstep2]; ring
  have hloga_ge1 : 1 ≤ Real.log (a : ℝ) := by
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h := Real.log_le_log (Real.exp_pos 1)
      (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) ha3)
    rwa [Real.log_exp] at h
  have hll_a : 0 ≤ Real.log (Real.log (a : ℝ)) := Real.log_nonneg hloga_ge1
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
      ≤ ∑ k ∈ Finset.Ioc a b, (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1))) :=
        Finset.sum_le_sum hterm
    _ = Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := htele
    _ ≤ Real.log (Real.log (b : ℝ)) + 2 := by linarith

/-- Mertens' second theorem with `Nat.decidablePrime` filter instance. -/
private lemma mertens_rec_bound :
    ∃ M C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      |(∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (k : ℝ)) + M)| ≤ C / Real.log (k : ℝ) := by
  obtain ⟨M, _, C, hC, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  refine ⟨M, C, hC, fun k hk => ?_⟩
  have h := (hMert k hk).2.1
  have hfeq : @Finset.filter ℕ Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a)) (Finset.Icc 2 k) =
      (Finset.Icc 2 k).filter Nat.Prime := by
    ext p; simp
  simpa only [hfeq] using h

/-- Bound on `∑_{a < p ≤ b} cos(t log p)/p` via Mertens' second theorem (`Mertens1874ThreePrimeTheorems`). -/
lemma cos_prime_sum_mertens_le :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ (a b : ℕ) (t : ℝ), 3 ≤ a → a < b → 0 < t →
      |(∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
        ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| ≤
        C_M * (1 + t * (Real.log (Real.log (b : ℝ)) + 2)) := by
  classical
  obtain ⟨M, C, hC, hMert⟩ := mertens_rec_bound
  refine ⟨2 * C + 4, by linarith, ?_⟩
  intro a b t ha hab ht
  let S : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  let R : ℕ → ℝ := fun k => S k - (Real.log (Real.log (k : ℝ)) + M)
  let F : ℕ → ℝ := fun k => Real.cos (t * Real.log (k : ℝ))
  have hSdiff : ∀ k ∈ Finset.Ioc a b,
      S k - S (k - 1) = if k.Prime then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
    simp only [S, Finset.sum_filter, hIcc, Finset.sum_insert hnot]
    ring
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc a b, (S k - S (k - 1)) * F k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hSdiff k hk]
    split_ifs <;> simp [F, div_eq_mul_inv, mul_comm]
  have hsplit : ∑ k ∈ Finset.Ioc a b, (S k - S (k - 1)) * F k =
      (∑ k ∈ Finset.Ioc a b, (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) +
      (∑ k ∈ Finset.Ioc a b, (R k - R (k - 1)) * F k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [R]; ring
  have hmain_cmp :
      |(∑ k ∈ Finset.Ioc a b,
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) -
        ∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Ioc a b,
          ((Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k -
            F k / ((k : ℝ) * Real.log (k : ℝ)))|
        ≤ ∑ k ∈ Finset.Ioc a b,
          |(Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) -
            1 / ((k : ℝ) * Real.log (k : ℝ))) * F k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          have : (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k -
              F k / ((k : ℝ) * Real.log (k : ℝ)) =
              (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) -
                1 / ((k : ℝ) * Real.log (k : ℝ))) * F k := by ring
          rw [this]
      _ ≤ ∑ k ∈ Finset.Ioc a b, (2 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
          rw [hkm1, abs_mul]
          have hcos1 : |F k| ≤ 1 := Real.abs_cos_le_one _
          have hint := integral_inv_xlogx_unit hk4
          have hdiff_nn : 0 ≤ Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1)) -
              1 / ((k : ℝ) * Real.log (k : ℝ)) := by
            rw [← hint]
            have hc_eq : (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) =
                ∫ _x in ((k : ℝ) - 1)..(k : ℝ), (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by simp
            rw [sub_nonneg, hc_eq]
            apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (intervalIntegrable_inv_xlogx (by linarith) (by linarith))
            intro x hx
            have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
            exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
              (mul_le_mul hx.2 (Real.log_le_log (by linarith) hx.2)
                (Real.log_nonneg (by linarith)) (by linarith))
          have hdiff_le : Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1)) -
              1 / ((k : ℝ) * Real.log (k : ℝ)) ≤ 2 / ((k : ℝ) - 1) ^ 2 := by
            rw [← hint]
            have hle_top : ∫ x in ((k : ℝ) - 1)..(k : ℝ), (1 : ℝ) / (x * Real.log x) ≤
                1 / (((k : ℝ) - 1) * Real.log ((k : ℝ) - 1)) := by
              have hc_eq : (1 : ℝ) / (((k : ℝ) - 1) * Real.log ((k : ℝ) - 1)) =
                  ∫ _x in ((k : ℝ) - 1)..(k : ℝ),
                    (1 : ℝ) / (((k : ℝ) - 1) * Real.log ((k : ℝ) - 1)) := by simp
              rw [hc_eq]
              apply intervalIntegral.integral_mono_on (by linarith)
                (intervalIntegrable_inv_xlogx (by linarith) (by linarith)) intervalIntegrable_const
              intro x hx
              have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
              exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
                (mul_le_mul hx.1 (Real.log_le_log (by linarith) hx.1)
                  (Real.log_nonneg (by linarith)) (by linarith))
            have hcmp := abs_cos_log_div_xlogx_sub_le 0 hk4 (le_refl ((k : ℝ) - 1)) (by linarith)
            simp only [zero_mul, Real.cos_zero, abs_zero, zero_add] at hcmp
            rw [abs_sub_comm] at hcmp
            have hnn2 : 0 ≤ 1 / (((k : ℝ) - 1) * Real.log ((k : ℝ) - 1)) -
                1 / ((k : ℝ) * Real.log (k : ℝ)) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le
                (mul_pos (by linarith) (Real.log_pos (by linarith)))
                (mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
                  (Real.log_nonneg (by linarith)) (by linarith)))
            rw [abs_of_nonneg hnn2] at hcmp
            linarith
          rw [abs_of_nonneg hdiff_nn]
          calc (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k : ℝ) - 1)) -
                1 / ((k : ℝ) * Real.log (k : ℝ))) * |F k|
              ≤ (2 / ((k : ℝ) - 1) ^ 2) * 1 :=
                mul_le_mul hdiff_le hcos1 (abs_nonneg _) (by positivity)
            _ = 2 / ((k : ℝ) - 1) ^ 2 := mul_one _
      _ = 2 * ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (sum_inv_pred_sq_le ha) (by norm_num)
      _ = 2 := mul_one _
  have hR_bd : ∀ k : ℕ, 3 ≤ k → |R k| ≤ C / Real.log (k : ℝ) := by
    intro k hk
    exact hMert k hk
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3))
    rwa [Real.log_exp] at h
  have hR_sum : |∑ k ∈ Finset.Ioc a b, (R k - R (k - 1)) * F k| ≤
      2 * C + C * t * (Real.log (Real.log (b : ℝ)) + 2) := by
    rw [abel_sum_Ioc R F hab]
    have hRb : |R b * F b| ≤ C := by
      rw [abs_mul]
      have h1 := hR_bd b (by omega)
      have hlogb : 1 ≤ Real.log (b : ℝ) :=
        hlog3_ge1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ b)))
      calc |R b| * |F b| ≤ (C / Real.log (b : ℝ)) * 1 :=
            mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ C / 1 := by rw [mul_one]; exact div_le_div_of_nonneg_left hC.le zero_lt_one hlogb
        _ = C := div_one C
    have hRa : |R a * F (a + 1)| ≤ C := by
      rw [abs_mul]
      have h1 := hR_bd a ha
      have hloga : 1 ≤ Real.log (a : ℝ) :=
        hlog3_ge1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
      calc |R a| * |F (a + 1)| ≤ (C / Real.log (a : ℝ)) * 1 :=
            mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ C / 1 := by rw [mul_one]; exact div_le_div_of_nonneg_left hC.le zero_lt_one hloga
        _ = C := div_one C
    have hmid : |∑ k ∈ Finset.Ioc a (b - 1), R k * (F k - F (k + 1))| ≤
        C * t * (Real.log (Real.log (b : ℝ)) + 2) := by
      calc |∑ k ∈ Finset.Ioc a (b - 1), R k * (F k - F (k + 1))|
          ≤ ∑ k ∈ Finset.Ioc a (b - 1), |R k * (F k - F (k + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc a (b - 1), (C * t) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            rw [abs_mul]
            have h1 := hR_bd k (by omega)
            have h2 : |F k - F (k + 1)| ≤ t / (k : ℝ) := by
              have h := abs_cos_log_sub_le t (x := (k : ℝ)) (y := ((k + 1 : ℕ) : ℝ))
                (by exact_mod_cast (by omega : 1 ≤ k))
                (by exact_mod_cast (by omega : k ≤ k + 1))
              rw [abs_of_pos ht] at h
              have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
              simpa [F, hsub] using h
            calc |R k| * |F k - F (k + 1)|
                ≤ (C / Real.log (k : ℝ)) * (t / (k : ℝ)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = (C * t) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by ring
        _ = (C * t) * ∑ k ∈ Finset.Ioc a (b - 1), (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (C * t) * ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega))
            intro k hk _
            have hk4 : 4 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k)
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
        _ ≤ (C * t) * (Real.log (Real.log (b : ℝ)) + 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_klogk_le ha hab.le) (by positivity)
    have htri1 := abs_add_le (R b * F b - R a * F (a + 1))
      (∑ k ∈ Finset.Ioc a (b - 1), R k * (F k - F (k + 1)))
    have htri2 : |R b * F b - R a * F (a + 1)| ≤ |R b * F b| + |R a * F (a + 1)| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (R b * F b) (-(R a * F (a + 1)))
    linarith only [htri1, htri2, hRb, hRa, hmid]
  have hint_cmp := abs_sum_cos_log_div_klogk_sub_integral t ha hab.le
  rw [abs_of_pos ht] at hint_cmp
  rw [hsum_eq, hsplit]
  have hll_nn : 0 ≤ Real.log (Real.log (b : ℝ)) := by
    apply Real.log_nonneg
    exact hlog3_ge1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ b)))
  have hdecomp :
      ((∑ k ∈ Finset.Ioc a b,
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) +
        ∑ k ∈ Finset.Ioc a b, (R k - R (k - 1)) * F k) -
      ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x) =
      ((∑ k ∈ Finset.Ioc a b,
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) -
        ∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) +
      ((∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) -
        ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)) +
      ∑ k ∈ Finset.Ioc a b, (R k - R (k - 1)) * F k := by ring
  rw [hdecomp]
  have htriA := abs_add_le
    (((∑ k ∈ Finset.Ioc a b,
        (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) -
      ∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) +
    ((∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) -
      ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)))
    (∑ k ∈ Finset.Ioc a b, (R k - R (k - 1)) * F k)
  have htriB := abs_add_le
    ((∑ k ∈ Finset.Ioc a b,
        (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) * F k) -
      ∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)))
    ((∑ k ∈ Finset.Ioc a b, Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))) -
      ∫ x in (a : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
  have htll : t ≤ 4 * t * (Real.log (Real.log (b : ℝ)) + 2) := by
    nlinarith only [ht, hll_nn]
  have hCt : C * t * (Real.log (Real.log (b : ℝ)) + 2) ≤
      2 * C * t * (Real.log (Real.log (b : ℝ)) + 2) := by
    have hprod : 0 ≤ t * (Real.log (Real.log (b : ℝ)) + 2) := by nlinarith only [ht, hll_nn]
    nlinarith only [hC, hprod]
  have hrhs : (2 * C + 4) * (1 + t * (Real.log (Real.log (b : ℝ)) + 2)) =
      2 * C + 4 + 2 * C * t * (Real.log (Real.log (b : ℝ)) + 2) +
      4 * t * (Real.log (Real.log (b : ℝ)) + 2) := by ring
  linarith only [htriA, htriB, hmain_cmp, hint_cmp, hR_sum, htll, hCt, hrhs]

/-- Bound on `∑_{X₁ < p ≤ b} cos(t log p)/p` via Mathlib's PNT (`Chebyshev.tendsto_theta_div_atTop`). -/
lemma cos_prime_sum_pnt_le {ε : ℝ} (hε : 0 < ε) :
    ∃ X₁ : ℕ, 16 ≤ X₁ ∧ ∀ (b : ℕ) (t : ℝ), X₁ < b → 0 < t →
      |(∑ p ∈ (Finset.Ioc X₁ b).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
        ∫ x in (X₁ : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| ≤
        (2 * ε * (t + 2)) * (Real.log (Real.log (b : ℝ)) + 2) + (t + 2) + 2 * ε := by
  classical
  have htend := Chebyshev.tendsto_theta_div_atTop
  obtain ⟨X₀, hX₀'⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hX₀ : ∀ x : ℝ, X₀ ≤ x → |Chebyshev.theta x / x - 1| < ε := fun x hx => by
    simpa [Real.dist_eq] using hX₀' x hx
  set X₁ : ℕ := max 16 (Nat.ceil X₀ + 1)
  have hX₁16 : 16 ≤ X₁ := le_max_left _ _
  have hθ_bd : ∀ k : ℕ, X₁ ≤ k → |Chebyshev.theta (k : ℝ) - (k : ℝ)| ≤ ε * (k : ℝ) := by
    intro k hk
    have hk_ge : X₀ ≤ (k : ℝ) := by
      have h1 : (Nat.ceil X₀ + 1 : ℕ) ≤ X₁ := le_max_right _ _
      have h2 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
      have h3 : ((Nat.ceil X₀ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil X₀ ≤ k)
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlt := hX₀ (k : ℝ) hk_ge
    have hmul : |Chebyshev.theta (k : ℝ) - (k : ℝ)| =
        |Chebyshev.theta (k : ℝ) / (k : ℝ) - 1| * (k : ℝ) := by
      rw [show Chebyshev.theta (k : ℝ) - (k : ℝ) =
        (Chebyshev.theta (k : ℝ) / (k : ℝ) - 1) * (k : ℝ) by
          rw [sub_mul, div_mul_cancel₀ _ hkpos.ne', one_mul],
        abs_mul, abs_of_pos hkpos]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hlt.le hkpos.le
  refine ⟨X₁, hX₁16, ?_⟩
  intro b t hb ht
  let Θ : ℕ → ℝ := fun k => Chebyshev.theta (k : ℝ)
  let E : ℕ → ℝ := fun k => Θ k - (k : ℝ)
  let H : ℕ → ℝ := fun k => Real.cos (t * Real.log (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ))
  have hΘdiff : ∀ k ∈ Finset.Ioc X₁ b,
      Θ k - Θ (k - 1) = if k.Prime then Real.log (k : ℝ) else 0 := by
    intro k hk
    have hk17 : 17 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    simp only [Θ, Chebyshev.theta, Nat.floor_natCast]
    have hIoc : Finset.Ioc 0 k = insert k (Finset.Ioc 0 (k - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ioc 0 (k - 1) := by simp
    simp only [Finset.sum_filter, hIoc, Finset.sum_insert hnot]
    ring
  have hsum_eq : ∑ p ∈ (Finset.Ioc X₁ b).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc X₁ b, (Θ k - Θ (k - 1)) * H k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hΘdiff k hk]
    have hkpos : (1 : ℝ) < (k : ℝ) := by
      have := (Finset.mem_Ioc.mp hk).1
      exact_mod_cast (by omega : 1 < k)
    have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hkpos).ne'
    split_ifs
    · simp only [H]; field_simp [hlogk]
    · simp
  have hsplit : ∑ k ∈ Finset.Ioc X₁ b, (Θ k - Θ (k - 1)) * H k =
      (∑ k ∈ Finset.Ioc X₁ b, H k) + ∑ k ∈ Finset.Ioc X₁ b, (E k - E (k - 1)) * H k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    simp only [E, hkm1]; ring
  have hE_sum : |∑ k ∈ Finset.Ioc X₁ b, (E k - E (k - 1)) * H k| ≤
      2 * ε + (2 * ε * (t + 2)) * (Real.log (Real.log (b : ℝ)) + 2) := by
    rw [abel_sum_Ioc E H hb]
    have hlog16 : 1 ≤ Real.log (16 : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 16))
      rwa [Real.log_exp] at h
    have hEb : |E b * H b| ≤ ε := by
      rw [abs_mul]
      have h1 : |E b| ≤ ε * (b : ℝ) := hθ_bd b hb.le
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hlogb : 1 ≤ Real.log (b : ℝ) :=
        hlog16.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ b)))
      have hH : |H b| ≤ 1 / (b : ℝ) := by
        simp only [H, abs_div, abs_of_pos (mul_pos hbpos (by linarith))]
        exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hbpos (by nlinarith)
      calc |E b| * |H b| ≤ (ε * (b : ℝ)) * (1 / (b : ℝ)) :=
            mul_le_mul h1 hH (abs_nonneg _) (by positivity)
        _ = ε := by field_simp [hbpos.ne']
    have hEX : |E X₁ * H (X₁ + 1)| ≤ ε := by
      rw [abs_mul]
      have h1 : |E X₁| ≤ ε * (X₁ : ℝ) := hθ_bd X₁ le_rfl
      have hXpos : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : 0 < X₁)
      have hlogX : 1 ≤ Real.log ((X₁ + 1 : ℕ) : ℝ) :=
        hlog16.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ X₁ + 1)))
      have hH : |H (X₁ + 1)| ≤ 1 / (X₁ : ℝ) := by
        simp only [H, abs_div]
        have hX1pos : (0 : ℝ) < ((X₁ + 1 : ℕ) : ℝ) := by positivity
        rw [abs_of_pos (mul_pos hX1pos (by linarith))]
        have hle : (X₁ : ℝ) ≤ ((X₁ + 1 : ℕ) : ℝ) * Real.log ((X₁ + 1 : ℕ) : ℝ) := by
          have : (X₁ : ℝ) ≤ ((X₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ X₁
          nlinarith
        exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hXpos hle
      calc |E X₁| * |H (X₁ + 1)| ≤ (ε * (X₁ : ℝ)) * (1 / (X₁ : ℝ)) :=
            mul_le_mul h1 hH (abs_nonneg _) (by positivity)
        _ = ε := by field_simp [hXpos.ne']
    have hmid : |∑ k ∈ Finset.Ioc X₁ (b - 1), E k * (H k - H (k + 1))| ≤
        (2 * ε * (t + 2)) * (Real.log (Real.log (b : ℝ)) + 2) := by
      calc |∑ k ∈ Finset.Ioc X₁ (b - 1), E k * (H k - H (k + 1))|
          ≤ ∑ k ∈ Finset.Ioc X₁ (b - 1), |E k * (H k - H (k + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ioc X₁ (b - 1), (2 * ε * (t + 2)) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkX : X₁ ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            have hk16 : 16 ≤ k := by omega
            have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
            have hlogk1 : 1 ≤ Real.log (k : ℝ) :=
              hlog16.trans (Real.log_le_log (by norm_num) hkR)
            rw [abs_mul]
            have h1 : |E k| ≤ ε * (k : ℝ) := hθ_bd k hkX
            have hHdiff : |H k - H (k + 1)| ≤ 2 * (t + 2) / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
              have hsplitH : H k - H (k + 1) =
                  (Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))) /
                    ((k : ℝ) * Real.log (k : ℝ)) +
                  Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ)) *
                    (1 / ((k : ℝ) * Real.log (k : ℝ)) -
                      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
                simp only [H]; ring
              rw [hsplitH]
              have hA : |(Real.cos (t * Real.log (k : ℝ)) -
                  Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))) / ((k : ℝ) * Real.log (k : ℝ))| ≤
                  t / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
                have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
                have hlk_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
                rw [abs_div, abs_of_pos (mul_pos hk_pos hlk_pos)]
                have hc := abs_cos_log_sub_le t (x := (k : ℝ)) (y := ((k + 1 : ℕ) : ℝ))
                  (by linarith : (1 : ℝ) ≤ (k : ℝ)) (by exact_mod_cast Nat.le_succ k)
                rw [abs_of_pos ht] at hc
                have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
                have hc' : |Real.cos (t * Real.log (k : ℝ)) -
                    Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))| ≤ t / (k : ℝ) := by
                  simpa [hsub] using hc
                calc |Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))| /
                      ((k : ℝ) * Real.log (k : ℝ))
                    ≤ (t / (k : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)) :=
                      div_le_div_of_nonneg_right hc' (by positivity)
                  _ = t / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by ring
              have hB : |Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ)) *
                  (1 / ((k : ℝ) * Real.log (k : ℝ)) -
                    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))| ≤
                  2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
                rw [abs_mul]
                have hpos1 : 0 < (k : ℝ) * Real.log (k : ℝ) := by positivity
                have hlogk1_ge : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
                  hlogk1.trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ k))
                have hpos2 : 0 < ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
                  mul_pos (by positivity) (by linarith)
                have hle : (k : ℝ) * Real.log (k : ℝ) ≤
                    ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
                  mul_le_mul (by exact_mod_cast Nat.le_succ k)
                    (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ k))
                    (by linarith) (by positivity)
                have hsub : 1 / ((k : ℝ) * Real.log (k : ℝ)) -
                    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) =
                    (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
                      (((k : ℝ) * Real.log (k : ℝ)) * (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
                  field_simp
                have hdiff_num : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) -
                    (k : ℝ) * Real.log (k : ℝ) ≤ 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
                  have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
                    rw [← Real.log_div (by positivity) (by linarith)]
                    calc Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
                        ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
                          Real.log_le_sub_one_of_pos (div_pos (by positivity) (by linarith))
                      _ = 1 / (k : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
                  have heq : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) =
                      Real.log ((k + 1 : ℕ) : ℝ) +
                        (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
                    rw [Nat.cast_add, Nat.cast_one]; ring
                  rw [heq]
                  have hk_mul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
                    calc (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
                        ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_step (by linarith)
                      _ = 1 := by field_simp
                  linarith
                have hden_ge : ((k : ℝ) ^ 2 * Real.log (k : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ) ≤
                    ((k : ℝ) * Real.log (k : ℝ)) * (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
                  have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                  have : ((k : ℝ) ^ 2 * Real.log (k : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ) =
                      ((k : ℝ) * Real.log (k : ℝ)) * ((k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by ring
                  rw [this]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hkk1 (by linarith)) hpos1.le
                have hfrac : |1 / ((k : ℝ) * Real.log (k : ℝ)) -
                    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))| ≤
                    2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
                  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hle)), hsub]
                  have hlk1_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := by linarith
                  calc (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
                        (((k : ℝ) * Real.log (k : ℝ)) * (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))
                      ≤ (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
                        (((k : ℝ) ^ 2 * Real.log (k : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ)) :=
                        div_le_div₀ (by positivity) hdiff_num (by positivity) hden_ge
                    _ = 2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by field_simp [hlk1_ne]
                calc |Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))| *
                      |1 / ((k : ℝ) * Real.log (k : ℝ)) -
                        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))|
                    ≤ 1 * (2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ))) :=
                      mul_le_mul (Real.abs_cos_le_one _) hfrac (abs_nonneg _) zero_le_one
                  _ = 2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := one_mul _
              have htri := abs_add_le
                ((Real.cos (t * Real.log (k : ℝ)) - Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ))) /
                  ((k : ℝ) * Real.log (k : ℝ)))
                (Real.cos (t * Real.log ((k + 1 : ℕ) : ℝ)) *
                  (1 / ((k : ℝ) * Real.log (k : ℝ)) -
                    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))))
              have hadd : t / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) + 2 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) ≤
                  2 * (t + 2) / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
                rw [← add_div]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              linarith only [htri, hA, hB, hadd]
            calc |E k| * |H k - H (k + 1)|
                ≤ (ε * (k : ℝ)) * (2 * (t + 2) / ((k : ℝ) ^ 2 * Real.log (k : ℝ))) :=
                  mul_le_mul h1 hHdiff (abs_nonneg _) (by positivity)
              _ = (2 * ε * (t + 2)) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
                  field_simp [(by linarith : (k : ℝ) ≠ 0)]
        _ = (2 * ε * (t + 2)) * ∑ k ∈ Finset.Ioc X₁ (b - 1), (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (2 * ε * (t + 2)) * ∑ k ∈ Finset.Ioc X₁ b, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega))
            intro k hk _
            have hk16 : 16 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
            exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k)
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))))
        _ ≤ (2 * ε * (t + 2)) * (Real.log (Real.log (b : ℝ)) + 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_klogk_le (by omega) hb.le) (by positivity)
    have htri1 := abs_add_le (E b * H b - E X₁ * H (X₁ + 1))
      (∑ k ∈ Finset.Ioc X₁ (b - 1), E k * (H k - H (k + 1)))
    have htri2 : |E b * H b - E X₁ * H (X₁ + 1)| ≤ |E b * H b| + |E X₁ * H (X₁ + 1)| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (E b * H b) (-(E X₁ * H (X₁ + 1)))
    linarith only [htri1, htri2, hEb, hEX, hmid]
  have hint_cmp := abs_sum_cos_log_div_klogk_sub_integral t (by omega : 3 ≤ X₁) hb.le
  rw [abs_of_pos ht] at hint_cmp
  rw [hsum_eq, hsplit]
  have hdecomp :
      ((∑ k ∈ Finset.Ioc X₁ b, H k) + ∑ k ∈ Finset.Ioc X₁ b, (E k - E (k - 1)) * H k) -
      ∫ x in (X₁ : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x) =
      ((∑ k ∈ Finset.Ioc X₁ b, H k) -
        ∫ x in (X₁ : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)) +
      ∑ k ∈ Finset.Ioc X₁ b, (E k - E (k - 1)) * H k := by ring
  rw [hdecomp]
  have htri := abs_add_le
    ((∑ k ∈ Finset.Ioc X₁ b, H k) -
      ∫ x in (X₁ : ℝ)..(b : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
    (∑ k ∈ Finset.Ioc X₁ b, (E k - E (k - 1)) * H k)
  linarith only [htri, hint_cmp, hE_sum]

/-- Shared reduction: bound `∑_{p ≤ N} markedWeight N ρ ξ p / p` by `14` plus the sine sum. -/
private lemma sum_markedWeight_div_le_fourteen_add_sin {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ}
    (_hρ0 : 0 < ρ) (ξ : ℝ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, markedWeight N ρ ξ p / (p : ℝ) ≤
      14 + ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsin_abs : ∀ p : ℕ,
      |Real.sin (ξ * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| =
      |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| := by
    intro p
    rcases le_or_gt 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, neg_div, Real.sin_neg, abs_neg]
  by_cases hξρ : |ξ| * ρ ≤ 1
  · rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ)]
    have hpart1 : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ),
        markedWeight N ρ ξ p / (p : ℝ) ≤ 14 := by
      by_cases hNr2 : 2 ≤ (N : ℝ) ^ ρ
      · have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ) ⊆
            (Finset.Icc 1 ⌊(N : ℝ) ^ ρ⌋₊).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpP, hpN⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, hpr⟩ := Finset.mem_filter.mp hpP
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hpN⟩, hpr⟩
        calc ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ), markedWeight N ρ ξ p / (p : ℝ)
            = (11 / 10 : ℝ) * Real.sqrt (|ξ| / Real.log (N : ℝ)) *
              ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ),
                Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨_, hpN⟩ := Finset.mem_filter.mp hp
              simp only [markedWeight, hξρ, hpN, and_self, ite_true]
              rw [show |ξ| * (Real.log (p : ℝ) / Real.log (N : ℝ)) =
                (|ξ| / Real.log (N : ℝ)) * Real.log (p : ℝ) by ring,
                Real.sqrt_mul (by positivity)]
              ring
          _ ≤ (11 / 10 : ℝ) * Real.sqrt (|ξ| / Real.log (N : ℝ)) *
              ∑ p ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ρ⌋₊).filter Nat.Prime,
                Real.sqrt (Real.log (p : ℝ)) / (p : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ (11 / 10 : ℝ) * Real.sqrt (|ξ| / Real.log (N : ℝ)) *
              (12 * Real.sqrt (Real.log ((N : ℝ) ^ ρ))) :=
              mul_le_mul_of_nonneg_left (sum_sqrt_log_div_prime_le _ hNr2) (by positivity)
          _ = (132 / 10 : ℝ) * Real.sqrt (|ξ| * ρ) := by
              rw [Real.log_rpow hNpos,
                show (11 / 10 : ℝ) * Real.sqrt (|ξ| / Real.log (N : ℝ)) *
                  (12 * Real.sqrt (ρ * Real.log (N : ℝ))) =
                  (132 / 10 : ℝ) * (Real.sqrt (|ξ| / Real.log (N : ℝ)) *
                    Real.sqrt (ρ * Real.log (N : ℝ))) by ring,
                ← Real.sqrt_mul (by positivity),
                show (|ξ| / Real.log (N : ℝ)) * (ρ * Real.log (N : ℝ)) = |ξ| * ρ by
                  field_simp [hlogN_pos.ne']]
          _ ≤ (132 / 10 : ℝ) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc Real.sqrt (|ξ| * ρ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hξρ
                _ = 1 := Real.sqrt_one
          _ ≤ 14 := by norm_num
      · push Not at hNr2
        have hemp : P.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ ρ) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hpP, hpN⟩
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
          linarith
        rw [hemp, Finset.sum_empty]; norm_num
    have hpart2 : ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) ^ ρ),
        markedWeight N ρ ξ p / (p : ℝ) ≤
        ∑ p ∈ P, ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) := by
      calc ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) ^ ρ), markedWeight N ρ ξ p / (p : ℝ)
          = ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) ^ ρ),
              ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnot := (Finset.mem_filter.mp hp).2
            simp only [markedWeight, hξρ, hnot, and_false, ite_false, hsin_abs]
        _ ≤ ∑ p ∈ P,
              ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    exact add_le_add hpart1 hpart2
  · calc ∑ p ∈ P, markedWeight N ρ ξ p / (p : ℝ)
        = ∑ p ∈ P, ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [markedWeight, hξρ, false_and, ite_false, hsin_abs]
      _ ≤ 14 + _ := by linarith

/-- Regime A bound: for `|ξ| ≤ log N / (10 log log N)`,
`∑_{p ≤ N} markedWeight N ρ ξ p / p ≤ (22/15) log(1 + |ξ|) + C_A`. -/
lemma regimeA_prime_sum_bound :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ (N : ℕ) (ρ ξ : ℝ), 16 ≤ N → 0 < ρ → ρ ≤ 1 →
      |ξ| ≤ Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, markedWeight N ρ ξ p / (p : ℝ) ≤
        (22 / 15 : ℝ) * Real.log (1 + |ξ|) + C_A := by
  classical
  obtain ⟨M, C_M0, hC_M0, hMert⟩ := mertens_rec_bound
  obtain ⟨C_cos, hC_cos, hcos⟩ := cos_prime_sum_mertens_le
  refine ⟨40 + 4 * C_M0 + 8 * C_cos, by positivity, ?_⟩
  intro N ρ ξ hN hρ0 _hρ1 hξ_ub
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 := Real.log_le_log (Real.exp_pos 2) (h1.trans hN16)
    rwa [Real.log_exp] at h2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hsum_split' := sum_markedWeight_div_le_fourteen_add_sin (by omega : 4 ≤ N) hρ0 ξ
  set a_real : ℝ := (N : ℝ) ^ (1 / (1 + |ξ|))
  have ha_ge1 : 1 ≤ a_real := Real.one_le_rpow (by linarith) (by positivity)
  set a : ℕ := max 3 ⌊a_real⌋₊
  by_cases hsmall_xi : |ξ| ≤ 2 ∨ N ≤ a
  · have hsin_bd : ∑ p ∈ P,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) ≤
        26 + 4 * C_M0 := by
      rcases hsmall_xi with hξ2 | hNa
      · calc ∑ p ∈ P,
              ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)
            ≤ ∑ p ∈ P, ((11 / 10 : ℝ) * (|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))) / (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpr := (Finset.mem_filter.mp hp).2
              have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
              have h1 := two_abs_sin_half_le_abs (|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))
              have h1' : 2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| ≤
                  |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) := by
                have heq : |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) / 2 =
                    |ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)) := by ring
                rw [heq] at h1
                have habs : |(|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))| =
                    |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) :=
                  abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hlogp) hlogN_pos.le)
                rwa [habs] at h1
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1' (by norm_num)) (Nat.cast_nonneg p)
          _ = ((11 / 10 : ℝ) * |ξ| / Real.log (N : ℝ)) *
                ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ ((11 / 10 : ℝ) * |ξ| / Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (AlpogeAquilaHingeAux.sum_log_div_prime_le N (by omega))
                (by positivity)
          _ = (11 / 5 : ℝ) * |ξ| := by field_simp [hlogN_pos.ne']; ring
          _ ≤ 26 + 4 * C_M0 := by linarith
      · have ha_eq : a = ⌊a_real⌋₊ := by
          dsimp only [a]; exact max_eq_right (by omega)
        have hN_le_ar : (N : ℝ) ≤ a_real :=
          le_trans (by exact_mod_cast (ha_eq ▸ hNa)) (Nat.floor_le (by positivity))
        have hlog_le : Real.log (N : ℝ) ≤ (1 / (1 + |ξ|)) * Real.log (N : ℝ) := by
          have := Real.log_le_log hNpos hN_le_ar
          rwa [Real.log_rpow hNpos] at this
        have h1_le : 1 ≤ 1 / (1 + |ξ|) := by nlinarith
        have hξ0 : |ξ| = 0 := by
          have h := (le_div_iff₀ (by positivity : 0 < 1 + |ξ|)).mp h1_le
          linarith [abs_nonneg ξ]
        simp [hξ0]; positivity
    have hlog1 : 0 ≤ Real.log (1 + |ξ|) := Real.log_nonneg (by linarith [abs_nonneg ξ])
    linarith only [hsum_split', hsin_bd, hlog1, hC_cos]
  · push Not at hsmall_xi
    obtain ⟨hξ2, haN⟩ := hsmall_xi
    have ha3 : 3 ≤ a := le_max_left _ _
    have hP_split : ∑ p ∈ P,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) =
        (∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
          ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc a N).filter Nat.Prime,
          ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)) := by
      have hunion : P = (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a N).filter Nat.Prime := by
        ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hpa : p ≤ a
          · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a N).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hPartI : ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) ≤ 6 := by
      have h3a : (a : ℝ) ≤ 3 * a_real := by
        have ha_le : (a : ℝ) ≤ max 3 a_real := by
          dsimp only [a]
          rcases le_total 3 ⌊a_real⌋₊ with h | h
          · rw [max_eq_right h]; exact (Nat.floor_le (by positivity)).trans (le_max_right _ _)
          · rw [max_eq_left h]; exact_mod_cast le_max_left (3 : ℝ) a_real
        exact ha_le.trans (max_le (by linarith) (by linarith))
      have hlog_a : Real.log (a : ℝ) ≤ Real.log 3 + Real.log (N : ℝ) / (1 + |ξ|) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        calc Real.log (a : ℝ) ≤ Real.log (3 * a_real) := Real.log_le_log ha_pos h3a
          _ = Real.log 3 + Real.log a_real := Real.log_mul (by norm_num) (by positivity)
          _ = Real.log 3 + Real.log (N : ℝ) / (1 + |ξ|) := by
              rw [Real.log_rpow hNpos]; ring
      calc ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
            ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime,
              ((11 / 10 : ℝ) * (|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := (Finset.mem_filter.mp hp).2
            have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
            have h1 := two_abs_sin_half_le_abs (|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))
            have h1' : 2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))| ≤
                |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) := by
              have heq : |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) / 2 =
                  |ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)) := by ring
              rw [heq] at h1
              have habs : |(|ξ| * Real.log (p : ℝ) / Real.log (N : ℝ))| =
                  |ξ| * Real.log (p : ℝ) / Real.log (N : ℝ) :=
                abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hlogp) hlogN_pos.le)
              rwa [habs] at h1
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1' (by norm_num)) (Nat.cast_nonneg p)
        _ = ((11 / 10 : ℝ) * |ξ| / Real.log (N : ℝ)) *
              ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ ((11 / 10 : ℝ) * |ξ| / Real.log (N : ℝ)) * (2 * Real.log (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (AlpogeAquilaHingeAux.sum_log_div_prime_le a (by omega))
              (by positivity)
        _ ≤ ((11 / 5 : ℝ) * |ξ| / Real.log (N : ℝ)) * (Real.log 3 + Real.log (N : ℝ) / (1 + |ξ|)) := by
            have : ((11 / 10 : ℝ) * |ξ| / Real.log (N : ℝ)) * (2 * Real.log (a : ℝ)) =
                ((11 / 5 : ℝ) * |ξ| / Real.log (N : ℝ)) * Real.log (a : ℝ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hlog_a (by positivity)
        _ = (11 / 5 : ℝ) * (|ξ| / Real.log (N : ℝ)) * Real.log 3 +
            (11 / 5 : ℝ) * (|ξ| / (1 + |ξ|)) := by
            have h1 : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
            have h2 : 1 + |ξ| ≠ 0 := by positivity
            field_simp [h1, h2]
        _ ≤ (11 / 5 : ℝ) * 1 * (3 / 2) + (11 / 5 : ℝ) * 1 := by
            have hllN : 1 / 2 ≤ Real.log (Real.log (N : ℝ)) := by
              have h1 : Real.exp (1 / 2) ≤ 2 := by
                have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
                  rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
                  exact Real.exp_one_lt_d9.le.trans (by norm_num)
                nlinarith [Real.exp_pos (1 / 2)]
              have h2 := Real.log_le_log (Real.exp_pos (1 / 2)) (h1.trans hlogN_ge2)
              rwa [Real.log_exp] at h2
            have hξ_div : |ξ| / Real.log (N : ℝ) ≤ 1 := by
              rw [div_le_one hlogN_pos]
              have h5 : 1 ≤ 10 * Real.log (Real.log (N : ℝ)) := by linarith
              calc |ξ| ≤ Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) := hξ_ub
                _ ≤ Real.log (N : ℝ) / 1 := div_le_div_of_nonneg_left hlogN_pos.le zero_lt_one h5
                _ = Real.log (N : ℝ) := div_one _
            have hlog3 : Real.log 3 ≤ 3 / 2 := by
              have he3 : (3 : ℝ) ≤ Real.exp (3 / 2) := by
                have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                have hsq : (9 : ℝ) ≤ Real.exp (3 / 2) ^ 2 := by
                  rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = 3 by norm_num,
                    show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
                  nlinarith [Real.exp_pos 1]
                nlinarith [Real.exp_pos (3 / 2)]
              have := Real.log_le_log (by norm_num) he3
              rwa [Real.log_exp] at this
            have hfrac : |ξ| / (1 + |ξ|) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
            have hξd_nn : 0 ≤ |ξ| / Real.log (N : ℝ) := by positivity
            nlinarith only [hξ_div, hlog3, hfrac, hlog3_nn, hξd_nn]
        _ ≤ 6 := by norm_num
    set t₁ : ℝ := |ξ| / Real.log (N : ℝ)
    set t₂ : ℝ := 2 * |ξ| / Real.log (N : ℝ)
    have ht₁ : 0 < t₁ := div_pos (by linarith) hlogN_pos
    have ht₂ : 0 < t₂ := div_pos (by linarith) hlogN_pos
    have hPartII_trig :
        ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime,
          (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) / (p : ℝ) ≤
        (4 / 3 : ℝ) * (∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (7 / 9 : ℝ) * (∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t₁ * Real.log (p : ℝ)) / (p : ℝ)) -
        (1 / 9 : ℝ) * (∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t₂ * Real.log (p : ℝ)) / (p : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have htr := two_abs_sin_le_trig (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))
      have hu2 : 2 * (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ))) = t₁ * Real.log (p : ℝ) := by
        simp only [t₁]; ring
      have hu4 : 4 * (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ))) = t₂ * Real.log (p : ℝ) := by
        simp only [t₂]; ring
      rw [hu2, hu4] at htr
      have hdiv := div_le_div_of_nonneg_right htr (Nat.cast_nonneg p)
      linarith [show (4 / 3 - 7 / 9 * Real.cos (t₁ * Real.log (p : ℝ)) -
          1 / 9 * Real.cos (t₂ * Real.log (p : ℝ))) / (p : ℝ) =
          (4 / 3) * (1 / (p : ℝ)) - (7 / 9) * (Real.cos (t₁ * Real.log (p : ℝ)) / (p : ℝ)) -
          (1 / 9) * (Real.cos (t₂ * Real.log (p : ℝ)) / (p : ℝ)) by ring]
    have hlog_a_lb : Real.log (N : ℝ) / (2 * (1 + |ξ|)) ≤ Real.log (a : ℝ) := by
      have ha_gt : a_real / 2 ≤ (a : ℝ) := by
        by_cases hfl : 1 ≤ ⌊a_real⌋₊
        · have h1 : a_real < (⌊a_real⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a_real
          have h2 : (1 : ℝ) ≤ (⌊a_real⌋₊ : ℝ) := by exact_mod_cast hfl
          exact (by linarith : a_real / 2 ≤ (⌊a_real⌋₊ : ℝ)).trans
            (by exact_mod_cast le_max_right 3 ⌊a_real⌋₊)
        · have hlt : a_real < 1 := by
            by_contra hge; push Not at hge; exact hfl (Nat.le_floor hge)
          linarith [show (3 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha3]
      have hdiv2 : Real.log (N : ℝ) / (2 * (1 + |ξ|)) = (Real.log (N : ℝ) / (1 + |ξ|)) / 2 := by
        rw [div_div, mul_comm (1 + |ξ|) 2]
      rw [hdiv2]
      by_cases hbig : 2 ≤ Real.log (N : ℝ) / (1 + |ξ|)
      · have hlog2_le1 : Real.log 2 ≤ 1 := by
          have h := Real.log_le_log (by norm_num)
            (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
          rwa [Real.log_exp] at h
        have h1 := Real.log_le_log (by positivity) ha_gt
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNpos] at h1
        have : 1 / (1 + |ξ|) * Real.log (N : ℝ) = Real.log (N : ℝ) / (1 + |ξ|) := by ring
        rw [this] at h1; linarith
      · push Not at hbig
        have hlog3 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
          have h := Real.log_le_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3))
          rwa [Real.log_exp] at h
        have hloga : 1 ≤ Real.log (a : ℝ) :=
          hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha3))
        linarith
    have hlog3 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3))
      rwa [Real.log_exp] at h
    have hloga : 1 ≤ Real.log (a : ℝ) :=
      hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha3))
    have hrec_bd : ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (1 + |ξ|) + 1 + 2 * C_M0 := by
      have hsub_eq : ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ (Finset.Icc 2 a).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
        have hunion : (Finset.Icc 2 N).filter Nat.Prime =
            (Finset.Icc 2 a).filter Nat.Prime ∪ (Finset.Ioc a N).filter Nat.Prime := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hpa : p ≤ a
            · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 2 a).filter Nat.Prime) ((Finset.Ioc a N).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hsub_eq]
      have hMN := hMert N (by omega)
      have hMa := hMert a ha3
      have hC_N : C_M0 / Real.log (N : ℝ) ≤ C_M0 :=
        (div_le_div_of_nonneg_left hC_M0.le zero_lt_one (by linarith)).trans_eq (div_one _)
      have hC_a : C_M0 / Real.log (a : ℝ) ≤ C_M0 :=
        (div_le_div_of_nonneg_left hC_M0.le zero_lt_one hloga).trans_eq (div_one _)
      have hll_diff : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (a : ℝ)) ≤
          Real.log (1 + |ξ|) + 1 := by
        have hdiv_le : Real.log (N : ℝ) / Real.log (a : ℝ) ≤ 2 * (1 + |ξ|) := by
          rw [div_le_iff₀ (by linarith)]
          have := (div_le_iff₀ (by positivity : 0 < 2 * (1 + |ξ|))).mp hlog_a_lb
          linarith
        rw [← Real.log_div hlogN_pos.ne' (by linarith)]
        calc Real.log (Real.log (N : ℝ) / Real.log (a : ℝ))
            ≤ Real.log (2 * (1 + |ξ|)) := Real.log_le_log (div_pos hlogN_pos (by linarith)) hdiv_le
          _ = Real.log 2 + Real.log (1 + |ξ|) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ 1 + Real.log (1 + |ξ|) := by
              have hlog2_le1 : Real.log 2 ≤ 1 := by
                have h := Real.log_le_log (by norm_num)
                  (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
                rwa [Real.log_exp] at h
              linarith
          _ = Real.log (1 + |ξ|) + 1 := by ring
      have hN_ub := (abs_le.mp hMN).2
      have ha_lb := (abs_le.mp hMa).1
      linarith only [hN_ub, ha_lb, hC_N, hC_a, hll_diff]
    have hcos_bd : ∀ t : ℝ, t₁ ≤ t → t ≤ t₂ →
        |∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
          6 + 3 * C_cos := by
      intro t ht_lo ht_hi
      have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht_lo
      have h1 := hcos a N t ha3 haN ht_pos
      have hint := abs_integral_cos_log_div_xlogx_le (a := (a : ℝ)) (b := (N : ℝ)) (t := t)
        (by exact_mod_cast (by omega : 1 < a)) (by exact_mod_cast haN.le) ht_pos
      have htloga : (1 / 3 : ℝ) ≤ t * Real.log (a : ℝ) := by
        calc (1 / 3 : ℝ) = (2 / 3 : ℝ) / 2 := by norm_num
          _ ≤ (|ξ| / (1 + |ξ|)) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          _ = t₁ * (Real.log (N : ℝ) / (2 * (1 + |ξ|))) := by
              simp only [t₁]; field_simp [hlogN_pos.ne']
          _ ≤ t * Real.log (a : ℝ) := mul_le_mul ht_lo hlog_a_lb (by positivity) ht_pos.le
      have hint6 : |∫ x in (a : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| ≤ 6 := by
        calc _ ≤ 2 / (t * Real.log (a : ℝ)) := hint
          _ ≤ 2 / (1 / 3) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) htloga
          _ = 6 := by norm_num
      have htll : t * (Real.log (Real.log (N : ℝ)) + 2) ≤ 2 := by
        have hllN_ge : 1 / 2 ≤ Real.log (Real.log (N : ℝ)) := by
          have h1 : Real.exp (1 / 2) ≤ 2 := by
            have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
              rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
              exact Real.exp_one_lt_d9.le.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2)]
          have h2 := Real.log_le_log (Real.exp_pos (1 / 2)) (h1.trans hlogN_ge2)
          rwa [Real.log_exp] at h2
        have ht₂_le : t₂ ≤ 1 / (5 * Real.log (Real.log (N : ℝ))) := by
          simp only [t₂]
          rw [div_le_iff₀ hlogN_pos]
          have hmul : 2 * |ξ| ≤ 2 * (Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hξ_ub (by norm_num)
          calc 2 * |ξ| ≤ 2 * (Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ)))) := hmul
            _ = 1 / (5 * Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) := by ring
        calc t * (Real.log (Real.log (N : ℝ)) + 2)
            ≤ t₂ * (5 * Real.log (Real.log (N : ℝ))) :=
              mul_le_mul ht_hi (by linarith) (by linarith) ht₂.le
          _ ≤ (1 / (5 * Real.log (Real.log (N : ℝ)))) * (5 * Real.log (Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_right ht₂_le (by linarith)
          _ = 1 := by field_simp [(by linarith : 5 * Real.log (Real.log (N : ℝ)) ≠ 0)]
          _ ≤ 2 := by norm_num
      have htri : |∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
          |(∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
            ∫ x in (a : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| +
          |∫ x in (a : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| := by
        simpa [sub_add_cancel] using abs_add_le
          ((∑ p ∈ (Finset.Ioc a N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
            ∫ x in (a : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
          (∫ x in (a : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
      nlinarith only [htri, h1, hint6, htll, hC_cos]
    have ht12 : t₁ ≤ t₂ := by
      have h2eq : t₂ = 2 * t₁ := by simp only [t₁, t₂]; ring
      linarith only [h2eq, ht₁]
    have hc1 := hcos_bd t₁ le_rfl ht12
    have hc2 := hcos_bd t₂ ht12 le_rfl
    have hPartII : ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) ≤
        (22 / 15 : ℝ) * Real.log (1 + |ξ|) + 10 + 4 * C_M0 + 8 * C_cos := by
      have hpull : ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime,
          ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) =
          (11 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc a N).filter Nat.Prime,
            (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hpull]
      have h1 := (abs_le.mp hc1).1
      have h2 := (abs_le.mp hc2).1
      linarith only [hPartII_trig, hrec_bd, h1, h2, hC_M0, hC_cos]
    linarith only [hsum_split', hP_split, hPartI, hPartII]

/-- Regime B bound: for `log N / (10 log log N) ≤ |ξ| ≤ M₀ * log N`,
`∑_{p ≤ N} markedWeight N ρ ξ p / p ≤ (3/2) log(log N) + C_B`. -/
lemma regimeB_prime_sum_bound {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ (C_B : ℝ) (N₁ : ℕ), 0 < C_B ∧ 16 ≤ N₁ ∧ ∀ (N : ℕ) (ρ ξ : ℝ), N₁ ≤ N → 0 < ρ → ρ ≤ 1 →
      Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) ≤ |ξ| →
      |ξ| ≤ M₀ * Real.log (N : ℝ) →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, markedWeight N ρ ξ p / (p : ℝ) ≤
        (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) + C_B := by
  classical
  obtain ⟨M, C_M0, hC_M0, hMert⟩ := mertens_rec_bound
  set ε : ℝ := 1 / (1000 * (2 * M₀ + 2))
  have hε : 0 < ε := by positivity
  obtain ⟨X₁, hX₁16, hpnt⟩ := cos_prime_sum_pnt_le hε
  refine ⟨36 + 3 * (X₁ : ℝ) + 4 * M₀ + 4 * C_M0 + 2 * |M|, max (X₁ + 1) 16,
    by positivity, le_max_right _ _, ?_⟩
  intro N ρ ξ hN hρ0 _hρ1 hξ_lo hξ_hi
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hX₁N : X₁ < N := by have hle := le_trans (le_max_left (X₁ + 1) 16) hN; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 := Real.log_le_log (Real.exp_pos 2)
      (h1.trans (by exact_mod_cast hN16 : (16 : ℝ) ≤ (N : ℝ)))
    rwa [Real.log_exp] at h2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hsum_split := sum_markedWeight_div_le_fourteen_add_sin (by omega : 4 ≤ N) hρ0 ξ
  have hP_split : ∑ p ∈ P,
      ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 X₁).filter Nat.Prime,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime,
        ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ)) := by
    have hunion : P = (Finset.Icc 1 X₁).filter Nat.Prime ∪ (Finset.Ioc X₁ N).filter Nat.Prime := by
      ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hpX : p ≤ X₁
        · exact Or.inl ⟨⟨h1, hpX⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 X₁).filter Nat.Prime) ((Finset.Ioc X₁ N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hSmall : ∑ p ∈ (Finset.Icc 1 X₁).filter Nat.Prime,
      ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) ≤
      3 * (X₁ : ℝ) := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 X₁).filter Nat.Prime, (3 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hsin := Real.abs_sin_le_one (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))
          calc ((11 / 10 : ℝ) * (2 * |Real.sin _|)) / (p : ℝ) ≤ ((11 / 10 : ℝ) * 2) / 1 :=
                div_le_div₀ (by positivity) (by linarith) zero_lt_one hp1
            _ ≤ 3 := by norm_num
      _ = (((Finset.Icc 1 X₁).filter Nat.Prime).card : ℝ) * 3 := by simp
      _ ≤ (X₁ : ℝ) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          have hcard : ((Finset.Icc 1 X₁).filter Nat.Prime).card ≤ X₁ :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast hcard
      _ = 3 * (X₁ : ℝ) := by ring
  set t₁ : ℝ := |ξ| / Real.log (N : ℝ)
  set t₂ : ℝ := 2 * |ξ| / Real.log (N : ℝ)
  have ht₁_lo : 1 / (10 * Real.log (Real.log (N : ℝ))) ≤ t₁ := by
    simp only [t₁]; rw [le_div_iff₀ hlogN_pos]
    linarith [show 1 / (10 * Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) =
      Real.log (N : ℝ) / (10 * Real.log (Real.log (N : ℝ))) by ring]
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) ht₁_lo
  have ht₂_hi : t₂ ≤ 2 * M₀ := by
    simp only [t₂]; rw [div_le_iff₀ hlogN_pos]; linarith
  have hlogX₁ : 1 ≤ Real.log (X₁ : ℝ) := by
    have hX16R : (16 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX₁16
    have h := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 16).trans hX16R))
    rwa [Real.log_exp] at h
  have hcos_bd : ∀ t : ℝ, t₁ ≤ t → t ≤ t₂ →
      |∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        (1 / 50 : ℝ) * Real.log (Real.log (N : ℝ)) + (2 * M₀ + 15) := by
    intro t ht_lo ht_hi
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht_lo
    have h1 := hpnt N t hX₁N ht_pos
    have hint := abs_integral_cos_log_div_xlogx_le_log (a := (X₁ : ℝ)) (b := (N : ℝ)) (t := t)
      (by exact_mod_cast (by omega : 1 < X₁)) (by exact_mod_cast hX₁N.le) ht_pos
    have hinv_le : 1 / (t * Real.log (X₁ : ℝ)) ≤ 10 * Real.log (Real.log (N : ℝ)) := by
      have hlo : 1 / (10 * Real.log (Real.log (N : ℝ))) ≤ t * Real.log (X₁ : ℝ) := by
        calc 1 / (10 * Real.log (Real.log (N : ℝ))) ≤ t₁ * 1 := by linarith
          _ ≤ t * Real.log (X₁ : ℝ) := mul_le_mul ht_lo hlogX₁ zero_le_one ht_pos.le
      calc 1 / (t * Real.log (X₁ : ℝ)) ≤ 1 / (1 / (10 * Real.log (Real.log (N : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity) hlo
        _ = 10 * Real.log (Real.log (N : ℝ)) := one_div_one_div _
    have hlog_inv : max 0 (Real.log (1 / (t * Real.log (X₁ : ℝ)))) ≤
        (1 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) + 8 := by
      apply max_le (by positivity)
      calc Real.log (1 / (t * Real.log (X₁ : ℝ)))
          ≤ Real.log (10 * Real.log (Real.log (N : ℝ))) :=
            Real.log_le_log (by positivity) hinv_le
        _ = Real.log 1000 + Real.log ((1 / 100 : ℝ) * Real.log (Real.log (N : ℝ))) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]
            congr 1; ring
        _ ≤ 8 + ((1 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) - 1) := by
            have h1000 : Real.log 1000 ≤ 8 := by
              have he8 : (1000 : ℝ) ≤ Real.exp 8 := by
                have hgt : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                have hpow : (2.5 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
                  pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                rw [← Real.exp_nat_mul] at hpow
                norm_num at hpow ⊢; linarith
              have := Real.log_le_log (by norm_num) he8
              rwa [Real.log_exp] at this
            have hsub := Real.log_le_sub_one_of_pos
              (by positivity : 0 < (1 / 100 : ℝ) * Real.log (Real.log (N : ℝ)))
            linarith
        _ ≤ (1 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) + 8 := by linarith
    have hεt : 2 * ε * (t + 2) ≤ 1 / 500 := by
      have ht_le : t + 2 ≤ 2 * M₀ + 2 := by linarith
      calc 2 * ε * (t + 2) ≤ 2 * ε * (2 * M₀ + 2) := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = 1 / 500 := by simp only [ε]; field_simp [(by linarith : 2 * M₀ + 2 ≠ 0)]; ring
    have hε_le : 2 * ε ≤ 1 := by
      simp only [ε]; rw [mul_one_div, div_le_one (by linarith)]; linarith
    have htri : |∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        |(∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
          ∫ x in (X₁ : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| +
        |∫ x in (X₁ : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x)| := by
      simpa [sub_add_cancel] using abs_add_le
        ((∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) -
          ∫ x in (X₁ : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
        (∫ x in (X₁ : ℝ)..(N : ℝ), Real.cos (t * Real.log x) / (x * Real.log x))
    have ht12 : t₁ ≤ t₂ := by
      have h2eq : t₂ = 2 * t₁ := by simp only [t₁, t₂]; ring
      linarith only [h2eq, ht₁_pos]
    have hmul_err : (2 * ε * (t + 2)) * (Real.log (Real.log (N : ℝ)) + 2) ≤
        (1 / 500 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) :=
      mul_le_mul_of_nonneg_right hεt (by linarith)
    linarith only [htri, h1, hint, hlog_inv, hmul_err, hε_le, ht_hi, ht₂_hi, hllN_pos, hM₀]
  have ht12 : t₁ ≤ t₂ := by
    have h2eq : t₂ = 2 * t₁ := by simp only [t₁, t₂]; ring
    linarith only [h2eq, ht₁_pos]
  have hc1 := hcos_bd t₁ le_rfl ht12
  have hc2 := hcos_bd t₂ ht12 le_rfl
  have hrec_bd : ∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + |M| + C_M0 := by
    have hsub : (Finset.Ioc X₁ N).filter Nat.Prime ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hpI).2⟩, hpr⟩
    have hMN := hMert N (by omega)
    have hC_N : C_M0 / Real.log (N : ℝ) ≤ C_M0 :=
      (div_le_div_of_nonneg_left hC_M0.le zero_lt_one (by linarith)).trans_eq (div_one _)
    have hMN2 := (abs_le.mp hMN).2
    have hMabs := le_abs_self M
    calc ∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log (N : ℝ)) + M + C_M0 / Real.log (N : ℝ) := by linarith only [hMN2]
      _ ≤ Real.log (Real.log (N : ℝ)) + |M| + C_M0 := by linarith only [hMabs, hC_N]
  have hPartII_trig :
      ∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime,
        (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) / (p : ℝ) ≤
      (4 / 3 : ℝ) * (∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (7 / 9 : ℝ) * (∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t₁ * Real.log (p : ℝ)) / (p : ℝ)) -
      (1 / 9 : ℝ) * (∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime, Real.cos (t₂ * Real.log (p : ℝ)) / (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have htr := two_abs_sin_le_trig (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))
    have hu2 : 2 * (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ))) = t₁ * Real.log (p : ℝ) := by
      simp only [t₁]; ring
    have hu4 : 4 * (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ))) = t₂ * Real.log (p : ℝ) := by
      simp only [t₂]; ring
    rw [hu2, hu4] at htr
    have hdiv := div_le_div_of_nonneg_right htr (Nat.cast_nonneg p)
    linarith [show (4 / 3 - 7 / 9 * Real.cos (t₁ * Real.log (p : ℝ)) -
        1 / 9 * Real.cos (t₂ * Real.log (p : ℝ))) / (p : ℝ) =
        (4 / 3) * (1 / (p : ℝ)) - (7 / 9) * (Real.cos (t₁ * Real.log (p : ℝ)) / (p : ℝ)) -
        (1 / 9) * (Real.cos (t₂ * Real.log (p : ℝ)) / (p : ℝ)) by ring]
  have hpull : ∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime,
      ((11 / 10 : ℝ) * (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|)) / (p : ℝ) =
      (11 / 10 : ℝ) * ∑ p ∈ (Finset.Ioc X₁ N).filter Nat.Prime,
        (2 * |Real.sin (|ξ| * Real.log (p : ℝ) / (2 * Real.log (N : ℝ)))|) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  have h1 := (abs_le.mp hc1).1
  have h2 := (abs_le.mp hc2).1
  have hMabs_nn : 0 ≤ |M| := abs_nonneg M
  linarith only [hsum_split, hP_split, hSmall, hpull, hPartII_trig, hrec_bd, h1, h2, hllN_pos, hC_M0, hMabs_nn, hM₀]

/-- Regime C bound: trivial bound `∑_{p ≤ N} 2/p ≤ 2 log(log N) + C_C`. -/
lemma regimeC_prime_sum_bound :
    ∃ C_C : ℝ, 0 < C_C ∧ ∀ N : ℕ, 16 ≤ N →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤
        2 * Real.log (Real.log (N : ℝ)) + C_C := by
  classical
  obtain ⟨M, C_M0, hC_M0, hMert⟩ := mertens_rec_bound
  refine ⟨2 * |M| + 2 * C_M0 + 1, by positivity, ?_⟩
  intro N hN
  have heq : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hpr⟩; exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
    · rintro ⟨⟨h2, hle⟩, hpr⟩; exact ⟨⟨by omega, hle⟩, hpr⟩
  rw [heq]
  have hpull : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (2 : ℝ) / (p : ℝ) =
      2 * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hpull]
  have hMN := hMert N (by omega)
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 16).trans hN16R))
    rwa [Real.log_exp] at h
  have hC_N : C_M0 / Real.log (N : ℝ) ≤ C_M0 :=
    (div_le_div_of_nonneg_left hC_M0.le zero_lt_one hlogN).trans_eq (div_one _)
  have hMN2 := (abs_le.mp hMN).2
  have hMabs := le_abs_self M
  linarith only [hMN2, hC_N, hMabs]

end

end AlpogeAquilaSmoothTail

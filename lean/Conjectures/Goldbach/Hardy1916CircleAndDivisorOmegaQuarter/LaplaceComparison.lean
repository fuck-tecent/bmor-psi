import Mathlib

noncomputable section

open Finset Set

namespace Hardy1916

def laplaceWeight (s : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-s * (Real.sqrt (n : ℝ) : ℂ))

private def halfWeight (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-δ * Real.sqrt (n : ℝ) / 2)

private def rootGap (n : ℕ) : ℝ :=
  Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)

private theorem rootGap_nonneg (n : ℕ) : 0 ≤ rootGap n := by
  unfold rootGap
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))

private theorem rootGap_le_one (n : ℕ) : rootGap n ≤ 1 := by
  unfold rootGap
  rw [sub_le_iff_le_add]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]

private theorem exp_difference_le (s : ℂ) (hs : 0 ≤ s.re) {a b : ℝ} (hab : a ≤ b) :
    ‖Complex.exp (-s * (a : ℂ)) - Complex.exp (-s * (b : ℂ))‖ ≤
      ‖s‖ * Real.exp (-s.re * a) * (b - a) := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (-s * (t : ℂ)))
        (Complex.exp (-s * (x : ℂ)) * -s) x := by
    have h := ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).const_mul (-s))).comp_ofReal
    simpa [mul_one, Function.comp_def] using h
  have hbound (x : ℝ) (hx : x ∈ Ico a b) :
      ‖Complex.exp (-s * (x : ℂ)) * -s‖ ≤ ‖s‖ * Real.exp (-s.re * a) := by
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hs)))
      (norm_nonneg _)
  rw [norm_sub_rev]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hderiv x).hasDerivWithinAt) hbound b (right_mem_Icc.mpr hab)

private theorem laplaceWeight_sub_le (s : ℂ) (hs : 0 ≤ s.re) (n : ℕ) :
    ‖laplaceWeight s n - laplaceWeight s (n + 1)‖ ≤
      ‖s‖ * Real.exp (-s.re * Real.sqrt (n : ℝ)) * rootGap n :=
  exp_difference_le s hs (sub_nonneg.mp (rootGap_nonneg n))

private theorem halfWeight_sub_nonneg (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    0 ≤ halfWeight δ n - halfWeight δ (n + 1) := by
  rw [sub_nonneg, halfWeight, halfWeight, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (sub_nonneg.mp (rootGap_nonneg n)) (neg_nonpos.mpr hδ))
    (by norm_num)

private theorem halfWeight_gap_le (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) :
    halfWeight δ n * rootGap n ≤ 4 / δ * (halfWeight δ n - halfWeight δ (n + 1)) := by
  let a := δ * rootGap n / 2
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hδ.le (rootGap_nonneg n)) (by norm_num)
  have ha1 : a ≤ 1 := by
    have hprod := mul_le_mul hδ' (rootGap_le_one n) (rootGap_nonneg n) zero_le_one
    dsimp [a]
    linarith
  have hcoef : a / 2 ≤ 1 - Real.exp (-a) := by
    have hep : 0 < Real.exp a := Real.exp_pos _
    have h1 : 1 + a ≤ Real.exp a := by
      linarith [Real.add_one_le_exp a]
    have h2 : 0 ≤ 1 - a / 2 := by linarith
    rw [Real.exp_neg, le_sub_comm, inv_eq_one_div, div_le_iff₀ hep]
    calc
      1 ≤ (1 - a / 2) * (1 + a) := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
      _ ≤ (1 - a / 2) * Real.exp a := mul_le_mul_of_nonneg_left h1 h2
  have hnext : halfWeight δ (n + 1) = halfWeight δ n * Real.exp (-a) := by
    rw [halfWeight, halfWeight, ← Real.exp_add]
    congr 1
    dsimp [a, rootGap]
    ring
  rw [hnext, ← mul_one_sub]
  calc
    halfWeight δ n * rootGap n = 4 / δ * (halfWeight δ n * (a / 2)) := by
      dsimp [a]
      field_simp
      ring
    _ ≤ 4 / δ * (halfWeight δ n * (1 - Real.exp (-a))) := by
      gcongr
      exact (Real.exp_pos _).le

private theorem quarterWeight_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-δ * Real.sqrt (n : ℝ)) ≤
      halfWeight δ n / Real.sqrt δ := by
  have hquarter : (n : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  let x := δ * Real.sqrt (n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxexp : Real.sqrt x ≤ Real.exp (x / 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [pow_two, ← Real.exp_add, show x / 2 + x / 2 = x by ring]
    linarith [Real.add_one_le_exp x]
  have hmul : Real.sqrt δ * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt x :=
    (Real.sqrt_mul hδ.le _).symm
  rw [hquarter, le_div_iff₀ (Real.sqrt_pos.mpr hδ)]
  calc
    Real.sqrt (Real.sqrt (n : ℝ)) * Real.exp (-δ * Real.sqrt (n : ℝ)) * Real.sqrt δ =
        Real.sqrt x * Real.exp (-x) := by
      rw [show -δ * Real.sqrt (n : ℝ) = -x by dsimp [x]; ring, ← hmul]
      ring
    _ ≤ Real.exp (x / 2) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hxexp (Real.exp_pos _).le
    _ = halfWeight δ n := by
      rw [← Real.exp_add, halfWeight]
      congr 1
      dsimp [x]
      ring

private theorem laplaceError_tail_le (E : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) (n : ℕ)
    (hE : |E n| ≤ c * (n : ℝ) ^ ((1 : ℝ) / 4)) :
    ‖(E n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))‖ ≤
      ‖s‖ * (4 * c / (s.re * Real.sqrt s.re)) *
        (halfWeight s.re n - halfWeight s.re (n + 1)) := by
  let e := Real.exp (-s.re * Real.sqrt (n : ℝ))
  let d := rootGap n
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hd : 0 ≤ d := rootGap_nonneg n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |E n| * ‖laplaceWeight s n - laplaceWeight s (n + 1)‖ ≤
        c * (n : ℝ) ^ ((1 : ℝ) / 4) * (‖s‖ * e * d) :=
      mul_le_mul hE (laplaceWeight_sub_le s hs.le n) (norm_nonneg _) (by positivity)
    _ = ‖s‖ * c * ((n : ℝ) ^ ((1 : ℝ) / 4) * e) * d := by ring
    _ ≤ ‖s‖ * c * (halfWeight s.re n / Real.sqrt s.re) * d := by
      gcongr
      exact quarterWeight_le s.re hs n
    _ = ‖s‖ * c / Real.sqrt s.re * (halfWeight s.re n * d) := by ring
    _ ≤ ‖s‖ * c / Real.sqrt s.re *
        (4 / s.re * (halfWeight s.re n - halfWeight s.re (n + 1))) :=
      mul_le_mul_of_nonneg_left (halfWeight_gap_le s.re hs hs' n) (by positivity)
    _ = ‖s‖ * (4 * c / (s.re * Real.sqrt s.re)) *
        (halfWeight s.re n - halfWeight s.re (n + 1)) := by ring

private theorem laplaceError_head_le (E : ℕ → ℝ) (s : ℂ) (hs : 0 ≤ s.re) (n : ℕ) :
    ‖(E n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))‖ ≤ ‖s‖ * |E n| := by
  have he : Real.exp (-s.re * Real.sqrt (n : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hs (Real.sqrt_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖s‖]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖laplaceWeight s n - laplaceWeight s (n + 1)‖ ≤
        ‖s‖ * Real.exp (-s.re * Real.sqrt (n : ℝ)) * rootGap n :=
      laplaceWeight_sub_le s hs n
    _ ≤ ‖s‖ * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (rootGap_le_one n)
        (rootGap_nonneg n) (by positivity)
    _ = ‖s‖ := by ring

private theorem laplaceError_sum_norm_le (E : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (X : ℕ)
    (hE : ∀ n ≥ X, |E n| ≤ c * (n : ℝ) ^ ((1 : ℝ) / 4))
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) (J : ℕ) :
    ∑ n ∈ range J, ‖(E n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))‖ ≤
      ‖s‖ * ((∑ n ∈ range X, |E n|) + 4 * c / (s.re * Real.sqrt s.re)) := by
  classical
  let C := 4 * c / (s.re * Real.sqrt s.re)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htele :
      ∑ n ∈ range J, (halfWeight s.re n - halfWeight s.re (n + 1)) ≤ 1 := by
    have hsum :
        ∑ n ∈ range J, (halfWeight s.re n - halfWeight s.re (n + 1)) =
          halfWeight s.re 0 - halfWeight s.re J := by
      induction J with
      | zero => simp
      | succ J hJ =>
        rw [sum_range_succ, hJ]
        ring
    rw [hsum]
    simp [halfWeight, (Real.exp_pos _).le]
  have hfinite :
      ∑ n ∈ range J, (if n < X then |E n| else 0) ≤ ∑ n ∈ range X, |E n| := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => abs_nonneg (E n))
    intro n hn
    exact mem_range.mpr (mem_filter.mp hn).2
  calc
    _ ≤ ∑ n ∈ range J, (‖s‖ * (if n < X then |E n| else 0) +
        ‖s‖ * C * (halfWeight s.re n - halfWeight s.re (n + 1))) := by
      refine sum_le_sum fun n _ => ?_
      by_cases hn : n < X
      · rw [ite_eq_left hn]
        exact (laplaceError_head_le E s hs.le n).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (norm_nonneg _) hC)
            (halfWeight_sub_nonneg s.re hs.le n)))
      · rw [ite_eq_right hn, mul_zero, zero_add]
        exact laplaceError_tail_le E c hc s hs hs' n (hE n (Nat.le_of_not_gt hn))
    _ = ‖s‖ * (∑ n ∈ range J, if n < X then |E n| else 0) +
          ‖s‖ * C * ∑ n ∈ range J, (halfWeight s.re n - halfWeight s.re (n + 1)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ ‖s‖ * (∑ n ∈ range X, |E n|) + ‖s‖ * C * 1 := by
      gcongr
    _ = _ := by dsimp [C]; ring

theorem summable_laplaceError (E : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (X : ℕ)
    (hE : ∀ n ≥ X, |E n| ≤ c * (n : ℝ) ^ ((1 : ℝ) / 4))
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) :
    Summable fun n => (E n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1)) :=
  summable_norm_iff.mp <|
    summable_of_sum_range_le (fun _ => norm_nonneg _)
      (laplaceError_sum_norm_le E c hc X hE s hs hs')

theorem laplaceError_norm_le (E : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (X : ℕ)
    (hE : ∀ n ≥ X, |E n| ≤ c * (n : ℝ) ^ ((1 : ℝ) / 4))
    (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) :
    ‖∑' n, (E n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))‖ ≤
      ‖s‖ * ((∑ n ∈ range X, |E n|) + 4 * c / (s.re * Real.sqrt s.re)) := by
  apply (norm_tsum_le_tsum_norm
    (summable_norm_iff.mpr (summable_laplaceError E c hc X hE s hs hs'))).trans
  exact Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    (laplaceError_sum_norm_le E c hc X hE s hs hs')

open Filter in
open scoped Topology in
theorem tendsto_polynomial_mul_laplaceWeight (s : ℂ) (hs : 0 < s.re) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℂ) ^ k * laplaceWeight s N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hroot := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (k : ℝ)) s.re hs).comp
    hroot).congr fun N => ?_
  simp only [Function.comp_apply, laplaceWeight, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.rpow_natCast]

private def continuumPrimitive (s : ℂ) (t : ℝ) : ℂ :=
  (-2 / s) * ((Real.sqrt t : ℂ) + s⁻¹) * Complex.exp (-s * (Real.sqrt t : ℂ))

open MeasureTheory in
private lemma integral_LaplaceWeight_eq (s : ℂ) (hs : s ≠ 0) (T : ℕ) :
    (∫ t in (0 : ℝ)..(T : ℝ), Complex.exp (-s * (Real.sqrt t : ℂ))) =
      continuumPrimitive s T + 2 / s ^ 2 := by
  have hcont : Continuous (continuumPrimitive s) := by unfold continuumPrimitive; fun_prop
  have he : Continuous (fun t : ℝ => Complex.exp (-s * (Real.sqrt t : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg _) hcont.continuousOn
    (f := continuumPrimitive s) (f' := fun t => Complex.exp (-s * (Real.sqrt t : ℂ))) ?_
    (he.intervalIntegrable _ _)]
  · simp only [continuumPrimitive, Real.sqrt_zero, Complex.ofReal_zero, zero_add, mul_zero,
      Complex.exp_zero, mul_one]
    field_simp
    ring
  · intro x hx
    have hsq := (Real.hasDerivAt_sqrt hx.1.ne').ofReal_comp
    have hden : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx.1).ne'
    have h0 := (Complex.hasDerivAt_exp (-s * (Real.sqrt x : ℂ))).comp (Real.sqrt x : ℂ)
      ((hasDerivAt_id (Real.sqrt x : ℂ)).const_mul (-s))
    have hexp := h0.comp_ofReal.scomp x (Real.hasDerivAt_sqrt hx.1.ne')
    have h := ((hsq.add_const s⁻¹).const_mul (-2 / s)).mul hexp
    convert h using 1
    · rfl
    · simp only [Complex.real_smul, Function.comp_apply, mul_one]
      push_cast
      field_simp [hden, hs]
      ring

open Filter in
open scoped Topology in
private lemma tendsto_continuumPrimitive (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun N : ℕ => continuumPrimitive s N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hroot := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hreal (k : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k s.re hs).comp hroot
  have h0 : Tendsto (fun N : ℕ => Real.exp (-s.re * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using hreal 0
  have h1 : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * Real.exp (-s.re * Real.sqrt (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using hreal 1
  have htop : Tendsto (fun N : ℕ => ‖-2 / s‖ *
      (Real.sqrt (N : ℝ) * Real.exp (-s.re * Real.sqrt (N : ℝ)) +
        ‖s⁻¹‖ * Real.exp (-s.re * Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (h1.add (h0.const_mul ‖s⁻¹‖)).const_mul ‖-2 / s‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htop
  simp only [continuumPrimitive, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [← add_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    norm_add_le (Real.sqrt (N : ℝ) : ℂ) s⁻¹

open Filter MeasureTheory in
open scoped Topology in
theorem laplaceMain_limit (s : ℂ) (hs : 0 < s.re) (hs' : s.re ≤ 1) :
    ∃ R : ℂ, ‖R‖ ≤ 4 * ‖s‖ / s.re ∧
      Tendsto (fun J : ℕ => ∑ n ∈ range J,
        (n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) atTop (𝓝 (R + 2 / s ^ 2)) := by
  let F (t : ℝ) := Complex.exp (-s * (Real.sqrt t : ℂ))
  let r (n : ℕ) := laplaceWeight s (n + 1) - ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), F t
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hr (n : ℕ) : ‖r n‖ ≤ (4 * ‖s‖ / s.re) * (halfWeight s.re n - halfWeight s.re (n + 1)) := by
    have hab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hconst : (∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), laplaceWeight s (n + 1)) =
        laplaceWeight s (n + 1) := by simp
    conv_lhs => unfold r; rw [← hconst, ← intervalIntegral.integral_sub
      (intervalIntegrable_const) (hF.intervalIntegrable _ _)]
    have he (t : ℝ) (ht : t ∈ uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
        ‖laplaceWeight s (n + 1) - F t‖ ≤
        ‖s‖ * Real.exp (-s.re * Real.sqrt (n : ℝ)) * rootGap n := by
      rw [uIoc_of_le hab] at ht
      rw [norm_sub_rev]
      refine (exp_difference_le s hs.le (Real.sqrt_le_sqrt ht.2)).trans ?_
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
        exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt ht.1.le) (neg_nonpos.mpr hs.le)
      · unfold rootGap
        exact sub_le_sub_left (Real.sqrt_le_sqrt ht.1.le) _
      · exact sub_nonneg.mpr (Real.sqrt_le_sqrt ht.2)
      · positivity
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
    have hlen : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
      push_cast
      rw [show (n : ℝ) + 1 - n = 1 by ring, abs_one]
    rw [hlen, mul_one] at hi
    exact hi.trans (calc
        _ ≤ ‖s‖ * halfWeight s.re n * rootGap n := by
          gcongr
          · exact rootGap_nonneg n
          · rw [halfWeight, Real.exp_le_exp]
            nlinarith only [mul_nonneg hs.le (Real.sqrt_nonneg (n : ℝ))]
        _ ≤ _ := by
          rw [mul_assoc]
          convert mul_le_mul_of_nonneg_left (halfWeight_gap_le s.re hs hs' n) (norm_nonneg s) using 1
          ring)
  have hhalf : ∀ J : ℕ, ∑ n ∈ range J, (halfWeight s.re n - halfWeight s.re (n + 1)) ≤ 1 := by
    intro J
    have hsum : ∑ n ∈ range J, (halfWeight s.re n - halfWeight s.re (n + 1)) =
        halfWeight s.re 0 - halfWeight s.re J := by
      induction J with
      | zero => simp
      | succ J hJ => rw [sum_range_succ, hJ]; ring
    rw [hsum]
    simp [halfWeight, (Real.exp_pos _).le]
  have hsumr (J : ℕ) : ∑ n ∈ range J, ‖r n‖ ≤ 4 * ‖s‖ / s.re := by
    calc
      _ ≤ ∑ n ∈ range J, (4 * ‖s‖ / s.re) *
          (halfWeight s.re n - halfWeight s.re (n + 1)) := sum_le_sum fun n _ => hr n
      _ ≤ _ := by rw [← mul_sum]; simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hhalf J) (by positivity : 0 ≤ 4 * ‖s‖ / s.re)
  have hsr : Summable (fun n => ‖r n‖) := summable_of_sum_range_le (fun _ => norm_nonneg _) hsumr
  have htel (J : ℕ) :
      ∑ n ∈ range J, (n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1)) =
        (∑ n ∈ range J, laplaceWeight s (n + 1)) - (J : ℂ) * laplaceWeight s J := by
    induction J with
    | zero => simp
    | succ J hJ => rw [sum_range_succ, sum_range_succ, hJ, Nat.cast_succ]; ring
  have hrel (J : ℕ) :
      ∑ n ∈ range J, (n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1)) =
      (∑ n ∈ range J, r n) + (continuumPrimitive s J + 2 / s ^ 2) -
        (J : ℂ) * laplaceWeight s J := by
    rw [htel]
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun n : ℕ => (n : ℝ)) (n := J) (fun k _ => hF.intervalIntegrable k (↑(k + 1 : ℕ)))
    simp only [Nat.cast_zero, F, integral_LaplaceWeight_eq s hs0] at h
    simp only [r, sum_sub_distrib, F, h]
    ring
  have hvanish : Tendsto (fun N : ℕ => (N : ℂ) * laplaceWeight s N) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_polynomial_mul_laplaceWeight s hs 1
  have hlim : Tendsto (fun J => ∑ n ∈ range J,
      (n : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1))) atTop
      (𝓝 ((∑' n, r n) + 2 / s ^ 2)) := by
    have h := ((hsr.of_norm.hasSum.tendsto_sum_nat.add
      ((tendsto_continuumPrimitive s hs).add_const (2 / s ^ 2))).sub hvanish).congr (fun J => (hrel J).symm)
    simpa only [zero_add, sub_zero] using h
  exact ⟨∑' n, r n,
    (norm_tsum_le_tsum_norm hsr).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hsumr), hlim⟩

private lemma sum_laplaceWeight_from (s : ℂ) (m : ℕ) (J : ℕ) (h : m ≤ J) :
    ∑ n ∈ range J, (if m ≤ n then laplaceWeight s n - laplaceWeight s (n + 1) else 0) =
      laplaceWeight s m - laplaceWeight s J := by
  induction J, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply sum_eq_zero
    intro n hn
    rw [ite_eq_right (not_le_of_gt (mem_range.mp hn))]
  | succ J h ih => rw [sum_range_succ, ih, ite_eq_left h]; ring

open Filter in
open scoped Topology in
theorem cumulative_laplace_limit {α : Type*} [DecidableEq α]
    (q : α → ℕ) (A : ℕ → Finset α) (hA : ∀ n p, p ∈ A n ↔ q p ≤ n)
    (s : ℂ) (hS : Summable fun p => laplaceWeight s (q p))
    (hzero : Tendsto (fun N : ℕ => ((A N).card : ℂ) * laplaceWeight s N) atTop (𝓝 0)) :
    Tendsto (fun J : ℕ => ∑ n ∈ range J, ((A n).card : ℂ) *
      (laplaceWeight s n - laplaceWeight s (n + 1))) atTop (𝓝 (∑' p, laplaceWeight s (q p))) := by
  have hfin (J : ℕ) : ∑ n ∈ range J, ((A n).card : ℂ) *
      (laplaceWeight s n - laplaceWeight s (n + 1)) =
      (∑ p ∈ A J, laplaceWeight s (q p)) - ((A J).card : ℂ) * laplaceWeight s J := by
    have hlocal (n : ℕ) (hn : n ∈ range J) :
        ((A n).card : ℂ) * (laplaceWeight s n - laplaceWeight s (n + 1)) =
        ∑ p ∈ A J, if q p ≤ n then laplaceWeight s n - laplaceWeight s (n + 1) else 0 := by
      rw [← sum_filter]
      have heq : (A J).filter (fun p => q p ≤ n) = A n := by
        ext p
        rw [mem_filter, hA, hA]
        exact ⟨And.right, fun hp => ⟨hp.trans (mem_range.mp hn).le, hp⟩⟩
      simp only [heq, sum_const, nsmul_eq_mul]
    calc
      _ = ∑ n ∈ range J, ∑ p ∈ A J,
          if q p ≤ n then laplaceWeight s n - laplaceWeight s (n + 1) else 0 := sum_congr rfl hlocal
      _ = ∑ p ∈ A J, ∑ n ∈ range J,
          if q p ≤ n then laplaceWeight s n - laplaceWeight s (n + 1) else 0 := sum_comm
      _ = ∑ p ∈ A J, (laplaceWeight s (q p) - laplaceWeight s J) :=
        sum_congr rfl fun p hp => sum_laplaceWeight_from s (q p) J ((hA J p).mp hp)
      _ = _ := by simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hcofinal : Tendsto A atTop atTop := by
    refine tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a.sup q, fun J hJ p hp => ?_⟩
    exact (hA J p).mpr ((Finset.le_sup hp).trans hJ)
  have h := (hS.hasSum.comp hcofinal).sub hzero
  simpa only [sub_zero] using h.congr (fun J => (hfin J).symm)

end Hardy1916

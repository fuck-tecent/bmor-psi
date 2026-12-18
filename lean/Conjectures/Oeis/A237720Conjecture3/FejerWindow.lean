import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

/-
Explicit RH short-interval prime theorem via Fejer tent on SchoenfeldRH.Explicit.explicit_formula_mu
and SchoenfeldRH.hasSum_poisson / re_logDeriv_riemannXi_le, together with:
- Bertrand small-x bridge (0 <= x < 2*h)
- Small-ratio Fejer bridge (2*h <= x < 20*h, h >= 3301)
- Pure-integer ladder step bridge (20*h <= x <= X)
- Asymptotic tail for all r >= 4_000_000_000 (Conjecture 1)
-/

namespace A237720C3

open Complex MeasureTheory ArithmeticFunction Real

private lemma ofReal_cpow_eq_exp {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (t : ℂ) ^ z = Complex.exp ((Real.log t : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * z))
      (Complex.exp ((Real.log x : ℂ) * z) * (((x⁻¹ : ℝ) : ℂ) * z)) x := by
    have hdlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      (Real.hasDerivAt_log hx.ne').ofReal_comp
    exact (hdlog.mul_const z).cexp
  have hval : Complex.exp ((Real.log x : ℂ) * z) * (((x⁻¹ : ℝ) : ℂ) * z) = z * (x : ℂ) ^ (z - 1) := by
    rw [← ofReal_cpow_eq_exp hx z, Complex.ofReal_inv,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one, div_eq_mul_inv]
    ring
  rw [hval] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact ofReal_cpow_eq_exp ht z

private lemma hasDerivAt_shift_cpow {x u : ℝ} (hpos : 0 < x + u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((x + t : ℝ) : ℂ) ^ z) (z * ((x + u : ℝ) : ℂ) ^ (z - 1)) u := by
  have hd1 := hasDerivAt_ofReal_cpow hpos z
  have hd2 : HasDerivAt (fun t : ℝ => x + t) 1 u := (hasDerivAt_id u).const_add x
  simpa only [Function.comp_def, one_smul] using hd1.scomp u hd2

private lemma continuousOn_shift_cpow {x a b : ℝ} (hpos : ∀ t ∈ Set.uIcc a b, 0 < x + t) (z : ℂ) :
    ContinuousOn (fun t : ℝ => ((x + t : ℝ) : ℂ) ^ z) (Set.uIcc a b) :=
  fun t ht => (hasDerivAt_shift_cpow (hpos t ht) z).continuousAt.continuousWithinAt

private lemma fejer_zero_term_bound_A {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) +
        (x : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1))‖ ≤ h / Real.sqrt x := by
  have hρ0 : ρ ≠ 0 := by intro heq; rw [heq] at hρ; norm_num at hρ
  have hρ1 : ρ + 1 ≠ 0 := by
    intro heq; have := congrArg Complex.re heq; simp [hρ] at this; norm_num at this
  have hI1 : ((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - ((x + h : ℝ) : ℂ) ^ (ρ + 1) =
      ∫ u in (0 : ℝ)..h, (ρ + 1) * ((x + h + u : ℝ) : ℂ) ^ ρ := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t : ℝ => ((x + h + t : ℝ) : ℂ) ^ (ρ + 1))
          ((ρ + 1) * ((x + h + u : ℝ) : ℂ) ^ ρ) u := by
      intro u hu
      rw [Set.uIcc_of_le hh.le] at hu
      simpa only [add_sub_cancel_right] using
        hasDerivAt_shift_cpow (x := x + h) (by linarith [hu.1] : 0 < x + h + u) (ρ + 1)
    have hint : IntervalIntegrable (fun u : ℝ => (ρ + 1) * ((x + h + u : ℝ) : ℂ) ^ ρ) volume 0 h := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      exact continuousOn_shift_cpow (fun u hu => by rw [Set.uIcc_of_le hh.le] at hu; linarith [hu.1]) ρ
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [heq]
    have h1 : x + h + h = x + 2 * h := by ring
    have h2 : x + h + 0 = x + h := by ring
    rw [h1, h2]
  have hI2 : ((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1) =
      ∫ u in (0 : ℝ)..h, (ρ + 1) * ((x + u : ℝ) : ℂ) ^ ρ := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t : ℝ => ((x + t : ℝ) : ℂ) ^ (ρ + 1))
          ((ρ + 1) * ((x + u : ℝ) : ℂ) ^ ρ) u := by
      intro u hu
      rw [Set.uIcc_of_le hh.le] at hu
      simpa only [add_sub_cancel_right] using
        hasDerivAt_shift_cpow (x := x) (by linarith [hu.1] : 0 < x + u) (ρ + 1)
    have hint : IntervalIntegrable (fun u : ℝ => (ρ + 1) * ((x + u : ℝ) : ℂ) ^ ρ) volume 0 h := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      exact continuousOn_shift_cpow (fun u hu => by rw [Set.uIcc_of_le hh.le] at hu; linarith [hu.1]) ρ
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [heq]
    simp only [add_zero]
  have hint1 : IntervalIntegrable (fun u : ℝ => (ρ + 1) * ((x + h + u : ℝ) : ℂ) ^ ρ) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    exact continuousOn_shift_cpow (fun u hu => by rw [Set.uIcc_of_le hh.le] at hu; linarith [hu.1]) ρ
  have hint2 : IntervalIntegrable (fun u : ℝ => (ρ + 1) * ((x + u : ℝ) : ℂ) ^ ρ) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    exact continuousOn_shift_cpow (fun u hu => by rw [Set.uIcc_of_le hh.le] at hu; linarith [hu.1]) ρ
  have hnum_eq : ((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) + (x : ℂ) ^ (ρ + 1) =
      ∫ u in (0 : ℝ)..h, (ρ + 1) * (((x + h + u : ℝ) : ℂ) ^ ρ - ((x + u : ℝ) : ℂ) ^ ρ) := by
    have hsplit : ((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) + (x : ℂ) ^ (ρ + 1) =
        (((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - ((x + h : ℝ) : ℂ) ^ (ρ + 1)) -
        (((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) := by ring
    rw [hsplit, hI1, hI2, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; ext u; ring
  have hinner_bound : ∀ u ∈ Set.uIcc (0 : ℝ) h,
      ‖(ρ + 1) * (((x + h + u : ℝ) : ℂ) ^ ρ - ((x + u : ℝ) : ℂ) ^ ρ)‖ ≤
        ‖ρ + 1‖ * ‖ρ‖ * (h / Real.sqrt x) := by
    intro u hu
    rw [Set.uIcc_of_le hh.le] at hu
    have hI3 : ((x + h + u : ℝ) : ℂ) ^ ρ - ((x + u : ℝ) : ℂ) ^ ρ =
        ∫ v in (0 : ℝ)..h, ρ * ((x + u + v : ℝ) : ℂ) ^ (ρ - 1) := by
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun t : ℝ => ((x + u + t : ℝ) : ℂ) ^ ρ)
            (ρ * ((x + u + v : ℝ) : ℂ) ^ (ρ - 1)) v := by
        intro v hv
        rw [Set.uIcc_of_le hh.le] at hv
        exact hasDerivAt_shift_cpow (x := x + u) (by linarith [hu.1, hv.1] : 0 < x + u + v) ρ
      have hint : IntervalIntegrable (fun v : ℝ => ρ * ((x + u + v : ℝ) : ℂ) ^ (ρ - 1)) volume 0 h := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.mul
        exact continuousOn_shift_cpow
          (fun v hv => by rw [Set.uIcc_of_le hh.le] at hv; linarith [hu.1, hv.1]) (ρ - 1)
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [heq]
      have h1 : x + u + h = x + h + u := by ring
      rw [h1, add_zero]
    rw [norm_mul, hI3]
    have hbound_v : ∀ v ∈ Set.uIoc (0 : ℝ) h,
        ‖ρ * ((x + u + v : ℝ) : ℂ) ^ (ρ - 1)‖ ≤ ‖ρ‖ / Real.sqrt x := by
      intro v hv
      rw [Set.uIoc_of_le hh.le] at hv
      have hpos : 0 < x + u + v := by linarith [hu.1, hv.1]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : (ρ - 1).re = -(1 / 2 : ℝ) := by simp [hρ]; norm_num
      rw [hre]
      have hrpow : (x + u + v) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt x)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]
        exact Real.rpow_le_rpow_of_nonpos hx (by linarith [hu.1, hv.1]) (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg ρ)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_v
    rw [sub_zero, abs_of_pos hh] at hint_le
    calc ‖ρ + 1‖ * ‖∫ v in (0 : ℝ)..h, ρ * ((x + u + v : ℝ) : ℂ) ^ (ρ - 1)‖
        ≤ ‖ρ + 1‖ * (‖ρ‖ / Real.sqrt x * h) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = ‖ρ + 1‖ * ‖ρ‖ * (h / Real.sqrt x) := by ring
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u hu => hinner_bound u (Set.uIoc_subset_uIcc hu))
  rw [sub_zero, abs_of_pos hh] at houter
  rw [norm_div, hnum_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hden_pos : 0 < h * ‖ρ‖ * ‖ρ + 1‖ :=
    mul_pos (mul_pos hh (norm_pos_iff.mpr hρ0)) (norm_pos_iff.mpr hρ1)
  rw [div_le_iff₀ hden_pos]
  calc ‖∫ u in (0 : ℝ)..h, (ρ + 1) * (((x + h + u : ℝ) : ℂ) ^ ρ - ((x + u : ℝ) : ℂ) ^ ρ)‖
      ≤ ‖ρ + 1‖ * ‖ρ‖ * (h / Real.sqrt x) * h := houter
    _ = h / Real.sqrt x * (h * ‖ρ‖ * ‖ρ + 1‖) := by ring

private lemma fejer_zero_term_bound_B {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) +
        (x : ℂ) ^ (ρ + 1)) / ((h : ℂ) * ρ * (ρ + 1))‖ * ρ.im ^ 2 ≤
      4 * (x + 2 * h) * Real.sqrt (x + 2 * h) / h := by
  have hρ0 : ρ ≠ 0 := by intro heq; rw [heq] at hρ; norm_num at hρ
  have hρ1 : ρ + 1 ≠ 0 := by
    intro heq; have := congrArg Complex.re heq; simp [hρ] at this; norm_num at this
  have hre : (ρ + 1).re = 3 / 2 := by simp [hρ]; norm_num
  have hpow_norm : ∀ {y : ℝ}, 0 < y → ‖(y : ℂ) ^ (ρ + 1)‖ = y * Real.sqrt y := by
    intro y hy
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]
  have hnum : ‖((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) +
      (x : ℂ) ^ (ρ + 1)‖ ≤ 4 * (x + 2 * h) * Real.sqrt (x + 2 * h) := by
    have h1 := norm_add_le
      (((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1)) ((x : ℂ) ^ (ρ + 1))
    have h2 := norm_sub_le (((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1)) (2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1))
    rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
        hpow_norm (by linarith : 0 < x + 2 * h),
        hpow_norm (by linarith : 0 < x + h)] at h2
    rw [hpow_norm hx] at h1
    have hs1 : Real.sqrt (x + h) ≤ Real.sqrt (x + 2 * h) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt x ≤ Real.sqrt (x + 2 * h) := Real.sqrt_le_sqrt (by linarith)
    have hsq0 : 0 ≤ Real.sqrt (x + 2 * h) := Real.sqrt_nonneg _
    nlinarith
  have him1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have him2 : |ρ.im| ≤ ‖ρ + 1‖ := by
    have : (ρ + 1).im = ρ.im := by simp
    rw [← this]
    exact Complex.abs_im_le_norm (ρ + 1)
  have him_sq : ρ.im ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    calc ρ.im ^ 2 = |ρ.im| * |ρ.im| := by rw [sq, ← abs_mul, abs_mul_self]
      _ ≤ ‖ρ‖ * ‖ρ + 1‖ := mul_le_mul him1 him2 (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hden_pos : 0 < h * ‖ρ‖ * ‖ρ + 1‖ :=
    mul_pos (mul_pos hh (norm_pos_iff.mpr hρ0)) (norm_pos_iff.mpr hρ1)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hh]
  have hnn : 0 ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) + (x : ℂ) ^ (ρ + 1)‖ :=
    norm_nonneg _
  calc ‖((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) + (x : ℂ) ^ (ρ + 1)‖ *
        ρ.im ^ 2 * h
      ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (ρ + 1) + (x : ℂ) ^ (ρ + 1)‖ *
        (‖ρ‖ * ‖ρ + 1‖) * h := by gcongr
    _ ≤ (4 * (x + 2 * h) * Real.sqrt (x + 2 * h)) * (‖ρ‖ * ‖ρ + 1‖) * h := by gcongr
    _ = 4 * (x + 2 * h) * Real.sqrt (x + 2 * h) * (h * ‖ρ‖ * ‖ρ + 1‖) := by ring

private lemma tsum_inv_mul_succ_le :
    Summable (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
    ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 := by
  have htel : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) Filter.atTop (nhds 1) := by
    simp_rw [htel]
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hhs : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) 1).mpr hlim
  exact ⟨hhs.summable, hhs.tsum_eq⟩

private lemma mul_pairE_one {y : ℝ} (hy : 0 < y) (w : ℂ) :
    (y : ℂ) * SchoenfeldRH.Explicit.pairE y 1 w =
      ((y : ℂ) ^ (w + 1) - 1) / (w * (w + 1)) := by
  unfold SchoenfeldRH.Explicit.pairE
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.ofReal_one, one_mul, mul_div_assoc']
  congr 1
  rw [mul_sub, Complex.cpow_add _ _ hy0, Complex.cpow_one]
  have hneg : (y : ℂ) * (y : ℂ) ^ (-1 : ℂ) = 1 := by
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ hy0]
  rw [hneg, mul_comm ((y : ℂ) ^ w)]

private noncomputable def fejerZTerm (x h : ℕ) (ρ : {ρ : ℂ // Complex.riemannXi ρ = 0}) : ℂ :=
  (analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
    ((((x + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((x + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) +
      (x : ℂ) ^ ((ρ : ℂ) + 1)) / ((h : ℂ) * (ρ : ℂ) * ((ρ : ℂ) + 1)))

private noncomputable def fejerTTerm (x h : ℕ) (k : ℕ) : ℂ :=
  (((x + 2 * h : ℝ) : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1) -
    2 * ((x + h : ℝ) : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1) +
    (x : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1)) /
    ((h : ℂ) * SchoenfeldRH.Explicit.trivZero k * (SchoenfeldRH.Explicit.trivZero k + 1))

private noncomputable def fejerS (y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioo 0 y, (Λ n : ℝ) * ((y : ℝ) - (n : ℝ))

private lemma fejer_lhs_le {x h : ℕ} (hh : 1 ≤ h) :
    (1 / (h : ℝ)) * (fejerS (x + 2 * h) - 2 * fejerS (x + h) + fejerS x) ≤
      ∑ n ∈ Finset.Ioo x (x + 2 * h), (Λ n : ℝ) := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hS1_ext : fejerS (x + h) = ∑ n ∈ Finset.Ioo 0 (x + 2 * h),
      if n < x + h then (Λ n : ℝ) * (((x + h : ℕ) : ℝ) - (n : ℝ)) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
  have hS0_ext : fejerS x = ∑ n ∈ Finset.Ioo 0 (x + 2 * h),
      if n < x then (Λ n : ℝ) * ((x : ℝ) - (n : ℝ)) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
  have hRHS_ext : ∑ n ∈ Finset.Ioo x (x + 2 * h), (Λ n : ℝ) =
      ∑ n ∈ Finset.Ioo 0 (x + 2 * h), if x < n then (Λ n : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
  dsimp only [fejerS] at hS1_ext hS0_ext ⊢
  rw [hS1_ext, hS0_ext, hRHS_ext, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mem_Ioo] at hn
  have hΛ : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  push_cast
  by_cases hnx : n < x
  · have hnx1 : n < x + h := by omega
    have hnx2 : ¬ x < n := by omega
    rw [ite_eq_left hnx1, ite_eq_left hnx, ite_eq_right hnx2]
    have : (1 / (h : ℝ)) * ((Λ n : ℝ) * ((x : ℝ) + 2 * (h : ℝ) - (n : ℝ)) -
        2 * ((Λ n : ℝ) * ((x : ℝ) + (h : ℝ) - (n : ℝ))) +
        (Λ n : ℝ) * ((x : ℝ) - (n : ℝ))) = 0 := by ring
    linarith
  · by_cases hnx1 : n < x + h
    · by_cases hneq : n = x
      · subst hneq
        have hlt : ¬ n < n := lt_irrefl n
        rw [ite_eq_left hnx1, ite_eq_right hnx, ite_eq_right hlt]
        have : (1 / (h : ℝ)) * ((Λ n : ℝ) * ((n : ℝ) + 2 * (h : ℝ) - (n : ℝ)) -
            2 * ((Λ n : ℝ) * ((n : ℝ) + (h : ℝ) - (n : ℝ))) + 0) = 0 := by ring
        linarith
      · have hgt : x < n := by omega
        rw [ite_eq_left hnx1, ite_eq_right hnx, ite_eq_left hgt]
        have hle : (n : ℝ) - (x : ℝ) ≤ (h : ℝ) := by
          have : (n : ℝ) ≤ (x : ℝ) + (h : ℝ) := by exact_mod_cast (show n ≤ x + h by omega)
          linarith
        have heq : (1 / (h : ℝ)) * ((Λ n : ℝ) * ((x : ℝ) + 2 * (h : ℝ) - (n : ℝ)) -
            2 * ((Λ n : ℝ) * ((x : ℝ) + (h : ℝ) - (n : ℝ))) + 0) =
            (Λ n : ℝ) * (((n : ℝ) - (x : ℝ)) / (h : ℝ)) := by field_simp [hhR.ne']; ring
        rw [heq]
        have hdiv : ((n : ℝ) - (x : ℝ)) / (h : ℝ) ≤ 1 := (div_le_one hhR).mpr hle
        nlinarith
    · have hgt : x < n := by omega
      rw [ite_eq_right hnx1, ite_eq_right hnx, ite_eq_left hgt]
      have hle : (x : ℝ) + 2 * (h : ℝ) - (n : ℝ) ≤ (h : ℝ) := by
        have : (x : ℝ) + (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show x + h ≤ n by omega)
        linarith
      have heq : (1 / (h : ℝ)) * ((Λ n : ℝ) * ((x : ℝ) + 2 * (h : ℝ) - (n : ℝ)) - 2 * 0 + 0) =
          (Λ n : ℝ) * (((x : ℝ) + 2 * (h : ℝ) - (n : ℝ)) / (h : ℝ)) := by
        field_simp [hhR.ne']; ring
      rw [heq]
      have hdiv : ((x : ℝ) + 2 * (h : ℝ) - (n : ℝ)) / (h : ℝ) ≤ 1 := (div_le_one hhR).mpr hle
      nlinarith

private lemma fejer_triv_re_le {x h : ℕ} (hh : 1 ≤ h) (hx : 2 ≤ x)
    (hTsumm : Summable (fejerTTerm x h)) :
    (∑' k, fejerTTerm x h k).re ≤ 1 := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  rw [Complex.re_tsum hTsumm]
  have hre_k : ∀ k : ℕ, (fejerTTerm x h k).re ≤ (2 / ((h : ℝ) * (x : ℝ))) *
      (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    intro k
    dsimp only [fejerTTerm]
    rw [SchoenfeldRH.Explicit.trivZero_eq_ofReal k]
    set r : ℝ := -(2 * ((k : ℝ) + 1))
    have hr1 : r + 1 = -(2 * (k : ℝ) + 1) := by dsimp [r]; ring
    have hden_eq : (h : ℂ) * (r : ℂ) * ((r : ℂ) + 1) = (((h : ℝ) * r * (r + 1) : ℝ) : ℂ) := by
      push_cast; ring
    have hden_pos : 0 < (h : ℝ) * r * (r + 1) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : r * (r + 1) = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by dsimp [r]; ring
      rw [mul_assoc, this]; positivity
    have hnum_eq : (((x + 2 * h : ℝ) : ℂ) ^ ((r : ℂ) + 1) - 2 * ((x + h : ℝ) : ℂ) ^ ((r : ℂ) + 1) +
        (x : ℂ) ^ ((r : ℂ) + 1)) =
        ((((x : ℝ) + 2 * (h : ℝ)) ^ (r + 1) - 2 * ((x : ℝ) + (h : ℝ)) ^ (r + 1) +
          (x : ℝ) ^ (r + 1) : ℝ) : ℂ) := by
      have hc2 : ((((x : ℝ) + 2 * (h : ℝ)) ^ (r + 1) : ℝ) : ℂ) =
          (((x : ℝ) + 2 * (h : ℝ) : ℝ) : ℂ) ^ ((r + 1 : ℝ) : ℂ) :=
        Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ (x : ℝ) + 2 * (h : ℝ)) (r + 1)
      have hc1 : ((((x : ℝ) + (h : ℝ)) ^ (r + 1) : ℝ) : ℂ) =
          (((x : ℝ) + (h : ℝ) : ℝ) : ℂ) ^ ((r + 1 : ℝ) : ℂ) :=
        Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ (x : ℝ) + (h : ℝ)) (r + 1)
      have hc0 : (((x : ℝ) ^ (r + 1) : ℝ) : ℂ) = ((x : ℝ) : ℂ) ^ ((r + 1 : ℝ) : ℂ) :=
        Complex.ofReal_cpow hxR.le (r + 1)
      have hre : ((r + 1 : ℝ) : ℂ) = (r : ℂ) + 1 := by push_cast; rfl
      conv_rhs =>
        rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
            hc2, hc1, hc0, hre, Complex.ofReal_natCast]
    rw [hden_eq, hnum_eq, ← Complex.ofReal_div, Complex.ofReal_re]
    have hr_neg : r + 1 ≤ -1 := by rw [hr1]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hpow0 : (x : ℝ) ^ (r + 1) ≤ (x : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hr_neg
    have hpow2 : ((x : ℝ) + 2 * (h : ℝ)) ^ (r + 1) ≤ (x : ℝ) ^ (r + 1) :=
      Real.rpow_le_rpow_of_nonpos hxR (by linarith) (by linarith)
    have hpow1 : 0 ≤ ((x : ℝ) + (h : ℝ)) ^ (r + 1) := by positivity
    have hnum_le : ((x : ℝ) + 2 * (h : ℝ)) ^ (r + 1) - 2 * ((x : ℝ) + (h : ℝ)) ^ (r + 1) +
        (x : ℝ) ^ (r + 1) ≤ 2 / (x : ℝ) := by
      rw [Real.rpow_neg_one] at hpow0
      have h2x : 2 * (x : ℝ)⁻¹ = 2 / (x : ℝ) := by rw [div_eq_mul_inv]
      linarith
    have hden_ge : (h : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ (h : ℝ) * r * (r + 1) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : r * (r + 1) = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by dsimp [r]; ring
      rw [mul_assoc, this]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hhR.le
    have h2x_nn : 0 ≤ 2 / (x : ℝ) := by positivity
    have hdk_pos : 0 < (h : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc (((x : ℝ) + 2 * (h : ℝ)) ^ (r + 1) - 2 * ((x : ℝ) + (h : ℝ)) ^ (r + 1) + (x : ℝ) ^ (r + 1)) /
          ((h : ℝ) * r * (r + 1))
        ≤ (2 / (x : ℝ)) / ((h : ℝ) * r * (r + 1)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (2 / (x : ℝ)) / ((h : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
          div_le_div_of_nonneg_left h2x_nn hdk_pos hden_ge
      _ = (2 / ((h : ℝ) * (x : ℝ))) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
          field_simp
  obtain ⟨hs_tel, hval_tel⟩ := tsum_inv_mul_succ_le
  have hre_summ : Summable (fun k : ℕ => (fejerTTerm x h k).re) := Complex.reCLM.summable hTsumm
  have htsum_le := Summable.tsum_le_tsum hre_k hre_summ (hs_tel.mul_left _)
  rw [tsum_mul_left, hval_tel, mul_one] at htsum_le
  have h2hx : 2 / ((h : ℝ) * (x : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hhR hxR)]
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  linarith

private lemma fejer_zero_re_le (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 1 ≤ h) (hx : 2 * h ≤ x) :
    (∑' ρ, fejerZTerm x h ρ).re ≤
      2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
        (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hx2hR : 2 * (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set b : ℝ := (x : ℝ) + 2 * (h : ℝ)
  have hbR : 0 < b := by positivity
  set A : ℝ := (h : ℝ) / Real.sqrt (x : ℝ)
  set B : ℝ := 4 * b * Real.sqrt b / (h : ℝ)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  set β : ℝ := Real.sqrt (B / A)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hB hA)
  have hβ_sq : β ^ 2 = B / A := Real.sq_sqrt (div_pos hB hA).le
  have hAB_eq : B / A = 4 * b * Real.sqrt b * Real.sqrt (x : ℝ) / (h : ℝ) ^ 2 := by
    dsimp [A, B]; field_simp [hhR.ne', (Real.sqrt_pos.mpr hxR).ne']
  have hβ_ge : 2 * (x : ℝ) / (h : ℝ) ≤ β := by
    apply Real.le_sqrt_of_sq_le
    have hsq_b : (x : ℝ) ≤ b := by dsimp [b]; linarith
    have hsb : Real.sqrt (x : ℝ) ≤ Real.sqrt b := Real.sqrt_le_sqrt hsq_b
    rw [hAB_eq, div_pow, div_le_div_iff_of_pos_right (pow_pos hhR 2)]
    have hxx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxR.le
    have h1 : (x : ℝ) * (x : ℝ) ≤ b * (Real.sqrt b * Real.sqrt (x : ℝ)) := by
      calc (x : ℝ) * (x : ℝ) = (x : ℝ) * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by rw [hxx]
        _ ≤ b * (Real.sqrt b * Real.sqrt (x : ℝ)) :=
            mul_le_mul hsq_b (mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg _)) (by positivity) hbR.le
    nlinarith
  have hβ_ge52 : 5 / 2 ≤ β := by
    have : (4 : ℝ) ≤ 2 * (x : ℝ) / (h : ℝ) := by rw [le_div_iff₀ hhR]; linarith
    linarith
  have hβ_le : β ≤ 2 * b / (h : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsb : Real.sqrt (x : ℝ) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by dsimp [b]; linarith)
    rw [hAB_eq, div_pow, div_le_div_iff_of_pos_right (pow_pos hhR 2)]
    have h1 : Real.sqrt b * Real.sqrt (x : ℝ) ≤ b := by
      calc Real.sqrt b * Real.sqrt (x : ℝ) ≤ Real.sqrt b * Real.sqrt b :=
            mul_le_mul_of_nonneg_left hsb (Real.sqrt_nonneg _)
        _ = b := Real.mul_self_sqrt hbR.le
    nlinarith
  have hAB_coeff : A * β + B / β ≤ 4 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) := by
    have h1 : A * β + B / β = 2 * (A * β) := by
      have : B / β = A * β := by
        rw [div_eq_iff hβ_pos.ne']
        calc B = A * (B / A) := by field_simp [hA.ne']
          _ = A * β ^ 2 := by rw [hβ_sq]
          _ = A * β * β := by ring
      linarith
    rw [h1]
    have hsq : (A * β) ^ 2 = 4 * b * Real.sqrt b / Real.sqrt (x : ℝ) := by
      rw [mul_pow, hβ_sq]
      have : A ^ 2 * (B / A) = A * B := by field_simp [hA.ne']
      rw [this]; dsimp [A, B]; field_simp [hhR.ne', (Real.sqrt_pos.mpr hxR).ne']
    have hpoly : b ^ 3 ≤ (x : ℝ) * ((x : ℝ) + 4 * (h : ℝ)) ^ 2 := by
      dsimp [b]
      have hdiff : (x : ℝ) * ((x : ℝ) + 4 * (h : ℝ)) ^ 2 - ((x : ℝ) + 2 * (h : ℝ)) ^ 3 =
          2 * (h : ℝ) * ((x : ℝ) ^ 2 + 2 * (x : ℝ) * (h : ℝ) - 4 * (h : ℝ) ^ 2) := by ring
      have hpos2 : 0 ≤ (x : ℝ) ^ 2 + 2 * (x : ℝ) * (h : ℝ) - 4 * (h : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h4 : (4 * b * Real.sqrt b / Real.sqrt (x : ℝ)) ^ 2 ≤ (4 * ((x : ℝ) + 4 * (h : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hbR.le, Real.sq_sqrt hxR.le, div_le_iff₀ hxR]
      have : (4 : ℝ) ^ 2 * b ^ 2 * b = 16 * b ^ 3 := by ring
      rw [this]; nlinarith
    have h2 : (A * β) ^ 2 ≤ 4 * ((x : ℝ) + 4 * (h : ℝ)) := by
      rw [hsq]
      nlinarith [show 0 ≤ 4 * b * Real.sqrt b / Real.sqrt (x : ℝ) by positivity,
                 show 0 ≤ 4 * ((x : ℝ) + 4 * (h : ℝ)) by positivity]
    have h3 : (A * β) ^ 2 ≤ (2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ))) ^ 2 := by
      have hrhs_sq : (2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ))) ^ 2 = 4 * ((x : ℝ) + 4 * (h : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (x : ℝ) + 4 * (h : ℝ))]; ring
      linarith
    have hAβ_le : A * β ≤ 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) := by
      nlinarith [mul_nonneg hA.le hβ_pos.le, Real.sqrt_nonneg ((x : ℝ) + 4 * (h : ℝ))]
    linarith
  have hpt : ∀ ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      ‖fejerZTerm x h ρ‖ ≤ (A * β + B / β) *
        ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro ρ
    have hρ := SchoenfeldRH.riemannXi_zero_re_of_RH hRH ρ.2
    dsimp only [fejerZTerm]
    rw [norm_mul, Complex.norm_natCast]
    set u := ‖(((x + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((x + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) +
        (x : ℂ) ^ ((ρ : ℂ) + 1)) / ((h : ℂ) * (ρ : ℂ) * ((ρ : ℂ) + 1))‖
    have huA : u ≤ A := fejer_zero_term_bound_A hxR hhR hρ
    have huB : u * (ρ : ℂ).im ^ 2 ≤ B := fejer_zero_term_bound_B hxR hhR hρ
    have hden_pos : 0 < β ^ 2 + (ρ : ℂ).im ^ 2 := by positivity
    have hu_le : u ≤ (A * β + B / β) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2)) := by
      have hmul_eq : (A * β + B / β) * β = A * β ^ 2 + B := by field_simp [hβ_pos.ne']
      rw [← mul_div_assoc, hmul_eq, le_div_iff₀ hden_pos]
      have h1 : u * β ^ 2 ≤ A * β ^ 2 := mul_le_mul_of_nonneg_right huA (sq_nonneg β)
      linarith
    calc (analyticOrderNatAt Complex.riemannXi ρ : ℝ) * u
        ≤ (analyticOrderNatAt Complex.riemannXi ρ : ℝ) *
            ((A * β + B / β) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)
      _ = (A * β + B / β) *
            ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) := by
          ring
  have hP := SchoenfeldRH.hasSum_poisson hRH hβ_pos
  have hPsumm : Summable (fun ρ : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
      (A * β + B / β) * ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) *
        (β / (β ^ 2 + (ρ : ℂ).im ^ 2)))) := hP.summable.mul_left _
  have hZnorm_summ : Summable (fun ρ => ‖fejerZTerm x h ρ‖) :=
    Summable.of_nonneg_of_le (fun ρ => norm_nonneg _) hpt hPsumm
  have hZre_le : (∑' ρ, fejerZTerm x h ρ).re ≤ ∑' ρ, ‖fejerZTerm x h ρ‖ :=
    (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hZnorm_summ)
  have htsum_Z : ∑' ρ, ‖fejerZTerm x h ρ‖ ≤ (A * β + B / β) *
      (Real.log (β / (2 * Real.pi)) / 2 + 7 / 3 / β) := by
    have h1 := Summable.tsum_le_tsum hpt hZnorm_summ hPsumm
    rw [tsum_mul_left, hP.tsum_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (SchoenfeldRH.re_logDeriv_riemannXi_le hβ_ge52) (by positivity))
  have hlog_le : Real.log (β / (2 * Real.pi)) ≤ Real.log (b / (Real.pi * (h : ℝ))) := by
    apply Real.log_le_log (by positivity)
    calc β / (2 * Real.pi) ≤ (2 * b / (h : ℝ)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hβ_le (by positivity)
      _ = b / (Real.pi * (h : ℝ)) := by field_simp [Real.pi_ne_zero, hhR.ne']
  have hinv_le : 7 / 3 / β ≤ 7 * (h : ℝ) / (6 * (x : ℝ)) := by
    calc 7 / 3 / β ≤ 7 / 3 / (2 * (x : ℝ) / (h : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hβ_ge
      _ = 7 * (h : ℝ) / (6 * (x : ℝ)) := by field_simp [hhR.ne', hxR.ne']; ring
  have hbrack_nn : 0 ≤ Real.log (b / (Real.pi * (h : ℝ))) / 2 + 7 * (h : ℝ) / (6 * (x : ℝ)) := by
    have hgt1 : 1 ≤ b / (Real.pi * (h : ℝ)) := by
      rw [one_le_div (by positivity)]
      have : Real.pi < 4 := Real.pi_lt_four
      dsimp [b]; nlinarith
    have hln : 0 ≤ Real.log (b / (Real.pi * (h : ℝ))) := Real.log_nonneg hgt1
    positivity
  have hstep1 : Real.log (β / (2 * Real.pi)) / 2 + 7 / 3 / β ≤
      Real.log (b / (Real.pi * (h : ℝ))) / 2 + 7 * (h : ℝ) / (6 * (x : ℝ)) := by linarith
  calc (∑' ρ, fejerZTerm x h ρ).re
      ≤ (A * β + B / β) * (Real.log (β / (2 * Real.pi)) / 2 + 7 / 3 / β) := hZre_le.trans htsum_Z
    _ ≤ (A * β + B / β) * (Real.log (b / (Real.pi * (h : ℝ))) / 2 + 7 * (h : ℝ) / (6 * (x : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ (4 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ))) *
        (Real.log (b / (Real.pi * (h : ℝ))) / 2 + 7 * (h : ℝ) / (6 * (x : ℝ))) :=
        mul_le_mul_of_nonneg_right hAB_coeff hbrack_nn
    _ = 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
        (Real.log (b / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) := by ring

private lemma fejer_explicit_identity {x h : ℕ} (hh : 1 ≤ h) (hx : 2 ≤ x) :
    Summable (fejerTTerm x h) ∧
    (1 / (h : ℝ)) * (fejerS (x + 2 * h) - 2 * fejerS (x + h) + fejerS x) =
      (h : ℝ) - (∑' ρ, fejerZTerm x h ρ).re - (∑' k, fejerTTerm x h k).re := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hne : ∀ k : ℕ, SchoenfeldRH.Explicit.trivZero k + (1 : ℂ) ≠ 0 := by
    intro k heq
    have hre := congrArg Complex.re heq
    rw [Complex.add_re, SchoenfeldRH.Explicit.trivZero_re, Complex.one_re, Complex.zero_re] at hre
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨hZs0, hTs0, hE0⟩ := SchoenfeldRH.Explicit.explicit_formula_mu x (by omega) 1 (Or.inl one_pos) hne
  obtain ⟨hZs1, hTs1, hE1⟩ := SchoenfeldRH.Explicit.explicit_formula_mu (x + h) (by omega) 1 (Or.inl one_pos) hne
  obtain ⟨hZs2, hTs2, hE2⟩ := SchoenfeldRH.Explicit.explicit_formula_mu (x + 2 * h) (by omega) 1 (Or.inl one_pos) hne
  simp only [Real.rpow_one] at hE0 hE1 hE2
  have hS_eq : ∀ y : ℕ, 1 ≤ y →
      ((fejerS y : ℝ) : ℂ) =
        (y : ℂ) * (((∑ n ∈ Finset.Ioo 0 y, (Λ n : ℝ) * (1 - (n : ℝ) / (y : ℝ)) : ℝ)) : ℂ) := by
    intro y hy
    have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; dsimp only [fejerS]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp [hy0]
  have hZterm_eq : ∀ ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      fejerZTerm x h ρ = (1 / (h : ℂ)) *
        (((x + 2 * h : ℕ) : ℂ) * ((analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 ρ)
          - 2 * (((x + h : ℕ) : ℂ) * ((analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 ρ))
          + (x : ℂ) * ((analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE (x : ℝ) 1 ρ)) := by
    intro ρ
    have hmul2 : ((x + 2 * h : ℕ) : ℂ) * SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 ρ =
        (((x + 2 * h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
      have := mul_pairE_one (by positivity : (0 : ℝ) < ((x + 2 * h : ℕ) : ℝ)) (ρ : ℂ)
      rw [Complex.ofReal_natCast] at this
      have hc : (((x + 2 * h : ℕ) : ℝ) : ℂ) = ((x + 2 * h : ℝ) : ℂ) := by push_cast; ring
      rw [← hc, Complex.ofReal_natCast]
      exact this
    have hmul1 : ((x + h : ℕ) : ℂ) * SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 ρ =
        (((x + h : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
      have := mul_pairE_one (by positivity : (0 : ℝ) < ((x + h : ℕ) : ℝ)) (ρ : ℂ)
      rw [Complex.ofReal_natCast] at this
      have hc : (((x + h : ℕ) : ℝ) : ℂ) = ((x + h : ℝ) : ℂ) := by push_cast; ring
      rw [← hc, Complex.ofReal_natCast]
      exact this
    have hmul0 : (x : ℂ) * SchoenfeldRH.Explicit.pairE (x : ℝ) 1 ρ =
        ((x : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
      simpa only [Complex.ofReal_natCast] using mul_pairE_one hxR (ρ : ℂ)
    dsimp only [fejerZTerm]
    rw [mul_left_comm ((x + 2 * h : ℕ) : ℂ), hmul2,
        mul_left_comm ((x + h : ℕ) : ℂ), hmul1,
        mul_left_comm (x : ℂ), hmul0]
    have hρ0 : (ρ : ℂ) ≠ 0 := SchoenfeldRH.riemannXi_zero_ne_zero ρ.2
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [(SchoenfeldRH.riemannXi_zero_re_mem ρ.2).1]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhR.ne'
    field_simp [hhC, hρ0, hρ1]
    ring
  have hTterm_eq : ∀ k : ℕ,
      fejerTTerm x h k = (1 / (h : ℂ)) *
        (((x + 2 * h : ℕ) : ℂ) * SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k)
          - 2 * (((x + h : ℕ) : ℂ) * SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k))
          + (x : ℂ) * SchoenfeldRH.Explicit.pairE (x : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k)) := by
    intro k
    have hmul2 : ((x + 2 * h : ℕ) : ℂ) *
        SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k) =
        (((x + 2 * h : ℝ) : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1) - 1) /
          (SchoenfeldRH.Explicit.trivZero k * (SchoenfeldRH.Explicit.trivZero k + 1)) := by
      have := mul_pairE_one (by positivity : (0 : ℝ) < ((x + 2 * h : ℕ) : ℝ)) (SchoenfeldRH.Explicit.trivZero k)
      rw [Complex.ofReal_natCast] at this
      have hc : (((x + 2 * h : ℕ) : ℝ) : ℂ) = ((x + 2 * h : ℝ) : ℂ) := by push_cast; ring
      rw [← hc, Complex.ofReal_natCast]
      exact this
    have hmul1 : ((x + h : ℕ) : ℂ) *
        SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k) =
        (((x + h : ℝ) : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1) - 1) /
          (SchoenfeldRH.Explicit.trivZero k * (SchoenfeldRH.Explicit.trivZero k + 1)) := by
      have := mul_pairE_one (by positivity : (0 : ℝ) < ((x + h : ℕ) : ℝ)) (SchoenfeldRH.Explicit.trivZero k)
      rw [Complex.ofReal_natCast] at this
      have hc : (((x + h : ℕ) : ℝ) : ℂ) = ((x + h : ℝ) : ℂ) := by push_cast; ring
      rw [← hc, Complex.ofReal_natCast]
      exact this
    have hmul0 : (x : ℂ) *
        SchoenfeldRH.Explicit.pairE (x : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k) =
        ((x : ℂ) ^ (SchoenfeldRH.Explicit.trivZero k + 1) - 1) /
          (SchoenfeldRH.Explicit.trivZero k * (SchoenfeldRH.Explicit.trivZero k + 1)) := by
      simpa only [Complex.ofReal_natCast] using mul_pairE_one hxR (SchoenfeldRH.Explicit.trivZero k)
    dsimp only [fejerTTerm]
    rw [hmul2, hmul1, hmul0]
    have htk0 : SchoenfeldRH.Explicit.trivZero k ≠ 0 := SchoenfeldRH.Explicit.trivZero_ne_zero k
    have htk1 : SchoenfeldRH.Explicit.trivZero k + 1 ≠ 0 := hne k
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhR.ne'
    field_simp [hhC, htk0, htk1]
    ring
  have hTsumm : Summable (fejerTTerm x h) := by
    rw [show fejerTTerm x h = _ from funext hTterm_eq]
    exact (((hTs2.mul_left _).sub ((hTs1.mul_left _).mul_left 2)).add (hTs0.mul_left _)).mul_left _
  refine ⟨hTsumm, ?_⟩
  have hcomb : (((1 / (h : ℝ)) * (fejerS (x + 2 * h) - 2 * fejerS (x + h) + fejerS x) : ℝ) : ℂ) =
      (h : ℂ) - (∑' ρ, fejerZTerm x h ρ) - (∑' k, fejerTTerm x h k) := by
    have hS2 := hS_eq (x + 2 * h) (by omega)
    have hS1 := hS_eq (x + h) (by omega)
    have hS0 := hS_eq x (by omega)
    rw [hE2] at hS2; rw [hE1] at hS1; rw [hE0] at hS0
    have hmain_y : ∀ y : ℕ, 1 ≤ y →
        (y : ℂ) * SchoenfeldRH.Explicit.pairE (y : ℝ) 1 1 = (((y : ℂ) ^ (2 : ℕ) - 1) / 2) := by
      intro y hy
      have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      have h1 := mul_pairE_one hy0 1
      rw [Complex.ofReal_natCast, show (1 : ℂ) + 1 = (2 : ℕ) by norm_num, Complex.cpow_natCast] at h1
      rw [h1]; congr 1; norm_num
    have hc_y : ∀ y : ℕ, 1 ≤ y →
        (y : ℂ) * ((Real.log (2 * Real.pi) : ℂ) * ((1 - (y : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ)) =
          (Real.log (2 * Real.pi) : ℂ) * ((y : ℂ) - 1) := by
      intro y hy
      have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
      rw [mul_left_comm]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      rw [Real.rpow_neg_one, mul_sub, mul_one, mul_inv_cancel₀ hy0]
    have htsumZ : ∑' ρ, fejerZTerm x h ρ = (1 / (h : ℂ)) *
        (((x + 2 * h : ℕ) : ℂ) * (∑' (ρ : { ρ : ℂ // Complex.riemannXi ρ = 0 }),
            (analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 ρ)
          - 2 * (((x + h : ℕ) : ℂ) * (∑' (ρ : { ρ : ℂ // Complex.riemannXi ρ = 0 }),
            (analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 ρ))
          + (x : ℂ) * (∑' (ρ : { ρ : ℂ // Complex.riemannXi ρ = 0 }),
            (analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
            SchoenfeldRH.Explicit.pairE (x : ℝ) 1 ρ)) := by
      rw [show fejerZTerm x h = _ from funext hZterm_eq, tsum_mul_left]
      congr 1
      rw [Summable.tsum_add ((hZs2.mul_left _).sub ((hZs1.mul_left _).mul_left 2)) (hZs0.mul_left _),
          Summable.tsum_sub (hZs2.mul_left _) ((hZs1.mul_left _).mul_left 2),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have htsumT : ∑' k, fejerTTerm x h k = (1 / (h : ℂ)) *
        (((x + 2 * h : ℕ) : ℂ) * (∑' k, SchoenfeldRH.Explicit.pairE ((x + 2 * h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k))
          - 2 * (((x + h : ℕ) : ℂ) * (∑' k, SchoenfeldRH.Explicit.pairE ((x + h : ℕ) : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k)))
          + (x : ℂ) * (∑' k, SchoenfeldRH.Explicit.pairE (x : ℝ) 1 (SchoenfeldRH.Explicit.trivZero k))) := by
      rw [show fejerTTerm x h = _ from funext hTterm_eq, tsum_mul_left]
      congr 1
      rw [Summable.tsum_add ((hTs2.mul_left _).sub ((hTs1.mul_left _).mul_left 2)) (hTs0.mul_left _),
          Summable.tsum_sub (hTs2.mul_left _) ((hTs1.mul_left _).mul_left 2),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhR.ne'
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hS2, hS1, hS0, htsumZ, htsumT]
    simp only [mul_sub]
    rw [hmain_y (x + 2 * h) (by omega), hmain_y (x + h) (by omega), hmain_y x (by omega),
        hc_y (x + 2 * h) (by omega), hc_y (x + h) (by omega), hc_y x (by omega)]
    have hmain_alg : (1 / (h : ℂ)) *
        (((((x + 2 * h : ℕ) : ℂ) ^ (2 : ℕ) - 1) / 2 - (Real.log (2 * Real.pi) : ℂ) * (((x + 2 * h : ℕ) : ℂ) - 1)) -
          2 * (((((x + h : ℕ) : ℂ) ^ (2 : ℕ) - 1) / 2 - (Real.log (2 * Real.pi) : ℂ) * (((x + h : ℕ) : ℂ) - 1))) +
          ((((x : ℂ) ^ (2 : ℕ) - 1) / 2 - (Real.log (2 * Real.pi) : ℂ) * ((x : ℂ) - 1)))) = (h : ℂ) := by
      push_cast
      field_simp [hhC]
      ring
    linear_combination hmain_alg
  have := congrArg Complex.re hcomb
  simpa only [Complex.ofReal_re, Complex.sub_re, Complex.natCast_re] using this

theorem fejer_tent_prime_sum_lower (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 1 ≤ h) (hx : 2 * h ≤ x) :
    (h : ℝ) - 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) - 1
      ≤ ∑ n ∈ Finset.Ioo x (x + 2 * h), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  obtain ⟨hTsumm, hid⟩ := fejer_explicit_identity hh (by omega : 2 ≤ x)
  have h1 := fejer_lhs_le (x := x) hh
  have h2 := fejer_triv_re_le hh (by omega : 2 ≤ x) hTsumm
  have h3 := fejer_zero_re_le hRH hh hx
  linarith

/-- Schoenfeld psi upper bound for all y >= 73.2. -/
private lemma psi_le_11_10 (hRH : RiemannHypothesis) {y : ℝ} (hy : 73.2 ≤ y) :
    Chebyshev.psi y ≤ (11 / 10 : ℝ) * y := by
  have hy0 : 0 < y := by linarith
  have hψ : Chebyshev.psi y ≤ y + Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
    by_cases hsm : y ≤ 30000
    · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_small y hy hsm)).2
      linarith
    · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_large_of_RH hRH y (le_of_not_ge hsm))).2
      linarith
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) / Real.exp 1 := by
    have h1 := SchoenfeldRH.Large.log_le_two_sqrt_div_e (Real.sqrt_pos.mpr hy0)
    rw [Real.log_sqrt hy0.le] at h1
    have h2 : 2 * (2 * Real.sqrt (Real.sqrt y) / Real.exp 1) =
        4 * Real.sqrt (Real.sqrt y) / Real.exp 1 := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_sq : Real.log y ^ 2 ≤ (16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y := by
    have h2 : Real.log y ≤ (4 / (271 / 100 : ℝ)) * Real.sqrt (Real.sqrt y) := by
      have : 4 * Real.sqrt (Real.sqrt y) / Real.exp 1 ≤
          4 * Real.sqrt (Real.sqrt y) / (271 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) he
      linarith
    calc Real.log y ^ 2
        ≤ ((4 / (271 / 100 : ℝ)) * Real.sqrt (Real.sqrt y)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn h2 2
      _ = (16 / (271 / 100 : ℝ) ^ 2) * (Real.sqrt (Real.sqrt y) ^ 2) := by ring
      _ = (16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have herr : Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) ≤ (1 / 10 : ℝ) * y := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : Real.sqrt y * Real.log y ^ 2 ≤ (16 / (271 / 100 : ℝ) ^ 2) * y := by
      calc Real.sqrt y * Real.log y ^ 2
          ≤ Real.sqrt y * ((16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
        _ = (16 / (271 / 100 : ℝ) ^ 2) * (Real.sqrt y ^ 2) := by ring
        _ = (16 / (271 / 100 : ℝ) ^ 2) * y := by rw [Real.sq_sqrt hy0.le]
    nlinarith
  linarith

private lemma psi_le_11_10_add_80 (hRH : RiemannHypothesis) {y : ℝ} (hy : 0 ≤ y) :
    Chebyshev.psi y ≤ (11 / 10 : ℝ) * y + 80 := by
  by_cases h73 : 73.2 ≤ y
  · linarith [psi_le_11_10 hRH h73]
  · have hmono : Chebyshev.psi y ≤ Chebyshev.psi 73.2 := Chebyshev.psi_mono (le_of_not_ge h73)
    have hsm := (abs_lt.mp (SchoenfeldRH.schoenfeld_small 73.2 (by norm_num) (by norm_num))).2
    have hlog73 : Real.log (73.2 : ℝ) ≤ 43 / 10 := by
      have h1 : (73.2 : ℝ) ≤ Real.exp (43 / 10 : ℝ) := by
        have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (73.2 : ℝ) ^ (10 : ℕ) ≤ (Real.exp (43 / 10 : ℝ)) ^ (10 : ℕ) := by
          rw [← Real.exp_nat_mul]
          have h43 : ((10 : ℕ) : ℝ) * (43 / 10 : ℝ) = ((43 : ℕ) : ℝ) * 1 := by norm_num
          rw [h43, Real.exp_nat_mul]
          have hp : (2718 / 1000 : ℝ) ^ (43 : ℕ) ≤ Real.exp 1 ^ (43 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he 43
          have hnum : (73.2 : ℝ) ^ (10 : ℕ) ≤ (2718 / 1000 : ℝ) ^ (43 : ℕ) := by norm_num
          exact hnum.trans hp
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h10
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    have hsq73 : Real.sqrt (73.2 : ℝ) ≤ 86 / 10 := by rw [Real.sqrt_le_iff]; norm_num
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hlog0 : 0 ≤ Real.log (73.2 : ℝ) := Real.log_nonneg (by norm_num)
    have herr : Real.sqrt (73.2 : ℝ) * Real.log (73.2 : ℝ) ^ 2 / (8 * Real.pi) ≤ 68 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hl2 : Real.log (73.2 : ℝ) ^ 2 ≤ (43 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 hlog73 2
      nlinarith [Real.sqrt_nonneg (73.2 : ℝ)]
    linarith

private lemma psi_le_six_mul {y : ℝ} (hy : 0 ≤ y) : Chebyshev.psi y ≤ 6 * y := by
  have h1 := Chebyshev.psi_le_const_mul_self hy
  have h4 : Real.log 4 + 4 ≤ 6 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 hy)

private lemma psi_sub_theta_le_13000 (hRH : RiemannHypothesis) {b : ℝ} (hb : 13000 ≤ b) :
    Chebyshev.psi b - Chebyshev.theta b ≤ (17 / 10 : ℝ) * Real.sqrt b + 80 := by
  have hb0 : 0 < b := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi b
  rw [show b ^ (2 : ℝ)⁻¹ = Real.sqrt b by rw [Real.sqrt_eq_rpow]; norm_num] at hcp
  have hsq_ge : (73.2 : ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h1 : Chebyshev.psi (Real.sqrt b) ≤ (11 / 10 : ℝ) * Real.sqrt b := psi_le_11_10 hRH hsq_ge
  have h2 : Chebyshev.psi (b ^ (3 : ℝ)⁻¹) ≤ (11 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ + 80 :=
    psi_le_11_10_add_80 hRH (by positivity)
  have h3 : Chebyshev.psi (b ^ (5 : ℝ)⁻¹) ≤ 6 * b ^ (5 : ℝ)⁻¹ := psi_le_six_mul (by positivity)
  have hb6 : (48 / 10 : ℝ) ≤ b ^ (6 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hb0.le (by norm_num : (0 : ℝ) < 6)]
    norm_num; linarith
  have h3_le : b ^ (3 : ℝ)⁻¹ ≤ (10 / 48 : ℝ) * Real.sqrt b := by
    have : (48 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (48 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹
          ≤ b ^ (6 : ℝ)⁻¹ * b ^ (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb6 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  have hb10 : (17 : ℝ) ≤ b ^ (3 / 10 : ℝ) := by
    have hp : (17 : ℝ) ^ (10 : ℕ) ≤ b ^ (3 : ℕ) := by
      have : (13000 : ℝ) ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 3
      norm_num at this ⊢; linarith
    have h10 : ((17 : ℝ) ^ (10 : ℝ)) ^ (10 : ℝ)⁻¹ ≤ (b ^ (3 : ℝ)) ^ (10 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hp
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hb0.le] at h10
    norm_num at h10
    exact h10
  have h5_le : b ^ (5 : ℝ)⁻¹ ≤ (1 / 17 : ℝ) * Real.sqrt b := by
    have : (17 : ℝ) * b ^ (5 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (17 : ℝ) * b ^ (5 : ℝ)⁻¹
          ≤ b ^ (3 / 10 : ℝ) * b ^ (5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb10 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  linarith [Real.sqrt_nonneg b]

private lemma psi_sub_theta_le_60000 (hRH : RiemannHypothesis) {b : ℝ} (hb : 60000 ≤ b) :
    Chebyshev.psi b - Chebyshev.theta b ≤ (3 / 2 : ℝ) * Real.sqrt b + 80 := by
  have hb0 : 0 < b := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi b
  rw [show b ^ (2 : ℝ)⁻¹ = Real.sqrt b by rw [Real.sqrt_eq_rpow]; norm_num] at hcp
  have hsq_ge : (73.2 : ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h1 : Chebyshev.psi (Real.sqrt b) ≤ (11 / 10 : ℝ) * Real.sqrt b := psi_le_11_10 hRH hsq_ge
  have h2 : Chebyshev.psi (b ^ (3 : ℝ)⁻¹) ≤ (11 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ + 80 :=
    psi_le_11_10_add_80 hRH (by positivity)
  have h3 : Chebyshev.psi (b ^ (5 : ℝ)⁻¹) ≤ 6 * b ^ (5 : ℝ)⁻¹ := psi_le_six_mul (by positivity)
  have hb6 : (62 / 10 : ℝ) ≤ b ^ (6 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hb0.le (by norm_num : (0 : ℝ) < 6)]
    norm_num; linarith
  have h3_le : b ^ (3 : ℝ)⁻¹ ≤ (10 / 62 : ℝ) * Real.sqrt b := by
    have : (62 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (62 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹
          ≤ b ^ (6 : ℝ)⁻¹ * b ^ (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb6 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  have hb10 : (27 : ℝ) ≤ b ^ (3 / 10 : ℝ) := by
    have hp : (27 : ℝ) ^ (10 : ℕ) ≤ b ^ (3 : ℕ) := by
      have : (60000 : ℝ) ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 3
      norm_num at this ⊢; linarith
    have h10 : ((27 : ℝ) ^ (10 : ℝ)) ^ (10 : ℝ)⁻¹ ≤ (b ^ (3 : ℝ)) ^ (10 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hp
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hb0.le] at h10
    norm_num at h10
    exact h10
  have h5_le : b ^ (5 : ℝ)⁻¹ ≤ (1 / 27 : ℝ) * Real.sqrt b := by
    have : (27 : ℝ) * b ^ (5 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (27 : ℝ) * b ^ (5 : ℝ)⁻¹
          ≤ b ^ (3 / 10 : ℝ) * b ^ (5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb10 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  linarith [Real.sqrt_nonneg b]

/-- If there is no prime in (x, x + 2*h), the Lambda sum is bounded by psi(x+2h) - theta(x+2h). -/
private lemma sum_vonMangoldt_Ioo_le_psi_sub_theta {x h : ℕ}
    (hno : ∀ p : ℕ, x < p → p < x + 2 * h → ¬ p.Prime) :
    ∑ n ∈ Finset.Ioo x (x + 2 * h), (Λ n : ℝ) ≤
      Chebyshev.psi ((x : ℝ) + 2 * (h : ℝ)) - Chebyshev.theta ((x : ℝ) + 2 * (h : ℝ)) := by
  classical
  have hcast : ((x + 2 * h : ℕ) : ℝ) = (x : ℝ) + 2 * (h : ℝ) := by push_cast; ring
  rw [← hcast]
  have hpsi : Chebyshev.psi ((x + 2 * h : ℕ) : ℝ) =
      ∑ n ∈ Finset.Ioc 0 (x + 2 * h), (Λ n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  have htheta : Chebyshev.theta ((x + 2 * h : ℕ) : ℝ) =
      ∑ n ∈ (Finset.Ioc 0 (x + 2 * h)).filter Nat.Prime, (Λ n : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 (x + 2 * h)) Nat.Prime (fun n => (Λ n : ℝ))
  have hdiff : Chebyshev.psi ((x + 2 * h : ℕ) : ℝ) - Chebyshev.theta ((x + 2 * h : ℕ) : ℝ) =
      ∑ n ∈ (Finset.Ioc 0 (x + 2 * h)).filter (fun n => ¬ n.Prime), (Λ n : ℝ) := by
    rw [hpsi, htheta]; linarith
  rw [hdiff]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro n hn
  rw [Finset.mem_Ioo] at hn
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨by omega, by omega⟩, hno n hn.1 hn.2⟩

/-- Main analytic prime-in-window theorem (for x >= 2*h, x + 2*h >= 60000). -/
theorem exists_prime_in_Ioo_of_fejer_60000 (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 1 ≤ h) (hx : 2 * h ≤ x) (hb60 : 60000 ≤ x + 2 * h)
    (hineq : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) + 81 < (h : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h := by
  by_contra hnone
  have hno : ∀ p : ℕ, x < p → p < x + 2 * h → ¬ p.Prime := fun p h1 h2 hp => hnone ⟨p, hp, h1, h2⟩
  have hlow := fejer_tent_prime_sum_lower hRH hh hx
  have hup1 := sum_vonMangoldt_Ioo_le_psi_sub_theta hno
  have hb60R : (60000 : ℝ) ≤ (x : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hb60
  have hup2 := psi_sub_theta_le_60000 hRH hb60R
  linarith

/-- Small-x case: 0 <= x < 2*h and 2 <= h via Bertrand's postulate. -/
theorem exists_prime_in_Ioo_small_x {x h : ℕ} (hh : 2 ≤ h) (hx : x < 2 * h) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h := by
  by_cases hx0 : x ≤ 1
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  · obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    exact ⟨p, hp, hgt, by omega⟩

/-- Middle-ratio case: 2*h <= x < 20*h and 3301 <= h. -/
theorem exists_prime_in_Ioo_mid_x (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 3301 ≤ h) (hx1 : 2 * h ≤ x) (hx2 : x < 20 * h) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h := by
  by_contra hnone
  have hno : ∀ p : ℕ, x < p → p < x + 2 * h → ¬ p.Prime := fun p h1 h2 hp => hnone ⟨p, hp, h1, h2⟩
  have hlow := fejer_tent_prime_sum_lower hRH (by omega) hx1
  have hup1 := sum_vonMangoldt_Ioo_le_psi_sub_theta hno
  have hb13 : (13000 : ℝ) ≤ (x : ℝ) + 2 * (h : ℝ) := by
    have : 13000 ≤ x + 2 * h := by omega
    exact_mod_cast this
  have hup2 := psi_sub_theta_le_13000 hRH hb13
  have hhR : (3301 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hx1R : 2 * (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx2R : (x : ℝ) ≤ 20 * (h : ℝ) := by exact_mod_cast hx2.le
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlog : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤ 2 := by
    have hle : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤ Real.exp 2 := by
      have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have h1 : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤ 22 / (314 / 100 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have he2 : (73 / 10 : ℝ) ≤ Real.exp 2 := by
        have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have := pow_le_pow_left₀ (by norm_num) he1 2
        norm_num at this; linarith
      linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hle
  have h73 : 7 * (h : ℝ) / (3 * (x : ℝ)) ≤ 7 / 6 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsq24 : Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) ≤ 5 * Real.sqrt (h : ℝ) := by
    rw [show 5 * Real.sqrt (h : ℝ) = Real.sqrt (25 * (h : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq22 : Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤ 5 * Real.sqrt (h : ℝ) := by
    rw [show 5 * Real.sqrt (h : ℝ) = Real.sqrt (25 * (h : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsh : (57 : ℝ) ≤ Real.sqrt (h : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsh2 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (by linarith)
  have h1 : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) ≤
      2 * (5 * Real.sqrt (h : ℝ)) * (2 + 7 / 6) := by
    apply mul_le_mul (by linarith) (by linarith) (by
      have hgt1 : 1 ≤ ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four; nlinarith
      have := Real.log_nonneg hgt1; positivity) (by positivity)
  nlinarith

/-- Bridge from pure-integer ladder condition to prime in (x, x + 2*h) for ANY x <= X! -/
theorem exists_prime_in_Ioo_of_int_step (hRH : RiemannHypothesis) {x h X m : ℕ}
    (hh : 3301 ≤ h) (hxX : x ≤ X)
    (hlog4 : ((X + 2 * h) * 100) ^ 4 ≤ (314 * h) ^ 4 * 2 ^ m)
    (hstep : (X + 4 * h) * (1041 * m + 5200) ^ 2 < (3000 * (h - 81)) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h := by
  by_cases hx1 : x < 2 * h
  · exact exists_prime_in_Ioo_small_x (by omega) hx1
  by_cases hx2 : x < 20 * h
  · exact exists_prime_in_Ioo_mid_x hRH hh (by omega) hx2
  have hx20 : 20 * h ≤ x := by omega
  have hb60 : 60000 ≤ x + 2 * h := by omega
  apply exists_prime_in_Ioo_of_fejer_60000 hRH (by omega) (by omega) hb60
  have hhR : (3301 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hx20R : 20 * (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
  have hxXR : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have h73 : 7 * (h : ℝ) / (3 * (x : ℝ)) ≤ 7 / 60 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤
      347 * (m : ℝ) / 2000 := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hrat : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤
        (((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul1 : ((x : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) ≤
          ((X : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) := by nlinarith
      have hmul2 : ((X : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) ≤
          ((X : ℝ) + 2 * (h : ℝ)) * 100 * (Real.pi * (h : ℝ)) := by
        have : 314 * (h : ℝ) ≤ 100 * (Real.pi * (h : ℝ)) := by nlinarith
        nlinarith
      linarith
    have hlog4R : (((X : ℝ) + 2 * (h : ℝ)) * 100) ^ (4 : ℕ) ≤
        (314 * (h : ℝ)) ^ (4 : ℕ) * (2 : ℝ) ^ m := by exact_mod_cast hlog4
    have hpow4 : ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) ^ (4 : ℕ) ≤ (2 : ℝ) ^ m := by
      rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    have hlog_pow : 4 * Real.log ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) ≤
        (m : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hpow4
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
    have hlog2 : Real.log 2 ≤ 694 / 1000 := by linarith [Real.log_two_lt_d9]
    have hlog_le1 : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤
        Real.log ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) :=
      Real.log_le_log (by positivity) hrat
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hsq_le : Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq4_le : Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hstepR : ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) ^ 2 <
      (3000 * ((h : ℝ) - 81)) ^ 2 := by
    have h81 : ((h - 81 : ℕ) : ℝ) = (h : ℝ) - 81 := by
      rw [Nat.cast_sub (by omega : 81 ≤ h)]; norm_num
    have hcast : (((X + 4 * h) * (1041 * m + 5200) ^ 2 : ℕ) : ℝ) <
        (((3000 * (h - 81)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hstep
    push_cast [h81] at hcast; exact hcast
  have hsqrt_strict : Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) <
      3000 * ((h : ℝ) - 81) := by
    have hlhs_nn : 0 ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) := by positivity
    have hrhs_nn : 0 ≤ 3000 * ((h : ℝ) - 81) := by linarith
    have hsq_lt : (Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200)) ^ 2 <
        (3000 * ((h : ℝ) - 81)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (X : ℝ) + 4 * (h : ℝ))]; exact hstepR
    nlinarith
  have hcomb : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤
      Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * ((1041 * (m : ℝ) + 5200) / 3000) := by
    have h1 : 2 * (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
        (3 / 2 : ℝ) ≤ (1041 * (m : ℝ) + 5200) / 3000 := by
      have : 2 * (347 * (m : ℝ) / 2000 + 7 / 60) + (3 / 2 : ℝ) =
          (1041 * (m : ℝ) + 5200) / 3000 := by ring
      linarith
    have h2 : 0 ≤ Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ)) := by
      have hgt1 : 1 ≤ ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four; nlinarith
      have := Real.log_nonneg hgt1; positivity
    have h3 : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
        (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) ≤
        2 * Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) *
        (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤
        (3 / 2 : ℝ) * Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) := by linarith
    nlinarith [Real.sqrt_nonneg ((X : ℝ) + 4 * (h : ℝ))]
  linarith

-- ============================================================================
-- Elementary log bounds & Asymptotic tail (r >= 4_000_000_000)
-- ============================================================================

private lemma log_ten_bounds :
    (230249 / 100000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (23027 / 10000 : ℝ) := by
  have hlog2_lo : (6931471 / 10000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hrel : 3 * Real.log 10 = 10 * Real.log 2 - Real.log (128 / 125 : ℝ) := by
    have h1 : (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) / (128 / 125 : ℝ) := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hhi : Real.log (128 / 125 : ℝ) ≤ 3 / 125 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
    linarith
  have hlo : 3 / 128 ≤ Real.log (128 / 125 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
    have hneg : Real.log (125 / 128 : ℝ) = -Real.log (128 / 125 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  constructor <;> linarith

private lemma log_4e9_bounds :
    (22108 / 1000 : ℝ) ≤ Real.log (4000000000 : ℝ) ∧
    Real.log (4000000000 : ℝ) ≤ (22111 / 1000 : ℝ) := by
  have hlog2_lo : (6931471 / 10000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨h10_lo, h10_hi⟩ := log_ten_bounds
  have heq : Real.log (4000000000 : ℝ) = 2 * Real.log 2 + 9 * Real.log 10 := by
    have h1 : (4000000000 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [heq]
  constructor <;> linarith

private lemma log_52_ge : (395 / 100 : ℝ) ≤ Real.log (521 / 10 : ℝ) := by
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨h10_lo, _⟩ := log_ten_bounds
  have heq : Real.log (521 / 10 : ℝ) = 2 * Real.log 10 - Real.log 2 + Real.log (521 / 500 : ℝ) := by
    have h1 : (521 / 10 : ℝ) = ((10 : ℝ) ^ (2 : ℕ) / 2) * (521 / 500 : ℝ) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
        Real.log_pow]
    push_cast; ring
  have hlo : 21 / 521 ≤ Real.log (521 / 500 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 500 / 521 by norm_num)
    have hneg : Real.log (500 / 521 : ℝ) = -Real.log (521 / 500 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  rw [heq]; linarith

private lemma log_2118_le : Real.log (2118 / 100 : ℝ) ≤ (306 / 100 : ℝ) := by
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨_, h10_hi⟩ := log_ten_bounds
  have heq : Real.log (2118 / 100 : ℝ) = Real.log 2 + Real.log 10 + Real.log (2118 / 2000 : ℝ) := by
    have h1 : (2118 / 100 : ℝ) = (2 * 10) * (2118 / 2000 : ℝ) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hhi : Real.log (2118 / 2000 : ℝ) ≤ 118 / 2000 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2118 / 2000 by norm_num)
    linarith
  rw [heq]; linarith

private noncomputable def tailT (r : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((r : ℝ) / 4000000000))))

private lemma tail_scale_bounds {r : ℕ} (hr : 4000000000 ≤ r) :
    1 ≤ tailT r ∧ (r : ℝ) = 4000000000 * tailT r ^ 16 ∧
    Real.sqrt (r : ℝ) = Real.sqrt 4000000000 * tailT r ^ 8 ∧
    (22108 / 1000 : ℝ) ≤ Real.log (r : ℝ) ∧
    Real.log (r : ℝ) ≤ (22111 / 1000 : ℝ) * tailT r ^ 2 ∧
    Real.log (r : ℝ) - 11 / 2 ≤ (16611 / 1000 : ℝ) * tailT r ^ 2 ∧
    Real.log (tailT r ^ 2) = (Real.log (r : ℝ) - Real.log 4000000000) / 8 := by
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set t1 := Real.sqrt ((r : ℝ) / 4000000000)
  set t2 := Real.sqrt t1
  set t3 := Real.sqrt t2
  have ht_def : tailT r = Real.sqrt t3 := rfl
  have ht1_ge : 1 ≤ t1 := Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div (by norm_num)]; exact hR_ge)
  have ht2_ge : 1 ≤ t2 := Real.le_sqrt_of_sq_le (by norm_num; exact ht1_ge)
  have ht3_ge : 1 ≤ t3 := Real.le_sqrt_of_sq_le (by norm_num; exact ht2_ge)
  have ht_ge : 1 ≤ tailT r := by rw [ht_def]; exact Real.le_sqrt_of_sq_le (by norm_num; exact ht3_ge)
  have ht2_eq : tailT r ^ 2 = t3 := by rw [ht_def, Real.sq_sqrt (by linarith)]
  have ht4_eq : tailT r ^ 4 = t2 := by
    rw [show tailT r ^ 4 = (tailT r ^ 2) ^ 2 by ring, ht2_eq, Real.sq_sqrt (by linarith)]
  have ht8_eq : tailT r ^ 8 = t1 := by
    rw [show tailT r ^ 8 = (tailT r ^ 4) ^ 2 by ring, ht4_eq, Real.sq_sqrt (by linarith)]
  have ht16_eq : tailT r ^ 16 = (r : ℝ) / 4000000000 := by
    rw [show tailT r ^ 16 = (tailT r ^ 8) ^ 2 by ring, ht8_eq, Real.sq_sqrt (by positivity)]
  have hR_eq : (r : ℝ) = 4000000000 * tailT r ^ 16 := by rw [ht16_eq]; ring
  have hsqR_eq : Real.sqrt (r : ℝ) = Real.sqrt 4000000000 * tailT r ^ 8 := by
    rw [hR_eq, Real.sqrt_mul (by norm_num), show tailT r ^ 16 = (tailT r ^ 8) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
  obtain ⟨hL0_lo, hL0_hi⟩ := log_4e9_bounds
  have hL_ge : (22108 / 1000 : ℝ) ≤ Real.log (r : ℝ) := hL0_lo.trans (Real.log_le_log (by norm_num) hR_ge)
  have hL_id : Real.log (r : ℝ) = Real.log 4000000000 + 8 * Real.log (tailT r ^ 2) := by
    conv_lhs => rw [hR_eq]
    rw [Real.log_mul (by norm_num) (by positivity),
        show tailT r ^ 16 = (tailT r ^ 2) ^ (8 : ℕ) by ring, Real.log_pow]
    push_cast; ring
  have hlog_t2_le : Real.log (tailT r ^ 2) ≤ tailT r ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ht2_1 : 1 ≤ tailT r ^ 2 := by nlinarith
  refine ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, ?_, ?_, ?_⟩
  · nlinarith only [hL_id, hL0_hi, hlog_t2_le, ht2_1]
  · nlinarith only [hL_id, hL0_hi, hlog_t2_le, ht2_1]
  · linarith only [hL_id]

private lemma tail_hq_bounds {r : ℕ} (hr : 4000000000 ≤ r) :
    let hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
    100000 ≤ hq ∧ 3800 * hq ≤ r ∧
    (hq : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) ∧
    Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) - 1 < (hq : ℝ) := by
  obtain ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, _, hLm_le, _⟩ := tail_scale_bounds hr
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR0_hi : Real.sqrt 4000000000 ≤ (63246 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
    nlinarith only [hsqR_ge, hL_ge]
  have hhq_le : (hq : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) :=
    Nat.floor_le (by linarith only [hprod_ge])
  have hhq_gt : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) - 1 < (hq : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))
    linarith only [this]
  have hhq_ge1 : 100000 ≤ hq := by
    have : (100000 : ℝ) ≤ (hq : ℝ) := by linarith only [hprod_ge, hhq_gt]
    exact_mod_cast this
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by
    have h1 : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) ≤
        (63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10 := by
      have ht8 : 0 ≤ tailT r ^ 8 := by positivity
      have ha : Real.sqrt (r : ℝ) ≤ (63246 : ℝ) * tailT r ^ 8 := by
        rw [hsqR_eq]; exact mul_le_mul_of_nonneg_right hsqR0_hi ht8
      have hb : 0 ≤ Real.log (r : ℝ) - 11 / 2 := by linarith only [hL_ge]
      calc Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)
          ≤ ((63246 : ℝ) * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2) :=
            mul_le_mul ha hLm_le hb (by positivity)
        _ = (63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10 := by ring
    have h2 : tailT r ^ 10 ≤ tailT r ^ 16 := pow_le_pow_right₀ ht_ge (by omega)
    have h3 : (3800 : ℝ) * ((63246 : ℝ) * (16611 / 1000 : ℝ)) ≤ 4000000000 := by norm_num
    have ht10_nn : 0 ≤ tailT r ^ 10 := by positivity
    calc 3800 * (hq : ℝ)
        ≤ 3800 * ((63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10) := by linarith only [hhq_le, h1]
      _ = (3800 * ((63246 : ℝ) * (16611 / 1000 : ℝ))) * tailT r ^ 10 := by ring
      _ ≤ 4000000000 * tailT r ^ 10 := mul_le_mul_of_nonneg_right h3 ht10_nn
      _ ≤ 4000000000 * tailT r ^ 16 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (r : ℝ) := hR_eq.symm
  have hhq_small_nat : 3800 * hq ≤ r := by
    have : ((3800 * hq : ℕ) : ℝ) ≤ (r : ℝ) := by push_cast; exact hhq_small
    exact_mod_cast this
  exact ⟨hhq_ge1, hhq_small_nat, hhq_le, hhq_gt⟩

/-- Tail Step 1 (Conjecture 3): find prime q in (r - 1, r - 1 + 2*hq). -/
private lemma tail_find_q_c3 (hRH : RiemannHypothesis) {r : ℕ} (hr : 4000000000 ≤ r) :
    let hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
    ∃ q : ℕ, q.Prime ∧ r ≤ q ∧ q < r - 1 + 2 * hq := by
  obtain ⟨ht_ge, _, hsqR_eq, hL_ge, hL_le, _, _⟩ := tail_scale_bounds hr
  obtain ⟨hhq_ge1, hhq_small_nat, hhq_le, hhq_gt⟩ := tail_hq_bounds hr
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hR_ge]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhq_small_nat
  have hhq_pos : (0 : ℝ) < (hq : ℝ) := by exact_mod_cast (show 0 < hq by omega)
  have h1 := exists_prime_in_Ioo_of_fejer_60000 hRH (x := r - 1) (h := hq)
    (by omega) (by omega) (by omega) ?_
  · obtain ⟨q, hqp, hqgt, hqlt⟩ := h1
    exact ⟨q, hqp, by omega, hqlt⟩
  · have hcast_x : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast_x]
    have h73 : 7 * (hq : ℝ) / (3 * ((r : ℝ) - 1)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by linarith only [hR_ge])]
      linarith only [hhq_small, hR_ge]
    have hlog_q : Real.log (((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ))) ≤
        Real.log (r : ℝ) / 2 - 395 / 100 := by
      have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
        nlinarith only [hsqR_ge, hL_ge]
      have hhq_lo : (9999 / 10000 : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤ (hq : ℝ) := by
        linarith only [hhq_gt, hprod_ge]
      have hrat : ((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ)) ≤ Real.sqrt (r : ℝ) / (521 / 10 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hR_pos.le
        have hconst : (521 / 10 : ℝ) * (3802 / 3800 : ℝ) ≤
            (31415 / 10000 : ℝ) * ((9999 / 10000 : ℝ) * (16608 / 1000 : ℝ)) := by norm_num
        have hnum_le : (r : ℝ) - 1 + 2 * (hq : ℝ) ≤ (3802 / 3800 : ℝ) * (r : ℝ) := by
          linarith only [hhq_small]
        have h1 : (521 / 10 : ℝ) * (3802 / 3800 : ℝ) * Real.sqrt (r : ℝ) ≤
            Real.pi * ((9999 / 10000 : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))) := by
          have ha : (521 / 10 : ℝ) * (3802 / 3800 : ℝ) ≤
              Real.pi * ((9999 / 10000 : ℝ) * (Real.log (r : ℝ) - 11 / 2)) := by
            have : (16608 / 1000 : ℝ) ≤ Real.log (r : ℝ) - 11 / 2 := by linarith only [hL_ge]
            nlinarith only [hconst, hpi, this]
          nlinarith only [ha, Real.sqrt_nonneg (r : ℝ)]
        have h2 : (521 / 10 : ℝ) * (3802 / 3800 : ℝ) * Real.sqrt (r : ℝ) ≤ Real.pi * (hq : ℝ) := by
          nlinarith only [h1, hhq_lo, Real.pi_pos]
        nlinarith only [h2, hsq, hnum_le, Real.sqrt_nonneg (r : ℝ)]
      have harg_pos : 0 < ((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ)) :=
        div_pos (by linarith only [hR_ge, hhq_pos]) (by positivity)
      calc Real.log (((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ)))
          ≤ Real.log (Real.sqrt (r : ℝ) / (521 / 10 : ℝ)) := Real.log_le_log harg_pos hrat
        _ = Real.log (Real.sqrt (r : ℝ)) - Real.log (521 / 10 : ℝ) :=
            Real.log_div (Real.sqrt_pos.mpr hR_pos).ne' (by norm_num)
        _ = Real.log (r : ℝ) / 2 - Real.log (521 / 10 : ℝ) := by rw [Real.log_sqrt hR_pos.le]
        _ ≤ Real.log (r : ℝ) / 2 - 395 / 100 := by linarith only [log_52_ge]
    have hsq_diff4 : Real.sqrt ((r : ℝ) - 1 + 4 * (hq : ℝ)) ≤ Real.sqrt (r : ℝ) + 2 * Real.log (r : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith only [hsqR_ge, hL_ge], ?_⟩
      have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hR_pos.le
      nlinarith only [hsq, hhq_le, hsqR_ge, hL_ge, sq_nonneg (Real.log (r : ℝ))]
    have hsq_diff2 : Real.sqrt ((r : ℝ) - 1 + 2 * (hq : ℝ)) ≤ Real.sqrt (r : ℝ) + 2 * Real.log (r : ℝ) :=
      (Real.sqrt_le_sqrt (by linarith only [hhq_pos])).trans hsq_diff4
    have hL2_small : Real.log (r : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * Real.sqrt (r : ℝ) := by
      have h1 : Real.log (r : ℝ) ^ 2 ≤ ((22111 / 1000 : ℝ) * tailT r ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hL_ge]) hL_le 2
      have ht48 : tailT r ^ 4 ≤ tailT r ^ 8 := pow_le_pow_right₀ ht_ge (by omega)
      have h2 : (22111 / 1000 : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * 63245 := by norm_num
      have ht4_nn : 0 ≤ tailT r ^ 4 := by positivity
      calc Real.log (r : ℝ) ^ 2
          ≤ (22111 / 1000 : ℝ) ^ 2 * tailT r ^ 4 := by linarith only [h1,
              show ((22111 / 1000 : ℝ) * tailT r ^ 2) ^ 2 = (22111 / 1000 : ℝ) ^ 2 * tailT r ^ 4 by ring]
        _ ≤ ((1 / 100 : ℝ) * 63245) * tailT r ^ 4 := mul_le_mul_of_nonneg_right h2 ht4_nn
        _ ≤ ((1 / 100 : ℝ) * Real.sqrt 4000000000) * tailT r ^ 8 := by
            have := mul_le_mul hsqR0_lo ht48 ht4_nn (by positivity)
            linarith only [this]
        _ = (1 / 100 : ℝ) * Real.sqrt (r : ℝ) := by rw [hsqR_eq]; ring
    have hbrack_nn : 0 ≤ Real.log (((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ))) +
        7 * (hq : ℝ) / (3 * ((r : ℝ) - 1)) := by
      have hgt1 : 1 ≤ ((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four
        nlinarith only [this, hhq_small, hhq_pos, hR_ge]
      have := Real.log_nonneg hgt1
      have hdiv_nn : 0 ≤ 7 * (hq : ℝ) / (3 * ((r : ℝ) - 1)) :=
        div_nonneg (by linarith only [hhq_pos]) (by linarith only [hR_ge])
      linarith only [this, hdiv_nn]
    have hmul1 : 2 * Real.sqrt ((r : ℝ) - 1 + 4 * (hq : ℝ)) *
        (Real.log (((r : ℝ) - 1 + 2 * (hq : ℝ)) / (Real.pi * (hq : ℝ))) + 7 * (hq : ℝ) / (3 * ((r : ℝ) - 1))) ≤
        2 * (Real.sqrt (r : ℝ) + 2 * Real.log (r : ℝ)) * (Real.log (r : ℝ) / 2 - 395 / 100 + 1 / 1000) := by
      apply mul_le_mul (by linarith only [hsq_diff4]) (by linarith only [hlog_q, h73]) hbrack_nn
      linarith only [hsqR_ge, hL_ge]
    nlinarith only [hmul1, hsq_diff2, hL2_small, hsqR_ge, hL_ge, hhq_gt]

/-- Tail Step 2 helper: log and sqrt bounds for the p-window. -/
private lemma tail_p_log_sqrt {r q xp : ℕ} (hr : 4000000000 ≤ r)
    (hq_lo : r - 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ ≤ q)
    (hq_hi : q ≤ r + 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊)
    (hxp20 : 20 * q ≤ xp)
    (hxp_ub : (xp : ℝ) ≤ 4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) * ((r : ℝ) + 1) +
        4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) ^ 2 + 4 * (r : ℝ) + 4) :
    (9994 / 10000 : ℝ) * (r : ℝ) ≤ (q : ℝ) ∧
    Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) ≤ (5 / 8 : ℝ) * Real.log (r : ℝ) + 31 / 100 ∧
    Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13 := by
  obtain ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, _, hLm_le, hlog_t2⟩ := tail_scale_bounds hr
  obtain ⟨hhq_ge1, hhq_small_nat, hhq_le, _⟩ := tail_hq_bounds hr
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hR_ge]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhq_small_nat
  have hhq_nn : (0 : ℝ) ≤ (hq : ℝ) := Nat.cast_nonneg hq
  have hq_geR : (9994 / 10000 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by
    have h1 : ((r - 2 * hq : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
    rw [Nat.cast_sub (by omega : 2 * hq ≤ r), Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith only [h1, hhq_small]
  have hq_leR : (q : ℝ) ≤ (10006 / 10000 : ℝ) * (r : ℝ) := by
    have h1 : (q : ℝ) ≤ ((r + 2 * hq : ℕ) : ℝ) := by exact_mod_cast hq_hi
    push_cast at h1; linarith only [h1, hhq_small]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_geR, hR_pos]
  have hxp_pos : (0 : ℝ) < (xp : ℝ) := by
    have : 20 * (q : ℝ) ≤ (xp : ℝ) := by exact_mod_cast hxp20
    linarith only [this, hq_pos]
  have hxp4_le : (xp : ℝ) + 4 * (q : ℝ) ≤
      (4003 / 1000 : ℝ) * ((r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))) := by
    have hhq_sq : (hq : ℝ) ^ 2 ≤ (r : ℝ) * (hq : ℝ) / 3800 := by nlinarith only [hhq_small, hhq_nn]
    have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
      nlinarith only [hsqR_ge, hL_ge]
    have hRprod : (r : ℝ) * (1000000 : ℝ) ≤ (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) :=
      mul_le_mul_of_nonneg_left hprod_ge hR_pos.le
    have hhq_r : (hq : ℝ) * (r : ℝ) ≤ (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) := by
      have := mul_le_mul_of_nonneg_left hhq_le hR_pos.le
      linarith only [this]
    nlinarith only [hxp_ub, hq_leR, hhq_sq, hhq_r, hRprod, hR_ge, hhq_small]
  refine ⟨hq_geR, ?_, ?_⟩
  · have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hrat : ((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)) ≤
        (2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) ≤
          (2118 / 100 : ℝ) * (31415 / 10000 : ℝ) * (9994 / 10000 : ℝ) := by norm_num
      have h2 : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
          (16611 / 1000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm_le (Real.sqrt_nonneg (r : ℝ))) hR_pos.le
        linarith only [this]
      have hpiq : (31415 / 10000 : ℝ) * ((9994 / 10000 : ℝ) * (r : ℝ)) ≤ Real.pi * (q : ℝ) :=
        mul_le_mul hpi.le hq_geR (by positivity) Real.pi_pos.le
      have h3 := mul_le_mul_of_nonneg_left hpiq
        (show 0 ≤ (2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 by positivity)
      have hnn : 0 ≤ (r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 := by positivity
      have h4 : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) ≤
          (2118 / 100 : ℝ) * (31415 / 10000 : ℝ) * (9994 / 10000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hnn
      linarith only [hxp4_le, hq_pos, h2, h3, h4]
    obtain ⟨hL0_lo, _⟩ := log_4e9_bounds
    calc Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)))
        ≤ Real.log ((2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) :=
          Real.log_le_log (by positivity) hrat
      _ = Real.log (2118 / 100 : ℝ) + Real.log (Real.sqrt (r : ℝ)) + Real.log (tailT r ^ 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hR_pos).ne']
      _ = Real.log (2118 / 100 : ℝ) + Real.log (r : ℝ) / 2 + (Real.log (r : ℝ) - Real.log 4000000000) / 8 := by
          rw [Real.log_sqrt hR_pos.le, hlog_t2]
      _ ≤ (5 / 8 : ℝ) * Real.log (r : ℝ) + 31 / 100 := by linarith only [log_2118_le, hL0_lo]
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq_rhs : ((816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13) ^ 2 =
        (816 / 100 : ℝ) ^ 2 * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by
      have h1 : Real.sqrt 4000000000 ^ 2 = 4000000000 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt (Real.sqrt 4000000000) ^ 2 = Real.sqrt 4000000000 :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      calc ((816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13) ^ 2
          = (816 / 100 : ℝ) ^ 2 * (Real.sqrt 4000000000 ^ 2 * Real.sqrt (Real.sqrt 4000000000) ^ 2) *
              tailT r ^ 26 := by ring
        _ = (816 / 100 : ℝ) ^ 2 * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by rw [h1, h2]
    rw [hsq_rhs]
    have hmul : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
        (16611 / 1000 : ℝ) * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by
      have h1 : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
          (4000000000 * tailT r ^ 16) * ((Real.sqrt 4000000000 * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2)) := by
        rw [← hR_eq, ← hsqR_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm_le (Real.sqrt_nonneg (r : ℝ))) hR_pos.le
      linarith only [h1, show (4000000000 * tailT r ^ 16) *
          ((Real.sqrt 4000000000 * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2)) =
          (16611 / 1000 : ℝ) * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 by ring]
    have hnum : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) ≤ (816 / 100 : ℝ) ^ 2 := by norm_num
    have hnn : 0 ≤ (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hnum hnn
    linarith only [hxp4_le, hmul, h2]

/-- Tail Step 2 (shared geometry): find prime p in (xp, xp + 2*q). -/
private lemma tail_find_p_general (hRH : RiemannHypothesis) {r q xp : ℕ}
    (hr : 4000000000 ≤ r)
    (hq_lo : r - 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ ≤ q)
    (hq_hi : q ≤ r + 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊)
    (hxp_ub : (xp : ℝ) ≤ 4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) * ((r : ℝ) + 1) +
        4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) ^ 2 + 4 * (r : ℝ) + 4) :
    ∃ p : ℕ, p.Prime ∧ xp < p ∧ p < xp + 2 * q := by
  obtain ⟨ht_ge, hR_eq, _, _, hL_le, _, _⟩ := tail_scale_bounds hr
  obtain ⟨_, hhq_small_nat, _, _⟩ := tail_hq_bounds hr
  have hq_ge3301 : 3301 ≤ q := by omega
  by_cases hxp1 : xp < 2 * q
  · exact exists_prime_in_Ioo_small_x (by omega) hxp1
  by_cases hxp2 : xp < 20 * q
  · exact exists_prime_in_Ioo_mid_x hRH hq_ge3301 (by omega) hxp2
  apply exists_prime_in_Ioo_of_fejer_60000 hRH (by omega) (by omega) (by omega)
  obtain ⟨hq_geR, hlog_p, hsq_xp4⟩ := tail_p_log_sqrt hr hq_lo hq_hi (by omega) hxp_ub
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_geR, hR_ge]
  have hxp20R : 20 * (q : ℝ) ≤ (xp : ℝ) := by exact_mod_cast (show 20 * q ≤ xp by omega)
  have hxp_pos : (0 : ℝ) < (xp : ℝ) := by linarith only [hxp20R, hq_pos]
  have h73 : 7 * (q : ℝ) / (3 * (xp : ℝ)) ≤ 7 / 60 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hxp20R]
  have hsq_xp2 : Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13 :=
    (Real.sqrt_le_sqrt (by linarith only [hq_pos])).trans hsq_xp4
  have hcoeff : 2 * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
      (3 / 2 : ℝ) ≤ (3001 / 100 : ℝ) * tailT r ^ 2 := by
    have ht2_1 : 1 ≤ tailT r ^ 2 := by nlinarith only [ht_ge]
    linarith only [hlog_p, h73, hL_le, ht2_1]
  have hbrack_nn : 0 ≤ Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ)) := by
    have hgt1 : 1 ≤ ((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)) := by
      rw [one_le_div (by positivity)]
      have := Real.pi_lt_four
      nlinarith only [this, hxp20R, hq_pos]
    have := Real.log_nonneg hgt1
    have hdiv_nn : 0 ≤ 7 * (q : ℝ) / (3 * (xp : ℝ)) := by positivity
    linarith only [this, hdiv_nn]
  have hprod_le : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
      (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 := by
    set S := (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13
    have hS_nn : 0 ≤ S := by positivity
    have h1 : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
        (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
        (3 / 2 : ℝ) * Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
        S * (2 * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) + (3 / 2 : ℝ)) := by
      have ha : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
          (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) ≤
          2 * S * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsq_xp4]) hbrack_nn
      linarith only [ha, hsq_xp2]
    have h2 := mul_le_mul_of_nonneg_left hcoeff hS_nn
    linarith only [h1, h2, show S * ((3001 / 100 : ℝ) * tailT r ^ 2) =
        (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 by
      dsimp [S]; ring]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hR0_q_lo : (25148 / 100 : ℝ) ≤ Real.sqrt (Real.sqrt 4000000000) := by
    apply Real.le_sqrt_of_sq_le
    have hnum : (25148 / 100 : ℝ) ^ 2 ≤ (63245 : ℝ) := by norm_num
    linarith only [hnum, hsqR0_lo]
  have hfinal : (816 / 100 : ℝ) * (3001 / 100 : ℝ) *
      (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 ≤
      (98 / 100 : ℝ) * (r : ℝ) := by
    have hR0_id : Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000) * Real.sqrt (Real.sqrt 4000000000) =
        4000000000 := by
      rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (by norm_num)]
    have hnum : (816 / 100 : ℝ) * (3001 / 100 : ℝ) ≤ (98 / 100 : ℝ) * (25148 / 100 : ℝ) := by norm_num
    have h1 : (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) ≤
        (98 / 100 : ℝ) * 4000000000 := by
      calc (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000))
          ≤ ((98 / 100 : ℝ) * Real.sqrt (Real.sqrt 4000000000)) *
              (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hnum, hR0_q_lo]) (by positivity)
        _ = (98 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000) *
              Real.sqrt (Real.sqrt 4000000000)) := by ring
        _ = (98 / 100 : ℝ) * 4000000000 := by rw [hR0_id]
    have ht15 : tailT r ^ 15 ≤ tailT r ^ 16 := pow_le_pow_right₀ ht_ge (by omega)
    calc (816 / 100 : ℝ) * (3001 / 100 : ℝ) *
            (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15
        ≤ ((98 / 100 : ℝ) * 4000000000) * tailT r ^ 15 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((98 / 100 : ℝ) * 4000000000) * tailT r ^ 16 := mul_le_mul_of_nonneg_left ht15 (by positivity)
      _ = (98 / 100 : ℝ) * (r : ℝ) := by rw [hR_eq]; ring
  linarith only [hprod_le, hfinal, hq_geR, hR_ge]

/-- Tail theorem for Conjecture 3: every n with Nat.sqrt (n + 2) + 1 >= 4_000_000_000 has a witness (p, q). -/
theorem tail_conj3 (hRH : RiemannHypothesis) {n : ℕ} (hn : 4000000000 ≤ Nat.sqrt (n + 2) + 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ q * q ≤ n + p ∧ n + p < (q + 1) * (q + 1) := by
  set r := Nat.sqrt (n + 2) + 1
  have hr1_sq : (r - 1) * (r - 1) ≤ n + 2 := by
    have : r - 1 = Nat.sqrt (n + 2) := by omega
    rw [this]
    exact Nat.sqrt_le (n + 2)
  have hr_lt : n + 2 < r * r := Nat.lt_succ_sqrt (n + 2)
  obtain ⟨hhq_ge, hhq_small, _, _⟩ := tail_hq_bounds hn
  obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := tail_find_q_c3 hRH hn
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hq_sq_ge : n + 3 ≤ q * q := by
    have : r * r ≤ q * q := Nat.mul_le_mul hq_lo hq_lo
    omega
  set xp : ℕ := q * q - n - 1
  have hxp_ub : (xp : ℝ) ≤ 4 * (hq : ℝ) * ((r : ℝ) + 1) + 4 * (hq : ℝ) ^ 2 + 4 * (r : ℝ) + 4 := by
    have h1 : (xp : ℝ) + ((r - 1 : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 + 1 := by
      have hcast : xp + (r - 1) * (r - 1) ≤ q * q + 1 := by omega
      have hcastR : ((xp + (r - 1) * (r - 1) : ℕ) : ℝ) ≤ ((q * q + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcast
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcastR
      nlinarith only [hcastR]
    have h2 : (q : ℝ) - (r : ℝ) ≤ 2 * (hq : ℝ) := by
      have hcastR : (q : ℝ) ≤ ((r + 2 * hq : ℕ) : ℝ) := by exact_mod_cast (show q ≤ r + 2 * hq by omega)
      push_cast at hcastR; linarith only [hcastR]
    have hq_geR : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
    have hhq0 : (0 : ℝ) ≤ (hq : ℝ) := Nat.cast_nonneg hq
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hdiff : (q : ℝ) ^ 2 - (r - 1 : ℝ) ^ 2 =
        ((q : ℝ) - (r : ℝ)) ^ 2 + 2 * ((q : ℝ) - (r : ℝ)) * (r : ℝ) + 2 * (r : ℝ) - 1 := by ring
    nlinarith only [h1, h2, hdiff, hq_geR, hhq0, hr0]
  obtain ⟨p, hp_prime, hp_gt, hp_lt⟩ :=
    tail_find_p_general hRH (r := r) (q := q) (xp := xp) hn (by omega) (by omega) hxp_ub
  refine ⟨p, q, hp_prime, hq_prime, ?_, ?_, ?_⟩
  · have hq_small : 5 * (q + 1) ≤ 6 * (r - 1) := by omega
    have hq_sq_le : (q + 1) * (q + 1) ≤ 2 * n + 2 := by
      have hq25 : 25 * ((q + 1) * (q + 1)) ≤ 36 * ((r - 1) * (r - 1)) := by nlinarith only [hq_small]
      have hr_big : 1000 ≤ r - 1 := by omega
      have hn_big : 1000 ≤ n := by nlinarith only [hr1_sq, hr_big]
      nlinarith only [hq25, hr1_sq, hn_big]
    have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    dsimp [xp] at hp_lt
    omega
  · dsimp [xp] at hp_gt
    omega
  · have hqexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    dsimp [xp] at hp_lt
    omega

end A237720C3

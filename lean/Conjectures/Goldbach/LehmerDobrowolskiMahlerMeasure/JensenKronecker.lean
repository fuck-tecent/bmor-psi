import Mathlib

namespace LehmerDobrowolski

open Polynomial MeasureTheory

noncomputable def mahler (P : Polynomial ℤ) : ℝ :=
  ‖(P.leadingCoeff : ℂ)‖ *
    ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod

noncomputable def circlePt (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

lemma norm_circlePt (θ : ℝ) : ‖circlePt θ‖ = 1 := by
  unfold circlePt
  have h : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma circlePt_add (θ φ : ℝ) : circlePt (θ + φ) = circlePt θ * circlePt φ := by
  unfold circlePt
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma circlePt_periodic : Function.Periodic circlePt 1 := by
  intro θ
  unfold circlePt
  have h : 2 * Real.pi * Complex.I * ((θ + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma circlePt_conj (θ : ℝ) : starRingEnd ℂ (circlePt θ) = circlePt (-θ) := by
  unfold circlePt
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma continuous_circlePt : Continuous circlePt := by
  unfold circlePt
  fun_prop

lemma norm_circlePt_sub_eq_norm_one_sub (r : ℝ) (θ : ℝ) :
    ‖circlePt θ - (r : ℂ)‖ = ‖(1 : ℂ) - (r : ℂ) * circlePt θ‖ := by
  have h1 : ‖circlePt θ - (r : ℂ)‖ = ‖circlePt θ * ((1 : ℂ) - (r : ℂ) * circlePt (-θ))‖ := by
    congr 1
    have hmul : circlePt θ * circlePt (-θ) = 1 := by
      rw [← circlePt_add]; simp [circlePt]
    calc circlePt θ - (r : ℂ) = circlePt θ - (r : ℂ) * (circlePt θ * circlePt (-θ)) := by rw [hmul, mul_one]
      _ = circlePt θ * ((1 : ℂ) - (r : ℂ) * circlePt (-θ)) := by ring
  rw [h1, norm_mul, norm_circlePt, one_mul]
  rw [← Complex.norm_conj]
  congr 1
  simp [circlePt_conj, Complex.conj_ofReal]

lemma integral_cos_two_pi_mul (n : ℕ) (hn : 0 < n) :
    ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * θ) = 0 := by
  have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * x) / (2 * Real.pi * (n : ℝ)))
        (Real.cos (2 * Real.pi * (n : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (n : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi * (n : ℝ))
    have h2 := h1.sin.div_const (2 * Real.pi * (n : ℝ))
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, mul_one]
    have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    rw [hsin, zero_div]
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, g i θ = ∑ i ∈ s, ∫ θ in a..b, g i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hxint := hg x (Finset.mem_insert_self x s)
    have hsint : IntervalIntegrable (fun θ => ∑ i ∈ s, g i θ) volume a b := by
      have h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
      clear ih hxint hx hg x
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | @insert y t hy iht =>
        simp_rw [Finset.sum_insert hy]
        exact (h y (Finset.mem_insert_self y t)).add
          (iht fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hxint hsint, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

lemma integral_log_norm_exp_sub_of_lt_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..1, Real.log ‖circlePt θ - (r : ℂ)‖ = 0 := by
  simp_rw [norm_circlePt_sub_eq_norm_one_sub]
  let f : ℕ → ℝ → ℝ := fun N θ =>
    ∑ k ∈ Finset.range N, -(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ)
  have hlim : ∀ θ : ℝ, Filter.Tendsto (fun N => f N θ) Filter.atTop
      (nhds (Real.log ‖(1 : ℂ) - (r : ℂ) * circlePt θ‖)) := by
    intro θ
    set z : ℂ := (r : ℂ) * circlePt θ
    have hz : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_circlePt, mul_one]
      exact hr1
    have hsum := Complex.hasSum_taylorSeries_neg_log hz
    have hre : HasSum (fun n : ℕ => (-(z ^ n / (n : ℂ))).re) (Real.log ‖(1 : ℂ) - z‖) := by
      have hneg := hsum.neg
      have hre' := Complex.reCLM.hasSum hneg
      simpa [Complex.log_re] using hre'
    have hshift : HasSum (fun k : ℕ => (-(z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).re)
        (Real.log ‖(1 : ℂ) - z‖) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hre
      simpa [Finset.sum_range_one] using h1
    have hterm : ∀ k : ℕ, (-(z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))).re =
        -(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ) := by
      intro k
      have hzpow : z ^ (k + 1) = ((r ^ (k + 1) : ℝ) : ℂ) * circlePt (((k + 1 : ℕ) : ℝ) * θ) := by
        simp only [z, mul_pow, circlePt, ← Complex.exp_nat_mul]
        congr 1
        · norm_cast
        · congr 1; push_cast; ring
      rw [hzpow]
      have hcexp : (circlePt (((k + 1 : ℕ) : ℝ) * θ)).re = Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ) := by
        unfold circlePt
        have harg : 2 * Real.pi * Complex.I * ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) =
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      have hdiv : ((r ^ (k + 1) : ℝ) : ℂ) * circlePt (((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℂ) =
          (((r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * circlePt (((k + 1 : ℕ) : ℝ) * θ) := by
        push_cast; ring
      rw [hdiv, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcexp]
      ring
    simp_rw [hterm] at hshift
    exact hshift.tendsto_sum_nat
  have hbound : ∀ N θ, ‖f N θ‖ ≤ 1 / (1 - r) := by
    intro N θ
    have h1 : ‖f N θ‖ ≤ ∑ k ∈ Finset.range N, r ^ (k + 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hcos : |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
      have hdiv : r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ r ^ (k + 1) :=
        div_le_self (pow_nonneg hr0 _) (by exact_mod_cast Nat.succ_pos k)
      have hnonneg : 0 ≤ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by positivity
      calc r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ)|
          ≤ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hcos hnonneg
        _ = r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := mul_one _
        _ ≤ r ^ (k + 1) := hdiv
    have h2 : ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ ∑ k ∈ Finset.range N, r ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr0 k) hr1.le
    have h3 : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have hpos : 0 < 1 - r := sub_pos.mpr hr1
      rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 N)) hpos.le
    linarith
  have hmeas : ∀ N, AEStronglyMeasurable (f N) (volume.restrict (Set.uIoc 0 1)) := by
    intro N
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [f]
    fun_prop
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 / (1 - r) : ℝ))
    (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ _ => hbound N θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hlim θ)
  have hzero : ∀ N, ∫ θ in (0 : ℝ)..1, f N θ = 0 := by
    intro N
    have hcont : ∀ k ∈ Finset.range N, IntervalIntegrable
        (fun θ : ℝ => -(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ))
        volume 0 1 := fun k _ =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [integral_finset_sum_real _ _ _ _ hcont]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_mul (k + 1) (Nat.succ_pos k), mul_zero]
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

lemma norm_circlePt_sub_one (θ : ℝ) :
    ‖circlePt θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hsq : ‖circlePt θ - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    have hre : (circlePt θ - 1).re = Real.cos (2 * Real.pi * θ) - 1 := by
      unfold circlePt
      have : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.sub_re, this, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (circlePt θ - 1).im = Real.sin (2 * Real.pi * θ) := by
      unfold circlePt
      have : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.sub_im, this, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
      rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖circlePt θ - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * θ)| := by positivity
  nlinarith

lemma intervalIntegrable_log_two_mul_abs_sin_half :
    IntervalIntegrable (fun θ : ℝ => Real.log (2 * |Real.sin (Real.pi * θ)|)) volume 0 (1 / 2) := by
  have hdom : IntervalIntegrable (fun θ : ℝ => (|Real.log 4| + |Real.log 2|) + 2 * θ ^ (-(1 / 2 : ℝ)))
      volume 0 (1 / 2) := by
    refine intervalIntegrable_const.add ?_
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 2
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => Real.log (2 * |Real.sin (Real.pi * θ)|))
      (volume.restrict (Set.uIoc 0 (1 / 2))) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  refine IntervalIntegrable.mono_fun' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
  rcases hθ with ⟨hθ0, hθhalf⟩
  have hsin_lb : 2 * θ ≤ Real.sin (Real.pi * θ) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * θ)
      (by nlinarith [Real.pi_pos] : Real.pi * θ ≤ Real.pi / 2)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := by linarith
  have hsin_ub : Real.sin (Real.pi * θ) ≤ 1 := Real.sin_le_one _
  rw [abs_of_pos hsin_pos]
  have hlog_ub : Real.log (2 * Real.sin (Real.pi * θ)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_lb : Real.log (4 * θ) ≤ Real.log (2 * Real.sin (Real.pi * θ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog4 : Real.log (4 * θ) = Real.log 4 + Real.log θ :=
    Real.log_mul (by norm_num) hθ0.ne'
  have hlogθ : -Real.log θ ≤ 2 * θ ^ (-(1 / 2 : ℝ)) := by
    have hrpos : 0 < θ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hθ0 _
    have hle : Real.log (θ ^ (-(1 / 2 : ℝ))) ≤ θ ^ (-(1 / 2 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hrpos
    rw [Real.log_rpow hθ0] at hle
    linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : -|Real.log 4| ≤ Real.log 4 := neg_abs_le _
    have h2 : 0 ≤ |Real.log 2| := abs_nonneg _
    linarith
  · have h1 : Real.log 2 ≤ |Real.log 2| := le_abs_self _
    have h2 : 0 ≤ |Real.log 4| := abs_nonneg _
    have h3 : 0 ≤ θ ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hθ0 _).le
    linarith

lemma intervalIntegrable_eq_bounds {f : ℝ → ℝ} {a b a' b' : ℝ}
    (h : IntervalIntegrable f volume a b) (ha : a = a') (hb : b = b') :
    IntervalIntegrable f volume a' b' := by
  subst ha; subst hb; exact h

noncomputable def logTwoSin (θ : ℝ) : ℝ :=
  Real.log (2 * |Real.sin (Real.pi * θ)|)

lemma logTwoSin_periodic : Function.Periodic logTwoSin 1 := by
  intro θ
  unfold logTwoSin
  rw [show Real.pi * (θ + 1) = Real.pi * θ + Real.pi by ring, Real.sin_add_pi, abs_neg]

lemma intervalIntegrable_logTwoSin_half :
    IntervalIntegrable logTwoSin volume 0 (1 / 2) :=
  intervalIntegrable_log_two_mul_abs_sin_half

lemma intervalIntegrable_logTwoSin :
    IntervalIntegrable logTwoSin volume 0 1 := by
  have h1 := intervalIntegrable_logTwoSin_half
  have h2 : IntervalIntegrable logTwoSin volume (1 / 2) 1 := by
    have hcomp := (h1.comp_sub_left (1 : ℝ)).symm
    have hfun : (fun θ : ℝ => logTwoSin (1 - θ)) = logTwoSin := by
      funext θ
      unfold logTwoSin
      rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
    rw [hfun] at hcomp
    exact intervalIntegrable_eq_bounds hcomp (by norm_num) (by norm_num)
  exact h1.trans h2

lemma intervalIntegrable_log_two_mul_abs_sin :
    IntervalIntegrable (fun θ : ℝ => Real.log (2 * |Real.sin (Real.pi * θ)|)) volume 0 1 :=
  intervalIntegrable_logTwoSin

lemma integral_log_two_mul_abs_sin :
    ∫ θ in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * θ)|) = 0 := by
  change ∫ θ in (0 : ℝ)..1, logTwoSin θ = 0
  set I : ℝ := ∫ θ in (0 : ℝ)..1, logTwoSin θ
  have hint := intervalIntegrable_logTwoSin
  have hper := logTwoSin_periodic
  have hcos_eq : ∫ θ in (0 : ℝ)..1, Real.log (2 * |Real.cos (Real.pi * θ)|) = I := by
    have hshift : (fun θ : ℝ => Real.log (2 * |Real.cos (Real.pi * θ)|)) =
        (fun θ : ℝ => logTwoSin (θ + 1 / 2)) := by
      funext θ
      unfold logTwoSin
      rw [show Real.pi * (θ + 1 / 2) = Real.pi * θ + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [hshift, intervalIntegral.integral_comp_add_right logTwoSin (1 / 2)]
    simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq (1 / 2) 0
  have hint_cos : IntervalIntegrable (fun θ : ℝ => Real.log (2 * |Real.cos (Real.pi * θ)|)) volume 0 1 := by
    have h1 : IntervalIntegrable logTwoSin volume (1 / 2) 1 := hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    have h2 : IntervalIntegrable logTwoSin volume 1 (1 / 2 + 1) := by
      have h0 := intervalIntegrable_logTwoSin_half.comp_sub_right (1 : ℝ)
      have hfun : (fun x : ℝ => logTwoSin (x - 1)) = logTwoSin := by
        funext x
        have := (hper (x - 1)).symm
        simpa [sub_add_cancel] using this
      rw [hfun] at h0
      exact intervalIntegrable_eq_bounds h0 (by norm_num) (by norm_num)
    have hper_int : IntervalIntegrable logTwoSin volume (1 / 2) (1 / 2 + 1) := h1.trans h2
    have hcomp := hper_int.comp_add_right (1 / 2)
    have hfun : (fun θ : ℝ => logTwoSin (θ + 1 / 2)) =
        (fun θ : ℝ => Real.log (2 * |Real.cos (Real.pi * θ)|)) := by
      funext θ
      unfold logTwoSin
      rw [show Real.pi * (θ + 1 / 2) = Real.pi * θ + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [hfun] at hcomp
    exact intervalIntegrable_eq_bounds hcomp (by norm_num) (by norm_num)
  have hdouble : ∫ θ in (0 : ℝ)..1, Real.log (2 * |Real.sin (2 * Real.pi * θ)|) = I := by
    have heq : (fun θ : ℝ => logTwoSin (2 * θ)) =
        (fun θ : ℝ => Real.log (2 * |Real.sin (2 * Real.pi * θ)|)) := by
      funext θ; unfold logTwoSin; rw [show Real.pi * (2 * θ) = 2 * Real.pi * θ by ring]
    have h1 : ∫ θ in (0 : ℝ)..(1 / 2), Real.log (2 * |Real.sin (2 * Real.pi * θ)|) = I / 2 := by
      have hsub := intervalIntegral.integral_comp_mul_left logTwoSin (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num : (2 : ℝ) ≠ 0)
      rw [heq] at hsub
      norm_num at hsub
      rw [hsub]; ring
    have h2 : ∫ θ in (1 / 2 : ℝ)..1, Real.log (2 * |Real.sin (2 * Real.pi * θ)|) = I / 2 := by
      have hsub := intervalIntegral.integral_comp_mul_left logTwoSin (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
        (by norm_num : (2 : ℝ) ≠ 0)
      rw [heq] at hsub
      norm_num at hsub
      have hper2 : ∫ u in (1 : ℝ)..2, logTwoSin u = I := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hper.intervalIntegral_add_eq 1 0
      rw [hsub, hper2]; ring
    have hint1 : IntervalIntegrable (fun θ : ℝ => Real.log (2 * |Real.sin (2 * Real.pi * θ)|)) volume 0 (1 / 2) := by
      have h := hint.comp_mul_left (c := (2 : ℝ)) (by norm_num)
      rw [heq] at h
      exact intervalIntegrable_eq_bounds h (by norm_num) (by norm_num)
    have hint2 : IntervalIntegrable (fun θ : ℝ => Real.log (2 * |Real.sin (2 * Real.pi * θ)|)) volume (1 / 2) 1 := by
      have hper12 : IntervalIntegrable logTwoSin volume 1 2 := by
        have h := hint.comp_sub_right (1 : ℝ)
        have hfun : (fun u : ℝ => logTwoSin (u - 1)) = logTwoSin := by
          funext u
          have := (hper (u - 1)).symm
          simpa [sub_add_cancel] using this
        rw [hfun] at h
        exact intervalIntegrable_eq_bounds h (by norm_num) (by norm_num)
      have h := hper12.comp_mul_left (c := (2 : ℝ)) (by norm_num)
      rw [heq] at h
      exact intervalIntegrable_eq_bounds h (by norm_num) (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
    ring
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 →
      Real.log (2 * |Real.sin (2 * Real.pi * θ)|) =
        Real.log (2 * |Real.sin (Real.pi * θ)|) + Real.log (2 * |Real.cos (Real.pi * θ)|) := by
    have hfin : ({0, 1 / 2, 1} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({0, 1 / 2, 1} : Set ℝ)).measure_zero volume
    filter_upwards [hfin] with θ hθ hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    have hθ0 : 0 < θ := hmem.1
    have hθ1 : θ < 1 := lt_of_le_of_ne hmem.2 (fun h => hθ (by simp [h]))
    have hθhalf : θ ≠ 1 / 2 := fun h => hθ (by simp [h])
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hcos_ne : Real.cos (Real.pi * θ) ≠ 0 := by
      intro hc
      rcases lt_or_gt_of_ne hθhalf with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne' hc
      · have hneg : Real.cos (Real.pi * θ) < 0 := by
          rw [show Real.pi * θ = Real.pi - Real.pi * (1 - θ) by ring, Real.cos_pi_sub]
          have := Real.cos_pos_of_mem_Ioo (x := Real.pi * (1 - θ))
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          linarith
        exact hneg.ne hc
    have hmul : 2 * |Real.sin (2 * Real.pi * θ)| =
        (2 * |Real.sin (Real.pi * θ)|) * (2 * |Real.cos (Real.pi * θ)|) := by
      rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
  have hsum := intervalIntegral.integral_congr_ae hae
  change ∫ x in (0 : ℝ)..1, Real.log (2 * |Real.sin (2 * Real.pi * x)|) =
      ∫ x in (0 : ℝ)..1, logTwoSin x + Real.log (2 * |Real.cos (Real.pi * x)|) at hsum
  rw [intervalIntegral.integral_add hint hint_cos, hcos_eq, hdouble] at hsum
  linarith

lemma intervalIntegrable_and_integral_log_norm_exp_sub_nonneg (r : ℝ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖circlePt θ - (r : ℂ)‖) volume 0 1 ∧
      ∫ θ in (0 : ℝ)..1, Real.log ‖circlePt θ - (r : ℂ)‖ = Real.log (max 1 r) := by
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hcont : Continuous (fun θ : ℝ => Real.log ‖circlePt θ - (r : ℂ)‖) := by
      refine Continuous.log (continuous_circlePt.sub continuous_const).norm fun θ => ?_
      have h1 : 1 - r ≤ ‖circlePt θ - (r : ℂ)‖ := by
        have := norm_sub_norm_le (circlePt θ) (r : ℂ)
        rw [norm_circlePt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at this
        linarith
      linarith
    refine ⟨hcont.intervalIntegrable 0 1, ?_⟩
    rw [integral_log_norm_exp_sub_of_lt_one r hr hlt, max_eq_left hlt.le, Real.log_one]
  · simp_rw [Complex.ofReal_one, norm_circlePt_sub_one, max_self, Real.log_one]
    exact ⟨intervalIntegrable_log_two_mul_abs_sin, integral_log_two_mul_abs_sin⟩
  · have hrpos : 0 < r := by linarith
    have hinv0 : 0 ≤ r⁻¹ := by positivity
    have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have heq : ∀ θ : ℝ, Real.log ‖circlePt θ - (r : ℂ)‖ =
        Real.log r + Real.log ‖circlePt θ - ((r⁻¹ : ℝ) : ℂ)‖ := by
      intro θ
      have hnorm : ‖circlePt θ - (r : ℂ)‖ = r * ‖circlePt θ - ((r⁻¹ : ℝ) : ℂ)‖ := by
        rw [norm_circlePt_sub_eq_norm_one_sub r⁻¹ θ]
        have hmul : circlePt θ - (r : ℂ) = -(r : ℂ) * ((1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * circlePt θ) := by
          have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
          push_cast
          calc circlePt θ - (r : ℂ) = -(r : ℂ) * (1 : ℂ) + (r : ℂ) * (r : ℂ)⁻¹ * circlePt θ := by
                rw [mul_inv_cancel₀ hrne]; ring
            _ = -(r : ℂ) * ((1 : ℂ) - (r : ℂ)⁻¹ * circlePt θ) := by ring
        rw [hmul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      have hpos2 : 0 < ‖circlePt θ - ((r⁻¹ : ℝ) : ℂ)‖ := by
        have := norm_sub_norm_le (circlePt θ) ((r⁻¹ : ℝ) : ℂ)
        rw [norm_circlePt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv0] at this
        linarith
      rw [hnorm, Real.log_mul hrpos.ne' hpos2.ne']
    have hcont : Continuous (fun θ : ℝ => Real.log ‖circlePt θ - ((r⁻¹ : ℝ) : ℂ)‖) := by
      refine Continuous.log (continuous_circlePt.sub continuous_const).norm fun θ => ?_
      have := norm_sub_norm_le (circlePt θ) ((r⁻¹ : ℝ) : ℂ)
      rw [norm_circlePt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv0] at this
      linarith
    simp_rw [heq]
    refine ⟨intervalIntegrable_const.add (hcont.intervalIntegrable 0 1), ?_⟩
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul,
      integral_log_norm_exp_sub_of_lt_one r⁻¹ hinv0 hinv1, max_eq_right hgt.le]
    ring

lemma intervalIntegrable_and_integral_log_norm_exp_sub (α : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖circlePt θ - α‖) volume 0 1 ∧
      ∫ θ in (0 : ℝ)..1, Real.log ‖circlePt θ - α‖ = Real.log (max 1 ‖α‖) := by
  have ⟨hint_r, heq_r⟩ := intervalIntegrable_and_integral_log_norm_exp_sub_nonneg ‖α‖ (norm_nonneg α)
  by_cases hα : α = 0
  · subst hα
    simp only [sub_zero, norm_zero, Complex.ofReal_zero] at hint_r heq_r ⊢
    exact ⟨hint_r, heq_r⟩
  · set φ : ℝ := α.arg / (2 * Real.pi)
    have hα_eq : α = (‖α‖ : ℂ) * circlePt φ := by
      unfold circlePt
      have harg : 2 * Real.pi * Complex.I * (φ : ℂ) = (α.arg : ℂ) * Complex.I := by
        dsimp only [φ]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hr : 2 * Real.pi * (α.arg / (2 * Real.pi)) = α.arg := by field_simp
        calc 2 * (Real.pi : ℂ) * Complex.I * ((α.arg / (2 * Real.pi) : ℝ) : ℂ)
            = ((2 * Real.pi * (α.arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (α.arg : ℂ) * Complex.I := by rw [hr]
      rw [harg]
      exact (Complex.norm_mul_exp_arg_mul_I α).symm
    have hshift : ∀ θ : ℝ, ‖circlePt θ - α‖ = ‖circlePt (θ - φ) - (‖α‖ : ℂ)‖ := by
      intro θ
      have h1 : circlePt θ - α = circlePt φ * (circlePt (θ - φ) - (‖α‖ : ℂ)) := by
        conv_lhs => rw [hα_eq]
        rw [mul_sub, ← circlePt_add, add_sub_cancel]
        ring
      rw [h1, norm_mul, norm_circlePt, one_mul]
    simp_rw [hshift]
    let g : ℝ → ℝ := fun θ => Real.log ‖circlePt θ - (‖α‖ : ℂ)‖
    change IntervalIntegrable (fun θ => g (θ - φ)) volume 0 1 ∧
      ∫ θ in (0 : ℝ)..1, g (θ - φ) = Real.log (max 1 ‖α‖)
    have hper : Function.Periodic g 1 := by
      intro θ
      dsimp only [g]
      rw [circlePt_periodic θ]
    have hint_per : ∀ a : ℝ, IntervalIntegrable g volume a (a + 1) := by
      intro a
      let n : ℤ := ⌊a⌋
      have ha1 : (n : ℝ) ≤ a := Int.floor_le a
      have ha2 : a < (n : ℝ) + 1 := Int.lt_floor_add_one a
      have hpiece : ∀ m : ℤ, IntervalIntegrable g volume (m : ℝ) ((m : ℝ) + 1) := by
        intro m
        have h := hint_r.comp_sub_right (m : ℝ)
        have hfun : (fun θ : ℝ => g (θ - (m : ℝ))) = g := by
          funext θ
          have hpm := (hper.int_mul m (θ - (m : ℝ))).symm
          simpa [sub_add_cancel] using hpm
        change IntervalIntegrable (fun θ => g (θ - (m : ℝ))) volume (0 + (m : ℝ)) (1 + (m : ℝ)) at h
        rw [hfun] at h
        exact intervalIntegrable_eq_bounds h (by ring) (by ring)
      have h2 := (hpiece n).trans
        (intervalIntegrable_eq_bounds (hpiece (n + 1)) (a' := (n : ℝ) + 1) (b' := (n : ℝ) + 2)
          (by push_cast; ring) (by push_cast; ring))
      refine h2.mono_set ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ a + 1), Set.uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)]
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcomp := (hint_per (-φ)).comp_sub_right φ
    have hcomp' : IntervalIntegrable (fun θ => g (θ - φ)) volume 0 1 :=
      intervalIntegrable_eq_bounds hcomp (by ring) (by ring)
    refine ⟨hcomp', ?_⟩
    rw [intervalIntegral.integral_comp_sub_right g φ]
    have hpeq := hper.intervalIntegral_add_eq (-φ) 0
    rw [zero_add] at hpeq
    rw [show (0 : ℝ) - φ = -φ by ring, show (1 : ℝ) - φ = -φ + 1 by ring]
    exact hpeq.trans heq_r

lemma jensen_mahler (P : Polynomial ℤ) (hP : P ≠ 0) :
    Real.log (mahler P) =
      ∫ θ in (0 : ℝ)..1,
        Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circlePt θ)‖ := by
  set Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hPc_ne : Pc ≠ 0 := by
    intro h
    apply hP
    exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [Pc] using h)
  have hlc : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    simp only [Pc]
    exact Polynomial.leadingCoeff_map_of_injective Int.cast_injective P
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP
  have hfac : Pc = Polynomial.C (P.leadingCoeff : ℂ) * (Pc.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod := by
    have hsplit : Pc.Splits := IsAlgClosed.splits Pc
    have hcard : Pc.roots.card = Pc.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
    set Q : Polynomial ℂ := Polynomial.C Pc.leadingCoeff⁻¹ * Pc
    have hlc_ne' : Pc.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPc_ne
    have hQmon : Q.Monic := by
      dsimp only [Q, Polynomial.Monic]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne']
    have hQroots : Q.roots = Pc.roots := by
      dsimp only [Q]
      exact Polynomial.roots_C_mul Pc (inv_ne_zero hlc_ne')
    have hQdeg : Q.natDegree = Pc.natDegree := by
      dsimp only [Q]
      exact Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne')
    have hmon := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQmon (by rw [hQroots, hQdeg]; exact hcard)
    rw [hQroots] at hmon
    rw [hmon, ← hlc]
    dsimp only [Q]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne', Polynomial.C_1, one_mul]
  -- Finite bad set of θ ∈ [0, 1] where circlePt θ is a root of Pc
  have hbad_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ α ∈ Pc.roots, circlePt θ - α ≠ 0 := by
    have hroot_zero : ∀ α : ℂ, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 → circlePt θ - α ≠ 0 := by
      intro α
      have hsub : {θ : ℝ | θ ∈ Set.uIoc (0 : ℝ) 1 ∧ circlePt θ = α}.Subsingleton := by
        intro θ₁ h₁ θ₂ h₂
        have hθ₁ := Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ h₁.1
        have hθ₂ := Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ h₂.1
        have heq : circlePt θ₁ = circlePt θ₂ := h₁.2.trans h₂.2.symm
        unfold circlePt at heq
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        rcases heq with ⟨k, hk⟩
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hcast : ((θ₁ - θ₂ : ℝ) : ℂ) = (k : ℂ) := by
          have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          have : 2 * Real.pi * Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (k : ℂ) := by
            push_cast; linear_combination hk
          exact mul_left_cancel₀ h2 this
        have hreal : θ₁ - θ₂ = (k : ℝ) := by exact_mod_cast hcast
        have hk0 : k = 0 := by
          have : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
          have h1 : (-1 : ℤ) < k := by exact_mod_cast this.1
          have h2 : k < (1 : ℤ) := by exact_mod_cast this.2
          omega
        linarith [show (k : ℝ) = 0 by exact_mod_cast hk0]
      have hmeas0 : volume {θ : ℝ | θ ∈ Set.uIoc (0 : ℝ) 1 ∧ circlePt θ = α} = 0 :=
        hsub.countable.measure_zero volume
      rw [Filter.Eventually, mem_ae_iff]
      refine measure_mono_null ?_ hmeas0
      intro θ hθ
      change ¬ (θ ∈ Set.uIoc (0 : ℝ) 1 → circlePt θ - α ≠ 0) at hθ
      by_contra hc
      apply hθ
      intro hmem hsub0
      exact hc ⟨hmem, sub_eq_zero.mp hsub0⟩
    have hall : ∀ᵐ θ ∂volume, ∀ α ∈ Pc.roots.toFinset, θ ∈ Set.uIoc (0 : ℝ) 1 → circlePt θ - α ≠ 0 :=
      (Filter.eventually_all_finset Pc.roots.toFinset).mpr fun α _ => hroot_zero α
    filter_upwards [hall] with θ hθ hmem α hα
    exact hθ α (Multiset.mem_toFinset.mpr hα) hmem
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a t ih => simp [ih]
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 →
      Real.log ‖Pc.eval (circlePt θ)‖ =
        Real.log ‖(P.leadingCoeff : ℂ)‖ +
          (Pc.roots.map (fun α => Real.log ‖circlePt θ - α‖)).sum := by
    filter_upwards [hbad_ae] with θ hθ hmem
    have heval : Pc.eval (circlePt θ) =
        (P.leadingCoeff : ℂ) * (Pc.roots.map (fun α => circlePt θ - α)).prod := by
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2
      ext α
      simp
    rw [heval, norm_mul, hnorm_mprod, Multiset.map_map]
    change Real.log (‖(P.leadingCoeff : ℂ)‖ * (Pc.roots.map (fun α => ‖circlePt θ - α‖)).prod) = _
    have hprod_ne : (Pc.roots.map (fun α => ‖circlePt θ - α‖)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      rcases Multiset.mem_map.mp h0 with ⟨α, hα, hα0⟩
      exact norm_ne_zero_iff.mpr (hθ hmem α hα) hα0
    rw [Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) hprod_ne]
    congr 1
    rw [Real.log_multiset_prod]
    · rw [Multiset.map_map]; rfl
    · intro x hx
      rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
      exact norm_ne_zero_iff.mpr (hθ hmem α hα)
  rw [intervalIntegral.integral_congr_ae hae]
  -- Now integrate term by term on Multiset Pc.roots
  have hms : ∀ s : Multiset ℂ,
      IntervalIntegrable (fun θ => (s.map (fun α => Real.log ‖circlePt θ - α‖)).sum) volume 0 1 ∧
        ∫ θ in (0 : ℝ)..1, (s.map (fun α => Real.log ‖circlePt θ - α‖)).sum =
          (s.map (fun α => Real.log (max 1 ‖α‖))).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have ha := intervalIntegrable_and_integral_log_norm_exp_sub a
      refine ⟨ha.1.add ih.1, ?_⟩
      rw [intervalIntegral.integral_add ha.1 ih.1, ha.2, ih.2]
  have hmsP := hms Pc.roots
  rw [intervalIntegral.integral_add intervalIntegrable_const hmsP.1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hmsP.2]
  unfold mahler
  have hprod_pos : (Pc.roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    rcases Multiset.mem_map.mp h0 with ⟨z, _, hz0⟩
    exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)).ne' hz0
  rw [Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) hprod_pos]
  congr 1
  rw [Real.log_multiset_prod]
  · rw [Multiset.map_map]; rfl
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)).ne'

/-! ### Pillar 2: Kronecker's theorem -/

lemma poly_comp_X_sq_coeff_even {R : Type*} [CommRing R] (p : Polynomial R) (j : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * j) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp
    · have h2 : 2 * j ≠ 2 * n := by omega
      simp [h2, Ne.symm h]

lemma poly_comp_X_sq_coeff_odd {R : Type*} [CommRing R] (p : Polynomial R) (j : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * j + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h2 : 2 * j + 1 ≠ 2 * n := by omega
    simp [h2]

lemma poly_comp_X_sq_injective {R : Type*} [CommRing R] {p q : Polynomial R}
    (h : p.comp (Polynomial.X ^ 2) = q.comp (Polynomial.X ^ 2)) : p = q := by
  ext j
  rw [← poly_comp_X_sq_coeff_even p j, ← poly_comp_X_sq_coeff_even q j, h]

lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : R) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, neg_pow,
      show (-1 : Polynomial R) ^ m = Polynomial.C ((-1 : R) ^ m) by simp,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]

noncomputable def sqRootsPoly (Q : Polynomial ℤ) : Polynomial ℤ :=
  let E : Polynomial ℤ := (-1 : Polynomial ℤ) ^ Q.natDegree * Q * Q.comp (-Polynomial.X)
  ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.C (E.coeff (2 * j)) * Polynomial.X ^ j

lemma sqRootsPoly_comp_sq (Q : Polynomial ℤ) :
    (sqRootsPoly Q).comp (Polynomial.X ^ 2) =
      (-1 : Polynomial ℤ) ^ Q.natDegree * Q * Q.comp (-Polynomial.X) := by
  set E : Polynomial ℤ := (-1 : Polynomial ℤ) ^ Q.natDegree * Q * Q.comp (-Polynomial.X)
  have hE_even : E.comp (-Polynomial.X) = E := by
    dsimp only [E]
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp,
      Polynomial.one_comp, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
      Polynomial.comp_X]
    ring
  have hE_odd : ∀ j : ℕ, E.coeff (2 * j + 1) = 0 := by
    intro j
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff (2 * j + 1)) hE_even
    rw [coeff_comp_neg_X, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h1
    omega
  have hE_deg : E.natDegree ≤ 2 * Q.natDegree := by
    dsimp only [E]
    have h1 : ((-1 : Polynomial ℤ) ^ Q.natDegree * Q).natDegree ≤ Q.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hneg : ((-1 : Polynomial ℤ) ^ Q.natDegree).natDegree = 0 := by
        rw [show (-1 : Polynomial ℤ) = Polynomial.C (-1) by simp, ← Polynomial.C_pow]
        exact Polynomial.natDegree_C _
      omega
    have h2 : (Q.comp (-Polynomial.X)).natDegree ≤ Q.natDegree := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      have hx : (-Polynomial.X : Polynomial ℤ).natDegree = 1 := by simp
      rw [hx, mul_one]
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hLHS_coeff : ∀ j : ℕ, (sqRootsPoly Q).coeff j = if j ≤ Q.natDegree then E.coeff (2 * j) else 0 := by
    intro j
    unfold sqRootsPoly
    change (Polynomial.lcoeff ℤ j) (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (E.coeff (2 * i)) * Polynomial.X ^ i) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hj : j ≤ Q.natDegree
    · have hmem : j ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
      simp [hj, hmem]
    · have hmem : j ∉ Finset.range (Q.natDegree + 1) := fun h => hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
      simp [hj, hmem]
  ext n
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, poly_comp_X_sq_coeff_even, hLHS_coeff]
    split_ifs with hj
    · rfl
    · symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [poly_comp_X_sq_coeff_odd, hE_odd]

lemma sqRootsPoly_map_eq (Q : Polynomial ℤ) (hQ : Q.Monic) :
    (sqRootsPoly Q).map (Int.castRingHom ℂ) =
      ((Q.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod := by
  set Qc : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQc_mon : Qc.Monic := hQ.map _
  have hcard : Qc.roots.card = Qc.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Qc)).symm
  have hQdeg : Qc.natDegree = Q.natDegree := by
    simp only [Qc]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hfac : (Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod = Qc :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQc_mon hcard
  apply poly_comp_X_sq_injective
  have hLHS : ((sqRootsPoly Q).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2) =
      (-1 : Polynomial ℂ) ^ Q.natDegree * Qc * Qc.comp (-Polynomial.X) := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℂ)) (sqRootsPoly_comp_sq Q)
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at hmap
    rw [hmap]
    simp only [Qc, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_comp, Polynomial.map_X]
  rw [hLHS]
  have hcomp_prod : ∀ s : Multiset ℂ,
      ((s.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod).comp (Polynomial.X ^ 2) =
        (s.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod *
          (s.map (fun z : ℂ => Polynomial.X + Polynomial.C z)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, ih]
      have hsq : Polynomial.X ^ 2 - Polynomial.C (a ^ 2) =
          (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a) := by
        rw [Polynomial.C_pow]; ring
      rw [hsq]
      ring
  have hneg_prod : ∀ s : Multiset ℂ,
      ((s.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod).comp (-Polynomial.X) =
        (-1 : Polynomial ℂ) ^ s.card * (s.map (fun z : ℂ => Polynomial.X + Polynomial.C z)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Polynomial.mul_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih, pow_succ]
      ring
  rw [hcomp_prod, hfac]
  have hcomp_neg : Qc.comp (-Polynomial.X) =
      (-1 : Polynomial ℂ) ^ Q.natDegree * (Qc.roots.map (fun z : ℂ => Polynomial.X + Polynomial.C z)).prod := by
    conv_lhs => rw [← hfac]
    rw [hneg_prod, hcard, hQdeg]
  rw [hcomp_neg]
  have hsign : (-1 : Polynomial ℂ) ^ Q.natDegree * (-1 : Polynomial ℂ) ^ Q.natDegree = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : Polynomial ℂ) ^ Q.natDegree * Qc *
        ((-1 : Polynomial ℂ) ^ Q.natDegree * (Qc.roots.map (fun z => Polynomial.X + Polynomial.C z)).prod)
      = ((-1 : Polynomial ℂ) ^ Q.natDegree * (-1 : Polynomial ℂ) ^ Q.natDegree) *
        (Qc * (Qc.roots.map (fun z => Polynomial.X + Polynomial.C z)).prod) := by ring
    _ = Qc * (Qc.roots.map (fun z => Polynomial.X + Polynomial.C z)).prod := by rw [hsign, one_mul]

lemma sqRootsPoly_monic_deg_roots (Q : Polynomial ℤ) (hQ : Q.Monic) :
    (sqRootsPoly Q).Monic ∧
    (sqRootsPoly Q).natDegree = Q.natDegree ∧
    ((sqRootsPoly Q).map (Int.castRingHom ℂ)).roots =
      (Q.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => z ^ 2) := by
  have hmap := sqRootsPoly_map_eq Q hQ
  set Qc := Q.map (Int.castRingHom ℂ)
  have hQc_mon : Qc.Monic := hQ.map _
  have hcard : Qc.roots.card = Q.natDegree := by
    have h1 := (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Qc)).symm
    have h2 : Qc.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    omega
  have hprod_mon : ((Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod).Monic :=
    Polynomial.monic_multiset_prod_of_monic Qc.roots (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))
      (fun z _ => Polynomial.monic_X_sub_C _)
  have hprod_roots : ((Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod).roots =
      Qc.roots.map (fun z : ℂ => z ^ 2) := by
    have hcomp : Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2)) =
        (Qc.roots.map (fun z : ℂ => z ^ 2)).map (fun w : ℂ => Polynomial.X - Polynomial.C w) := by
      rw [Multiset.map_map]; rfl
    rw [hcomp]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  have hprod_deg : ((Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod).natDegree =
      Q.natDegree := by
    have hsp := Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits
      ((Qc.roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ 2))).prod))
    rw [hsp, hprod_roots, Multiset.card_map, hcard]
  have hmon : (sqRootsPoly Q).Monic := by
    have hlc : ((sqRootsPoly Q).leadingCoeff : ℂ) = 1 := by
      have h1 := Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective (sqRootsPoly Q)
      rw [hmap] at h1
      exact h1.symm.trans hprod_mon.leadingCoeff
    exact_mod_cast hlc
  have hdeg : (sqRootsPoly Q).natDegree = Q.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective (sqRootsPoly Q)
    rw [hmap, hprod_deg] at h1
    exact h1.symm
  exact ⟨hmon, hdeg, by rw [hmap, hprod_roots]⟩

lemma norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (j : ℕ) :
    ‖((s.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod).coeff j‖ ≤ (2 : ℝ) ^ s.card := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @cons a t ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, ‖z‖ ≤ 1 := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    set P : Polynomial ℂ := (t.map (fun z => Polynomial.X - Polynomial.C z)).prod
    have hcoeff : ((Polynomial.X - Polynomial.C a) * P).coeff j =
        (if j = 0 then 0 else P.coeff (j - 1)) - a * P.coeff j := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      rcases j with _ | k
      · simp
      · simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have h1 : ‖(if j = 0 then (0 : ℂ) else P.coeff (j - 1))‖ ≤ (2 : ℝ) ^ t.card := by
      split_ifs
      · simp
      · exact ih ht (j - 1)
    have h2 : ‖a * P.coeff j‖ ≤ (2 : ℝ) ^ t.card := by
      rw [norm_mul]
      calc ‖a‖ * ‖P.coeff j‖ ≤ 1 * (2 : ℝ) ^ t.card :=
            mul_le_mul ha (ih ht j) (norm_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ t.card := one_mul _
    calc ‖(if j = 0 then 0 else P.coeff (j - 1)) - a * P.coeff j‖
        ≤ ‖if j = 0 then (0 : ℂ) else P.coeff (j - 1)‖ + ‖a * P.coeff j‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ t.card + (2 : ℝ) ^ t.card := add_le_add h1 h2
      _ = (2 : ℝ) ^ t.card * 2 := by ring

lemma kronecker_mahler (P : Polynomial ℤ) (hP : P ≠ 0) (hP0 : P.eval 0 ≠ 0) :
    mahler P = 1 ↔
      (|P.leadingCoeff| = 1 ∧
        ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ m : ℕ, 0 < m ∧ z ^ m = 1) := by
  set Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  constructor
  · intro hm
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hlc_ge : (1 : ℝ) ≤ ‖(P.leadingCoeff : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs hlc_ne
      exact_mod_cast this
    have hprod_ge : (1 : ℝ) ≤ (Pc.roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod := by
      refine Multiset.one_le_prod fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
      exact le_max_left 1 ‖z‖
    have hlc_eq1 : ‖(P.leadingCoeff : ℂ)‖ = 1 := by
      unfold mahler at hm
      nlinarith
    have hprod_eq1 : (Pc.roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod = 1 := by
      unfold mahler at hm
      nlinarith
    have habs_lc : |P.leadingCoeff| = 1 := by
      rw [Complex.norm_intCast] at hlc_eq1
      exact_mod_cast hlc_eq1
    have hroots_le1 : ∀ z ∈ Pc.roots, ‖z‖ ≤ 1 := by
      intro z hz
      have hmax1 : max (1 : ℝ) ‖z‖ = 1 := by
        have hmem : max (1 : ℝ) ‖z‖ ∈ Pc.roots.map (fun w : ℂ => max (1 : ℝ) ‖w‖) :=
          Multiset.mem_map.mpr ⟨z, hz, rfl⟩
        rcases Multiset.exists_cons_of_mem hmem with ⟨t, ht⟩
        rw [ht, Multiset.prod_cons] at hprod_eq1
        have ht_ge : (1 : ℝ) ≤ t.prod := by
          refine Multiset.one_le_prod fun x hx => ?_
          have hx' : x ∈ Pc.roots.map (fun w : ℂ => max (1 : ℝ) ‖w‖) := by
            rw [ht]; exact Multiset.mem_cons_of_mem hx
          rcases Multiset.mem_map.mp hx' with ⟨w, _, rfl⟩
          exact le_max_left 1 ‖w‖
        have hm_ge : (1 : ℝ) ≤ max (1 : ℝ) ‖z‖ := le_max_left 1 ‖z‖
        nlinarith
      exact max_eq_left_iff.mp hmax1
    refine ⟨habs_lc, ?_⟩
    -- Normalize to monic Q ∈ ℤ[X]
    set Q : Polynomial ℤ := if P.leadingCoeff = 1 then P else -P
    have hQ_mon : Q.Monic := by
      dsimp only [Q]
      rcases eq_or_eq_neg_of_abs_eq habs_lc with h1 | hneg1
      · simp [Polynomial.Monic, h1]
      · simp [Polynomial.Monic, hneg1]
    have hQ_roots : (Q.map (Int.castRingHom ℂ)).roots = Pc.roots := by
      dsimp only [Q, Pc]
      split_ifs
      · rfl
      · simp
    -- Iterate sqRootsPoly
    let Qn : ℕ → Polynomial ℤ := fun n => sqRootsPoly^[n] Q
    have hQn_props : ∀ n : ℕ, (Qn n).Monic ∧ (Qn n).natDegree = Q.natDegree ∧
        ((Qn n).map (Int.castRingHom ℂ)).roots = Pc.roots.map (fun z : ℂ => z ^ (2 ^ n)) := by
      intro n
      induction n with
      | zero =>
        simp only [Qn, Function.iterate_zero, id_eq, pow_zero, pow_one, Multiset.map_id']
        exact ⟨hQ_mon, trivial, hQ_roots⟩
      | succ n ih =>
        have hstep : Qn (n + 1) = sqRootsPoly (Qn n) := Function.iterate_succ_apply' sqRootsPoly n Q
        rw [hstep]
        have ⟨hm', hd', hr'⟩ := sqRootsPoly_monic_deg_roots (Qn n) ih.1
        refine ⟨hm', hd'.trans ih.2.1, ?_⟩
        rw [hr', ih.2.2, Multiset.map_map]
        congr 1
        ext z
        simp only [Function.comp_apply]
        rw [← pow_mul, ← pow_succ]
    set d : ℕ := Q.natDegree
    have hQn_bound : ∀ n : ℕ, ∀ j : ℕ, |(Qn n).coeff j| ≤ (2 : ℤ) ^ d := by
      intro n j
      have ⟨hmon_n, hdeg_n, hroots_n⟩ := hQn_props n
      have hmap_n : (Qn n).map (Int.castRingHom ℂ) =
          ((((Qn n).map (Int.castRingHom ℂ)).roots).map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod := by
        symm
        refine Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmon_n.map _) ?_
        exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
      have hcard_n : ((Qn n).map (Int.castRingHom ℂ)).roots.card = d := by
        have h1 := (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits ((Qn n).map (Int.castRingHom ℂ)))).symm
        have h2 : ((Qn n).map (Int.castRingHom ℂ)).natDegree = (Qn n).natDegree :=
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
        omega
      have hle_roots : ∀ w ∈ ((Qn n).map (Int.castRingHom ℂ)).roots, ‖w‖ ≤ 1 := by
        intro w hw
        rw [hroots_n] at hw
        rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (hroots_le1 z hz)
      have hnorm := norm_coeff_prod_X_sub_C_le _ hle_roots j
      rw [← hmap_n, hcard_n, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast] at hnorm
      exact_mod_cast hnorm
    -- Pigeonhole on Qn : ℕ → bounded integer polynomials of degree d
    let B : Type := Fin (d + 1) → Set.Icc (-((2 : ℤ) ^ d)) ((2 : ℤ) ^ d)
    have hB_fin : Finite B := inferInstance
    let enc : ℕ → B := fun n j =>
      ⟨(Qn n).coeff j.1, Set.mem_Icc.mpr (abs_le.mp (hQn_bound n j.1))⟩
    obtain ⟨a, b, hab_ne, henc⟩ := Finite.exists_ne_map_eq_of_infinite enc
    have hQeq : Qn a = Qn b := by
      ext j
      by_cases hj : j ≤ d
      · have h := congrArg (fun f : B => (f ⟨j, Nat.lt_succ_of_le hj⟩).1) henc
        exact h
      · have hda : (Qn a).natDegree = d := (hQn_props a).2.1
        have hdb : (Qn b).natDegree = d := (hQn_props b).2.1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    -- Order a < b
    have hex_lt : ∃ a' b' : ℕ, a' < b' ∧ Pc.roots.map (fun z : ℂ => z ^ (2 ^ a')) =
        Pc.roots.map (fun z : ℂ => z ^ (2 ^ b')) := by
      have hreq : Pc.roots.map (fun z : ℂ => z ^ (2 ^ a)) = Pc.roots.map (fun z : ℂ => z ^ (2 ^ b)) := by
        rw [← (hQn_props a).2.2, ← (hQn_props b).2.2, hQeq]
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact ⟨a, b, hlt, hreq⟩
      · exact ⟨b, a, hgt, hreq.symm⟩
    rcases hex_lt with ⟨a', b', hab, hreq⟩
    -- Now every z ∈ Pc.roots is a root of unity
    intro z hz
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hroot : Pc.IsRoot 0 := by
        rw [← hz0]
        exact Polynomial.isRoot_of_mem_roots hz
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_zero, Int.coe_castRingHom] at hroot
      have hP0' : P.coeff 0 = 0 := Int.cast_injective (α := ℂ) (by simpa using hroot)
      exact hP0 (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hP0')
    let T : Finset ℂ := (Pc.roots.map (fun w : ℂ => w ^ (2 ^ a'))).toFinset
    let r : ℕ := 2 ^ (b' - a')
    have hr_gt1 : 1 < r := by
      dsimp only [r]
      exact one_lt_pow₀ (by norm_num) (by omega)
    have hf_maps : ∀ w ∈ T, w ^ r ∈ T := by
      intro w hw
      have hw' : w ∈ Pc.roots.map (fun u : ℂ => u ^ (2 ^ a')) := Multiset.mem_toFinset.mp hw
      rcases Multiset.mem_map.mp hw' with ⟨u, hu, rfl⟩
      have hmem_b : u ^ (2 ^ b') ∈ Pc.roots.map (fun u : ℂ => u ^ (2 ^ b')) :=
        Multiset.mem_map.mpr ⟨u, hu, rfl⟩
      rw [← hreq] at hmem_b
      have hpow : (u ^ (2 ^ a')) ^ r = u ^ (2 ^ b') := by
        dsimp only [r]
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hab.le]
      rw [hpow]
      exact Multiset.mem_toFinset.mpr hmem_b
    let w0 : ℂ := z ^ (2 ^ a')
    have hw0 : w0 ∈ T := Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
    have hiter_mem : ∀ k : ℕ, w0 ^ (r ^ k) ∈ T := by
      intro k
      induction k with
      | zero => simpa using hw0
      | succ k ih =>
        rw [pow_succ, pow_mul]
        exact hf_maps _ ih
    let seq : ℕ → T := fun k => ⟨w0 ^ (r ^ k), hiter_mem k⟩
    obtain ⟨i, j, hij_ne, hseq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    have hpow_eq : w0 ^ (r ^ i) = w0 ^ (r ^ j) := congrArg Subtype.val hseq
    have hex_ij : ∃ i' j' : ℕ, i' < j' ∧ w0 ^ (r ^ i') = w0 ^ (r ^ j') := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact ⟨i, j, hlt, hpow_eq⟩
      · exact ⟨j, i, hgt, hpow_eq.symm⟩
    rcases hex_ij with ⟨i', j', hij, hpeq⟩
    have hlt_exp : r ^ i' < r ^ j' := Nat.pow_lt_pow_right hr_gt1 hij
    have hw0_ne : w0 ≠ 0 := pow_ne_zero _ hz_ne
    have hw0_pow1 : w0 ^ (r ^ j' - r ^ i') = 1 := by
      have hmul : w0 ^ (r ^ i') * w0 ^ (r ^ j' - r ^ i') = w0 ^ (r ^ i') * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt_exp.le, mul_one, hpeq]
      exact mul_left_cancel₀ (pow_ne_zero _ hw0_ne) hmul
    refine ⟨2 ^ a' * (r ^ j' - r ^ i'), Nat.mul_pos (by positivity) (by omega), ?_⟩
    rw [pow_mul]
    exact hw0_pow1
  · rintro ⟨hlc, hroots⟩
    unfold mahler
    have hlc_norm : ‖(P.leadingCoeff : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast hlc
    have hprod_one : (Pc.roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hroots z hz with ⟨m, hm, hzm⟩
      have hznorm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
        rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
        · exfalso
          have := pow_lt_one₀ (norm_nonneg z) hlt hm.ne'
          linarith
        · exact heq
        · exfalso
          have := one_lt_pow₀ hgt hm.ne'
          linarith
      rw [hznorm, max_self]
    rw [hlc_norm, hprod_one, mul_one]

/-! ### Pillar 3: Smyth's (1971) non-reciprocal theorem -/

lemma mahler_ge_one (P : Polynomial ℤ) (hP : P ≠ 0) : 1 ≤ mahler P := by
  unfold mahler
  have hlc : (1 : ℝ) ≤ ‖(P.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hP)
    exact_mod_cast this
  have hprod : (1 : ℝ) ≤ ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod := by
    refine Multiset.one_le_prod fun x hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    exact le_max_left 1 ‖z‖
  nlinarith

lemma mahler_pos (P : Polynomial ℤ) (hP : P ≠ 0) : 0 < mahler P :=
  lt_of_lt_of_le zero_lt_one (mahler_ge_one P hP)

lemma mahler_mul (P Q : Polynomial ℤ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mahler (P * Q) = mahler P * mahler Q := by
  unfold mahler
  have hPm : P.map (Int.castRingHom ℂ) ≠ 0 := fun h =>
    hP (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
  have hQm : Q.map (Int.castRingHom ℂ) ≠ 0 := fun h =>
    hQ (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
  rw [Polynomial.leadingCoeff_mul, Int.cast_mul, norm_mul,
    Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hPm hQm),
    Multiset.map_add, Multiset.prod_add]
  ring

lemma mahler_neg (P : Polynomial ℤ) : mahler (-P) = mahler P := by
  unfold mahler
  rw [Polynomial.leadingCoeff_neg, Int.cast_neg, norm_neg, Polynomial.map_neg, Polynomial.roots_neg]


end LehmerDobrowolski

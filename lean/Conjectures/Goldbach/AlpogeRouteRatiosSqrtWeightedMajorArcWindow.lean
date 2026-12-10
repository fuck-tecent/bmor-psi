import Mathlib

private noncomputable def eFn (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private noncomputable def VFn (b : ℝ) : ℂ :=
  ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * eFn (b * u)

private lemma eFn_add (t₁ t₂ : ℝ) : eFn (t₁ + t₂) = eFn t₁ * eFn t₂ := by
  dsimp only [eFn]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_eFn (t : ℝ) : ‖eFn t‖ = 1 := by
  simpa [eFn] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma continuous_eFn : Continuous eFn := by
  unfold eFn
  fun_prop

private lemma sqrt_conv_integral (y : ℝ) (hy : 0 ≤ y) :
    (∫ u : ℝ in (0 : ℝ)..y, Real.sqrt (u * (y - u))) = Real.pi * y ^ 2 / 8 := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hg_deriv :
      ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (y / 2) * (1 + Real.sin t)) ((y / 2) * Real.cos θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + Real.sin t) (0 + Real.cos θ) θ :=
      (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_sin θ)
    simpa using h1.const_mul (y / 2)
  have hg'_cont :
      ContinuousOn (fun t : ℝ => (y / 2) * Real.cos t) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hf_cont : Continuous (fun u : ℝ => Real.sqrt (u * (y - u))) :=
    Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv
      (f := fun t : ℝ => (y / 2) * (1 + Real.sin t))
      (f' := fun t : ℝ => (y / 2) * Real.cos t)
      (g := fun u : ℝ => Real.sqrt (u * (y - u)))
      hg_deriv hg'_cont hf_cont
  have hga : (y / 2) * (1 + Real.sin (-(Real.pi / 2))) = 0 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hgb : (y / 2) * (1 + Real.sin (Real.pi / 2)) = y := by
    rw [Real.sin_pi_div_two]
    ring
  dsimp only [Function.comp_def] at hsub
  rw [hga, hgb] at hsub
  rw [← hsub]
  have heq_on :
      Set.EqOn
        (fun θ : ℝ =>
          Real.sqrt ((y / 2 * (1 + Real.sin θ)) * (y - y / 2 * (1 + Real.sin θ))) *
            ((y / 2) * Real.cos θ))
        (fun θ : ℝ => (y ^ 2 / 8) * (1 + Real.cos (2 * θ)))
        (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hg'_nn : 0 ≤ (y / 2) * Real.cos θ := mul_nonneg (by linarith) hcos_nn
    have hprod :
        (y / 2 * (1 + Real.sin θ)) * (y - y / 2 * (1 + Real.sin θ)) =
          ((y / 2) * Real.cos θ) ^ 2 := by
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc
        (y / 2 * (1 + Real.sin θ)) * (y - y / 2 * (1 + Real.sin θ))
            = (y / 2) ^ 2 * (1 - Real.sin θ ^ 2) := by ring
        _ = (y / 2) ^ 2 * Real.cos θ ^ 2 := by rw [hsc]
        _ = ((y / 2) * Real.cos θ) ^ 2 := by ring
    have hsqrt :
        Real.sqrt ((y / 2 * (1 + Real.sin θ)) * (y - y / 2 * (1 + Real.sin θ))) =
          (y / 2) * Real.cos θ := by
      rw [hprod, Real.sqrt_sq hg'_nn]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    dsimp only
    rw [hsqrt, hcos2]
    ring
  rw [intervalIntegral.integral_congr heq_on]
  have hF_deriv :
      ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (y ^ 2 / 8) * (t + Real.sin (2 * t) / 2))
          ((y ^ 2 / 8) * (1 + Real.cos (2 * θ))) θ := by
    intro θ _
    have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have hsin2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have hsin2_div : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 2) (Real.cos (2 * θ)) θ := by
      simpa using hsin2.div_const (2 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ => t + Real.sin (2 * t) / 2) (1 + Real.cos (2 * θ)) θ :=
      (hasDerivAt_id θ).add hsin2_div
    simpa using hsum.const_mul (y ^ 2 / 8)
  have hh_int :
      IntervalIntegrable (fun θ : ℝ => (y ^ 2 / 8) * (1 + Real.cos (2 * θ)))
        MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) := by
    have hh_cont : Continuous (fun θ : ℝ => (y ^ 2 / 8) * (1 + Real.cos (2 * θ))) :=
      continuous_const.mul
        (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact hh_cont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hh_int]
  have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    have : 2 * -(Real.pi / 2) = -Real.pi := by ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]
  ring

private lemma hasDerivAt_exp_ofReal_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using h1.mul_const Complex.I
  simpa using h2.cexp

private lemma norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hd : ∀ t ∈ Set.uIcc y x,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t _ =>
    hasDerivAt_exp_ofReal_mul_I t
  have hi : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
      MeasureTheory.volume y x := by
    have hc : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) := by
      fun_prop
    exact hc.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (a := y) (b := x) (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
    (fun t _ => by simp [Complex.norm_exp_ofReal_mul_I])
  simpa using hle

private lemma norm_eFn_sub_le (t₁ t₂ : ℝ) :
    ‖eFn t₁ - eFn t₂‖ ≤ 2 * Real.pi * |t₁ - t₂| := by
  have h := norm_exp_I_sub_le (2 * Real.pi * t₁) (2 * Real.pi * t₂)
  have h1 : |2 * Real.pi * t₁ - 2 * Real.pi * t₂| = 2 * Real.pi * |t₁ - t₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  simpa [eFn, h1] using h

private lemma VFn_integrable (b : ℝ) (a c : ℝ) :
    IntervalIntegrable (fun u : ℝ => (Real.sqrt u : ℂ) * eFn (b * u)) MeasureTheory.volume a c := by
  have hc : Continuous (fun u : ℝ => (Real.sqrt u : ℂ) * eFn (b * u)) :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
      (continuous_eFn.comp (continuous_const.mul continuous_id))
  exact hc.intervalIntegrable _ _

private lemma VFn_lipschitz_bound (b₁ b₂ : ℝ) :
    ‖VFn b₁ - VFn b₂‖ ≤ (8 * Real.pi * Real.sqrt 2) * |b₁ - b₂| := by
  have hsub :
      VFn b₁ - VFn b₂ =
        ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * (eFn (b₁ * u) - eFn (b₂ * u)) := by
    dsimp only [VFn]
    rw [← intervalIntegral.integral_sub (VFn_integrable b₁ 0 2) (VFn_integrable b₂ 0 2)]
    refine intervalIntegral.integral_congr (fun u _ => by ring)
  rw [hsub]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 4 * Real.pi * Real.sqrt 2 * |b₁ - b₂|)
    (a := (0 : ℝ)) (b := 2)
    (f := fun u : ℝ => (Real.sqrt u : ℂ) * (eFn (b₁ * u) - eFn (b₂ * u)))
    (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
      have hu0 : 0 ≤ u := le_of_lt hu.1
      have hu2 : u ≤ 2 := hu.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
      have hsq : Real.sqrt u ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hu2
      have he : ‖eFn (b₁ * u) - eFn (b₂ * u)‖ ≤ 4 * Real.pi * |b₁ - b₂| := by
        calc
          ‖eFn (b₁ * u) - eFn (b₂ * u)‖ ≤ 2 * Real.pi * |b₁ * u - b₂ * u| :=
            norm_eFn_sub_le (b₁ * u) (b₂ * u)
          _ = 2 * Real.pi * (|b₁ - b₂| * u) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hu0]
          _ ≤ 2 * Real.pi * (|b₁ - b₂| * 2) := by gcongr
          _ = 4 * Real.pi * |b₁ - b₂| := by ring
      calc
        Real.sqrt u * ‖eFn (b₁ * u) - eFn (b₂ * u)‖
            ≤ Real.sqrt 2 * (4 * Real.pi * |b₁ - b₂|) := by gcongr
        _ = 4 * Real.pi * Real.sqrt 2 * |b₁ - b₂| := by ring)
  calc
    ‖∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * (eFn (b₁ * u) - eFn (b₂ * u))‖
        ≤ 4 * Real.pi * Real.sqrt 2 * |b₁ - b₂| * |(2 : ℝ) - 0| := hle
    _ = 8 * Real.pi * Real.sqrt 2 * |b₁ - b₂| := by
      norm_num
      ring

private lemma VFn_continuous : Continuous VFn := by
  rw [Metric.continuous_iff]
  intro b ε hε
  let K : ℝ := 8 * Real.pi * Real.sqrt 2
  have hK : 0 < K := by positivity
  refine ⟨ε / (K + 1), by positivity, fun x hx => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hx
  calc
    ‖VFn x - VFn b‖ ≤ K * |x - b| := VFn_lipschitz_bound x b
    _ < K * (ε / (K + 1)) := by gcongr
    _ < ε := by
      have hK1 : 0 < K + 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hK1]
      nlinarith

private lemma VFn_decay (b : ℝ) (hb : b ≠ 0) : ‖VFn b‖ ≤ 1 / |b| := by
  have hab : 0 < |b| := abs_pos.mpr hb
  let ε : ℝ := min 1 (1 / (4 * |b|))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_leb : ε ≤ 1 / (4 * |b|) := min_le_right _ _
  have hε_le2 : ε ≤ 2 := by linarith
  have hsplit :
      VFn b =
        (∫ u : ℝ in (0 : ℝ)..ε, (Real.sqrt u : ℂ) * eFn (b * u)) +
        (∫ u : ℝ in ε..2, (Real.sqrt u : ℂ) * eFn (b * u)) := by
    dsimp only [VFn]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (VFn_integrable b 0 ε) (VFn_integrable b ε 2)).symm
  have hhead : ‖∫ u : ℝ in (0 : ℝ)..ε, (Real.sqrt u : ℂ) * eFn (b * u)‖ ≤ 1 / (4 * |b|) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (1 : ℝ)) (a := (0 : ℝ)) (b := ε)
      (f := fun u : ℝ => (Real.sqrt u : ℂ) * eFn (b * u))
      (fun u hu => by
        rw [Set.uIoc_of_le (le_of_lt hε_pos)] at hu
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), norm_eFn, mul_one]
        calc
          Real.sqrt u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (le_trans hu.2 hε_le1)
          _ = 1 := Real.sqrt_one)
    calc
      ‖∫ u : ℝ in (0 : ℝ)..ε, (Real.sqrt u : ℂ) * eFn (b * u)‖
          ≤ 1 * |ε - 0| := hle
      _ = ε := by rw [one_mul, sub_zero, abs_of_pos hε_pos]
      _ ≤ 1 / (4 * |b|) := hε_leb
  let c : ℂ := ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I
  have hc_norm : ‖c‖ = 2 * Real.pi * |b| := by
    simp [c, abs_of_pos Real.pi_pos]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : ‖c‖ = 0 := by rw [hc0, norm_zero]
    rw [hc_norm] at h0
    have hpos : 0 < 2 * Real.pi * |b| := by positivity
    linarith
  have he_deriv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => eFn (b * s) / c) (eFn (b * u)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * (b * s)) (2 * Real.pi * b) u := by
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * b) * s) (2 * Real.pi * b) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * b)
      convert h1 using 1
      ext s
      ring
    have hexp : HasDerivAt (fun s : ℝ => eFn (b * s)) (eFn (b * u) * c) u := by
      have harg : HasDerivAt (fun s : ℝ => ((2 * Real.pi * (b * s) : ℝ) : ℂ) * Complex.I) c u :=
        (hlin.ofReal_comp).mul_const Complex.I
      simpa [eFn] using harg.cexp
    have hdiv := hexp.div_const c
    convert hdiv using 1
    field_simp [hc_ne]
  have hsq_deriv : ∀ u ∈ Set.uIcc ε 2,
      HasDerivAt (fun s : ℝ => (Real.sqrt s : ℂ)) (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) u := by
    intro u hu
    rw [Set.uIcc_of_le hε_le2] at hu
    have hu_ne : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε_pos hu.1)
    have hr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu_ne
    simpa [one_div] using hr.ofReal_comp
  have hprod_deriv : ∀ u ∈ Set.uIcc ε 2,
      HasDerivAt (fun s : ℝ => (Real.sqrt s : ℂ) * (eFn (b * s) / c))
        ((((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c) +
          (Real.sqrt u : ℂ) * eFn (b * u)) u := by
    intro u hu
    exact (hsq_deriv u hu).mul (he_deriv u)
  have hpart1_int :
      IntervalIntegrable
        (fun u : ℝ => (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c))
        MeasureTheory.volume ε 2 := by
    have hcont : ContinuousOn
        (fun u : ℝ => (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c))
        (Set.uIcc ε 2) := by
      have hinv : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹) (Set.uIcc ε 2) := by
        refine ContinuousOn.inv₀ (continuous_const.mul Real.continuous_sqrt).continuousOn ?_
        intro u hu
        rw [Set.uIcc_of_le hε_le2] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε_pos hu.1
        exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hu_pos))
      exact (Complex.continuous_ofReal.comp_continuousOn hinv).mul
        ((continuous_eFn.comp (continuous_const.mul continuous_id)).div_const c).continuousOn
    exact hcont.intervalIntegrable
  have hpart2_int :
      IntervalIntegrable (fun u : ℝ => (Real.sqrt u : ℂ) * eFn (b * u))
        MeasureTheory.volume ε 2 := VFn_integrable b ε 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hpart1_int.add hpart2_int)
  rw [intervalIntegral.integral_add hpart1_int hpart2_int] at hftc
  have hibp :
      (∫ u : ℝ in ε..2, (Real.sqrt u : ℂ) * eFn (b * u)) =
        ((Real.sqrt 2 : ℂ) * (eFn (b * 2) / c) - (Real.sqrt ε : ℂ) * (eFn (b * ε) / c)) -
        ∫ u : ℝ in ε..2, (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c) := by
    linear_combination hftc
  have hr_int :
      (∫ u : ℝ in ε..2, (2 * Real.sqrt u)⁻¹) = Real.sqrt 2 - Real.sqrt ε := by
    have hd : ∀ u ∈ Set.uIcc ε 2, HasDerivAt Real.sqrt (2 * Real.sqrt u)⁻¹ u := by
      intro u hu
      rw [Set.uIcc_of_le hε_le2] at hu
      simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt (lt_of_lt_of_le hε_pos hu.1))
    have hi : IntervalIntegrable (fun u : ℝ => (2 * Real.sqrt u)⁻¹) MeasureTheory.volume ε 2 := by
      have hcont : ContinuousOn (fun u : ℝ => (2 * Real.sqrt u)⁻¹) (Set.uIcc ε 2) := by
        refine ContinuousOn.inv₀ (continuous_const.mul Real.continuous_sqrt).continuousOn ?_
        intro u hu
        rw [Set.uIcc_of_le hε_le2] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε_pos hu.1
        exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hu_pos))
      exact hcont.intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hint_norm :
      ‖∫ u : ℝ in ε..2, (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c)‖ ≤
        (Real.sqrt 2 - Real.sqrt ε) / (2 * Real.pi * |b|) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hε_le2
      (f := fun u : ℝ => (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c))
    have heq :
        (∫ u : ℝ in ε..2, ‖(((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c)‖) =
          (∫ u : ℝ in ε..2, (2 * Real.sqrt u)⁻¹) / (2 * Real.pi * |b|) := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le hε_le2] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε_pos hu.1
      have hpos : 0 ≤ (2 * Real.sqrt u)⁻¹ := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_div, norm_eFn, hc_norm]
      ring
    rw [heq, hr_int] at h1
    exact h1
  have hbdy1 : ‖(Real.sqrt 2 : ℂ) * (eFn (b * 2) / c)‖ = Real.sqrt 2 / (2 * Real.pi * |b|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_div,
      norm_eFn, hc_norm]
    ring
  have hbdy2 : ‖(Real.sqrt ε : ℂ) * (eFn (b * ε) / c)‖ = Real.sqrt ε / (2 * Real.pi * |b|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ε), norm_div,
      norm_eFn, hc_norm]
    ring
  have htail : ‖∫ u : ℝ in ε..2, (Real.sqrt u : ℂ) * eFn (b * u)‖ ≤ 1 / (2 * |b|) := by
    rw [hibp]
    have htri :
        ‖((Real.sqrt 2 : ℂ) * (eFn (b * 2) / c) - (Real.sqrt ε : ℂ) * (eFn (b * ε) / c)) -
            ∫ u : ℝ in ε..2, (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c)‖ ≤
          Real.sqrt 2 / (2 * Real.pi * |b|) + Real.sqrt ε / (2 * Real.pi * |b|) +
            (Real.sqrt 2 - Real.sqrt ε) / (2 * Real.pi * |b|) := by
      have h1 := norm_sub_le
        ((Real.sqrt 2 : ℂ) * (eFn (b * 2) / c) - (Real.sqrt ε : ℂ) * (eFn (b * ε) / c))
        (∫ u : ℝ in ε..2, (((2 * Real.sqrt u)⁻¹ : ℝ) : ℂ) * (eFn (b * u) / c))
      have h2 := norm_sub_le
        ((Real.sqrt 2 : ℂ) * (eFn (b * 2) / c))
        ((Real.sqrt ε : ℂ) * (eFn (b * ε) / c))
      rw [hbdy1, hbdy2] at h2
      linarith
    have hsum :
        Real.sqrt 2 / (2 * Real.pi * |b|) + Real.sqrt ε / (2 * Real.pi * |b|) +
          (Real.sqrt 2 - Real.sqrt ε) / (2 * Real.pi * |b|) =
          Real.sqrt 2 / (Real.pi * |b|) := by
      ring
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : Real.sqrt 2 / (Real.pi * |b|) ≤ 1 / (2 * |b|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  rw [hsplit]
  have htotal := norm_add_le
    (∫ u : ℝ in (0 : ℝ)..ε, (Real.sqrt u : ℂ) * eFn (b * u))
    (∫ u : ℝ in ε..2, (Real.sqrt u : ℂ) * eFn (b * u))
  have h34 : 1 / (4 * |b|) + 1 / (2 * |b|) ≤ 1 / |b| := by
    have : 1 / (4 * |b|) + 1 / (2 * |b|) = 3 / (4 * |b|) := by ring
    rw [this, div_le_div_iff₀ (by positivity) hab]
    linarith
  linarith

private noncomputable def gFn (u : ℝ) : ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) 2) (fun t : ℝ => (Real.sqrt t : ℂ)) u

private lemma gFn_measurable : Measurable gFn :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.indicator measurableSet_Icc

private lemma norm_gFn_le (u : ℝ) : ‖gFn u‖ ≤ Real.sqrt 2 := by
  dsimp only [gFn]
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
  · rw [Set.indicator_of_mem hu, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
    exact Real.sqrt_le_sqrt hu.2
  · rw [Set.indicator_of_notMem hu, norm_zero]
    exact Real.sqrt_nonneg 2

private lemma gFn_continuousAt {u : ℝ} (hu : u ≠ 2) : ContinuousAt gFn u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : gFn =ᶠ[nhds u] fun t : ℝ => (Real.sqrt t : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with t ht
      dsimp only [gFn]
      by_cases ht0 : 0 ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht0, le_of_lt (Set.mem_Iio.mp ht)⟩)]
      · have hle0 : t ≤ 0 := le_of_not_ge ht0
        rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Icc (0 : ℝ) 2) => ht0 h.1),
          Real.sqrt_eq_zero_of_nonpos hle0, Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.congr hev.symm
  · have hev : gFn =ᶠ[nhds u] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)] with t ht
      dsimp only [gFn]
      rw [Set.indicator_of_notMem (fun (h : t ∈ Set.Icc (0 : ℝ) 2) =>
        not_lt_of_ge h.2 (Set.mem_Ioi.mp ht))]
    exact continuous_const.continuousAt.congr hev.symm

private lemma integral_gFn_mul_eFn (b : ℝ) :
    (∫ u : ℝ, gFn u * eFn (b * u)) = VFn b := by
  have heq :
      (fun u : ℝ => gFn u * eFn (b * u)) =
        Set.indicator (Set.Icc (0 : ℝ) 2) (fun u : ℝ => (Real.sqrt u : ℂ) * eFn (b * u)) := by
    ext u
    dsimp only [gFn]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

private noncomputable def hFn (y : ℝ) : ℂ :=
  ∫ u : ℝ, gFn u * gFn (y - u)

private lemma hFn_continuousAt (y₀ : ℝ) : ContinuousAt hFn y₀ := by
  let bound : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ => (2 : ℝ))
  have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume := by
    have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) 2) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact (MeasureTheory.integrableOn_const hfin.ne).integrable_indicator measurableSet_Icc
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun y =>
      (gFn_measurable.mul (gFn_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun u => ?_
    dsimp only [bound]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hu, norm_mul]
      calc
        ‖gFn u‖ * ‖gFn (y - u)‖ ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (norm_gFn_le u) (norm_gFn_le (y - u)) (norm_nonneg _) (Real.sqrt_nonneg 2)
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    · rw [Set.indicator_of_notMem hu]
      have hg0 : gFn u = 0 := Set.indicator_of_notMem hu _
      rw [hg0, zero_mul, norm_zero]
  · have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ y₀ - 2 := by
      rw [MeasureTheory.ae_iff]
      have hset : {u : ℝ | ¬u ≠ y₀ - 2} = ({y₀ - 2} : Set ℝ) := by
        ext u
        simp
      rw [hset]
      exact MeasureTheory.measure_singleton (y₀ - 2)
    filter_upwards [hae] with u hu
    have hne : y₀ - u ≠ 2 := by
      intro heq
      apply hu
      linarith
    have hcomp : ContinuousAt (fun y : ℝ => gFn (y - u)) y₀ :=
      ContinuousAt.comp (f := fun y : ℝ => y - u) (g := gFn)
        (gFn_continuousAt hne) (continuous_id.sub continuous_const).continuousAt
    exact continuousAt_const.mul hcomp

private lemma hFn_continuous : Continuous hFn :=
  continuous_iff_continuousAt.mpr hFn_continuousAt

private lemma hFn_eq_zero_of_not_mem {y : ℝ} (hy : y ∉ Set.Icc (0 : ℝ) 4) : hFn y = 0 := by
  dsimp only [hFn]
  have hzero : ∀ u : ℝ, gFn u * gFn (y - u) = 0 := by
    intro u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
    · by_cases hyu : y - u ∈ Set.Icc (0 : ℝ) 2
      · exfalso
        exact hy ⟨by linarith [hu.1, hyu.1], by linarith [hu.2, hyu.2]⟩
      · have : gFn (y - u) = 0 := Set.indicator_of_notMem hyu _
        rw [this, mul_zero]
    · have : gFn u = 0 := Set.indicator_of_notMem hu _
      rw [this, zero_mul]
  simp [hzero]

private lemma hFn_integrable : MeasureTheory.Integrable hFn MeasureTheory.volume := by
  have heq : hFn = Set.indicator (Set.Icc (0 : ℝ) 4) hFn := by
    ext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 4
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hFn_eq_zero_of_not_mem hy]
  rw [heq]
  exact hFn_continuous.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma hFn_eq_pi_div_eight {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    hFn y = ((Real.pi * y ^ 2 / 8 : ℝ) : ℂ) := by
  have heq :
      (fun u : ℝ => gFn u * gFn (y - u)) =
        Set.indicator (Set.Ioc (0 : ℝ) y) (fun u : ℝ => ((Real.sqrt (u * (y - u)) : ℝ) : ℂ)) := by
    ext u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) y
    · rw [Set.indicator_of_mem hu]
      have hu1 : u ∈ Set.Icc (0 : ℝ) 2 := ⟨le_of_lt hu.1, le_trans hu.2 hy2⟩
      have hu2 : y - u ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hu.2], by linarith [hu.1, hy2]⟩
      dsimp only [gFn]
      rw [Set.indicator_of_mem hu1, Set.indicator_of_mem hu2, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (le_of_lt hu.1)]
    · rw [Set.indicator_of_notMem hu]
      by_cases hle0 : u ≤ 0
      · by_cases hlt0 : u < 0
        · have : gFn u = 0 :=
            Set.indicator_of_notMem (fun (h : u ∈ Set.Icc (0 : ℝ) 2) => not_le_of_gt hlt0 h.1) _
          rw [this, zero_mul]
        · have hu0 : u = 0 := le_antisymm hle0 (not_lt.mp hlt0)
          subst hu0
          have : gFn 0 = 0 := by
            dsimp only [gFn]
            rw [Set.indicator_of_mem (by constructor <;> norm_num), Real.sqrt_zero,
              Complex.ofReal_zero]
          rw [this, zero_mul]
      · have hgt : y < u := by
          by_contra hle
          exact hu ⟨lt_of_not_ge hle0, not_lt.mp hle⟩
        have : gFn (y - u) = 0 :=
          Set.indicator_of_notMem (fun (h : y - u ∈ Set.Icc (0 : ℝ) 2) => by linarith [h.1]) _
        rw [this, mul_zero]
  dsimp only [hFn]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hy0, intervalIntegral.integral_ofReal,
    sqrt_conv_integral y hy0]

private lemma fourierInv_hFn (b : ℝ) :
    FourierTransformInv.fourierInv hFn b = (VFn b) ^ 2 := by
  rw [Real.fourierInv_eq']
  have hstep1 :
      (∫ y : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ y b) : ℂ) * Complex.I) • hFn y) =
        ∫ y : ℝ, ∫ u : ℝ, eFn (y * b) * (gFn u * gFn (y - u)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hinner : inner ℝ y b = y * b := by
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, smul_eq_mul]
    dsimp only [eFn, hFn]
    rw [← MeasureTheory.integral_const_mul]
  rw [hstep1]
  let F : ℝ × ℝ → ℂ := fun p => eFn (p.1 * b) * (gFn p.2 * gFn (p.1 - p.2))
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 2
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_fin : (MeasureTheory.volume.prod MeasureTheory.volume) S < ⊤ := by
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hF_meas : Measurable F :=
      (continuous_eFn.measurable.comp (measurable_fst.mul measurable_const)).mul
        ((gFn_measurable.comp measurable_snd).mul
          (gFn_measurable.comp (measurable_fst.sub measurable_snd)))
    have hF_eq : F = Set.indicator S F := by
      ext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        dsimp only [F]
        by_cases hp2 : p.2 ∈ Set.Icc (0 : ℝ) 2
        · by_cases hp12 : p.1 - p.2 ∈ Set.Icc (0 : ℝ) 2
          · exfalso
            exact hp ⟨⟨by linarith [hp2.1, hp12.1], by linarith [hp2.2, hp12.2]⟩, hp2⟩
          · have : gFn (p.1 - p.2) = 0 := Set.indicator_of_notMem hp12 _
            rw [this, mul_zero, mul_zero]
        · have : gFn p.2 = 0 := Set.indicator_of_notMem hp2 _
          rw [this, zero_mul, mul_zero]
    rw [hF_eq]
    have hbound_int : MeasureTheory.Integrable (Set.indicator S (fun _ : ℝ × ℝ => (2 : ℝ)))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (MeasureTheory.integrableOn_const hS_fin.ne).integrable_indicator hS_meas
    refine hbound_int.mono' (hF_meas.indicator hS_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      dsimp only [F]
      rw [norm_mul, norm_eFn, one_mul, norm_mul]
      calc
        ‖gFn p.2‖ * ‖gFn (p.1 - p.2)‖ ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (norm_gFn_le p.2) (norm_gFn_le (p.1 - p.2)) (norm_nonneg _) (Real.sqrt_nonneg 2)
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner_eq : ∀ u : ℝ,
      (∫ y : ℝ, eFn (y * b) * (gFn u * gFn (y - u))) = (gFn u * eFn (u * b)) * VFn b := by
    intro u
    have hrew : ∀ y : ℝ,
        eFn (y * b) * (gFn u * gFn (y - u)) =
          (gFn u * eFn (u * b)) * (gFn (y - u) * eFn (b * (y - u))) := by
      intro y
      have he : eFn (y * b) = eFn (u * b) * eFn (b * (y - u)) := by
        have harg : y * b = u * b + b * (y - u) := by ring
        rw [harg, eFn_add]
      rw [he]
      ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun v : ℝ => gFn v * eFn (b * v)) u,
      integral_gFn_mul_eFn b]
  simp_rw [hinner_eq]
  rw [MeasureTheory.integral_mul_const]
  have heq_comm : (fun u : ℝ => gFn u * eFn (u * b)) = fun u : ℝ => gFn u * eFn (b * u) := by
    ext u
    rw [mul_comm u b]
  rw [heq_comm, integral_gFn_mul_eFn b, sq]

private lemma norm_VFn_sq_le_rpow {b : ℝ} (hb : 0 < b) :
    ‖(VFn b) ^ 2‖ ≤ b ^ (-2 : ℝ) := by
  rw [norm_pow]
  have h1 : ‖VFn b‖ ≤ 1 / b := by
    simpa [abs_of_pos hb] using VFn_decay b (ne_of_gt hb)
  have h2 : ‖VFn b‖ ^ 2 ≤ (1 / b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (1 / b) ^ 2 = b ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      one_div, inv_pow]
    ring
  linarith

private lemma VFn_sq_integrableOn_Ioi {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun b : ℝ => (VFn b) ^ 2) (Set.Ioi c) MeasureTheory.volume := by
  have hrpow : MeasureTheory.IntegrableOn (fun b : ℝ => b ^ (-2 : ℝ)) (Set.Ioi c)
      MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc
  refine hrpow.mono' (VFn_continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with b hb
  exact norm_VFn_sq_le_rpow (lt_trans hc hb)

private lemma VFn_sq_integrable :
    MeasureTheory.Integrable (fun b : ℝ => (VFn b) ^ 2) MeasureTheory.volume := by
  have h1 : MeasureTheory.IntegrableOn (fun b : ℝ => (VFn b) ^ 2) (Set.Ioi (1 : ℝ))
      MeasureTheory.volume := VFn_sq_integrableOn_Ioi zero_lt_one
  have h2 : MeasureTheory.IntegrableOn (fun b : ℝ => (VFn b) ^ 2) (Set.Icc (-1 : ℝ) 1)
      MeasureTheory.volume := (VFn_continuous.pow 2).integrableOn_Icc
  have h3 : MeasureTheory.IntegrableOn (fun b : ℝ => (VFn b) ^ 2) (Set.Iio (-1 : ℝ))
      MeasureTheory.volume := by
    have hneg_rpow : MeasureTheory.IntegrableOn (fun b : ℝ => (-b) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ))
        MeasureTheory.volume := by
      have hr : MeasureTheory.IntegrableOn (fun b : ℝ => b ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ))
          MeasureTheory.volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      have hr_neg : MeasureTheory.Integrable
          (fun x : ℝ => Set.indicator (Set.Ioi (1 : ℝ)) (fun b : ℝ => b ^ (-2 : ℝ)) (-x))
          MeasureTheory.volume :=
        (hr.integrable_indicator measurableSet_Ioi).comp_neg
      have heq_ind :
          (fun x : ℝ => Set.indicator (Set.Ioi (1 : ℝ)) (fun b : ℝ => b ^ (-2 : ℝ)) (-x)) =
            Set.indicator (Set.Iio (-1 : ℝ)) (fun b : ℝ => (-b) ^ (-2 : ℝ)) := by
        ext x
        by_cases hx : x < -1
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith)),
            Set.indicator_of_mem (Set.mem_Iio.mpr hx)]
        · rw [Set.indicator_of_notMem (fun (h : -x ∈ Set.Ioi (1 : ℝ)) =>
            hx (by linarith [Set.mem_Ioi.mp h])),
            Set.indicator_of_notMem (fun (h : x ∈ Set.Iio (-1 : ℝ)) => hx (Set.mem_Iio.mp h))]
      rw [heq_ind, MeasureTheory.integrable_indicator_iff measurableSet_Iio] at hr_neg
      exact hr_neg
    refine hneg_rpow.mono' (VFn_continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iio] with b hb
    have hpos : 0 < -b := by linarith [Set.mem_Iio.mp hb]
    have hbne : b ≠ 0 := by linarith [Set.mem_Iio.mp hb]
    rw [norm_pow]
    have hd : ‖VFn b‖ ≤ 1 / (-b) := by
      have habs : |b| = -b := abs_of_neg (by linarith [Set.mem_Iio.mp hb])
      simpa [habs] using VFn_decay b hbne
    have hsq : ‖VFn b‖ ^ 2 ≤ (1 / (-b)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hrp : (1 / (-b)) ^ 2 = (-b) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        one_div, inv_pow]
      ring
    linarith
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx1 : x < -1
    · exact Or.inl (Or.inl hx1)
    · by_cases hx2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp hx1, hx2⟩)
      · exact Or.inr (lt_of_not_ge hx2)
  rw [← MeasureTheory.integrableOn_univ, ← hunion]
  exact (h3.union h2).union h1

private lemma window_bound (y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (Q : ℝ) (hQ : 1 ≤ Q) :
    ‖(∫ b : ℝ in (-Q)..Q, (VFn b) ^ 2 * eFn (-y * b)) -
      ((Real.pi * y ^ 2 / 8 : ℝ) : ℂ)‖ ≤ 2 / Q := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hfh_eq : FourierTransform.fourier hFn = fun b : ℝ => (VFn (-b)) ^ 2 := by
    ext b
    have h1 := Real.fourierInv_eq_fourier_neg hFn (-b)
    rw [neg_neg] at h1
    rw [← h1, fourierInv_hFn (-b)]
  have hfh_int : MeasureTheory.Integrable (FourierTransform.fourier hFn) MeasureTheory.volume := by
    rw [hfh_eq]
    exact VFn_sq_integrable.comp_neg
  have hinv := hFn_integrable.fourier_fourierInv_eq hfh_int (hFn_continuousAt y)
  rw [hFn_eq_pi_div_eight hy0 hy2] at hinv
  let f : ℝ → ℂ := fun b => (VFn b) ^ 2 * eFn (-y * b)
  have hf_full : (∫ b : ℝ, f b) = ((Real.pi * y ^ 2 / 8 : ℝ) : ℂ) := by
    rw [← hinv, Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [fourierInv_hFn b, smul_eq_mul]
    dsimp only [f, eFn]
    have harg : -2 * Real.pi * b * y = 2 * Real.pi * (-y * b) := by ring
    rw [harg, mul_comm]
  have hf_int : MeasureTheory.Integrable f MeasureTheory.volume := by
    refine VFn_sq_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun b => ?_)
    · exact ((VFn_continuous.pow 2).mul
        (continuous_eFn.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · dsimp only [f]
      rw [norm_mul, norm_eFn, mul_one]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioc (-Q) Q) measurableSet_Ioc hf_int
  have hwin : (∫ b in Set.Ioc (-Q) Q, f b) = ∫ b : ℝ in (-Q)..Q, f b :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have hdiff :
      (∫ b : ℝ in (-Q)..Q, f b) - ((Real.pi * y ^ 2 / 8 : ℝ) : ℂ) =
        -∫ b in (Set.Ioc (-Q) Q)ᶜ, f b := by
    rw [← hf_full, ← hsplit, hwin]
    ring
  rw [hdiff, norm_neg]
  have hcompl : (Set.Ioc (-Q) Q)ᶜ = Set.Iic (-Q) ∪ Set.Ioi Q := by
    ext b
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
      not_and_or, not_lt, not_le]
  have hdisj : Disjoint (Set.Iic (-Q)) (Set.Ioi Q) := by
    rw [Set.disjoint_left]
    intro b hb1 hb2
    linarith [Set.mem_Iic.mp hb1, Set.mem_Ioi.mp hb2]
  have htail_norm :
      ‖∫ b in (Set.Ioc (-Q) Q)ᶜ, f b‖ ≤
        (∫ b in Set.Iic (-Q), ‖f b‖) + ∫ b in Set.Ioi Q, ‖f b‖ := by
    calc
      ‖∫ b in (Set.Ioc (-Q) Q)ᶜ, f b‖ ≤ ∫ b in (Set.Ioc (-Q) Q)ᶜ, ‖f b‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ = (∫ b in Set.Iic (-Q), ‖f b‖) + ∫ b in Set.Ioi Q, ‖f b‖ := by
        rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          hf_int.norm.integrableOn hf_int.norm.integrableOn]
  have hrpow_int : MeasureTheory.IntegrableOn (fun b : ℝ => b ^ (-2 : ℝ)) (Set.Ioi Q)
      MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hQ_pos
  have hrpow_val : (∫ b : ℝ in Set.Ioi Q, b ^ (-2 : ℝ)) = 1 / Q := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hQ_pos]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    ring
  have hright : (∫ b in Set.Ioi Q, ‖f b‖) ≤ 1 / Q := by
    rw [← hrpow_val]
    refine MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn hrpow_int measurableSet_Ioi ?_
    intro b hb
    dsimp only [f]
    rw [norm_mul, norm_eFn, mul_one]
    exact norm_VFn_sq_le_rpow (lt_trans hQ_pos hb)
  have hleft : (∫ b in Set.Iic (-Q), ‖f b‖) ≤ 1 / Q := by
    have hcomp : (∫ b in Set.Iic (-Q), ‖f b‖) = ∫ b in Set.Ioi Q, ‖f (-b)‖ := by
      have h := integral_comp_neg_Iic (-Q) (fun t : ℝ => ‖f (-t)‖)
      simp only [neg_neg] at h
      exact h
    rw [hcomp, ← hrpow_val]
    have hneg_int : MeasureTheory.IntegrableOn (fun b : ℝ => ‖f (-b)‖) (Set.Ioi Q)
        MeasureTheory.volume := hf_int.norm.comp_neg.integrableOn
    refine MeasureTheory.setIntegral_mono_on hneg_int hrpow_int measurableSet_Ioi ?_
    intro b hb
    have hb_pos : 0 < b := lt_trans hQ_pos hb
    dsimp only [f]
    rw [norm_mul, norm_eFn, mul_one, norm_pow]
    have hd : ‖VFn (-b)‖ ≤ 1 / b := by
      simpa [abs_neg, abs_of_pos hb_pos] using VFn_decay (-b) (neg_ne_zero.mpr (ne_of_gt hb_pos))
    have hsq : ‖VFn (-b)‖ ^ 2 ≤ (1 / b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hrp : (1 / b) ^ 2 = b ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        one_div, inv_pow]
      ring
    linarith
  have h2Q : 1 / Q + 1 / Q = 2 / Q := by ring
  linarith

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcWindow : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ => ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ)*e (b*u)
    ∀ y : ℝ, 0 ≤ y → y ≤ 2 → ∀ Q : ℝ, 1 ≤ Q →
      ‖(∫ b : ℝ in (-Q)..Q, (V b)^2*e (-y*b))-
        ((Real.pi*y^2/8 : ℝ) : ℂ)‖ ≤ 2/Q) := by
  exact window_bound

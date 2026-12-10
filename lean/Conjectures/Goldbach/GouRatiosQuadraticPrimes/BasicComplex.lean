import Mathlib

/-!
Basic complex-analytic tools for `GouRatiosQuadraticPrimes`:
* Borel-Caratheodory bound for `f' / f` on a zero-free ball;
* elementary Gamma lower bound on `Re s ≥ 1 / 2`;
* vertical contour shifting on a closed strip via Cauchy's rectangle theorem.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouQuadPrimes

noncomputable section

/-! ### Section 1: Borel-Caratheodory for `f' / f` on a zero-free ball -/

lemma borel_caratheodory_sub {f : ℂ → ℂ} {z₀ z : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) (hz : z ∈ Metric.ball z₀ R) :
    ‖f z - f z₀‖ ≤ 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re) := by
  have hz_norm : ‖z - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    have hmap : Set.MapsTo (fun w : ℂ => z₀ + w) (Metric.ball 0 R) (Metric.ball z₀ R) := by
      intro w hw
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    exact (hf.comp ((differentiable_const z₀).add differentiable_id).differentiableOn hmap).sub_const _
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re + ε) := by
    intro ε hε
    have hM₀ : (f z₀).re ≤ M := hre z₀ (Metric.mem_ball_self hR)
    have hA : 0 < M - (f z₀).re + ε := by linarith
    have hg_maps : Set.MapsTo g (Metric.ball 0 R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      simp only [Set.mem_ofPred_eq, g, Complex.sub_re]
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hA hg_diff hg_maps hR
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz_norm) (by simp [g])
    have h_eq : g (z - z₀) = f z - f z₀ := by simp [g, add_sub_cancel]
    rw [h_eq] at hbc
    calc
      ‖f z - f z₀‖ ≤ 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) := hbc
      _ = 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re + ε) := by ring
  have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖f z - f z₀‖ ≤ 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re + ε) :=
    eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ?_ h_ev
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun ε : ℝ => 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re + ε)) 0 := by
    fun_prop
  simpa using hcont.tendsto

lemma norm_deriv_center_le_of_re_le {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ 2 / R * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have htend : Tendsto (fun z : ℂ => ‖(z - z₀)⁻¹ * (f z - f z₀)‖) (𝓝[≠] z₀) (𝓝 ‖deriv f z₀‖) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).norm).congr'
      (Eventually.of_forall fun z => by simp [slope, vsub_eq_sub, smul_eq_mul])
  have hrhs : Tendsto (fun z : ℂ => 2 / (R - ‖z - z₀‖) * (M - (f z₀).re))
      (𝓝[≠] z₀) (𝓝 (2 / R * (M - (f z₀).re))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hcont : ContinuousAt (fun z : ℂ => 2 / (R - ‖z - z₀‖) * (M - (f z₀).re)) z₀ := by
      fun_prop (disch := simp [hR.ne'])
    simpa using hcont.tendsto
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      ‖(z - z₀)⁻¹ * (f z - f z₀)‖ ≤ 2 / (R - ‖z - z₀‖) * (M - (f z₀).re) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hR), self_mem_nhdsWithin] with z hz hne
    have hne' : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr hne'
    have hbc := borel_caratheodory_sub hR hf hre hz
    calc
      ‖(z - z₀)⁻¹ * (f z - f z₀)‖ = ‖z - z₀‖⁻¹ * ‖f z - f z₀‖ := by rw [norm_mul, norm_inv]
      _ ≤ ‖z - z₀‖⁻¹ * (2 * ‖z - z₀‖ / (R - ‖z - z₀‖) * (M - (f z₀).re)) := by gcongr
      _ = 2 / (R - ‖z - z₀‖) * (M - (f z₀).re) := by field_simp [hz_pos.ne']
  exact le_of_tendsto_of_tendsto htend hrhs hev

lemma norm_deriv_le_of_re_le_sharp {f : ℂ → ℂ} {z₀ z : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) (hz : z ∈ Metric.closedBall z₀ r) :
    ‖deriv f z‖ ≤ 2 * (R + r) / (R - r) ^ 2 * (M - (f z₀).re) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hz_norm : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hsub : Metric.ball z (R - r) ⊆ Metric.ball z₀ R := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w z z₀, Metric.mem_closedBall.mp hz]
  have hcenter := norm_deriv_center_le_of_re_le hRr (hf.mono hsub) (fun w hw => hre w (hsub hw))
  have hM₀ : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ (Metric.mem_ball_self hR))
  have h_frac : 2 * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ 2 * r / (R - r) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hz_norm.trans_lt hrR)) hRr]
    nlinarith [norm_nonneg (z - z₀)]
  have h2 : ‖f z - f z₀‖ ≤ 2 * r / (R - r) * (M - (f z₀).re) :=
    (borel_caratheodory_sub hR hf hre (Metric.closedBall_subset_ball hrR hz)).trans
      (mul_le_mul_of_nonneg_right h_frac hM₀)
  have h1 : (f z₀).re - (f z).re ≤ ‖f z - f z₀‖ := by
    have := Complex.abs_re_le_norm (f z₀ - f z)
    rw [Complex.sub_re, norm_sub_rev] at this
    exact (le_abs_self _).trans this
  have hdiff_re : M - (f z).re ≤ (R + r) / (R - r) * (M - (f z₀).re) := by
    calc
      M - (f z).re = (M - (f z₀).re) + ((f z₀).re - (f z).re) := by ring
      _ ≤ (M - (f z₀).re) + 2 * r / (R - r) * (M - (f z₀).re) := by linarith
      _ = (R + r) / (R - r) * (M - (f z₀).re) := by field_simp [hRr.ne']; ring
  calc
    ‖deriv f z‖ ≤ 2 / (R - r) * (M - (f z).re) := hcenter
    _ ≤ 2 / (R - r) * ((R + r) / (R - r) * (M - (f z₀).re)) := by gcongr
    _ = 2 * (R + r) / (R - r) ^ 2 * (M - (f z₀).re) := by field_simp [hRr.ne']

lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hf_ne : ∀ z ∈ Metric.ball z₀ R, f z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball z₀ R) ∧ h z₀ = 0 ∧
      (∀ z ∈ Metric.ball z₀ R, Complex.exp (h z) = f z / f z₀) ∧
      (∀ z ∈ Metric.ball z₀ R, deriv h z = deriv f z / f z) := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball z₀ R) := hf.analyticOnNhd Metric.isOpen_ball
  have h_ld_diff : DifferentiableOn ℂ (fun w => deriv f w / f w) (Metric.ball z₀ R) := by
    intro z hz
    have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hdf : DifferentiableAt ℂ (deriv f) z := (hf_an z hz).deriv.differentiableAt
    exact (hdf.div hfz (hf_ne z hz)).differentiableWithinAt
  obtain ⟨h, hh₀, hh_deriv⟩ := h_ld_diff.isExactOn_ball.with_val_at z₀ 0
  have hh_diff : DifferentiableOn ℂ h (Metric.ball z₀ R) := fun z hz =>
    (hh_deriv z hz).differentiableAt.differentiableWithinAt
  have hh_deriv_eq : ∀ z ∈ Metric.ball z₀ R, deriv h z = deriv f z / f z := fun z hz =>
    (hh_deriv z hz).deriv
  let q : ℂ → ℂ := fun z => (f z / f z₀) * Complex.exp (-h z)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball z₀ R) := fun z hz =>
    (((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).div_const _).mul
      ((hh_deriv z hz).differentiableAt.neg.cexp)).differentiableWithinAt
  have hq_deriv_zero : Set.EqOn (deriv q) 0 (Metric.ball z₀ R) := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hhz : HasDerivAt h (deriv f z / f z) z := hh_deriv z hz
    have hexp : HasDerivAt (fun w => Complex.exp (-h w)) (Complex.exp (-h z) * (-(deriv f z / f z))) z :=
      hhz.neg.cexp
    have hmul : HasDerivAt q ((deriv f z / f z₀) * Complex.exp (-h z) +
        (f z / f z₀) * (Complex.exp (-h z) * (-(deriv f z / f z)))) z :=
      (hfz.div_const (f z₀)).mul hexp
    rw [hmul.deriv]
    simp only [Pi.zero_apply]
    have hfz₀ : f z₀ ≠ 0 := hf_ne z₀ (Metric.mem_ball_self hR)
    have hfzz : f z ≠ 0 := hf_ne z hz
    field_simp [hfz₀, hfzz]
    ring
  have hq_const : Set.EqOn q (fun _ => q z₀) (Metric.ball z₀ R) := fun z hz =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
      hq_diff hq_deriv_zero hz (Metric.mem_ball_self hR)
  have hq_z₀ : q z₀ = 1 := by simp [q, hh₀, hf_ne z₀ (Metric.mem_ball_self hR)]
  refine ⟨h, hh_diff, hh₀, fun z hz => ?_, hh_deriv_eq⟩
  have hqz := hq_const hz
  rw [hq_z₀] at hqz
  dsimp only [q] at hqz
  have h1 : f z / f z₀ = (Complex.exp (-h z))⁻¹ := eq_inv_of_mul_eq_one_left hqz
  rw [← Complex.exp_neg, neg_neg] at h1
  exact h1.symm

/-- Borel-Caratheodory bound on `‖f'(z) / f(z)‖` for a holomorphic nonvanishing function on a ball. -/
theorem landau_logDeriv_le_of_ne_zero {f : ℂ → ℂ} {z₀ z : ℂ} {r R M : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hf_ne : ∀ w ∈ Metric.ball z₀ R, f w ≠ 0)
    (hf_bound : ∀ w ∈ Metric.ball z₀ R, ‖f w / f z₀‖ ≤ M)
    (hz : z ∈ Metric.closedBall z₀ r) :
    ‖deriv f z / f z‖ ≤ 2 * (R + r) / (R - r) ^ 2 * Real.log M := by
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨h, hh_diff, hh₀, hh_exp, hh_deriv⟩ := exists_holomorphic_log_on_ball hR hf hf_ne
  have hM : 1 ≤ M := by
    have h1 := hf_bound z₀ (Metric.mem_ball_self hR)
    simpa [hf_ne z₀ (Metric.mem_ball_self hR)] using h1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hre : ∀ w ∈ Metric.ball z₀ R, (h w).re ≤ Real.log M := by
    intro w hw
    have hnorm : Real.exp (h w).re = ‖f w / f z₀‖ := by
      rw [← Complex.norm_exp, hh_exp w hw]
    rw [← Real.exp_le_exp, hnorm, Real.exp_log hM_pos]
    exact hf_bound w hw
  have hbound := norm_deriv_le_of_re_le_sharp hr hrR hh_diff hre hz
  rw [hh_deriv z (Metric.closedBall_subset_ball hrR hz), hh₀, Complex.zero_re, sub_zero] at hbound
  exact hbound

/-! ### Section 2: Elementary Gamma lower bound on `Re s ≥ 1 / 2` -/

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, hnorm2]
  have htri : ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ ≤
      Real.exp |z.im| + Real.exp |z.im| := by
    calc
      ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖
        ≤ ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ := norm_add_le _ _
      _ = Real.exp (-z.im) + Real.exp z.im := by rw [h1, h2]
      _ ≤ Real.exp |z.im| + Real.exp |z.im| :=
          (add_le_add (Real.exp_le_exp.mpr (neg_le_abs z.im)) (Real.exp_le_exp.mpr (le_abs_self z.im)))
  linarith

lemma norm_sin_le_norm_mul_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ ‖z‖ * Real.exp |z.im| := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.sin ((t : ℂ) * z))
      (Complex.cos ((s : ℂ) * z) * z) s := by
    intro s
    have h0 : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by
      simpa [one_mul] using (hasDerivAt_id (s : ℂ)).mul_const z
    have h1 : HasDerivAt (fun w : ℂ => Complex.sin (w * z)) (Complex.cos ((s : ℂ) * z) * z) (s : ℂ) := by
      change HasDerivAt (Complex.sin ∘ fun w : ℂ => w * z) (Complex.cos ((s : ℂ) * z) * z) (s : ℂ)
      exact (Complex.hasDerivAt_sin ((s : ℂ) * z)).comp (s : ℂ) h0
    exact h1.comp_ofReal
  have hcont : Continuous (fun t : ℝ => Complex.cos ((t : ℂ) * z) * z) :=
    (Complex.continuous_cos.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ => hderiv s) (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.sin_zero,
    sub_zero] at hint
  rw [← hint]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖Complex.cos ((t : ℂ) * z) * z‖ ≤ ‖z‖ * Real.exp |z.im| := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    refine (norm_cos_le_exp_abs_im ((t : ℂ) * z)).trans (Real.exp_le_exp.mpr ?_)
    have him : ((t : ℂ) * z).im = t * z.im := by simp
    rw [him, abs_mul, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (abs_nonneg z.im) ht.2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa using hle

lemma norm_gamma_le_real {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x)),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

lemma real_gamma_le_four_of_mem_Icc {u : ℝ} (hu1 : (1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 3 / 2) :
    Real.Gamma u ≤ 4 := by
  have hu0 : 0 < u := by linarith
  rw [Real.Gamma_eq_integral hu0]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · intro hx
      rcases hx with ⟨h, _⟩ | h
      · exact h
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro x h1 h2; exact not_lt_of_ge h1.2 h2
  have hint_all : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (u - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hu0
  have hint_2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint_all.mono_set (fun x hx => hx.1))
    (hint_all.mono_set (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))]
  have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (u - 1) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.setIntegral_mono_on (hint_all.mono_set (fun x hx => hx.1)) ?_
      measurableSet_Ioc fun x hx => ?_
    · have := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
    · have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      have hrp : x ^ (u - 1) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
      calc Real.exp (-x) * x ^ (u - 1) ≤ 1 * x ^ (u - 1) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx.1.le _)
        _ ≤ x ^ (-(1 / 2 : ℝ)) := by simpa using hrp
  have h1_val : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  have h2 : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (u - 1) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
    calc
      ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (u - 1)
        ≤ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
          refine MeasureTheory.setIntegral_mono_on
            (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one))
            (hint_2.mono_set (Set.Ioi_subset_Ioi zero_le_one))
            measurableSet_Ioi fun x hx => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) (by linarith)) (Real.exp_pos _).le
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
          refine MeasureTheory.setIntegral_mono_set hint_2 ?_
            (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
          exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
  have h2_val : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) = 1 := by
    rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)]
    simp
  linarith

lemma norm_gamma_ge_strip_unit {u : ℝ} (hu1 : (1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 3 / 2) (t : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-Real.pi * |t|) ≤ ‖Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = u := by simp [s]
  have hs_im : s.im = t := by simp [s]
  by_cases hs1 : s = 1
  · rw [hs1, Complex.Gamma_one, norm_one]
    have ht0 : t = 0 := by
      have := congrArg Complex.im hs1
      simpa [hs_im] using this
    rw [ht0, abs_zero, mul_zero, Real.exp_zero]
    norm_num
  · have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h2s_re : ((2 : ℂ) - s).re = 2 - u := by simp [s]
    have h2s_pos : 0 < ((2 : ℂ) - s).re := by linarith
    have h2s_le : ‖Complex.Gamma ((2 : ℂ) - s)‖ ≤ 4 := by
      refine (norm_gamma_le_real h2s_pos).trans ?_
      rw [h2s_re]
      exact real_gamma_le_four_of_mem_Icc (by linarith) (by linarith)
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hshift : Complex.Gamma ((2 : ℂ) - s) = (1 - s) * Complex.Gamma (1 - s) := by
      have : (2 : ℂ) - s = (1 - s) + 1 := by ring
      rw [this, Complex.Gamma_add_one (1 - s) h1s_ne]
    have hprod : Complex.Gamma s * Complex.Gamma ((2 : ℂ) - s) =
        (Real.pi : ℂ) * (1 - s) / Complex.sin ((Real.pi : ℂ) * (1 - s)) := by
      have hsin : Complex.sin ((Real.pi : ℂ) * s) = Complex.sin ((Real.pi : ℂ) * (1 - s)) := by
        have : (Real.pi : ℂ) * s = (Real.pi : ℂ) - (Real.pi : ℂ) * (1 - s) := by ring
        rw [this, Complex.sin_pi_sub]
      rw [hshift, ← mul_assoc, mul_comm (Complex.Gamma s) (1 - s), mul_assoc, hrefl, hsin]
      ring
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * (1 - s)) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1sk : (1 : ℂ) - s = k := by
        have : (Real.pi : ℂ) * ((1 : ℂ) - s) = (Real.pi : ℂ) * (k : ℂ) := by
          linear_combination hk
        exact mul_left_cancel₀ hpi_ne this
      have hre : 1 - u = (k : ℝ) := by
        have := congrArg Complex.re h1sk
        simpa [hs_re] using this
      have hk0 : k = 0 := by
        have hklo : (-1 : ℝ) < (k : ℝ) := by linarith
        have hkhi : (k : ℝ) < 1 := by linarith
        have hklo' : (-1 : ℤ) < k := by exact_mod_cast hklo
        have hkhi' : k < (1 : ℤ) := by exact_mod_cast hkhi
        omega
      rw [hk0, Int.cast_zero] at h1sk
      exact h1s_ne h1sk
    have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * (1 - s))‖ ≤
        Real.pi * ‖1 - s‖ * Real.exp (Real.pi * |t|) := by
      have h1 := norm_sin_le_norm_mul_exp_abs_im ((Real.pi : ℂ) * (1 - s))
      have hnorm : ‖(Real.pi : ℂ) * (1 - s)‖ = Real.pi * ‖1 - s‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have him : |((Real.pi : ℂ) * (1 - s)).im| = Real.pi * |t| := by
        have : ((Real.pi : ℂ) * (1 - s)).im = Real.pi * (-t) := by simp [s]
        rw [this, abs_mul, abs_of_pos Real.pi_pos, abs_neg]
      rwa [hnorm, him] at h1
    have hprod_ge : Real.exp (-Real.pi * |t|) ≤ ‖Complex.Gamma s‖ * ‖Complex.Gamma ((2 : ℂ) - s)‖ := by
      rw [← norm_mul, hprod, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      rw [le_div_iff₀ (norm_pos_iff.mpr hsin_ne)]
      calc
        Real.exp (-Real.pi * |t|) * ‖Complex.sin ((Real.pi : ℂ) * (1 - s))‖
          ≤ Real.exp (-Real.pi * |t|) * (Real.pi * ‖1 - s‖ * Real.exp (Real.pi * |t|)) :=
            mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos _).le
        _ = Real.pi * ‖1 - s‖ * (Real.exp (-Real.pi * |t|) * Real.exp (Real.pi * |t|)) := by ring
        _ = Real.pi * ‖1 - s‖ := by rw [← Real.exp_add]; simp
    have h4 : ‖Complex.Gamma s‖ * ‖Complex.Gamma ((2 : ℂ) - s)‖ ≤ 4 * ‖Complex.Gamma s‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2s_le (norm_nonneg _)
    linarith

/-- Elementary lower bound on `‖Complex.Gamma (σ + t * I)‖` for all `σ ≥ 1 / 2` and `t : ℝ`. -/
theorem norm_gamma_ge_of_half_le_re {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) (t : ℝ) :
    (1 / 16 : ℝ) * Real.Gamma σ * Real.exp (-Real.pi * |t|) ≤
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let m : ℕ := ⌊σ - 1 / 2⌋₊
  let u : ℝ := σ - (m : ℝ)
  have hm_le : (m : ℝ) ≤ σ - 1 / 2 := Nat.floor_le (by linarith)
  have hm_lt : σ - 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu1 : (1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 3 / 2 := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have hσ_eq : σ = u + (m : ℝ) := by dsimp [u]; ring
  have hind : ∀ n : ℕ,
      Real.Gamma (u + (n : ℝ)) * ‖Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.Gamma u * ‖Complex.Gamma (((u + (n : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have huk_pos : 0 < u + (k : ℝ) := by positivity
      have huk_ne : ((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hG_real : Real.Gamma (u + ((k + 1 : ℕ) : ℝ)) =
          (u + (k : ℝ)) * Real.Gamma (u + (k : ℝ)) := by
        have : u + ((k + 1 : ℕ) : ℝ) = (u + (k : ℝ)) + 1 := by push_cast; ring
        rw [this, Real.Gamma_add_one huk_pos.ne']
      have hG_cplx : Complex.Gamma (((u + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        have : (((u + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
            (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1 := by push_cast; ring
        rw [this, Complex.Gamma_add_one _ huk_ne]
      have hre_le : u + (k : ℝ) ≤ ‖((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        simpa [abs_of_pos huk_pos] using this
      rw [hG_real, hG_cplx, norm_mul]
      calc
        (u + (k : ℝ)) * Real.Gamma (u + (k : ℝ)) * ‖Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)‖
          = (u + (k : ℝ)) * (Real.Gamma (u + (k : ℝ)) *
              ‖Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
        _ ≤ (u + (k : ℝ)) * (Real.Gamma u *
              ‖Complex.Gamma (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
            mul_le_mul_of_nonneg_left ih huk_pos.le
        _ ≤ ‖((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ * (Real.Gamma u *
              ‖Complex.Gamma (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
            mul_le_mul_of_nonneg_right hre_le (mul_nonneg (Real.Gamma_pos_of_pos hu0).le (norm_nonneg _))
        _ = Real.Gamma u * (‖((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ *
              ‖Complex.Gamma (((u + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
  have hbase := norm_gamma_ge_strip_unit hu1 hu2 t
  have hgu_le : Real.Gamma u ≤ 4 := real_gamma_le_four_of_mem_Icc hu1 hu2
  have hstep := hind m
  rw [← hσ_eq] at hstep
  have hGσ_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  have h1 : Real.Gamma σ * ((1 / 4 : ℝ) * Real.exp (-Real.pi * |t|)) ≤
      4 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    calc
      Real.Gamma σ * ((1 / 4 : ℝ) * Real.exp (-Real.pi * |t|))
        ≤ Real.Gamma σ * ‖Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hbase hGσ_pos.le
      _ ≤ Real.Gamma u * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := hstep
      _ ≤ 4 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right hgu_le (norm_nonneg _)
  linarith

/-! ### Section 3: Vertical contour shifting via Cauchy's rectangle theorem -/

/-- Shift a vertical line integral across a closed strip `[σ₁, σ₂] × ℝ` when the integrand is
holomorphic on the strip and decays as `O((1 + t^2)⁻¹)` uniformly in `σ ∈ [σ₁, σ₂]`. -/
theorem vertical_contour_shift {F : ℂ → ℂ} {σ₁ σ₂ C : ℝ} (hσ : σ₁ ≤ σ₂) (_hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂})
    (hbd : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I) := by
  have hint_vert : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ →
      Integrable (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ h1 h2
    have hcont : Continuous (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have hmaps : Set.MapsTo (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) Set.univ
          {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂} := fun t _ => by simp [h1, h2]
      exact continuousOn_univ.mp (hdiff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmaps)
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    simpa [div_eq_mul_inv] using hbd σ h1 h2 t
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * ((∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))) := by
    intro T _
    set z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (σ₂ : ℂ) + ((T : ℝ) : ℂ) * Complex.I
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {u : ℂ | σ₁ ≤ u.re ∧ u.re ≤ σ₂} := by
      intro u hu
      have hre : u.re ∈ Set.uIcc σ₁ σ₂ := by simpa [z, w] using hu.1
      rwa [Set.uIcc_of_le hσ] at hre
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hdiff.mono hsub)
    simp only [z, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hcauchy
    have h1 := congrArg (Complex.I * ·) hcauchy
    simp only [mul_zero, mul_add, mul_sub, ← mul_assoc, Complex.I_mul_I] at h1
    linear_combination -h1
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hint_vert σ₁ le_rfl hσ) tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hint_vert σ₂ hσ le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hhoriz : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)))) atTop (𝓝 0) := by
    have htop : Tendsto (fun T : ℝ => 2 * (C / (1 + T ^ 2)) * (σ₂ - σ₁)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ => (1 : ℝ) + T ^ 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
      have hinv := tendsto_inv_atTop_zero.comp hsq
      have hmul := (hinv.const_mul (2 * C)).mul_const (σ₂ - σ₁)
      simpa [div_eq_mul_inv, mul_assoc] using hmul
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun T _ => ?_⟩) htop
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd_neg : ‖∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤
        (C / (1 + T ^ 2)) * (σ₂ - σ₁) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
        (C := C / (1 + T ^ 2)) (f := fun x : ℝ => F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        (fun x hx => by
          rw [Set.uIoc_of_le hσ] at hx
          have := hbd x hx.1.le hx.2 (-T)
          rwa [neg_sq] at this)
      rwa [abs_of_nonneg (sub_nonneg.mpr hσ)] at h
    have hbd_pos : ‖∫ x in σ₁..σ₂, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)‖ ≤
        (C / (1 + T ^ 2)) * (σ₂ - σ₁) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
        (C := C / (1 + T ^ 2)) (f := fun x : ℝ => F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        (fun x hx => by
          rw [Set.uIoc_of_le hσ] at hx
          exact hbd x hx.1.le hx.2 T)
      rwa [abs_of_nonneg (sub_nonneg.mpr hσ)] at h
    calc
      ‖(∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₁..σ₂, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))‖
        ≤ ‖∫ x in σ₁..σ₂, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ x in σ₁..σ₂, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (C / (1 + T ^ 2)) * (σ₂ - σ₁) + (C / (1 + T ^ 2)) * (σ₂ - σ₁) := add_le_add hbd_neg hbd_pos
      _ = 2 * (C / (1 + T ^ 2)) * (σ₂ - σ₁) := by ring
  have hsub_zero : (∫ t : ℝ, F ((σ₂ : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, F ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) = 0 :=
    tendsto_nhds_unique (hlim2.sub hlim1)
      (hhoriz.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT => (hrect T (by linarith)).symm⟩))
  exact (sub_eq_zero.mp hsub_zero).symm

end

end GouQuadPrimes

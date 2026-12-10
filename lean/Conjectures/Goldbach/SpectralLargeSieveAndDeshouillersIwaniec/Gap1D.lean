import Mathlib

/-!
# One-dimensional inequalities for the spectral gap 1/4 of SL2(Z)

Formalization of Lemmas 5.1, 5.2 and 5.3 of `soft_route/gap_and_operator.md`, section 5.

* `poincare_unit_interval` (Lemma 5.1): for a C^1 function h on [a, a+1] with mean m,
  the integral of |h - m|^2 is at most (1/2) times the integral of |h'|^2.
* `trace_unit_interval` (Lemma 5.2): |h(a)|^2 is at most 2 times the integral of |h|^2 plus
  the integral of |h'|^2, both over [a, a+1].
* `zero_mode_ineq` (Lemma 5.3): for bounded C^1 g on [1, oo) with g' in L^2 and
  the integral of g(y)/y^2 over (1, oo) equal to zero,
  the integral of |g'|^2 minus (1/4) the integral of |g|^2/y^2 is at least (1/2)|g(1)|^2.

Each is proved first for real-valued functions, then for complex-valued functions by
splitting into real and imaginary parts.

Proof of Lemma 5.3 used here: for c = g(1) and Phi(y) = (g^2/2 - 2 c g + c^2)/y one has the
pointwise identity
  g'^2 - g^2/(4y^2) = (g' - g/(2y) + c/y)^2 - c g/y^2 + Phi'(y),
so on [1, Y] the left side integrates to at least - c (integral of g/y^2) + Phi(Y) + c^2/2;
let Y tend to infinity (Phi(Y) = O(1/Y) as g is bounded, and the mean-zero condition kills
the middle term).
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace DISoft

/-! ## Auxiliary facts -/

/-- Cauchy-Schwarz on an interval: (integral of u)^2 is at most (b - a) times the integral
of u^2. -/
theorem gap1d_sq_integral_le {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : IntervalIntegrable u volume a b)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume a b) :
    (∫ x in a..b, u x) ^ 2 ≤ (b - a) * ∫ x in a..b, u x ^ 2 := by
  set S := ∫ x in a..b, u x with hS
  set Q := ∫ x in a..b, u x ^ 2 with hQ
  have hexp : (fun x => ((b - a) * u x - S) ^ 2) =
      fun x => ((b - a) ^ 2 * u x ^ 2 - (2 * (b - a) * S) * u x) + S ^ 2 := by
    funext x; ring
  have h0 : 0 ≤ ∫ x in a..b, ((b - a) * u x - S) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have e : ∫ x in a..b, ((b - a) * u x - S) ^ 2 =
      (b - a) ^ 2 * Q - 2 * (b - a) * S * S + (b - a) * S ^ 2 := by
    rw [hexp, intervalIntegral.integral_add ((hu2.const_mul _).sub (hu.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hu2.const_mul _) (hu.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, ← hS, ← hQ]
  rw [e] at h0
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp [S]
  · have hL : 0 < b - a := sub_pos.mpr h
    have h1 : 0 ≤ (b - a) * ((b - a) * Q - S ^ 2) := by nlinarith
    have h2 := (mul_nonneg_iff_of_pos_left hL).mp h1
    linarith

theorem gap1d_hasDerivAt_re {h : ℝ → ℂ} {h' : ℂ} {x : ℝ} (hd : HasDerivAt h h' x) :
    HasDerivAt (fun t => (h t).re) h'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  simp only [Function.comp_def, Complex.reCLM_apply] at this
  exact this

theorem gap1d_hasDerivAt_im {h : ℝ → ℂ} {h' : ℂ} {x : ℝ} (hd : HasDerivAt h h' x) :
    HasDerivAt (fun t => (h t).im) h'.im x := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  simp only [Function.comp_def, Complex.imCLM_apply] at this
  exact this

theorem gap1d_sq_norm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ## Lemma 5.1 (Poincare on an interval of length 1) -/

theorem poincare_unit_interval_real {h h' : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn h (Icc a (a + 1)))
    (hd : ∀ x ∈ Ioo a (a + 1), HasDerivAt h (h' x) x)
    (hc' : ContinuousOn h' (Icc a (a + 1))) :
    ∫ x in a..a + 1, (h x - ∫ t in a..a + 1, h t) ^ 2 ≤
      (1 / 2) * ∫ x in a..a + 1, h' x ^ 2 := by
  set m := ∫ t in a..a + 1, h t with hm
  set Q := ∫ x in a..a + 1, h' x ^ 2 with hQ
  have hle : a ≤ a + 1 := by linarith
  have hhi : IntervalIntegrable h volume a (a + 1) := hc.intervalIntegrable_of_Icc hle
  have hpt : ∀ x ∈ Icc a (a + 1), (h x - h a) ^ 2 ≤ (x - a) * Q := by
    intro x hx
    have hax : a ≤ x := hx.1
    have hsub : Icc a x ⊆ Icc a (a + 1) := Icc_subset_Icc le_rfl hx.2
    have hftc : ∫ t in a..x, h' t = h x - h a :=
      integral_eq_sub_of_hasDerivAt_of_le hax (hc.mono hsub)
        (fun t ht => hd t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        ((hc'.mono hsub).intervalIntegrable_of_Icc (μ := volume) hax)
    have hcs := gap1d_sq_integral_le hax ((hc'.mono hsub).intervalIntegrable_of_Icc (μ := volume) hax)
      (((hc'.pow 2).mono hsub).intervalIntegrable_of_Icc (μ := volume) hax)
    rw [hftc] at hcs
    have hmono : ∫ t in a..x, h' t ^ 2 ≤ Q := by
      have j1 : IntervalIntegrable (fun t => h' t ^ 2) volume a x :=
        ((hc'.pow 2).mono hsub).intervalIntegrable_of_Icc hax
      have j2 : IntervalIntegrable (fun t => h' t ^ 2) volume x (a + 1) :=
        ((hc'.pow 2).mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
      have hsplit := integral_add_adjacent_intervals j1 j2
      rw [← hQ] at hsplit
      have hnn : 0 ≤ ∫ t in x..a + 1, h' t ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 (fun t _ => sq_nonneg _)
      linarith
    calc (h x - h a) ^ 2 ≤ (x - a) * ∫ t in a..x, h' t ^ 2 := hcs
      _ ≤ (x - a) * Q := mul_le_mul_of_nonneg_left hmono (by linarith)
  have hI1 : IntervalIntegrable (fun x => (h x - h a) ^ 2) volume a (a + 1) :=
    ((hc.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hle
  have hint1 : ∫ x in a..a + 1, (h x - h a) ^ 2 ≤ ∫ x in a..a + 1, (x - a) * Q :=
    intervalIntegral.integral_mono_on hle hI1
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a (a + 1)) hpt
  have hlin : ∫ x in a..a + 1, (x - a) * Q = Q / 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (intervalIntegrable_id (μ := volume) (a := a) (b := a + 1))
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hI2 : IntervalIntegrable (fun x => h x - h a) volume a (a + 1) :=
    hhi.sub intervalIntegrable_const
  have hmean : ∫ x in a..a + 1, (h x - h a) = m - h a := by
    rw [intervalIntegral.integral_sub hhi intervalIntegrable_const, intervalIntegral.integral_const,
      ← hm]
    simp
  have hexp : (fun x => (h x - m) ^ 2) =
      fun x => ((h x - h a) ^ 2 - (2 * (m - h a)) * (h x - h a)) + (m - h a) ^ 2 := by
    funext x; ring
  have hsq : ∫ x in a..a + 1, (h x - m) ^ 2 =
      (∫ x in a..a + 1, (h x - h a) ^ 2) - (m - h a) ^ 2 := by
    rw [hexp, intervalIntegral.integral_add (hI1.sub (hI2.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hI1 (hI2.const_mul _), intervalIntegral.integral_const_mul,
      hmean, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hsq]
  nlinarith [sq_nonneg (m - h a)]

/-- **Lemma 5.1** (complex-valued). -/
theorem poincare_unit_interval {h h' : ℝ → ℂ} {a : ℝ}
    (hc : ContinuousOn h (Icc a (a + 1)))
    (hd : ∀ x ∈ Ioo a (a + 1), HasDerivAt h (h' x) x)
    (hc' : ContinuousOn h' (Icc a (a + 1))) :
    ∫ x in a..a + 1, ‖h x - ∫ t in a..a + 1, h t‖ ^ 2 ≤
      (1 / 2) * ∫ x in a..a + 1, ‖h' x‖ ^ 2 := by
  have hle : a ≤ a + 1 := by linarith
  have hcr : ContinuousOn (fun x => (h x).re) (Icc a (a + 1)) :=
    Complex.continuous_re.comp_continuousOn hc
  have hci : ContinuousOn (fun x => (h x).im) (Icc a (a + 1)) :=
    Complex.continuous_im.comp_continuousOn hc
  have hcr' : ContinuousOn (fun x => (h' x).re) (Icc a (a + 1)) :=
    Complex.continuous_re.comp_continuousOn hc'
  have hci' : ContinuousOn (fun x => (h' x).im) (Icc a (a + 1)) :=
    Complex.continuous_im.comp_continuousOn hc'
  have hre := poincare_unit_interval_real hcr (fun x hx => gap1d_hasDerivAt_re (hd x hx)) hcr'
  have him := poincare_unit_interval_real hci (fun x hx => gap1d_hasDerivAt_im (hd x hx)) hci'
  have hhi : IntervalIntegrable h volume a (a + 1) := hc.intervalIntegrable_of_Icc hle
  have hm_re : (∫ t in a..a + 1, h t).re = ∫ t in a..a + 1, (h t).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm hhi
    simpa using this.symm
  have hm_im : (∫ t in a..a + 1, h t).im = ∫ t in a..a + 1, (h t).im := by
    have := Complex.imCLM.intervalIntegral_comp_comm hhi
    simpa using this.symm
  simp_rw [gap1d_sq_norm, Complex.sub_re, Complex.sub_im, hm_re, hm_im]
  set mr := ∫ t in a..a + 1, (h t).re
  set mi := ∫ t in a..a + 1, (h t).im
  have i1 : IntervalIntegrable (fun x => ((h x).re - mr) ^ 2) volume a (a + 1) :=
    ((hcr.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hle
  have i2 : IntervalIntegrable (fun x => ((h x).im - mi) ^ 2) volume a (a + 1) :=
    ((hci.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hle
  have i3 : IntervalIntegrable (fun x => (h' x).re ^ 2) volume a (a + 1) :=
    (hcr'.pow 2).intervalIntegrable_of_Icc hle
  have i4 : IntervalIntegrable (fun x => (h' x).im ^ 2) volume a (a + 1) :=
    (hci'.pow 2).intervalIntegrable_of_Icc hle
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4]
  linarith

/-! ## Lemma 5.2 (trace bound) -/

theorem trace_unit_interval_real {h h' : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn h (Icc a (a + 1)))
    (hd : ∀ x ∈ Ioo a (a + 1), HasDerivAt h (h' x) x)
    (hc' : ContinuousOn h' (Icc a (a + 1))) :
    h a ^ 2 ≤ 2 * (∫ x in a..a + 1, h x ^ 2) + ∫ x in a..a + 1, h' x ^ 2 := by
  have hle : a ≤ a + 1 := by linarith
  have hφd : ∀ y ∈ Ioo a (a + 1), HasDerivAt (fun y => (a + 1 - y) * (h y * h y))
      ((-1) * (h y * h y) + (a + 1 - y) * (h' y * h y + h y * h' y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => a + 1 - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (a + 1)
    exact h1.mul ((hd y hy).mul (hd y hy))
  have hφc : ContinuousOn (fun y => (a + 1 - y) * (h y * h y)) (Icc a (a + 1)) :=
    (continuousOn_const.sub continuousOn_id).mul (hc.mul hc)
  have hφ'c : ContinuousOn
      (fun y => (-1) * (h y * h y) + (a + 1 - y) * (h' y * h y + h y * h' y)) (Icc a (a + 1)) :=
    (continuousOn_const.mul (hc.mul hc)).add
      ((continuousOn_const.sub continuousOn_id).mul ((hc'.mul hc).add (hc.mul hc')))
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hle hφc hφd
    (hφ'c.intervalIntegrable_of_Icc hle)
  have hpt : ∀ y ∈ Icc a (a + 1),
      -((-1) * (h y * h y) + (a + 1 - y) * (h' y * h y + h y * h' y)) ≤
        2 * h y ^ 2 + h' y ^ 2 := by
    intro y hy
    have hs0 : 0 ≤ a + 1 - y := by linarith [hy.2]
    have hs1 : a + 1 - y ≤ 1 := by linarith [hy.1]
    have hk : 0 ≤ (1 - (a + 1 - y) ^ 2) * h y ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg ((a + 1 - y) * h y + h' y)]
  have hI2 : IntervalIntegrable (fun x => h x ^ 2) volume a (a + 1) :=
    (hc.pow 2).intervalIntegrable_of_Icc hle
  have hI2' : IntervalIntegrable (fun x => h' x ^ 2) volume a (a + 1) :=
    (hc'.pow 2).intervalIntegrable_of_Icc hle
  have hIneg : IntervalIntegrable
      (fun y => -((-1) * (h y * h y) + (a + 1 - y) * (h' y * h y + h y * h' y)))
      volume a (a + 1) := hφ'c.neg.intervalIntegrable_of_Icc hle
  have hIsum : IntervalIntegrable (fun y => 2 * h y ^ 2 + h' y ^ 2) volume a (a + 1) :=
    (hI2.const_mul 2).add hI2'
  have hmono := intervalIntegral.integral_mono_on hle hIneg hIsum hpt
  rw [intervalIntegral.integral_neg, hftc, intervalIntegral.integral_add (hI2.const_mul 2) hI2',
    intervalIntegral.integral_const_mul] at hmono
  have e1 : (a + 1 - (a + 1)) * (h (a + 1) * h (a + 1)) = 0 := by ring
  have e2 : (a + 1 - a) * (h a * h a) = h a ^ 2 := by ring
  rw [e1, e2] at hmono
  linarith

/-- **Lemma 5.2** (complex-valued). -/
theorem trace_unit_interval {h h' : ℝ → ℂ} {a : ℝ}
    (hc : ContinuousOn h (Icc a (a + 1)))
    (hd : ∀ x ∈ Ioo a (a + 1), HasDerivAt h (h' x) x)
    (hc' : ContinuousOn h' (Icc a (a + 1))) :
    ‖h a‖ ^ 2 ≤ 2 * (∫ x in a..a + 1, ‖h x‖ ^ 2) + ∫ x in a..a + 1, ‖h' x‖ ^ 2 := by
  have hle : a ≤ a + 1 := by linarith
  have hcr : ContinuousOn (fun x => (h x).re) (Icc a (a + 1)) :=
    Complex.continuous_re.comp_continuousOn hc
  have hci : ContinuousOn (fun x => (h x).im) (Icc a (a + 1)) :=
    Complex.continuous_im.comp_continuousOn hc
  have hcr' : ContinuousOn (fun x => (h' x).re) (Icc a (a + 1)) :=
    Complex.continuous_re.comp_continuousOn hc'
  have hci' : ContinuousOn (fun x => (h' x).im) (Icc a (a + 1)) :=
    Complex.continuous_im.comp_continuousOn hc'
  have hre := trace_unit_interval_real hcr (fun x hx => gap1d_hasDerivAt_re (hd x hx)) hcr'
  have him := trace_unit_interval_real hci (fun x hx => gap1d_hasDerivAt_im (hd x hx)) hci'
  simp_rw [gap1d_sq_norm]
  have i1 : IntervalIntegrable (fun x => (h x).re ^ 2) volume a (a + 1) :=
    (hcr.pow 2).intervalIntegrable_of_Icc hle
  have i2 : IntervalIntegrable (fun x => (h x).im ^ 2) volume a (a + 1) :=
    (hci.pow 2).intervalIntegrable_of_Icc hle
  have i3 : IntervalIntegrable (fun x => (h' x).re ^ 2) volume a (a + 1) :=
    (hcr'.pow 2).intervalIntegrable_of_Icc hle
  have i4 : IntervalIntegrable (fun x => (h' x).im ^ 2) volume a (a + 1) :=
    (hci'.pow 2).intervalIntegrable_of_Icc hle
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4]
  linarith

/-! ## Lemma 5.3 (the zero-mode inequality) -/

theorem gap1d_integrableOn_inv_sq : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
  simp only
  rw [Real.rpow_neg hx0, Real.rpow_two]

theorem gap1d_tendsto_bdd_mul_inv {u : ℝ → ℝ} {K : ℝ} (hu : ∀ᶠ Y in atTop, |u Y| ≤ K) :
    Tendsto (fun Y => u Y * Y⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (by simpa using tendsto_inv_atTop_zero.const_mul K)
  filter_upwards [hu, eventually_gt_atTop 0] with Y h1 h2
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h2.le)

theorem zero_mode_ineq_real {g g' : ℝ → ℝ} (hc : ContinuousOn g (Ici 1))
    (hd : ∀ y ∈ Ioi (1 : ℝ), HasDerivAt g (g' y) y)
    (hc' : ContinuousOn g' (Ici 1))
    (hg'2 : IntegrableOn (fun y => g' y ^ 2) (Ioi 1))
    {M : ℝ} (hM : ∀ y ∈ Ici (1 : ℝ), |g y| ≤ M)
    (hmean : ∫ y in Ioi (1 : ℝ), g y / y ^ 2 = 0) :
    (1 / 2) * g 1 ^ 2 ≤
      (∫ y in Ioi (1 : ℝ), g' y ^ 2) - (1 / 4) * ∫ y in Ioi (1 : ℝ), g y ^ 2 / y ^ 2 := by
  set c := g 1 with hcdef
  have hcI : ContinuousOn g (Ioi 1) := hc.mono Ioi_subset_Ici_self
  have hpow2 : ContinuousOn (fun y : ℝ => y ^ 2) (Ioi 1) := (continuous_pow 2).continuousOn
  have hne : ∀ y ∈ Ioi (1 : ℝ), y ^ 2 ≠ 0 := fun y hy =>
    pow_ne_zero 2 (ne_of_gt (lt_trans one_pos hy))
  -- integrability on (1, oo)
  have hgy : IntegrableOn (fun y => g y / y ^ 2) (Ioi 1) := by
    refine Integrable.mono' (gap1d_integrableOn_inv_sq.const_mul M)
      ((hcI.div hpow2 hne).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy2 : 0 < y ^ 2 := by have : (0 : ℝ) < y := lt_trans one_pos hy; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hM y (mem_Ici.mpr (le_of_lt hy))) (by positivity)
  have hgy2 : IntegrableOn (fun y => g y ^ 2 / y ^ 2) (Ioi 1) := by
    refine Integrable.mono' (gap1d_integrableOn_inv_sq.const_mul (M ^ 2))
      (((hcI.pow 2).div hpow2 hne).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy2 : 0 < y ^ 2 := by have : (0 : ℝ) < y := lt_trans one_pos hy; positivity
    have hgM := hM y (mem_Ici.mpr (le_of_lt hy))
    have hsq : g y ^ 2 ≤ M ^ 2 := by
      have h0 := abs_nonneg (g y)
      nlinarith [sq_abs (g y)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy2, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  -- the main inequality on [1, Y]
  have hmain : ∀ Y : ℝ, 1 ≤ Y →
      -c * (∫ y in (1 : ℝ)..Y, g y / y ^ 2) +
          ((g Y ^ 2 / 2 - 2 * c * g Y + c ^ 2) * Y⁻¹ + c ^ 2 / 2) ≤
        ∫ y in (1 : ℝ)..Y, (g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2)) := by
    intro Y hY
    have hsub : Icc 1 Y ⊆ Ici (1 : ℝ) := Icc_subset_Ici_self
    have hgc : ContinuousOn g (Icc 1 Y) := hc.mono hsub
    have hg'c : ContinuousOn g' (Icc 1 Y) := hc'.mono hsub
    have hpos : ∀ y ∈ Icc (1 : ℝ) Y, 0 < y := fun y hy => lt_of_lt_of_le one_pos hy.1
    have hinvc : ContinuousOn (fun y : ℝ => y⁻¹) (Icc 1 Y) :=
      continuousOn_inv₀.mono (fun y hy => ne_of_gt (hpos y hy))
    have hN : ∀ y ∈ Ioi (1 : ℝ), HasDerivAt (fun y => g y ^ 2 / 2 - 2 * c * g y + c ^ 2)
        (g y * g' y - 2 * c * g' y) y := by
      intro y hy
      have := ((((hd y hy).pow 2).div_const 2).sub ((hd y hy).const_mul (2 * c))).add_const
        (c ^ 2)
      convert this using 1
      simp only [Nat.cast_ofNat]
      ring
    have hΦ : ∀ y ∈ Ioo (1 : ℝ) Y, HasDerivAt
        (fun y => (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * y⁻¹)
        ((g y * g' y - 2 * c * g' y) * y⁻¹ +
          (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * (-(y ^ 2)⁻¹)) y := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt (lt_trans one_pos hy.1)
      exact (hN y hy.1).mul (hasDerivAt_inv hy0)
    have hinv2c : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Icc 1 Y) :=
      (continuousOn_inv₀.comp (continuous_pow 2).continuousOn
        (fun y hy => pow_ne_zero 2 (ne_of_gt (hpos y hy))))
    have hΦc : ContinuousOn (fun y => (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * y⁻¹) (Icc 1 Y) :=
      ((((hgc.pow 2).div_const 2).sub (continuousOn_const.mul hgc)).add
        continuousOn_const).mul hinvc
    have hΦ'c : ContinuousOn (fun y => (g y * g' y - 2 * c * g' y) * y⁻¹ +
          (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * (-(y ^ 2)⁻¹)) (Icc 1 Y) :=
      (((hgc.mul hg'c).sub (continuousOn_const.mul hg'c)).mul hinvc).add
        (((((hgc.pow 2).div_const 2).sub (continuousOn_const.mul hgc)).add
          continuousOn_const).mul hinv2c.neg)
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hY hΦc hΦ
      (hΦ'c.intervalIntegrable_of_Icc hY)
    have hgyc : ContinuousOn (fun y => g y / y ^ 2) (Icc 1 Y) :=
      hgc.div (continuous_pow 2).continuousOn
        (fun y hy => pow_ne_zero 2 (ne_of_gt (hpos y hy)))
    have hlhsc : ContinuousOn (fun y => g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2)) (Icc 1 Y) :=
      (hg'c.pow 2).sub (continuousOn_const.mul ((hgc.pow 2).div (continuous_pow 2).continuousOn
        (fun y hy => pow_ne_zero 2 (ne_of_gt (hpos y hy)))))
    have hpt : ∀ y ∈ Icc (1 : ℝ) Y,
        -c * (g y / y ^ 2) + ((g y * g' y - 2 * c * g' y) * y⁻¹ +
          (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * (-(y ^ 2)⁻¹)) ≤
        g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2) := by
      intro y hy
      have hy0 : y ≠ 0 := ne_of_gt (hpos y hy)
      have key : g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2) -
          (-c * (g y / y ^ 2) + ((g y * g' y - 2 * c * g' y) * y⁻¹ +
            (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * (-(y ^ 2)⁻¹))) =
          (g' y - g y / (2 * y) + c / y) ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg (g' y - g y / (2 * y) + c / y)]
    have k1 : IntervalIntegrable (fun y => -c * (g y / y ^ 2)) volume 1 Y :=
      (continuousOn_const.mul hgyc).intervalIntegrable_of_Icc hY
    have k2 : IntervalIntegrable (fun y => (g y * g' y - 2 * c * g' y) * y⁻¹ +
          (g y ^ 2 / 2 - 2 * c * g y + c ^ 2) * (-(y ^ 2)⁻¹)) volume 1 Y :=
      hΦ'c.intervalIntegrable_of_Icc hY
    have k3 : IntervalIntegrable (fun y => g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2)) volume 1 Y :=
      hlhsc.intervalIntegrable_of_Icc hY
    have hmono := intervalIntegral.integral_mono_on hY (k1.add k2) k3 hpt
    rw [intervalIntegral.integral_add k1 k2, intervalIntegral.integral_const_mul, hftc] at hmono
    have e1 : (g 1 ^ 2 / 2 - 2 * c * g 1 + c ^ 2) * (1 : ℝ)⁻¹ = -(c ^ 2 / 2) := by
      rw [← hcdef]; ring
    rw [e1] at hmono
    linarith
  -- pass to the limit Y -> oo
  have hlim1 : Tendsto (fun Y => ∫ y in (1 : ℝ)..Y, (g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2)))
      atTop (𝓝 (∫ y in Ioi (1 : ℝ), (g' y ^ 2 - 1 / 4 * (g y ^ 2 / y ^ 2)))) :=
    intervalIntegral_tendsto_integral_Ioi (μ := volume) 1 (hg'2.sub (hgy2.const_mul (1 / 4))) tendsto_id
  have hlim2 : Tendsto (fun Y => ∫ y in (1 : ℝ)..Y, g y / y ^ 2) atTop (𝓝 0) := by
    rw [← hmean]
    exact intervalIntegral_tendsto_integral_Ioi (μ := volume) 1 hgy tendsto_id
  have hbdd : ∀ᶠ Y in atTop, |g Y ^ 2 / 2 - 2 * c * g Y + c ^ 2| ≤
      M ^ 2 + 2 * |c| * M + c ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hgM := hM Y (mem_Ici.mpr hY)
    have h0 := abs_nonneg (g Y)
    have hsq : g Y ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (g Y)]
    have hca : |c * g Y| ≤ |c| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgM (abs_nonneg c)
    have hca' := abs_le.mp hca
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g Y), sq_nonneg c, sq_nonneg M]
  have hlim3 := gap1d_tendsto_bdd_mul_inv hbdd
  have hlimr : Tendsto (fun Y => -c * (∫ y in (1 : ℝ)..Y, g y / y ^ 2) +
      ((g Y ^ 2 / 2 - 2 * c * g Y + c ^ 2) * Y⁻¹ + c ^ 2 / 2)) atTop
      (𝓝 (-c * 0 + (0 + c ^ 2 / 2))) :=
    (hlim2.const_mul (-c)).add (hlim3.add tendsto_const_nhds)
  have hfin := le_of_tendsto_of_tendsto hlimr hlim1
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY using hmain Y hY)
  rw [integral_sub hg'2 (hgy2.const_mul (1 / 4)), MeasureTheory.integral_const_mul] at hfin
  linarith

/-- **Lemma 5.3** (complex-valued): the zero-mode inequality (*). -/
theorem zero_mode_ineq {g g' : ℝ → ℂ} (hc : ContinuousOn g (Ici 1))
    (hd : ∀ y ∈ Ioi (1 : ℝ), HasDerivAt g (g' y) y)
    (hc' : ContinuousOn g' (Ici 1))
    (hg'2 : IntegrableOn (fun y => ‖g' y‖ ^ 2) (Ioi 1))
    {M : ℝ} (hM : ∀ y ∈ Ici (1 : ℝ), ‖g y‖ ≤ M)
    (hmean : ∫ y in Ioi (1 : ℝ), g y / (y : ℂ) ^ 2 = 0) :
    (1 / 2) * ‖g 1‖ ^ 2 ≤
      (∫ y in Ioi (1 : ℝ), ‖g' y‖ ^ 2) - (1 / 4) * ∫ y in Ioi (1 : ℝ), ‖g y‖ ^ 2 / y ^ 2 := by
  have hcr : ContinuousOn (fun x => (g x).re) (Ici 1) :=
    Complex.continuous_re.comp_continuousOn hc
  have hci : ContinuousOn (fun x => (g x).im) (Ici 1) :=
    Complex.continuous_im.comp_continuousOn hc
  have hcr' : ContinuousOn (fun x => (g' x).re) (Ici 1) :=
    Complex.continuous_re.comp_continuousOn hc'
  have hci' : ContinuousOn (fun x => (g' x).im) (Ici 1) :=
    Complex.continuous_im.comp_continuousOn hc'
  have hsub : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
  have hre2 : IntegrableOn (fun y => (g' y).re ^ 2) (Ioi 1) := by
    refine Integrable.mono' hg'2
      (((hcr'.mono hsub).pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), gap1d_sq_norm]
    nlinarith [sq_nonneg (g' y).im]
  have him2 : IntegrableOn (fun y => (g' y).im ^ 2) (Ioi 1) := by
    refine Integrable.mono' hg'2
      (((hci'.mono hsub).pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), gap1d_sq_norm]
    nlinarith [sq_nonneg (g' y).re]
  have hMr : ∀ y ∈ Ici (1 : ℝ), |(g y).re| ≤ M := fun y hy =>
    le_trans (Complex.abs_re_le_norm _) (hM y hy)
  have hMi : ∀ y ∈ Ici (1 : ℝ), |(g y).im| ≤ M := fun y hy =>
    le_trans (Complex.abs_im_le_norm _) (hM y hy)
  -- integrability of the complex weight
  have hne : ∀ y ∈ Ioi (1 : ℝ), y ^ 2 ≠ 0 := fun y hy =>
    pow_ne_zero 2 (ne_of_gt (lt_trans one_pos hy))
  have hcast : ∀ y : ℝ, g y / (y : ℂ) ^ 2 = g y / ((y ^ 2 : ℝ) : ℂ) := by
    intro y; push_cast; ring
  have hgyC : IntegrableOn (fun y => g y / (y : ℂ) ^ 2) (Ioi 1) := by
    refine Integrable.mono' (gap1d_integrableOn_inv_sq.const_mul M) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (hc.mono hsub).div ((Complex.continuous_ofReal.pow 2).continuousOn)
        (fun y hy => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans one_pos hy))))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
      have hy2 : 0 < y ^ 2 := by have : (0 : ℝ) < y := lt_trans one_pos hy; positivity
      rw [hcast, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM y (mem_Ici.mpr (le_of_lt hy))) (by positivity)
  have hmr : ∫ y in Ioi (1 : ℝ), (g y).re / y ^ 2 = 0 := by
    have := Complex.reCLM.integral_comp_comm hgyC
    simp only [Complex.reCLM_apply, hmean, Complex.zero_re] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [hcast, Complex.div_ofReal_re]
  have hmi : ∫ y in Ioi (1 : ℝ), (g y).im / y ^ 2 = 0 := by
    have := Complex.imCLM.integral_comp_comm hgyC
    simp only [Complex.imCLM_apply, hmean, Complex.zero_im] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [hcast, Complex.div_ofReal_im]
  have hre := zero_mode_ineq_real hcr (fun y hy => gap1d_hasDerivAt_re (hd y hy)) hcr' hre2
    hMr hmr
  have him := zero_mode_ineq_real hci (fun y hy => gap1d_hasDerivAt_im (hd y hy)) hci' him2
    hMi hmi
  -- integrability of the squared parts divided by y^2
  have hbd : ∀ (u : ℝ → ℝ), ContinuousOn u (Ici 1) → (∀ y ∈ Ici (1 : ℝ), |u y| ≤ M) →
      IntegrableOn (fun y => u y ^ 2 / y ^ 2) (Ioi 1) := by
    intro u hu huM
    refine Integrable.mono' (gap1d_integrableOn_inv_sq.const_mul (M ^ 2))
      ((((hu.mono hsub).pow 2).div (continuous_pow 2).continuousOn hne).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy2 : 0 < y ^ 2 := by have : (0 : ℝ) < y := lt_trans one_pos hy; positivity
    have hgM := huM y (mem_Ici.mpr (le_of_lt hy))
    have hsq : u y ^ 2 ≤ M ^ 2 := by
      have h0 := abs_nonneg (u y)
      nlinarith [sq_abs (u y)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy2, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hsplit2 : ∀ y : ℝ, ‖g y‖ ^ 2 / y ^ 2 = (g y).re ^ 2 / y ^ 2 + (g y).im ^ 2 / y ^ 2 := by
    intro y; rw [gap1d_sq_norm, add_div]
  simp_rw [hsplit2, gap1d_sq_norm]
  rw [integral_add hre2 him2, integral_add (hbd _ hcr hMr) (hbd _ hci hMi)]
  linarith

end DISoft

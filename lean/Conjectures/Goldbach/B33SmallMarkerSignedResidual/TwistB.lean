import Conjectures.Goldbach.B33SmallMarkerSignedResidual.TwistA

open Complex MeasureTheory Set Filter Topology
namespace TwistedGRH
lemma norm_cexp_real_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

lemma ibp_osc {A φ g A' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hg0 : ∀ s ∈ Icc a b, g s ≠ 0) :
    ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      ((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) -
      ((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) -
      ∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hud : ∀ s ∈ uIcc a b, HasDerivAt (fun s => ((A s / g s : ℝ) : ℂ) * (-Complex.I))
      ((((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (((hA s).div (hg s) (hg0 s hs)).ofReal_comp).mul_const (-Complex.I)
  have hvd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => Complex.exp ((φ s : ℂ) * Complex.I))
      (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) s := by
    intro s _
    exact (((hφ s).ofReal_comp).mul_const Complex.I).cexp
  have hnum : Continuous (fun s => A' s * g s - A s * g' s) :=
    (hA'c.mul hgc).sub (hAc.mul hg'c)
  have hden : Continuous (fun s => g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s => (A' s * g s - A s * g' s) / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hu'i : IntervalIntegrable
      (fun s => (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) volume a b :=
    ((continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).intervalIntegrable
  have hv'i : IntervalIntegrable
      (fun s => Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun s => Complex.exp ((φ s : ℂ) * Complex.I) *
      ((g s : ℂ) * Complex.I)).intervalIntegrable a b
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hvd hu'i hv'i
  have heq : EqOn (fun s => ((A s / g s : ℝ) : ℂ) * (-Complex.I) *
      (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)))
      (fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)) (uIcc a b) := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hgs : (g s : ℂ) ≠ 0 := by exact_mod_cast hg0 s hs
    simp only
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_congr heq] at hparts
  rw [hparts]

lemma int_abs_deriv_div_sq_le {g g' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'c : Continuous g')
    (hsign : (∀ s ∈ Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Icc a b, lam ≤ |g s|) :
    ∫ s in a..b, |g' s| / g s ^ 2 ≤ 2 / lam := by
  have hg0 : ∀ s ∈ Icc a b, g s ≠ 0 := fun s hs h => by
    have := hgl s hs; rw [h, abs_zero] at this; linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hrecip : ∀ s ∈ uIcc a b, HasDerivAt (fun s => -(g s)⁻¹) (g' s / g s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have := ((hg s).inv (hg0 s hs)).neg
    convert this using 1
    ring
  have hrc : ContinuousOn (fun s => g' s / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg'c.continuousOn.div (hgc.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hFTC : ∫ s in a..b, g' s / g s ^ 2 = -(g b)⁻¹ - -(g a)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hrecip hrc.intervalIntegrable
  have hinv : ∀ s ∈ Icc a b, |(g s)⁻¹| ≤ 1 / lam := by
    intro s hs
    rw [abs_inv, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hlam (hgl s hs)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hinv b ⟨hab, le_rfl⟩)
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hinv a ⟨le_rfl, hab⟩)
  have h2 : 2 / lam = 1 / lam + 1 / lam := by ring
  rcases hsign with hpos | hneg
  · have : ∫ s in a..b, |g' s| / g s ^ 2 = ∫ s in a..b, g' s / g s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hab] at hs
      simp only [abs_of_nonneg (hpos s hs)]
    rw [this, hFTC]
    linarith
  · have : ∫ s in a..b, |g' s| / g s ^ 2 = -∫ s in a..b, g' s / g s ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hab] at hs
      simp only [abs_of_nonpos (hneg s hs), neg_div]
    rw [this, hFTC]
    linarith

theorem vdc_first {A φ g A' g' : ℝ → ℝ} {a b lam MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hlam : 0 < lam)
    (hsign : (∀ s ∈ Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Icc a b, lam ≤ |g s|)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ (4 * MA + VA) / lam := by
  have hg0 : ∀ s ∈ Icc a b, g s ≠ 0 := fun s hs h => by
    have := hgl s hs; rw [h, abs_zero] at this; linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  rw [ibp_osc hab hA hφ hg hA'c hg'c hg0]
  have hnu : ∀ s ∈ Icc a b, ‖((A s / g s : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ MA / lam := by
    intro s hs
    rw [norm_mul, norm_cexp_real_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, Complex.norm_I, mul_one, abs_div]
    rw [div_le_div_iff₀ (abs_pos.mpr (hg0 s hs)) hlam]
    exact mul_le_mul (hMA s hs) (hgl s hs) hlam.le hMA0
  have hpt : ∀ s ∈ Icc a b, ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ |A' s| / lam + MA * (|g' s| / g s ^ 2) := by
    intro s hs
    have hgs := hg0 s hs
    have hga : 0 < |g s| := abs_pos.mpr hgs
    rw [norm_mul, norm_cexp_real_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, Complex.norm_I, mul_one]
    have hsq : 0 < g s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hsq]
    have h1 : |A' s * g s - A s * g' s| ≤ |A' s| * |g s| + |A s| * |g' s| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
    have h2 : |A' s| * |g s| / g s ^ 2 = |A' s| / |g s| := by
      rw [← sq_abs (g s)]; field_simp
    have h3 : |A' s| / |g s| ≤ |A' s| / lam :=
      div_le_div_of_nonneg_left (abs_nonneg _) hlam (hgl s hs)
    have h4 : |A s| * |g' s| / g s ^ 2 ≤ MA * (|g' s| / g s ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hMA s hs) (by positivity)
    calc |A' s * g s - A s * g' s| / g s ^ 2
        ≤ (|A' s| * |g s| + |A s| * |g' s|) / g s ^ 2 := div_le_div_of_nonneg_right h1 hsq.le
      _ = |A' s| * |g s| / g s ^ 2 + |A s| * |g' s| / g s ^ 2 := by rw [add_div]
      _ ≤ _ := by rw [h2]; linarith
  have habsint := int_abs_deriv_div_sq_le hab hlam hg hg'c hsign hgl
  have hi1 : IntervalIntegrable (fun s => |A' s| / lam) volume a b :=
    (hA'c.abs.div_const lam).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s => MA * (|g' s| / g s ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (hg'c.abs.continuousOn.div (hgc.pow 2).continuousOn
      (fun s hs => pow_ne_zero 2 (hg0 s hs)))
  have hnum : Continuous (fun s => A' s * g s - A s * g' s) :=
    (hA'c.mul hgc).sub (hAc.mul hg'c)
  have hden : Continuous (fun s => g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s => (A' s * g s - A s * g' s) / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hint : ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ VA / lam + MA * (2 / lam) := by
    calc _ ≤ ∫ s in a..b, ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I)‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (|A' s| / lam + MA * (|g' s| / g s ^ 2)) := by
          refine intervalIntegral.integral_mono_on hab ?_ (hi1.add hi2) hpt
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.norm ?_
          exact ((continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).mul
            (by fun_prop)
      _ = (∫ s in a..b, |A' s|) / lam + MA * ∫ s in a..b, |g' s| / g s ^ 2 := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div,
            intervalIntegral.integral_const_mul]
      _ ≤ VA / lam + MA * (2 / lam) := by gcongr
  calc _ ≤ ‖((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I)‖ +
        ‖((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I)‖ +
        ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ MA / lam + MA / lam + (VA / lam + MA * (2 / lam)) := by
        gcongr
        · exact hnu b ⟨hab, le_rfl⟩
        · exact hnu a ⟨le_rfl, hab⟩
    _ = (4 * MA + VA) / lam := by ring

lemma exists_cross {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hgc : Continuous g)
    (hmono : MonotoneOn g (Icc a b)) (L : ℝ) :
    ∃ c ∈ Icc a b, (c = a ∨ ∀ s ∈ Icc a c, g s ≤ L) ∧ (c = b ∨ ∀ s ∈ Icc c b, L ≤ g s) := by
  by_cases h1 : L ≤ g a
  · refine ⟨a, ⟨le_rfl, hab⟩, Or.inl rfl, Or.inr fun s hs => h1.trans
      (hmono ⟨le_rfl, hab⟩ hs hs.1)⟩
  by_cases h2 : g b ≤ L
  · refine ⟨b, ⟨hab, le_rfl⟩, Or.inr fun s hs => (hmono hs ⟨hab, le_rfl⟩ hs.2).trans h2,
      Or.inl rfl⟩
  push_neg at h1 h2
  obtain ⟨c, hc, hgc'⟩ := intermediate_value_Icc hab hgc.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨c, hc, Or.inr fun s hs => ?_, Or.inr fun s hs => ?_⟩
  · rw [← hgc']; exact hmono ⟨hs.1, hs.2.trans hc.2⟩ hc hs.2
  · rw [← hgc']; exact hmono hc ⟨hc.1.trans hs.1, hs.2⟩ hs.1

theorem vdc_second {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Icc a b, mu ≤ g' s)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  set ε := Real.sqrt mu with hε
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hmu

  have hdg : ∀ s, HasDerivAt (fun s => g s - mu * s) (g' s - mu) s := by
    intro s
    have h1 : HasDerivAt (fun s => g s - mu * s) (g' s - mu * 1) s :=
      (hg s).sub ((hasDerivAt_id' s).const_mul mu)
    rw [mul_one] at h1
    exact h1
  have hmono2 : MonotoneOn (fun s => g s - mu * s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((hgc.sub (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · intro s _
      exact (hdg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hdg s).deriv]
      have := hg2 s ⟨hs.1.le, hs.2.le⟩
      linarith
  have hmono : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    have := hmono2 hx hy hxy
    simp only at this
    nlinarith
  have hVA0 : 0 ≤ ∫ s in a..b, |A' s| :=
    intervalIntegral.integral_nonneg hab (fun s _ => abs_nonneg _)
  have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∫ s in c..d, |A' s| ≤ VA := by
    intro c d hac hcd hdb
    refine le_trans ?_ hVA
    exact intervalIntegral.integral_mono_interval hac hcd hdb
      (Filter.Eventually.of_forall fun s => abs_nonneg _) (hA'c.abs.intervalIntegrable a b)
  set F : ℝ → ℂ := fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hFi : ∀ c d, IntervalIntegrable F volume c d := fun c d => hFc.intervalIntegrable c d
  have hnF : ∀ s ∈ Icc a b, ‖F s‖ ≤ MA := by
    intro s hs
    simp only [hF, norm_mul, norm_cexp_real_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hMA s hs

  have hpiece : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ s ∈ Icc c d, ε ≤ |g s|) →
      ‖∫ s in c..d, F s‖ ≤ (4 * MA + VA) / ε := by
    intro c d hac hcd hdb hgl
    exact vdc_first hcd hA hφ hg hA'c hg'c hε0
      (Or.inl fun s hs => (hmu.le.trans (hg2 s ⟨hac.trans hs.1, hs.2.trans hdb⟩)))
      hgl (fun s hs => hMA s ⟨hac.trans hs.1, hs.2.trans hdb⟩) (hsub c d hac hcd hdb)
  have hbound0 : 0 ≤ (4 * MA + VA) / ε := by
    have : 0 ≤ VA := hVA0.trans hVA
    positivity

  obtain ⟨c1, hc1, hL1, hR1⟩ := exists_cross hab hgc hmono (-ε)
  obtain ⟨c2, hc2, hL2, hR2⟩ := exists_cross hc1.2 hgc (hmono.mono (Icc_subset_Icc hc1.1 le_rfl)) ε

  have hleft : ‖∫ s in a..c1, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hL1 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece a c1 le_rfl hc1.1 hc1.2 fun s hs => ?_
      have := h s hs
      rw [abs_of_neg (by linarith)]; linarith
  have hright : ‖∫ s in c2..b, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hR2 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece c2 b (hc1.1.trans hc2.1) hc2.2 le_rfl fun s hs => ?_
      have := h s hs
      rw [abs_of_pos (by linarith)]; exact this

  have hlen : c2 - c1 ≤ 2 / ε := by
    rcases eq_or_lt_of_le hc2.1 with heq | hlt
    · rw [← heq, sub_self]; positivity
    · have hg1 : -ε ≤ g c1 := by
        rcases hR1 with h | h
        · exfalso; have := hc2.2; rw [h] at hlt; linarith
        · exact h c1 ⟨le_rfl, hc1.2⟩
      have hg2' : g c2 ≤ ε := by
        rcases hL2 with h | h
        · exfalso; rw [h] at hlt; exact lt_irrefl _ hlt
        · exact h c2 ⟨hc2.1, le_rfl⟩
      have hm := hmono2 ⟨hc1.1, hc1.2⟩ ⟨hc1.1.trans hc2.1, hc2.2⟩ hc2.1
      simp only at hm
      have hmu_eq : mu = ε * ε := by rw [hε, Real.mul_self_sqrt hmu.le]
      rw [le_div_iff₀ hε0]
      nlinarith
  have hmid : ‖∫ s in c1..c2, F s‖ ≤ MA * (2 / ε) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c1) (b := c2) (C := MA)
      (f := F) (fun s hs => by
        rw [uIoc_of_le hc2.1] at hs
        exact hnF s ⟨hc1.1.trans hs.1.le, hs.2.trans hc2.2⟩)
    rw [abs_of_nonneg (by linarith [hc2.1])] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlen hMA0)
  have hsplit : ∫ s in a..b, F s = (∫ s in a..c1, F s) + (∫ s in c1..c2, F s) + ∫ s in c2..b, F s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi a c1) (hFi c1 c2),
      intervalIntegral.integral_add_adjacent_intervals (hFi a c2) (hFi c2 b)]
  calc ‖∫ s in a..b, F s‖ ≤ ‖∫ s in a..c1, F s‖ + ‖∫ s in c1..c2, F s‖ + ‖∫ s in c2..b, F s‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ (4 * MA + VA) / ε + MA * (2 / ε) + (4 * MA + VA) / ε := by gcongr
    _ = (10 * MA + 2 * VA) / ε := by ring

noncomputable def tpow (n : ℕ) (u : ℝ) : ℝ := (max u 0) ^ n

lemma continuous_tpow (n : ℕ) : Continuous (tpow n) :=
  (continuous_id.max continuous_const).pow n

lemma tpow_nonneg (n : ℕ) (u : ℝ) : 0 ≤ tpow n u := pow_nonneg (le_max_right _ _) n

lemma tpow_of_nonpos {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ≤ 0) : tpow n u = 0 := by
  unfold tpow; rw [max_eq_right hu]; exact zero_pow (by omega)

lemma tpow_of_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : tpow n u = u ^ n := by
  unfold tpow; rw [max_eq_left hu]

lemma hasDerivAt_tpow {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    HasDerivAt (tpow n) ((n : ℝ) * tpow (n - 1) u) u := by
  have hR : HasDerivWithinAt (tpow n) ((n : ℝ) * tpow (n - 1) u) (Ici 0) u := by
    by_cases hu : 0 ≤ u
    · have h := (hasDerivAt_pow n u).hasDerivWithinAt (s := Ici (0 : ℝ))
      rw [tpow_of_nonneg _ hu]
      exact h.congr (fun y hy => tpow_of_nonneg n hy) (tpow_of_nonneg n hu)
    · have hc : u ∉ closure (Ici (0 : ℝ)) := by
        rw [closure_Ici]; simpa using lt_of_not_ge hu
      exact HasFDerivWithinAt.of_notMem_closure hc
  have hL : HasDerivWithinAt (tpow n) ((n : ℝ) * tpow (n - 1) u) (Iic 0) u := by
    by_cases hu : u ≤ 0
    · rw [tpow_of_nonpos (by omega) hu, mul_zero]
      exact (hasDerivWithinAt_const u (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun y hy => tpow_of_nonpos (by omega) hy) (tpow_of_nonpos (by omega) hu)
    · have hc : u ∉ closure (Iic (0 : ℝ)) := by
        rw [closure_Iic]; simpa using lt_of_not_ge hu
      exact HasFDerivWithinAt.of_notMem_closure hc
  have h := hL.union hR
  rw [Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

noncomputable def S (k : ℕ) (x : ℝ) : ℝ :=
  if k ≤ 4 then (5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120) *
    ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j) else 0

lemma S_formula {k : ℕ} (hk : k ≤ 4) : S k = fun x => (5 : ℝ) ^ k *
    ((Nat.descFactorial 5 k : ℝ) / 120) *
    ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j) := by
  funext x; simp only [S, if_pos hk]

lemma hasDerivAt_S (k : ℕ) (x : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (S k) (S (k + 1) x) x := by
  have hn : 2 ≤ 5 - k := by omega
  have hlin : ∀ j : ℕ, HasDerivAt (fun x : ℝ => 5 * x - (j : ℝ)) 5 x := fun j => by
    simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).sub_const (j : ℝ)
  have hterm : ∀ j ∈ Finset.range 6, HasDerivAt
      (fun x : ℝ => (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j))
      ((-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) x := by
    intro j _
    have hc := HasDerivAt.comp (h₂ := tpow (5 - k)) (h := fun x : ℝ => 5 * x - (j : ℝ)) x
      (hasDerivAt_tpow hn (5 * x - j)) (hlin j)
    exact hc.const_mul _
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range 6,
        (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j))
      (∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) x :=
    HasDerivAt.sum hterm
  have hfull := hsum.const_mul ((5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120))
  have hval : (5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120) *
      (∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) = S (k + 1) x := by
    simp only [S, if_pos (show k + 1 ≤ 4 by omega)]
    rw [Nat.descFactorial_succ, show 5 - (k + 1) = 5 - k - 1 by omega, Nat.cast_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [S_formula (show k ≤ 4 by omega)]
  exact hfull.congr_deriv hval

lemma continuous_S (k : ℕ) : Continuous (S k) := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    have h : ∀ j ∈ Finset.range 6, Continuous
        (fun x : ℝ => (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j)) :=
      fun j _ => continuous_const.mul
        ((continuous_tpow _).comp ((continuous_const.mul continuous_id).sub continuous_const))
    exact continuous_const.mul (continuous_finsetSum (Finset.range 6) h)
  · have : S k = fun _ => 0 := by funext x; simp only [S, if_neg hk]
    rw [this]; exact continuous_const

lemma S_eq_zero_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) : S k x = 0 := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    simp only
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    rw [tpow_of_nonpos (by omega) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith), mul_zero]
  · simp only [S, if_neg hk]

lemma S_eq_zero_of_neg (k : ℕ) : ∀ x < 0, S k x = 0 := fun x hx => S_eq_zero_of_nonpos k hx.le

lemma S_eq_of_ge_one (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : S k x = if k = 0 then 1 else 0 := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    simp only
    have hnn : ∀ j ∈ Finset.range 6, tpow (5 - k) (5 * x - j) = (5 * x - j) ^ (5 - k) := by
      intro j hj
      have : (j : ℝ) ≤ 5 := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact tpow_of_nonneg _ (by linarith)
    rw [Finset.sum_congr rfl (fun j hj => by rw [hnn j hj])]
    interval_cases k <;>
      simp [Finset.sum_range_succ, Nat.descFactorial, Nat.choose] <;> ring
  · simp only [S, if_neg hk]
    rw [if_neg (by omega)]

lemma S_eq_of_gt_one (k : ℕ) : ∀ x > 1, S k x = if k = 0 then 1 else 0 :=
  fun x hx => S_eq_of_ge_one k hx.le

lemma S_eq_zero_outside {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) : S k x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact S_eq_zero_of_neg k x h
  · rw [S_eq_of_gt_one k x h, if_neg (by omega)]

lemma M5_nonneg (y : ℝ) : 0 ≤ tpow 4 y - 5 * tpow 4 (y - 1) + 10 * tpow 4 (y - 2) -
    10 * tpow 4 (y - 3) + 5 * tpow 4 (y - 4) - tpow 4 (y - 5) := by
  have h4 : (1 : ℕ) ≤ 4 := by norm_num
  rcases le_or_gt y 0 with h0 | h0
  · rw [tpow_of_nonpos h4 h0, tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith)]
    norm_num
  rcases le_or_gt y 1 with h1 | h1
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith)]
    have : 0 ≤ y ^ 4 := by positivity
    linarith
  rcases le_or_gt y 2 with h2 | h2
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set u := y - 1 with hu
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hy' : y = 1 + u := by linarith
    have e : y ^ 4 - 5 * u ^ 4 = 1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 3 - 4 * u ^ 4 := by
      rw [hy']; ring
    have h43 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have : 0 ≤ u ^ 2 := by positivity
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith
  rcases le_or_gt y 3 with h3 | h3
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set u := y - 2 with hu
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hy' : y = 2 + u := by linarith
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * u ^ 4 =
        11 + 12 * u - 6 * u ^ 2 - 12 * u ^ 3 + 6 * u ^ 4 := by rw [hy']; ring
    have h2' : u ^ 2 ≤ u := by nlinarith
    have h3' : u ^ 3 ≤ u := by nlinarith [pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ 3 by norm_num)]
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  rcases le_or_gt y 4 with h4' | h4'
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set v := 4 - y with hv
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have hy' : y = 4 - v := by linarith
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 =
        1 + 4 * v + 6 * v ^ 2 + 4 * v ^ 3 - 4 * v ^ 4 := by rw [hy']; ring
    have h43 : v ^ 4 ≤ v ^ 3 := pow_le_pow_of_le_one hv0 hv1 (by norm_num)
    have : 0 ≤ v ^ 2 := by positivity
    have : 0 ≤ v ^ 3 := by positivity
    nlinarith
  rcases le_or_gt y 5 with h5 | h5
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 4 by linarith), tpow_of_nonpos h4 (by linarith)]
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 + 5 * (y - 4) ^ 4 - 0 =
        (5 - y) ^ 4 := by ring
    rw [e]; positivity
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 4 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 5 by linarith)]
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 + 5 * (y - 4) ^ 4 -
        (y - 5) ^ 4 = 0 := by ring
    rw [e]

lemma S1_nonneg (x : ℝ) : 0 ≤ S 1 x := by
  have e : S 1 x = 25 / 120 * (tpow 4 (5 * x) - 5 * tpow 4 (5 * x - 1) +
      10 * tpow 4 (5 * x - 2) - 10 * tpow 4 (5 * x - 3) + 5 * tpow 4 (5 * x - 4) -
      tpow 4 (5 * x - 5)) := by
    simp only [S, if_pos (show 1 ≤ 4 by norm_num), Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.descFactorial, Nat.choose]
    ring
  rw [e]
  exact mul_nonneg (by norm_num) (M5_nonneg (5 * x))

lemma S0_monotone : Monotone (S 0) := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_S 0 x).differentiableAt)
  intro x
  rw [(hasDerivAt_S 0 x).deriv]
  exact S1_nonneg x

lemma S_bound : ∀ k ≤ 3, ∀ x, |S k x| ≤ 50000 := by
  intro k hk x
  rcases le_or_gt x 0 with h0 | h0
  · rw [S_eq_zero_of_nonpos k h0, abs_zero]; norm_num
  rcases le_or_gt 1 x with h1 | h1
  · rw [S_eq_of_ge_one k h1]; split_ifs <;> norm_num
  have hb : ∀ j : ℕ, tpow (5 - k) (5 * x - j) ≤ 5 ^ (5 - k) := by
    intro j
    unfold tpow
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le _ (by norm_num)
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rw [S_formula (by omega)]
  simp only
  rw [abs_mul]
  have hsum : |∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j)| ≤
      ∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℝ) * 5 ^ (5 - k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (tpow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)
  have hc0 : 0 ≤ |(5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120)| := abs_nonneg _
  calc _ ≤ |(5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120)| *
        ∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℝ) * 5 ^ (5 - k) := mul_le_mul_of_nonneg_left hsum hc0
    _ ≤ 50000 := by
      interval_cases k <;> simp [Finset.sum_range_succ, Nat.descFactorial, Nat.choose] <;> norm_num

lemma exists_S_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 3, ∀ x, |S k x| ≤ C :=
  ⟨50000, by norm_num, S_bound⟩

noncomputable def wt (N H t : ℝ) : ℝ := S 0 (2 * t - 3) * S 0 ((N - t) / H)

noncomputable def W1 (N H t : ℝ) : ℝ :=
  2 * S 1 (2 * t - 3) * S 0 ((N - t) / H) - (1 / H) * (S 0 (2 * t - 3) * S 1 ((N - t) / H))
noncomputable def W2 (N H t : ℝ) : ℝ :=
  4 * S 2 (2 * t - 3) * S 0 ((N - t) / H) - (4 / H) * (S 1 (2 * t - 3) * S 1 ((N - t) / H)) +
    (1 / H ^ 2) * (S 0 (2 * t - 3) * S 2 ((N - t) / H))
noncomputable def W3 (N H t : ℝ) : ℝ :=
  8 * S 3 (2 * t - 3) * S 0 ((N - t) / H) - (12 / H) * (S 2 (2 * t - 3) * S 1 ((N - t) / H)) +
    (6 / H ^ 2) * (S 1 (2 * t - 3) * S 2 ((N - t) / H)) -
    (1 / H ^ 3) * (S 0 (2 * t - 3) * S 3 ((N - t) / H))

lemma hasDerivAt_Su (k : ℕ) (t : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (fun t => S k (2 * t - 3)) (S (k + 1) (2 * t - 3) * 2) t := by
  have hu : HasDerivAt (fun t : ℝ => 2 * t - 3) 2 t :=
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 3).congr_deriv (mul_one 2)
  have h := HasDerivAt.comp (h₂ := S k) (h := fun t : ℝ => 2 * t - 3) t
    (hasDerivAt_S k (2 * t - 3) hk) hu
  exact h

lemma hasDerivAt_Sv (k : ℕ) (N H t : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (fun t => S k ((N - t) / H)) (S (k + 1) ((N - t) / H) * (-(1 / H))) t := by
  have hv : HasDerivAt (fun t : ℝ => (N - t) / H) (-(1 / H)) t :=
    (((hasDerivAt_id' t).const_sub N).div_const H).congr_deriv (by ring)
  have h := HasDerivAt.comp (h₂ := S k) (h := fun t : ℝ => (N - t) / H) t
    (hasDerivAt_S k ((N - t) / H) hk) hv
  exact h

lemma hasDerivAt_wt (N H t : ℝ) : HasDerivAt (wt N H) (W1 N H t) t := by
  have h := (hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 0 N H t)
  convert h using 1
  · funext x; simp only [wt, Pi.mul_apply]
  · simp only [W1, Nat.reduceAdd]; ring

lemma hasDerivAt_W1 (N H t : ℝ) : HasDerivAt (W1 N H) (W2 N H t) t := by
  have h1 := ((hasDerivAt_Su 1 t).mul (hasDerivAt_Sv 0 N H t)).const_mul 2
  have h2 := ((hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 1 N H t)).const_mul (1 / H)
  have h := h1.sub h2
  convert h using 1
  · funext t; simp only [W1, Pi.mul_apply, Pi.sub_apply]; ring
  · simp only [W2, Nat.reduceAdd]; ring

lemma hasDerivAt_W2 (N H t : ℝ) : HasDerivAt (W2 N H) (W3 N H t) t := by
  have h1 := ((hasDerivAt_Su 2 t).mul (hasDerivAt_Sv 0 N H t)).const_mul 4
  have h2 := ((hasDerivAt_Su 1 t).mul (hasDerivAt_Sv 1 N H t)).const_mul (4 / H)
  have h3 := ((hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 2 N H t)).const_mul (1 / H ^ 2)
  have h := (h1.sub h2).add h3
  convert h using 1
  · funext t; simp only [W2, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; ring
  · simp only [W3, Nat.reduceAdd]; ring

lemma S0_nonneg (x : ℝ) : 0 ≤ S 0 x := by
  have h := S0_monotone (min_le_left x 0)
  rwa [S_eq_zero_of_nonpos 0 (min_le_right x 0)] at h
lemma S0_le_one (x : ℝ) : S 0 x ≤ 1 := by
  have h := S0_monotone (le_max_left x 1)
  rwa [S_eq_of_ge_one 0 (le_max_right x 1), if_pos rfl] at h

lemma S_eq_zero_of_nonpos' (k : ℕ) {x : ℝ} (hx : x < 0) : S k x = 0 := S_eq_zero_of_neg k x hx

lemma wt_nonneg (N H t : ℝ) : 0 ≤ wt N H t := mul_nonneg (S0_nonneg _) (S0_nonneg _)
lemma wt_le_one (N H t : ℝ) : wt N H t ≤ 1 :=
  mul_le_one₀ (S0_le_one _) (S0_nonneg _) (S0_le_one _)

lemma wt_eq_zero_of_le {N H t : ℝ} (ht : t ≤ 3 / 2) : wt N H t = 0 := by
  simp only [wt]
  rw [S_eq_zero_of_nonpos 0 (by linarith), zero_mul]

lemma wt_eq_zero_of_ge {N H t : ℝ} (hH : 0 < H) (ht : N ≤ t) : wt N H t = 0 := by
  simp only [wt]
  rw [S_eq_zero_of_nonpos 0 (div_nonpos_of_nonpos_of_nonneg (by linarith) hH.le), mul_zero]

lemma wt_eq_one {N H t : ℝ} (hH : 0 < H) (h2 : 2 ≤ t) (hNH : t ≤ N - H) : wt N H t = 1 := by
  simp only [wt]
  rw [S_eq_of_ge_one 0 (by linarith), S_eq_of_ge_one 0 (by rw [le_div_iff₀ hH]; linarith),
    if_pos rfl, mul_one]

lemma W_eq_zero_outside {N H t : ℝ} (hH : 0 < H) (ht : t < 3 / 2 ∨ N < t) :
    W1 N H t = 0 ∧ W2 N H t = 0 ∧ W3 N H t = 0 := by
  rcases ht with ht | ht
  · have hu : 2 * t - 3 < 0 := by linarith
    simp only [W1, W2, W3, S_eq_zero_of_neg _ _ hu]
    norm_num
  · have hv : (N - t) / H < 0 := div_neg_of_neg_of_pos (by linarith) hH
    simp only [W1, W2, W3, S_eq_zero_of_neg _ _ hv]
    norm_num

lemma W_bounds {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H : ℝ} (hH : 1 ≤ H)
    (t : ℝ) : |W1 N H t| ≤ 3 * C ^ 2 ∧ |W2 N H t| ≤ 9 * C ^ 2 ∧ |W3 N H t| ≤ 27 * C ^ 2 := by
  have hH0 : 0 < H := by linarith
  have b : ∀ k ≤ 3, ∀ j ≤ 3, ∀ x y, |S k x * S j y| ≤ C ^ 2 := by
    intro k hk j hj x y
    rw [abs_mul, sq]
    exact mul_le_mul (hC k hk x) (hC j hj y) (abs_nonneg _) (by linarith)
  have i1 : |1 / H| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one hH0).mpr hH
  have i2 : |1 / H ^ 2| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have i3 : |1 / H ^ 3| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  set u := 2 * t - 3
  set v := (N - t) / H
  have c1 : ∀ (c : ℝ) (k j : ℕ), k ≤ 3 → j ≤ 3 → |c * (S k u * S j v)| ≤ |c| * C ^ 2 := by
    intro c k j hk hj
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b k hk j hj u v) (abs_nonneg c)
  have h1H : |1 / H| ≤ 1 := i1
  have hH4 : |4 / H| ≤ 4 := by
    rw [show (4 : ℝ) / H = 4 * (1 / H) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H)]
  have hH12 : |12 / H| ≤ 12 := by
    rw [show (12 : ℝ) / H = 12 * (1 / H) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H)]
  have hH6 : |6 / H ^ 2| ≤ 6 := by
    rw [show (6 : ℝ) / H ^ 2 = 6 * (1 / H ^ 2) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H ^ 2)]
  have k2 : |(2 : ℝ)| = 2 := abs_two
  have k4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  have k8 : |(8 : ℝ)| = 8 := abs_of_pos (by norm_num)
  have hCs : 0 ≤ C ^ 2 := sq_nonneg C
  refine ⟨?_, ?_, ?_⟩
  · have e1 := c1 2 1 0 (by norm_num) (by norm_num)
    have e2 := c1 (1 / H) 0 1 (by norm_num) (by norm_num)
    have hW : W1 N H t = 2 * (S 1 u * S 0 v) - 1 / H * (S 0 u * S 1 v) := by simp only [W1, u, v]; ring
    rw [hW]
    refine (abs_sub _ _).trans ?_
    nlinarith
  · have e1 := c1 4 2 0 (by norm_num) (by norm_num)
    have e2 := c1 (4 / H) 1 1 (by norm_num) (by norm_num)
    have e3 := c1 (1 / H ^ 2) 0 2 (by norm_num) (by norm_num)
    have hW : W2 N H t = 4 * (S 2 u * S 0 v) - 4 / H * (S 1 u * S 1 v) +
        1 / H ^ 2 * (S 0 u * S 2 v) := by simp only [W2, u, v]; ring
    rw [hW]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (4 * (S 2 u * S 0 v)) (4 / H * (S 1 u * S 1 v))
    nlinarith
  · have e1 := c1 8 3 0 (by norm_num) (by norm_num)
    have e2 := c1 (12 / H) 2 1 (by norm_num) (by norm_num)
    have e3 := c1 (6 / H ^ 2) 1 2 (by norm_num) (by norm_num)
    have e4 := c1 (1 / H ^ 3) 0 3 (by norm_num) (by norm_num)
    have hW : W3 N H t = 8 * (S 3 u * S 0 v) - 12 / H * (S 2 u * S 1 v) +
        6 / H ^ 2 * (S 1 u * S 2 v) - 1 / H ^ 3 * (S 0 u * S 3 v) := by
      simp only [W3, u, v]; ring
    rw [hW]
    refine (abs_sub _ _).trans ?_
    have h1 := abs_add_le (8 * (S 3 u * S 0 v) - 12 / H * (S 2 u * S 1 v))
      (6 / H ^ 2 * (S 1 u * S 2 v))
    have h2 := abs_sub (8 * (S 3 u * S 0 v)) (12 / H * (S 2 u * S 1 v))
    nlinarith

lemma continuous_W1 (N H : ℝ) : Continuous (W1 N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W1 N H t).continuousAt

lemma continuous_wt (N H : ℝ) : Continuous (wt N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_wt N H t).continuousAt

lemma integral_abs_W1_le {N H c d : ℝ} (hH : 0 < H) (hcd : c ≤ d) :
    ∫ t in c..d, |W1 N H t| ≤ 2 := by
  have hpt : ∀ t, |W1 N H t| ≤ S 1 (2 * t - 3) * 2 + S 1 ((N - t) / H) * (1 / H) := by
    intro t
    simp only [W1]
    have h1 := S1_nonneg (2 * t - 3)
    have h2 := S1_nonneg ((N - t) / H)
    have h3 := S0_nonneg (2 * t - 3)
    have h4 := S0_le_one (2 * t - 3)
    have h5 := S0_nonneg ((N - t) / H)
    have h6 := S0_le_one ((N - t) / H)
    have hH' : 0 < 1 / H := by positivity
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h1 h5, mul_nonneg h3 h2, mul_le_mul_of_nonneg_left h6 h1,
      mul_le_mul_of_nonneg_right h4 h2, mul_nonneg hH'.le (mul_nonneg h3 h2)]
  have hc1 : Continuous fun t => S 1 (2 * t - 3) * 2 :=
    ((continuous_S 1).comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 3)).mul continuous_const
  have hc2 : Continuous fun t => S 1 ((N - t) / H) * (1 / H) :=
    ((continuous_S 1).comp (by fun_prop : Continuous fun t : ℝ => (N - t) / H)).mul continuous_const
  have hF1 : ∫ t in c..d, S 1 (2 * t - 3) * 2 = S 0 (2 * d - 3) - S 0 (2 * c - 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Su 0 t)
      (hc1.intervalIntegrable c d)
  have hF2 : ∫ t in c..d, S 1 ((N - t) / H) * (1 / H) = S 0 ((N - c) / H) - S 0 ((N - d) / H) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -S 0 ((N - t) / H)) (f' := fun t => S 1 ((N - t) / H) * (1 / H))
      (fun t _ => by
        have h := (hasDerivAt_Sv 0 N H t).neg
        convert h using 1; ring) (hc2.intervalIntegrable c d)
    rw [this]; ring
  calc ∫ t in c..d, |W1 N H t| ≤ ∫ t in c..d, (S 1 (2 * t - 3) * 2 + S 1 ((N - t) / H) * (1 / H)) :=
        intervalIntegral.integral_mono_on hcd ((continuous_W1 N H).abs.intervalIntegrable c d)
          ((hc1.add hc2).intervalIntegrable c d) (fun t _ => hpt t)
    _ = (S 0 (2 * d - 3) - S 0 (2 * c - 3)) + (S 0 ((N - c) / H) - S 0 ((N - d) / H)) := by
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable c d) (hc2.intervalIntegrable c d),
          hF1, hF2]
    _ ≤ 2 := by
        have := S0_le_one (2 * d - 3); have := S0_nonneg (2 * c - 3)
        have := S0_le_one ((N - c) / H); have := S0_nonneg ((N - d) / H)
        linarith

noncomputable def Amp (N H s : ℝ) : ℝ := wt N H (Real.exp s) * Real.exp (s / 2)
noncomputable def Amp' (N H s : ℝ) : ℝ :=
  W1 N H (Real.exp s) * Real.exp s * Real.exp (s / 2) + wt N H (Real.exp s) * (Real.exp (s / 2) / 2)

lemma hasDerivAt_Amp (N H s : ℝ) : HasDerivAt (Amp N H) (Amp' N H s) s := by
  have h1 : HasDerivAt (fun s => wt N H (Real.exp s)) (W1 N H (Real.exp s) * Real.exp s) s := by
    have h := HasDerivAt.comp (h₂ := wt N H) (h := Real.exp) s (hasDerivAt_wt N H (Real.exp s))
      (Real.hasDerivAt_exp s)
    exact h
  have h2 : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) / 2) s := by
    have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
      (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
    have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
    exact h'.congr_deriv (by ring)
  exact h1.mul h2

lemma continuous_Amp' (N H : ℝ) : Continuous (Amp' N H) := by
  have h1 : Continuous fun s => W1 N H (Real.exp s) := (continuous_W1 N H).comp Real.continuous_exp
  have h2 : Continuous fun s => wt N H (Real.exp s) := (continuous_wt N H).comp Real.continuous_exp
  have h3 : Continuous fun s : ℝ => Real.exp (s / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  exact ((h1.mul Real.continuous_exp).mul h3).add (h2.mul (h3.div_const 2))

lemma abs_Amp_le (N H s : ℝ) : |Amp N H s| ≤ Real.exp (s / 2) := by
  simp only [Amp]
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (wt_le_one _ _ _)

lemma integral_abs_Amp'_le {N H u v : ℝ} (hH : 0 < H) (huv : u ≤ v) :
    ∫ s in u..v, |Amp' N H s| ≤ 3 * Real.exp (v / 2) := by
  have hev : ∀ s ∈ Icc u v, Real.exp (s / 2) ≤ Real.exp (v / 2) := fun s hs =>
    Real.exp_le_exp.mpr (by linarith [hs.2])
  have hc1 : Continuous fun s => |W1 N H (Real.exp s)| * Real.exp s :=
    ((continuous_W1 N H).comp Real.continuous_exp).abs.mul Real.continuous_exp
  have hc2 : Continuous fun s : ℝ => Real.exp (s / 2) / 2 :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).div_const 2
  have hpt : ∀ s ∈ Icc u v, |Amp' N H s| ≤
      Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s) + Real.exp (s / 2) / 2 := by
    intro s hs
    simp only [Amp']
    refine (abs_add_le _ _).trans ?_
    have hw := wt_nonneg N H (Real.exp s)
    have hw1 := wt_le_one N H (Real.exp s)
    have he := Real.exp_pos s
    have he2 := Real.exp_pos (s / 2)
    gcongr
    · rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos he2]
      have := hev s hs
      nlinarith [abs_nonneg (W1 N H (Real.exp s)), mul_nonneg (abs_nonneg (W1 N H (Real.exp s))) he.le]
    · rw [abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hw1
  have hcov : ∫ s in u..v, |W1 N H (Real.exp s)| * Real.exp s =
      ∫ t in Real.exp u..Real.exp v, |W1 N H t| := by
    have := intervalIntegral.integral_comp_mul_deriv (a := u) (b := v) (f := Real.exp)
      (f' := Real.exp) (g := fun t => |W1 N H t|) (fun s _ => Real.hasDerivAt_exp s)
      Real.continuous_exp.continuousOn (continuous_W1 N H).abs
    simpa only [Function.comp] using this
  have htv := integral_abs_W1_le (N := N) hH (Real.exp_le_exp.mpr huv)
  have hexp : ∫ s in u..v, Real.exp (s / 2) / 2 = Real.exp (v / 2) - Real.exp (u / 2) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (f := fun s => Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2) / 2)
      (fun s _ => by
        have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
          (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
        have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
        exact h'.congr_deriv (by ring)) (hc2.intervalIntegrable u v)
    exact this
  calc ∫ s in u..v, |Amp' N H s|
      ≤ ∫ s in u..v, (Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s) + Real.exp (s / 2) / 2) :=
        intervalIntegral.integral_mono_on huv ((continuous_Amp' N H).abs.intervalIntegrable u v)
          ((continuous_const.mul hc1).add hc2 |>.intervalIntegrable u v) hpt
    _ = Real.exp (v / 2) * (∫ t in Real.exp u..Real.exp v, |W1 N H t|) +
          (Real.exp (v / 2) - Real.exp (u / 2)) := by
        have hi1 : IntervalIntegrable
            (fun s => Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s)) MeasureTheory.volume u v :=
          (continuous_const.mul hc1).intervalIntegrable u v
        rw [intervalIntegral.integral_add hi1 (hc2.intervalIntegrable u v),
          intervalIntegral.integral_const_mul, hcov, hexp]
    _ ≤ Real.exp (v / 2) * 2 + Real.exp (v / 2) := by
        have := Real.exp_pos (u / 2)
        gcongr
        linarith
    _ = 3 * Real.exp (v / 2) := by ring

theorem vdc_second_neg {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Icc a b, g' s ≤ -mu)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have h := vdc_second (φ := fun s => -φ s) (g := fun s => -g s) (g' := fun s => -g' s) hab hA
    (fun s => (hφ s).neg) (fun s => (hg s).neg) hA'c hg'c.neg hmu
    (fun s hs => by have := hg2 s hs; linarith) hMA hVA
  have heq : ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      (starRingEnd ℂ) (∫ s in a..b, (A s : ℂ) * Complex.exp (((-φ s : ℝ) : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
    congr 1
    funext s
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  rw [heq, Complex.norm_conj]
  exact h

noncomputable def Iosc (N H γ c : ℝ) : ℂ :=
  ∫ s in Real.log (3 / 2)..Real.log N, (Amp N H s : ℂ) *
    Complex.exp (((γ * s + c * Real.exp s : ℝ) : ℂ) * Complex.I)

lemma hasDerivAt_phase (γ c s : ℝ) :
    HasDerivAt (fun s => γ * s + c * Real.exp s) (γ + c * Real.exp s) s := by
  have h := ((hasDerivAt_id' s).const_mul γ).add ((Real.hasDerivAt_exp s).const_mul c)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_phase' (γ c s : ℝ) :
    HasDerivAt (fun s => γ + c * Real.exp s) (c * Real.exp s) s := by
  have h := ((Real.hasDerivAt_exp s).const_mul c).const_add γ
  exact h

theorem Iosc_bound {N H γ c : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (hγ : γ ≠ 0) :
    ‖Iosc N H γ c‖ ≤ 21 * Real.sqrt N / |γ| +
      (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  set a0 := Real.log (3 / 2) with ha0
  set b0 := Real.log N with hb0
  have hab : a0 ≤ b0 := Real.log_le_log (by norm_num) (by linarith)
  have hγ0 : 0 < |γ| := abs_pos.mpr hγ
  have hsqN : Real.exp (b0 / 2) = Real.sqrt N := by
    rw [hb0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; ring_nf
  have hMAg : ∀ s ∈ Icc a0 b0, |Amp N H s| ≤ Real.sqrt N := fun s hs =>
    (abs_Amp_le N H s).trans (hsqN ▸ Real.exp_le_exp.mpr (by linarith [hs.2]))
  have hVAg : ∫ s in a0..b0, |Amp' N H s| ≤ 3 * Real.sqrt N := hsqN ▸ integral_abs_Amp'_le hH0 hab
  have hsub : ∀ x y, a0 ≤ x → x ≤ y → y ≤ b0 →
      (∀ s ∈ Icc x y, |Amp N H s| ≤ Real.exp (y / 2)) ∧
      ∫ s in x..y, |Amp' N H s| ≤ 3 * Real.exp (y / 2) := fun x y _ hxy _ =>
    ⟨fun s hs => (abs_Amp_le N H s).trans (Real.exp_le_exp.mpr (by linarith [hs.2])),
      integral_abs_Amp'_le hH0 hxy⟩
  have hglob : ∀ x y, a0 ≤ x → x ≤ y → y ≤ b0 →
      (∀ s ∈ Icc x y, |Amp N H s| ≤ Real.sqrt N) ∧ ∫ s in x..y, |Amp' N H s| ≤ 3 * Real.sqrt N := by
    intro x y hx hxy hy
    refine ⟨fun s hs => hMAg s ⟨hx.trans hs.1, hs.2.trans hy⟩, ?_⟩
    refine le_trans ?_ hVAg
    exact intervalIntegral.integral_mono_interval hx hxy hy
      (Filter.Eventually.of_forall fun s => abs_nonneg _)
      ((continuous_Amp' N H).abs.intervalIntegrable a0 b0)
  have hcg' : Continuous fun s => c * Real.exp s := continuous_const.mul Real.continuous_exp

  set F : ℝ → ℂ := fun s => (Amp N H s : ℂ) *
    Complex.exp (((γ * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) with hF
  have hFc : Continuous F := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => γ * s + c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))

  have hfirst : ∀ x y lam, a0 ≤ x → x ≤ y → y ≤ b0 → 0 < lam →
      (∀ s ∈ Icc x y, lam ≤ |γ + c * Real.exp s|) →
      ‖∫ s in x..y, F s‖ ≤ (4 * Real.sqrt N + 3 * Real.sqrt N) / lam := by
    intro x y lam hx hxy hy hlam hgl
    obtain ⟨h1, h2⟩ := hglob x y hx hxy hy
    have hsign : (∀ s ∈ Icc x y, 0 ≤ c * Real.exp s) ∨ (∀ s ∈ Icc x y, c * Real.exp s ≤ 0) := by
      rcases le_total 0 c with hc | hc
      · exact Or.inl fun s _ => mul_nonneg hc (Real.exp_pos s).le
      · exact Or.inr fun s _ => mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos s).le
    exact vdc_first hxy (hasDerivAt_Amp N H) (hasDerivAt_phase γ c) (hasDerivAt_phase' γ c)
      (continuous_Amp' N H) hcg' hlam hsign hgl h1 h2
  have hFi : ∀ x y, IntervalIntegrable F volume x y := fun x y => hFc.intervalIntegrable x y
  change ‖∫ s in a0..b0, F s‖ ≤ _
  have hpos_if : 0 ≤ (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
    split_ifs <;> positivity
  by_cases hsame : 0 ≤ γ * c
  ·
    have hgl : ∀ s ∈ Icc a0 b0, |γ| ≤ |γ + c * Real.exp s| := by
      intro s _
      have he := Real.exp_pos s
      rcases le_total 0 γ with hγ1 | hγ1
      · have hc : 0 ≤ c := by
          rcases eq_or_lt_of_le hγ1 with h | h
          · exact absurd h.symm hγ
          · exact nonneg_of_mul_nonneg_right (by linarith [hsame]) h
        rw [abs_of_nonneg hγ1, abs_of_nonneg (by positivity)]; nlinarith
      · have hc : c ≤ 0 := by
          rcases eq_or_lt_of_le hγ1 with h | h
          · exact absurd h hγ
          · nlinarith
        rw [abs_of_nonpos hγ1, abs_of_nonpos (by nlinarith)]; nlinarith
    have := hfirst a0 b0 |γ| le_rfl hab le_rfl hγ0 hgl
    calc _ ≤ (4 * Real.sqrt N + 3 * Real.sqrt N) / |γ| := this
      _ ≤ 21 * Real.sqrt N / |γ| := by
          gcongr; nlinarith [Real.sqrt_nonneg N]
      _ ≤ _ := le_add_of_nonneg_right hpos_if
  ·
    push_neg at hsame
    have hc0 : c ≠ 0 := by rintro rfl; simp at hsame
    have hc : 0 < |c| := abs_pos.mpr hc0
    set s0 := Real.log (|γ| / |c|) with hs0
    have hes0 : Real.exp s0 = |γ| / |c| := Real.exp_log (by positivity)
    set u1 := s0 - Real.log 2 with hu1
    set u2 := s0 + Real.log 2 with hu2
    have heu1 : Real.exp u1 = |γ| / |c| / 2 := by
      rw [hu1, Real.exp_sub, hes0, Real.exp_log (by norm_num)]
    have heu2 : Real.exp u2 = 2 * (|γ| / |c|) := by
      rw [hu2, Real.exp_add, hes0, Real.exp_log (by norm_num)]; ring
    have hopp : ∀ s, |γ + c * Real.exp s| ≥ |(|γ| - |c| * Real.exp s)| := by
      intro s
      have he := Real.exp_pos s
      rcases lt_or_gt_of_ne hγ with hγn | hγp
      · have hcp : 0 < c := by nlinarith
        rw [abs_of_neg hγn, abs_of_pos hcp]
        have : γ + c * Real.exp s = -(-γ - c * Real.exp s) := by ring
        rw [this, abs_neg]
      · have hcn : c < 0 := by nlinarith
        rw [abs_of_pos hγp, abs_of_neg hcn]
        have : γ + c * Real.exp s = γ - -c * Real.exp s := by ring
        rw [this]
    set p := max a0 (min u1 b0) with hp
    set r := max p (min u2 b0) with hr
    have hap : a0 ≤ p := le_max_left _ _
    have hpb : p ≤ b0 := max_le hab (min_le_right _ _)
    have hpr : p ≤ r := le_max_left _ _
    have hrb : r ≤ b0 := max_le hpb (min_le_right _ _)
    have hsplit : ∫ s in a0..b0, F s = (∫ s in a0..p, F s) + (∫ s in p..r, F s) + ∫ s in r..b0, F s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hFi a0 p) (hFi p r),
        intervalIntegral.integral_add_adjacent_intervals (hFi a0 r) (hFi r b0)]

    have hleft : ‖∫ s in a0..p, F s‖ ≤ 14 * Real.sqrt N / |γ| := by
      by_cases hpe : p = a0
      · rw [hpe, intervalIntegral.integral_same, norm_zero]; positivity
      · have hp1 : p ≤ u1 := by
          rcases le_total (min u1 b0) a0 with h | h
          · exfalso; exact hpe (max_eq_left h)
          · rw [hp, max_eq_right h]; exact min_le_left _ _
        have hgl : ∀ s ∈ Icc a0 p, |γ| / 2 ≤ |γ + c * Real.exp s| := by
          intro s hs
          have he : Real.exp s ≤ Real.exp u1 := Real.exp_le_exp.mpr (hs.2.trans hp1)
          have h1 : |c| * Real.exp s ≤ |γ| / 2 := by
            calc |c| * Real.exp s ≤ |c| * Real.exp u1 := mul_le_mul_of_nonneg_left he hc.le
              _ = |γ| / 2 := by rw [heu1]; field_simp
          refine le_trans ?_ (hopp s)
          rw [abs_of_nonneg (show (0 : ℝ) ≤ |γ| - |c| * Real.exp s by linarith)]; linarith
        have := hfirst a0 p (|γ| / 2) le_rfl hap hpb (by positivity) hgl
        calc _ ≤ _ := this
          _ = 14 * Real.sqrt N / |γ| := by field_simp; ring

    have hright : ‖∫ s in r..b0, F s‖ ≤ 7 * Real.sqrt N / |γ| := by
      by_cases hre : r = b0
      · rw [hre, intervalIntegral.integral_same, norm_zero]; positivity
      · have hr1 : u2 ≤ r := by
          have hlt : r < b0 := lt_of_le_of_ne hrb hre
          have : min u2 b0 ≤ r := le_max_right _ _
          rcases le_total u2 b0 with h | h
          · rwa [min_eq_left h] at this
          · rw [min_eq_right h] at this; linarith
        have hgl : ∀ s ∈ Icc r b0, |γ| ≤ |γ + c * Real.exp s| := by
          intro s hs
          have he : Real.exp u2 ≤ Real.exp s := Real.exp_le_exp.mpr (hr1.trans hs.1)
          have h1 : 2 * |γ| ≤ |c| * Real.exp s := by
            calc 2 * |γ| = |c| * Real.exp u2 := by rw [heu2]; field_simp
              _ ≤ |c| * Real.exp s := mul_le_mul_of_nonneg_left he hc.le
          refine le_trans ?_ (hopp s)
          rw [abs_of_nonpos (show |γ| - |c| * Real.exp s ≤ 0 by linarith)]; linarith
        have := hfirst r b0 |γ| (hap.trans hpr) hrb le_rfl hγ0 hgl
        calc _ ≤ _ := this
          _ = 7 * Real.sqrt N / |γ| := by ring

    have hmid : ‖∫ s in p..r, F s‖ ≤ (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
      by_cases hpre : p = r
      · rw [hpre, intervalIntegral.integral_same, norm_zero]; exact hpos_if
      · have hlt : p < r := lt_of_le_of_ne hpr hpre
        have hr2 : r ≤ u2 := by
          have hrr : r = min u2 b0 := by
            rcases le_total p (min u2 b0) with h | h
            · rw [hr, max_eq_right h]
            · exfalso; rw [hr, max_eq_left h] at hlt; exact lt_irrefl _ hlt
          rw [hrr]; exact min_le_left _ _
        have hp1 : u1 ≤ p := by
          rcases le_total u1 b0 with h | h
          · exact (min_eq_left h ▸ le_max_right a0 (min u1 b0) : u1 ≤ p)
          · exfalso
            have : b0 ≤ p := by rw [hp, min_eq_right h]; exact le_max_right _ _
            linarith
        have hcond : |γ| < 2 * |c| * N := by
          have h1 : Real.exp u1 < Real.exp b0 := Real.exp_lt_exp.mpr (by linarith)
          rw [heu1, hb0, Real.exp_log hN0] at h1
          rw [div_div, div_lt_iff₀ (by positivity)] at h1
          linarith
        rw [if_pos hcond]
        obtain ⟨h1, h2⟩ := hsub p r hap hpr hrb
        have hEr : Real.exp (r / 2) ≤ Real.sqrt (2 * (|γ| / |c|)) := by
          rw [Real.exp_half, ← heu2]
          exact Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hr2)
        have hmu : 0 < |γ| / 2 := by positivity
        have hbound : ‖∫ s in p..r, F s‖ ≤
            (10 * Real.exp (r / 2) + 2 * (3 * Real.exp (r / 2))) / Real.sqrt (|γ| / 2) := by
          rcases lt_or_gt_of_ne hc0 with hcn | hcp
          · refine vdc_second_neg hpr (hasDerivAt_Amp N H) (hasDerivAt_phase γ c)
              (hasDerivAt_phase' γ c) (continuous_Amp' N H) hcg' hmu (fun s hs => ?_) h1 h2
            have he : Real.exp u1 ≤ Real.exp s := Real.exp_le_exp.mpr (hp1.trans hs.1)
            have : |γ| / 2 ≤ |c| * Real.exp s := by
              calc |γ| / 2 = |c| * Real.exp u1 := by rw [heu1]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le
            rw [abs_of_neg hcn] at this; linarith
          · refine vdc_second hpr (hasDerivAt_Amp N H) (hasDerivAt_phase γ c)
              (hasDerivAt_phase' γ c) (continuous_Amp' N H) hcg' hmu (fun s hs => ?_) h1 h2
            have he : Real.exp u1 ≤ Real.exp s := Real.exp_le_exp.mpr (hp1.trans hs.1)
            have : |γ| / 2 ≤ |c| * Real.exp s := by
              calc |γ| / 2 = |c| * Real.exp u1 := by rw [heu1]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le
            rw [abs_of_pos hcp] at this; exact this
        refine hbound.trans ?_
        have hsq1 : Real.sqrt (2 * (|γ| / |c|)) / Real.sqrt (|γ| / 2) = 2 / Real.sqrt |c| := by
          rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ |γ| / 2)]
          rw [show 2 * (|γ| / |c|) / (|γ| / 2) = 4 / |c| by field_simp; ring]
          rw [Real.sqrt_div' _ hc.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (10 * Real.exp (r / 2) + 2 * (3 * Real.exp (r / 2))) / Real.sqrt (|γ| / 2)
            = 16 * (Real.exp (r / 2) / Real.sqrt (|γ| / 2)) := by ring
          _ ≤ 16 * (Real.sqrt (2 * (|γ| / |c|)) / Real.sqrt (|γ| / 2)) := by
              gcongr
          _ = 32 / Real.sqrt |c| := by rw [hsq1]; ring
    calc ‖∫ s in a0..b0, F s‖ ≤ ‖∫ s in a0..p, F s‖ + ‖∫ s in p..r, F s‖ + ‖∫ s in r..b0, F s‖ := by
          rw [hsplit]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 14 * Real.sqrt N / |γ| + (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) +
            7 * Real.sqrt N / |γ| := by gcongr
      _ = 21 * Real.sqrt N / |γ| + (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by ring

noncomputable def hth (N H c θ : ℝ) (s : ℝ) : ℝ :=
  wt N H (Real.exp s) * Real.cos (c * Real.exp s - θ)

lemma hth_eq_zero {N H c θ s : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hs : s ∉ Ioc (Real.log (3 / 2)) (Real.log N)) : hth N H c θ s = 0 := by
  unfold hth
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
  rcases hs with h | h
  · rw [wt_eq_zero_of_le (by
      have := Real.exp_le_exp.mpr h; rwa [Real.exp_log (by norm_num)] at this), zero_mul]
  · rw [wt_eq_zero_of_ge hH (by
      have := Real.exp_lt_exp.mpr h; rw [Real.exp_log hN] at this; exact this.le), zero_mul]

lemma tsupport_hth {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) :
    tsupport (hth N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra h
  exact hs (hth_eq_zero hH hN (fun h' => h (Ioc_subset_Icc_self h')))

theorem laplace_hth {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    GoldbachR581.laplaceTransform (hth N H c θ) z =
      (1 / 2 : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * Iosc N H z.im c +
        Complex.exp ((θ : ℂ) * Complex.I) * Iosc N H z.im (-c)) := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform Iosc
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (Real.log (3 / 2)) (Real.log N)) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  have hc1 : Continuous fun s => (Amp N H s : ℂ) *
      Complex.exp (((z.im * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => z.im * s + c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))
  have hc2 : Continuous fun s => (Amp N H s : ℂ) *
      Complex.exp (((z.im * s + -c * Real.exp s : ℝ) : ℂ) * Complex.I) := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => z.im * s + -c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc1.intervalIntegrable _ _).const_mul _)
      ((hc2.intervalIntegrable _ _).const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hzs : z * (s : ℂ) = ((s / 2 : ℝ) : ℂ) + ((z.im * s : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z, hz]
    push_cast; ring
  set w : ℝ := c * Real.exp s - θ with hw
  have e1 : Complex.exp (-(θ : ℂ) * Complex.I) *
      Complex.exp (((z.im * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((w : ℂ) * Complex.I) * Complex.exp (((z.im * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
  have e2 : Complex.exp ((θ : ℂ) * Complex.I) *
      Complex.exp (((z.im * s + -c * Real.exp s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(w : ℂ) * Complex.I) * Complex.exp (((z.im * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
  have hcos : ((Real.cos w : ℝ) : ℂ) =
      (Complex.exp ((w : ℂ) * Complex.I) + Complex.exp (-(w : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hAmp : ((Amp N H s : ℝ) : ℂ) = (wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ) := by
    simp only [Amp]; push_cast; rfl
  rw [hzs, Complex.exp_add, hAmp]
  have hh : ((hth N H c θ s : ℝ) : ℂ) = (wt N H (Real.exp s) : ℂ) * ((Real.cos w : ℝ) : ℂ) := by
    rw [hw]; simp only [hth]; rw [Complex.ofReal_mul]
  rw [hh, hcos]
  linear_combination (-1 / 2 * ((wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ))) * e1 +
    (-1 / 2 * ((wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ))) * e2

lemma norm_Iosc_le_triv {N H γ c : ℝ} (hN : 3 / 2 ≤ N) : ‖Iosc N H γ c‖ ≤ 2 * Real.sqrt N := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold Iosc
  have hc : Continuous fun s : ℝ => Real.exp (s / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  calc _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, Real.exp (s / 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun s _ => ?_) (hc.intervalIntegrable _ _)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_Amp_le N H s
    _ = 2 * Real.exp (Real.log N / 2) - 2 * Real.exp (Real.log (3 / 2) / 2) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log (3 / 2))
          (b := Real.log N) (f := fun s => 2 * Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2))
          (fun s _ => by
            have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
              (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
            have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
            exact (h'.const_mul 2).congr_deriv (by ring)) (hc.intervalIntegrable _ _)
        exact this
    _ ≤ 2 * Real.sqrt N := by
        rw [Real.exp_half, Real.exp_log hN0]
        have := Real.exp_pos (Real.log (3 / 2) / 2)
        linarith

lemma norm_laplace_hth_le {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤
      (‖Iosc N H z.im c‖ + ‖Iosc N H z.im (-c)‖) / 2 := by
  rw [laplace_hth hH hN z hz, norm_mul]
  have h1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc ‖(1 / 2 : ℂ)‖ * ‖Complex.exp (-(θ : ℂ) * Complex.I) * Iosc N H z.im c +
        Complex.exp ((θ : ℂ) * Complex.I) * Iosc N H z.im (-c)‖
      ≤ (1 / 2) * (‖Iosc N H z.im c‖ + ‖Iosc N H z.im (-c)‖) := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, h1, h2, one_mul, one_mul]
    _ = _ := by ring

theorem norm_laplace_hth_crit {N H c θ : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (z : ℂ)
    (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤ 2 * Real.sqrt N ∧
    (z.im ≠ 0 → ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤
      21 * Real.sqrt N / |z.im| + (if |z.im| < 2 * |c| * N then 32 / Real.sqrt |c| else 0)) := by
  have hN' : 3 / 2 ≤ N := by linarith
  have hH0 : 0 < H := by linarith
  have hl := norm_laplace_hth_le (c := c) (θ := θ) hH0 hN' z hz
  refine ⟨?_, fun hγ => ?_⟩
  · have a := norm_Iosc_le_triv (H := H) (γ := z.im) (c := c) hN'
    have b := norm_Iosc_le_triv (H := H) (γ := z.im) (c := -c) hN'
    linarith
  · have a := Iosc_bound (c := c) hH hN hγ
    have b := Iosc_bound (c := -c) hH hN hγ
    rw [abs_neg] at b
    linarith

noncomputable def co (c θ t : ℝ) : ℝ := Real.cos (c * t - θ)
noncomputable def si (c θ t : ℝ) : ℝ := Real.sin (c * t - θ)

lemma hasDerivAt_co (c θ t : ℝ) : HasDerivAt (co c θ) (-c * si c θ t) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t - θ) c t :=
    (((hasDerivAt_id' t).const_mul c).sub_const θ).congr_deriv (mul_one c)
  have h := HasDerivAt.comp (h₂ := Real.cos) (h := fun t : ℝ => c * t - θ) t
    (Real.hasDerivAt_cos (c * t - θ)) hl
  have h' : HasDerivAt (co c θ) (-Real.sin (c * t - θ) * c) t := h
  exact h'.congr_deriv (by simp only [si]; ring)

lemma hasDerivAt_si (c θ t : ℝ) : HasDerivAt (si c θ) (c * co c θ t) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t - θ) c t :=
    (((hasDerivAt_id' t).const_mul c).sub_const θ).congr_deriv (mul_one c)
  have h := HasDerivAt.comp (h₂ := Real.sin) (h := fun t : ℝ => c * t - θ) t
    (Real.hasDerivAt_sin (c * t - θ)) hl
  have h' : HasDerivAt (si c θ) (Real.cos (c * t - θ) * c) t := h
  exact h'.congr_deriv (by simp only [co]; ring)

noncomputable def P1 (N H c θ t : ℝ) : ℝ := W1 N H t * co c θ t - c * (wt N H t * si c θ t)
noncomputable def P2 (N H c θ t : ℝ) : ℝ :=
  W2 N H t * co c θ t - 2 * c * (W1 N H t * si c θ t) - c ^ 2 * (wt N H t * co c θ t)
noncomputable def P3 (N H c θ t : ℝ) : ℝ :=
  W3 N H t * co c θ t - 3 * c * (W2 N H t * si c θ t) - 3 * c ^ 2 * (W1 N H t * co c θ t) +
    c ^ 3 * (wt N H t * si c θ t)

lemma hasDerivAt_P0 (N H c θ t : ℝ) :
    HasDerivAt (fun t => wt N H t * co c θ t) (P1 N H c θ t) t := by
  have h := (hasDerivAt_wt N H t).mul (hasDerivAt_co c θ t)
  exact h.congr_deriv (by simp only [P1]; ring)

lemma hasDerivAt_P1 (N H c θ t : ℝ) : HasDerivAt (P1 N H c θ) (P2 N H c θ t) t := by
  have h := ((hasDerivAt_W1 N H t).mul (hasDerivAt_co c θ t)).sub
    (((hasDerivAt_wt N H t).mul (hasDerivAt_si c θ t)).const_mul c)
  have h' : HasDerivAt (P1 N H c θ) _ t := h
  exact h'.congr_deriv (by simp only [P2]; ring)

lemma hasDerivAt_P2 (N H c θ t : ℝ) : HasDerivAt (P2 N H c θ) (P3 N H c θ t) t := by
  have h := (((hasDerivAt_W2 N H t).mul (hasDerivAt_co c θ t)).sub
    (((hasDerivAt_W1 N H t).mul (hasDerivAt_si c θ t)).const_mul (2 * c))).sub
    (((hasDerivAt_wt N H t).mul (hasDerivAt_co c θ t)).const_mul (c ^ 2))
  have h' : HasDerivAt (P2 N H c θ) _ t := h
  exact h'.congr_deriv (by simp only [P3]; ring)

noncomputable def hd1 (N H c θ s : ℝ) : ℝ := P1 N H c θ (Real.exp s) * Real.exp s
noncomputable def hd2 (N H c θ s : ℝ) : ℝ :=
  P2 N H c θ (Real.exp s) * Real.exp s ^ 2 + P1 N H c θ (Real.exp s) * Real.exp s
noncomputable def hd3 (N H c θ s : ℝ) : ℝ :=
  P3 N H c θ (Real.exp s) * Real.exp s ^ 3 + 3 * (P2 N H c θ (Real.exp s) * Real.exp s ^ 2) +
    P1 N H c θ (Real.exp s) * Real.exp s

lemma compExp {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (s : ℝ) :
    HasDerivAt (fun s => f (Real.exp s)) (f' (Real.exp s) * Real.exp s) s := by
  have h := HasDerivAt.comp (h₂ := f) (h := Real.exp) s (hf (Real.exp s)) (Real.hasDerivAt_exp s)
  exact h

lemma hasDerivAt_expPow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => Real.exp s ^ k) (k * Real.exp s ^ (k - 1) * Real.exp s) s :=
  (Real.hasDerivAt_exp s).pow k

lemma hasDerivAt_hth (N H c θ s : ℝ) : HasDerivAt (hth N H c θ) (hd1 N H c θ s) s := by
  have h := compExp (hasDerivAt_P0 N H c θ) s
  exact h

lemma hasDerivAt_hd1 (N H c θ s : ℝ) : HasDerivAt (hd1 N H c θ) (hd2 N H c θ s) s := by
  have h := (compExp (hasDerivAt_P1 N H c θ) s).mul (Real.hasDerivAt_exp s)
  have h' : HasDerivAt (hd1 N H c θ) _ s := h
  exact h'.congr_deriv (by simp only [hd2]; ring)

lemma hasDerivAt_hd2 (N H c θ s : ℝ) : HasDerivAt (hd2 N H c θ) (hd3 N H c θ s) s := by
  have h := ((compExp (hasDerivAt_P2 N H c θ) s).mul (hasDerivAt_expPow 2 s)).add
    ((compExp (hasDerivAt_P1 N H c θ) s).mul (Real.hasDerivAt_exp s))
  have h' : HasDerivAt (hd2 N H c θ) _ s := h
  exact h'.congr_deriv (by simp only [hd3]; push_cast; ring)

lemma iteratedDeriv_three_hth (N H c θ : ℝ) : iteratedDeriv 3 (hth N H c θ) = hd3 N H c θ := by
  have d1 : deriv (hth N H c θ) = hd1 N H c θ := funext fun s => (hasDerivAt_hth N H c θ s).deriv
  have d2 : deriv (hd1 N H c θ) = hd2 N H c θ := funext fun s => (hasDerivAt_hd1 N H c θ s).deriv
  have d3 : deriv (hd2 N H c θ) = hd3 N H c θ := funext fun s => (hasDerivAt_hd2 N H c θ s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]

lemma continuous_W2 (N H : ℝ) : Continuous (W2 N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W2 N H t).continuousAt

lemma continuous_W3 (N H : ℝ) : Continuous (W3 N H) := by
  have hS : ∀ k, Continuous (S k) := continuous_S
  have h1 : Continuous fun t : ℝ => 2 * t - 3 := (continuous_const.mul continuous_id).sub continuous_const
  have h2 : Continuous fun t : ℝ => (N - t) / H := (continuous_const.sub continuous_id).div_const H
  have c : ∀ k j : ℕ, Continuous fun t => S k (2 * t - 3) * S j ((N - t) / H) :=
    fun k j => ((hS k).comp h1).mul ((hS j).comp h2)
  have e : W3 N H = fun t => 8 * (S 3 (2 * t - 3) * S 0 ((N - t) / H)) -
      12 / H * (S 2 (2 * t - 3) * S 1 ((N - t) / H)) +
      6 / H ^ 2 * (S 1 (2 * t - 3) * S 2 ((N - t) / H)) -
      1 / H ^ 3 * (S 0 (2 * t - 3) * S 3 ((N - t) / H)) := by
    funext t; simp only [W3]; ring
  rw [e]
  exact ((((c 3 0).const_mul _).sub ((c 2 1).const_mul _)).add ((c 1 2).const_mul _)).sub
    ((c 0 3).const_mul _)

lemma continuous_co (c θ : ℝ) : Continuous (co c θ) :=
  Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
lemma continuous_si (c θ : ℝ) : Continuous (si c θ) :=
  Real.continuous_sin.comp ((continuous_const.mul continuous_id).sub continuous_const)

lemma continuous_hd3 (N H c θ : ℝ) : Continuous (hd3 N H c θ) := by
  have w0 := continuous_wt N H
  have w1 := continuous_W1 N H
  have w2 := continuous_W2 N H
  have w3 := continuous_W3 N H
  have cc := continuous_co c θ
  have ss := continuous_si c θ
  have p1 : Continuous (P1 N H c θ) := (w1.mul cc).sub ((w0.mul ss).const_mul c)
  have p2 : Continuous (P2 N H c θ) :=
    ((w2.mul cc).sub ((w1.mul ss).const_mul (2 * c))).sub ((w0.mul cc).const_mul (c ^ 2))
  have p3 : Continuous (P3 N H c θ) :=
    (((w3.mul cc).sub ((w2.mul ss).const_mul (3 * c))).sub ((w1.mul cc).const_mul (3 * c ^ 2))).add
      ((w0.mul ss).const_mul (c ^ 3))
  have ex := Real.continuous_exp
  have e : hd3 N H c θ = fun s => P3 N H c θ (Real.exp s) * Real.exp s ^ 3 +
      3 * (P2 N H c θ (Real.exp s) * Real.exp s ^ 2) + P1 N H c θ (Real.exp s) * Real.exp s := rfl
  rw [e]
  exact (((p3.comp ex).mul (ex.pow 3)).add (((p2.comp ex).mul (ex.pow 2)).const_mul 3)).add
    ((p1.comp ex).mul ex)

lemma abs_co_le (c θ t : ℝ) : |co c θ t| ≤ 1 := Real.abs_cos_le_one _
lemma abs_si_le (c θ t : ℝ) : |si c θ t| ≤ 1 := Real.abs_sin_le_one _

lemma P_bounds {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H c θ : ℝ}
    (hH : 1 ≤ H) (t : ℝ) :
    |P1 N H c θ t| ≤ 3 * C ^ 2 * (1 + |c|) ∧ |P2 N H c θ t| ≤ 9 * C ^ 2 * (1 + |c|) ^ 2 ∧
    |P3 N H c θ t| ≤ 27 * C ^ 2 * (1 + |c|) ^ 3 := by
  obtain ⟨b1, b2, b3⟩ := W_bounds hC1 hC (N := N) hH t
  have b0 : |wt N H t| ≤ 1 := by rw [abs_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _
  have hco := abs_co_le c θ t
  have hsi := abs_si_le c θ t
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hc0 := abs_nonneg c
  have m : ∀ x y : ℝ, ∀ X Y : ℝ, |x| ≤ X → |y| ≤ 1 → 0 ≤ X → |x * y| ≤ X := by
    intro x y X Y hx hy hX
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have q1 := m (W1 N H t) (co c θ t) (3 * C ^ 2) 0 b1 hco (by positivity)
  have q2 := m (wt N H t) (si c θ t) 1 0 b0 hsi zero_le_one
  have q3 := m (W2 N H t) (co c θ t) (9 * C ^ 2) 0 b2 hco (by positivity)
  have q4 := m (W1 N H t) (si c θ t) (3 * C ^ 2) 0 b1 hsi (by positivity)
  have q5 := m (wt N H t) (co c θ t) 1 0 b0 hco zero_le_one
  have q6 := m (W3 N H t) (co c θ t) (27 * C ^ 2) 0 b3 hco (by positivity)
  have q7 := m (W2 N H t) (si c θ t) (9 * C ^ 2) 0 b2 hsi (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · simp only [P1]
    calc _ ≤ |W1 N H t * co c θ t| + |c * (wt N H t * si c θ t)| := abs_sub _ _
      _ ≤ 3 * C ^ 2 + |c| * 1 := by rw [abs_mul c]; gcongr
      _ ≤ 3 * C ^ 2 * (1 + |c|) := by nlinarith
  · simp only [P2]
    have hc2 : |c ^ 2| = |c| ^ 2 := by rw [abs_pow]
    calc _ ≤ |W2 N H t * co c θ t| + |2 * c * (W1 N H t * si c θ t)| +
          |c ^ 2 * (wt N H t * co c θ t)| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ 9 * C ^ 2 + 2 * |c| * (3 * C ^ 2) + |c| ^ 2 * 1 := by
          rw [abs_mul (2 * c), abs_mul (c ^ 2), abs_mul 2, abs_two, hc2]; gcongr
      _ ≤ 9 * C ^ 2 * (1 + |c|) ^ 2 := by nlinarith [sq_nonneg (|c|)]
  · simp only [P3]
    have hc2 : |c ^ 2| = |c| ^ 2 := by rw [abs_pow]
    have hc3 : |c ^ 3| = |c| ^ 3 := by rw [abs_pow]
    have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    calc _ ≤ |W3 N H t * co c θ t| + |3 * c * (W2 N H t * si c θ t)| +
          |3 * c ^ 2 * (W1 N H t * co c θ t)| + |c ^ 3 * (wt N H t * si c θ t)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ 27 * C ^ 2 + 3 * |c| * (9 * C ^ 2) + 3 * |c| ^ 2 * (3 * C ^ 2) + |c| ^ 3 * 1 := by
          rw [abs_mul (3 * c), abs_mul (3 * c ^ 2), abs_mul (c ^ 3), abs_mul 3, abs_mul 3, h3, hc2,
            hc3]
          have q8 := m (W1 N H t) (co c θ t) (3 * C ^ 2) 0 b1 hco (by positivity)
          gcongr
      _ ≤ 27 * C ^ 2 * (1 + |c|) ^ 3 := by
          nlinarith [sq_nonneg (|c|), pow_nonneg hc0 3, mul_nonneg hc0 (sq_nonneg (|c|))]

lemma hd3_bound {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H c θ : ℝ}
    (hH : 1 ≤ H) {s : ℝ} (hs : 0 ≤ s) :
    |hd3 N H c θ s| ≤ 57 * C ^ 2 * (1 + |c|) ^ 3 * Real.exp s ^ 3 := by
  obtain ⟨b1, b2, b3⟩ := P_bounds hC1 hC (N := N) (c := c) (θ := θ) hH (Real.exp s)
  have hE : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hK : 1 ≤ 1 + |c| := by linarith [abs_nonneg c]
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  set E := Real.exp s
  set K := 1 + |c|
  simp only [hd3]
  have t1 : |P3 N H c θ E * E ^ 3| ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < E ^ 3)]; gcongr
  have t2 : |3 * (P2 N H c θ E * E ^ 2)| ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < E ^ 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have : K ^ 2 * E ^ 2 ≤ K ^ 3 * E ^ 3 := by
      have h1 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
      have h2 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc 3 * (|P2 N H c θ E| * E ^ 2) ≤ 3 * (9 * C ^ 2 * K ^ 2 * E ^ 2) := by gcongr
      _ = 27 * C ^ 2 * (K ^ 2 * E ^ 2) := by ring
      _ ≤ 27 * C ^ 2 * (K ^ 3 * E ^ 3) := by gcongr
      _ = _ := by ring
  have t3 : |P1 N H c θ E * E| ≤ 3 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < E)]
    have : K * E ≤ K ^ 3 * E ^ 3 := by
      have h1 : K ≤ K ^ 3 := by nlinarith
      have h2 : E ≤ E ^ 3 := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |P1 N H c θ E| * E ≤ 3 * C ^ 2 * K * E := by gcongr
      _ = 3 * C ^ 2 * (K * E) := by ring
      _ ≤ 3 * C ^ 2 * (K ^ 3 * E ^ 3) := by gcongr
      _ = _ := by ring
  calc _ ≤ |P3 N H c θ E * E ^ 3| + |3 * (P2 N H c θ E * E ^ 2)| + |P1 N H c θ E * E| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 + 27 * C ^ 2 * K ^ 3 * E ^ 3 + 3 * C ^ 2 * K ^ 3 * E ^ 3 := by
        gcongr
    _ = 57 * C ^ 2 * K ^ 3 * E ^ 3 := by ring

lemma hd3_eq_zero {N H c θ s : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hs : s ∉ Icc (Real.log (3 / 2)) (Real.log N)) : hd3 N H c θ s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  have ht : Real.exp s < 3 / 2 ∨ N < Real.exp s := by
    rcases hs with h | h
    · left; have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log (by norm_num)] at this
    · right; have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log hN] at this
  obtain ⟨z1, z2, z3⟩ := W_eq_zero_outside (N := N) hH ht
  have z0 : wt N H (Real.exp s) = 0 := by
    rcases ht with h | h
    · exact wt_eq_zero_of_le h.le
    · exact wt_eq_zero_of_ge hH h.le
  simp only [hd3, P1, P2, P3, z0, z1, z2, z3]
  ring

lemma laplace_deriv_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc : Continuous f) (hf'c : Continuous f') (hcf : HasCompactSupport f)
    (hcf' : HasCompactSupport f') (z : ℂ) :
    GoldbachR581.laplaceTransform f' z = -z * GoldbachR581.laplaceTransform f z := by
  let u (x : ℝ) : ℂ := Complex.exp (z * (x : ℂ))
  let u' (x : ℝ) : ℂ := z * u x
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have hd : HasDerivAt (fun t : ℂ => z * t) z (x : ℂ) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (x : ℂ)).const_mul z
    simpa only [u, u', mul_comm] using hd.cexp.comp_ofReal
  have hv (x : ℝ) : HasDerivAt (fun x => ((f x : ℝ) : ℂ)) ((f' x : ℝ) : ℂ) x := (hf x).ofReal_comp
  have huc : Continuous u := by unfold u; fun_prop
  have huc' : Continuous u' := continuous_const.mul huc
  have hint {v : ℝ → ℝ} (hv : Continuous v) (hcv : HasCompactSupport v) {w : ℝ → ℂ}
      (hw : Continuous w) : MeasureTheory.Integrable (fun x => w x * ((v x : ℝ) : ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport (hw.mul (Complex.continuous_ofReal.comp hv))
    exact (hcv.comp_left Complex.ofReal_zero).mul_left
  calc GoldbachR581.laplaceTransform f' z = ∫ x : ℝ, u x * ((f' x : ℝ) : ℂ) := by
        simp only [GoldbachR581.laplaceTransform, u, mul_comm]
    _ = -(∫ x : ℝ, u' x * ((f x : ℝ) : ℂ)) :=
        MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x)
          (fun x _ => hv x) (hint hf'c hcf' huc) (hint hfc hcf huc') (hint hfc hcf huc)
    _ = _ := by
        rw [neg_mul, GoldbachR581.laplaceTransform, ← MeasureTheory.integral_const_mul]
        simp only [u', u, mul_left_comm, mul_comm]

lemma continuous_hth_d (N H c θ : ℝ) : Continuous (hth N H c θ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_hth N H c θ s).continuousAt

lemma laplace_hd3_eq {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) (z : ℂ) :
    GoldbachR581.laplaceTransform (hd3 N H c θ) z =
      (-z) ^ 3 * GoldbachR581.laplaceTransform (hth N H c θ) z := by
  have hc0 : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH hN)
  have d1 : deriv (hth N H c θ) = hd1 N H c θ := funext fun s => (hasDerivAt_hth N H c θ s).deriv
  have d2 : deriv (hd1 N H c θ) = hd2 N H c θ := funext fun s => (hasDerivAt_hd1 N H c θ s).deriv
  have d3 : deriv (hd2 N H c θ) = hd3 N H c θ := funext fun s => (hasDerivAt_hd2 N H c θ s).deriv
  have hc1 : HasCompactSupport (hd1 N H c θ) := by rw [← d1]; exact hc0.deriv
  have hc2 : HasCompactSupport (hd2 N H c θ) := by rw [← d2]; exact hc1.deriv
  have hc3 : HasCompactSupport (hd3 N H c θ) := by rw [← d3]; exact hc2.deriv
  have ct1 : Continuous (hd1 N H c θ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_hd1 N H c θ s).continuousAt
  have ct2 : Continuous (hd2 N H c θ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_hd2 N H c θ s).continuousAt
  rw [laplace_deriv_of_hasDerivAt (hasDerivAt_hd2 N H c θ) ct2 (continuous_hd3 N H c θ) hc2 hc3,
    laplace_deriv_of_hasDerivAt (hasDerivAt_hd1 N H c θ) ct1 ct2 hc1 hc2,
    laplace_deriv_of_hasDerivAt (hasDerivAt_hth N H c θ) (continuous_hth_d N H c θ) ct1 hc0 hc1]
  ring

lemma norm_laplace_le_interval {h : ℝ → ℝ} (hh : MeasureTheory.Integrable h)
    {a b : ℝ} (hab : Function.support h ⊆ Icc a b) (z : ℂ) :
    ‖GoldbachR581.laplaceTransform h z‖ ≤
      (∫ x : ℝ, ‖h x‖) * Real.exp (max (z.re * a) (z.re * b)) := by
  unfold GoldbachR581.laplaceTransform
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans
  rw [← MeasureTheory.integral_mul_const]
  apply MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hh.norm.mul_const _)
  filter_upwards with x
  by_cases hx : h x = 0
  · simp [hx]
  obtain ⟨hla, hhb⟩ := hab (Function.mem_support.mpr hx)
  have hprod : z.re * x ≤ max (z.re * a) (z.re * b) := by
    by_cases hz : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left hhb hz).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hla (le_of_not_ge hz)).trans (le_max_left _ _)
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hprod) (norm_nonneg _)

lemma hth_cubic_decay {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) :
    GoldbachR581.HasLaplaceCubicDecay (hth N H c θ) (Real.log (3 / 2)) (Real.log N) := by
  have hc0 : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH hN)
  have hsupp0 : Function.support (hth N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) :=
    (subset_tsupport _).trans (tsupport_hth hH hN)
  have hsupp3 : Function.support (hd3 N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) := by
    intro s hs
    by_contra h
    exact hs (hd3_eq_zero hH hN h)
  have hc3 : HasCompactSupport (hd3 N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (closure_minimal hsupp3 isClosed_Icc)
  have hi0 : MeasureTheory.Integrable (hth N H c θ) :=
    (continuous_hth_d N H c θ).integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hc0
  have hi3 : MeasureTheory.Integrable (hd3 N H c θ) :=
    (continuous_hd3 N H c θ).integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hc3
  have hI0 : 0 ≤ ∫ x : ℝ, ‖hth N H c θ x‖ :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hI3 : 0 ≤ ∫ x : ℝ, ‖hd3 N H c θ x‖ :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ x : ℝ, ‖hth N H c θ x‖) + ∫ x : ℝ, ‖hd3 N H c θ x‖, by positivity, fun z => ?_⟩
  set E := Real.exp (max (z.re * Real.log (3 / 2)) (z.re * Real.log N)) with hE
  have h0 := norm_laplace_le_interval hi0 hsupp0 z
  have h3 := norm_laplace_le_interval hi3 hsupp3 z
  rw [laplace_hd3_eq hH hN z, norm_mul, norm_pow, norm_neg] at h3
  rw [le_div_iff₀ (by positivity)]
  have him : |z.im| ^ 3 ≤ ‖z‖ ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 3
  have hL0 : 0 ≤ ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ := norm_nonneg _
  have hm : ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * |z.im| ^ 3 ≤
      ‖z‖ ^ 3 * ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right him hL0
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  nlinarith

theorem norm_laplace_hth_cubic {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C)
    {N H c θ : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * ‖z‖ ^ 3 ≤
      114 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have ha0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hcs : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH0 hN0)
  have key := laplace_hd3_eq (c := c) (θ := θ) hH0 hN0 z
  have hnorm : ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * ‖z‖ ^ 3 =
      ‖GoldbachR581.laplaceTransform (hd3 N H c θ) z‖ := by
    rw [key, norm_mul, norm_pow, norm_neg]; ring
  rw [hnorm]
  set B := 57 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  unfold GoldbachR581.laplaceTransform
  have hint : ∀ s, ‖((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖ =
      |hd3 N H c θ s| * Real.exp (s / 2) := by
    intro s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, hz]; ring
  have hcont : Continuous fun s => |hd3 N H c θ s| * Real.exp (s / 2) :=
    (continuous_hd3 N H c θ).abs.mul (Real.continuous_exp.comp (continuous_id.div_const 2))
  have hzero : ∀ s, s ∉ Icc (Real.log (3 / 2)) (Real.log N) →
      |hd3 N H c θ s| * Real.exp (s / 2) = 0 := by
    intro s hs; rw [hd3_eq_zero hH0 hN0 hs, abs_zero, zero_mul]
  calc ‖∫ s : ℝ, ((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖
      ≤ ∫ s : ℝ, ‖((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, |hd3 N H c θ s| * Real.exp (s / 2) := by simp_rw [hint]
    _ = ∫ s in Real.log (3 / 2)..Real.log N, |hd3 N H c θ s| * Real.exp (s / 2) := by
        rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, B * Real.exp (s / 2) := by
        refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).intervalIntegrable _ _)
          (fun s hs => ?_)
        have h3 := hd3_bound hC1 hC (N := N) (c := c) (θ := θ) hH (ha0.trans hs.1)
        have hE : Real.exp s ^ 3 ≤ N ^ 3 := by
          have : Real.exp s ≤ N := by
            have := Real.exp_le_exp.mpr hs.2; rwa [Real.exp_log hN0] at this
          exact pow_le_pow_left₀ (Real.exp_pos s).le this 3
        have := Real.exp_pos (s / 2)
        calc |hd3 N H c θ s| * Real.exp (s / 2)
            ≤ (57 * C ^ 2 * (1 + |c|) ^ 3 * Real.exp s ^ 3) * Real.exp (s / 2) := by gcongr
          _ ≤ B * Real.exp (s / 2) := by rw [hB]; gcongr
    _ = B * (∫ s in Real.log (3 / 2)..Real.log N, Real.exp (s / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ B * (2 * Real.sqrt N) := by
        gcongr
        have hc : Continuous fun s : ℝ => Real.exp (s / 2) :=
          Real.continuous_exp.comp (continuous_id.div_const 2)
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log (3 / 2))
          (b := Real.log N) (f := fun s => 2 * Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2))
          (fun s _ => by
            have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
              (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
            have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
            exact (h'.const_mul 2).congr_deriv (by ring)) (hc.intervalIntegrable _ _)
        rw [this, Real.exp_half, Real.exp_log hN0]
        have := Real.exp_pos (Real.log (3 / 2) / 2)
        linarith
    _ = 114 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by rw [hB]; ring

lemma dOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

lemma critTerm_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {W : ℂ → ℂ} {z : ℂ}
    (h : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0) :
    z.re ∈ Ioo (0 : ℝ) 1 ∧ χ.LFunction z = 0 ∧
      ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ =
        (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖ := by
  unfold GoldbachR581.dirichletCriticalZeroTerm at h ⊢
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rw [if_pos hz] at h ⊢
    have ho := dOrder_eq_natOrder χ hz.2
    rw [ho] at h ⊢
    refine ⟨hz, ?_, ?_⟩
    · by_contra hL
      have ha : AnalyticAt ℂ χ.LFunction z :=
        GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
      have horder := (ha.analyticOrderAt_eq_zero).2 hL
      apply h
      simp [analyticOrderNatAt, horder]
    · rw [norm_mul]; push_cast; rw [Complex.norm_natCast]
  · rw [if_neg hz] at h; exact absurd rfl h
end TwistedGRH

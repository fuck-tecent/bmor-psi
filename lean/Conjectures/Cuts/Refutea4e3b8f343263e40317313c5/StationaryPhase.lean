import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Fresnel
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Counterexample

namespace Conjectures.Cuts.RefuteSI13V2

lemma contDiff_deriv_nat {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

-- 3rd-order Taylor remainder bound
lemma taylor3_bound {r : ℝ → ℝ} {a b y0 M3 : ℝ}
    (hy0 : y0 ∈ Set.Icc a b) (hM3 : 0 ≤ M3)
    (hr_sm : ContDiff ℝ 3 r)
    (hr0 : r y0 = 0) (hr'0 : deriv r y0 = 0) (hr''0 : deriv (deriv r) y0 = 0)
    (hbd3 : ∀ c ∈ Set.Icc a b, |iteratedDeriv 3 r c| ≤ M3) :
    ∀ y ∈ Set.Icc a b, |r y| ≤ (M3 / 6) * |y - y0| ^ 3 := by
  have hr2_sm : ContDiff ℝ 1 (iteratedDeriv 2 r) := by
    have h1 := contDiff_deriv_nat (n := 2) hr_sm
    have h2 := contDiff_deriv_nat (n := 1) h1
    have heq : iteratedDeriv 2 r = deriv (deriv r) := by
      funext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have hr2_eq : iteratedDeriv 2 r = deriv (deriv r) := by
    funext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hr''_bd : ∀ t ∈ Set.Icc a b, |deriv (deriv r) t| ≤ M3 * |t - y0| := by
    intro t ht
    rcases lt_trichotomy t y0 with hlt | rfl | hgt
    · have hmvt := exists_hasDerivAt_eq_slope (deriv (deriv r)) (iteratedDeriv 3 r) hlt
        (by rw [← hr2_eq]; exact hr2_sm.continuous.continuousOn)
        (fun z _ => by
          have hd := (hr2_sm.differentiable (by simp) z).hasDerivAt
          have h3 : deriv (iteratedDeriv 2 r) z = iteratedDeriv 3 r z :=
            congrFun (iteratedDeriv_succ (n := 2) (f := r)).symm z
          rw [h3, hr2_eq] at hd
          exact hd)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hc_cc : c ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy0.2⟩
      have h1 := hbd3 c hc_cc
      rw [hslope, hr''0, zero_sub, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hlt),
        div_le_iff₀ (sub_pos.mpr hlt)] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)), neg_sub]
      exact h1
    · simp [hr''0]
    · have hmvt := exists_hasDerivAt_eq_slope (deriv (deriv r)) (iteratedDeriv 3 r) hgt
        (by rw [← hr2_eq]; exact hr2_sm.continuous.continuousOn)
        (fun z _ => by
          have hd := (hr2_sm.differentiable (by simp) z).hasDerivAt
          have h3 : deriv (iteratedDeriv 2 r) z = iteratedDeriv 3 r z :=
            congrFun (iteratedDeriv_succ (n := 2) (f := r)).symm z
          rw [h3, hr2_eq] at hd
          exact hd)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hc_cc : c ∈ Set.Icc a b := ⟨le_trans hy0.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht.2⟩
      have h1 := hbd3 c hc_cc
      rw [hslope, hr''0, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hgt),
        div_le_iff₀ (sub_pos.mpr hgt)] at h1
      rw [abs_of_pos (sub_pos.mpr hgt)]
      exact h1
  have hcont_r'' : Continuous (deriv (deriv r)) := by
    rw [← hr2_eq]; exact hr2_sm.continuous
  have hr'_sm : ContDiff ℝ 2 (deriv r) := contDiff_deriv_nat (n := 2) hr_sm
  have hr'_bd : ∀ t ∈ Set.Icc a b, |deriv r t| ≤ (M3 / 2) * |t - y0| ^ 2 := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := deriv r) (f' := deriv (deriv r)) (a := y0) (b := t)
      (fun z _ => (hr'_sm.differentiable (by simp) z).hasDerivAt)
      (hcont_r''.intervalIntegrable (μ := MeasureTheory.volume) y0 t)
    rw [hr'0, sub_zero] at hftc
    rw [← hftc]
    rcases lt_trichotomy t y0 with hlt | rfl | hgt
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hle : |∫ z in t..y0, deriv (deriv r) z| ≤ ∫ z in t..y0, M3 * (y0 - z) := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (a := t) (b := y0) (f := deriv (deriv r)) (μ := MeasureTheory.volume) (le_of_lt hlt)
        have h2 : ∫ z in t..y0, |deriv (deriv r) z| ≤ ∫ z in t..y0, M3 * (y0 - z) := by
          apply intervalIntegral.integral_mono_on (le_of_lt hlt)
            (hcont_r''.abs.intervalIntegrable (μ := MeasureTheory.volume) t y0)
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) t y0)
          intro z hz
          have hz_cc : z ∈ Set.Icc a b := ⟨le_trans ht.1 hz.1, le_trans hz.2 hy0.2⟩
          have hb := hr''_bd z hz_cc
          rwa [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub] at hb
        exact le_trans h1 h2
      have heval : ∫ z in t..y0, M3 * (y0 - z) = (M3 / 2) * (y0 - t) ^ 2 := by
        have hder : ∀ z ∈ Set.uIcc t y0,
            HasDerivAt (fun x => -(M3 / 2) * (y0 - x) ^ 2) (M3 * (y0 - z)) z := by
          intro z _
          have h := ((hasDerivAt_const z y0).sub (hasDerivAt_id z)).pow 2 |>.const_mul (-(M3 / 2))
          convert h using 1
          · funext x; simp [Pi.sub_apply]
          · simp [Pi.sub_apply]; ring
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) t y0)
        linarith [show -(M3 / 2) * (y0 - y0) ^ 2 - -(M3 / 2) * (y0 - t) ^ 2 = (M3 / 2) * (y0 - t) ^ 2 by ring]
      rw [heval] at hle
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)), neg_sub]
      exact hle
    · simp
    · have hle : |∫ z in y0..t, deriv (deriv r) z| ≤ ∫ z in y0..t, M3 * (z - y0) := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (a := y0) (b := t) (f := deriv (deriv r)) (μ := MeasureTheory.volume) (le_of_lt hgt)
        have h2 : ∫ z in y0..t, |deriv (deriv r) z| ≤ ∫ z in y0..t, M3 * (z - y0) := by
          apply intervalIntegral.integral_mono_on (le_of_lt hgt)
            (hcont_r''.abs.intervalIntegrable (μ := MeasureTheory.volume) y0 t)
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable (μ := MeasureTheory.volume) y0 t)
          intro z hz
          have hz_cc : z ∈ Set.Icc a b := ⟨le_trans hy0.1 hz.1, le_trans hz.2 ht.2⟩
          have hb := hr''_bd z hz_cc
          rwa [abs_of_nonneg (sub_nonneg.mpr hz.1)] at hb
        exact le_trans h1 h2
      have heval : ∫ z in y0..t, M3 * (z - y0) = (M3 / 2) * (t - y0) ^ 2 := by
        have hder : ∀ z ∈ Set.uIcc y0 t,
            HasDerivAt (fun x => (M3 / 2) * (x - y0) ^ 2) (M3 * (z - y0)) z := by
          intro z _
          have h := ((hasDerivAt_id z).sub_const y0).pow 2 |>.const_mul (M3 / 2)
          convert h using 1
          · funext x; rfl
          · dsimp only [id]; ring
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable (μ := MeasureTheory.volume) y0 t)
        linarith [show (M3 / 2) * (t - y0) ^ 2 - (M3 / 2) * (y0 - y0) ^ 2 = (M3 / 2) * (t - y0) ^ 2 by ring]
      rw [heval] at hle
      rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hle
  have hcont_r' : Continuous (deriv r) := hr'_sm.continuous
  intro y hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := r) (f' := deriv r) (a := y0) (b := y)
    (fun z _ => (hr_sm.differentiable (by simp) z).hasDerivAt)
    (hcont_r'.intervalIntegrable (μ := MeasureTheory.volume) y0 y)
  rw [hr0, sub_zero] at hftc
  rw [← hftc]
  rcases lt_trichotomy y y0 with hlt | rfl | hgt
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hle : |∫ z in y..y0, deriv r z| ≤ ∫ z in y..y0, (M3 / 2) * (y0 - z) ^ 2 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (a := y) (b := y0) (f := deriv r) (μ := MeasureTheory.volume) (le_of_lt hlt)
      have h2 : ∫ z in y..y0, |deriv r z| ≤ ∫ z in y..y0, (M3 / 2) * (y0 - z) ^ 2 := by
        apply intervalIntegral.integral_mono_on (le_of_lt hlt)
          (hcont_r'.abs.intervalIntegrable (μ := MeasureTheory.volume) y y0)
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable (μ := MeasureTheory.volume) y y0)
        intro z hz
        have hz_cc : z ∈ Set.Icc a b := ⟨le_trans hy.1 hz.1, le_trans hz.2 hy0.2⟩
        have hb := hr'_bd z hz_cc
        rwa [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub] at hb
      exact le_trans h1 h2
    have heval : ∫ z in y..y0, (M3 / 2) * (y0 - z) ^ 2 = (M3 / 6) * (y0 - y) ^ 3 := by
      have hder : ∀ z ∈ Set.uIcc y y0,
          HasDerivAt (fun x => -(M3 / 6) * (y0 - x) ^ 3) ((M3 / 2) * (y0 - z) ^ 2) z := by
        intro z _
        have h := ((hasDerivAt_const z y0).sub (hasDerivAt_id z)).pow 3 |>.const_mul (-(M3 / 6))
        convert h using 1
        · funext x; simp [Pi.sub_apply]
        · simp [Pi.sub_apply]; ring
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable (μ := MeasureTheory.volume) y y0)
      linarith [show -(M3 / 6) * (y0 - y0) ^ 3 - -(M3 / 6) * (y0 - y) ^ 3 = (M3 / 6) * (y0 - y) ^ 3 by ring]
    rw [heval] at hle
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)), neg_sub]
    exact hle
  · simp
  · have hle : |∫ z in y0..y, deriv r z| ≤ ∫ z in y0..y, (M3 / 2) * (z - y0) ^ 2 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (a := y0) (b := y) (f := deriv r) (μ := MeasureTheory.volume) (le_of_lt hgt)
      have h2 : ∫ z in y0..y, |deriv r z| ≤ ∫ z in y0..y, (M3 / 2) * (z - y0) ^ 2 := by
        apply intervalIntegral.integral_mono_on (le_of_lt hgt)
          (hcont_r'.abs.intervalIntegrable (μ := MeasureTheory.volume) y0 y)
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable (μ := MeasureTheory.volume) y0 y)
        intro z hz
        have hz_cc : z ∈ Set.Icc a b := ⟨le_trans hy0.1 hz.1, le_trans hz.2 hy.2⟩
        have hb := hr'_bd z hz_cc
        rwa [abs_of_nonneg (sub_nonneg.mpr hz.1)] at hb
      exact le_trans h1 h2
    have heval : ∫ z in y0..y, (M3 / 2) * (z - y0) ^ 2 = (M3 / 6) * (y - y0) ^ 3 := by
      have hder : ∀ z ∈ Set.uIcc y0 y,
          HasDerivAt (fun x => (M3 / 6) * (x - y0) ^ 3) ((M3 / 2) * (z - y0) ^ 2) z := by
        intro z _
        have h := ((hasDerivAt_id z).sub_const y0).pow 3 |>.const_mul (M3 / 6)
        convert h using 1
        · funext x; rfl
        · dsimp only [id]; ring
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable (μ := MeasureTheory.volume) y0 y)
      linarith [show (M3 / 6) * (y - y0) ^ 3 - (M3 / 6) * (y0 - y0) ^ 3 = (M3 / 6) * (y - y0) ^ 3 by ring]
    rw [heval] at hle
    rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hle

-- Van der Corput bound on [a, b] when g has single-signed derivative and |g| <= M0,
-- and φ'' <= -μ < 0 on [a, b]
lemma vdc_signed_subinterval {a b M0 μ : ℝ} (hab : a ≤ b) (hM0 : 0 ≤ M0) (hμ : 0 < μ)
    {g φ : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Set.Icc a b))
    (hφ_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hφ'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) x)
    (hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Icc a b))
    (hφ''_le : ∀ x ∈ Set.Icc a b, deriv (deriv φ) x ≤ -μ)
    (hg_le : ∀ x ∈ Set.Icc a b, |g x| ≤ M0)
    (hg'_sign : (∀ x ∈ Set.Icc a b, 0 ≤ deriv g x) ∨ (∀ x ∈ Set.Icc a b, deriv g x ≤ 0)) :
    ‖∫ x in a..b, (g x : ℂ) * e (φ x)‖ ≤ 14 * M0 / Real.sqrt μ := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  let r : ℝ := 1 / Real.sqrt μ
  have hr_pos : 0 < r := div_pos one_pos hsμ
  have hμr : μ * r = Real.sqrt μ := by
    dsimp only [r]
    calc μ * (1 / Real.sqrt μ) = (Real.sqrt μ * Real.sqrt μ) * (1 / Real.sqrt μ) := by
          rw [Real.mul_self_sqrt (le_of_lt hμ)]
      _ = Real.sqrt μ := by field_simp [ne_of_gt hsμ]
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx => (hg_diff x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ_diff x hx).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc a b) := fun x hx => (hφ'_diff x hx).continuousAt.continuousWithinAt
  have hint_sub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      IntervalIntegrable (fun x => (g x : ℂ) * e (φ x)) MeasureTheory.volume p q := by
    intro p q hap hpq hqb
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hpq]
    have hsub : Set.Icc p q ⊆ Set.Icc a b := fun x hx => ⟨le_trans hap hx.1, le_trans hx.2 hqb⟩
    have he_c : ContinuousOn (fun x => e (φ x)) (Set.Icc p q) := by
      unfold e
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hφ_cont.mono hsub)))
    exact (Complex.continuous_ofReal.comp_continuousOn (hg_cont.mono hsub)).mul he_c
  -- Helper: deriv φ is strictly decreasing on [a, b] with slope <= -μ
  have hφ'_step : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      deriv φ y ≤ deriv φ x - μ * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hmvt := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hlt
        (hφ'_cont.mono fun z hz => ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩)
        (fun z hz => (hφ'_diff z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩).hasDerivAt)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hc_cc : c ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
      have hbd := hφ''_le c hc_cc
      rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hbd
      linarith
  -- Helper: bound on any subinterval [p, q] where |deriv φ| >= √μ
  have hibp_sub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      (∀ x ∈ Set.Icc p q, Real.sqrt μ ≤ |deriv φ x|) →
      ‖∫ x in p..q, (g x : ℂ) * e (φ x)‖ ≤ 6 * M0 / Real.sqrt μ := by
    intro p q hap hpq hqb hge
    have hsub : Set.Icc p q ⊆ Set.Icc a b := fun x hx => ⟨le_trans hap hx.1, le_trans hx.2 hqb⟩
    have hbd := ibp_oscillatory_bound_signed_deriv hpq hsμ hM0
      (fun x hx => hg_diff x (hsub hx))
      (hg'_cont.mono hsub)
      (fun x hx => hφ_diff x (hsub hx))
      (fun x hx => hφ'_diff x (hsub hx))
      (hφ''_cont.mono hsub)
      (fun x hx => le_trans (hφ''_le x (hsub hx)) (by linarith))
      hge
      (fun x hx => hg_le x (hsub hx))
      (hg'_sign.elim (fun h => Or.inl fun x hx => h x (hsub hx))
                     (fun h => Or.inr fun x hx => h x (hsub hx)))
    have hdiff : |g q - g p| ≤ 2 * M0 := by
      have h1 := hg_le q (hsub ⟨hpq, le_rfl⟩)
      have h2 := hg_le p (hsub ⟨le_rfl, hpq⟩)
      have h3 := abs_sub (g q) (g p)
      linarith
    have h4 : |g q - g p| / Real.sqrt μ ≤ 2 * M0 / Real.sqrt μ :=
      div_le_div_of_nonneg_right hdiff (le_of_lt hsμ)
    have hsum : 4 * M0 / Real.sqrt μ + 2 * M0 / Real.sqrt μ = 6 * M0 / Real.sqrt μ := by ring
    linarith
  -- Helper: trivial bound on [p, q] of length <= 2*r
  have htriv_sub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → q - p ≤ 2 * r →
      ‖∫ x in p..q, (g x : ℂ) * e (φ x)‖ ≤ 2 * M0 / Real.sqrt μ := by
    intro p q hap hpq hqb hlen
    have hpt : ∀ x ∈ Set.uIoc p q, ‖(g x : ℂ) * e (φ x)‖ ≤ M0 := by
      intro x hx
      rw [Set.uIoc_of_le hpq] at hx
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hg_le x ⟨le_trans hap (le_of_lt hx.1), le_trans hx.2 hqb⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at h1
    calc ‖∫ x in p..q, (g x : ℂ) * e (φ x)‖ ≤ M0 * (q - p) := h1
      _ ≤ M0 * (2 * r) := mul_le_mul_of_nonneg_left hlen hM0
      _ = 2 * M0 / Real.sqrt μ := by dsimp only [r]; ring
  -- Split cases on signs of deriv φ a and deriv φ b
  by_cases ha_le : deriv φ a ≤ 0
  · -- deriv φ <= 0 on [a, b]: split at c = min b (a + r)
    let c := min b (a + r)
    have hac : a ≤ c := le_min hab (by linarith)
    have hcb : c ≤ b := min_le_left _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub a c le_rfl hac hcb) (hint_sub c b hac hcb le_rfl)
    rw [← hsplit]
    have h1 := htriv_sub a c le_rfl hac hcb (by linarith [min_le_right b (a + r)])
    have h2 : ‖∫ x in c..b, (g x : ℂ) * e (φ x)‖ ≤ 6 * M0 / Real.sqrt μ := by
      by_cases hcb_eq : c = b
      · rw [hcb_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hc_eq : c = a + r := by
          rcases min_cases b (a + r) with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hcb_eq
          · exact h
        apply hibp_sub c b hac hcb le_rfl
        intro x hx
        have hstep := hφ'_step a x ⟨le_rfl, hab⟩ ⟨le_trans hac hx.1, hx.2⟩ (le_trans hac hx.1)
        have hxa : r ≤ x - a := by linarith [hx.1, hc_eq]
        have hle : deriv φ x ≤ -Real.sqrt μ := by nlinarith [hμr]
        rw [abs_of_nonpos (by linarith)]; linarith
    have htri := norm_add_le (∫ x in a..c, (g x : ℂ) * e (φ x)) (∫ x in c..b, (g x : ℂ) * e (φ x))
    have hsum : 2 * M0 / Real.sqrt μ + 6 * M0 / Real.sqrt μ + 6 * M0 / Real.sqrt μ = 14 * M0 / Real.sqrt μ := by ring
    linarith [show (0 : ℝ) ≤ 6 * M0 / Real.sqrt μ by positivity]
  · push Not at ha_le
    by_cases hb_ge : 0 ≤ deriv φ b
    · -- deriv φ >= 0 on [a, b]: split at c = max a (b - r)
      let c := max a (b - r)
      have hac : a ≤ c := le_max_left _ _
      have hcb : c ≤ b := max_le hab (by linarith)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a c le_rfl hac hcb) (hint_sub c b hac hcb le_rfl)
      rw [← hsplit]
      have h2 := htriv_sub c b hac hcb le_rfl (by linarith [le_max_right a (b - r)])
      have h1 : ‖∫ x in a..c, (g x : ℂ) * e (φ x)‖ ≤ 6 * M0 / Real.sqrt μ := by
        by_cases hac_eq : a = c
        · rw [← hac_eq, intervalIntegral.integral_same, norm_zero]; positivity
        · have hc_eq : c = b - r := by
            rcases max_cases a (b - r) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm hac_eq
            · exact h
          apply hibp_sub a c le_rfl hac hcb
          intro x hx
          have hstep := hφ'_step x b ⟨hx.1, le_trans hx.2 hcb⟩ ⟨hab, le_rfl⟩ (le_trans hx.2 hcb)
          have hbx : r ≤ b - x := by linarith [hx.2, hc_eq]
          have hge : Real.sqrt μ ≤ deriv φ x := by nlinarith [hμr]
          rw [abs_of_nonneg (by linarith)]; exact hge
      have htri := norm_add_le (∫ x in a..c, (g x : ℂ) * e (φ x)) (∫ x in c..b, (g x : ℂ) * e (φ x))
      have hsum : 6 * M0 / Real.sqrt μ + 2 * M0 / Real.sqrt μ + 6 * M0 / Real.sqrt μ = 14 * M0 / Real.sqrt μ := by ring
      linarith [show (0 : ℝ) ≤ 6 * M0 / Real.sqrt μ by positivity]
    · push Not at hb_ge
      -- Unique zero z0 in (a, b) with deriv φ z0 = 0
      have hivt := intermediate_value_Icc' hab hφ'_cont
      have h0mem : (0 : ℝ) ∈ Set.Icc (deriv φ b) (deriv φ a) := ⟨le_of_lt hb_ge, le_of_lt ha_le⟩
      rcases hivt h0mem with ⟨z0, hz0_mem, hz0⟩
      let c1 := max a (z0 - r)
      let c2 := min b (z0 + r)
      have hac1 : a ≤ c1 := le_max_left _ _
      have hc1c2 : c1 ≤ c2 := by
        dsimp only [c1, c2]
        exact max_le (le_min hab (by linarith [hz0_mem.1])) (le_min (by linarith [hz0_mem.2]) (by linarith))
      have hc2b : c2 ≤ b := min_le_left _ _
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a c1 le_rfl hac1 (le_trans hc1c2 hc2b))
        (hint_sub c1 c2 hac1 hc1c2 hc2b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a c2 le_rfl (le_trans hac1 hc1c2) hc2b)
        (hint_sub c2 b (le_trans hac1 hc1c2) hc2b le_rfl)
      rw [← hsplit2, ← hsplit1]
      have hmid := htriv_sub c1 c2 hac1 hc1c2 hc2b
        (by linarith [le_max_right a (z0 - r), min_le_right b (z0 + r)])
      have hleft : ‖∫ x in a..c1, (g x : ℂ) * e (φ x)‖ ≤ 6 * M0 / Real.sqrt μ := by
        by_cases heq : a = c1
        · rw [← heq, intervalIntegral.integral_same, norm_zero]; positivity
        · have hc1_eq : c1 = z0 - r := by
            rcases max_cases a (z0 - r) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm heq
            · exact h
          apply hibp_sub a c1 le_rfl hac1 (le_trans hc1c2 hc2b)
          intro x hx
          have hstep := hφ'_step x z0 ⟨hx.1, le_trans hx.2 (le_trans hc1c2 hc2b)⟩ hz0_mem (by linarith [hx.2, hc1_eq])
          have hge : Real.sqrt μ ≤ deriv φ x := by nlinarith [hμr, hz0, hx.2, hc1_eq]
          rw [abs_of_nonneg (by linarith)]; exact hge
      have hright : ‖∫ x in c2..b, (g x : ℂ) * e (φ x)‖ ≤ 6 * M0 / Real.sqrt μ := by
        by_cases heq : c2 = b
        · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
        · have hc2_eq : c2 = z0 + r := by
            rcases min_cases b (z0 + r) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h heq
            · exact h
          apply hibp_sub c2 b (le_trans hac1 hc1c2) hc2b le_rfl
          intro x hx
          have hstep := hφ'_step z0 x hz0_mem ⟨le_trans (le_trans hac1 hc1c2) hx.1, hx.2⟩ (by linarith [hx.1, hc2_eq])
          have hle : deriv φ x ≤ -Real.sqrt μ := by nlinarith [hμr, hz0, hx.1, hc2_eq]
          rw [abs_of_nonpos (by linarith)]; linarith
      have htri1 := norm_add_le
        ((∫ x in a..c1, (g x : ℂ) * e (φ x)) + (∫ x in c1..c2, (g x : ℂ) * e (φ x)))
        (∫ x in c2..b, (g x : ℂ) * e (φ x))
      have htri2 := norm_add_le
        (∫ x in a..c1, (g x : ℂ) * e (φ x))
        (∫ x in c1..c2, (g x : ℂ) * e (φ x))
      have hsum : 6 * M0 / Real.sqrt μ + 2 * M0 / Real.sqrt μ + 6 * M0 / Real.sqrt μ = 14 * M0 / Real.sqrt μ := by ring
      linarith

end Conjectures.Cuts.RefuteSI13V2

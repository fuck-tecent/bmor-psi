import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ThetaGrowth
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow

/-!
# Fourier-Mellin identity and Mellin vertical decay via logarithmic IBP

Proves:
1. Complex Laplace-Mellin formula `∫_{Ioi 0} u^(z - 1) * exp(-a * u) du = a^(-z) * Γ(z)`
   for all `Re a > 0` and `Re z > 0`.
2. Fourier-Mellin identity for any `w : AngularWindowData J δ`:
   `mellin w.Hs z = 2 * (2π)^(-z) * Γ(z) * cos(π z / 2) * mellin w.g (1 - z)` (`0 < Re z < 1`),
   plus `mellin w.Hs 1 = 0`.
3. Logarithmic integration by parts `mellin f s = -(1 / s) * mellin (fun u => u * deriv f u) s`
   for smooth functions compactly supported in `(0, ∞)`, yielding rapid vertical decay
   for `mellin w.Hs` and explicit `v`-cutoff Mellin bounds.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped FourierTransform SchwartzMap

namespace GouQuadPrimes

/-- Complex Laplace-Mellin transform `mellin (exp(-a * ·)) z = a^(-z) * Γ(z)` for `Re a > 0, Re z > 0`. -/
theorem mellin_cexp_neg_mul_complex {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    mellin (fun u : ℝ => Complex.exp (-a * (u : ℂ))) z = a ^ (-z) * Complex.Gamma z := by
  let U : Set ℂ := { w : ℂ | 0 < w.re }
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hc
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    show 0 < (c₁ • x + c₂ • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · have : c₂ = 1 := by linarith
      rw [this]; linarith
    · nlinarith
  let F : ℂ → ℂ := fun w => ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-w * (u : ℂ))
  let G : ℂ → ℂ := fun w => w ^ (-z) * Complex.Gamma z
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Or.inl hw
    exact (((hasDerivAt_id w).cpow_const hslit (c := -z)).mul_const _).differentiableAt.differentiableWithinAt
  have hint_pos : ∀ {c : ℝ} {σ : ℝ}, 0 < c → 0 < σ →
      IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Real.exp (-c * u)) (Set.Ioi 0) volume :=
    fun hc hσ => integrableOn_Ioi_rpow_mul_exp hc hσ
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w₀ hw₀
    set δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := half_pos hw₀
    let bound : ℝ → ℝ := fun u => u ^ ((z.re + 1) - 1) * Real.exp (-δ * u)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := hint_pos hδ (by linarith)
    have hF_int : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * Complex.exp (-w₀ * (u : ℂ)))
        (Set.Ioi 0) volume := by
      refine (hint_pos hw₀ hz).mono' ?_ ?_
      · exact ((by fun_prop : Measurable _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
        have h1 : (z - 1).re = z.re - 1 := by simp
        have h2 : (-w₀ * (u : ℂ)).re = -w₀.re * u := by simp [Complex.mul_re]
        rw [h1, h2]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun w u => (u : ℂ) ^ (z - 1) * Complex.exp (-w * (u : ℂ)))
      (F' := fun w u => (u : ℂ) ^ (z - 1) * (-(u : ℂ) * Complex.exp (-w * (u : ℂ))))
      (Metric.ball_mem_nhds w₀ hδ)
      (Filter.Eventually.of_forall fun w => (by fun_prop : Measurable _).aestronglyMeasurable)
      hF_int ((by fun_prop : Measurable _).aestronglyMeasurable) ?_ hbound_int ?_).2.differentiableAt.differentiableWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu w hw => ?_)
      have hball : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwre : δ ≤ w.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (w - w₀)).trans hball.le)).1
        rw [Complex.sub_re] at h1
        change -(w₀.re / 2) ≤ w.re - w₀.re at h1
        change w₀.re / 2 ≤ w.re; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu,
        Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_exp]
      have h1 : (z - 1).re = z.re - 1 := by simp
      have h2 : (-w * (u : ℂ)).re = -w.re * u := by simp [Complex.mul_re]
      rw [h1, h2]
      have hpow : u ^ (z.re - 1) * u = u ^ ((z.re + 1) - 1) := by
        calc
          u ^ (z.re - 1) * u = u ^ (z.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ ((z.re - 1) + 1) := (Real.rpow_add hu _ _).symm
          _ = u ^ ((z.re + 1) - 1) := by congr 1; ring
      dsimp only [bound]
      rw [← mul_assoc, hpow]
      have hu_pos : 0 < u := hu
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg hu_pos.le _)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u _ w _ => ?_)
      have hlin : HasDerivAt (fun x : ℂ => -x * (u : ℂ)) (-(u : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (u : ℂ)
      have hexp := (hlin.cexp).const_mul ((u : ℂ) ^ (z - 1))
      convert hexp using 1; ring
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, h1V, hV_sub⟩ := hS
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let w : ℂ := ((1 + r / 2 : ℝ) : ℂ)
    have hw_ne : w ≠ 1 := by
      intro heq
      have := Complex.ofReal_eq_one.mp heq
      linarith
    have hw_ball : w ∈ Metric.ball (1 : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨w, hV_sub ⟨hball hw_ball, hw_ne⟩, ?_⟩
    have hc : 0 < 1 + r / 2 := by linarith
    have hm := mellin_cexp_neg_mul hc hz
    simpa only [F, G, w, mellin, smul_eq_mul] using hm
  have h1U : (1 : ℂ) ∈ U := by show (0 : ℝ) < (1 : ℂ).re; norm_num
  have heq := hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conv.isPreconnected h1U hfreq ha
  simpa only [F, G, mellin, smul_eq_mul] using heq

/-- Fourier-Mellin identity for an angular Schwartz window (`0 < Re z < 1`). -/
theorem angular_fourier_mellin {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    mellin (fun u : ℝ => w.Hs u) z =
      2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.Gamma z *
        Complex.cos (Real.pi * z / 2) * mellin (fun t : ℝ => w.g t) (1 - z) := by
  -- Express `w.Hs u = 2 ∫_{Ioi 0} cos(2π t u) * w.g t dt`
  have hHs_cos : ∀ u : ℝ, w.Hs u =
      2 * ∫ t in Set.Ioi (0 : ℝ), ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) * w.g t := by
    intro u
    have hfour : (𝓕 (w.g : ℝ → ℂ)) u = w.Hs u := by
      have := congrFun (SchwartzMap.fourier_coe w.g) u
      rw [← this, w.fourier_g]
    rw [← hfour, Real.fourier_real_eq_integral_exp_smul]
    have hint : Integrable (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t) := by
      refine w.g.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · have hc : Continuous (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
        exact (hc.smul w.g.continuous).aestronglyMeasurable
      · rw [smul_eq_mul, norm_mul, Complex.norm_exp]
        have hre : (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul]
    have hsplit : ∫ t : ℝ, Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t =
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t) +
        (∫ t in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t) := by
      have := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
      simpa [Set.compl_Ioi] using this.symm
    have hneg_side : ∫ t in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t := by
      rw [integral_Iic_zero_eq_Ioi_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [w.g_even t]; congr 3; ring
    have hint_pos := hint.integrableOn (s := Set.Ioi (0 : ℝ))
    have hint_neg : IntegrableOn (fun t : ℝ => Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) • w.g t)
        (Set.Ioi 0) volume := by
      refine (hint.comp_neg).integrableOn (s := Set.Ioi (0 : ℝ)) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [w.g_even t]; congr 3; ring
    rw [hsplit, hneg_side, ← integral_add hint_pos hint_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast; ring
  -- Regularized integral `I(ε) = ∫_{Ioi 0} u^(z - 1) e^(-ε u) Hs(u) du`
  let I : ℝ → ℂ := fun ε => ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) * w.Hs u
  have hI_lim1 : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 (mellin (fun u : ℝ => w.Hs u) z)) := by
    obtain ⟨M, hM⟩ := w.H_compact.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    set B : ℝ := (SchwartzMap.seminorm ℂ 0 0) w.Hs
    have hHs_bd : ∀ u : ℝ, ‖w.Hs u‖ ≤ B := fun u => by
      simpa [B] using SchwartzMap.le_seminorm ℂ 0 0 w.Hs u
    have hB_nn : 0 ≤ B := (norm_nonneg (w.Hs 0)).trans (hHs_bd 0)
    have hHs_zero : ∀ u : ℝ, R < u → w.Hs u = 0 := by
      intro u hu
      rw [w.Hs_eq]; simp only [Complex.ofReal_eq_zero]
      by_contra hne
      have hmem : u ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have h1 : M ≤ R := le_max_left M 1
      linarith [(abs_le.mp hmem).2]
    let dom : ℝ → ℝ := Set.indicator (Set.Ioc 0 R) (fun u => u ^ (z.re - 1) * B)
    have hdom_int : IntegrableOn dom (Set.Ioi 0) volume := by
      have hint_Ioc : IntegrableOn (fun u : ℝ => u ^ (z.re - 1) * B) (Set.Ioc 0 R) volume := by
        have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := z.re - 1) (by linarith)).1
        exact hr.mul_const B
      exact (hint_Ioc.integrable_indicator measurableSet_Ioc).integrableOn
    refine tendsto_integral_filter_of_dominated_convergence dom
      (Filter.Eventually.of_forall fun ε => ((by fun_prop : Measurable _)).aestronglyMeasurable)
      ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      by_cases huR : u ≤ R
      · have hmem : u ∈ Set.Ioc 0 R := ⟨hu, huR⟩
        simp only [dom, Set.indicator_of_mem hmem]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
        have hre1 : (z - 1).re = z.re - 1 := by simp
        have hre2 : (-(ε : ℂ) * (u : ℂ)).re = -ε * u := by simp
        rw [hre1, hre2]
        have hexp : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc
          u ^ (z.re - 1) * Real.exp (-ε * u) * ‖w.Hs u‖
            ≤ u ^ (z.re - 1) * 1 * B :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _)) (hHs_bd u) (norm_nonneg _) (by positivity)
          _ = u ^ (z.re - 1) * B := by ring
      · push Not at huR
        have h0 : w.Hs u = 0 := hHs_zero u huR
        rw [h0, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun x (hx : x ∈ Set.Ioc 0 R) => mul_nonneg (Real.rpow_nonneg hx.1.le _) hB_nn) u
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp : Tendsto (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (u : ℂ))) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun ε : ℝ => -(ε : ℂ) * (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).neg.mul_const (u : ℂ)
          simpa using this.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (u : ℂ))) (𝓝[>] 0) (𝓝 (Complex.exp 0)) :=
          (Complex.continuous_exp.tendsto 0).comp h1
        rwa [Complex.exp_zero] at h2
      simpa [mellin, smul_eq_mul] using ((tendsto_const_nhds.mul hexp).mul_const (w.Hs u))
  -- Exact evaluation of `I ε` for `ε > 0` by Fubini + `mellin_cexp_neg_mul_complex`
  have hI_eval : ∀ ε : ℝ, 0 < ε →
      I ε = Complex.Gamma z * ∫ t in Set.Ioi (0 : ℝ),
        (((ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z) +
         ((ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)) * w.g t := by
    intro ε hε
    have hint_u : IntegrableOn (fun u : ℝ => u ^ (z.re - 1) * Real.exp (-ε * u)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_rpow_mul_exp hε hz0
    let F : ℝ → ℝ → ℂ := fun u t =>
      (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) * (((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) * w.g t)
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hprod : Integrable (fun p : ℝ × ℝ => (p.1 ^ (z.re - 1) * Real.exp (-ε * p.1)) * ‖w.g p.2‖)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        hint_u.mul_prod w.g.integrable.norm.integrableOn
      refine hprod.mono' ?_ ?_
      · exact ((by fun_prop : Measurable (Function.uncurry F))).aestronglyMeasurable
      · have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
            0 < p.1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hprod_ae] with p hp
        dsimp [Function.uncurry, F]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp,
          Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre1 : (z - 1).re = z.re - 1 := by simp
        have hre2 : (-(ε : ℂ) * (p.1 : ℂ)).re = -ε * p.1 := by simp
        rw [hre1, hre2]
        have hcos : |Real.cos (2 * Real.pi * p.2 * p.1)| ≤ 1 := Real.abs_cos_le_one _
        calc
          p.1 ^ (z.re - 1) * Real.exp (-ε * p.1) * (|Real.cos (2 * Real.pi * p.2 * p.1)| * ‖w.g p.2‖)
            ≤ p.1 ^ (z.re - 1) * Real.exp (-ε * p.1) * (1 * ‖w.g p.2‖) := by gcongr
          _ = (p.1 ^ (z.re - 1) * Real.exp (-ε * p.1)) * ‖w.g p.2‖ := by ring
    have hI_rw : I ε = 2 * ∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), F u t := by
      dsimp only [I]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [hHs_cos u]
      have hmul : (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          (2 * ∫ t in Set.Ioi (0 : ℝ), ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) * w.g t) =
          2 * ∫ t in Set.Ioi (0 : ℝ), F u t := by
        dsimp only [F]
        rw [mul_left_comm, ← integral_const_mul]
      exact hmul
    rw [hI_rw, MeasureTheory.integral_integral_swap hF_int, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hpull : ∫ u in Set.Ioi (0 : ℝ), F u t =
        (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ)) * w.g t := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      dsimp only [F]; ring
    rw [hpull]
    let a1 : ℂ := (ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    let a2 : ℂ := (ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    have ha1 : 0 < a1.re := by simp [a1, hε]
    have ha2 : 0 < a2.re := by simp [a2, hε]
    have hm1 := mellin_cexp_neg_mul_complex ha1 hz0
    have hm2 := mellin_cexp_neg_mul_complex ha2 hz0
    have hint1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * Complex.exp (-a1 * (u : ℂ))) (Set.Ioi 0) volume := by
      refine hint_u.mono' (show Measurable (fun u : ℝ => (u : ℂ) ^ (z - 1) * Complex.exp (-a1 * (u : ℂ))) by fun_prop).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
      have h1 : (z - 1).re = z.re - 1 := by simp
      have h2 : (-a1 * (u : ℂ)).re = -ε * u := by simp [a1, Complex.mul_re]
      rw [h1, h2]
    have hint2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * Complex.exp (-a2 * (u : ℂ))) (Set.Ioi 0) volume := by
      refine hint_u.mono' (show Measurable (fun u : ℝ => (u : ℂ) ^ (z - 1) * Complex.exp (-a2 * (u : ℂ))) by fun_prop).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
      have h1 : (z - 1).re = z.re - 1 := by simp
      have h2 : (-a2 * (u : ℂ)).re = -ε * u := by simp [a2, Complex.mul_re]
      rw [h1, h2]
    have hcos_int : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
        ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) =
        ((1 / 2 : ℂ) * (a1 ^ (-z) * Complex.Gamma z + a2 ^ (-z) * Complex.Gamma z)) := by
      have hrew : ∀ u : ℝ, (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) =
          (1 / 2 : ℂ) * ((u : ℂ) ^ (z - 1) * Complex.exp (-a1 * (u : ℂ)) +
                         (u : ℂ) ^ (z - 1) * Complex.exp (-a2 * (u : ℂ))) := by
        intro u
        have hcos_eq : ((Real.cos (2 * Real.pi * t * u) : ℝ) : ℂ) =
            (Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) +
             Complex.exp (-(((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I))) / 2 := by
          rw [Complex.ofReal_cos, Complex.cos, neg_mul]
        have he1 : Complex.exp (-(ε : ℂ) * (u : ℂ)) * Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-a1 * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; simp only [a1]; push_cast; ring
        have he2 : Complex.exp (-(ε : ℂ) * (u : ℂ)) * Complex.exp (-(((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (-a2 * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; simp only [a2]; push_cast; ring
        rw [hcos_eq]
        have hdist : (u : ℂ) ^ (z - 1) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
            ((Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I) +
              Complex.exp (-(((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I))) / 2) =
            (1 / 2 : ℂ) * ((u : ℂ) ^ (z - 1) * (Complex.exp (-(ε : ℂ) * (u : ℂ)) * Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)) +
                           (u : ℂ) ^ (z - 1) * (Complex.exp (-(ε : ℂ) * (u : ℂ)) * Complex.exp (-(((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)))) := by ring
        rw [hdist, he1, he2]
      simp_rw [hrew]
      rw [integral_const_mul, integral_add hint1 hint2]
      have h1 : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-a1 * (u : ℂ))) =
          a1 ^ (-z) * Complex.Gamma z := by simpa only [mellin, smul_eq_mul] using hm1
      have h2 : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * Complex.exp (-a2 * (u : ℂ))) =
          a2 ^ (-z) * Complex.Gamma z := by simpa only [mellin, smul_eq_mul] using hm2
      rw [h1, h2]
    rw [hcos_int]
    dsimp only [a1, a2]; ring
  -- Take `ε → 0⁺` in the `t`-integral by DCT
  have hI_lim2 : Tendsto I (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.Gamma z *
        Complex.cos (Real.pi * z / 2) * mellin (fun t : ℝ => w.g t) (1 - z))) := by
    let C0 : ℝ := 2 * Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re)
    let domt : ℝ → ℝ := fun t => C0 * (t ^ (-z.re) * ‖w.g t‖)
    have hdomt_int : IntegrableOn domt (Set.Ioi 0) volume := by
      have h_core : IntegrableOn (fun t : ℝ => t ^ (-z.re) * ‖w.g t‖) (Set.Ioi 0) volume := by
        have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro ht; by_cases h1 : t ≤ 1; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
          · rintro (⟨ht, _⟩ | ht); exact ht; linarith
        rw [hsplit_set]
        refine IntegrableOn.union ?_ ?_
        · set Bg : ℝ := (SchwartzMap.seminorm ℂ 0 0) w.g
          have hIoc : IntegrableOn (fun t : ℝ => t ^ (-z.re) * Bg) (Set.Ioc 0 1) volume := by
            have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -z.re) (by linarith)).1
            exact hr.mul_const Bg
          refine hIoc.mono' ((by fun_prop : Measurable _)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by simpa [Bg] using SchwartzMap.le_seminorm ℂ 0 0 w.g t)
            (Real.rpow_nonneg ht.1.le _)
        · refine w.g.integrable.norm.integrableOn.mono' ((by fun_prop : Measurable _)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _))]
          have hpow : t ^ (-z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
          nlinarith [norm_nonneg (w.g t)]
      exact h_core.const_mul C0
    have hnorm_cpow_bd : ∀ (ε t : ℝ), 0 < ε → 0 < t →
        ‖((ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)‖ ≤
          Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) ∧
        ‖((ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)‖ ≤
          Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by
      intro ε t hε ht
      have hgen : ∀ sgn : ℝ, |sgn| = 1 →
          ‖((ε : ℂ) + ((sgn * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) ^ (-z)‖ ≤
            Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by
        intro sgn hsgn
        set a : ℂ := (ε : ℂ) + ((sgn * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I
        have ha_re : a.re = ε := by simp [a]
        have ha_im : a.im = sgn * (2 * Real.pi * t) := by simp [a]
        have ha_ne : a ≠ 0 := fun h => by have := congrArg Complex.re h; simp [ha_re] at this; linarith
        have ha_norm_ge : 2 * Real.pi * t ≤ ‖a‖ := by
          have h1 := Complex.abs_im_le_norm a
          rw [ha_im, abs_mul, hsgn, one_mul, abs_of_pos (by positivity)] at h1
          exact h1
        have harg : |a.arg| ≤ Real.pi / 2 :=
          Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [ha_re]; exact hε.le)
        rw [Complex.cpow_def_of_ne_zero ha_ne, Complex.norm_exp]
        have hre : (Complex.log a * -z).re = Real.log ‖a‖ * (-z.re) + z.im * a.arg := by
          simp [Complex.mul_re, Complex.log_re, Complex.log_im]; ring
        rw [hre, Real.exp_add, ← Real.rpow_def_of_pos (norm_pos_iff.mpr ha_ne)]
        have h1 : ‖a‖ ^ (-z.re) ≤ (2 * Real.pi * t) ^ (-z.re) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ha_norm_ge (by linarith)
        have h2 : Real.exp (z.im * a.arg) ≤ Real.exp (|z.im| * (Real.pi / 2)) := by
          apply Real.exp_le_exp.mpr
          calc
            z.im * a.arg ≤ |z.im * a.arg| := le_abs_self _
            _ = |z.im| * |a.arg| := abs_mul _ _
            _ ≤ |z.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
        rw [Real.mul_rpow (by positivity) ht.le] at h1
        calc
          ‖a‖ ^ (-z.re) * Real.exp (z.im * a.arg)
            ≤ ((2 * Real.pi) ^ (-z.re) * t ^ (-z.re)) * Real.exp (|z.im| * (Real.pi / 2)) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          _ = Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by ring
      constructor
      · have := hgen (-1) (by norm_num)
        convert this using 3; push_cast; ring
      · have := hgen 1 (by norm_num)
        convert this using 3; push_cast; ring
    have hint_lim : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        (((ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z) +
         ((ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)) * w.g t)
        (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          (2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.cos (Real.pi * z / 2)) *
            ((t : ℂ) ^ ((1 - z) - 1) * w.g t))) := by
      refine tendsto_integral_filter_of_dominated_convergence domt
        (Filter.Eventually.of_forall fun ε => ((by fun_prop : Measurable _)).aestronglyMeasurable)
        ?_ hdomt_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have ⟨hb1, hb2⟩ := hnorm_cpow_bd ε t hε ht
        rw [norm_mul]
        calc
          ‖((ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z) +
              ((ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)‖ * ‖w.g t‖
            ≤ (‖((ε : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)‖ +
               ‖((ε : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ^ (-z)‖) * ‖w.g t‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          _ ≤ (2 * Real.exp (|z.im| * (Real.pi / 2)) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re)) * ‖w.g t‖ := by
              nlinarith [norm_nonneg (w.g t)]
          _ = domt t := by dsimp [domt, C0]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        set r : ℝ := 2 * Real.pi * t
        have hr : 0 < r := by positivity
        have h1_slit : -((r : ℂ) * Complex.I) ∈ Complex.slitPlane :=
          Or.inr (by simp [hr.ne'])
        have h2_slit : ((r : ℂ) * Complex.I) ∈ Complex.slitPlane :=
          Or.inr (by simp [hr.ne'])
        have ht1 : Tendsto (fun ε : ℝ => ((ε : ℂ) - (r : ℂ) * Complex.I) ^ (-z)) (𝓝[>] 0)
            (𝓝 ((-((r : ℂ) * Complex.I)) ^ (-z))) := by
          have hsub : Tendsto (fun ε : ℝ => (ε : ℂ) - (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (-((r : ℂ) * Complex.I))) := by
            have h0 : Tendsto (fun ε : ℝ => (ε : ℂ) - (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((0 : ℂ) - (r : ℂ) * Complex.I)) :=
              ((Complex.continuous_ofReal.tendsto 0).sub_const ((r : ℂ) * Complex.I)).mono_left nhdsWithin_le_nhds
            simpa using h0
          have hcp : ContinuousAt (fun w : ℂ => w ^ (-z)) (-((r : ℂ) * Complex.I)) :=
            ContinuousAt.cpow continuousAt_id continuousAt_const h1_slit
          exact hcp.tendsto.comp hsub
        have ht2 : Tendsto (fun ε : ℝ => ((ε : ℂ) + (r : ℂ) * Complex.I) ^ (-z)) (𝓝[>] 0)
            (𝓝 (((r : ℂ) * Complex.I) ^ (-z))) := by
          have hadd : Tendsto (fun ε : ℝ => (ε : ℂ) + (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((r : ℂ) * Complex.I)) := by
            have h0 : Tendsto (fun ε : ℝ => (ε : ℂ) + (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((0 : ℂ) + (r : ℂ) * Complex.I)) :=
              ((Complex.continuous_ofReal.tendsto 0).add_const ((r : ℂ) * Complex.I)).mono_left nhdsWithin_le_nhds
            simpa using h0
          have hcp : ContinuousAt (fun w : ℂ => w ^ (-z)) ((r : ℂ) * Complex.I) :=
            ContinuousAt.cpow continuousAt_id continuousAt_const h2_slit
          exact hcp.tendsto.comp hadd
        have hsum_val : (-((r : ℂ) * Complex.I)) ^ (-z) + ((r : ℂ) * Complex.I) ^ (-z) =
            (2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.cos (Real.pi * z / 2)) * (t : ℂ) ^ ((1 - z) - 1) := by
          have hne_pos : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
          have hne_neg : -((r : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.mpr hne_pos
          have hlog_pos : Complex.log ((r : ℂ) * Complex.I) = (Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
            apply Complex.ext
            · simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hr.le]
            · simp [Complex.log_im, Complex.arg_real_mul _ hr, Complex.arg_I]
          have hlog_neg : Complex.log (-((r : ℂ) * Complex.I)) = (Real.log r : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
            have hrw : -((r : ℂ) * Complex.I) = (r : ℂ) * (-Complex.I) := by ring
            rw [hrw]
            apply Complex.ext
            · simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hr.le]
            · rw [Complex.log_im, Complex.arg_real_mul _ hr, Complex.arg_neg_I]
              simp
          have hr_cpow : (r : ℂ) ^ (-z) = ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * (t : ℂ) ^ ((1 - z) - 1) := by
            have hsub : (1 - z) - 1 = -z := by ring
            rw [hsub]
            dsimp only [r]
            rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le]
          rw [Complex.cpow_def_of_ne_zero hne_neg, Complex.cpow_def_of_ne_zero hne_pos,
            hlog_neg, hlog_pos, sub_mul, add_mul, Complex.exp_sub, Complex.exp_add]
          have hr_exp : Complex.exp ((Real.log r : ℂ) * -z) = (r : ℂ) ^ (-z) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.ofReal_log hr.le]
          rw [hr_exp, hr_cpow, Complex.cos]
          have he1 : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I * -z)) =
              Complex.exp ((Real.pi * z / 2) * Complex.I) := by congr 1; ring
          have he2 : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * -z) =
              Complex.exp (-(Real.pi * z / 2) * Complex.I) := by congr 1; ring
          rw [div_eq_mul_inv, ← Complex.exp_neg, he1, he2]
          ring
        have hlim := (ht1.add ht2).mul_const (w.g t)
        rw [hsum_val] at hlim
        simpa only [r, mul_assoc] using hlim
    have hlim_scaled := hint_lim.const_mul (Complex.Gamma z)
    rw [integral_const_mul] at hlim_scaled
    have htarget : Complex.Gamma z *
        ((2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.cos (Real.pi * z / 2)) *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 - z) - 1) * w.g t) =
        2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * Complex.Gamma z *
          Complex.cos (Real.pi * z / 2) * mellin (fun t : ℝ => w.g t) (1 - z) := by
      simp only [mellin, smul_eq_mul]; ring
    rw [htarget] at hlim_scaled
    refine hlim_scaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hI_eval ε hε).symm
  exact tendsto_nhds_unique hI_lim1 hI_lim2

/-- `mellin w.Hs 1 = 0`, cancelling the pole of `ζ(z)` at `z = 1`. -/
lemma mellin_Hs_one_eq_zero {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ) :
    mellin (fun u : ℝ => w.Hs u) 1 = 0 := by
  have hrew : mellin (fun u : ℝ => w.Hs u) 1 = ∫ u in Set.Ioi (0 : ℝ), Complex.ofRealCLM (w.H u) := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul, w.Hs_eq, Complex.ofRealCLM_apply]
  have hint : IntegrableOn w.H (Set.Ioi 0) volume :=
    (w.H_smooth.continuous.integrable_of_hasCompactSupport w.H_compact).integrableOn
  rw [hrew, Complex.ofRealCLM.integral_comp_comm hint, w.H_int_pos, map_zero]

/-- Euler logarithmic derivative `u ↦ u * f'(u)` used for Mellin IBP. -/
noncomputable def eulerDeriv (f : ℝ → ℂ) : ℝ → ℂ := fun u => (u : ℂ) * deriv f u

lemma eulerDeriv_contDiff {f : ℝ → ℂ} {n : ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (eulerDeriv f) :=
  (Complex.ofRealCLM.contDiff.of_le le_top).mul (ContDiff.deriv' hf)

lemma eulerDeriv_eq_zero_of_eq_zero_on {f : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (h0 : ∀ u ∈ s, f u = 0) : ∀ u ∈ s, eulerDeriv f u = 0 := by
  intro u hu
  have hderiv : deriv f u = 0 := by
    have hloc : f =ᶠ[𝓝 u] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hs.mem_nhds hu) h0
    rw [hloc.deriv_eq, deriv_const]
  simp [eulerDeriv, hderiv]

/-- Logarithmic integration by parts for Mellin transforms of smooth functions
compactly supported in `(0, ∞)`. -/
theorem mellin_ibp {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContDiff ℝ 1 f) (hsupp : ∀ u : ℝ, u ∉ Set.Ioo a b → f u = 0)
    {s : ℂ} (hs : s ≠ 0) :
    mellin f s = -(1 / s) * mellin (eulerDeriv f) s := by
  have h_eq_iv : ∀ g : ℝ → ℂ, (∀ u : ℝ, u ∉ Set.Ioo a b → g u = 0) →
      mellin g s = ∫ u in a..b, (u : ℂ) ^ (s - 1) * g u := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab.le]
    simp only [mellin, smul_eq_mul]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hmem : u ∈ Set.Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
    · have hg0 : g u = 0 := hg u hmem
      simp [Set.indicator, hg0]
  have hsupp_ed : ∀ u : ℝ, u ∉ Set.Ioo a b → eulerDeriv f u = 0 := by
    intro u hu
    have h0_left : ∀ x ∈ Set.Iio a, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.1)
    have h0_right : ∀ x ∈ Set.Ioi b, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.2)
    by_cases hlt : u < a
    · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Iio h0_left u hlt
    · by_cases hgt : b < u
      · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Ioi h0_right u hgt
      · have hbdry : u = a ∨ u = b := by
          push Not at hlt hgt
          rcases eq_or_lt_of_le hlt with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hgt with rfl | h2
            · exact Or.inr rfl
            · exact absurd ⟨h1, h2⟩ hu
        have hd0 : deriv f u = 0 := by
          have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
          rcases hbdry with rfl | rfl
          · have hlim : Tendsto (deriv f) (𝓝[<] u) (𝓝 (deriv f u)) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim0 : Tendsto (deriv f) (𝓝[<] u) (𝓝 0) :=
              tendsto_const_nhds.congr' (by
                filter_upwards [self_mem_nhdsWithin] with x hx
                have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                  Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) h0_left
                rw [hloc.deriv_eq, deriv_const])
            exact tendsto_nhds_unique hlim hlim0
          · have hlim : Tendsto (deriv f) (𝓝[>] u) (𝓝 (deriv f u)) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim0 : Tendsto (deriv f) (𝓝[>] u) (𝓝 0) :=
              tendsto_const_nhds.congr' (by
                filter_upwards [self_mem_nhdsWithin] with x hx
                have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) h0_right
                rw [hloc.deriv_eq, deriv_const])
            exact tendsto_nhds_unique hlim hlim0
        simp [eulerDeriv, hd0]
  rw [h_eq_iv f hsupp, h_eq_iv (eulerDeriv f) hsupp_ed]
  let F : ℝ → ℂ := fun u => (u : ℂ) ^ s * f u
  let F' : ℝ → ℂ := fun u => s * ((u : ℂ) ^ (s - 1) * f u) + (u : ℂ) ^ (s - 1) * eulerDeriv f u
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (F' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hu_slit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hu_pos])
    have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
      have h1 := ((hasDerivAt_id (u : ℂ)).cpow_const hu_slit (c := s)).comp_ofReal
      simpa using h1
    have hf_d : HasDerivAt f (deriv f u) u := (hf.differentiable (by simp) u).hasDerivAt
    have hmul := hpow.mul hf_d
    have hpow_eq : (u : ℂ) ^ s = (u : ℂ) ^ (s - 1) * (u : ℂ) := by
      calc
        (u : ℂ) ^ s = (u : ℂ) ^ ((s - 1) + 1) := by congr 1; ring
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (1 : ℂ) :=
            Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne')
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) := by rw [Complex.cpow_one]
    convert hmul using 1
    dsimp only [F', eulerDeriv]
    rw [hpow_eq]; ring
  have hcont_F' : ContinuousOn F' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
      (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
    exact (continuousOn_const.mul (hcpow.mul hf.continuous.continuousOn)).add
      (hcpow.mul ((Complex.continuous_ofReal.mul (hf.continuous_deriv le_rfl)).continuousOn))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_F'.intervalIntegrable
  have hFa : F a = 0 := by simp [F, hsupp a (by simp)]
  have hFb : F b = 0 := by simp [F, hsupp b (by simp)]
  rw [hFb, hFa, sub_zero] at hftc
  have hint1 : IntervalIntegrable (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * f u)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
      (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
    exact continuousOn_const.mul (hcpow.mul hf.continuous.continuousOn)
  have hint2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * eulerDeriv f u) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
      (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
    exact hcpow.mul ((Complex.continuous_ofReal.mul (hf.continuous_deriv le_rfl)).continuousOn)
  dsimp only [F'] at hftc
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hsol : s * (∫ u in a..b, (u : ℂ) ^ (s - 1) * f u) =
      -(∫ u in a..b, (u : ℂ) ^ (s - 1) * eulerDeriv f u) := by
    linear_combination hftc
  have := congrArg ((1 / s) * ·) hsol
  field_simp [hs] at this ⊢
  linear_combination this

/-- Iterated logarithmic IBP for smooth functions supported in `(a, b) ⊂ (0, ∞)`. -/
theorem mellin_ibp_iter {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ u : ℝ, u ∉ Set.Ioo a b → f u = 0)
    {s : ℂ} (hs : s ≠ 0) (N : ℕ) :
    mellin f s = (-(1 / s)) ^ N * mellin (eulerDeriv^[N] f) s := by
  induction N generalizing f with
  | zero => simp
  | succ k ih =>
    rw [mellin_ibp ha hab (hf.of_le (by simp)) hsupp hs]
    have hed_cd : ContDiff ℝ (⊤ : ℕ∞) (eulerDeriv f) := by
      have : (⊤ : ℕ∞) + 1 = (⊤ : ℕ∞) := by simp
      exact (Complex.ofRealCLM.contDiff.of_le le_top).mul (ContDiff.deriv' (by simpa using hf))
    have hed_supp : ∀ u : ℝ, u ∉ Set.Ioo a b → eulerDeriv f u = 0 := by
      intro u hu
      have h0_left : ∀ x ∈ Set.Iio a, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.1)
      have h0_right : ∀ x ∈ Set.Ioi b, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.2)
      by_cases hlt : u < a
      · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Iio h0_left u hlt
      · by_cases hgt : b < u
        · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Ioi h0_right u hgt
        · push Not at hlt hgt
          have hbdry : u = a ∨ u = b := by
            rcases eq_or_lt_of_le hlt with rfl | h1
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le hgt with rfl | h2
              · exact Or.inr rfl
              · exact absurd ⟨h1, h2⟩ hu
          have hd0 : deriv f u = 0 := by
            have hcont : Continuous (deriv f) := (hf.of_le (by simp)).continuous_deriv le_rfl
            rcases hbdry with rfl | rfl
            · exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                (tendsto_const_nhds.congr' (by
                  filter_upwards [self_mem_nhdsWithin] with x hx
                  have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) h0_left
                  rw [hloc.deriv_eq, deriv_const]))
            · exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                (tendsto_const_nhds.congr' (by
                  filter_upwards [self_mem_nhdsWithin] with x hx
                  have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) h0_right
                  rw [hloc.deriv_eq, deriv_const]))
          simp [eulerDeriv, hd0]
    rw [ih hed_cd hed_supp, Function.iterate_succ_apply, pow_succ', mul_assoc]

/-- Entire differentiability of the Mellin transform of a continuous function supported in `(a, b) ⊂ (0, ∞)`. -/
theorem mellin_differentiable_of_compact_pos {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : Continuous f) (hsupp : ∀ u : ℝ, u ∉ Set.Ioo a b → f u = 0) :
    Differentiable ℂ (fun s : ℂ => mellin f s) := by
  intro s₀
  have hrew : (fun s : ℂ => mellin f s) = fun s => ∫ u in Set.Ioc a b, (u : ℂ) ^ (s - 1) * f u := by
    ext s; simp only [mellin, smul_eq_mul]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hmem : u ∈ Set.Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
    · simp [Set.indicator, hsupp u hmem]
  rw [hrew]
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hbound_c : ∃ M : ℝ, ∀ s ∈ Metric.ball s₀ 1, ∀ u ∈ Set.Ioc a b,
      ‖(u : ℂ) ^ (s - 1) * Complex.log (u : ℂ) * f u‖ ≤ M := by
    let M0 : ℝ := max (a ^ (s₀.re - 2)) (max (a ^ s₀.re) (max (b ^ (s₀.re - 2)) (b ^ s₀.re))) *
      max (|Real.log a|) (|Real.log b|) * max Bf 0
    refine ⟨M0, fun s hs u hu => ?_⟩
    have hu_pos : 0 < u := lt_trans ha hu.1
    have hlt_ball : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hsre_lo : s₀.re - 1 ≤ s.re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hlt_ball.le)).1
      rw [Complex.sub_re] at h1; linarith
    have hsre_hi : s.re ≤ s₀.re + 1 := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hlt_ball.le)).2
      rw [Complex.sub_re] at h1; linarith
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre]
    have hupow : u ^ (s.re - 1) ≤ max (a ^ (s₀.re - 2)) (max (a ^ s₀.re) (max (b ^ (s₀.re - 2)) (b ^ s₀.re))) := by
      have hstep1 : u ^ (s.re - 1) ≤ max (a ^ (s.re - 1)) (b ^ (s.re - 1)) := by
        by_cases hsign : 0 ≤ s.re - 1
        · exact (Real.rpow_le_rpow hu_pos.le hu.2 hsign).trans (le_max_right _ _)
        · push Not at hsign
          exact (Real.rpow_le_rpow_of_nonpos ha hu.1.le hsign.le).trans (le_max_left _ _)
      refine hstep1.trans (max_le ?_ ?_)
      · by_cases ha1 : a ≤ 1
        · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)).trans (le_max_left _ _)
        · push Not at ha1
          exact (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith : s.re - 1 ≤ s₀.re)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
      · by_cases hb1 : b ≤ 1
        · exact (Real.rpow_le_rpow_of_exponent_ge (lt_trans ha hab) hb1 (by linarith : s₀.re - 2 ≤ s.re - 1)).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · push Not at hb1
          exact (Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith : s.re - 1 ≤ s₀.re)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hlog : ‖Complex.log (u : ℂ)‖ ≤ max (|Real.log a|) (|Real.log b|) := by
      rw [← Complex.ofReal_log hu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Real.log a ≤ Real.log u := Real.log_le_log ha hu.1.le
      have h2 : Real.log u ≤ Real.log b := Real.log_le_log hu_pos hu.2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log a), le_max_left (|Real.log a|) (|Real.log b|)]
      · linarith [le_abs_self (Real.log b), le_max_right (|Real.log a|) (|Real.log b|)]
    have hfbd : ‖f u‖ ≤ max Bf 0 := (hBf u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)
    calc
      u ^ (s.re - 1) * ‖Complex.log (u : ℂ)‖ * ‖f u‖
        ≤ max (a ^ (s₀.re - 2)) (max (a ^ s₀.re) (max (b ^ (s₀.re - 2)) (b ^ s₀.re))) *
            max (|Real.log a|) (|Real.log b|) * max Bf 0 := by gcongr
      _ = M0 := rfl
  obtain ⟨M, hM⟩ := hbound_c
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioc a b))
    (F := fun s u => (u : ℂ) ^ (s - 1) * f u)
    (F' := fun s u => (u : ℂ) ^ (s - 1) * Complex.log (u : ℂ) * f u)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s => ((by fun_prop : Measurable _)).aestronglyMeasurable)
    (by
      have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s₀ - 1)) (Set.Icc a b) := fun u hu =>
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
      exact ((hcpow.mul hf.continuousOn).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    ((by fun_prop : Measurable _)).aestronglyMeasurable
    (by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu s hs => hM s hs u hu))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu s _ => ?_)
      have hu_pos : 0 < u := lt_trans ha hu.1
      have h1 := ((hasDerivAt_id s).sub_const 1).const_cpow (c := (u : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
      simpa using h1.mul_const (f u))).2.differentiableAt

/-- Explicit Mellin norm bound from iterated logarithmic IBP for smooth functions supported in `(a, b) ⊂ (0, ∞)`. -/
theorem norm_mellin_le_of_compact_pos {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ u : ℝ, u ∉ Set.Ioo a b → f u = 0)
    (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin f s‖ ≤
      ‖s‖⁻¹ ^ N * max (a ^ (s.re - 1)) (b ^ (s.re - 1)) *
        ∫ u in Set.Ioc a b, ‖eulerDeriv^[N] f u‖ := by
  rw [mellin_ibp_iter ha hab hf hsupp hs N, norm_mul, norm_pow, norm_neg, one_div, norm_inv]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsuppN : ∀ u : ℝ, u ∉ Set.Ioo a b → eulerDeriv^[N] f u = 0 := by
    induction N generalizing f with
    | zero => exact hsupp
    | succ k ih =>
      have hed_cd : ContDiff ℝ (⊤ : ℕ∞) (eulerDeriv f) :=
        (Complex.ofRealCLM.contDiff.of_le le_top).mul (ContDiff.deriv' (by simpa using hf))
      have hed_supp : ∀ u : ℝ, u ∉ Set.Ioo a b → eulerDeriv f u = 0 := by
        intro u hu
        have h0_left : ∀ x ∈ Set.Iio a, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.1)
        have h0_right : ∀ x ∈ Set.Ioi b, f x = 0 := fun x hx => hsupp x (fun h => not_lt_of_gt hx h.2)
        by_cases hlt : u < a
        · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Iio h0_left u hlt
        · by_cases hgt : b < u
          · exact eulerDeriv_eq_zero_of_eq_zero_on isOpen_Ioi h0_right u hgt
          · push Not at hlt hgt
            have hbdry : u = a ∨ u = b := by
              rcases eq_or_lt_of_le hlt with rfl | h1
              · exact Or.inl rfl
              · rcases eq_or_lt_of_le hgt with rfl | h2
                · exact Or.inr rfl
                · exact absurd ⟨h1, h2⟩ hu
            have hd0 : deriv f u = 0 := by
              have hcont : Continuous (deriv f) := (hf.of_le (by simp)).continuous_deriv le_rfl
              rcases hbdry with rfl | rfl
              · exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                  (tendsto_const_nhds.congr' (by
                    filter_upwards [self_mem_nhdsWithin] with x hx
                    have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) h0_left
                    rw [hloc.deriv_eq, deriv_const]))
              · exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                  (tendsto_const_nhds.congr' (by
                    filter_upwards [self_mem_nhdsWithin] with x hx
                    have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) h0_right
                    rw [hloc.deriv_eq, deriv_const]))
            simp [eulerDeriv, hd0]
      intro u hu
      rw [Function.iterate_succ_apply]
      exact ih hed_cd hed_supp u hu
  have hm_eq : mellin (eulerDeriv^[N] f) s = ∫ u in Set.Ioc a b, (u : ℂ) ^ (s - 1) * eulerDeriv^[N] f u := by
    simp only [mellin, smul_eq_mul]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hmem : u ∈ Set.Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
    · simp [Set.indicator, hsuppN u hmem]
  rw [hm_eq, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcontN : Continuous (eulerDeriv^[N] f) := by
    have hcd : ∀ k (g : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (eulerDeriv^[k] g) := by
      intro k
      induction k with
      | zero => intro g hg; exact hg
      | succ k ih =>
        intro g hg
        rw [Function.iterate_succ_apply]
        exact ih _ ((Complex.ofRealCLM.contDiff.of_le le_top).mul (ContDiff.deriv' (by simpa using hg)))
    exact (hcd N f hf).continuous
  have hint_rhs : IntegrableOn (fun u : ℝ => max (a ^ (s.re - 1)) (b ^ (s.re - 1)) * ‖eulerDeriv^[N] f u‖)
      (Set.Ioc a b) volume :=
    ((hcontN.norm.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hint_lhs : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * eulerDeriv^[N] f u‖)
      (Set.Ioc a b) volume := by
    have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
      (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
    have hcont_l : ContinuousOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * eulerDeriv^[N] f u‖) (Set.Icc a b) :=
      (hcpow.mul hcontN.continuousOn).norm
    exact (hcont_l.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun u hu => ?_
  have hu_pos : 0 < u := lt_trans ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  have hre : (s - 1).re = s.re - 1 := by simp
  rw [hre]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hsign : 0 ≤ s.re - 1
  · exact (Real.rpow_le_rpow hu_pos.le hu.2 hsign).trans (le_max_right _ _)
  · push Not at hsign
    exact (Real.rpow_le_rpow_of_nonpos ha hu.1.le hsign.le).trans (le_max_left _ _)

/-- Positive-axis restriction of `w.Hs`: smooth on all of `ℝ` and supported in `(1 - δ, 1 + δ)`. -/
lemma mellin_Hs_pos_rep {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : AngularWindowData J δ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ u : ℝ, u ∉ Set.Ioo (1 - δ) (1 + δ) → f u = 0) ∧
      (∀ s : ℂ, mellin (fun u : ℝ => w.Hs u) s = mellin f s) := by
  let f : ℝ → ℂ := fun u => if 0 < u then w.Hs u else 0
  have ha : 0 < 1 - δ := by linarith
  have hsupp : ∀ u : ℝ, u ∉ Set.Ioo (1 - δ) (1 + δ) → f u = 0 := by
    intro u hu
    dsimp only [f]
    split_ifs with hpos
    · rw [w.Hs_eq]; simp only [Complex.ofReal_eq_zero]
      by_contra hne
      have hmem := w.H_supp u hne
      rw [abs_of_pos hpos] at hmem
      exact hu hmem
    · rfl
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : 0 < u
    · refine ((w.Hs.smooth ⊤).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with x (hx : 0 < x)
      simp [f, hx]
    · have hlt : u < 1 - δ := by linarith
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x (hx : x < 1 - δ)
      exact hsupp x (fun h => not_lt_of_gt hx h.1)
  refine ⟨f, hcd, hsupp, fun s => ?_⟩
  simp only [mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  simp [f, hu]

/-- Entire differentiability of `mellin w.Hs` when `0 < δ < 1`. -/
theorem mellin_Hs_differentiable {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : AngularWindowData J δ) :
    Differentiable ℂ (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) := by
  obtain ⟨f, hcd, hsupp, hmeq⟩ := mellin_Hs_pos_rep hδ0 hδ1 w
  have heq : (fun s : ℂ => mellin (fun u : ℝ => w.Hs u) s) = fun s => mellin f s := funext hmeq
  rw [heq]
  exact mellin_differentiable_of_compact_pos (by linarith) (by linarith) hcd.continuous hsupp

/-- Rapid vertical decay of `mellin w.Hs` on any vertical strip `σ₁ ≤ Re s ≤ σ₂`. -/
theorem mellin_Hs_rapid_decay {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : AngularWindowData J δ) (σ₁ σ₂ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖mellin (fun u : ℝ => w.Hs u) s‖ ≤ C / (1 + |s.im|) ^ N := by
  obtain ⟨f, hcd, hsupp, hmeq⟩ := mellin_Hs_pos_rep hδ0 hδ1 w
  have ha : 0 < 1 - δ := by linarith
  have hab : 1 - δ < 1 + δ := by linarith
  set I0 : ℝ := ∫ u in Set.Ioc (1 - δ) (1 + δ), ‖eulerDeriv^[0] f u‖
  set IN : ℝ := ∫ u in Set.Ioc (1 - δ) (1 + δ), ‖eulerDeriv^[N] f u‖
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
  have hIN_nn : 0 ≤ IN := setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
  let Mpow : ℝ := max ((1 - δ) ^ (σ₁ - 1)) (max ((1 - δ) ^ (σ₂ - 1)) (max ((1 + δ) ^ (σ₁ - 1)) ((1 + δ) ^ (σ₂ - 1))))
  have hMpow_pos : 0 < Mpow := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hpow_le : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      max ((1 - δ) ^ (s.re - 1)) ((1 + δ) ^ (s.re - 1)) ≤ Mpow := by
    intro s hs1 hs2
    refine max_le ?_ ?_
    · have ha1 : 1 - δ ≤ 1 := by linarith
      exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith : σ₁ - 1 ≤ s.re - 1)).trans (le_max_left _ _)
    · have hb1 : 1 ≤ 1 + δ := by linarith
      exact (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith : s.re - 1 ≤ σ₂ - 1)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let C : ℝ := 2 ^ N * Mpow * (I0 + IN + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun s hs1 hs2 => ?_⟩
  rw [hmeq s]
  by_cases him : |s.im| ≤ 1
  · have h1im : 1 + |s.im| ≤ 2 := by linarith
    have hpow_denom : (1 + |s.im|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) h1im N
    have hbd0 : ‖mellin f s‖ ≤ Mpow * I0 := by
      have hm_eq : mellin f s = ∫ u in Set.Ioc (1 - δ) (1 + δ), (u : ℂ) ^ (s - 1) * f u := by
        simp only [mellin, smul_eq_mul]
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext u
        by_cases hmem : u ∈ Set.Ioo (1 - δ) (1 + δ)
        · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
        · simp [Set.indicator, hsupp u hmem]
      rw [hm_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_rhs : IntegrableOn (fun u : ℝ => Mpow * ‖f u‖) (Set.Ioc (1 - δ) (1 + δ)) volume :=
        ((hcd.continuous.norm.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul Mpow
      have hint_lhs : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * f u‖) (Set.Ioc (1 - δ) (1 + δ)) volume := by
        have hcpow : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc (1 - δ) (1 + δ)) := fun u hu =>
          (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
            (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
        have hcont_l : ContinuousOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * f u‖) (Set.Icc (1 - δ) (1 + δ)) :=
          (hcpow.mul hcd.continuous.continuousOn).norm
        exact (hcont_l.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun u hu => by
        have hu_pos : 0 < u := lt_trans ha hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (s - 1).re = s.re - 1 := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine le_trans ?_ (hpow_le s hs1 hs2)
        by_cases hsign : 0 ≤ s.re - 1
        · exact (Real.rpow_le_rpow hu_pos.le hu.2 hsign).trans (le_max_right _ _)
        · push Not at hsign
          exact (Real.rpow_le_rpow_of_nonpos ha hu.1.le hsign.le).trans (le_max_left _ _)
      rw [integral_const_mul] at hmono
      simpa [I0] using hmono
    rw [le_div_iff₀ (by positivity)]
    calc
      ‖mellin f s‖ * (1 + |s.im|) ^ N ≤ (Mpow * I0) * 2 ^ N :=
        mul_le_mul hbd0 hpow_denom (by positivity) (by positivity)
      _ = 2 ^ N * Mpow * I0 := by ring
      _ ≤ 2 ^ N * Mpow * (I0 + IN + 1) := by nlinarith
  · push Not at him
    have hs_ne : s ≠ 0 := fun h => by rw [h] at him; simp at him; linarith
    have hs_ge : (1 + |s.im|) / 2 ≤ ‖s‖ := by
      have h1 := Complex.abs_im_le_norm s
      linarith
    have hinv_le : ‖s‖⁻¹ ≤ 2 / (1 + |s.im|) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.mpr hs_ne) (by positivity)]
      linarith
    have hbd := norm_mellin_le_of_compact_pos ha hab hcd hsupp N hs_ne
    have hpow_inv : ‖s‖⁻¹ ^ N ≤ 2 ^ N / (1 + |s.im|) ^ N := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hinv_le N
    calc
      ‖mellin f s‖ ≤ ‖s‖⁻¹ ^ N * max ((1 - δ) ^ (s.re - 1)) ((1 + δ) ^ (s.re - 1)) * IN := hbd
      _ ≤ (2 ^ N / (1 + |s.im|) ^ N) * Mpow * IN := by
          gcongr; exact hpow_le s hs1 hs2
      _ = (2 ^ N * Mpow * IN) / (1 + |s.im|) ^ N := by ring
      _ ≤ C / (1 + |s.im|) ^ N := by
          gcongr; dsimp [C]; nlinarith

end GouQuadPrimes

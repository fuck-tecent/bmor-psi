import Mathlib
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.RatiosMainTerms

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! #### Modular helpers for `Q_evaluation` (Propositions 4.2 & 5.3) -/

private def aOf (τ : ℝ) : ℂ := (1 / 16 : ℂ) + (τ : ℂ) * I

private def Wx (M : ℕ) (lam x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (x : ℂ) ^ (aOf p.1 + aOf p.2) * mellinW M lam (aOf p.1) * mellinW M lam (aOf p.2)

private def Fp (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I) *
    LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)

private def Mp (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  LeeMixed.D (aOf p.1 + aOf p.2) +
    (2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
      (t : ℂ) ^ (-(aOf p.1 + aOf p.2))

private lemma integrableOn_gFun_one_add_sq {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    IntegrableOn (fun v : ℝ => gFun h sgn v * (1 + v ^ 2)) (Set.Ioi 0) volume := by
  have hcont : Continuous (fun v : ℝ => gFun h sgn v * (1 + v ^ 2)) :=
    (continuous_gFun h sgn).mul ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add (continuous_id.pow 2))
  refine (integrable_inv_one_add_sq.const_mul 200).integrableOn.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn v) (by positivity))]
  have hg := gFun_le_quartic (h := h) hsgn v
  have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  calc gFun h sgn v * (1 + v ^ 2) ≤ (200 / (1 + v ^ 2) ^ 2) * (1 + v ^ 2) :=
        mul_le_mul_of_nonneg_right hg hpos.le
    _ = 200 * (1 + v ^ 2)⁻¹ := by field_simp [hpos.ne']

private lemma one_le_one_add_abs_sq_mul (a b : ℝ) :
    (1 : ℝ) ≤ (1 + |a|) ^ 2 * (1 + |b|) ^ 2 := by
  have ha : (1 : ℝ) ≤ (1 + |a|) ^ 2 := by nlinarith [abs_nonneg a]
  have hb : (1 : ℝ) ≤ (1 + |b|) ^ 2 := by nlinarith [abs_nonneg b]
  exact one_le_mul_of_one_le_of_one_le ha hb

private lemma one_add_abs_add_sq_le (a b : ℝ) :
    (1 + |a + b|) ^ 2 ≤ (1 + |a|) ^ 2 * (1 + |b|) ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  linarith

private lemma one_add_abs_sq_div_pow_le {M : ℕ} (hM4 : 4 ≤ M) (u : ℝ) :
    (1 + |u|) ^ 2 / (1 + |u|) ^ M ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have h4 : (1 + |u|) ^ 4 ≤ (1 + |u|) ^ M := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg u)) hM4
  have h1 : (1 + |u|) ^ 2 * (1 + u ^ 2) ≤ 2 * (1 + |u|) ^ M := by
    have h2 : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
    calc (1 + |u|) ^ 2 * (1 + u ^ 2) ≤ (1 + |u|) ^ 2 * (2 * (1 + |u|) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (1 + |u|) ^ 4 := by ring
      _ ≤ 2 * (1 + |u|) ^ M := by linarith
  rw [div_le_iff₀ (by positivity)]
  calc (1 + |u|) ^ 2 = (1 + |u|) ^ 2 * (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ (2 * (1 + |u|) ^ M) * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (1 + u ^ 2)⁻¹ * (1 + |u|) ^ M := by ring

private lemma norm_Wx_le {M : ℕ} {lam x C_M : ℝ} (hx0 : 0 < x) (hCM : 0 < C_M)
    (hbdM : ∀ s : ℂ, 1 / 16 ≤ s.re → s.re ≤ 1 / 16 → ‖mellinW M lam s‖ ≤ C_M / (1 + |s.im|) ^ M)
    (p : ℝ × ℝ) :
    ‖Wx M lam x p‖ ≤ x ^ (1 / 8 : ℝ) * (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2|) ^ M) := by
  unfold Wx
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (aOf p.1 + aOf p.2).re = 1 / 8 := by simp [aOf]; norm_num
  rw [hre]
  have hm1 := hbdM (aOf p.1) (by simp [aOf]) (by simp [aOf])
  have hm2 := hbdM (aOf p.2) (by simp [aOf]) (by simp [aOf])
  have him1 : (aOf p.1).im = p.1 := by simp [aOf]
  have him2 : (aOf p.2).im = p.2 := by simp [aOf]
  rw [him1] at hm1; rw [him2] at hm2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by positivity)) hm2 (norm_nonneg _) (by positivity)

private lemma continuous_Wx {M : ℕ} (hM1 : 1 ≤ M) {lam x : ℝ} (hlam1 : 1 < lam) (hx0 : 0 < x) :
    Continuous (Wx M lam x) := by
  have ha1 : Continuous (fun p : ℝ × ℝ => aOf p.1) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have ha2 : Continuous (fun p : ℝ × ℝ => aOf p.2) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (((ha1.add ha2).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).mul
    ((differentiable_mellinW hM1 hlam1).continuous.comp ha1)).mul
    ((differentiable_mellinW hM1 hlam1).continuous.comp ha2)

private lemma joint_integrable_F {h M : ℕ} (hM3 : 3 ≤ M) {lam sgn x : ℝ}
    (hlam1 : 1 < lam) (hsgn : |sgn| ≤ 1) (hx0 : 0 < x) :
    let T : ℝ := 2 * Real.pi * x
    Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
      (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Fp p t))
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
  intro T
  have hM1 : 1 ≤ M := by omega
  have hT0 : 0 < T := by positivity
  have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam1 (1 / 16) (1 / 16)
  have hgt : Integrable (fun t : ℝ => gFun h sgn (t / T) * (1 + t ^ 2)) (volume.restrict (Set.Ioi 0)) := by
    have hsc := (integrableOn_Ioi_comp_mul_left_iff
      (fun v : ℝ => gFun h sgn v * (1 + v ^ 2)) (c := 0) (inv_pos.mpr hT0)).mpr
      (by simpa [mul_zero] using integrableOn_gFun_one_add_sq (h := h) hsgn)
    refine (hsc.const_mul (1 + T ^ 2)).mono'
      (((continuous_gFun h sgn).comp (continuous_id.div_const T)).mul
        ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add (continuous_id.pow 2))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn _) (by positivity)), div_eq_inv_mul]
    have h1 : 1 + t ^ 2 ≤ (1 + T ^ 2) * (1 + (T⁻¹ * t) ^ 2) := by
      have ht2 : t ^ 2 = T ^ 2 * (T⁻¹ * t) ^ 2 := by field_simp [hT0.ne']
      nlinarith [sq_nonneg (T⁻¹ * t), sq_nonneg T]
    calc gFun h sgn (T⁻¹ * t) * (1 + t ^ 2)
        ≤ gFun h sgn (T⁻¹ * t) * ((1 + T ^ 2) * (1 + (T⁻¹ * t) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (gFun_nonneg hsgn _)
      _ = (1 + T ^ 2) * (gFun h sgn (T⁻¹ * t) * (1 + (T⁻¹ * t) ^ 2)) := by ring
  have hdom_p : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  set B_F : ℝ := 16 * (C_LD * (2 / Real.log 2)) ^ 2 * x ^ (1 / 8 : ℝ) * C_M ^ 2
  have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (B_F * (gFun h sgn (q.1 / T) * (1 + q.1 ^ 2))) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
    (hgt.const_mul B_F).mul_prod hdom_p
  have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      (gFun h sgn (q.1 / T) : ℂ) * (Wx M lam x q.2 * Fp q.2 q.1)) := by
    have hg : Continuous (fun q : ℝ × (ℝ × ℝ) => (gFun h sgn (q.1 / T) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_fst.div_const T))
    have hWx : Continuous (fun q : ℝ × (ℝ × ℝ) => Wx M lam x q.2) :=
      (continuous_Wx hM1 hlam1 hx0).comp continuous_snd
    have hld : ∀ w : ℂ, LeeMixed.LD w = logDeriv riemannZeta w := fun w => (logDeriv_apply riemannZeta w).symm
    have hFp : Continuous (fun q : ℝ × (ℝ × ℝ) => Fp q.2 q.1) := by
      have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I)) := by
        have hl : Continuous (fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I) :=
          (continuous_const.add (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const))).add
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
        rw [continuous_iff_continuousAt]; intro q
        have hre : ((1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I).re = 9 / 16 := by simp [aOf]; norm_num
        have hne : (1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I ≠ 1 := by
          intro h; rw [h, Complex.one_re] at hre; norm_num at hre
        simp_rw [hld]
        exact ContinuousAt.comp (f := fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I)
          (g := logDeriv riemannZeta) (analyticAt_logDeriv_riemannZeta (by linarith) hne).continuousAt hl.continuousAt
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I)) := by
        have hl : Continuous (fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I) :=
          (continuous_const.add (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const))).sub
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
        rw [continuous_iff_continuousAt]; intro q
        have hre : ((1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I).re = 9 / 16 := by simp [aOf]; norm_num
        have hne : (1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I ≠ 1 := by
          intro h; rw [h, Complex.one_re] at hre; norm_num at hre
        simp_rw [hld]
        exact ContinuousAt.comp (f := fun q : ℝ × (ℝ × ℝ) => (1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I)
          (g := logDeriv riemannZeta) (analyticAt_logDeriv_riemannZeta (by linarith) hne).continuousAt hl.continuousAt
      exact h1.mul h2
    exact hg.mul (hWx.mul hFp)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  have hmeas_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume) =
      (volume.prod (volume.prod volume)).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
    rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.restrict_univ]
  rw [hmeas_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
  have ht0 : 0 < q.1 := hq.1
  change ‖(gFun h sgn (q.1 / T) : ℂ) * (Wx M lam x q.2 * Fp q.2 q.1)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _)]
  have hW_bd := norm_Wx_le hx0 hCM hbdM q.2
  have hld_bd (u : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf u + s * (q.1 : ℂ) * I)‖ ≤
        C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |u|) := by
    have hre : ((1 / 2 : ℂ) + aOf u + s * (q.1 : ℂ) * I).re = 9 / 16 := by simp [aOf]; norm_num
    have him : ((1 / 2 : ℂ) + aOf u + s * (q.1 : ℂ) * I).im = u + s * q.1 := by simp [aOf]
    have h0 := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths hre
    rw [logDeriv_apply, him] at h0
    have hsabs : |s * q.1| = q.1 := by
      rw [abs_mul, abs_of_pos ht0]; rcases hs with rfl | rfl <;> norm_num
    have hlog : Real.log (2 + |u + s * q.1|) ≤ (2 / Real.log 2) * (1 + q.1) * (1 + |u|) := by
      have h1 := log_two_add_abs_add_le (s * q.1) u
      rw [add_comm (s * q.1) u, hsabs] at h1
      have h2 := log_two_add_le_one_add ht0.le
      have h3 := log_two_add_le_one_add (abs_nonneg u)
      have hnn : 0 ≤ Real.log (2 + |u|) := Real.log_nonneg (by linarith [abs_nonneg u])
      calc Real.log (2 + |u + s * q.1|) ≤ (2 / Real.log 2) * Real.log (2 + q.1) * Real.log (2 + |u|) := h1
        _ ≤ (2 / Real.log 2) * (1 + q.1) * (1 + |u|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 hnn (by positivity)
    exact h0.trans (by
      calc C_LD * Real.log (2 + |u + s * q.1|) ≤ C_LD * ((2 / Real.log 2) * (1 + q.1) * (1 + |u|)) :=
            mul_le_mul_of_nonneg_left hlog C_LD_pos.le
        _ = C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |u|) := by ring)
  have hF_bd : ‖Fp q.2 q.1‖ ≤ (C_LD * (2 / Real.log 2)) ^ 2 * (2 * (1 + q.1 ^ 2)) * ((1 + |q.2.1|) * (1 + |q.2.2|)) := by
    unfold Fp
    rw [norm_mul]
    have h1 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I)‖ ≤
        C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |q.2.1|) := by
      simpa using hld_bd q.2.1 1 (Or.inl rfl)
    have h2 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I)‖ ≤
        C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |q.2.2|) := by
      simpa [sub_eq_add_neg] using hld_bd q.2.2 (-1) (Or.inr rfl)
    have hsq : (1 + q.1) ^ 2 ≤ 2 * (1 + q.1 ^ 2) := by nlinarith [sq_nonneg (q.1 - 1)]
    calc ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.1 + (q.1 : ℂ) * I)‖ *
          ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf q.2.2 - (q.1 : ℂ) * I)‖
        ≤ (C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |q.2.1|)) *
            (C_LD * (2 / Real.log 2) * (1 + q.1) * (1 + |q.2.2|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by have := C_LD_pos; positivity)
      _ = (C_LD * (2 / Real.log 2)) ^ 2 * (1 + q.1) ^ 2 * ((1 + |q.2.1|) * (1 + |q.2.2|)) := by ring
      _ ≤ (C_LD * (2 / Real.log 2)) ^ 2 * (2 * (1 + q.1 ^ 2)) * ((1 + |q.2.1|) * (1 + |q.2.2|)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
  have hdec1 := one_add_abs_div_pow_le hM3 q.2.1
  have hdec2 := one_add_abs_div_pow_le hM3 q.2.2
  have hWF : ‖Wx M lam x q.2‖ * ‖Fp q.2 q.1‖ ≤ B_F * (1 + q.1 ^ 2) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by
    have h1 := mul_le_mul hW_bd hF_bd (norm_nonneg _) (by positivity)
    have h2 : (x ^ (1 / 8 : ℝ) * (C_M / (1 + |q.2.1|) ^ M) * (C_M / (1 + |q.2.2|) ^ M)) *
          ((C_LD * (2 / Real.log 2)) ^ 2 * (2 * (1 + q.1 ^ 2)) * ((1 + |q.2.1|) * (1 + |q.2.2|))) =
        (2 * (C_LD * (2 / Real.log 2)) ^ 2 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (1 + q.1 ^ 2)) *
          (((1 + |q.2.1|) / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) / (1 + |q.2.2|) ^ M)) := by ring
    have h3 : ((1 + |q.2.1|) / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) / (1 + |q.2.2|) ^ M) ≤
        (2 * (1 + q.2.1 ^ 2)⁻¹) * (2 * (1 + q.2.2 ^ 2)⁻¹) :=
      mul_le_mul hdec1 hdec2 (by positivity) (by positivity)
    calc ‖Wx M lam x q.2‖ * ‖Fp q.2 q.1‖
        ≤ (2 * (C_LD * (2 / Real.log 2)) ^ 2 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (1 + q.1 ^ 2)) *
            (((1 + |q.2.1|) / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) / (1 + |q.2.2|) ^ M)) := by linarith
      _ ≤ (2 * (C_LD * (2 / Real.log 2)) ^ 2 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (1 + q.1 ^ 2)) *
            ((2 * (1 + q.2.1 ^ 2)⁻¹) * (2 * (1 + q.2.2 ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ B_F * (1 + q.1 ^ 2) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by
          dsimp only [B_F]
          have hnn : 0 ≤ (C_LD * (2 / Real.log 2)) ^ 2 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (1 + q.1 ^ 2) *
              ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by positivity
          linarith
  calc gFun h sgn (q.1 / T) * (‖Wx M lam x q.2‖ * ‖Fp q.2 q.1‖)
      ≤ gFun h sgn (q.1 / T) * (B_F * (1 + q.1 ^ 2) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hWF (gFun_nonneg hsgn _)
    _ = B_F * (gFun h sgn (q.1 / T) * (1 + q.1 ^ 2)) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by ring

private lemma joint_integrable_M {h M : ℕ} (hM4 : 4 ≤ M) {lam sgn x : ℝ}
    (hlam1 : 1 < lam) (hsgn : |sgn| ≤ 1) (hx0 : 0 < x) :
    let T : ℝ := 2 * Real.pi * x
    Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
      (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t))
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
  intro T
  have hM1 : 1 ≤ M := by omega
  have hT0 : 0 < T := by positivity
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam1 (1 / 16) (1 / 16)
  obtain ⟨C_C0, hCC0, hbdC0⟩ := norm_C0fun_re_one_eighth
  set M_D : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖
  have hMD_nn : 0 ≤ M_D := tsum_nonneg fun _ => norm_nonneg _
  have hgt1 : Integrable (fun t : ℝ => gFun h sgn (t / T)) (volume.restrict (Set.Ioi 0)) := by
    have := (integrable_gFun (h := h) hsgn).comp_mul_left' (inv_ne_zero hT0.ne')
    exact (by simpa [div_eq_inv_mul] using this : Integrable (fun t : ℝ => gFun h sgn (t / T)) volume).integrableOn
  have hgt2 : Integrable (fun t : ℝ => gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ))) (volume.restrict (Set.Ioi 0)) := by
    have hsc := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => gFun h sgn u * u ^ (-(1 / 8 : ℝ))) (c := 0) (inv_pos.mpr hT0)).mpr
      (by simpa [mul_zero] using integrableOn_gFun_rpow_neg_eighth (h := h) hsgn)
    refine (hsc.const_mul (T ^ (-(1 / 8 : ℝ)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hdiv : t / T = T⁻¹ * t := by ring
    rw [hdiv, Real.mul_rpow (inv_pos.mpr hT0).le ht0.le, Real.inv_rpow hT0.le]
    have hcancel : T ^ (-(1 / 8 : ℝ)) * (T ^ (-(1 / 8 : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne'
    linear_combination (gFun h sgn (T⁻¹ * t) * t ^ (-(1 / 8 : ℝ))) * hcancel
  have hdom_p : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  set B_M : ℝ := 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0)
  have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (B_M * (gFun h sgn (q.1 / T) + gFun h sgn (q.1 / T) * q.1 ^ (-(1 / 8 : ℝ)))) *
        ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
    ((hgt1.add hgt2).const_mul B_M).mul_prod hdom_p
  have hmeas_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume) =
      (volume.prod (volume.prod volume)).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
    rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.restrict_univ]
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (gFun h sgn (q.1 / T) : ℂ) * (Wx M lam x q.2 * Mp q.2 q.1))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
    have hg : Continuous (fun q : ℝ × (ℝ × ℝ) => (gFun h sgn (q.1 / T) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_fst.div_const T))
    have hWx : Continuous (fun q : ℝ × (ℝ × ℝ) => Wx M lam x q.2) :=
      (continuous_Wx hM1 hlam1 hx0).comp continuous_snd
    have hD_c : Continuous (fun q : ℝ × (ℝ × ℝ) => LeeMixed.D (aOf q.2.1 + aOf q.2.2)) := by
      have heq : (fun q : ℝ × (ℝ × ℝ) => LeeMixed.D (aOf q.2.1 + aOf q.2.2)) =
          fun q => LeeMixed.D ((1 / 8 : ℂ) + ((q.2.1 + q.2.2 : ℝ) : ℂ) * I) := by
        ext q; congr 1; unfold aOf; push_cast; ring
      rw [heq]
      exact continuous_LeeMixed_D_line.comp ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))
    have hC0_c : Continuous (fun q : ℝ × (ℝ × ℝ) => (2 * (Real.pi : ℂ)) ^ (aOf q.2.1 + aOf q.2.2) * C0fun (aOf q.2.1 + aOf q.2.2)) := by
      have hsum : Continuous (fun q : ℝ × (ℝ × ℝ) => aOf q.2.1 + aOf q.2.2) :=
        (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const)).add
          (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => (2 * (Real.pi : ℂ)) ^ (aOf q.2.1 + aOf q.2.2)) :=
        hsum.const_cpow (Or.inl (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => C0fun (aOf q.2.1 + aOf q.2.2)) := by
        have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) => riemannZeta (1 + (aOf q.2.1 + aOf q.2.2))) := by
          rw [continuous_iff_continuousAt]; intro q
          have hne : 1 + (aOf q.2.1 + aOf q.2.2) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp [aOf] at this
          exact ContinuousAt.comp (f := fun q : ℝ × (ℝ × ℝ) => 1 + (aOf q.2.1 + aOf q.2.2))
            (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt (continuous_const.add hsum).continuousAt
        have hc2 : Continuous (fun q : ℝ × (ℝ × ℝ) => riemannZeta (1 - (aOf q.2.1 + aOf q.2.2))) := by
          rw [continuous_iff_continuousAt]; intro q
          have hne : 1 - (aOf q.2.1 + aOf q.2.2) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp [aOf] at this
          exact ContinuousAt.comp (f := fun q : ℝ × (ℝ × ℝ) => 1 - (aOf q.2.1 + aOf q.2.2))
            (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt (continuous_const.sub hsum).continuousAt
        have hc3 : Continuous (fun q : ℝ × (ℝ × ℝ) => A0fun (aOf q.2.1 + aOf q.2.2)) :=
          differentiableOn_A0fun.continuousOn.comp_continuous hsum (fun q => by simp [aOf])
        exact (hc1.mul hc2).mul hc3
      exact h1.mul h2
    have htpow : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (q.1 : ℂ) ^ (-(aOf q.2.1 + aOf q.2.2)))
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
      intro q hq
      have ht0 : 0 < q.1 := hq.1
      have h1 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) => (r.1 : ℂ)) q :=
        Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt
      have h2 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) => -(aOf r.2.1 + aOf r.2.2)) q :=
        ((continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const)).add
          (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const))).neg.continuousAt
      exact (h1.cpow h2 (Or.inl (by simp [ht0]))).continuousWithinAt
    exact hg.continuousOn.mul (hWx.continuousOn.mul (hD_c.continuousOn.add (hC0_c.continuousOn.mul htpow)))
  refine hdom.mono' (by rw [hmeas_eq]; exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)) ?_
  rw [hmeas_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
  have ht0 : 0 < q.1 := hq.1
  change ‖(gFun h sgn (q.1 / T) : ℂ) * (Wx M lam x q.2 * Mp q.2 q.1)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _)]
  have hre : (aOf q.2.1 + aOf q.2.2).re = 1 / 8 := by simp [aOf]; norm_num
  have him : (aOf q.2.1 + aOf q.2.2).im = q.2.1 + q.2.2 := by simp [aOf]
  have hW_bd := norm_Wx_le hx0 hCM hbdM q.2
  have hM_bd : ‖Mp q.2 q.1‖ ≤ (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) *
      ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) := by
    unfold Mp
    have h1 : ‖LeeMixed.D (aOf q.2.1 + aOf q.2.2)‖ ≤ M_D := norm_LeeMixed_D_le (by rw [hre])
    have h2 : ‖(2 * (Real.pi : ℂ)) ^ (aOf q.2.1 + aOf q.2.2) * C0fun (aOf q.2.1 + aOf q.2.2) *
          (q.1 : ℂ) ^ (-(aOf q.2.1 + aOf q.2.2))‖ ≤
        (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)) * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) := by
      rw [norm_mul, norm_mul,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hre,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hre]
      have hC0 := hbdC0 (aOf q.2.1 + aOf q.2.2) hre
      rw [him] at hC0
      have htri : 1 + |q.2.1 + q.2.2| ≤ (1 + |q.2.1|) * (1 + |q.2.2|) := by
        have := abs_add_le q.2.1 q.2.2
        nlinarith [abs_nonneg q.2.1, abs_nonneg q.2.2]
      have hsq : (1 + |q.2.1 + q.2.2|) ^ 2 ≤ (1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 2
      have hC02 : ‖C0fun (aOf q.2.1 + aOf q.2.2)‖ ≤ C_C0 * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) :=
        hC0.trans (mul_le_mul_of_nonneg_left hsq hCC0.le)
      calc (2 * Real.pi) ^ (1 / 8 : ℝ) * ‖C0fun (aOf q.2.1 + aOf q.2.2)‖ * q.1 ^ (-(1 / 8 : ℝ))
          ≤ (2 * Real.pi) ^ (1 / 8 : ℝ) * (C_C0 * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2)) * q.1 ^ (-(1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC02 (by positivity)) (by positivity)
        _ = (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)) * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) := by ring
    have hge1 : (1 : ℝ) ≤ (1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2 := by
      have h1' : (1 : ℝ) ≤ (1 + |q.2.1|) ^ 2 := by nlinarith [abs_nonneg q.2.1]
      have h2' : (1 : ℝ) ≤ (1 + |q.2.2|) ^ 2 := by nlinarith [abs_nonneg q.2.2]
      nlinarith
    calc ‖LeeMixed.D (aOf q.2.1 + aOf q.2.2) + (2 * (Real.pi : ℂ)) ^ (aOf q.2.1 + aOf q.2.2) *
            C0fun (aOf q.2.1 + aOf q.2.2) * (q.1 : ℂ) ^ (-(aOf q.2.1 + aOf q.2.2))‖
        ≤ ‖LeeMixed.D (aOf q.2.1 + aOf q.2.2)‖ +
            ‖(2 * (Real.pi : ℂ)) ^ (aOf q.2.1 + aOf q.2.2) * C0fun (aOf q.2.1 + aOf q.2.2) *
              (q.1 : ℂ) ^ (-(aOf q.2.1 + aOf q.2.2))‖ := norm_add_le _ _
      _ ≤ M_D * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) +
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)) * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) :=
          (add_le_add (by nlinarith) h2)
      _ = (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) *
            ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2) := by ring
  have hWM : ‖Wx M lam x q.2‖ * ‖Mp q.2 q.1‖ ≤
      4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) *
        ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by
    have h1 := mul_le_mul hW_bd hM_bd (norm_nonneg _) (by positivity)
    have h2 : (x ^ (1 / 8 : ℝ) * (C_M / (1 + |q.2.1|) ^ M) * (C_M / (1 + |q.2.2|) ^ M)) *
          ((M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) * ((1 + |q.2.1|) ^ 2 * (1 + |q.2.2|) ^ 2)) =
        (x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)))) *
          (((1 + |q.2.1|) ^ 2 / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) ^ 2 / (1 + |q.2.2|) ^ M)) := by ring
    have h3 : ((1 + |q.2.1|) ^ 2 / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) ^ 2 / (1 + |q.2.2|) ^ M) ≤
        (2 * (1 + q.2.1 ^ 2)⁻¹) * (2 * (1 + q.2.2 ^ 2)⁻¹) :=
      mul_le_mul (one_add_abs_sq_div_pow_le hM4 q.2.1) (one_add_abs_sq_div_pow_le hM4 q.2.2) (by positivity) (by positivity)
    calc ‖Wx M lam x q.2‖ * ‖Mp q.2 q.1‖
        ≤ (x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)))) *
            (((1 + |q.2.1|) ^ 2 / (1 + |q.2.1|) ^ M) * ((1 + |q.2.2|) ^ 2 / (1 + |q.2.2|) ^ M)) := by linarith
      _ ≤ (x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)))) *
            ((2 * (1 + q.2.1 ^ 2)⁻¹) * (2 * (1 + q.2.2 ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) *
            ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by ring
  have hg_sum : gFun h sgn (q.1 / T) * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) ≤
      (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0) * (gFun h sgn (q.1 / T) + gFun h sgn (q.1 / T) * q.1 ^ (-(1 / 8 : ℝ))) := by
    have hg_nn := gFun_nonneg (h := h) hsgn (q.1 / T)
    have hq_nn : 0 ≤ q.1 ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg ht0.le _
    nlinarith [mul_nonneg hMD_nn (mul_nonneg hg_nn hq_nn),
      mul_nonneg (show 0 ≤ (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 by positivity) hg_nn]
  calc gFun h sgn (q.1 / T) * (‖Wx M lam x q.2‖ * ‖Mp q.2 q.1‖)
      ≤ gFun h sgn (q.1 / T) * (4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 *
          (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ))) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hWM (gFun_nonneg hsgn _)
    _ = 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 *
          (gFun h sgn (q.1 / T) * (M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * q.1 ^ (-(1 / 8 : ℝ)))) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by ring
    _ ≤ 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 *
          ((M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0) *
            (gFun h sgn (q.1 / T) + gFun h sgn (q.1 / T) * q.1 ^ (-(1 / 8 : ℝ)))) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_sum (by positivity)) (by positivity)
    _ = B_M * (gFun h sgn (q.1 / T) + gFun h sgn (q.1 / T) * q.1 ^ (-(1 / 8 : ℝ))) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by dsimp only [B_M]; ring

private lemma master_fubini_identity {h M : ℕ} (hh : 0 < h) (hM4 : 4 ≤ M)
    {lam sgn x : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) (hsgn : |sgn| ≤ 1) (hx0 : 0 < x) :
    let T : ℝ := 2 * Real.pi * x
    (((∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2) -
        (Dfun M lam x + sgn * T * S_even h * KWa h M lam) : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ,
        Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)) ∂(volume.prod volume) := by
  intro T
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hT0 : 0 < T := by positivity
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam1 (1 / 16) (1 / 16)
  set M_D : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖
  have hjoint_F := joint_integrable_F (h := h) hM3 hlam1 hsgn hx0
  have hjoint_M := joint_integrable_M (h := h) hM4 hlam1 hsgn hx0
  have hQ_cast : ((∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ,
        (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Fp p t)) ∂(volume.prod volume) := by
    have hio : ((∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
    rw [hio, ← MeasureTheory.integral_integral_swap hjoint_F, ← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Complex.ofReal_mul, Qfun_norm_sq_eq_double_integral hM3 hlam1 hx0 t, mul_left_comm]
    refine congrArg ((1 / (2 * (Real.pi : ℂ)) ^ 2) * ·) ?_
    have hslice : Integrable (fun p : ℝ × ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Fp p t))
        (volume.prod volume) := by
      have h1 : Integrable (fun τ₁ : ℝ =>
          LeeMixed.LD ((1 / 2 : ℂ) + aOf τ₁ + (t : ℂ) * I) * (x : ℂ) ^ (aOf τ₁) * mellinW M lam (aOf τ₁)) volume := by
        have hq := Qfun_integrable_tau hM3 hlam1 hx0 t
        refine hq.congr (Filter.Eventually.of_forall fun τ₁ => ?_)
        dsimp only
        have harg : (9 / 16 : ℂ) + ((t + τ₁ : ℝ) : ℂ) * I = (1 / 2 : ℂ) + aOf τ₁ + (t : ℂ) * I := by
          unfold aOf; push_cast; ring
        rw [harg, logDeriv_apply]; rfl
      have h2 : Integrable (fun τ₂ : ℝ =>
          LeeMixed.LD ((1 / 2 : ℂ) + aOf τ₂ - (t : ℂ) * I) * (x : ℂ) ^ (aOf τ₂) * mellinW M lam (aOf τ₂)) volume := by
        have hq := Qfun_integrable_tau hM3 hlam1 hx0 (-t)
        refine hq.congr (Filter.Eventually.of_forall fun τ₂ => ?_)
        dsimp only
        have harg : (9 / 16 : ℂ) + (((-t) + τ₂ : ℝ) : ℂ) * I = (1 / 2 : ℂ) + aOf τ₂ - (t : ℂ) * I := by
          unfold aOf; push_cast; ring
        rw [harg, logDeriv_apply]; rfl
      have hprod := (h1.mul_prod h2).const_mul (gFun h sgn (t / T) : ℂ)
      refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      unfold Wx Fp
      rw [Complex.cpow_add (aOf p.1) (aOf p.2) (Complex.ofReal_ne_zero.mpr hx0.ne')]; ring
    rw [MeasureTheory.integral_prod _ hslice, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₂ => ?_)
    dsimp only
    unfold Wx Fp aOf; ring
  have hM_cast : ((Dfun M lam x + sgn * T * S_even h * KWa h M lam : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ,
        (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t)) ∂(volume.prod volume) := by
    have hmt1 := first_main_term_eq hh hM3 hlam1 hsgn hx0
    have hmt2 := second_main_term_eq hh hM4 hlam1 hlam2 hsgn hx0
    have hM_split : ∀ p : ℝ × ℝ,
        ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t) =
          (T : ℂ) * Gfun h sgn 1 * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) +
          Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) := by
      intro p
      have h1 : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)))
          (Set.Ioi 0) volume := by
        have hg : Integrable (fun t : ℝ => gFun h sgn (t / T)) volume := by
          have := (integrable_gFun (h := h) hsgn).comp_mul_left' (inv_ne_zero hT0.ne')
          simpa [div_eq_inv_mul] using this
        exact ((Complex.ofRealCLM.integrable_comp hg).mul_const _).integrableOn
      have h2 : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2))))) (Set.Ioi 0) volume := by
        have hsc := (integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ => gFun h sgn u * u ^ (-(1 / 8 : ℝ))) (c := 0) (inv_pos.mpr hT0)).mpr
          (by simpa [mul_zero] using integrableOn_gFun_rpow_neg_eighth (h := h) hsgn)
        have hdom := hsc.const_mul (‖Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2))‖ * T ^ (-(1 / 8 : ℝ)))
        have hcont : ContinuousOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p *
              ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
                (t : ℂ) ^ (-(aOf p.1 + aOf p.2))))) (Set.Ioi 0) :=
          (Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_id.div_const T))).continuousOn.mul
            (continuousOn_const.mul (continuousOn_const.mul (fun t ht =>
              (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
                (Or.inl (by simp [show 0 < t from ht]))).continuousWithinAt)))
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hre : (aOf p.1 + aOf p.2).re = 1 / 8 := by simp [aOf]; norm_num
        have hrearr : (gFun h sgn (t / T) : ℂ) * (Wx M lam x p *
              ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
                (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) =
            (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2))) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2)) := by ring
        rw [hrearr, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hre,
          div_eq_inv_mul, Real.mul_rpow (inv_pos.mpr hT0).le ht0.le, Real.inv_rpow hT0.le]
        have hcancel : T ^ (-(1 / 8 : ℝ)) * (T ^ (-(1 / 8 : ℝ)))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne'
        have hmul_eq : ‖Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2))‖ *
              T ^ (-(1 / 8 : ℝ)) * (gFun h sgn (T⁻¹ * t) * ((T ^ (-(1 / 8 : ℝ)))⁻¹ * t ^ (-(1 / 8 : ℝ)))) =
            gFun h sgn (T⁻¹ * t) *
              ‖Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2))‖ *
              t ^ (-(1 / 8 : ℝ)) := by
          linear_combination (gFun h sgn (T⁻¹ * t) *
            ‖Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2))‖ *
            t ^ (-(1 / 8 : ℝ))) * hcancel
        rw [hmul_eq]
      have hrew : (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t)) =
          fun t => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) +
            (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) := by
        ext t; unfold Mp; ring
      have hscale : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) = (T : ℂ) * Gfun h sgn 1 := by
        have hsub := MeasureTheory.integral_comp_mul_left_Ioi
          (fun u : ℝ => (gFun h sgn (u / T) : ℂ)) (0 : ℝ) hT0
        simp only [mul_zero] at hsub
        have h1' : ∫ v in Set.Ioi (0 : ℝ), (gFun h sgn (T * v / T) : ℂ) = Gfun h sgn 1 := by
          unfold Gfun
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
          rw [mul_div_cancel_left₀ v hT0.ne']; simp
        rw [Complex.real_smul, h1'] at hsub
        have h2' := congrArg ((T : ℂ) * ·) hsub
        have hcancel : (T : ℂ) * ((T⁻¹ : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT0.ne')]
        rw [← mul_assoc, hcancel, one_mul] at h2'
        exact h2'.symm
      have hp1 : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) =
          (T : ℂ) * Gfun h sgn 1 * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) := by
        rw [integral_mul_const, hscale]
      have hp2 : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) =
          Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) := by
        rw [← integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; ring
      rw [hrew, integral_add h1 h2, hp1, hp2]
    have hint_p1 : Integrable (fun p : ℝ × ℝ => (T : ℂ) * Gfun h sgn 1 * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)))
        (volume.prod volume) := by
      have hdom_p : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) :=
        integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
      have hD_c : Continuous (fun p : ℝ × ℝ => LeeMixed.D (aOf p.1 + aOf p.2)) := by
        have heq : (fun p : ℝ × ℝ => LeeMixed.D (aOf p.1 + aOf p.2)) =
            fun p => LeeMixed.D ((1 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) := by
          ext p; congr 1; unfold aOf; push_cast; ring
        rw [heq]; exact continuous_LeeMixed_D_line.comp (continuous_fst.add continuous_snd)
      refine (hdom_p.const_mul (‖(T : ℂ) * Gfun h sgn 1‖ * (4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * M_D))).mono'
        (continuous_const.mul ((continuous_Wx hM1 hlam1 hx0).mul hD_c)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul ((T : ℂ) * Gfun h sgn 1), norm_mul (Wx M lam x p)]
      have hre : (aOf p.1 + aOf p.2).re = 1 / 8 := by simp [aOf]; norm_num
      have hD := norm_LeeMixed_D_le (by rw [hre])
      have hW : ‖Wx M lam x p‖ ≤ 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
        have hW0 := norm_Wx_le hx0 hCM hbdM p
        have hd (u : ℝ) : C_M / (1 + |u|) ^ M ≤ 2 * C_M * (1 + u ^ 2)⁻¹ := by
          have h1 := one_add_abs_div_pow_le hM3 u
          have hle : 1 / (1 + |u|) ^ M ≤ (1 + |u|) / (1 + |u|) ^ M :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg u)) (by positivity)
          calc C_M / (1 + |u|) ^ M = C_M * (1 / (1 + |u|) ^ M) := by ring
            _ ≤ C_M * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hle.trans h1) hCM.le
            _ = 2 * C_M * (1 + u ^ 2)⁻¹ := by ring
        calc ‖Wx M lam x p‖
            ≤ x ^ (1 / 8 : ℝ) * (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2|) ^ M) := hW0
          _ ≤ x ^ (1 / 8 : ℝ) * (2 * C_M * (1 + p.1 ^ 2)⁻¹) * (2 * C_M * (1 + p.2 ^ 2)⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hd p.1) (by positivity))
                (hd p.2) (by positivity) (by positivity)
          _ = 4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
      calc ‖(T : ℂ) * Gfun h sgn 1‖ * (‖Wx M lam x p‖ * ‖LeeMixed.D (aOf p.1 + aOf p.2)‖)
          ≤ ‖(T : ℂ) * Gfun h sgn 1‖ * ((4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) * M_D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hW hD (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = ‖(T : ℂ) * Gfun h sgn 1‖ * (4 * x ^ (1 / 8 : ℝ) * C_M ^ 2 * M_D) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
    have hint_pM : Integrable (fun p : ℝ × ℝ => ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t))
        (volume.prod volume) := hjoint_M.swap.integral_prod_left
    have hint_p2 : Integrable (fun p : ℝ × ℝ =>
          Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2))))) (volume.prod volume) := by
      have hsub : (fun p : ℝ × ℝ => Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2))))) =
          fun p => (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t)) -
            (T : ℂ) * Gfun h sgn 1 * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) := by
        ext p; rw [hM_split p]; ring
      rw [hsub]; exact hint_pM.sub hint_p1
    have hsum_int : ∫ p : ℝ × ℝ, (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t)) ∂(volume.prod volume) =
        (∫ p : ℝ × ℝ, (T : ℂ) * Gfun h sgn 1 * (Wx M lam x p * LeeMixed.D (aOf p.1 + aOf p.2)) ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
          ((2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
            (t : ℂ) ^ (-(aOf p.1 + aOf p.2)))) ∂(volume.prod volume)) := by
      simp_rw [hM_split]
      exact integral_add hint_p1 hint_p2
    rw [hsum_int, mul_add, MeasureTheory.integral_prod _ hint_p1, MeasureTheory.integral_prod _ hint_p2]
    have h1 : (1 / (2 * (Real.pi : ℂ)) ^ 2) *
          ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, (T : ℂ) * Gfun h sgn 1 * (Wx M lam x (τ₁, τ₂) * LeeMixed.D (aOf τ₁ + aOf τ₂)) =
        (Dfun M lam x : ℂ) := by
      simp_rw [integral_const_mul]
      rw [← hmt1]; unfold Wx aOf; dsimp only [T]; ring
    have h2 : (1 / (2 * (Real.pi : ℂ)) ^ 2) *
          ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, Wx M lam x (τ₁, τ₂) * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (aOf τ₁ + aOf τ₂) * C0fun (aOf τ₁ + aOf τ₂) *
              (t : ℂ) ^ (-(aOf τ₁ + aOf τ₂)))) =
        ((sgn * T * S_even h * KWa h M lam : ℝ) : ℂ) := by
      have hr : ((2 * Real.pi * x * sgn * S_even h * KWa h M lam : ℝ) : ℂ) =
          ((sgn * T * S_even h * KWa h M lam : ℝ) : ℂ) := by dsimp only [T]; push_cast; ring
      rw [← hr]
      simpa only [Wx, aOf] using hmt2
    rw [h1, h2]; push_cast; ring
  rw [Complex.ofReal_sub, hQ_cast, hM_cast, ← mul_sub]
  refine congrArg ((1 / (2 * (Real.pi : ℂ)) ^ 2) * ·) ?_
  have hFi : Integrable (fun p : ℝ × ℝ => ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Fp p t))
      (volume.prod volume) := hjoint_F.swap.integral_prod_left
  have hMi : Integrable (fun p : ℝ × ℝ => ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t))
      (volume.prod volume) := hjoint_M.swap.integral_prod_left
  rw [← integral_sub hFi hMi]
  refine integral_congr_ae ?_
  filter_upwards [hjoint_F.swap.prod_right_ae, hjoint_M.swap.prod_right_ae] with p hFp hMp
  change Integrable (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Fp p t)) (volume.restrict (Set.Ioi 0)) at hFp
  change Integrable (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (Wx M lam x p * Mp p t)) (volume.restrict (Set.Ioi 0)) at hMp
  rw [← integral_sub hFp hMp, ← integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; ring

set_option maxHeartbeats 400000 in
private lemma interior_error_bound {h M : ℕ} (hM4 : 4 ≤ M)
    {lam sgn x θ ε E_const C_M C_C0 : ℝ}
    (hsgn : |sgn| ≤ 1) (hx2 : 2 ≤ x) (hθ0 : 0 ≤ θ) (hε : 0 < ε) (hθε : θ + ε < 1)
    (hE_pos : 0 < E_const) (hCM : 0 < C_M) (hCC0 : 0 < C_C0)
    (hbdM : ∀ s : ℂ, 1 / 16 ≤ s.re → s.re ≤ 1 / 16 → ‖mellinW M lam s‖ ≤ C_M / (1 + |s.im|) ^ M)
    (hbdC0 : ∀ z : ℂ, z.re = 1 / 8 → ‖C0fun z‖ ≤ C_C0 * (1 + |z.im|) ^ 2)
    (hU₀2 : 2 ≤ x ^ (1 / 2 : ℝ))
    (p : ℝ × ℝ)
    (hE_bd : ∀ U : ℝ, x ^ (1 / 2 : ℝ) ≤ U →
      ‖(∫ t in (0 : ℝ)..U, LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I) *
          LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)) -
        (U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2) -
        (2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
          (U : ℂ) ^ (1 - (aOf p.1 + aOf p.2)) / (1 - (aOf p.1 + aOf p.2))‖ ≤
        E_const * U ^ (θ + ε)) :
    let T : ℝ := 2 * Real.pi * x
    let M_D : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖
    let I_gd : ℝ := ∫ v in Set.Ioi (0 : ℝ), |gFunDeriv h sgn v| * v ^ (θ + ε)
    let C_gd : ℝ := 8 + 2 * Real.pi * (h : ℝ)
    let A_large : ℝ := E_const * (2 * Real.pi) ^ (θ + ε) * I_gd
    let A_small : ℝ := C_gd * (2 * Real.pi)⁻¹ ^ 2 *
      (12 * (C_LD * (2 / Real.log 2)) ^ 2 + M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7))
    ‖Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t))‖ ≤
      (4 * C_M ^ 2 * (A_large + A_small)) * x ^ (θ + 1 / 8 + ε) *
        ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
  intro T M_D I_gd C_gd A_large A_small
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by positivity
  set U₀ : ℝ := x ^ (1 / 2 : ℝ)
  have hU₀_pos : 0 < U₀ := by linarith
  have hMD_nn : 0 ≤ M_D := tsum_nonneg fun _ => norm_nonneg _
  have hIgd_nn : 0 ≤ I_gd := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv.le _)
  have hCgd_pos : 0 < C_gd := by positivity
  have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hAlarge_nn : 0 ≤ A_large := by positivity
  have hAsmall_nn : 0 ≤ A_small := by have := C_LD_pos; positivity
  have hpow_x : x ^ (1 / 8 : ℝ) * x ^ (θ + ε) = x ^ (θ + 1 / 8 + ε) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h1_le_xθε : (1 : ℝ) ≤ x ^ (θ + ε) := Real.one_le_rpow hx1 (by linarith)
  obtain ⟨_, hint_RHS, hibp_eq⟩ := ibp_ratios_error (h := h) hsgn hT0 hθ0 hε hθε
    hE_pos hU₀2 (by simp [aOf]) (by simp [aOf]) hE_bd
  let E_p (U : ℝ) : ℂ :=
    (∫ t in (0 : ℝ)..U, Fp p t) - (U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2) -
      (2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
        (U : ℂ) ^ (1 - (aOf p.1 + aOf p.2)) / (1 - (aOf p.1 + aOf p.2))
  change IntegrableOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_p U) (Set.Ioi 0) volume at hint_RHS
  have hsplit_int : ∫ U in Set.Ioi (0 : ℝ), (gFunDeriv h sgn (U / T) : ℂ) * E_p U =
      (∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U) +
      (∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 U₀ ∪ Set.Ioi U₀ := (Set.Ioc_union_Ioi_eq_Ioi hU₀_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) U₀) (Set.Ioi U₀) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_RHS.mono_set (fun u hu => hu.1))
      (hint_RHS.mono_set (Set.Ioi_subset_Ioi hU₀_pos.le))]
  have hlarge_bd : (1 / T) * ‖∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ ≤
      A_large * x ^ (θ + ε) := by
    have hsc := (integrableOn_Ioi_comp_mul_left_iff
      (fun v : ℝ => |gFunDeriv h sgn v| * v ^ (θ + ε)) (c := 0) (inv_pos.mpr hT0)).mpr
      (by simpa [mul_zero] using integrableOn_gFunDeriv_rpow (h := h) hsgn (by linarith : 0 ≤ θ + ε) hθε)
    have hdom_U : IntegrableOn (fun U : ℝ => E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * (T⁻¹ * U) ^ (θ + ε)))
        (Set.Ioi 0) volume := hsc.const_mul _
    have hle1 : ‖∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ ≤
        ∫ U in Set.Ioi U₀, E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * (T⁻¹ * U) ^ (θ + ε)) := by
      refine MeasureTheory.norm_integral_le_of_norm_le (hdom_U.mono_set (Set.Ioi_subset_Ioi hU₀_pos.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with U hU
      have hU0 : 0 < U := lt_trans hU₀_pos hU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul,
        Real.mul_rpow (inv_pos.mpr hT0).le hU0.le, Real.inv_rpow hT0.le]
      have hcancel : T ^ (θ + ε) * (T ^ (θ + ε))⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne'
      calc |gFunDeriv h sgn (T⁻¹ * U)| * ‖E_p U‖
          ≤ |gFunDeriv h sgn (T⁻¹ * U)| * (E_const * U ^ (θ + ε)) :=
            mul_le_mul_of_nonneg_left (hE_bd U hU.le) (abs_nonneg _)
        _ = E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * ((T ^ (θ + ε))⁻¹ * U ^ (θ + ε))) := by
            linear_combination -(E_const * |gFunDeriv h sgn (T⁻¹ * U)| * U ^ (θ + ε)) * hcancel
    have hle2 : ∫ U in Set.Ioi U₀, E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * (T⁻¹ * U) ^ (θ + ε)) ≤
        ∫ U in Set.Ioi (0 : ℝ), E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * (T⁻¹ * U) ^ (θ + ε)) := by
      refine MeasureTheory.setIntegral_mono_set hdom_U ?_ (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hU₀_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with U hU
      exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mul_nonneg (inv_pos.mpr hT0).le (le_of_lt hU)) _))
    have heval : ∫ U in Set.Ioi (0 : ℝ), E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * (T⁻¹ * U) ^ (θ + ε)) =
        E_const * T ^ (θ + ε) * (T * I_gd) := by
      rw [integral_const_mul]
      refine congrArg ((E_const * T ^ (θ + ε)) * ·) ?_
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ => |gFunDeriv h sgn v| * v ^ (θ + ε)) (0 : ℝ) (inv_pos.mpr hT0)
      simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
      exact hsub
    have hTpow : T ^ (θ + ε) = (2 * Real.pi) ^ (θ + ε) * x ^ (θ + ε) := by
      dsimp only [T]; exact Real.mul_rpow (by positivity) hx0.le
    calc (1 / T) * ‖∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖
        ≤ (1 / T) * (E_const * T ^ (θ + ε) * (T * I_gd)) :=
          mul_le_mul_of_nonneg_left ((hle1.trans hle2).trans heval.le) (by positivity)
      _ = E_const * T ^ (θ + ε) * I_gd := by field_simp [hT0.ne']
      _ = A_large * x ^ (θ + ε) := by rw [hTpow]; dsimp only [A_large]; ring
  have hsmall_bd : (1 / T) * ‖∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ ≤
      A_small * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
    set B_small : ℝ := (12 * (C_LD * (2 / Real.log 2)) ^ 2 + M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7)) *
      U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)
    have hEp_bd : ∀ U ∈ Set.Ioc (0 : ℝ) U₀, ‖E_p U‖ ≤ B_small := by
      intro U hU
      have hU_pos : 0 < U := hU.1
      have hU_le : U ≤ U₀ := hU.2
      have hre : (aOf p.1 + aOf p.2).re = 1 / 8 := by simp [aOf]; norm_num
      have him : (aOf p.1 + aOf p.2).im = p.1 + p.2 := by simp [aOf]
      have h1 : ‖∫ t in (0 : ℝ)..U, Fp p t‖ ≤
          12 * (C_LD * (2 / Real.log 2)) ^ 2 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        have hpt_F : ∀ t ∈ Set.uIoc (0 : ℝ) U,
            ‖Fp p t‖ ≤ (C_LD * (2 / Real.log 2)) ^ 2 * (12 * U₀) * ((1 + |p.1|) * (1 + |p.2|)) := by
          intro t ht
          rw [Set.uIoc_of_le hU_pos.le] at ht
          have ht0 : 0 < t := ht.1
          have ht_le : t ≤ U₀ := ht.2.trans hU_le
          unfold Fp; rw [norm_mul]
          have hld (u s : ℝ) (hs : s = 1 ∨ s = -1) :
              ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I)‖ ≤
                C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |u|) := by
            have hre1 : ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I).re = 9 / 16 := by simp [aOf]; norm_num
            have him1 : ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I).im = u + s * t := by simp [aOf]
            have h0 := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths hre1
            rw [logDeriv_apply, him1] at h0
            have hsabs : |s * t| = t := by rw [abs_mul, abs_of_pos ht0]; rcases hs with rfl | rfl <;> norm_num
            have hlog : Real.log (2 + |u + s * t|) ≤ (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |u|) := by
              have ha1 := log_two_add_abs_add_le (s * t) u
              rw [add_comm (s * t) u, hsabs] at ha1
              have ha2 : Real.log (2 + t) ≤ Real.log (2 + U₀) := Real.log_le_log (by positivity) (by linarith)
              have ha3 := log_two_add_le_one_add (abs_nonneg u)
              have hnn : 0 ≤ Real.log (2 + |u|) := Real.log_nonneg (by linarith [abs_nonneg u])
              have hlogU : 0 ≤ Real.log (2 + U₀) := Real.log_nonneg (by linarith)
              calc Real.log (2 + |u + s * t|) ≤ (2 / Real.log 2) * Real.log (2 + t) * Real.log (2 + |u|) := ha1
                _ ≤ (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |u|) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by positivity)) ha3 hnn (by positivity)
            exact h0.trans (by
              calc C_LD * Real.log (2 + |u + s * t|) ≤ C_LD * ((2 / Real.log 2) * Real.log (2 + U₀) * (1 + |u|)) :=
                    mul_le_mul_of_nonneg_left hlog C_LD_pos.le
                _ = C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |u|) := by ring)
          have hld1 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I)‖ ≤
              C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |p.1|) := by simpa using hld p.1 1 (Or.inl rfl)
          have hld2 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)‖ ≤
              C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |p.2|) := by
            simpa [sub_eq_add_neg] using hld p.2 (-1) (Or.inr rfl)
          have hlog_sq : Real.log (2 + U₀) ^ 2 ≤ 12 * U₀ := by
            have hls := real_log_two_add_le_two_sqrt hU₀_pos.le
            have hlog_nn : 0 ≤ Real.log (2 + U₀) := Real.log_nonneg (by linarith)
            calc Real.log (2 + U₀) ^ 2 ≤ (2 * Real.sqrt (2 + U₀)) ^ 2 := pow_le_pow_left₀ hlog_nn hls 2
              _ = 4 * (Real.sqrt (2 + U₀)) ^ 2 := by ring
              _ = 4 * (2 + U₀) := by rw [Real.sq_sqrt (by positivity)]
              _ ≤ 12 * U₀ := by linarith
          have hlog_nn : 0 ≤ Real.log (2 + U₀) := Real.log_nonneg (by linarith)
          calc ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I)‖ *
                ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)‖
              ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |p.1|)) *
                  (C_LD * (2 / Real.log 2) * Real.log (2 + U₀) * (1 + |p.2|)) :=
                mul_le_mul hld1 hld2 (norm_nonneg _) (by have := C_LD_pos; positivity)
            _ = (C_LD * (2 / Real.log 2)) ^ 2 * Real.log (2 + U₀) ^ 2 * ((1 + |p.1|) * (1 + |p.2|)) := by ring
            _ ≤ (C_LD * (2 / Real.log 2)) ^ 2 * (12 * U₀) * ((1 + |p.1|) * (1 + |p.2|)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (by positivity)) (by positivity)
        have hint_F := intervalIntegral.norm_integral_le_of_norm_le_const hpt_F
        rw [sub_zero, abs_of_pos hU_pos] at hint_F
        have hge1 : (1 + |p.1|) * (1 + |p.2|) ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 := by
          have ha : 1 + |p.1| ≤ (1 + |p.1|) ^ 2 := by nlinarith [abs_nonneg p.1]
          have hb : 1 + |p.2| ≤ (1 + |p.2|) ^ 2 := by nlinarith [abs_nonneg p.2]
          exact mul_le_mul ha hb (by positivity) (by positivity)
        calc ‖∫ t in (0 : ℝ)..U, Fp p t‖
            ≤ ((C_LD * (2 / Real.log 2)) ^ 2 * (12 * U₀) * ((1 + |p.1|) * (1 + |p.2|))) * U := hint_F
          _ ≤ ((C_LD * (2 / Real.log 2)) ^ 2 * (12 * U₀) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) * U₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hge1 (by positivity)) hU_le hU_pos.le (by positivity)
          _ = 12 * (C_LD * (2 / Real.log 2)) ^ 2 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
      have h2 : ‖(U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2)‖ ≤
          M_D * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hU_pos.le]
        have hD := norm_LeeMixed_D_le (by rw [hre])
        have hU_sq : U ≤ U₀ ^ 2 := by nlinarith
        have hge1 : (1 : ℝ) ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 := one_le_one_add_abs_sq_mul p.1 p.2
        calc U * ‖LeeMixed.D (aOf p.1 + aOf p.2)‖ ≤ U₀ ^ 2 * M_D := mul_le_mul hU_sq hD (norm_nonneg _) (by positivity)
          _ = M_D * U₀ ^ 2 * 1 := by ring
          _ ≤ M_D * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
              mul_le_mul_of_nonneg_left hge1 (by positivity)
      have h3 : ‖(2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
            (U : ℂ) ^ (1 - (aOf p.1 + aOf p.2)) / (1 - (aOf p.1 + aOf p.2))‖ ≤
          (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7) * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        rw [norm_div, norm_mul, norm_mul,
          show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hre,
          Complex.norm_cpow_eq_rpow_re_of_pos hU_pos]
        have h1re : (1 - (aOf p.1 + aOf p.2)).re = 7 / 8 := by simp [hre]; norm_num
        rw [h1re]
        have hden : 7 / 8 ≤ ‖1 - (aOf p.1 + aOf p.2)‖ := by
          have := Complex.abs_re_le_norm (1 - (aOf p.1 + aOf p.2))
          rw [h1re] at this; norm_num at this; exact this
        have hC0 := hbdC0 (aOf p.1 + aOf p.2) hre
        rw [him] at hC0
        have htri : (1 + |p.1 + p.2|) ^ 2 ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 := one_add_abs_add_sq_le p.1 p.2
        have hUpow : U ^ (7 / 8 : ℝ) ≤ U₀ ^ 2 := by
          calc U ^ (7 / 8 : ℝ) ≤ U₀ ^ (7 / 8 : ℝ) := Real.rpow_le_rpow hU_pos.le hU_le (by norm_num)
            _ ≤ U₀ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = U₀ ^ 2 := by norm_cast
        have hnum : (2 * Real.pi) ^ (1 / 8 : ℝ) * ‖C0fun (aOf p.1 + aOf p.2)‖ * U ^ (7 / 8 : ℝ) ≤
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
          have hC02 : ‖C0fun (aOf p.1 + aOf p.2)‖ ≤ C_C0 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
            hC0.trans (mul_le_mul_of_nonneg_left htri hCC0.le)
          calc (2 * Real.pi) ^ (1 / 8 : ℝ) * ‖C0fun (aOf p.1 + aOf p.2)‖ * U ^ (7 / 8 : ℝ)
              ≤ (2 * Real.pi) ^ (1 / 8 : ℝ) * (C_C0 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) * U₀ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hC02 (by positivity)) hUpow (by positivity) (by positivity)
            _ = (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
        calc (2 * Real.pi) ^ (1 / 8 : ℝ) * ‖C0fun (aOf p.1 + aOf p.2)‖ * U ^ (7 / 8 : ℝ) / ‖1 - (aOf p.1 + aOf p.2)‖
            ≤ ((2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) / (7 / 8) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7) * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
      have htri1 : ‖E_p U‖ ≤ ‖(∫ t in (0 : ℝ)..U, Fp p t) - (U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2)‖ +
            ‖(2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (U : ℂ) ^ (1 - (aOf p.1 + aOf p.2)) / (1 - (aOf p.1 + aOf p.2))‖ := norm_sub_le _ _
      have htri2 : ‖(∫ t in (0 : ℝ)..U, Fp p t) - (U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2)‖ ≤
          ‖∫ t in (0 : ℝ)..U, Fp p t‖ + ‖(U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2)‖ := norm_sub_le _ _
      have hsum_le : ‖E_p U‖ ≤
          12 * (C_LD * (2 / Real.log 2)) ^ 2 * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) +
          M_D * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) +
          (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7) * U₀ ^ 2 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
        htri1.trans ((add_le_add htri2 le_rfl).trans (add_le_add (add_le_add h1 h2) h3))
      exact hsum_le.trans (le_of_eq (by dsimp only [B_small]; ring))
    have hIoc_le : ‖∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ ≤
        (C_gd * (U₀ / T) * B_small) * U₀ := by
      rw [← intervalIntegral.integral_of_le hU₀_pos.le]
      have hpt : ∀ U ∈ Set.uIoc (0 : ℝ) U₀,
          ‖(gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ ≤ C_gd * (U₀ / T) * B_small := by
        intro U hU
        rw [Set.uIoc_of_le hU₀_pos.le] at hU
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hgd : |gFunDeriv h sgn (U / T)| ≤ C_gd * (U₀ / T) := by
          have h1 := abs_gFunDeriv_le_linear (h := h) hsgn (U / T)
          rw [abs_of_pos (div_pos hU.1 hT0)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU.2 hT0.le) hCgd_pos.le)
        exact mul_le_mul hgd (hEp_bd U hU) (norm_nonneg _) (by positivity)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      simpa [sub_zero, abs_of_pos hU₀_pos] using h1
    have hU04 : U₀ ^ 4 = x ^ 2 := by
      dsimp only [U₀]
      rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hx0.le]
      norm_num
    have hratio : U₀ ^ 4 / T ^ 2 = (2 * Real.pi)⁻¹ ^ 2 := by
      rw [hU04]; dsimp only [T]; field_simp [Real.pi_ne_zero, hx0.ne']
    calc (1 / T) * ‖∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖
        ≤ (1 / T) * ((C_gd * (U₀ / T) * B_small) * U₀) := mul_le_mul_of_nonneg_left hIoc_le (by positivity)
      _ = C_gd * (U₀ ^ 4 / T ^ 2) *
            (12 * (C_LD * (2 / Real.log 2)) ^ 2 + M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7)) *
            ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by dsimp only [B_small]; ring
      _ = A_small * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by rw [hratio]
  have hinner_bd : ‖∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)‖ ≤
      (A_large + A_small) * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
    change (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)) =
      -(1 / (T : ℂ)) * ∫ U in Set.Ioi (0 : ℝ), (gFunDeriv h sgn (U / T) : ℂ) * E_p U at hibp_eq
    rw [hibp_eq, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT0.le,
      hsplit_int]
    have htri := norm_add_le
      (∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U)
      (∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U)
    have hge1 : (1 : ℝ) ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 := one_le_one_add_abs_sq_mul p.1 p.2
    calc (1 / T) * ‖(∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U) +
          (∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U)‖
        ≤ (1 / T) * ‖∫ U in Set.Ioc (0 : ℝ) U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ +
          (1 / T) * ‖∫ U in Set.Ioi U₀, (gFunDeriv h sgn (U / T) : ℂ) * E_p U‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ A_small * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) + A_large * x ^ (θ + ε) :=
          (add_le_add hsmall_bd hlarge_bd)
      _ ≤ A_small * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) +
          A_large * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
          refine add_le_add ?_ ?_
          · calc A_small * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)
                = A_small * 1 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
              _ ≤ A_small * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_xθε hAsmall_nn) (by positivity)
          · calc A_large * x ^ (θ + ε)
                = A_large * x ^ (θ + ε) * 1 := by ring
              _ ≤ A_large * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
                  mul_le_mul_of_nonneg_left hge1 (mul_nonneg hAlarge_nn (Real.rpow_nonneg hx0.le (θ + ε)))
      _ = (A_large + A_small) * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
  rw [norm_mul]
  have hprod := mul_le_mul (norm_Wx_le hx0 hCM hbdM p) hinner_bd (norm_nonneg _) (by positivity)
  have hrearr : (x ^ (1 / 8 : ℝ) * (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2|) ^ M)) *
        ((A_large + A_small) * x ^ (θ + ε) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) =
      (C_M ^ 2 * (A_large + A_small) * (x ^ (1 / 8 : ℝ) * x ^ (θ + ε))) *
        (((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M)) := by ring
  have hdec : ((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M) ≤
      (2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹) :=
    mul_le_mul (one_add_abs_sq_div_pow_le hM4 p.1) (one_add_abs_sq_div_pow_le hM4 p.2) (by positivity) (by positivity)
  calc ‖Wx M lam x p‖ * ‖∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)‖
      ≤ (C_M ^ 2 * (A_large + A_small) * x ^ (θ + 1 / 8 + ε)) *
          ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by
        rw [hrearr, hpow_x] at hprod
        exact hprod.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
    _ = (4 * C_M ^ 2 * (A_large + A_small)) * x ^ (θ + 1 / 8 + ε) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring

set_option maxHeartbeats 400000 in
private lemma tail_error_bound {h M : ℕ} (hM6 : 6 ≤ M)
    {lam sgn x θ ε K C_M C_C0 : ℝ}
    (hsgn : |sgn| ≤ 1) (hx2 : 2 ≤ x) (hθ0 : 0 ≤ θ) (hε : 0 < ε)
    (hK_pos : 0 < K) (hK_pow_le : K ^ (-(M - 5 : ℕ) : ℝ) ≤ x ^ (-(8 : ℝ)))
    (hCM : 0 < C_M) (hCC0 : 0 < C_C0)
    (hbdM : ∀ s : ℂ, 1 / 16 ≤ s.re → s.re ≤ 1 / 16 → ‖mellinW M lam s‖ ≤ C_M / (1 + |s.im|) ^ M)
    (hbdC0 : ∀ z : ℂ, z.re = 1 / 8 → ‖C0fun z‖ ≤ C_C0 * (1 + |z.im|) ^ 2)
    (p : ℝ × ℝ) (hgt : K < |p.1| ∨ K < |p.2|) :
    let T : ℝ := 2 * Real.pi * x
    let M_D : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖
    let I_g0 : ℝ := ∫ v in Set.Ioi (0 : ℝ), gFun h sgn v * (1 + v ^ 2)
    let I_g1 : ℝ := ∫ v in Set.Ioi (0 : ℝ), gFun h sgn v * v ^ (-(1 / 8 : ℝ))
    let A_tail : ℝ := (2 * Real.pi) ^ 3 *
      (16 * C_LD ^ 2 * (I_g0 + 1) + M_D * I_g0 + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1)
    ‖Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t))‖ ≤
      (4 * C_M ^ 2 * A_tail) * x ^ (θ + 1 / 8 + ε) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
  intro T M_D I_g0 I_g1 A_tail
  have hM4 : 4 ≤ M := by omega
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by have := Real.pi_gt_three; nlinarith
  have hMD_nn : 0 ≤ M_D := tsum_nonneg fun _ => norm_nonneg _
  have hIg0_nn : 0 ≤ I_g0 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v _ =>
    mul_nonneg (gFun_nonneg hsgn v) (by positivity)
  have hIg1_nn : 0 ≤ I_g1 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (gFun_nonneg hsgn v) (Real.rpow_nonneg hv.le _)
  have hAtail_nn : 0 ≤ A_tail := by have := C_LD_pos; positivity
  have hg_sq_int := integrableOn_gFun_one_add_sq (h := h) hsgn
  have hinv2_tail {u : ℝ} (hu : K < |u|) :
      (1 + |u|) ^ 2 / (1 + |u|) ^ M ≤ 2 * x ^ (-(8 : ℝ)) * (1 + u ^ 2)⁻¹ := by
    have hM_split : M = (M - 5) + 5 := by omega
    have hge1 : (1 : ℝ) ≤ 1 + |u| := le_add_of_nonneg_right (abs_nonneg u)
    have hpow_sp : (1 + |u|) ^ M = (1 + |u|) ^ (M - 5) * (1 + |u|) ^ 5 := by
      rw [← pow_add, ← hM_split]
    have hKu : K ≤ 1 + |u| := by linarith
    have hK_pow_div : 1 / (1 + |u|) ^ (M - 5) ≤ x ^ (-(8 : ℝ)) := by
      have h1 : K ^ (M - 5) ≤ (1 + |u|) ^ (M - 5) := pow_le_pow_left₀ hK_pos.le hKu (M - 5)
      have h2 : 1 / (1 + |u|) ^ (M - 5) ≤ 1 / K ^ (M - 5) :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hK_pos _) h1
      have h3 : 1 / K ^ (M - 5) = K ^ (-(M - 5 : ℕ) : ℝ) := by
        rw [one_div, ← Real.rpow_natCast K (M - 5), Real.rpow_neg hK_pos.le]
      exact h2.trans (h3.le.trans hK_pow_le)
    have h5 : (1 + |u|) ^ 2 / (1 + |u|) ^ 5 ≤ 2 * (1 + u ^ 2)⁻¹ :=
      one_add_abs_sq_div_pow_le (M := 5) (by omega) u
    calc (1 + |u|) ^ 2 / (1 + |u|) ^ M
        = (1 / (1 + |u|) ^ (M - 5)) * ((1 + |u|) ^ 2 / (1 + |u|) ^ 5) := by rw [hpow_sp, div_mul_div_comm, one_mul]
      _ ≤ x ^ (-(8 : ℝ)) * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul hK_pow_div h5 (by positivity) (by positivity)
      _ = 2 * x ^ (-(8 : ℝ)) * (1 + u ^ 2)⁻¹ := by ring
  have hint1 : IntegrableOn (fun t : ℝ => gFun h sgn (t / T) * (1 + (t / T) ^ 2)) (Set.Ioi 0) volume := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => gFun h sgn v * (1 + v ^ 2)) (c := 0) (inv_pos.mpr hT0)).mpr
      (by simpa [mul_zero] using hg_sq_int)
    simpa [div_eq_inv_mul] using this
  have hint2 : IntegrableOn (fun t : ℝ => gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ))) (Set.Ioi 0) volume := by
    have hsc := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => gFun h sgn u * u ^ (-(1 / 8 : ℝ))) (c := 0) (inv_pos.mpr hT0)).mpr
      (by simpa [mul_zero] using integrableOn_gFun_rpow_neg_eighth (h := h) hsgn)
    refine (hsc.const_mul (T ^ (-(1 / 8 : ℝ)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hdiv : t / T = T⁻¹ * t := by ring
    rw [hdiv, Real.mul_rpow (inv_pos.mpr hT0).le ht0.le, Real.inv_rpow hT0.le]
    have hcancel : T ^ (-(1 / 8 : ℝ)) * (T ^ (-(1 / 8 : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne'
    linear_combination (gFun h sgn (T⁻¹ * t) * t ^ (-(1 / 8 : ℝ))) * hcancel
  have hdom_t : IntegrableOn (fun t : ℝ =>
      ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (gFun h sgn (t / T) * (1 + (t / T) ^ 2)) +
        (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)))) *
        ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) (Set.Ioi 0) volume :=
    ((hint1.const_mul _).add (hint2.const_mul _)).mul_const _
  have htail_int : ‖∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)‖ ≤
      A_tail * x ^ 3 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
    have hle1 : ‖∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (gFun h sgn (t / T) * (1 + (t / T) ^ 2)) +
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)))) *
            ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
      refine MeasureTheory.norm_integral_le_of_norm_le hdom_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _)]
      have hre : (aOf p.1 + aOf p.2).re = 1 / 8 := by simp [aOf]; norm_num
      have him : (aOf p.1 + aOf p.2).im = p.1 + p.2 := by simp [aOf]
      have hF_pt : ‖Fp p t‖ ≤ 16 * C_LD ^ 2 * T ^ 2 * (1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        unfold Fp; rw [norm_mul]
        have hld (u s : ℝ) (hs : s = 1 ∨ s = -1) :
            ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I)‖ ≤
              2 * C_LD * (1 + t) * (1 + |u|) := by
          have hre1 : ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I).re = 9 / 16 := by simp [aOf]; norm_num
          have him1 : ((1 / 2 : ℂ) + aOf u + s * (t : ℂ) * I).im = u + s * t := by simp [aOf]
          have h0 := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths hre1
          rw [logDeriv_apply, him1] at h0
          have hsabs : |s * t| = t := by rw [abs_mul, abs_of_pos ht0]; rcases hs with rfl | rfl <;> norm_num
          have hlog : Real.log (2 + |u + s * t|) ≤ 2 * (1 + t) * (1 + |u|) := by
            have h1 := log_two_add_le_one_add (abs_nonneg (u + s * t))
            have h2 : |u + s * t| ≤ |u| + t := by
              calc |u + s * t| ≤ |u| + |s * t| := abs_add_le _ _
                _ = |u| + t := by rw [hsabs]
            nlinarith [abs_nonneg u]
          exact h0.trans (by
            calc C_LD * Real.log (2 + |u + s * t|) ≤ C_LD * (2 * (1 + t) * (1 + |u|)) :=
                  mul_le_mul_of_nonneg_left hlog C_LD_pos.le
              _ = 2 * C_LD * (1 + t) * (1 + |u|) := by ring)
        have h1 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I)‖ ≤ 2 * C_LD * (1 + t) * (1 + |p.1|) := by
          simpa using hld p.1 1 (Or.inl rfl)
        have h2 : ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)‖ ≤ 2 * C_LD * (1 + t) * (1 + |p.2|) := by
          simpa [sub_eq_add_neg] using hld p.2 (-1) (Or.inr rfl)
        have htsq : (1 + t) ^ 2 ≤ 4 * T ^ 2 * (1 + (t / T) ^ 2) := by
          have h2' : t ^ 2 = T ^ 2 * (t / T) ^ 2 := by field_simp [hT0.ne']
          have h1' : (1 + t) ^ 2 ≤ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
          nlinarith [sq_nonneg (t / T), sq_nonneg T]
        have hge1 : (1 + |p.1|) * (1 + |p.2|) ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 :=
          mul_le_mul (by nlinarith [abs_nonneg p.1]) (by nlinarith [abs_nonneg p.2]) (by positivity) (by positivity)
        calc ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I)‖ *
              ‖LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)‖
            ≤ (2 * C_LD * (1 + t) * (1 + |p.1|)) * (2 * C_LD * (1 + t) * (1 + |p.2|)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by have := C_LD_pos; positivity)
          _ = 4 * C_LD ^ 2 * (1 + t) ^ 2 * ((1 + |p.1|) * (1 + |p.2|)) := by ring
          _ ≤ 4 * C_LD ^ 2 * (4 * T ^ 2 * (1 + (t / T) ^ 2)) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htsq (by positivity)) hge1 (by positivity) (by positivity)
          _ = 16 * C_LD ^ 2 * T ^ 2 * (1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
      have hM_pt : ‖Mp p t‖ ≤ (M_D * (1 + (t / T) ^ 2) + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ))) *
          ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        unfold Mp
        have h1 : ‖LeeMixed.D (aOf p.1 + aOf p.2)‖ ≤ M_D * (1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
          have hD := norm_LeeMixed_D_le (by rw [hre])
          have hge1 : (1 : ℝ) ≤ (1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
            have ha : (1 : ℝ) ≤ 1 + (t / T) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
            have hb1 : (1 : ℝ) ≤ (1 + |p.1|) ^ 2 := by nlinarith [abs_nonneg p.1]
            have hb2 : (1 : ℝ) ≤ (1 + |p.2|) ^ 2 := by nlinarith [abs_nonneg p.2]
            exact one_le_mul_of_one_le_of_one_le ha (one_le_mul_of_one_le_of_one_le hb1 hb2)
          calc ‖LeeMixed.D (aOf p.1 + aOf p.2)‖ ≤ M_D * 1 := by linarith
            _ ≤ M_D * ((1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) :=
                mul_le_mul_of_nonneg_left hge1 hMD_nn
            _ = M_D * (1 + (t / T) ^ 2) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
        have h2 : ‖(2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (t : ℂ) ^ (-(aOf p.1 + aOf p.2))‖ ≤
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ)) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
          rw [norm_mul, norm_mul,
            show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hre,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hre]
          have hC0 := hbdC0 (aOf p.1 + aOf p.2) hre
          rw [him] at hC0
          have htri : (1 + |p.1 + p.2|) ^ 2 ≤ (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 := one_add_abs_add_sq_le p.1 p.2
          have hC02 : ‖C0fun (aOf p.1 + aOf p.2)‖ ≤ C_C0 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) :=
            hC0.trans (mul_le_mul_of_nonneg_left htri hCC0.le)
          calc (2 * Real.pi) ^ (1 / 8 : ℝ) * ‖C0fun (aOf p.1 + aOf p.2)‖ * t ^ (-(1 / 8 : ℝ))
              ≤ (2 * Real.pi) ^ (1 / 8 : ℝ) * (C_C0 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) * t ^ (-(1 / 8 : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC02 (by positivity)) (by positivity)
            _ = (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ)) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
        calc ‖LeeMixed.D (aOf p.1 + aOf p.2) + (2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) *
                C0fun (aOf p.1 + aOf p.2) * (t : ℂ) ^ (-(aOf p.1 + aOf p.2))‖
            ≤ ‖LeeMixed.D (aOf p.1 + aOf p.2)‖ +
                ‖(2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
                  (t : ℂ) ^ (-(aOf p.1 + aOf p.2))‖ := norm_add_le _ _
          _ ≤ (M_D * (1 + (t / T) ^ 2) + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ))) *
                ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by linarith
      have hsub_pt : ‖Fp p t - Mp p t‖ ≤
          ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (1 + (t / T) ^ 2) +
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ))) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
        calc ‖Fp p t - Mp p t‖ ≤ ‖Fp p t‖ + ‖Mp p t‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      calc gFun h sgn (t / T) * ‖Fp p t - Mp p t‖
          ≤ gFun h sgn (t / T) * (((16 * C_LD ^ 2 * T ^ 2 + M_D) * (1 + (t / T) ^ 2) +
              (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * t ^ (-(1 / 8 : ℝ))) * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsub_pt (gFun_nonneg hsgn _)
        _ = ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (gFun h sgn (t / T) * (1 + (t / T) ^ 2)) +
              (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)))) *
              ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by ring
    have heval1 : ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * (1 + (t / T) ^ 2) = T * I_g0 := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ => gFun h sgn v * (1 + v ^ 2)) (0 : ℝ) (inv_pos.mpr hT0)
      simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
      simpa [div_eq_inv_mul] using hsub
    have heval2 : ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)) = T ^ (7 / 8 : ℝ) * I_g1 := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ => gFun h sgn v * v ^ (-(1 / 8 : ℝ))) (0 : ℝ) (inv_pos.mpr hT0)
      simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
      have hrew : ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)) =
          T ^ (-(1 / 8 : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (T⁻¹ * t) * (T⁻¹ * t) ^ (-(1 / 8 : ℝ)) := by
        rw [← integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [div_eq_inv_mul, Real.mul_rpow (inv_pos.mpr hT0).le ht0.le, Real.inv_rpow hT0.le]
        have hcancel : T ^ (-(1 / 8 : ℝ)) * (T ^ (-(1 / 8 : ℝ)))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne'
        linear_combination -(gFun h sgn (T⁻¹ * t) * t ^ (-(1 / 8 : ℝ))) * hcancel
      rw [hrew, hsub]
      have hpow : T ^ (-(1 / 8 : ℝ)) * T = T ^ (7 / 8 : ℝ) := by
        nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_add hT0]; norm_num
      linear_combination I_g1 * hpow
    have hdom_eval : ∫ t in Set.Ioi (0 : ℝ),
          ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (gFun h sgn (t / T) * (1 + (t / T) ^ 2)) +
            (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (gFun h sgn (t / T) * t ^ (-(1 / 8 : ℝ)))) *
            ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) =
        ((16 * C_LD ^ 2 * T ^ 2 + M_D) * (T * I_g0) +
          (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (T ^ (7 / 8 : ℝ) * I_g1)) *
          ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2) := by
      rw [integral_mul_const, integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, heval1, heval2]
    rw [hdom_eval] at hle1
    have hT_le : T ≤ T ^ 3 := by nlinarith
    have hT78_le : T ^ (7 / 8 : ℝ) ≤ T ^ 3 := by
      calc T ^ (7 / 8 : ℝ) ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T ^ 3 := by norm_cast
    have hT3 : T ^ 3 = (2 * Real.pi) ^ 3 * x ^ 3 := by dsimp only [T]; ring
    have hcoeff : (16 * C_LD ^ 2 * T ^ 2 + M_D) * (T * I_g0) +
        (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (T ^ (7 / 8 : ℝ) * I_g1) ≤ A_tail * x ^ 3 := by
      have h1 : (16 * C_LD ^ 2 * T ^ 2) * (T * I_g0) ≤ T ^ 3 * (16 * C_LD ^ 2 * (I_g0 + 1)) := by
        calc (16 * C_LD ^ 2 * T ^ 2) * (T * I_g0) = T ^ 3 * (16 * C_LD ^ 2 * I_g0) := by ring
          _ ≤ T ^ 3 * (16 * C_LD ^ 2 * (I_g0 + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
                (by positivity)
      have h2 : M_D * (T * I_g0) ≤ T ^ 3 * (M_D * I_g0) := by
        calc M_D * (T * I_g0) = T * (M_D * I_g0) := by ring
          _ ≤ T ^ 3 * (M_D * I_g0) := mul_le_mul_of_nonneg_right hT_le (mul_nonneg hMD_nn hIg0_nn)
      have h3 : (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (T ^ (7 / 8 : ℝ) * I_g1) ≤
          T ^ 3 * ((2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1) := by
        calc (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (T ^ (7 / 8 : ℝ) * I_g1)
            = T ^ (7 / 8 : ℝ) * ((2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1) := by ring
          _ ≤ T ^ 3 * ((2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1) :=
              mul_le_mul_of_nonneg_right hT78_le (by positivity)
      have hsum : (16 * C_LD ^ 2 * T ^ 2 + M_D) * (T * I_g0) +
          (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (T ^ (7 / 8 : ℝ) * I_g1) ≤
          T ^ 3 * (16 * C_LD ^ 2 * (I_g0 + 1)) + T ^ 3 * (M_D * I_g0) +
          T ^ 3 * ((2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1) := by
        rw [add_mul]
        exact add_le_add (add_le_add h1 h2) h3
      exact hsum.trans (le_of_eq (by dsimp only [A_tail]; rw [hT3]; ring))
    exact hle1.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  rw [norm_mul]
  have hprod := mul_le_mul (norm_Wx_le hx0 hCM hbdM p) htail_int (norm_nonneg _) (by positivity)
  have hrearr : (x ^ (1 / 8 : ℝ) * (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2|) ^ M)) *
        (A_tail * x ^ 3 * ((1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2)) =
      (C_M ^ 2 * A_tail * (x ^ (1 / 8 : ℝ) * x ^ 3)) *
        (((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M)) := by ring
  have hdec_tail : ((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M) ≤
      4 * x ^ (-(8 : ℝ)) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    rcases hgt with h1 | h2
    · calc ((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M)
          ≤ (2 * x ^ (-(8 : ℝ)) * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹) :=
            mul_le_mul (hinv2_tail h1) (one_add_abs_sq_div_pow_le hM4 p.2) (by positivity) (by positivity)
        _ = 4 * x ^ (-(8 : ℝ)) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
    · calc ((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2|) ^ 2 / (1 + |p.2|) ^ M)
          ≤ (2 * (1 + p.1 ^ 2)⁻¹) * (2 * x ^ (-(8 : ℝ)) * (1 + p.2 ^ 2)⁻¹) :=
            mul_le_mul (one_add_abs_sq_div_pow_le hM4 p.1) (hinv2_tail h2) (by positivity) (by positivity)
        _ = 4 * x ^ (-(8 : ℝ)) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
  have hx_tail : x ^ (1 / 8 : ℝ) * x ^ 3 * x ^ (-(8 : ℝ)) ≤ x ^ (θ + 1 / 8 + ε) := by
    have h1 : x ^ (1 / 8 : ℝ) * x ^ 3 * x ^ (-(8 : ℝ)) = x ^ (1 / 8 + 3 - 8 : ℝ) := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hrearr] at hprod
  calc ‖Wx M lam x p‖ * ‖∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)‖
      ≤ (C_M ^ 2 * A_tail * (x ^ (1 / 8 : ℝ) * x ^ 3)) *
          (4 * x ^ (-(8 : ℝ)) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
        hprod.trans (mul_le_mul_of_nonneg_left hdec_tail (by positivity))
    _ = (4 * C_M ^ 2 * A_tail) * (x ^ (1 / 8 : ℝ) * x ^ 3 * x ^ (-(8 : ℝ))) *
          ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
    _ ≤ (4 * C_M ^ 2 * A_tail) * x ^ (θ + 1 / 8 + ε) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_tail (by positivity)) (by positivity)

/-! #### Main Theorem: Evaluation of the shifted `Q`-moment (Propositions 4.2 & 5.3) -/

set_option maxHeartbeats 400000 in
/-- Proposition 4.2 + Proposition 5.3 combined: under Hypothesis `H θ ν`, for `M ≥ 6` with
`(32 : ℝ) ≤ ((M - 5 : ℕ) : ℝ) * ν`, `∫_0^∞ g_±(t/T) ‖Q_x(t)‖² dt = D_x + sgn * T * S(h) * KWa + O(x^{θ+1/8+ε})`. -/
theorem Q_evaluation {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν)
    {h M : ℕ} (hh : 0 < h) (hM6 : 6 ≤ M) (hMν : (32 : ℝ) ≤ ((M - 5 : ℕ) : ℝ) * ν)
    {lam sgn : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) (hsgn : |sgn| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hθε : θ + ε < 1) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / (2 * Real.pi * x)) * ‖Qfun M lam x t‖ ^ 2) -
        (Dfun M lam x + sgn * (2 * Real.pi * x) * S_even h * KWa h M lam)| ≤
          C * x ^ (θ + 1 / 8 + ε) := by
  have hM4 : 4 ≤ M := by omega
  obtain ⟨E_const, U₀_mix, hE_pos, hU₀_mix, hmix⟩ :=
    Conjectures.TwinPrimes.LeeZetaLogDerivativeMixedMean θ ν hθ1 hθ2 hν1 hν2 hH ε hε
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam1 (1 / 16) (1 / 16)
  obtain ⟨C_C0, hCC0, hbdC0⟩ := norm_C0fun_re_one_eighth
  set M_D : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖
  have hMD_nn : 0 ≤ M_D := tsum_nonneg fun _ => norm_nonneg _
  set I_sq : ℝ := ∫ τ : ℝ, (1 + τ ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun _ => by positivity
  set I_gd : ℝ := ∫ v in Set.Ioi (0 : ℝ), |gFunDeriv h sgn v| * v ^ (θ + ε)
  have hIgd_nn : 0 ≤ I_gd := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv.le _)
  set I_g0 : ℝ := ∫ v in Set.Ioi (0 : ℝ), gFun h sgn v * (1 + v ^ 2)
  have hIg0_nn : 0 ≤ I_g0 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v _ =>
    mul_nonneg (gFun_nonneg hsgn v) (by positivity)
  set I_g1 : ℝ := ∫ v in Set.Ioi (0 : ℝ), gFun h sgn v * v ^ (-(1 / 8 : ℝ))
  have hIg1_nn : 0 ≤ I_g1 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv =>
    mul_nonneg (gFun_nonneg hsgn v) (Real.rpow_nonneg hv.le _)
  set C_gd : ℝ := 8 + 2 * Real.pi * (h : ℝ)
  set X₀ : ℝ := max (max 2 (U₀_mix ^ 2)) ((2 : ℝ) ^ (4 / ν))
  have hX₀2 : 2 ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  set A_large : ℝ := E_const * (2 * Real.pi) ^ (θ + ε) * I_gd
  have hAlarge_nn : 0 ≤ A_large := by positivity
  set A_small : ℝ := C_gd * (2 * Real.pi)⁻¹ ^ 2 *
    (12 * (C_LD * (2 / Real.log 2)) ^ 2 + M_D + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * (8 / 7))
  have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hAsmall_nn : 0 ≤ A_small := by have := C_LD_pos; positivity
  set A_tail : ℝ := (2 * Real.pi) ^ 3 *
    (16 * C_LD ^ 2 * (I_g0 + 1) + M_D * I_g0 + (2 * Real.pi) ^ (1 / 8 : ℝ) * C_C0 * I_g1)
  have hAtail_nn : 0 ≤ A_tail := by have := C_LD_pos; positivity
  set C_tot : ℝ := (1 / (2 * Real.pi) ^ 2) * (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * (I_sq + 1) ^ 2 + 1
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, X₀, hCtot_pos, hX₀2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := hX₀2.trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set T : ℝ := 2 * Real.pi * x
  set K : ℝ := x ^ (ν / 4)
  have hK2 : 2 ≤ K := by
    have h1 : (2 : ℝ) ^ (4 / ν) ≤ x := (le_max_right _ _).trans hx
    have h2 : ((2 : ℝ) ^ (4 / ν)) ^ (ν / 4) ≤ x ^ (ν / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by norm_num), show (4 / ν) * (ν / 4) = 1 by field_simp [hν1.ne'],
      Real.rpow_one] at h2
    exact h2
  have hK_pos : 0 < K := by linarith
  set U₀ : ℝ := x ^ (1 / 2 : ℝ)
  have hU₀_ge_mix : U₀_mix ≤ U₀ := by
    have h1 : U₀_mix ^ 2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have h2 : (U₀_mix ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
    rw [← Real.rpow_natCast U₀_mix 2, ← Real.rpow_mul (by linarith : 0 ≤ U₀_mix),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hU₀2 : 2 ≤ U₀ := hU₀_mix.trans hU₀_ge_mix
  have hU₀_pos : 0 < U₀ := by linarith
  have hK_le_U₀ : K ≤ U₀ ^ ν / 2 := by
    have hUν : U₀ ^ ν = K * K := by
      dsimp only [U₀, K]
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    rw [hUν, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hK2 hK_pos.le
  have hK_pow_le : K ^ (-(M - 5 : ℕ) : ℝ) ≤ x ^ (-(8 : ℝ)) := by
    dsimp only [K]
    rw [← Real.rpow_mul hx0.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have : (ν / 4) * (-((M - 5 : ℕ) : ℝ)) ≤ -(8 : ℝ) := by linarith
    simpa using this
  have hmaster := master_fubini_identity hh hM4 hlam1 hlam2 hsgn hx0
  have hpt_bd (p : ℝ × ℝ) :
      ‖Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t))‖ ≤
        (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) *
          ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    have hnn : 0 ≤ 4 * C_M ^ 2 * x ^ (θ + 1 / 8 + ε) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by positivity
    by_cases hK : |p.1| ≤ K ∧ |p.2| ≤ K
    · have hE_bd : ∀ U : ℝ, U₀ ≤ U →
          ‖(∫ t in (0 : ℝ)..U, LeeMixed.LD ((1 / 2 : ℂ) + aOf p.1 + (t : ℂ) * I) *
              LeeMixed.LD ((1 / 2 : ℂ) + aOf p.2 - (t : ℂ) * I)) -
            (U : ℂ) * LeeMixed.D (aOf p.1 + aOf p.2) -
            (2 * (Real.pi : ℂ)) ^ (aOf p.1 + aOf p.2) * C0fun (aOf p.1 + aOf p.2) *
              (U : ℂ) ^ (1 - (aOf p.1 + aOf p.2)) / (1 - (aOf p.1 + aOf p.2))‖ ≤
            E_const * U ^ (θ + ε) := by
        intro U hU
        have hU_mix : U₀_mix ≤ U := hU₀_ge_mix.trans hU
        have hUν : U₀ ^ ν ≤ U ^ ν := Real.rpow_le_rpow hU₀_pos.le hU hν1.le
        have h1 : |(aOf p.1).im| ≤ U ^ ν / 2 := by
          have him : (aOf p.1).im = p.1 := by simp [aOf]
          rw [him]; linarith [hK.1, hK_le_U₀]
        have h2 : |(aOf p.2).im| ≤ U ^ ν / 2 := by
          have him : (aOf p.2).im = p.2 := by simp [aOf]
          rw [him]; linarith [hK.2, hK_le_U₀]
        exact hmix U hU_mix (aOf p.1) (aOf p.2) (by simp [aOf]) (by simp [aOf]) h1 h2
      have h1 := interior_error_bound (θ := θ) (h := h) hM4 hsgn hx2 (by linarith) hε hθε hE_pos hCM hCC0
        hbdM hbdC0 hU₀2 p hE_bd
      have hsum_le : A_large + A_small ≤ A_large + A_small + A_tail := le_add_of_nonneg_right hAtail_nn
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)) (by positivity))
    · have hgt : K < |p.1| ∨ K < |p.2| := by
        rw [not_and_or] at hK; exact hK.imp not_le.mp not_le.mp
      have h1 := tail_error_bound (θ := θ) (h := h) hM6 hsgn hx2 (by linarith) hε hK_pos hK_pow_le hCM hCC0
        hbdM hbdC0 p hgt
      have hsum_le : A_tail ≤ A_large + A_small + A_tail :=
        le_add_of_nonneg_left (add_nonneg hAlarge_nn hAsmall_nn)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)) (by positivity))
  have hdom_final : Integrable (fun p : ℝ × ℝ =>
      (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) *
        ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) (volume.prod volume) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  have hnorm_master := congrArg norm hmaster
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, norm_pow, norm_mul,
    norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hnorm_master
  rw [hnorm_master]
  have hint_le : ‖∫ p : ℝ × ℝ, Wx M lam x p * (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t))
        ∂(volume.prod volume)‖ ≤
      (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) * I_sq ^ 2 := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le hdom_final (Filter.Eventually.of_forall hpt_bd)
    have h2 : ∫ p : ℝ × ℝ, (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) *
          ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) ∂(volume.prod volume) =
        (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) * I_sq ^ 2 := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)]
      simp_rw [integral_const_mul, integral_mul_const]
      dsimp only [I_sq]; ring
    exact h1.trans h2.le
  calc (1 / (2 * Real.pi) ^ 2) * ‖∫ p : ℝ × ℝ, Wx M lam x p *
        (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (Fp p t - Mp p t)) ∂(volume.prod volume)‖
      ≤ (1 / (2 * Real.pi) ^ 2) * ((4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) * I_sq ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ ((1 / (2 * Real.pi) ^ 2) * (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * (I_sq + 1) ^ 2) *
          x ^ (θ + 1 / 8 + ε) := by
        have hsq_le : I_sq ^ 2 ≤ (I_sq + 1) ^ 2 := pow_le_pow_left₀ hIsq_nn (le_add_of_nonneg_right zero_le_one) 2
        have hpos1 : 0 ≤ (1 / (2 * Real.pi) ^ 2) * (4 * C_M ^ 2 * (A_large + A_small + A_tail)) := by positivity
        have hpos2 : 0 ≤ x ^ (θ + 1 / 8 + ε) := by positivity
        calc (1 / (2 * Real.pi) ^ 2) * ((4 * C_M ^ 2 * (A_large + A_small + A_tail)) * x ^ (θ + 1 / 8 + ε) * I_sq ^ 2)
            = ((1 / (2 * Real.pi) ^ 2) * (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * I_sq ^ 2) * x ^ (θ + 1 / 8 + ε) := by ring
          _ ≤ ((1 / (2 * Real.pi) ^ 2) * (4 * C_M ^ 2 * (A_large + A_small + A_tail)) * (I_sq + 1) ^ 2) * x ^ (θ + 1 / 8 + ε) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hpos1) hpos2
    _ ≤ C_tot * x ^ (θ + 1 / 8 + ε) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end LeeRatiosPrimeCountEndpoint

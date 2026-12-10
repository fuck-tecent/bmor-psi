import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope

/- The unshifted transform and vertical Cauchy argument are reused from public
AlpogeRouteRatiosSqrtPrimitiveMellinInversion.lean (commit 0e43c602, blob 32553bac),
double_mellin_inversion, vertical_line_shift and log_mul_exp_absorb. -/
namespace ShiftedLogMellin
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
open scoped BigOperators Topology Classical
noncomputable section
/-! ### Section 1: Double Mellin transform of the square-root selector and inversion -/

def sqrtSel (x y : ℝ) : ℂ :=
  ((Real.sqrt (x * y) : ℝ) : ℂ) * selW (x + y)

private def innerMellin (t : ℂ) (x : ℝ) : ℂ :=
  mellin (fun y : ℝ => sqrtSel x y) t

private lemma integral_Ioi_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), f y) = c • ∫ x in Ioi (0 : ℝ), f (c * x) := by
  have himg : (fun x : ℝ => c * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos hc hx
    · intro hy
      exact ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, mul_inv_cancel_left₀ hc.ne' y⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => c * t) c (Ioi (0 : ℝ)) x := by
    intro x _
    simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
  have hinj : (Ioi (0 : ℝ)).InjOn (fun x : ℝ => c * x) :=
    fun _ _ _ _ hxy => mul_left_cancel₀ hc.ne' hxy
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    abs_of_pos hc, integral_smul]

private lemma norm_sqrtSel_integrand_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℂ) :
    ‖(y : ℂ) ^ (t - 1) • sqrtSel x y‖ ≤
      (Real.sqrt x * Real.exp 20 * Real.exp (-20 * x)) *
        (y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) := by
  simp only [smul_eq_mul, sqrtSel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt : Real.sqrt (x * y) = Real.sqrt x * y ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hx.le, Real.sqrt_eq_rpow y]
  have hy_pow : y ^ (t.re - 1) * y ^ (1 / 2 : ℝ) = y ^ (t.re - 1 / 2) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hw : ‖selW (x + y)‖ ≤ Real.exp 20 * Real.exp (-20 * x) * Real.exp (-20 * y) := by
    calc
      ‖selW (x + y)‖ ≤ Real.exp (20 * (1 - (x + y))) := selW_norm_le (x + y)
      _ = Real.exp 20 * Real.exp (-20 * x) * Real.exp (-20 * y) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
  calc
    y ^ (t.re - 1) * (Real.sqrt (x * y) * ‖selW (x + y)‖)
        = Real.sqrt x * (y ^ (t.re - 1) * y ^ (1 / 2 : ℝ)) * ‖selW (x + y)‖ := by
            rw [hsqrt]; ring
    _ = Real.sqrt x * y ^ (t.re - 1 / 2) * ‖selW (x + y)‖ := by rw [hy_pow]
    _ ≤ Real.sqrt x * y ^ (t.re - 1 / 2) *
          (Real.exp 20 * Real.exp (-20 * x) * Real.exp (-20 * y)) := by gcongr
    _ = (Real.sqrt x * Real.exp 20 * Real.exp (-20 * x)) *
          (y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) := by ring

private lemma sqrtSel_mellinConvergent {x : ℝ} (hx : 0 < x) {t : ℂ} (ht : 0 < t.re) :
    MellinConvergent (fun y : ℝ => sqrtSel x y) t := by
  unfold MellinConvergent
  have hdom : IntegrableOn (fun y : ℝ => y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < t.re - 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
  refine (hdom.const_mul (Real.sqrt x * Real.exp 20 * Real.exp (-20 * x))).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro y hy
    have hcp : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (t - 1)) y :=
      (continuousAt_cpow_const (a := (y : ℂ)) (b := t - 1) (Or.inl hy)).comp
        Complex.continuous_ofReal.continuousAt
    have hsw : ContinuousAt (fun u : ℝ => sqrtSel x u) y := by
      unfold sqrtSel
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).mul
        (selW_continuous.comp (continuous_const.add continuous_id))).continuousAt
    exact (hcp.smul hsw).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_sqrtSel_integrand_le hx hy t

private lemma norm_innerMellin_le {x : ℝ} (hx : 0 < x) {t : ℂ} (ht : 0 < t.re) :
    ‖innerMellin t x‖ ≤
      (Real.exp 20 * ∫ y in Ioi (0 : ℝ), y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) *
        Real.sqrt x * Real.exp (-20 * x) := by
  have hdom : IntegrableOn (fun y : ℝ => y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < t.re - 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
  have hle : ‖innerMellin t x‖ ≤
      ∫ y in Ioi (0 : ℝ),
        (Real.sqrt x * Real.exp 20 * Real.exp (-20 * x)) *
          (y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) := by
    unfold innerMellin mellin
    refine norm_integral_le_of_norm_le (hdom.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_sqrtSel_integrand_le hx hy t
  rw [integral_const_mul] at hle
  linarith

private lemma innerMellin_continuousAt {x : ℝ} (hx : 0 < x) {t : ℂ} (ht : 0 < t.re) :
    ContinuousAt (innerMellin t) x := by
  have hdom : IntegrableOn (fun y : ℝ =>
      (Real.sqrt (2 * x) * Real.exp 20) * (y ^ (t.re - 1 / 2) * Real.exp (-20 * y))) (Ioi 0) := by
    have hb : IntegrableOn (fun y : ℝ => y ^ (t.re - 1 / 2) * Real.exp (-20 * y)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith : -1 < t.re - 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
    exact hb.const_mul _
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun (u : ℝ) (y : ℝ) => (y : ℂ) ^ (t - 1) • sqrtSel u y)
    (bound := fun (y : ℝ) => (Real.sqrt (2 * x) * Real.exp 20) * (y ^ (t.re - 1 / 2) * Real.exp (-20 * y)))
    ?_ ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < 2 * x)] with u hu
    exact (sqrtSel_mellinConvergent (by linarith [hu.1]) ht).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < 2 * x)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 := norm_sqrtSel_integrand_le hu0 hy t
    have hsq : Real.sqrt u ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hu.2.le
    have hexp : Real.exp (-20 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcoef : Real.sqrt u * Real.exp 20 * Real.exp (-20 * u) ≤ Real.sqrt (2 * x) * Real.exp 20 := by
      calc
        Real.sqrt u * Real.exp 20 * Real.exp (-20 * u)
            ≤ Real.sqrt (2 * x) * Real.exp 20 * 1 := by gcongr
        _ = Real.sqrt (2 * x) * Real.exp 20 := mul_one _
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    unfold sqrtSel
    simp only [smul_eq_mul]
    have hc : Continuous (fun u : ℝ =>
        (y : ℂ) ^ (t - 1) * (((Real.sqrt (u * y) : ℝ) : ℂ) * selW (u + y))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_id.mul continuous_const))).mul
          (selW_continuous.comp (continuous_id.add continuous_const)))
    exact hc.continuousAt

private lemma innerMellin_continuous_vertical {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Continuous (fun v : ℝ => innerMellin ((σ : ℂ) + (v : ℂ) * I) a) := by
  have hdom : IntegrableOn (fun y : ℝ =>
      (Real.sqrt a * Real.exp 20 * Real.exp (-20 * a)) *
        (y ^ (σ - 1 / 2) * Real.exp (-20 * y))) (Ioi 0) := by
    have hb : IntegrableOn (fun y : ℝ => y ^ (σ - 1 / 2) * Real.exp (-20 * y)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith : -1 < σ - 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
    exact hb.const_mul _
  refine MeasureTheory.continuous_of_dominated
    (F := fun (v : ℝ) (y : ℝ) => (y : ℂ) ^ (((σ : ℂ) + (v : ℂ) * I) - 1) • sqrtSel a y)
    (bound := fun (y : ℝ) => (Real.sqrt a * Real.exp 20 * Real.exp (-20 * a)) *
      (y ^ (σ - 1 / 2) * Real.exp (-20 * y)))
    ?_ ?_ hdom ?_
  · intro v
    exact (sqrtSel_mellinConvergent ha (by simp; exact hσ)).aestronglyMeasurable
  · intro v
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa using norm_sqrtSel_integrand_le ha hy ((σ : ℂ) + (v : ℂ) * I)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hcp : Continuous (fun v : ℝ => (y : ℂ) ^ (((σ : ℂ) + (v : ℂ) * I) - 1)) :=
      ((differentiable_id.const_cpow (Or.inl hyC)).continuous).comp (by fun_prop)
    exact hcp.smul continuous_const

private lemma innerMellin_mellinConvergent {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    MellinConvergent (innerMellin t) s := by
  unfold MellinConvergent
  set C : ℝ := Real.exp 20 * ∫ y in Ioi (0 : ℝ), y ^ (t.re - 1 / 2) * Real.exp (-20 * y)
  have hdom : IntegrableOn (fun x : ℝ => C * (x ^ (s.re - 1 / 2) * Real.exp (-20 * x))) (Ioi 0) := by
    have hb : IntegrableOn (fun x : ℝ => x ^ (s.re - 1 / 2) * Real.exp (-20 * x)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith : -1 < s.re - 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
    exact hb.const_mul C
  refine hdom.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hcp : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (s - 1)) x :=
      (continuousAt_cpow_const (a := (x : ℂ)) (b := s - 1) (Or.inl hx)).comp
        Complex.continuous_ofReal.continuousAt
    exact (hcp.smul (innerMellin_continuousAt hx ht)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.one_re]
    have h1 := norm_innerMellin_le hx ht
    have hpow : x ^ (s.re - 1) * Real.sqrt x = x ^ (s.re - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      congr 1
      ring
    calc
      x ^ (s.re - 1) * ‖innerMellin t x‖
          ≤ x ^ (s.re - 1) * (C * Real.sqrt x * Real.exp (-20 * x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)
      _ = C * ((x ^ (s.re - 1) * Real.sqrt x) * Real.exp (-20 * x)) := by ring
      _ = C * (x ^ (s.re - 1 / 2) * Real.exp (-20 * x)) := by rw [hpow]

private lemma integrableOn_beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun z : ℝ => z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun z : ℝ => z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1))) (Ioi 0) := by
    intro z hz
    have hz0 : 0 < z := hz
    have h1z : 0 < 1 + z := by linarith
    have hc1 : ContinuousAt (fun u : ℝ => u ^ (b - 1 / 2)) z :=
      Real.continuousAt_rpow_const z (b - 1 / 2) (Or.inl hz0.ne')
    have hc2 : ContinuousAt (fun u : ℝ => (1 + u) ^ (-(a + b + 1))) z :=
      (Real.continuousAt_rpow_const (1 + z) (-(a + b + 1)) (Or.inl h1z.ne')).comp
        (continuousAt_const.add continuousAt_id)
    exact (hc1.mul hc2).continuousWithinAt
  have h1 : IntegrableOn (fun z : ℝ => z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1))) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun z : ℝ => z ^ (b - 1 / 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1 / 2)).1
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 < z := hz.1
    have h1z : 1 ≤ 1 + z := by linarith
    have hnn : 0 ≤ z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hle1 : (1 + z) ^ (-(a + b + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1z (by linarith)
    exact (mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hz0.le _)).trans_eq (mul_one _)
  have h2 : IntegrableOn (fun z : ℝ => z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1))) (Ioi 1) := by
    have hdom : IntegrableOn (fun z : ℝ => z ^ (-(a + 3 / 2))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    have hnn : 0 ≤ z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hle : (1 + z) ^ (-(a + b + 1)) ≤ z ^ (-(a + b + 1)) :=
      Real.rpow_le_rpow_of_nonpos hz0 (by linarith) (by linarith)
    calc
      z ^ (b - 1 / 2) * (1 + z) ^ (-(a + b + 1))
          ≤ z ^ (b - 1 / 2) * z ^ (-(a + b + 1)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hz0.le _)
      _ = z ^ (-(a + 3 / 2)) := by
            rw [← Real.rpow_add hz0]
            congr 1
            ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

private lemma integrable_scaled_kernel {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    Integrable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (s + t) * (p.2 : ℂ) ^ (t - 1 / 2) * selW (p.1 * (1 + p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let H : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) ^ (s + t) * (p.2 : ℂ) ^ (t - 1 / 2) * selW (p.1 * (1 + p.2))
  have hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hc1 : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s + t)) (x, z) :=
      ContinuousAt.comp (g := fun w : ℂ => w ^ (s + t)) (f := fun p : ℝ × ℝ => (p.1 : ℂ))
        (continuousAt_cpow_const (Or.inl hx))
        ((Complex.continuous_ofReal.comp continuous_fst).continuousAt)
    have hc2 : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (t - 1 / 2)) (x, z) :=
      ContinuousAt.comp (g := fun w : ℂ => w ^ (t - 1 / 2)) (f := fun p : ℝ × ℝ => (p.2 : ℂ))
        (continuousAt_cpow_const (Or.inl hz))
        ((Complex.continuous_ofReal.comp continuous_snd).continuousAt)
    have hc3 : ContinuousAt (fun p : ℝ × ℝ => selW (p.1 * (1 + p.2))) (x, z) :=
      (selW_continuous.comp (continuous_fst.mul (continuous_const.add continuous_snd))).continuousAt
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hH_norm : ∀ x : ℝ, 0 < x → ∀ z : ℝ, 0 < z →
      ‖H (x, z)‖ ≤ Real.exp 20 * z ^ (t.re - 1 / 2) *
        (x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) := by
    intro x hx z hz
    dsimp [H]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_cpow_eq_rpow_re_of_pos hz]
    have hw : ‖selW (x * (1 + z))‖ ≤ Real.exp 20 * Real.exp (-20 * (1 + z) * x) := by
      calc
        ‖selW (x * (1 + z))‖ ≤ Real.exp (20 * (1 - x * (1 + z))) := selW_norm_le _
        _ = Real.exp 20 * Real.exp (-20 * (1 + z) * x) := by rw [← Real.exp_add]; congr 1; ring
    have hre1 : (s + t).re = s.re + t.re := by simp
    have hre2 : (t - 1 / 2).re = t.re - 1 / 2 := by simp
    rw [hre1, hre2]
    calc
      x ^ (s.re + t.re) * z ^ (t.re - 1 / 2) * ‖selW (x * (1 + z))‖
          ≤ x ^ (s.re + t.re) * z ^ (t.re - 1 / 2) *
              (Real.exp 20 * Real.exp (-20 * (1 + z) * x)) := by gcongr
      _ = Real.exp 20 * z ^ (t.re - 1 / 2) * (x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) := by
            ring
  have hscale_real (z : ℝ) (hz : 0 < z) :
      (∫ x in Ioi (0 : ℝ), x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) =
        (1 + z) ^ (-(s.re + t.re + 1)) * ∫ r in Ioi (0 : ℝ), r ^ (s.re + t.re) * Real.exp (-20 * r) := by
    have h1z : 0 < 1 + z := by linarith
    have hsub := integral_Ioi_comp_mul_left (fun r : ℝ => r ^ (s.re + t.re) * Real.exp (-20 * r)) h1z
    rw [smul_eq_mul] at hsub
    have hcongr : (∫ x in Ioi (0 : ℝ), ((1 + z) * x) ^ (s.re + t.re) * Real.exp (-20 * ((1 + z) * x))) =
        (1 + z) ^ (s.re + t.re) * ∫ x in Ioi (0 : ℝ), x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.mul_rpow h1z.le hx.le]
      ring_nf
    rw [hcongr] at hsub
    have hpow_ne : (1 + z) ^ (s.re + t.re + 1) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    have hpow_mul : (1 + z) * (1 + z) ^ (s.re + t.re) = (1 + z) ^ (s.re + t.re + 1) := by
      nth_rw 1 [← Real.rpow_one (1 + z)]
      rw [← Real.rpow_add h1z]
      congr 1
      ring
    rw [Real.rpow_neg h1z.le, ← div_eq_inv_mul, eq_div_iff hpow_ne]
    calc
      (∫ x in Ioi (0 : ℝ), x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) *
          (1 + z) ^ (s.re + t.re + 1)
          = (1 + z) * ((1 + z) ^ (s.re + t.re) *
              ∫ x in Ioi (0 : ℝ), x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) := by
            rw [← hpow_mul]; ring
      _ = ∫ r in Ioi (0 : ℝ), r ^ (s.re + t.re) * Real.exp (-20 * r) := hsub.symm
  have hx_int_all (z : ℝ) (hz : 0 < z) : IntegrableOn (fun x => H (x, z)) (Ioi 0) := by
    have h1z : 0 < 20 * (1 + z) := by linarith
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith : -1 < s.re + t.re) (by norm_num : (0 : ℝ) < 1) h1z
    refine (hdom.const_mul (Real.exp 20 * z ^ (t.re - 1 / 2))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hc1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (s + t)) x :=
        ContinuousAt.comp (g := fun w : ℂ => w ^ (s + t)) (f := fun u : ℝ => (u : ℂ))
          (continuousAt_cpow_const (Or.inl hx)) Complex.continuous_ofReal.continuousAt
      have hc2 : ContinuousAt (fun u : ℝ => selW (u * (1 + z))) x :=
        (selW_continuous.comp (continuous_id.mul (continuous_const (y := 1 + z)))).continuousAt
      exact ((hc1.mul (continuousAt_const (y := (z : ℂ) ^ (t - 1 / 2)))).mul hc2).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hH_norm x hx z hz
  change Integrable H _
  rw [integrable_prod_iff' hH_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hx_int_all z hz
  · set C₀ : ℝ := Real.exp 20 * ∫ r in Ioi (0 : ℝ), r ^ (s.re + t.re) * Real.exp (-20 * r)
    have hdom : IntegrableOn
        (fun z : ℝ => C₀ * (z ^ (t.re - 1 / 2) * (1 + z) ^ (-(s.re + t.re + 1)))) (Ioi 0) :=
      (integrableOn_beta_real hs ht).const_mul C₀
    refine hdom.mono' hH_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    have h1z : 0 < 20 * (1 + z) := by linarith
    have hdomx : IntegrableOn (fun x : ℝ => x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith : -1 < s.re + t.re) (by norm_num : (0 : ℝ) < 1) h1z
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), ‖H (x, z)‖ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hle : (∫ x in Ioi (0 : ℝ), ‖H (x, z)‖) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp 20 * z ^ (t.re - 1 / 2) *
          (x ^ (s.re + t.re) * Real.exp (-20 * (1 + z) * x)) :=
      setIntegral_mono_on (hx_int_all z hz0).norm (hdomx.const_mul _) measurableSet_Ioi
        (fun x hx => hH_norm x hx z hz0)
    rw [integral_const_mul, hscale_real z hz0] at hle
    dsimp [C₀]
    linarith

private lemma mellin_innerMellin_eq_Wfn {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    mellin (innerMellin t) s = Wfn s t := by
  have hinner_scaled : ∀ x : ℝ, 0 < x →
      (x : ℂ) ^ (s - 1) • innerMellin t x =
        ∫ z in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * (z : ℂ) ^ (t - 1 / 2) * selW (x * (1 + z)) := by
    intro x hx
    unfold innerMellin mellin
    rw [integral_Ioi_comp_mul_left (fun y => (y : ℂ) ^ (t - 1) • sqrtSel x y) hx]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hsqrt : Real.sqrt (x * (x * z)) = x * z ^ (1 / 2 : ℝ) := by
      rw [show x * (x * z) = x ^ 2 * z by ring, Real.sqrt_mul (sq_nonneg x),
        Real.sqrt_sq hx.le, Real.sqrt_eq_rpow]
    have hxz : ((x * z : ℝ) : ℂ) ^ (t - 1) = (x : ℂ) ^ (t - 1) * (z : ℂ) ^ (t - 1) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hx.le hz.le (t - 1)
    have hzp : (z : ℂ) ^ (t - 1) * ((z ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (z : ℂ) ^ (t - 1 / 2) := by
      rw [Complex.ofReal_cpow hz.le, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
        ← Complex.cpow_add _ _ hzC]
      congr 1
      ring
    have hxp : (x : ℂ) ^ (s - 1) * ((x : ℂ) * ((x : ℂ) ^ (t - 1) * (x : ℂ))) = (x : ℂ) ^ (s + t) := by
      calc
        (x : ℂ) ^ (s - 1) * ((x : ℂ) * ((x : ℂ) ^ (t - 1) * (x : ℂ)))
            = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (t - 1) * (x : ℂ) ^ (1 : ℂ) := by
                rw [Complex.cpow_one]; ring
        _ = (x : ℂ) ^ (s - 1 + 1 + (t - 1) + 1) := by
                rw [← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC]
        _ = (x : ℂ) ^ (s + t) := by congr 1; ring
    unfold sqrtSel
    rw [hsqrt, hxz, show x + x * z = x * (1 + z) by ring]
    push_cast
    calc
      (x : ℂ) ^ (s - 1) * ((x : ℂ) * ((x : ℂ) ^ (t - 1) * (z : ℂ) ^ (t - 1) *
          ((x : ℂ) * ((z ^ (1 / 2 : ℝ) : ℝ) : ℂ) * selW (x * (1 + z)))))
          = ((x : ℂ) ^ (s - 1) * ((x : ℂ) * ((x : ℂ) ^ (t - 1) * (x : ℂ)))) *
              ((z : ℂ) ^ (t - 1) * ((z ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * selW (x * (1 + z)) := by ring
      _ = (x : ℂ) ^ (s + t) * (z : ℂ) ^ (t - 1 / 2) * selW (x * (1 + z)) := by rw [hxp, hzp]
  let H : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (s + t) * (p.2 : ℂ) ^ (t - 1 / 2) * selW (p.1 * (1 + p.2))
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_scaled_kernel hs ht
  have houter : mellin (innerMellin t) s = ∫ z in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H (x, z) := by
    calc
      mellin (innerMellin t) s
          = ∫ x in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), H (x, z) :=
            setIntegral_congr_fun measurableSet_Ioi fun x hx => hinner_scaled x hx
      _ = ∫ z in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H (x, z) :=
            MeasureTheory.integral_integral_swap hH_int
  have hinner_x (z : ℝ) (hz : 0 < z) :
      (∫ x in Ioi (0 : ℝ), H (x, z)) =
        ((z : ℂ) ^ (t - 1 / 2) * ((1 + z : ℝ) : ℂ) ^ (-(s + t + 1))) * mellin selW (s + t + 1) := by
    have h1z : 0 < 1 + z := by linarith
    have h1zC : ((1 + z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z.ne'
    have hsub := integral_Ioi_comp_mul_left (fun r : ℝ => (r : ℂ) ^ (s + t) * selW r) h1z
    rw [Complex.real_smul] at hsub
    have hcongr : (∫ x in Ioi (0 : ℝ), (((1 + z) * x : ℝ) : ℂ) ^ (s + t) * selW ((1 + z) * x)) =
        ((1 + z : ℝ) : ℂ) ^ (s + t) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * selW (x * (1 + z)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1z.le hx.le, mul_comm (1 + z) x]
      ring
    rw [hcongr] at hsub
    have hmel : (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s + t) * selW r) = mellin selW (s + t + 1) := by
      unfold mellin
      simp only [smul_eq_mul, add_sub_cancel_right]
    rw [hmel] at hsub
    have hx_eval : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * selW (x * (1 + z))) =
        ((1 + z : ℝ) : ℂ) ^ (-(s + t + 1)) * mellin selW (s + t + 1) := by
      have hpow : ((1 + z : ℝ) : ℂ) * ((1 + z : ℝ) : ℂ) ^ (s + t) =
          ((1 + z : ℝ) : ℂ) ^ (s + t + 1) := by
        nth_rw 1 [← Complex.cpow_one ((1 + z : ℝ) : ℂ)]
        rw [← Complex.cpow_add _ _ h1zC]
        congr 1
        ring
      have hpow_ne : ((1 + z : ℝ) : ℂ) ^ (s + t + 1) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (.inl h1zC)
      rw [Complex.cpow_neg, ← div_eq_inv_mul, eq_div_iff hpow_ne]
      calc
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * selW (x * (1 + z))) *
            ((1 + z : ℝ) : ℂ) ^ (s + t + 1)
            = ((1 + z : ℝ) : ℂ) * (((1 + z : ℝ) : ℂ) ^ (s + t) *
                ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * selW (x * (1 + z))) := by
              rw [← hpow]; ring
        _ = mellin selW (s + t + 1) := hsub.symm
    have hfactor : (∫ x in Ioi (0 : ℝ), H (x, z)) =
        (z : ℂ) ^ (t - 1 / 2) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + t) * selW (x * (1 + z)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      dsimp [H]
      ring
    rw [hfactor, hx_eval]
    ring
  rw [houter, setIntegral_congr_fun measurableSet_Ioi (fun z (hz : z ∈ Ioi (0 : ℝ)) => hinner_x z hz),
    integral_mul_const]
  have hbeta_int :
      (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (t - 1 / 2) * ((1 + z : ℝ) : ℂ) ^ (-(s + t + 1))) =
        Complex.betaIntegral (t + 1 / 2) (s + 1 / 2) := by
    rw [← integral_Ioi_beta (t + 1 / 2) (s + 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    congr 2 <;> ring
  have hbeta_gamma :
      Complex.betaIntegral (t + 1 / 2) (s + 1 / 2) =
        Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / Complex.Gamma (s + t + 1) := by
    have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := t + 1 / 2) (t := s + 1 / 2)
      (by simp; linarith) (by simp; linarith)
    have hsum : (t + 1 / 2) + (s + 1 / 2) = s + t + 1 := by ring
    rw [hsum] at hbg
    have hGne : Complex.Gamma (s + t + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [eq_div_iff hGne, mul_comm _ (Complex.Gamma (s + t + 1)), ← hbg, mul_comm]
  rw [hbeta_int, hbeta_gamma]
  rfl

lemma double_mellin_inversion {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 2) :
    (∫ p : ℝ × ℝ, (a : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I)) *
      (b : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I)) *
      Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I)) /
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = sqrtSel a b := by
  have hσ_pos : 0 < σ := by linarith
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  -- Step 1: Inner 1D Mellin inversion in s for each fixed t = σ + i v
  have hstep1 (v : ℝ) :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ u : ℝ, (a : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) *
          Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)) =
        innerMellin ((σ : ℂ) + (v : ℂ) * I) a := by
    have hvert : VerticalIntegrable (mellin (innerMellin ((σ : ℂ) + (v : ℂ) * I))) σ := by
      have heq : (fun u : ℝ => mellin (innerMellin ((σ : ℂ) + (v : ℂ) * I)) ((σ : ℂ) + (u : ℂ) * I)) =
          fun u : ℝ => Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I) :=
        funext fun u => mellin_innerMellin_eq_Wfn (by simp; exact hσ_pos) (by simp; exact hσ_pos)
      change Integrable (fun u : ℝ => mellin (innerMellin ((σ : ℂ) + (v : ℂ) * I)) ((σ : ℂ) + (u : ℂ) * I))
      rw [heq]
      have hcont : Continuous (fun u : ℝ => Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun u =>
          (Wfn_differentiableAt_left (s := (σ : ℂ) + (u : ℂ) * I) (t := (σ : ℂ) + (v : ℂ) * I)
            (by simp; exact hσ_pos) (by simp; exact hσ_pos)).continuousAt.comp
            (f := fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) (by fun_prop)
      refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (WConst * Real.exp (-(1 / 2) * |v|))).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with u
      have hb' := Wfn_exp_bound (s := (σ : ℂ) + (u : ℂ) * I) (t := (σ : ℂ) + (v : ℂ) * I)
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
      linarith
    have hinv := mellinInv_mellin_eq σ (innerMellin ((σ : ℂ) + (v : ℂ) * I)) ha
      (innerMellin_mellinConvergent (by simp; exact hσ_pos) (by simp; exact hσ_pos))
      hvert (innerMellin_continuousAt ha (by simp; exact hσ_pos))
    unfold mellinInv at hinv
    simp only [Complex.real_smul, smul_eq_mul] at hinv
    rw [← hinv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mellin_innerMellin_eq_Wfn (by simp; exact hσ_pos) (by simp; exact hσ_pos)]
  -- Step 2: Outer 1D Mellin inversion in t
  have hstep2 :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, (b : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) * innerMellin ((σ : ℂ) + (v : ℂ) * I) a) =
        sqrtSel a b := by
    have hvert : VerticalIntegrable (mellin (fun y : ℝ => sqrtSel a y)) σ := by
      change Integrable (fun v : ℝ => innerMellin ((σ : ℂ) + (v : ℂ) * I) a)
      set Iu : ℝ := ∫ u : ℝ, Real.exp (-(1 / 2) * |u|)
      have hIu_int : Integrable (fun u : ℝ => Real.exp (-(1 / 2) * |u|)) :=
        integrable_exp_neg_mul_abs (by norm_num)
      refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((1 / (2 * Real.pi)) * (a ^ (-σ) * WConst * Iu))).mono'
        (innerMellin_continuous_vertical ha hσ_pos).aestronglyMeasurable ?_
      filter_upwards with v
      rw [← hstep1 v, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
      have hint_le :
          ‖∫ u : ℝ, (a : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) *
            Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)‖ ≤
          (a ^ (-σ) * WConst * Real.exp (-(1 / 2) * |v|)) * Iu := by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (hIu_int.const_mul _) ?_
        filter_upwards with u
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
        have hre : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
        rw [hre]
        have hb' := Wfn_exp_bound (s := (σ : ℂ) + (u : ℂ) * I) (t := (σ : ℂ) + (v : ℂ) * I)
          (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
        calc
          a ^ (-σ) * ‖Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)‖
              ≤ a ^ (-σ) * (WConst * Real.exp (-(1 / 2) * |u|) * Real.exp (-(1 / 2) * |v|)) :=
                mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg ha.le _)
          _ = (a ^ (-σ) * WConst * Real.exp (-(1 / 2) * |v|)) * Real.exp (-(1 / 2) * |u|) := by ring
      calc
        1 / (2 * Real.pi) * ‖∫ u : ℝ, (a : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) *
            Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)‖
            ≤ 1 / (2 * Real.pi) * ((a ^ (-σ) * WConst * Real.exp (-(1 / 2) * |v|)) * Iu) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 1 / (2 * Real.pi) * (a ^ (-σ) * WConst * Iu) * Real.exp (-(1 / 2) * |v|) := by ring
    have hcont_b : ContinuousAt (fun y : ℝ => sqrtSel a y) b := by
      unfold sqrtSel
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).mul
        (selW_continuous.comp (continuous_const.add continuous_id))).continuousAt
    have hinv := mellinInv_mellin_eq σ (fun y : ℝ => sqrtSel a y) hb
      (sqrtSel_mellinConvergent ha (by simp; exact hσ_pos)) hvert hcont_b
    unfold mellinInv at hinv
    simp only [Complex.real_smul, smul_eq_mul] at hinv
    exact hinv
  -- Step 3: Combine via Fubini on ℝ × ℝ
  let F : ℝ × ℝ → ℂ := fun p =>
    (a : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I)) * (b : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I)) *
      Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I)
  have hF_cont : Continuous F := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have h1 : Continuous (fun p : ℝ × ℝ => (a : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I))) :=
      ((differentiable_id.const_cpow (Or.inl haC)).continuous).comp (by fun_prop)
    have h2 : Continuous (fun p : ℝ × ℝ => (b : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I))) :=
      ((differentiable_id.const_cpow (Or.inl hbC)).continuous).comp (by fun_prop)
    exact (h1.mul h2).mul (Wfn_continuous_on_lines hσ_pos hσ_pos)
  have hF_int : Integrable F := by
    have hexp := (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
    refine (hexp.const_mul (a ^ (-σ) * b ^ (-σ) * WConst)).mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha,
      Complex.norm_cpow_eq_rpow_re_of_pos hb]
    have hre1 : (-((σ : ℂ) + (p.1 : ℂ) * I)).re = -σ := by simp
    have hre2 : (-((σ : ℂ) + (p.2 : ℂ) * I)).re = -σ := by simp
    rw [hre1, hre2]
    have hb' := Wfn_exp_bound (s := (σ : ℂ) + (p.1 : ℂ) * I) (t := (σ : ℂ) + (p.2 : ℂ) * I)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    calc
      a ^ (-σ) * b ^ (-σ) * ‖Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I)‖
          ≤ a ^ (-σ) * b ^ (-σ) *
              (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (a ^ (-σ) * b ^ (-σ) * WConst) *
            (Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) := by ring
  have hprod : (∫ p : ℝ × ℝ, F p) = ∫ v : ℝ, ∫ u : ℝ, F (u, v) := by
    change (∫ p : ℝ × ℝ, F p ∂(volume.prod volume)) = _
    rw [MeasureTheory.integral_prod F hF_int,
      MeasureTheory.integral_integral_swap (f := fun u v => F (u, v)) hF_int]
  have hinner_eq (v : ℝ) :
      (∫ u : ℝ, F (u, v)) =
        (b : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) *
          (∫ u : ℝ, (a : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) *
            Wfn ((σ : ℂ) + (u : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp [F]
    ring
  calc
    (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ v : ℝ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, F (u, v))) := by
          rw [hprod, integral_const_mul, ← mul_assoc]
          push_cast
          ring
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ v : ℝ, (b : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) *
            innerMellin ((σ : ℂ) + (v : ℂ) * I) a) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [hinner_eq v, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc, hstep1 v]
    _ = sqrtSel a b := hstep2

/-! ### Section 2: Interchange of double Dirichlet series and double integral on Re s = Re t = 5/4 -/

def weightFn (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
    (selW (((p.1 : ℝ) + (p.2 : ℝ)) / N)).re *
    ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2

lemma vertical_line_shift
    {U : Set ℂ} {f : ℂ → ℂ} {σ₀ σ₁ C α : ℝ}
    (hα : 0 < α)
    (hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U)
    (hdiff : DifferentiableOn ℂ f U)
    (hbound : ∀ σ y : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-α * |y|)) :
    (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
  have hcont_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Continuous (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact hdiff.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => hsubU _ (by simp [hlo]) (by simp [hhi]))
  have hint_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Integrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact ((integrable_exp_neg_mul_abs hα).const_mul C).mono'
      (hcont_line σ hlo hhi).aestronglyMeasurable
      (Eventually.of_forall fun y => hbound σ y hlo hhi)
  have hint0 : Integrable (fun y : ℝ => f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₀ (min_le_left _ _) (le_max_left _ _)
  have hint1 : Integrable (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₁ (min_le_right _ _) (le_max_right _ _)
  let Hbot : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I)
  let Htop : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I)
  let V1 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
  let V0 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
  have hrect : ∀ n : ℕ, (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n = 0 := by
    intro n
    let z0 : ℂ := (σ₀ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I
    let w0 : ℂ := (σ₁ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I
    have hzre : z0.re = σ₀ := by simp [z0]
    have hzim : z0.im = -(n : ℝ) := by simp [z0]
    have hwre : w0.re = σ₁ := by simp [w0]
    have hwim : w0.im = (n : ℝ) := by simp [w0]
    have hsub : uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im ⊆ U := by
      rintro s ⟨hre, _⟩
      rw [hzre, hwre, Set.uIcc] at hre
      exact hsubU s hre.1 hre.2
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z0 w0 (hdiff.mono hsub)
    simpa [Hbot, Htop, V1, V0, hzre, hzim, hwre, hwim] using h0
  have hhoriz : ∀ c : ℝ, |c| = 1 →
      Tendsto (fun n : ℕ => ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))
        atTop (nhds 0) := by
    intro c hc
    refine squeeze_zero_norm
      (a := fun n : ℕ => (C * |σ₁ - σ₀|) * Real.exp (-α * (n : ℝ))) ?_ ?_
    · intro n
      have hb : ∀ σ ∈ Set.uIoc σ₀ σ₁,
          ‖f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-α * (n : ℝ)) := by
        intro σ hσ
        have hmem := Set.uIoc_subset_uIcc hσ
        rw [Set.uIcc] at hmem
        have hstep := hbound σ (c * (n : ℝ)) hmem.1 hmem.2
        have hcn : |c * (n : ℝ)| = (n : ℝ) := by
          rw [abs_mul, hc, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        rwa [hcn] at hstep
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      simpa [mul_assoc, mul_left_comm, mul_comm] using hi
    · have hexp : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -α < 0))
      simpa using hexp.const_mul (C * |σ₁ - σ₀|)
  have hHbot : Tendsto Hbot atTop (nhds 0) := by
    have h1 := hhoriz (-1) (by norm_num)
    simpa [Hbot] using h1
  have hHtop : Tendsto Htop atTop (nhds 0) := by
    have h1 := hhoriz 1 (by norm_num)
    simpa [Htop] using h1
  have hV1 : Tendsto V1 atTop (nhds (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint1
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hV0 : Tendsto V0 atTop (nhds (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint0
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hcomb :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n) atTop
        (nhds (Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)))) := by
    have h1 := ((hHbot.sub hHtop).add (hV1.const_smul Complex.I)).sub (hV0.const_smul Complex.I)
    simpa using h1
  have hzero :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n)
        atTop (nhds 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heqI : Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  simp only [smul_eq_mul] at heqI
  exact (mul_left_cancel₀ Complex.I_ne_zero heqI).symm

lemma log_mul_exp_absorb {q : ℕ} (hq : 3 ≤ q) (y : ℝ) :
    Real.log ((q : ℝ) * (2 + |y|)) * Real.exp (-(1 / 2) * |y|) ≤
      (8 * (q : ℝ)) * Real.exp (-(1 / 4) * |y|) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpos : 0 < (q : ℝ) * (2 + |y|) := mul_pos hq0 (by positivity)
  have hlog : Real.log ((q : ℝ) * (2 + |y|)) ≤ (q : ℝ) * (2 + |y|) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlin : (2 + |y|) * Real.exp (-(1 / 4) * |y|) ≤ 8 := by
    have h1 : 1 + |y| / 4 ≤ Real.exp (|y| / 4) := by linarith [Real.add_one_le_exp (|y| / 4)]
    have hpos_e : 0 < Real.exp (|y| / 4) := Real.exp_pos _
    rw [show -(1 / 4) * |y| = -(|y| / 4) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos_e]
    nlinarith
  have hsplit : Real.exp (-(1 / 2) * |y|) = Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.log ((q : ℝ) * (2 + |y|)) * Real.exp (-(1 / 2) * |y|)
        ≤ ((q : ℝ) * (2 + |y|)) * (Real.exp (-(1 / 4) * |y|) * Real.exp (-(1 / 4) * |y|)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = (q : ℝ) * ((2 + |y|) * Real.exp (-(1 / 4) * |y|)) * Real.exp (-(1 / 4) * |y|) := by ring
    _ ≤ (q : ℝ) * 8 * Real.exp (-(1 / 4) * |y|) := by gcongr
    _ = (8 * (q : ℝ)) * Real.exp (-(1 / 4) * |y|) := by ring

end
end ShiftedLogMellin

import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversionAux

open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical

noncomputable section

/-! ### Section 1: Double Mellin transform of the square-root selector and inversion -/

private def sqrtSel (x y : ℝ) : ℂ :=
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

private lemma double_mellin_inversion {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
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

private def weightFn (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) *
    (selW (((p.1 : ℝ) + (p.2 : ℝ)) / N)).re *
    ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2

private def charPairKernel (N q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q) (s t : ℂ) : ℂ :=
  (N : ℂ) ^ (s + t) * Wfn s t *
    (deriv χ₁.LFunction s / χ₁.LFunction s) *
    (deriv χ₂.LFunction t / χ₂.LFunction t)

private lemma single_pair_inversion_on_five_fourths
    {N q : ℕ} [NeZero q] (hN : 2 ≤ N)
    (χ₁ χ₂ : DirichletCharacter ℂ q) :
    let σ : ℝ := 5 / 4
    let gχ : ℕ × ℕ → ℂ := fun p =>
      (weightFn N p : ℂ) * χ₁ (p.1 : ZMod q) * χ₂ (p.2 : ZMod q)
    Summable gχ ∧
      (∫ u : ℝ × ℝ,
        charPairKernel N q χ₁ χ₂ ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, gχ p := by
  intro σ gχ
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  let c₁ : ℕ → ℂ := fun n => χ₁ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  let c₂ : ℕ → ℂ := fun m => χ₂ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)
  have hc₁ : LSeriesSummable c₁ (σ : ℂ) :=
    nonprincipal_twist_vonMangoldt_summable χ₁ (by simp [σ]; norm_num)
  have hc₂ : LSeriesSummable c₂ (σ : ℂ) :=
    nonprincipal_twist_vonMangoldt_summable χ₂ (by simp [σ]; norm_num)
  let G : ℕ × ℕ → ℝ × ℝ → ℂ := fun p u =>
    let s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
    let t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
    LSeries.term c₁ s p.1 * LSeries.term c₂ t p.2 * (N : ℂ) ^ (s + t) * Wfn s t
  have hGc (p : ℕ × ℕ) : Continuous (G p) := by
    by_cases hp1 : p.1 = 0
    · simp only [G, hp1, LSeries.term_zero, zero_mul]; exact continuous_const
    · by_cases hp2 : p.2 = 0
      · simp only [G, hp2, LSeries.term_zero, mul_zero, zero_mul]; exact continuous_const
      · have h1 : Continuous (fun u : ℝ × ℝ => LSeries.term c₁ ((σ : ℂ) + (u.1 : ℂ) * I) p.1) := by
          simp only [LSeries.term_of_ne_zero hp1, div_eq_mul_inv, ← Complex.cpow_neg]
          exact continuous_const.mul
            (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp1))).continuous).comp
              (by fun_prop))
        have h2 : Continuous (fun u : ℝ × ℝ => LSeries.term c₂ ((σ : ℂ) + (u.2 : ℂ) * I) p.2) := by
          simp only [LSeries.term_of_ne_zero hp2, div_eq_mul_inv, ← Complex.cpow_neg]
          exact continuous_const.mul
            (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp2))).continuous).comp
              (by fun_prop))
        have h3 : Continuous (fun u : ℝ × ℝ => (N : ℂ) ^ (((σ : ℂ) + (u.1 : ℂ) * I) + ((σ : ℂ) + (u.2 : ℂ) * I))) :=
          ((differentiable_id.const_cpow (Or.inl hNC)).continuous).comp (by fun_prop)
        exact ((h1.mul h2).mul h3).mul (Wfn_continuous_on_lines (by norm_num [σ]) (by norm_num [σ]))
  have hexp_int : Integrable (fun u : ℝ × ℝ =>
      Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
  have hGn (p : ℕ × ℕ) (u : ℝ × ℝ) :
      ‖G p u‖ ≤
        ((N : ℝ) ^ (σ + σ) * WConst *
          (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) *
          (Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by
    dsimp [G]
    rw [norm_mul, norm_mul, norm_mul]
    have ht1 : ‖LSeries.term c₁ ((σ : ℂ) + (u.1 : ℂ) * I) p.1‖ = ‖LSeries.term c₁ (σ : ℂ) p.1‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    have ht2 : ‖LSeries.term c₂ ((σ : ℂ) + (u.2 : ℂ) * I) p.2‖ = ‖LSeries.term c₂ (σ : ℂ) p.2‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    have hNp : ‖(N : ℂ) ^ (((σ : ℂ) + (u.1 : ℂ) * I) + ((σ : ℂ) + (u.2 : ℂ) * I))‖ =
        (N : ℝ) ^ (σ + σ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
      simp
    have hW := Wfn_exp_bound (s := (σ : ℂ) + (u.1 : ℂ) * I) (t := (σ : ℂ) + (u.2 : ℂ) * I)
      (by simp [σ]; norm_num) (by simp [σ]; norm_num) (by simp [σ]; norm_num) (by simp [σ]; norm_num)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    rw [ht1, ht2, hNp]
    calc
      ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖ * (N : ℝ) ^ (σ + σ) *
          ‖Wfn ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I)‖
          ≤ ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖ * (N : ℝ) ^ (σ + σ) *
              (WConst * Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by
            gcongr
      _ = ((N : ℝ) ^ (σ + σ) * WConst *
            (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) *
            (Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)) := by ring
  have hGi (p : ℕ × ℕ) : Integrable (G p) :=
    (hexp_int.const_mul _).mono' (hGc p).aestronglyMeasurable (Eventually.of_forall (hGn p))
  have hprod_summ : Summable (fun p : ℕ × ℕ =>
      ‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖) :=
    hc₁.norm.mul_of_nonneg hc₂.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsum_int : Summable (fun p : ℕ × ℕ => ∫ u : ℝ × ℝ, ‖G p u‖) := by
    set J : ℝ := ∫ u : ℝ × ℝ, Real.exp (-(1 / 2) * |u.1|) * Real.exp (-(1 / 2) * |u.2|)
    have hmaj : Summable (fun p : ℕ × ℕ =>
        ((N : ℝ) ^ (σ + σ) * WConst * J) *
          (‖LSeries.term c₁ (σ : ℂ) p.1‖ * ‖LSeries.term c₂ (σ : ℂ) p.2‖)) :=
      hprod_summ.mul_left _
    refine hmaj.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
    have hle := integral_mono (hGi p).norm (hexp_int.const_mul _) (hGn p)
    rw [integral_const_mul] at hle
    dsimp only [J]
    linarith
  have hterm_eq (p : ℕ × ℕ) : (∫ u : ℝ × ℝ, G p u) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = gχ p := by
    by_cases hp1 : p.1 = 0
    · have hG0 : ∀ u, G p u = 0 := fun u => by simp [G, hp1]
      simp_rw [hG0]
      rw [integral_zero, zero_div]
      simp [gχ, weightFn, hp1]
    · by_cases hp2 : p.2 = 0
      · have hG0 : ∀ u, G p u = 0 := fun u => by simp [G, hp2]
        simp_rw [hG0]
        rw [integral_zero, zero_div]
        simp [gχ, weightFn, hp2]
      · have hp1R : 0 < (p.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp1
        have hp2R : 0 < (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp2
        have hrew : (∫ u : ℝ × ℝ, G p u) =
            (c₁ p.1 * c₂ p.2) *
              ∫ u : ℝ × ℝ,
                (((p.1 : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (u.1 : ℂ) * I)) *
                (((p.2 : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (u.2 : ℂ) * I)) *
                Wfn ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          set s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
          set t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
          dsimp only [G]
          have hdiv1 : (((p.1 : ℝ) / N : ℝ) : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-s) / (N : ℂ) ^ (-s) := by
            rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hp1R.le hN0.le,
              Complex.ofReal_natCast, Complex.ofReal_natCast]
          have hdiv2 : (((p.2 : ℝ) / N : ℝ) : ℂ) ^ (-t) = (p.2 : ℂ) ^ (-t) / (N : ℂ) ^ (-t) := by
            rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hp2R.le hN0.le,
              Complex.ofReal_natCast, Complex.ofReal_natCast]
          rw [LSeries.term_of_ne_zero hp1, LSeries.term_of_ne_zero hp2, hdiv1, hdiv2,
            Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
            Complex.cpow_add _ _ hNC]
          simp only [div_eq_mul_inv, inv_inv]
          ring
        rw [hrew, mul_div_assoc,
          double_mellin_inversion (div_pos hp1R hN0) (div_pos hp2R hN0)
            (by norm_num [σ]) (by norm_num [σ])]
        dsimp only [gχ, weightFn, sqrtSel, c₁, c₂]
        rw [← add_div]
        push_cast
        rw [ofReal_selW_re]
        ring
  have hg_summ : Summable gχ := by
    refine Summable.of_norm_bounded (hsum_int.div_const ((2 * Real.pi) ^ 2)) fun p => ?_
    rw [← hterm_eq p, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2)]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
  refine ⟨hg_summ, ?_⟩
  have hpointwise (u : ℝ × ℝ) :
      ∑' p : ℕ × ℕ, G p u =
        charPairKernel N q χ₁ χ₂ ((σ : ℂ) + (u.1 : ℂ) * I) ((σ : ℂ) + (u.2 : ℂ) * I) := by
    set s : ℂ := (σ : ℂ) + (u.1 : ℂ) * I
    set t : ℂ := (σ : ℂ) + (u.2 : ℂ) * I
    have hs1 : 1 < s.re := by simp [s, σ]; norm_num
    have ht1 : 1 < t.re := by simp [t, σ]; norm_num
    have hcs1 : Summable (fun n : ℕ => ‖LSeries.term c₁ s n‖) :=
      (nonprincipal_twist_vonMangoldt_summable χ₁ hs1).norm
    have hcs2 : Summable (fun m : ℕ => ‖LSeries.term c₂ t m‖) :=
      (nonprincipal_twist_vonMangoldt_summable χ₂ ht1).norm
    have hfact : (∑' p : ℕ × ℕ, G p u) =
        (∑' p : ℕ × ℕ, LSeries.term c₁ s p.1 * LSeries.term c₂ t p.2) *
          ((N : ℂ) ^ (s + t) * Wfn s t) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun p => by dsimp [G, s, t]; ring
    rw [hfact, ← tsum_mul_tsum_of_summable_norm hcs1 hcs2]
    change (LSeries c₁ s * LSeries c₂ t) * ((N : ℂ) ^ (s + t) * Wfn s t) = _
    have hL1 := nonprincipal_logDeriv_eq_neg_LSeries χ₁ hs1
    have hL2 := nonprincipal_logDeriv_eq_neg_LSeries χ₂ ht1
    dsimp only [charPairKernel, c₁, c₂] at *
    rw [hL1, hL2]
    ring
  have hswap : (∫ u : ℝ × ℝ, charPairKernel N q χ₁ χ₂ ((σ : ℂ) + (u.1 : ℂ) * I)
      ((σ : ℂ) + (u.2 : ℂ) * I)) = ∑' p : ℕ × ℕ, ∫ u : ℝ × ℝ, G p u := by
    simp_rw [← hpointwise]
    exact (integral_tsum_of_summable_integral_norm hGi hsum_int).symm
  rw [hswap, ← tsum_div_const]
  exact tsum_congr hterm_eq

/-! ### Section 3: 1D vertical contour shift and 2D shift from 5/4 to 1/2 + η -/

private lemma vertical_line_shift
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

private lemma log_mul_exp_absorb {q : ℕ} (hq : 3 ≤ q) (y : ℝ) :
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

private lemma single_pair_contour_shift
    (hGRH : GRH) {N q : ℕ} [NeZero q] (hN : 2 ≤ N) (hq : 3 ≤ q)
    {χ₁ χ₂ : DirichletCharacter ℂ q} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) :
    let σ₀ : ℝ := 1 / 2 + η
    let σ₁ : ℝ := 5 / 4
    Integrable (fun p : ℝ × ℝ =>
      charPairKernel N q χ₁ χ₂ ((σ₀ : ℂ) + (p.1 : ℂ) * I) ((σ₀ : ℂ) + (p.2 : ℂ) * I)) ∧
    (∫ p : ℝ × ℝ,
      charPairKernel N q χ₁ χ₂ ((σ₀ : ℂ) + (p.1 : ℂ) * I) ((σ₀ : ℂ) + (p.2 : ℂ) * I)) =
    ∫ p : ℝ × ℝ,
      charPairKernel N q χ₁ χ₂ ((σ₁ : ℂ) + (p.1 : ℂ) * I) ((σ₁ : ℂ) + (p.2 : ℂ) * I) := by
  intro σ₀ σ₁
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_le : σ₀ ≤ σ₁ := by dsimp [σ₀, σ₁]; linarith
  have hmin : min σ₀ σ₁ = σ₀ := min_eq_left hσ₀_le
  have hmax : max σ₀ σ₁ = σ₁ := max_eq_right hσ₀_le
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U := by
    intro w hlo _
    rw [hmin] at hlo
    change 1 / 2 < w.re
    linarith
  have hld1 := nonprincipal_logDeriv_differentiableOn hGRH χ₁ hχ₁
  have hld2 := nonprincipal_logDeriv_differentiableOn hGRH χ₂ hχ₂
  have hdiff_left : ∀ {t : ℂ}, t ∈ U →
      DifferentiableOn ℂ (fun s : ℂ => charPairKernel N q χ₁ χ₂ s t) U := by
    intro t ht s hs
    have hNdiff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (z + t)) s :=
      (differentiableAt_id.add_const t).const_cpow (Or.inl hNC)
    have hWdiff : DifferentiableAt ℂ (fun z : ℂ => Wfn z t) s :=
      Wfn_differentiableAt_left (by change 1 / 2 < s.re at hs; linarith)
        (by change 1 / 2 < t.re at ht; linarith)
    exact (((hNdiff.differentiableWithinAt.mul hWdiff.differentiableWithinAt).mul
      (hld1 s hs)).mul_const _)
  have hdiff_right : ∀ {s : ℂ}, s ∈ U →
      DifferentiableOn ℂ (fun t : ℂ => charPairKernel N q χ₁ χ₂ s t) U := by
    intro s hs t ht
    have hNdiff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (s + z)) t :=
      (differentiableAt_id.const_add s).const_cpow (Or.inl hNC)
    have hWdiff : DifferentiableAt ℂ (fun z : ℂ => Wfn s z) t :=
      Wfn_differentiableAt_right (by change 1 / 2 < s.re at hs; linarith)
        (by change 1 / 2 < t.re at ht; linarith)
    exact (((hNdiff.differentiableWithinAt.mul hWdiff.differentiableWithinAt).mul_const _).mul
      (hld2 t ht))
  set M : ℝ := (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
    (grhLogDerivConst η * (8 * (q : ℝ))) * (grhLogDerivConst η * (8 * (q : ℝ)))
  have hM0 : 0 ≤ M := by
    have hC := (grhLogDerivConst_pos hη0).le
    have hW := WConst_pos.le
    dsimp [M]
    positivity
  have hbound_strip : ∀ {s t : ℂ}, σ₀ ≤ s.re → s.re ≤ σ₁ → σ₀ ≤ t.re → t.re ≤ σ₁ →
      ‖charPairKernel N q χ₁ χ₂ s t‖ ≤
        M * Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) := by
    intro s t hs0 hs1 ht0 ht1
    dsimp only [charPairKernel]
    rw [norm_mul, norm_mul, norm_mul]
    have hNp : ‖(N : ℂ) ^ (s + t)‖ ≤ (N : ℝ) ^ (5 / 2 : ℝ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0,
        Complex.add_re]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [σ₁] at hs1 ht1; linarith)
    have hW := Wfn_exp_bound (s := s) (t := t)
      (by dsimp [σ₀] at hs0; linarith) (by dsimp [σ₁] at hs1; linarith)
      (by dsimp [σ₀] at ht0; linarith) (by dsimp [σ₁] at ht1; linarith)
    have h1 := nonprincipal_grh_logDeriv_le hGRH hq χ₁ hχ₁ hη0 hs0 (by dsimp [σ₁] at hs1; linarith)
    have h2 := nonprincipal_grh_logDeriv_le hGRH hq χ₂ hχ₂ hη0 ht0 (by dsimp [σ₁] at ht1; linarith)
    have ha1 := log_mul_exp_absorb hq s.im
    have ha2 := log_mul_exp_absorb hq t.im
    have hW_nn : 0 ≤ WConst := WConst_pos.le
    have hCpos := (grhLogDerivConst_pos hη0).le
    have hlog1_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |s.im|)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [abs_nonneg s.im]
    have hlog2_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |t.im|)) := by
      apply Real.log_nonneg
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [abs_nonneg t.im]
    calc
      ‖(N : ℂ) ^ (s + t)‖ * ‖Wfn s t‖ *
          ‖deriv χ₁.LFunction s / χ₁.LFunction s‖ *
          ‖deriv χ₂.LFunction t / χ₂.LFunction t‖
          ≤ (N : ℝ) ^ (5 / 2 : ℝ) *
              (WConst * Real.exp (-(1 / 2) * |s.im|) * Real.exp (-(1 / 2) * |t.im|)) *
              (grhLogDerivConst η * Real.log ((q : ℝ) * (2 + |s.im|))) *
              (grhLogDerivConst η * Real.log ((q : ℝ) * (2 + |t.im|))) := by gcongr
      _ = (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
            (grhLogDerivConst η * (Real.log ((q : ℝ) * (2 + |s.im|)) * Real.exp (-(1 / 2) * |s.im|))) *
            (grhLogDerivConst η * (Real.log ((q : ℝ) * (2 + |t.im|)) * Real.exp (-(1 / 2) * |t.im|))) := by
            ring
      _ ≤ (N : ℝ) ^ (5 / 2 : ℝ) * WConst *
            (grhLogDerivConst η * ((8 * (q : ℝ)) * Real.exp (-(1 / 4) * |s.im|))) *
            (grhLogDerivConst η * ((8 * (q : ℝ)) * Real.exp (-(1 / 4) * |t.im|))) := by gcongr
      _ = M * Real.exp (-(1 / 4) * |s.im|) * Real.exp (-(1 / 4) * |t.im|) := by dsimp [M]; ring
  let H : ℝ → ℝ → ℝ × ℝ → ℂ := fun a b p =>
    charPairKernel N q χ₁ χ₂ ((a : ℂ) + (p.1 : ℂ) * I) ((b : ℂ) + (p.2 : ℂ) * I)
  have hH_int : ∀ a b : ℝ, σ₀ ≤ a → a ≤ σ₁ → σ₀ ≤ b → b ≤ σ₁ → Integrable (H a b) := by
    intro a b ha0 ha1 hb0 hb1
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hcont : Continuous (H a b) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (N : ℂ) ^ (((a : ℂ) + (p.1 : ℂ) * I) + ((b : ℂ) + (p.2 : ℂ) * I))) :=
        ((differentiable_id.const_cpow (Or.inl hNC)).continuous).comp (by fun_prop)
      have h2 := Wfn_continuous_on_lines ha_pos hb_pos
      have h3 : Continuous (fun p : ℝ × ℝ =>
          deriv χ₁.LFunction ((a : ℂ) + (p.1 : ℂ) * I) / χ₁.LFunction ((a : ℂ) + (p.1 : ℂ) * I)) :=
        hld1.continuousOn.comp_continuous (by fun_prop)
          (fun p => by show 1 / 2 < ((a : ℂ) + (p.1 : ℂ) * I).re; simp; linarith)
      have h4 : Continuous (fun p : ℝ × ℝ =>
          deriv χ₂.LFunction ((b : ℂ) + (p.2 : ℂ) * I) / χ₂.LFunction ((b : ℂ) + (p.2 : ℂ) * I)) :=
        hld2.continuousOn.comp_continuous (by fun_prop)
          (fun p => by show 1 / 2 < ((b : ℂ) + (p.2 : ℂ) * I).re; simp; linarith)
      exact ((h1.mul h2).mul h3).mul h4
    have hexp := (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4))
    refine (hexp.const_mul M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    have hb' := hbound_strip (s := (a : ℂ) + (p.1 : ℂ) * I) (t := (b : ℂ) + (p.2 : ℂ) * I)
      (by simp; exact ha0) (by simp; exact ha1) (by simp; exact hb0) (by simp; exact hb1)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    simpa [H, mul_assoc] using hb'
  have hInt00 : Integrable (H σ₀ σ₀) := hH_int σ₀ σ₀ le_rfl hσ₀_le le_rfl hσ₀_le
  have hInt10 : Integrable (H σ₁ σ₀) := hH_int σ₁ σ₀ hσ₀_le le_rfl le_rfl hσ₀_le
  have hInt11 : Integrable (H σ₁ σ₁) := hH_int σ₁ σ₁ hσ₀_le le_rfl hσ₀_le le_rfl
  have hstep1 : ∀ y : ℝ, (∫ x : ℝ, H σ₀ σ₀ (x, y)) = ∫ x : ℝ, H σ₁ σ₀ (x, y) := by
    intro y
    have htU : ((σ₀ : ℂ) + (y : ℂ) * I) ∈ U := by
      show 1 / 2 < ((σ₀ : ℂ) + (y : ℂ) * I).re; simp; linarith
    refine vertical_line_shift (f := fun s => charPairKernel N q χ₁ χ₂ s ((σ₀ : ℂ) + (y : ℂ) * I))
      (C := M * Real.exp (-(1 / 4) * |y|)) (α := 1 / 4) (by norm_num)
      hsubU (hdiff_left htU) ?_
    intro τ x hτ0 hτ1
    rw [hmin] at hτ0
    rw [hmax] at hτ1
    have hb' := hbound_strip (s := (τ : ℂ) + (x : ℂ) * I) (t := (σ₀ : ℂ) + (y : ℂ) * I)
      (by simp; exact hτ0) (by simp; exact hτ1) (by simp) (by simp; exact hσ₀_le)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    linarith
  have hstep2 : ∀ x : ℝ, (∫ y : ℝ, H σ₁ σ₀ (x, y)) = ∫ y : ℝ, H σ₁ σ₁ (x, y) := by
    intro x
    have hsU : ((σ₁ : ℂ) + (x : ℂ) * I) ∈ U := by
      show 1 / 2 < ((σ₁ : ℂ) + (x : ℂ) * I).re; simp; linarith
    refine vertical_line_shift (f := fun t => charPairKernel N q χ₁ χ₂ ((σ₁ : ℂ) + (x : ℂ) * I) t)
      (C := M * Real.exp (-(1 / 4) * |x|)) (α := 1 / 4) (by norm_num)
      hsubU (hdiff_right hsU) ?_
    intro τ y hτ0 hτ1
    rw [hmin] at hτ0
    rw [hmax] at hτ1
    have hb' := hbound_strip (s := (σ₁ : ℂ) + (x : ℂ) * I) (t := (τ : ℂ) + (y : ℂ) * I)
      (by simp; exact hσ₀_le) (by simp) (by simp; exact hτ0) (by simp; exact hτ1)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hb'
    linarith
  refine ⟨hInt00, ?_⟩
  change (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume)) =
    ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume)
  calc
    (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume))
        = ∫ x : ℝ, ∫ y : ℝ, H σ₀ σ₀ (x, y) := MeasureTheory.integral_prod (H σ₀ σ₀) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₀ σ₀ (x, y) :=
          MeasureTheory.integral_integral_swap (f := fun x y => H σ₀ σ₀ (x, y)) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₁ σ₀ (x, y) :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₀ (x, y) :=
          (MeasureTheory.integral_integral_swap (f := fun x y => H σ₁ σ₀ (x, y)) hInt10).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₁ (x, y) :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hstep2)
    _ = ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume) :=
          (MeasureTheory.integral_prod (H σ₁ σ₁) hInt11).symm

/-! ### Section 4: Assembly over primitive characters -/

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma main_proof :
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1 / 16 →
      let line := fun (η y : ℝ) => ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I
      let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
            (deriv (star χ).LFunction t / (star χ).LFunction t)
      let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ) ^ (s + t) * Wfn s t * pairs q s t
      let g := fun p : ℕ × ℕ => (weightFn N p : ℂ) * coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p) / ((2 * Real.pi) ^ 2 : ℝ) = ∑' p : ℕ × ℕ, g p := by
  intro hGRH N q _ hN hq η hη0 hη1
  dsimp only
  let P : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let fTerm : DirichletCharacter ℂ q → ℝ × ℝ → ℂ := fun χ p =>
    χ (-1 : ZMod q) *
      charPairKernel N q χ (star χ)
        (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
        (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
  let gTerm : DirichletCharacter ℂ q → ℕ × ℕ → ℂ := fun χ p =>
    χ (-1 : ZMod q) * ((weightFn N p : ℂ) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q))
  have hf_eq :
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ ((((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) +
            (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) *
          Wfn (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
            (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
          ∑ χ ∈ P,
            χ (-1 : ZMod q) *
              (deriv χ.LFunction (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) /
                χ.LFunction (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)) *
              (deriv (star χ).LFunction (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) /
                (star χ).LFunction (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))) =
      fun p : ℝ × ℝ => ∑ χ ∈ P, fTerm χ p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [fTerm, charPairKernel]
    ring
  have hg_eq :
      (fun p : ℕ × ℕ =>
        (weightFn N p : ℂ) *
          ∑ χ ∈ P, χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
      fun p : ℕ × ℕ => ∑ χ ∈ P, gTerm χ p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [gTerm]
    ring
  have hper : ∀ χ ∈ P,
      Integrable (fTerm χ) ∧ Summable (gTerm χ) ∧
        (∫ p : ℝ × ℝ, fTerm χ p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, gTerm χ p := by
    intro χ hχP
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχP).2
    have hχne : χ ≠ 1 := primitive_ne_one hq hprim
    have hsne : star χ ≠ 1 := star_primitive_ne_one hq hprim
    have hshift := single_pair_contour_shift hGRH hN hq hχne hsne hη0 hη1
    have hinv := single_pair_inversion_on_five_fourths hN χ (star χ)
    refine ⟨hshift.1.const_mul _, hinv.1.mul_left _, ?_⟩
    dsimp only [fTerm, gTerm]
    rw [integral_const_mul, mul_div_assoc, hshift.2, hinv.2, tsum_mul_left]
  rw [hf_eq, hg_eq]
  have hf_int : Integrable (fun p : ℝ × ℝ => ∑ χ ∈ P, fTerm χ p) :=
    integrable_sum_finset P fun χ hχ => (hper χ hχ).1
  have hg_summ : Summable (fun p : ℕ × ℕ => ∑ χ ∈ P, gTerm χ p) :=
    summable_sum fun χ hχ => (hper χ hχ).2.1
  refine ⟨hf_int, hg_summ, ?_⟩
  rw [integral_sum_finset P (fun χ hχ => (hper χ hχ).1), Finset.sum_div,
    Summable.tsum_finsetSum (fun χ hχ => (hper χ hχ).2.1)]
  exact Finset.sum_congr rfl fun χ hχ => (hper χ hχ).2.2

end

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversionAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let weight := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        (w (((p.1 : ℝ)+(p.2 : ℝ))/N)).re *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*(deriv χ.LFunction s/χ.LFunction s)*
          (deriv (star χ).LFunction t/(star χ).LFunction t)
    let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*χ (p.1 : ZMod q)*(star χ) (p.2 : ZMod q)
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t*pairs q s t
      let g := fun p : ℕ × ℕ => (weight N p : ℂ)*coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p)/((2*Real.pi)^2 : ℝ) = ∑' p : ℕ × ℕ, g p) := by
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversionAux.main_proof

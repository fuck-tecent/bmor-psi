import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope

/-!
Triangular frequency factorization of the full-spectrum finite-zero product.

Reuses verified community modules:
- `Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity`
  (which in turn cites Levent Alpoge's public Dirichlet zero-count formalization
  `GmDirichletZeroCount`, blob `e8e5b889`, `DirichletCountIdentity.mem_dirZeros_iff`
  and `GammaSolution.digamma_eq_gaussSum`),
- `Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope`
  for the square-root Mellin kernel `Wfn`, its exponential decay `Wfn_exp_bound`,
  continuity `Wfn_continuous_on_lines`, and beta integral `integral_Ioi_beta`.
Section 1 adapts the double Mellin inversion of `Wfn` from
`Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion`.
-/

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowTriangularFactorizationAux

open Complex Real Set Filter MeasureTheory Metric
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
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

/-! ### Section 2: Triangular Fourier representation of sinc^2 and selW -/

private lemma triangular_fourier_sinc_sq (r : ℝ) :
    ((selSinc r ^ 2 : ℝ) : ℂ) =
      ∫ θ : ℝ in Icc (-1 : ℝ) 1,
        ((1 - |θ| : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * ((r : ℂ) - 1)) := by
  let g : ℝ → ℂ := fun θ =>
    ((1 - |θ| : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * ((r : ℂ) - 1))
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hsplit : (∫ θ : ℝ in Icc (-1 : ℝ) 1, g θ) =
      (∫ θ in (-1 : ℝ)..0, g θ) + ∫ θ in (0 : ℝ)..1, g θ := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)]
  rw [hsplit]
  by_cases hr : r = 1
  · subst hr
    have hleft : (∫ θ in (-1 : ℝ)..0, g θ) = 1 / 2 := by
      have hcongr : (∫ θ in (-1 : ℝ)..0, g θ) = ∫ θ in (-1 : ℝ)..0, ((1 + θ : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hθ
        simp [g, abs_of_nonpos hθ.2, sub_neg_eq_add]
      rw [hcongr]
      have hderiv : ∀ θ ∈ uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ => ((t + t ^ 2 / 2 : ℝ) : ℂ)) ((1 + θ : ℝ) : ℂ) θ := by
        intro θ _
        have hr' : HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + θ) θ := by
          have h := (hasDerivAt_id' θ).fun_add ((hasDerivAt_pow 2 θ).div_const (2 : ℝ))
          rwa [show (1 : ℝ) + ↑(2 : ℕ) * θ ^ (2 - 1) / 2 = 1 + θ by norm_num] at h
        exact hr'.ofReal_comp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ)).intervalIntegrable (-1) 0)]
      norm_num
    have hright : (∫ θ in (0 : ℝ)..1, g θ) = 1 / 2 := by
      have hcongr : (∫ θ in (0 : ℝ)..1, g θ) = ∫ θ in (0 : ℝ)..1, ((1 - θ : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        simp [g, abs_of_nonneg hθ.1]
      rw [hcongr]
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => ((t - t ^ 2 / 2 : ℝ) : ℂ)) ((1 - θ : ℝ) : ℂ) θ := by
        intro θ _
        have hr' : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - θ) θ := by
          have h := (hasDerivAt_id' θ).fun_sub ((hasDerivAt_pow 2 θ).div_const (2 : ℝ))
          rwa [show (1 : ℝ) - ↑(2 : ℕ) * θ ^ (2 - 1) / 2 = 1 - θ by norm_num] at h
        exact hr'.ofReal_comp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ)).intervalIntegrable 0 1)]
      norm_num
    rw [hleft, hright]
    simp [selSinc]
    norm_num
  · set α : ℂ := (Real.pi : ℂ) * ((r : ℂ) - 1)
    set c : ℂ := 2 * α * I
    have hα_ne : α ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
      exact sub_ne_zero.mpr (by exact_mod_cast hr)
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hα_ne) Complex.I_ne_zero
    have harg (θ : ℝ) : 2 * (Real.pi : ℂ) * (θ : ℂ) * I * ((r : ℂ) - 1) = c * (θ : ℂ) := by
      dsimp [c, α]
      ring
    have hexp_deriv (θ : ℝ) :
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (θ : ℂ)) * c) θ := by
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul c
      exact hlin.cexp
    have hleft : (∫ θ in (-1 : ℝ)..0, g θ) =
        (1 / c - 1 / c ^ 2) + (1 / c ^ 2) * Complex.exp (-c) := by
      have hcongr : (∫ θ in (-1 : ℝ)..0, g θ) =
          ∫ θ in (-1 : ℝ)..0, (1 + (θ : ℂ)) * Complex.exp (c * (θ : ℂ)) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hθ
        dsimp [g]
        rw [abs_of_nonpos hθ.2, harg]
        push_cast
        ring
      rw [hcongr]
      let Gm : ℝ → ℂ := fun t => ((1 + (t : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * (t : ℂ))
      have hderiv : ∀ θ ∈ uIcc (-1 : ℝ) 0,
          HasDerivAt Gm ((1 + (θ : ℂ)) * Complex.exp (c * (θ : ℂ))) θ := by
        intro θ _
        have hlin : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) / c - 1 / c ^ 2) (1 / c) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) 1 θ := by
            simpa using ((hasDerivAt_id θ).ofReal_comp).const_add (1 : ℂ)
          exact (h1.div_const c).sub_const (1 / c ^ 2)
        have hprod := hlin.mul (hexp_deriv θ)
        convert hprod using 1
        field_simp [hc_ne]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => (1 + (t : ℂ)) * Complex.exp (c * (t : ℂ))).intervalIntegrable (-1) 0)]
      dsimp [Gm]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_zero,
        Complex.exp_zero, mul_one, mul_neg]
      ring
    have hright : (∫ θ in (0 : ℝ)..1, g θ) =
        (1 / c ^ 2) * Complex.exp c - (1 / c + 1 / c ^ 2) := by
      have hcongr : (∫ θ in (0 : ℝ)..1, g θ) =
          ∫ θ in (0 : ℝ)..1, (1 - (θ : ℂ)) * Complex.exp (c * (θ : ℂ)) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
        dsimp [g]
        rw [abs_of_nonneg hθ.1, harg]
        push_cast
        ring
      rw [hcongr]
      let Gp : ℝ → ℂ := fun t => ((1 - (t : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * (t : ℂ))
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt Gp ((1 - (θ : ℂ)) * Complex.exp (c * (θ : ℂ))) θ := by
        intro θ _
        have hlin : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / c + 1 / c ^ 2) (-(1 : ℂ) / c) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1) θ := by
            simpa using ((hasDerivAt_id θ).ofReal_comp).const_sub (1 : ℂ)
          exact (h1.div_const c).add_const (1 / c ^ 2)
        have hprod := hlin.mul (hexp_deriv θ)
        convert hprod using 1
        field_simp [hc_ne]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => (1 - (t : ℂ)) * Complex.exp (c * (t : ℂ))).intervalIntegrable 0 1)]
      dsimp [Gp]
      simp only [mul_zero, Complex.exp_zero, mul_one]
      ring
    rw [hleft, hright]
    have hsel : ((selSinc r ^ 2 : ℝ) : ℂ) = (Complex.sin α / α) ^ 2 := by
      simp only [selSinc, hr, ite_false]
      push_cast
      rfl
    rw [hsel, Complex.sin]
    have he1 : Complex.exp (-α * I) * Complex.exp (-α * I) = Complex.exp (-c) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      ring
    have he2 : Complex.exp (α * I) * Complex.exp (α * I) = Complex.exp c := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      ring
    have he12 : Complex.exp (-α * I) * Complex.exp (α * I) = 1 := by
      rw [← Complex.exp_add]
      have hz : -α * I + α * I = 0 := by ring
      rw [hz, Complex.exp_zero]
    have hsin_sq :
        ((Complex.exp (-α * I) - Complex.exp (α * I)) * I / 2) ^ 2 =
          -(Complex.exp (-c) - 2 + Complex.exp c) / 4 := by
      calc
        ((Complex.exp (-α * I) - Complex.exp (α * I)) * I / 2) ^ 2
            = ((Complex.exp (-α * I) * Complex.exp (-α * I) -
                2 * (Complex.exp (-α * I) * Complex.exp (α * I)) +
                Complex.exp (α * I) * Complex.exp (α * I)) * Complex.I ^ 2) / 4 := by ring
        _ = ((Complex.exp (-c) - 2 * 1 + Complex.exp c) * (-1)) / 4 := by
              rw [he1, he2, he12, Complex.I_sq]
        _ = -(Complex.exp (-c) - 2 + Complex.exp c) / 4 := by ring
    have hc_sq : c ^ 2 = -(4 * α ^ 2) := by
      dsimp [c]
      calc
        (2 * α * I) ^ 2 = 4 * α ^ 2 * I ^ 2 := by ring
        _ = -(4 * α ^ 2) := by rw [Complex.I_sq]; ring
    rw [div_pow, hsin_sq]
    have h4a : 4 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα_ne)
    rw [show (1 / c - 1 / c ^ 2) + 1 / c ^ 2 * Complex.exp (-c) +
        (1 / c ^ 2 * Complex.exp c - (1 / c + 1 / c ^ 2)) =
        (Complex.exp (-c) - 2 + Complex.exp c) / c ^ 2 by ring, hc_sq]
    field_simp [h4a]

private lemma selW_add_eq_triangular (x z : ℝ) :
    selW (x + z) =
      (Real.exp 20 : ℂ) *
        ∫ θ : ℝ in Icc (-1 : ℝ) 1,
          ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ)) := by
  unfold selW
  rw [Complex.ofReal_mul, triangular_fourier_sinc_sq (x + z)]
  have hexp : ((Real.exp (20 * (1 - (x + z))) : ℝ) : ℂ) =
      (Real.exp 20 : ℂ) * Complex.exp (-20 * (x : ℂ) + -20 * (z : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  have hmul :
      Complex.exp (-20 * (x : ℂ) + -20 * (z : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (-20 * (x : ℂ) + -20 * (z : ℂ)) *
        (((1 - |θ| : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1)))
        = ((1 - |θ| : ℝ) : ℂ) *
            (Complex.exp (-20 * (x : ℂ) + -20 * (z : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1))) := by
          ring
    _ = ((1 - |θ| : ℝ) : ℂ) *
          (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ))) := by
          rw [hmul]
    _ = _ := by ring

/-! ### Section 3: Uniform damping bound and analytic factorization -/

private lemma rpow_mul_exp_neg_twenty_le_one {x η : ℝ}
    (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    x ^ (1 + η) * Real.exp (-20 * x) ≤ 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ (1 + η) ≤ 1 := Real.rpow_le_one hx.le hx1 (by linarith)
    have h2 : Real.exp (-20 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      x ^ (1 + η) * Real.exp (-20 * x) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · have h1 : x ^ (1 + η) ≤ x ^ 2 := by
      calc
        x ^ (1 + η) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = x ^ 2 := Real.rpow_two x
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 20 * x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have h2 : x ^ 2 ≤ Real.exp (20 * x) := by nlinarith
    have hinv : Real.exp (20 * x) * Real.exp (-20 * x) = 1 := by
      rw [← Real.exp_add]
      have hz : 20 * x + -20 * x = 0 := by ring
      rw [hz, Real.exp_zero]
    calc
      x ^ (1 + η) * Real.exp (-20 * x) ≤ x ^ 2 * Real.exp (-20 * x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Real.exp (20 * x) * Real.exp (-20 * x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := hinv

private lemma norm_exp_neg_mul_I (r : ℝ) : ‖Complex.exp (-((r : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma norm_exp_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma fourier_laplace_continuous_and_bound
    {B T : ℝ → ℂ} (hB : IntegrableOn B (Ioi (0 : ℝ)))
    (hT : ∀ y : ℝ, T y = ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u) :
    Continuous T ∧ ∀ y : ℝ, ‖T y‖ ≤ ∫ u in Ioi (0 : ℝ), ‖B u‖ := by
  have hcont : Continuous T := by
    have hfun : T = fun y => ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u :=
      funext hT
    rw [hfun]
    refine MeasureTheory.continuous_of_dominated
      (F := fun y u => Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u)
      (bound := fun u => ‖B u‖) ?_ ?_ hB.norm ?_
    · intro y
      have hm : Measurable (fun u : ℝ => Complex.exp (-(((y * u : ℝ) : ℂ) * I))) := by fun_prop
      exact hm.aestronglyMeasurable.mul hB.aestronglyMeasurable
    · intro y
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    · refine Eventually.of_forall fun u => ?_
      fun_prop
  have hbd : ∀ y : ℝ, ‖T y‖ ≤ ∫ u in Ioi (0 : ℝ), ‖B u‖ := by
    intro y
    rw [hT y]
    refine norm_integral_le_of_norm_le hB.norm ?_
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_exp_neg_mul_I, one_mul]
  exact ⟨hcont, hbd⟩

private lemma exp_factor_norm_le_one {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (θ u : ℝ) :
    let x := Real.exp u / (N : ℝ)
    ‖((x ^ (1 + η) : ℝ) : ℂ) *
      Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))‖ ≤ 1 := by
  intro x
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < x := div_pos (Real.exp_pos u) hN0
  have hre : ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)).re = -20 * x := by
    simp [Complex.mul_re, Complex.add_re]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    Complex.norm_exp, hre]
  exact rpow_mul_exp_neg_twenty_le_one hx hη0 hη1

private lemma Jfn_continuous {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {B : ℝ → ℂ} (hB : IntegrableOn B (Ioi (0 : ℝ))) :
    Continuous (fun θ : ℝ =>
      ∫ u : ℝ in Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B u * ((x ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine MeasureTheory.continuous_of_dominated
    (F := fun (θ : ℝ) (u : ℝ) =>
      let x := Real.exp u / (N : ℝ)
      B u * ((x ^ (1 + η) : ℝ) : ℂ) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)))
    (bound := fun u => ‖B u‖) ?_ ?_ hB.norm ?_
  · intro θ
    have hcont_k : Continuous (fun u : ℝ =>
        (((Real.exp u / (N : ℝ)) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by
      have h1 : Continuous (fun u : ℝ => (Real.exp u / (N : ℝ)) ^ (1 + η)) :=
        Continuous.rpow_const (by fun_prop) fun u => Or.inl (div_pos (Real.exp_pos u) hN0).ne'
      exact (Complex.continuous_ofReal.comp h1).mul (by fun_prop)
    have heq : (fun u : ℝ =>
        B u * (((Real.exp u / (N : ℝ)) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) =
        fun u => B u * ((((Real.exp u / (N : ℝ)) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by
      funext u; ring
    rw [heq]
    exact hB.aestronglyMeasurable.mul hcont_k.aestronglyMeasurable
  · intro θ
    refine Eventually.of_forall fun u => ?_
    dsimp only
    rw [mul_assoc, norm_mul]
    exact (mul_le_mul_of_nonneg_left (exp_factor_norm_le_one hN hη0 hη1 θ u)
      (norm_nonneg _)).trans_eq (mul_one _)
  · refine Eventually.of_forall fun u => ?_
    fun_prop

private lemma phase_mellin_split {N : ℕ} (hN : 2 ≤ N) (σ u y : ℝ) :
    let x := Real.exp u / (N : ℝ)
    Complex.exp ((((Real.log (N : ℝ) * y : ℝ) : ℂ)) * I) *
      Complex.exp (-(((y * u : ℝ) : ℂ) * I)) =
    ((x ^ σ : ℝ) : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) := by
  intro x
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < x := div_pos (Real.exp_pos u) hN0
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlog : Real.log x = u - Real.log (N : ℝ) := by
    dsimp [x]
    rw [Real.log_div (Real.exp_pos u).ne' hN0.ne', Real.log_exp]
  rw [Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero hxC,
    Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_log hx.le, hlog]
  congr 1
  push_cast
  ring

private lemma integral_prod_mul_complex {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {f g : ℝ → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ q : ℝ × ℝ, f q.1 * g q.2 ∂(μ.prod ν)) = (∫ u, f u ∂μ) * (∫ v, g v ∂ν) := by
  rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ => f q.1 * g q.2) (hf.mul_prod hg)]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

private lemma analytic_triangular_factorization
    {B₁ B₂ T₁ T₂ : ℝ → ℂ} {N : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hB₁ : IntegrableOn B₁ (Ioi (0 : ℝ)))
    (hB₂ : IntegrableOn B₂ (Ioi (0 : ℝ)))
    (hT₁ : ∀ y : ℝ, T₁ y = ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B₁ u)
    (hT₂ : ∀ y : ℝ, T₂ y = ∫ v in Ioi (0 : ℝ), Complex.exp (-(((y * v : ℝ) : ℂ) * I)) * B₂ v) :
    let pt := fun (y : ℝ) => ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I
    let Jfn := fun (B : ℝ → ℂ) (θ : ℝ) =>
      ∫ u : ℝ in Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B u * ((x ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))
    let F := fun p : ℝ × ℝ =>
      Wfn (pt p.1) (pt p.2) *
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) *
        T₁ p.1 * T₂ p.2
    let A := fun θ : ℝ =>
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
        Jfn B₁ θ * Jfn B₂ θ
    Integrable F ∧
    IntegrableOn A (Icc (-1 : ℝ) 1) ∧
    (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (Real.exp 20 : ℂ) * (∫ θ : ℝ in Icc (-1 : ℝ) 1, A θ) := by
  intro pt Jfn F A
  set σ : ℝ := 1 / 2 + η
  have hσ0 : 1 / 2 ≤ σ := by dsimp [σ]; linarith
  have hσ1 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hη_le1 : η ≤ 1 := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hT₁_cont, hT₁_bd⟩ := fourier_laplace_continuous_and_bound hB₁ hT₁
  obtain ⟨hT₂_cont, hT₂_bd⟩ := fourier_laplace_continuous_and_bound hB₂ hT₂
  set C₁ : ℝ := ∫ u in Ioi (0 : ℝ), ‖B₁ u‖
  set C₂ : ℝ := ∫ v in Ioi (0 : ℝ), ‖B₂ v‖
  have hC₁ : 0 ≤ C₁ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hC₂ : 0 ≤ C₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hexp_int : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
  -- Part 1: Integrable F
  have hF_cont : Continuous F := by
    have hW : Continuous (fun p : ℝ × ℝ => Wfn (pt p.1) (pt p.2)) :=
      Wfn_continuous_on_lines hσ_pos hσ_pos
    have hex : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) := by fun_prop
    exact ((hW.mul hex).mul (hT₁_cont.comp continuous_fst)).mul (hT₂_cont.comp continuous_snd)
  have hF_int : Integrable F := by
    refine (hexp_int.const_mul (WConst * C₁ * C₂)).mono' hF_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_mul_I, mul_one]
    have hW := Wfn_exp_bound (s := pt p.1) (t := pt p.2)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
    simp only [pt, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    have hWnn : 0 ≤ WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|) := by
      have := WConst_pos.le
      positivity
    calc
      ‖Wfn (pt p.1) (pt p.2)‖ * ‖T₁ p.1‖ * ‖T₂ p.2‖
          ≤ (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) * C₁ * C₂ := by
            have h12 : ‖Wfn (pt p.1) (pt p.2)‖ * ‖T₁ p.1‖ ≤
                (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) * C₁ :=
              mul_le_mul hW (hT₁_bd p.1) (norm_nonneg _) hWnn
            exact mul_le_mul h12 (hT₂_bd p.2) (norm_nonneg _) (mul_nonneg hWnn hC₁)
      _ = WConst * C₁ * C₂ * (Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) := by ring
  -- Part 2: IntegrableOn A (Icc (-1) 1)
  have hJ₁_cont : Continuous (Jfn B₁) := Jfn_continuous hN hη0 hη_le1 hB₁
  have hJ₂_cont : Continuous (Jfn B₂) := Jfn_continuous hN hη0 hη_le1 hB₂
  have hA_cont : Continuous A := by
    dsimp [A]
    have h1 : Continuous (fun θ : ℝ => ((1 - |θ| : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun θ : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))) := by fun_prop
    exact ((h1.mul h2).mul hJ₁_cont).mul hJ₂_cont
  have hA_int : IntegrableOn A (Icc (-1 : ℝ) 1) := hA_cont.integrableOn_Icc
  -- Part 3: Fubini 1 + Double Mellin Inversion + Fubini 2
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ₂ : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let μI : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let xof : ℝ → ℝ := fun u => Real.exp u / (N : ℝ)
  let H : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun p q =>
    Wfn (pt p.1) (pt p.2) *
      Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) *
      (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
      (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) ((volume : Measure (ℝ × ℝ)).prod μ₂) := by
    have hcont_part : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        Wfn (pt pq.1.1) (pt pq.1.2) *
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I) *
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I)) *
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) := by
      have hW : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => Wfn (pt pq.1.1) (pt pq.1.2)) :=
        (Wfn_continuous_on_lines hσ_pos hσ_pos).comp continuous_fst
      have he1 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I)) := by fun_prop
      have he2 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I))) := by fun_prop
      have he3 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) := by fun_prop
      exact ((hW.mul he1).mul he2).mul he3
    have hB₁_m : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => B₁ pq.2.1)
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      hB₁.aestronglyMeasurable.comp_fst.comp_snd
    have hB₂_m : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => B₂ pq.2.2)
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      hB₂.aestronglyMeasurable.comp_snd.comp_snd
    have heq : Function.uncurry H = fun pq =>
        (Wfn (pt pq.1.1) (pt pq.1.2) *
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I) *
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I)) *
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) *
        B₁ pq.2.1 * B₂ pq.2.2 := by
      funext ⟨p, q⟩
      dsimp [Function.uncurry, H]
      ring
    rw [heq]
    exact (hcont_part.aestronglyMeasurable.mul hB₁_m).mul hB₂_m
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure (ℝ × ℝ)).prod μ₂) := by
    have hdom : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        (WConst * (Real.exp (-(1 / 2) * |pq.1.1|) * Real.exp (-(1 / 2) * |pq.1.2|))) *
          (‖B₁ pq.2.1‖ * ‖B₂ pq.2.2‖))
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      (hexp_int.const_mul WConst).mul_prod (hB₁.norm.mul_prod hB₂.norm)
    refine hdom.mono' hH_meas ?_
    refine Eventually.of_forall fun ⟨p, q⟩ => ?_
    dsimp [Function.uncurry, H]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_exp_mul_I, norm_exp_neg_mul_I, norm_exp_neg_mul_I, mul_one, one_mul, one_mul]
    have hW := Wfn_exp_bound (s := pt p.1) (t := pt p.2)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
    simp only [pt, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    calc
      ‖Wfn (pt p.1) (pt p.2)‖ * ‖B₁ q.1‖ * ‖B₂ q.2‖
          ≤ (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) *
              ‖B₁ q.1‖ * ‖B₂ q.2‖ := by gcongr
      _ = WConst * (Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) *
            (‖B₁ q.1‖ * ‖B₂ q.2‖) := by ring
  have hF_eq_int (p : ℝ × ℝ) : F p = ∫ q, H p q ∂μ₂ := by
    have hfac : (fun q : ℝ × ℝ => H p q) = fun q =>
        (Wfn (pt p.1) (pt p.2) *
          Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) *
        ((Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
          (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)) := by
      funext q; dsimp [H]; ring
    have hf1 : Integrable (fun u : ℝ => Complex.exp (-(((p.1 * u : ℝ) : ℂ) * I)) * B₁ u) μ₀ := by
      refine hB₁.norm.mono' ((by fun_prop : Measurable fun u : ℝ =>
        Complex.exp (-(((p.1 * u : ℝ) : ℂ) * I))).aestronglyMeasurable.mul hB₁.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    have hf2 : Integrable (fun v : ℝ => Complex.exp (-(((p.2 * v : ℝ) : ℂ) * I)) * B₂ v) μ₀ := by
      refine hB₂.norm.mono' ((by fun_prop : Measurable fun v : ℝ =>
        Complex.exp (-(((p.2 * v : ℝ) : ℂ) * I))).aestronglyMeasurable.mul hB₂.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    rw [hfac, integral_const_mul]
    change _ = (Wfn (pt p.1) (pt p.2) *
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) *
      ∫ q : ℝ × ℝ, (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
        (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2) ∂(μ₀.prod μ₀)
    rw [integral_prod_mul_complex hf1 hf2, ← hT₁ p.1, ← hT₂ p.2]
    dsimp [F]
    ring
  have hinner_mellin (q : ℝ × ℝ) :
      (∫ p : ℝ × ℝ, H p q) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
          selW (xof q.1 + xof q.2) := by
    have hx1 : 0 < xof q.1 := div_pos (Real.exp_pos q.1) hN0
    have hx2 : 0 < xof q.2 := div_pos (Real.exp_pos q.2) hN0
    have hrew (p : ℝ × ℝ) : H p q =
        (B₁ q.1 * B₂ q.2 * (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ)) *
        ((xof q.1 : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I)) *
          (xof q.2 : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I)) *
          Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I)) := by
      have h1 := phase_mellin_split hN σ q.1 p.1
      have h2 := phase_mellin_split hN σ q.2 p.2
      have hNsplit :
          Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) =
          Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
            Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only [H, pt]
      rw [hNsplit]
      calc
        Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) *
            (Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
              Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I)) *
            (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
            (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)
            = B₁ q.1 * B₂ q.2 *
                (Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
                  Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I))) *
                (Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I) *
                  Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I))) *
                Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) := by ring
        _ = B₁ q.1 * B₂ q.2 *
              ((((xof q.1) ^ σ : ℝ) : ℂ) * (xof q.1 : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I))) *
              ((((xof q.2) ^ σ : ℝ) : ℂ) * (xof q.2 : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I))) *
              Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) := by
              rw [h1, h2]
        _ = _ := by ring
    simp_rw [hrew]
    rw [integral_const_mul, mul_div_assoc, double_mellin_inversion hx1 hx2 hσ0 hσ1]
    unfold sqrtSel
    have hpow :
        (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
          ((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ) =
        (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) := by
      have hreal : (xof q.1) ^ σ * (xof q.2) ^ σ * Real.sqrt (xof q.1 * xof q.2) =
          (xof q.1) ^ (1 + η) * (xof q.2) ^ (1 + η) := by
        rw [Real.sqrt_mul hx1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        calc
          (xof q.1) ^ σ * (xof q.2) ^ σ * ((xof q.1) ^ (1 / 2 : ℝ) * (xof q.2) ^ (1 / 2 : ℝ))
              = ((xof q.1) ^ σ * (xof q.1) ^ (1 / 2 : ℝ)) *
                  ((xof q.2) ^ σ * (xof q.2) ^ (1 / 2 : ℝ)) := by ring
          _ = (xof q.1) ^ (σ + 1 / 2) * (xof q.2) ^ (σ + 1 / 2) := by
                rw [← Real.rpow_add hx1, ← Real.rpow_add hx2]
          _ = (xof q.1) ^ (1 + η) * (xof q.2) ^ (1 + η) := by
                have hse : σ + 1 / 2 = 1 + η := by dsimp [σ]; ring
                rw [hse]
      exact_mod_cast hreal
    calc
      B₁ q.1 * B₂ q.2 * (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
          (((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ) * selW (xof q.1 + xof q.2))
          = B₁ q.1 * B₂ q.2 *
              ((((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
                ((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ)) * selW (xof q.1 + xof q.2) := by ring
      _ = B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            selW (xof q.1 + xof q.2) := by rw [hpow]; ring
  have hstep_mellin :
      (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ∫ q, B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
          (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) ∂μ₂ := by
    calc
      (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
          = (∫ p : ℝ × ℝ, (∫ q, H p q ∂μ₂)) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall hF_eq_int)
      _ = (∫ q, (∫ p : ℝ × ℝ, H p q) ∂μ₂) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
            rw [MeasureTheory.integral_integral_swap hH_int]
      _ = ∫ q, (∫ p : ℝ × ℝ, H p q) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ∂μ₂ := by
            rw [integral_div]
      _ = ∫ q, B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) ∂μ₂ := by
            refine integral_congr_ae (Eventually.of_forall hinner_mellin)
  -- Second Fubini swap over q ∈ (0, ∞)² and θ ∈ [-1, 1]
  let G : (ℝ × ℝ) → ℝ → ℂ := fun q θ =>
    ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
      (B₁ q.1 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
      (B₂ q.2 * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ₂.prod μI) := by
    have hcont_part : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
        ((1 - |qθ.2| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I)) *
          ((((xof qθ.1.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) *
          ((((xof qθ.1.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ)))) := by
      have hp1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => (xof qθ.1.1) ^ (1 + η)) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun qθ =>
          Or.inl (div_pos (Real.exp_pos qθ.1.1) hN0).ne'
      have hp2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => (xof qθ.1.2) ^ (1 + η)) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun qθ =>
          Or.inl (div_pos (Real.exp_pos qθ.1.2) hN0).ne'
      have ha1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => ((1 - |qθ.2| : ℝ) : ℂ)) := by fun_prop
      have ha2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I))) := by fun_prop
      have he1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) := by
        dsimp [xof]; fun_prop
      have he2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ))) := by
        dsimp [xof]; fun_prop
      exact ((ha1.mul ha2).mul ((Complex.continuous_ofReal.comp hp1).mul he1)).mul
        ((Complex.continuous_ofReal.comp hp2).mul he2)
    have hB₁_m : AEStronglyMeasurable (fun qθ : (ℝ × ℝ) × ℝ => B₁ qθ.1.1) (μ₂.prod μI) :=
      hB₁.aestronglyMeasurable.comp_fst.comp_fst
    have hB₂_m : AEStronglyMeasurable (fun qθ : (ℝ × ℝ) × ℝ => B₂ qθ.1.2) (μ₂.prod μI) :=
      hB₂.aestronglyMeasurable.comp_snd.comp_fst
    have heq : Function.uncurry G = fun qθ =>
        (((1 - |qθ.2| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I)) *
          ((((xof qθ.1.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) *
          ((((xof qθ.1.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ)))) *
        B₁ qθ.1.1 * B₂ qθ.1.2 := by
      funext ⟨q, θ⟩
      dsimp [Function.uncurry, G]
      ring
    rw [heq]
    exact (hcont_part.aestronglyMeasurable.mul hB₁_m).mul hB₂_m
  have hμI_fin : IsFiniteMeasure μI := by
    dsimp [μI]
    infer_instance
  have hG_int : Integrable (Function.uncurry G) (μ₂.prod μI) := by
    have hdom : Integrable (fun qθ : (ℝ × ℝ) × ℝ => (‖B₁ qθ.1.1‖ * ‖B₂ qθ.1.2‖) * (1 : ℝ))
        (μ₂.prod μI) :=
      (hB₁.norm.mul_prod hB₂.norm).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hG_meas ?_
    have hθ_ae : ∀ᵐ qθ ∂(μ₂.prod μI), qθ.2 ∈ Icc (-1 : ℝ) 1 := by
      exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hθ_ae] with ⟨q, θ⟩ hθ
    dsimp [Function.uncurry, G]
    have habs_le : |θ| ≤ 1 := abs_le.mpr hθ
    have htri : ‖((1 - |θ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [abs_nonneg θ]
    have hphase : ‖Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hk1 := exp_factor_norm_le_one hN hη0 hη_le1 θ q.1
    have hk2 := exp_factor_norm_le_one hN hη0 hη_le1 θ q.2
    have hrearr :
        ‖((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
          (B₁ q.1 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))‖ =
        ‖((1 - |θ| : ℝ) : ℂ)‖ * ‖Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))‖ *
          (‖B₁ q.1‖ * ‖(((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))‖) *
          (‖B₂ q.2‖ * ‖(((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))‖) := by
      rw [mul_assoc (B₁ q.1), mul_assoc (B₂ q.2), norm_mul, norm_mul, norm_mul,
        norm_mul, norm_mul, norm_mul]
    rw [hrearr, hphase, mul_one]
    calc
      ‖((1 - |θ| : ℝ) : ℂ)‖ *
          (‖B₁ q.1‖ * ‖(((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))‖) *
          (‖B₂ q.2‖ * ‖(((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))‖)
          ≤ 1 * (‖B₁ q.1‖ * 1) * (‖B₂ q.2‖ * 1) := by
            gcongr
      _ = (‖B₁ q.1‖ * ‖B₂ q.2‖) * 1 := by ring
  have hinner_tri (q : ℝ × ℝ) :
      B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
        (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) =
      (Real.exp 20 : ℂ) * ∫ θ, G q θ ∂μI := by
    rw [selW_add_eq_triangular (xof q.1) (xof q.2)]
    set ccoef : ℂ := B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
        (((xof q.2) ^ (1 + η) : ℝ) : ℂ)
    set Iθ : ℂ := ∫ θ : ℝ in Icc (-1 : ℝ) 1,
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ)) *
        Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))
    change ccoef * ((Real.exp 20 : ℂ) * Iθ) = (Real.exp 20 : ℂ) * ∫ θ in Icc (-1 : ℝ) 1, G q θ
    rw [show ccoef * ((Real.exp 20 : ℂ) * Iθ) = (Real.exp 20 : ℂ) * (ccoef * Iθ) by ring]
    congr 1
    dsimp [Iθ]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    dsimp [G, ccoef]
    ring
  have hinner_J (θ : ℝ) : (∫ q, G q θ ∂μ₂) = A θ := by
    have hfac : (fun q : ℝ × ℝ => G q θ) = fun q =>
        (((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))) *
        ((B₁ q.1 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) := by
      funext q; dsimp [G]; ring
    have hcont_k : Continuous (fun u : ℝ =>
        (((xof u) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
      have hp : Continuous (fun u : ℝ => (xof u) ^ (1 + η)) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun u =>
          Or.inl (div_pos (Real.exp_pos u) hN0).ne'
      have he : Continuous (fun u : ℝ =>
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
        dsimp [xof]; fun_prop
      exact (Complex.continuous_ofReal.comp hp).mul he
    have hj1 : Integrable (fun u : ℝ =>
        B₁ u * (((xof u) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) μ₀ := by
      have heq : (fun u : ℝ => B₁ u * (((xof u) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) =
          fun u => B₁ u * ((((xof u) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
        funext u; ring
      rw [heq]
      refine hB₁.norm.mono' (hB₁.aestronglyMeasurable.mul hcont_k.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (exp_factor_norm_le_one hN hη0 hη_le1 θ u)
        (norm_nonneg _)).trans_eq (mul_one _)
    have hj2 : Integrable (fun v : ℝ =>
        B₂ v * (((xof v) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) μ₀ := by
      have heq : (fun v : ℝ => B₂ v * (((xof v) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) =
          fun v => B₂ v * ((((xof v) ^ (1 + η) : ℝ) : ℂ) *
            Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) := by
        funext v; ring
      rw [heq]
      refine hB₂.norm.mono' (hB₂.aestronglyMeasurable.mul hcont_k.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (exp_factor_norm_le_one hN hη0 hη_le1 θ v)
        (norm_nonneg _)).trans_eq (mul_one _)
    rw [hfac, integral_const_mul]
    change (((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))) *
      (∫ q : ℝ × ℝ,
        (B₁ q.1 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
        (B₂ q.2 * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))) ∂(μ₀.prod μ₀)) = A θ
    rw [integral_prod_mul_complex hj1 hj2]
    dsimp [A, Jfn, xof, μ₀]
    ring
  refine ⟨hF_int, hA_int, ?_⟩
  calc
    (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
        = ∫ q, (Real.exp 20 : ℂ) * (∫ θ, G q θ ∂μI) ∂μ₂ := by
          rw [hstep_mellin]
          refine integral_congr_ae (Eventually.of_forall hinner_tri)
    _ = (Real.exp 20 : ℂ) * ∫ q, (∫ θ, G q θ ∂μI) ∂μ₂ := integral_const_mul _ _
    _ = (Real.exp 20 : ℂ) * ∫ θ, (∫ q, G q θ ∂μ₂) ∂μI := by
          rw [MeasureTheory.integral_integral_swap hG_int]
    _ = (Real.exp 20 : ℂ) * ∫ θ in Icc (-1 : ℝ) 1, A θ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall hinner_J)

end

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowTriangularFactorizationAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowTriangularFactorization : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η) : ℝ) : ℂ) *
          Complex.exp ((-20+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ χ ψ : DirichletCharacter ℂ q, χ.IsPrimitive → ψ.IsPrimitive →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        let F := fun p : ℝ × ℝ =>
          W (point η p.1) (point η p.2) *
            Complex.exp ((((Real.log (N : ℝ)*(p.1+p.2) : ℝ) : ℂ))*Complex.I) *
            T q χ R η p.1*T q ψ R η p.2
        let A := fun θ : ℝ =>
          ((1-|θ| : ℝ) : ℂ) * Complex.exp (-(2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)) *
            J q N χ R η θ*J q N ψ R η θ
        MeasureTheory.Integrable F ∧
        MeasureTheory.IntegrableOn A (Set.Icc (-1 : ℝ) 1) ∧
        (∫ p : ℝ × ℝ, F p)/(((2*Real.pi)^2 : ℝ) : ℂ) =
          (Real.exp 20 : ℂ)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, A θ)) := by
  classical
  intro GRH pt G P M D K m Z B T sinc w W J hGRH q N _ hq hN χ ψ hχ hψ R η hR hη0 hη1
  have hLap := Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity hGRH
  have hLapχ := hLap q hq χ hχ R η hR hη0 hη1
  have hLapψ := hLap q hq ψ hψ R η hR hη0 hη1
  have hsinc : sinc =
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.selSinc := by
    funext x
    by_cases hx : x = 1 <;>
      simp [sinc,
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.selSinc, hx]
  have hw : w =
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.selW := by
    funext x
    simp [w,
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.selW, hsinc]
  have hW : W =
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.Wfn := by
    funext s t
    simp [W,
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.Wfn, hw]
  have hBχ : MeasureTheory.IntegrableOn (B q χ R η) (Set.Ioi (0 : ℝ)) := hLapχ.1
  have hBψ : MeasureTheory.IntegrableOn (B q ψ R η) (Set.Ioi (0 : ℝ)) := hLapψ.1
  have hTχ : ∀ y : ℝ, T q χ R η y =
      ∫ u : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I)) * B q χ R η u :=
    hLapχ.2.2
  have hTψ : ∀ y : ℝ, T q ψ R η y =
      ∫ v : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(((y * v : ℝ) : ℂ) * Complex.I)) * B q ψ R η v :=
    hLapψ.2.2
  have hmain := Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowTriangularFactorizationAux.analytic_triangular_factorization
    hN hη0 hη1 hBχ hBψ hTχ hTψ
  intro F A
  have hF : F = fun p : ℝ × ℝ =>
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope.Wfn
        (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
        (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
      Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * Complex.I) *
      T q χ R η p.1 * T q ψ R η p.2 := by
    funext p
    dsimp only [F, pt]
    rw [hW]
  have hA : A = fun θ : ℝ =>
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)) *
      (∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B q χ R η u * ((x ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x : ℂ))) *
      (∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B q ψ R η u * ((x ^ (1 + η) : ℝ) : ℂ) *
          Complex.exp ((-20 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x : ℂ))) := by
    rfl
  rw [hF, hA]
  exact hmain

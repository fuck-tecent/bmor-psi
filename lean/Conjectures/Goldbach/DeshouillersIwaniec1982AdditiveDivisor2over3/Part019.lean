import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part018
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesFrequencyVerticalBounds
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesSmoothedPerron
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesOrdinaryAbel
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsSummationAbel
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisRectangleIntegrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisRectangleInterpolation
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisVerticalCauchy
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisVerticalLineShift

section
-- Ported from AnalyticNumberTheory.DirichletSeries.HigherPerron in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

def logPerronKernel (σ u t : ℝ) : ℂ :=
  Complex.exp (((σ : ℂ)+t*I)*u) / (((σ : ℂ)+t*I)^2)

private lemma norm_sq_line (σ t : ℝ) : ‖(σ : ℂ)+t*I‖^2 = σ^2+t^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem norm_logPerronKernel (σ u t : ℝ) :
    ‖logPerronKernel σ u t‖ = Real.exp (σ*u) * (σ^2+t^2)⁻¹ := by
  rw [logPerronKernel, norm_div, norm_exp, norm_pow, norm_sq_line, div_eq_mul_inv]
  simp [Complex.mul_re]

theorem continuous_logPerronKernel {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Continuous (logPerronKernel σ u) := by
  have hn (t : ℝ) : (σ : ℂ)+t*I ≠ 0 := fun h => hσ.ne' (by simpa using congrArg Complex.re h)
  exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (((σ : ℂ)+t*I)*u))).div
    (by fun_prop) (fun t => pow_ne_zero 2 (hn t))

theorem integrable_logPerronKernel {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Integrable (logPerronKernel σ u) := by
  apply ((integrable_inv_sq_add hσ).const_mul (Real.exp (σ*u))).mono'
  · exact (continuous_logPerronKernel hσ u).aestronglyMeasurable
  · exact ae_of_all _ fun t => (norm_logPerronKernel σ u t).le

private lemma laplace_id {z : ℂ} (hz : 0 < z.re) :
    laplaceTransform (fun u : ℝ => (u : ℂ)) z = (z^2)⁻¹ := by
  have H := integral_gammaLaplaceKernel_rightHalfPlane (s := 2) (by norm_num) hz
  have hΓ : Complex.Gamma 2 = 1 := by simp
  simpa only [laplaceTransform, show (2 : ℂ)-1 = 1 by norm_num, Complex.cpow_one,
    Complex.cpow_neg, Complex.cpow_ofNat, hΓ, mul_one] using H

theorem integral_logPerronKernel {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (∫ t : ℝ, logPerronKernel σ u t)/(2*Real.pi) = ((max u 0 : ℝ) : ℂ) := by
  have hf : IntegrableOn (fun v : ℝ => Complex.exp (-(σ : ℂ)*v)*(v : ℂ)) (Ioi 0) := by
    have h := integrable_gammaLaplaceKernel (s := 2) (z := (σ : ℂ)) (by norm_num) hσ
    change IntegrableOn (fun v : ℝ => Complex.exp (-(σ : ℂ)*v)*(v : ℂ)^((2 : ℂ)-1)) _ at h
    simpa only [show (2 : ℂ)-1 = 1 by norm_num, Complex.cpow_one] using h
  have hline (t : ℝ) : laplaceTransform (fun v : ℝ => (v : ℂ)) ((σ : ℂ)+t*I) =
      (((σ : ℂ)+t*I)^2)⁻¹ := laplace_id (by simpa using hσ)
  have hF : Integrable (fun t : ℝ => laplaceTransform (fun v : ℝ => (v : ℂ)) ((σ : ℂ)+t*I)) := by
    have h := integrable_logPerronKernel hσ 0
    change Integrable (fun t : ℝ => Complex.exp (((σ : ℂ)+t*I)*(0 : ℝ))/(((σ : ℂ)+t*I)^2)) at h
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, hline] using h
  have hd (v : ℝ) : laplaceDamped σ (fun y : ℝ => (y : ℂ)) v =
      Complex.exp (-(σ : ℂ)*v) * ((max v 0 : ℝ) : ℂ) := by
    by_cases hv : 0 < v
    · simp [laplaceDamped, hv, max_eq_left hv.le]
    · simp [laplaceDamped, hv, max_eq_right (le_of_not_gt hv)]
  have hc : Continuous (laplaceDamped σ (fun v : ℝ => (v : ℂ))) := by
    rw [funext hd]
    fun_prop
  have H := bromwichIntegral_eq_damped hf hF (hc.continuousAt (x := u))
  rw [hd, ← mul_assoc, ← Complex.exp_add, show (σ : ℂ)*u+ -(σ : ℂ)*u = 0 by ring, Complex.exp_zero,
    one_mul] at H
  simpa only [bromwichIntegral, hline, logPerronKernel, div_eq_mul_inv] using H

end AnalyticNumberTheory.DirichletSeries

end

end

section


noncomputable section

open Complex Filter MeasureTheory Finset Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

theorem integral_partialSum_logPerron {σ : ℝ} (hσ : 0 < σ) (u : ℝ) (N : ℕ) :
    (∫ t : ℝ, F.partialSum a ((σ : ℂ)+t*I) N * logPerronKernel σ u t)/(2*Real.pi) =
      ∑ n ∈ range N, a n * ((max (u-F n) 0 : ℝ) : ℂ) :=
  F.integral_partialSum_smoothedPerron a (fun z => z^2) (fun v => ((max v 0 : ℝ) : ℂ)) σ
    (integrable_logPerronKernel hσ) (integral_logPerronKernel hσ) u N

theorem norm_sum_absolute_line_le {σ : ℝ} (h : F.AbsConvergesAt a (σ : ℂ)) (t : ℝ) :
    ‖F.sum a ((σ : ℂ)+t*I)‖ ≤ ∑' n, ‖a n‖ * Real.exp (-σ*F n) :=
  h.norm_sum_le_right_halfPlane (by simp)

theorem integrable_sum_logPerron {σ : ℝ} (hσ : 0 < σ) (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    Integrable (fun t : ℝ => F.sum a ((σ : ℂ)+t*I) * logPerronKernel σ u t) :=
  (F.integrable_tendsto_integral_partialSum_mul a h (integrable_logPerronKernel hσ u)).1

theorem logPerron_formula {σ : ℝ} (hσ : 0 < σ) (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    (∫ t : ℝ, F.sum a ((σ : ℂ)+t*I) * logPerronKernel σ u t)/(2*Real.pi) =
      ∑ n ∈ range (F.count u), a n * ((u-F n : ℝ) : ℂ) := by
  have H := F.smoothedPerron_formula a (fun z => z^2) (fun v => ((max v 0 : ℝ) : ℂ)) h
    (integrable_logPerronKernel hσ) (integral_logPerronKernel hσ)
    (fun v hv => by simp [max_eq_right hv.le]) u
  apply H.trans
  refine sum_congr rfl fun n hn => ?_
  rw [max_eq_left (sub_nonneg.mpr (F.lt_count_iff.mp (mem_range.mp hn)))]

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end

section


noncomputable section

open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

def powerLogPerronKernel (k : ℕ) (σ u t : ℝ) : ℂ :=
  Complex.exp (((σ : ℂ)+t*I)*u) / (((σ : ℂ)+t*I)^(k+1))

@[simp] theorem powerLogPerronKernel_one (σ u : ℝ) :
    powerLogPerronKernel 1 σ u = logPerronKernel σ u := rfl

theorem continuous_powerLogPerronKernel (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Continuous (powerLogPerronKernel k σ u) := by
  have hn (t : ℝ) : (σ : ℂ)+t*I ≠ 0 := fun h => hσ.ne' (by simpa using congrArg Complex.re h)
  exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (((σ : ℂ)+t*I)*u))).div
    (by fun_prop) (fun t => pow_ne_zero _ (hn t))

theorem integrable_powerLogPerronKernel {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Integrable (powerLogPerronKernel k σ u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply ((integrable_logPerronKernel hσ u).norm.div_const (σ^m)).mono'
    (continuous_powerLogPerronKernel _ hσ u).aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  let z := (σ : ℂ)+t*I
  have hz : σ ≤ ‖z‖ := by simpa [z, abs_of_pos hσ] using Complex.abs_re_le_norm z
  have he : powerLogPerronKernel (m+1) σ u t = logPerronKernel σ u t / z^m := by
    simp only [powerLogPerronKernel, logPerronKernel, z, div_div, show m+1+1=2+m by omega, pow_add]
  rw [he, norm_div, norm_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hσ _) (pow_le_pow_left₀ hσ.le hz _)

private lemma laplace_divided_power (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    laplaceTransform (fun v : ℝ => (v : ℂ)^k / k.factorial) z = (z^(k+1))⁻¹ := by
  have hs : 0 < ((k : ℂ)+1).re := by simp; positivity
  have H := integral_gammaLaplaceKernel_rightHalfPlane (s := (k : ℂ)+1) hs hz
  have hcast : (k : ℂ)+1 = ((k+1 : ℕ) : ℂ) := by simp
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.cpow_neg,
    Complex.Gamma_nat_eq_factorial] at H
  rw [hcast, Complex.cpow_natCast] at H
  unfold laplaceTransform
  simp_rw [← mul_div_assoc]
  rw [integral_div, H]
  have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

theorem integral_powerLogPerronKernel {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (∫ t : ℝ, powerLogPerronKernel k σ u t)/(2*Real.pi) =
      ((max u 0 : ℝ) : ℂ)^k / k.factorial := by
  let f := fun v : ℝ => (v : ℂ)^k / k.factorial
  have hf : IntegrableOn (fun v : ℝ => Complex.exp (-(σ : ℂ)*v)*f v) (Ioi 0) := by
    have H := integrable_gammaLaplaceKernel (s := (k : ℂ)+1) (z := (σ : ℂ)) (by simp; positivity) hσ
    change IntegrableOn (fun v : ℝ => Complex.exp (-(σ : ℂ)*v)*(v : ℂ)^(((k : ℂ)+1)-1)) _ at H
    simp only [add_sub_cancel_right, Complex.cpow_natCast] at H
    change Integrable (fun v : ℝ => Complex.exp (-(σ : ℂ)*v)*((v : ℂ)^k / k.factorial)) (volume.restrict (Ioi 0))
    simpa only [mul_div_assoc] using H.div_const (k.factorial : ℂ)
  have hline (t : ℝ) : laplaceTransform f ((σ : ℂ)+t*I) =
      (((σ : ℂ)+t*I)^(k+1))⁻¹ := laplace_divided_power k (by simpa using hσ)
  have hF : Integrable (fun t : ℝ => laplaceTransform f ((σ : ℂ)+t*I)) := by
    have H := integrable_powerLogPerronKernel hk hσ 0
    change Integrable (fun t : ℝ => Complex.exp (((σ : ℂ)+t*I)*(0 : ℝ))/(((σ : ℂ)+t*I)^(k+1))) at H
    simpa only [hline, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div] using H
  have hd (v : ℝ) : laplaceDamped σ f v =
      Complex.exp (-(σ : ℂ)*v) * (((max v 0 : ℝ) : ℂ)^k / k.factorial) := by
    by_cases hv : 0 < v
    · simp [laplaceDamped, f, hv, max_eq_left hv.le]
    · simp [laplaceDamped, hv, max_eq_right (le_of_not_gt hv), zero_pow hk.ne']
  have hc : Continuous (laplaceDamped σ f) := by rw [funext hd]; fun_prop
  have H := bromwichIntegral_eq_damped hf hF (hc.continuousAt (x := u))
  rw [hd, ← mul_assoc, ← Complex.exp_add, show (σ : ℂ)*u+ -(σ : ℂ)*u = 0 by ring,
    Complex.exp_zero, one_mul] at H
  simpa only [bromwichIntegral, hline, powerLogPerronKernel, div_eq_mul_inv] using H

end AnalyticNumberTheory.DirichletSeries

end

end

section


noncomputable section

open Complex MeasureTheory Finset

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

theorem powerLogPerron_formula {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ)
    (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    (∫ t : ℝ, F.sum a ((σ : ℂ)+t*I) * powerLogPerronKernel k σ u t)/(2*Real.pi) =
      ∑ n ∈ range (F.count u), a n * (((u-F n : ℝ) : ℂ)^k / k.factorial) := by
  let w := fun v : ℝ => ((max v 0 : ℝ) : ℂ)^k / k.factorial
  have H := F.smoothedPerron_formula a (fun s => s^(k+1)) w h
    (integrable_powerLogPerronKernel hk hσ) (integral_powerLogPerronKernel hk hσ)
    (fun v hv => by simp [w, max_eq_right hv.le, zero_pow hk.ne']) u
  apply H.trans
  refine sum_congr rfl fun n hn => ?_
  simp only [w, max_eq_left (sub_nonneg.mpr (F.lt_count_iff.mp (mem_range.mp hn)))]

private lemma cpow_real_exp (v : ℝ) (s : ℂ) :
    ((Real.exp v : ℝ) : ℂ)^s = Complex.exp (s*v) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, mul_comm]

theorem rieszPerron_formula {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ)
    (h : F.AbsConvergesAt a (σ : ℂ)) (u : ℝ) :
    (∫ t : ℝ, F.sum a ((σ : ℂ)+t*I) * (Complex.exp (((σ : ℂ)+t*I)*u)/rieszDenom k ((σ : ℂ)+t*I))) /
      (2*Real.pi) = ∑ n ∈ range (F.count u), a n *
        (((1-Real.exp (F n-u) : ℝ) : ℂ)^k / k.factorial) := by
  let w := fun v : ℝ => if 0 ≤ v then (((1-Real.exp (-v) : ℝ) : ℂ)^k / k.factorial) else 0
  have hK (v : ℝ) : Integrable (fun t : ℝ => Complex.exp (((σ : ℂ)+t*I)*v)/rieszDenom k ((σ : ℂ)+t*I)) := by
    simpa only [cpow_real_exp] using integrable_cpow_div_rieszDenom hk (Real.exp_pos v) hσ
  have hw (v : ℝ) : (∫ t : ℝ, Complex.exp (((σ : ℂ)+t*I)*v)/rieszDenom k ((σ : ℂ)+t*I))/(2*Real.pi) = w v := by
    have H := rieszKernel_eq hk (Real.exp_pos v) hσ
    simp only [rieszKernel, cpow_real_exp, Real.one_le_exp_iff, ← Real.exp_neg,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast] at H
    calc
      _ = (1/(2*Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp (((σ : ℂ)+t*I)*v)/rieszDenom k ((σ : ℂ)+t*I) := by ring
      _ = _ := H
  rw [F.smoothedPerron_formula a (rieszDenom k) w h hK hw (fun v hv => by simp [w, not_le.mpr hv]) u]
  refine sum_congr rfl fun n hn => ?_
  simp only [w, ite_eq_left (sub_nonneg.mpr (F.lt_count_iff.mp (mem_range.mp hn))), neg_sub]

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

end

end
end

section
-- Ported from AnalyticNumberTheory.DirichletSeries.LogarithmicTaper in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex Finset Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletSeries

def logWeightedSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * (Real.log (x/n) : ℂ)

def powerLogWeightedSum (k : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((Real.log (x/n) : ℂ)^k / k.factorial)

@[simp] theorem powerLogWeightedSum_one (a : ℕ → ℂ) (x : ℝ) :
    powerLogWeightedSum 1 a x = logWeightedSum a x := by
  simp [powerLogWeightedSum, logWeightedSum]

theorem powerLogWeightedSum_eq_perron {k : ℕ} (hk : 0 < k) {a : ℕ → ℂ} {x σ : ℝ}
    (hx : 0 < x) (hσ : 0 < σ) (h : LSeriesSummable a (σ : ℂ)) :
    powerLogWeightedSum k a x =
      (∫ t : ℝ, LSeries a ((σ : ℂ)+t*I) * (x : ℂ)^((σ : ℂ)+t*I) / (((σ : ℂ)+t*I)^(k+1))) /
        (2*Real.pi) := by
  let F := DirichletFrequency.logarithmic
  have H := F.powerLogPerron_formula (fun n => a (n+1)) hk hσ
    ((DirichletFrequency.logarithmic_absConvergesAt a _).mpr h) (Real.log x)
  have hi (t : ℝ) :
      F.sum (fun n => a (n+1)) ((σ : ℂ)+t*I) * powerLogPerronKernel k σ (Real.log x) t =
        LSeries a ((σ : ℂ)+t*I) * (x : ℂ)^((σ : ℂ)+t*I) / (((σ : ℂ)+t*I)^(k+1)) := by
    have ht : LSeriesSummable a ((σ : ℂ)+t*I) := h.of_re_le_re (by simp)
    rw [DirichletFrequency.logarithmic_sum, ht.dirichletSum_eq_LSeries, powerLogPerronKernel,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
      mul_comm ((σ : ℂ)+t*I), mul_div_assoc]
  have hS (N : ℕ) : ∑ n ∈ range N, a (n+1) * (((Real.log x-F n : ℝ) : ℂ)^k / k.factorial) =
      ∑ n ∈ Icc 1 N, a n * ((Real.log (x/n) : ℂ)^k / k.factorial) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_Icc_succ_top (Nat.succ_pos N), ih, Real.log_div hx.ne' (by positivity)]
      rfl
  dsimp only [F] at H hi hS
  rw [DirichletFrequency.logarithmic_count_log hx, hS, integral_congr_ae (ae_of_all _ hi)] at H
  exact H.symm

theorem logWeightedSum_eq_perron {a : ℕ → ℂ} {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ)
    (h : LSeriesSummable a (σ : ℂ)) :
    logWeightedSum a x =
      (∫ t : ℝ, LSeries a ((σ : ℂ)+t*I) * (x : ℂ)^((σ : ℂ)+t*I) / (((σ : ℂ)+t*I)^2))/(2*Real.pi) := by
  simpa only [powerLogWeightedSum_one] using powerLogWeightedSum_eq_perron (k := 1) (by decide) hx hσ h

theorem logWeightedSum_eq_integral {a : ℕ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    logWeightedSum a x = ∫ t : ℝ in 1..x, coeffPartialSum a ⌊t⌋₊ / (t : ℂ) := by
  have hp {t : ℝ} (ht : t ∈ Set.Icc 1 x) : 0 < t := zero_lt_one.trans_le ht.1
  have hlog (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log (hp ht).ne').ofReal_comp
  have hcont : ContinuousOn (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) (Set.Icc 1 x) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono (fun _ ht => (hp ht).ne'))
  have H := abel_summation_Icc_one_hasDerivAt a hx hlog hcont
  have hsum : logWeightedSum a x = (∑ n ∈ Icc 1 ⌊x⌋₊, a n)*(Real.log x : ℂ) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n*(Real.log n : ℂ) := by
    rw [logWeightedSum, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt (mem_Icc.mp hn).1)
    rw [Real.log_div (zero_lt_one.trans_le hx).ne' hn', Complex.ofReal_sub, mul_sub]
  rw [hsum, H, sub_sub_cancel]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Complex.ofReal_inv, div_eq_mul_inv]
  rfl

theorem logWeightedSum_sub_eq_short_sum (a : ℕ → ℂ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logWeightedSum a y - logWeightedSum a x =
      coeffPartialSum a ⌊x⌋₊ * (Real.log (y/x) : ℂ) +
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n * (Real.log (y/n) : ℂ) := by
  let b := fun n : ℕ => a n*(Real.log (y/n) : ℂ)
  have hsplit := sum_Ioc_consecutive b (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add, ← Finset.Icc_add_one_left_eq_Ioc (a := 0), zero_add] at hsplit
  unfold logWeightedSum
  rw [show (∑ n ∈ Icc 1 ⌊y⌋₊, a n * (Real.log (y/n) : ℂ)) = _ from hsplit.symm, add_sub_right_comm, coeffPartialSum, sum_mul, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt (mem_Icc.mp hn).1)
  dsimp only [b]
  rw [Real.log_div (hx.trans_le hxy).ne' hn', Real.log_div hx.ne' hn',
    Real.log_div (hx.trans_le hxy).ne' hx.ne']
  push_cast
  ring

theorem norm_logWeightedSum_sub_sub_le (a : ℕ → ℂ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖logWeightedSum a y - logWeightedSum a x - coeffPartialSum a ⌊x⌋₊*(Real.log (y/x) : ℂ)‖ ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ‖a n‖) * Real.log (y/x) := by
  rw [logWeightedSum_sub_eq_short_sum a hx hxy, add_sub_cancel_left, sum_mul]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hnx,hny⟩ := mem_Ioc.mp hn
  have hnx' : x < n := (Nat.floor_lt hx.le).mp hnx
  have hny' : (n : ℝ) ≤ y := (Nat.le_floor_iff (hx.trans_le hxy).le).mp hny
  have hn₀ := hx.trans hnx'
  have hratio : 1 ≤ y/n := (one_le_div hn₀).mpr hny'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hratio)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.log_le_log (zero_lt_one.trans_le hratio) (div_le_div_of_nonneg_left (hx.trans_le hxy).le hx hnx'.le)

end AnalyticNumberTheory.DirichletSeries

end

end

section


noncomputable section

open Finset

namespace AnalyticNumberTheory.DirichletSeries

def logTaperedSum (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  coeffPartialSum a ⌊Real.exp u⌋₊ +
    ∑ n ∈ Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (u+u)⌋₊, a n * (((u+u-Real.log n)/u : ℝ) : ℂ)

theorem logTaperedSum_eq_difference (a : ℕ → ℂ) {u : ℝ} (hu : 0 < u) :
    logTaperedSum a u = (logWeightedSum a (Real.exp (u+u)) -
      logWeightedSum a (Real.exp u))/(u : ℂ) := by
  have hxy : Real.exp u ≤ Real.exp (u+u) := Real.exp_le_exp.mpr (by linarith)
  rw [logWeightedSum_sub_eq_short_sum a (Real.exp_pos u) hxy, ← Real.exp_sub, add_sub_cancel_right, Real.log_exp, add_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
    Finset.sum_div, logTaperedSum]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn₀ : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.zero_le ⌊Real.exp u⌋₊).trans_lt (mem_Ioc.mp hn).1
  rw [Real.log_div (Real.exp_pos _).ne' hn₀.ne', Real.log_exp, Complex.ofReal_div, mul_div_assoc]

theorem norm_logTaperedSum_le (a : ℕ → ℂ) {u : ℝ} (hu : 0 < u) :
    ‖logTaperedSum a u‖ ≤ ∑ n ∈ Icc 1 ⌊Real.exp (u+u)⌋₊, ‖a n‖ := by
  let A := ⌊Real.exp u⌋₊
  let B := ⌊Real.exp (u+u)⌋₊
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hsplit := sum_Ioc_consecutive (fun n : ℕ => ‖a n‖) (Nat.zero_le A) hAB
  rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add] at hsplit
  change ‖coeffPartialSum a A + _‖ ≤ ∑ n ∈ Icc 1 B, ‖a n‖
  calc
    _ ≤ ‖coeffPartialSum a A‖ + ‖∑ n ∈ Ioc A B, a n * (((u+u-Real.log n)/u : ℝ) : ℂ)‖ := norm_add_le ..
    _ ≤ (∑ n ∈ Icc 1 A, ‖a n‖) + ∑ n ∈ Ioc A B, ‖a n‖ := by
      apply add_le_add (norm_sum_le ..)
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro n hn
      have hx : Real.exp u < n := (Nat.floor_lt (Real.exp_pos u).le).mp (mem_Ioc.mp hn).1
      have hy : (n : ℝ) ≤ Real.exp (u+u) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Ioc.mp hn).2
      have hn₀ := (Real.exp_pos _).trans hx
      have hl : u < Real.log n := (Real.lt_log_iff_exp_lt hn₀).mpr hx
      have hr : Real.log n ≤ u+u := (Real.log_le_iff_le_exp hn₀).mpr hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) hu.le)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hu).mpr (by linarith))
    _ = ∑ n ∈ Icc 1 B, ‖a n‖ := by simpa only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] using hsplit

end AnalyticNumberTheory.DirichletSeries

end

end
end

section
-- Ported from AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalBoundaryShift in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.


section


open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem integral_verticalLine_eq_of_boundary_decay {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b})
    (ha : Integrable (fun t : ℝ => F ((a : ℂ)+t*I)))
    (hb : Integrable (fun t : ℝ => F ((b : ℂ)+t*I)))
    {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc a b, ∀ y ∈ ({-T,T} : Set ℝ),
      ‖F ((x : ℂ)+y*I)‖ ≤ w T) :
    (∫ t : ℝ, F ((a : ℂ)+t*I)) = ∫ t : ℝ, F ((b : ℂ)+t*I) := by
  have A := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have B := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have H := (A.sub B).norm
  have W : Tendsto (fun T => 2*w T*(b-a)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hw.const_mul 2).mul_const (b-a)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto H W (by
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with T hT hT₀
    exact norm_vertical_integral_sub_le_horizontal (l := -T) (u := T) hab (by linarith) (hf.mono fun z hz => hz.1) hT)) (norm_nonneg _)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end
end

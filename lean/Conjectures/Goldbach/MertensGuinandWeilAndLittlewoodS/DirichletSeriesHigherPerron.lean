import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsIntegratedPartialFractions
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsIntegratedPoleTransform
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesFrequencyVerticalBounds
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesSmoothedPerron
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

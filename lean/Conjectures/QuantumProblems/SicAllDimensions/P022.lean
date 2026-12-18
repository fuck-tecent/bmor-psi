import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P013
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P021

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real MeasureTheory Set Filter Topology Metric
namespace SIC
def doubleSineShiftKernel (tau beta : ℂ) (t : ℝ) : ℂ :=
  (1 / (tau * t) - Complex.cosh (beta * t) / Complex.sinh (tau * t)) / t
def doubleSineShiftLogIntegral (tau beta : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), doubleSineShiftKernel tau beta t
lemma doubleSineShiftKernel_ofReal_mul (tau : ℝ) (htau : 0 < tau) (beta : ℂ) (t : ℝ) :
    doubleSineShiftKernel tau beta t =
      tau * doubleSineShiftKernel 1 (beta / tau) (tau * t) := by
  have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htau)
  by_cases ht : t = 0
  · simp [doubleSineShiftKernel, ht]
  · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [doubleSineShiftKernel, ofReal_mul, one_mul]
    field_simp [htauC, htC]
lemma continuousOn_doubleSineShiftKernel (tau beta : ℂ) (htau : 0 < tau.re) :
    ContinuousOn (doubleSineShiftKernel tau beta) (Ioi 0) := by
  intro t ht
  have hsinh : Complex.sinh (tau * (t : ℂ)) ≠ 0 := sinh_mul_ofReal_ne_zero_of_re_pos tau htau ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htauC : tau * (t : ℂ) ≠ 0 := mul_ne_zero (Complex.ne_zero_of_re_pos htau) htC
  have ct : ContinuousAt (fun s : ℝ => (s : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt
  have ctau : ContinuousAt (fun s : ℝ => tau * (s : ℂ)) t := continuousAt_const.mul ct
  have cbeta : ContinuousAt (fun s : ℝ => beta * (s : ℂ)) t := continuousAt_const.mul ct
  apply ContinuousAt.continuousWithinAt
  unfold doubleSineShiftKernel
  exact ((continuousAt_const.div₀ ctau htauC).sub
    ((Complex.continuous_cosh.continuousAt.comp_of_eq cbeta rfl).div₀
      (Complex.continuous_sinh.continuousAt.comp_of_eq ctau rfl) hsinh)).div₀ ct htC
lemma norm_doubleSineShiftKernel_le (tau beta : ℂ) {a : ℝ} (ha : 0 < a) (htau : a ≤ tau.re)
    (t : ℝ) (ht : 0 < t) :
    ‖doubleSineShiftKernel tau beta t‖ ≤
      (1 / (a * t) + Real.cosh (beta.re * t) / Real.sinh (a * t)) / t := by
  have hat : 0 < a * t := mul_pos ha ht
  have hatSinh : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr hat
  have htauNorm : a ≤ ‖tau‖ := htau.trans (Complex.re_le_norm tau)
  have hsinh : Real.sinh (a * t) ≤ ‖Complex.sinh (tau * (t : ℂ))‖ :=
    sinh_mul_le_norm_sinh_mul_ofReal tau htau ht.le
  rw [doubleSineShiftKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  apply div_le_div_of_nonneg_right _ ht.le
  calc
    ‖1 / (tau * (t : ℂ)) - Complex.cosh (beta * (t : ℂ)) /
        Complex.sinh (tau * (t : ℂ))‖ ≤
        ‖1 / (tau * (t : ℂ))‖ +
          ‖Complex.cosh (beta * (t : ℂ)) / Complex.sinh (tau * (t : ℂ))‖ :=
      norm_sub_le _ _
    _ = 1 / (‖tau‖ * t) +
        ‖Complex.cosh (beta * (t : ℂ))‖ / ‖Complex.sinh (tau * (t : ℂ))‖ := by
      rw [Complex.norm_div, Complex.norm_div, norm_one, one_div, norm_mul, norm_real,
        Real.norm_of_nonneg ht.le]
      simp only [one_div]
    _ ≤ 1 / (a * t) + Real.cosh (beta.re * t) / Real.sinh (a * t) := by
      apply add_le_add
      · exact one_div_le_one_div_of_le hat
          (mul_le_mul_of_nonneg_right htauNorm ht.le)
      · apply div_le_div₀ (zero_le_one.trans (Real.one_le_cosh _)) _ hatSinh hsinh
        simpa using norm_cosh_le_cosh_re (beta * (t : ℂ))
private lemma norm_shift_numerator_le (tau beta : ℂ) {T : ℝ} (htau : ‖tau‖ ≤ T)
    (hbeta : ‖beta‖ ≤ T) (t : ℝ) (ht : 0 < t) (htT : T * t ≤ 1) :
    ‖Complex.sinh (tau * t) - tau * t * Complex.cosh (beta * t)‖ ≤ 3 * T ^ 3 * t ^ 3 := by
  let x : ℂ := tau * t
  let y : ℂ := beta * t
  let u : ℝ := T * t
  have hT : 0 ≤ T := (norm_nonneg tau).trans htau
  have hu : 0 ≤ u := mul_nonneg hT ht.le
  have hx : ‖x‖ ≤ u := by
    simp only [x, u, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right htau ht.le
  have hy : ‖y‖ ≤ u := by
    simp only [y, u, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right hbeta ht.le
  have hx1 : ‖x‖ ≤ 1 := hx.trans htT
  have hy1 : ‖y‖ ≤ 1 := hy.trans htT
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u - 1)]
  have hu5 : u ^ 5 ≤ u ^ 3 := by
    calc
      u ^ 5 = u ^ 3 * u ^ 2 := by ring
      _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu 3)
      _ = u ^ 3 := mul_one _
  have hA : ‖Complex.sinh x - (x + x ^ 3 / 6)‖ ≤ u ^ 3 :=
    (norm_sinh_sub_cubic_le hx1).trans <|
      (pow_le_pow_left₀ (norm_nonneg x) hx 5).trans hu5
  have hB : ‖x ^ 3 / 6‖ ≤ u ^ 3 / 6 := by
    rw [Complex.norm_div, norm_pow]
    norm_num
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx 3) (by norm_num)
  have hC : ‖x * (Complex.cosh y - (1 + y ^ 2 / 2))‖ ≤ u ^ 3 := by
    calc
      ‖x * (Complex.cosh y - (1 + y ^ 2 / 2))‖ =
          ‖x‖ * ‖Complex.cosh y - (1 + y ^ 2 / 2)‖ := norm_mul _ _
      _ ≤ ‖x‖ * ‖y‖ ^ 4 := mul_le_mul_of_nonneg_left
        (norm_cosh_sub_quadratic_le hy1) (norm_nonneg x)
      _ ≤ u * u ^ 4 := mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg y) hy 4)
        (pow_nonneg (norm_nonneg y) _) hu
      _ = u ^ 5 := by ring
      _ ≤ u ^ 3 := hu5
  have hD : ‖x * y ^ 2 / 2‖ ≤ u ^ 3 / 2 := by
    rw [Complex.norm_div, norm_mul, norm_pow]
    norm_num
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      ‖x‖ * ‖y‖ ^ 2 ≤ u * u ^ 2 := mul_le_mul hx
        (pow_le_pow_left₀ (norm_nonneg y) hy 2) (pow_nonneg (norm_nonneg y) _) hu
      _ = u ^ 3 := by ring
  have hdecomp : Complex.sinh x - x * Complex.cosh y =
      (Complex.sinh x - (x + x ^ 3 / 6)) + x ^ 3 / 6 -
        x * (Complex.cosh y - (1 + y ^ 2 / 2)) - x * y ^ 2 / 2 := by
    ring
  change ‖Complex.sinh x - x * Complex.cosh y‖ ≤ _
  rw [hdecomp]
  calc
    ‖(Complex.sinh x - (x + x ^ 3 / 6)) + x ^ 3 / 6 -
        x * (Complex.cosh y - (1 + y ^ 2 / 2)) - x * y ^ 2 / 2‖ ≤
        ‖Complex.sinh x - (x + x ^ 3 / 6)‖ + ‖x ^ 3 / 6‖ +
          ‖x * (Complex.cosh y - (1 + y ^ 2 / 2))‖ + ‖x * y ^ 2 / 2‖ := by
      grw [norm_sub_le, norm_sub_le, norm_add_le]
    _ ≤ u ^ 3 + u ^ 3 / 6 + u ^ 3 + u ^ 3 / 2 := by gcongr
    _ ≤ 3 * T ^ 3 * t ^ 3 := by
      dsimp [u]
      ring_nf
      nlinarith [pow_nonneg hT 3, pow_nonneg ht.le 3]
lemma norm_doubleSineShiftKernel_le_of_mul_le_one (tau beta : ℂ) {a T : ℝ} (ha : 0 < a)
    (htau : a ≤ tau.re) (htauT : ‖tau‖ ≤ T) (hbeta : ‖beta‖ ≤ T) (t : ℝ) (ht : 0 < t)
    (htT : T * t ≤ 1) :
    ‖doubleSineShiftKernel tau beta t‖ ≤ 4 * T ^ 3 / a ^ 2 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htauC : tau ≠ 0 := Complex.ne_zero_of_re_pos (ha.trans_le htau)
  have hsinhC : Complex.sinh (tau * (t : ℂ)) ≠ 0 :=
    sinh_mul_ofReal_ne_zero_of_re_pos tau (ha.trans_le htau) ht
  have hkernel : doubleSineShiftKernel tau beta t =
      (Complex.sinh (tau * t) - tau * t * Complex.cosh (beta * t)) /
        (tau * t ^ 2 * Complex.sinh (tau * t)) := by
    unfold doubleSineShiftKernel
    field_simp [htC, htauC, hsinhC]
  have hT : 0 ≤ T := (norm_nonneg tau).trans htauT
  have hnum : ‖Complex.sinh (tau * t) - tau * t * Complex.cosh (beta * t)‖ ≤
      3 * T ^ 3 * t ^ 3 := norm_shift_numerator_le tau beta htauT hbeta t ht htT
  have hat : 0 < a * t := mul_pos ha ht
  have hsinh : Real.sinh (a * t) ≤ ‖Complex.sinh (tau * (t : ℂ))‖ :=
    sinh_mul_le_norm_sinh_mul_ofReal tau htau ht.le
  have hden : a ^ 2 * t ^ 3 ≤ ‖tau * (t : ℂ) ^ 2 * Complex.sinh (tau * t)‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc
      a ^ 2 * t ^ 3 = a * t ^ 2 * (a * t) := by ring
      _ ≤ ‖tau‖ * t ^ 2 * Real.sinh (a * t) := by
        gcongr
        · exact htau.trans (Complex.re_le_norm tau)
        · exact Real.self_le_sinh_iff.mpr hat.le
      _ ≤ ‖tau‖ * t ^ 2 * ‖Complex.sinh (tau * (t : ℂ))‖ := by gcongr
  have hdenPos : 0 < a ^ 2 * t ^ 3 := mul_pos (sq_pos_of_pos ha) (pow_pos ht 3)
  rw [hkernel, Complex.norm_div]
  calc
    ‖Complex.sinh (tau * ↑t) - tau * ↑t * Complex.cosh (beta * ↑t)‖ /
        ‖tau * ↑t ^ 2 * Complex.sinh (tau * ↑t)‖ ≤
        (3 * T ^ 3 * t ^ 3) / (a ^ 2 * t ^ 3) :=
      div_le_div₀ (by positivity) hnum hdenPos hden
    _ = 3 * T ^ 3 / a ^ 2 := by field_simp [ha.ne', ht.ne']
    _ ≤ 4 * T ^ 3 / a ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg a)
      nlinarith [pow_nonneg hT 3]
lemma integrableOn_shiftTailBound {a b c : ℝ} (ha : 0 < a) (hab : |b| < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (1 / (a * t) + Real.cosh (b * t) / Real.sinh (a * t)) / t)
      (Ioi c) := by
  let f := fun t : ℝ => (1 / (a * t) + Real.cosh (b * t) / Real.sinh (a * t)) / t
  let d := max c (1 / a)
  have hcd : c ≤ d := le_max_left _ _
  have hda : 1 / a ≤ d := le_max_right _ _
  have hd : 0 < d := hc.trans_le hcd
  have hcont : ContinuousOn f (Ioi 0) := by
    intro t ht
    have hat : 0 < a * t := mul_pos ha ht
    have htne : t ≠ 0 := ht.ne'
    have hatne : a * t ≠ 0 := hat.ne'
    have hsinhne : Real.sinh (a * t) ≠ 0 := (Real.sinh_pos_iff.mpr hat).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp [f]
    fun_prop (disch := assumption)
  have hlocal : IntegrableOn f (Ioc c d) := by
    have hcontIcc : ContinuousOn f (Icc c d) := hcont.mono (by
      intro t ht
      exact lt_of_lt_of_le hc ht.1)
    exact hcontIcc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let q := fun t : ℝ => (1 / a) * t ^ (-2 : ℝ) +
    (4 / c) * Real.exp (-(a - |b|) * t)
  have hq : IntegrableOn q (Ioi d) := by
    apply Integrable.add
    · exact (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hd).const_mul _
    · exact (exp_neg_integrableOn_Ioi d (sub_pos.mpr hab)).const_mul _
  have hcontTail : ContinuousOn f (Ioi d) := hcont.mono fun _ ht => hd.trans ht
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi d)) :=
    hcontTail.aestronglyMeasurable measurableSet_Ioi
  have htail : IntegrableOn f (Ioi d) := by
    apply hq.mono' hfmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htd : d < t := ht
    have ht0 : 0 < t := hd.trans htd
    have hct : c < t := hcd.trans_lt htd
    have hat : 0 < a * t := mul_pos ha ht0
    have hat1 : 1 ≤ a * t := by
      calc
        1 = a * (1 / a) := by field_simp
        _ ≤ a * t := mul_le_mul_of_nonneg_left (hda.trans_lt htd).le ha.le
    have hsinh : Real.exp (a * t) / 4 ≤ Real.sinh (a * t) :=
      exp_div_four_le_sinh hat1
    have hcosh : Real.cosh (b * t) ≤ Real.exp (|b| * t) := by
      calc
        Real.cosh (b * t) ≤ Real.exp |b * t| := cosh_le_exp_abs _
        _ = Real.exp (|b| * t) := by rw [abs_mul, abs_of_pos ht0]
    have hratio : Real.cosh (b * t) / Real.sinh (a * t) ≤
        4 * Real.exp (-(a - |b|) * t) := by
      calc
        Real.cosh (b * t) / Real.sinh (a * t) ≤
            Real.exp (|b| * t) / (Real.exp (a * t) / 4) :=
          div_le_div₀ (Real.exp_pos _).le hcosh (by positivity) hsinh
        _ = 4 * Real.exp (-(a - |b|) * t) := by
          field_simp [Real.exp_ne_zero]
          rw [← Real.exp_add]
          congr 2
          ring
    have hfnonneg : 0 ≤ f t := by
      dsimp [f]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hfnonneg]
    calc
      f t ≤ 1 / (a * t ^ 2) + (4 / c) * Real.exp (-(a - |b|) * t) := by
        dsimp [f]
        rw [add_div]
        apply add_le_add
        · field_simp [ha.ne', ht0.ne']
          norm_num
        · calc
            Real.cosh (b * t) / Real.sinh (a * t) / t ≤
                (4 * Real.exp (-(a - |b|) * t)) / c :=
              div_le_div₀ (by positivity) hratio hc hct.le
            _ = (4 / c) * Real.exp (-(a - |b|) * t) := by ring
      _ = q t := by
        dsimp [q]
        rw [Real.rpow_neg (le_of_lt ht0), Real.rpow_two]
        field_simp [ha.ne', ht0.ne']
  rw [← Ioc_union_Ioi_eq_Ioi hcd]
  exact hlocal.union htail
lemma doubleSineShiftKernel_dominated {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : b < a)
    (hT : 0 < T) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ tau beta : ℂ, a ≤ tau.re → ‖tau‖ ≤ T →
      |beta.re| ≤ b → ‖beta‖ ≤ T → ∀ t ∈ Ioi (0 : ℝ),
        ‖doubleSineShiftKernel tau beta t‖ ≤ g t := by
  let q := fun t : ℝ => (1 / (a * t) + Real.cosh (b * t) / Real.sinh (a * t)) / t
  let g := fun t : ℝ => if t ≤ 1 / T then 4 * T ^ 3 / a ^ 2 else q t
  refine ⟨g, ?_, ?_⟩
  · have hcut : 0 < 1 / T := one_div_pos.mpr hT
    have hnear : IntegrableOn (fun _ : ℝ => 4 * T ^ 3 / a ^ 2) (Ioc 0 (1 / T)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hnearG : IntegrableOn g (Ioc 0 (1 / T)) := hnear.congr_fun (fun t ht => by
      simp only [g, ite_eq_left ht.2]) measurableSet_Ioc
    have htail : IntegrableOn q (Ioi (1 / T)) := by
      exact integrableOn_shiftTailBound ha (by simpa [abs_of_nonneg hb] using hab) hcut
    have htailG : IntegrableOn g (Ioi (1 / T)) := htail.congr_fun (fun t ht => by
      have hlt : 1 / T < t := ht
      simp only [g, ite_eq_right (not_le_of_gt hlt)]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hcut.le]
    exact hnearG.union htailG
  · intro tau beta htau htauT hbeta hbetaT t ht
    have ht0 : 0 < t := ht
    by_cases htc : t ≤ 1 / T
    · simp only [g, ite_eq_left htc]
      apply norm_doubleSineShiftKernel_le_of_mul_le_one tau beta ha htau htauT hbetaT t ht
      simpa [mul_comm] using (le_div_iff₀ hT).mp htc
    · simp only [g, ite_eq_right htc, q]
      refine (norm_doubleSineShiftKernel_le tau beta ha htau t ht).trans ?_
      apply div_le_div_of_nonneg_right _ ht.le
      apply add_le_add (le_refl _)
      apply div_le_div_of_nonneg_right _ (Real.sinh_pos_iff.mpr (mul_pos ha ht)).le
      rw [Real.cosh_le_cosh]
      simpa [abs_mul, abs_of_pos ht0, abs_of_nonneg hb] using
        mul_le_mul_of_nonneg_right hbeta ht0.le
lemma integrableOn_doubleSineShiftKernel (tau beta : ℂ) (h : |beta.re| < tau.re) :
    IntegrableOn (doubleSineShiftKernel tau beta) (Ioi 0) := by
  let a := (tau.re + |beta.re|) / 2
  let b := |beta.re|
  let T := max ‖tau‖ ‖beta‖
  have htauRe : 0 < tau.re := (abs_nonneg beta.re).trans_lt h
  have ha : 0 < a := by dsimp [a]; nlinarith [abs_nonneg beta.re]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : b < a := by dsimp [a, b]; linarith
  have hT : 0 < T := (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos htauRe)).trans_le
    (le_max_left _ _)
  obtain ⟨g, hg, hdom⟩ := doubleSineShiftKernel_dominated ha hb hab hT
  apply hg.mono'
  · exact (continuousOn_doubleSineShiftKernel tau beta htauRe).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply hdom tau beta
    · dsimp [a]
      linarith
    · exact le_max_left _ _
    · exact le_rfl
    · exact le_max_right _ _
    · exact ht
theorem differentiableOn_doubleSineShiftLogIntegral_left (beta : ℂ) :
    DifferentiableOn ℂ (fun tau => doubleSineShiftLogIntegral tau beta)
      {tau : ℂ | |beta.re| < tau.re} := by
  let U : Set ℂ := {tau : ℂ | |beta.re| < tau.re}
  apply differentiableOn_integral_of_locally_bounded (U := U)
  · intro tau htau
    exact (continuousOn_doubleSineShiftKernel tau beta
      ((abs_nonneg beta.re).trans_lt htau)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro tau htau
    have ht0 : 0 < t := ht
    have htauRe : 0 < tau.re := (abs_nonneg beta.re).trans_lt htau
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have htauC : tau * (t : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ne_zero_of_re_pos htauRe) htC
    have hsinh : Complex.sinh (tau * (t : ℂ)) ≠ 0 :=
      sinh_mul_ofReal_ne_zero_of_re_pos tau htauRe ht0
    unfold doubleSineShiftKernel
    fun_prop (disch := aesop)
  · intro tau₀ htau₀
    have htau₀' : |beta.re| < tau₀.re := htau₀
    let r := (tau₀.re - |beta.re|) / 2
    let a := |beta.re| + r
    let b := |beta.re|
    let T := max (‖tau₀‖ + r) ‖beta‖
    have hr : 0 < r := by dsimp [r]; linarith
    have ha : 0 < a := by dsimp [a]; nlinarith [abs_nonneg beta.re]
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hab : b < a := by dsimp [a, b]; linarith
    have htau₀Re : 0 < tau₀.re := (abs_nonneg beta.re).trans_lt htau₀'
    have hT : 0 < T := by
      apply lt_of_lt_of_le (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos htau₀Re))
      exact le_max_of_le_left (le_add_of_nonneg_right hr.le)
    refine ⟨r, hr, ?_, ?_⟩
    · intro tau htau
      have hre := abs_re_sub_le_of_mem_closedBall htau
      dsimp [U]
      dsimp [r] at hre ⊢
      rw [abs_le] at hre
      linarith [htau₀']
    · obtain ⟨g, hg, hdom⟩ := doubleSineShiftKernel_dominated ha hb hab hT
      refine ⟨g, hg, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro tau htau
      have hre := abs_re_sub_le_of_mem_closedBall htau
      apply hdom tau beta
      · dsimp [a, r] at hre ⊢
        rw [abs_le] at hre
        linarith
      · exact (norm_le_of_mem_closedBall htau).trans (le_max_left _ _)
      · exact le_rfl
      · exact le_max_right _ _
      · exact ht
theorem differentiableOn_doubleSineShiftLogIntegral_right (tau : ℂ) :
    DifferentiableOn ℂ (fun beta => doubleSineShiftLogIntegral tau beta)
      {beta : ℂ | |beta.re| < tau.re} := by
  let U : Set ℂ := {beta : ℂ | |beta.re| < tau.re}
  apply differentiableOn_integral_of_locally_bounded (U := U)
  · intro beta hbeta
    exact (continuousOn_doubleSineShiftKernel tau beta
      ((abs_nonneg beta.re).trans_lt hbeta)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro beta hbeta
    have htauRe : 0 < tau.re := (abs_nonneg beta.re).trans_lt hbeta
    have ht0 : 0 < t := ht
    have hsinh : Complex.sinh (tau * (t : ℂ)) ≠ 0 :=
      sinh_mul_ofReal_ne_zero_of_re_pos tau htauRe ht0
    unfold doubleSineShiftKernel
    fun_prop (disch := aesop)
  · intro beta₀ hbeta₀
    have hbeta₀' : |beta₀.re| < tau.re := hbeta₀
    let r := (tau.re - |beta₀.re|) / 2
    let a := tau.re
    let b := |beta₀.re| + r
    let T := max ‖tau‖ (‖beta₀‖ + r)
    have hr : 0 < r := by dsimp [r]; linarith
    have ha : 0 < a := by dsimp [a]; exact (abs_nonneg beta₀.re).trans_lt hbeta₀'
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hab : b < a := by dsimp [a, b, r]; linarith
    have hT : 0 < T := by
      apply lt_of_lt_of_le (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos ha))
      exact le_max_left _ _
    have habs : ∀ beta ∈ closedBall beta₀ r, |beta.re| ≤ |beta₀.re| + r := fun beta hbeta => by
      linarith [abs_re_sub_le_of_mem_closedBall hbeta, abs_sub_abs_le_abs_sub beta.re beta₀.re]
    refine ⟨r, hr, ?_, ?_⟩
    · intro beta hbeta
      have := habs beta hbeta
      dsimp [U]
      dsimp [r] at this ⊢
      linarith
    · obtain ⟨g, hg, hdom⟩ := doubleSineShiftKernel_dominated ha hb hab hT
      refine ⟨g, hg, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro beta hbeta
      apply hdom tau beta
      · exact le_rfl
      · exact le_max_left _ _
      · exact habs beta hbeta
      · exact (norm_le_of_mem_closedBall hbeta).trans (le_max_right _ _)
      · exact ht
lemma doubleSineShiftLogIntegral_one_ofReal (alpha : ℝ) (h : |alpha| < 1) :
    doubleSineShiftLogIntegral 1 alpha = (Real.log (2 * Real.cos (π * alpha / 2)) : ℂ) := by
  let f := fun t : ℝ => 1 / t ^ 2 - Real.cosh (alpha * t) / (t * Real.sinh t)
  calc
    doubleSineShiftLogIntegral 1 alpha = ∫ t in Ioi (0 : ℝ), (f t : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ht.ne'
      have hsinh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
      dsimp [f, doubleSineShiftKernel]
      push_cast
      field_simp [ht0, hsinh]
    _ = ((((∫ t in Ioi (0 : ℝ), f t) : ℝ)) : ℂ) := integral_ofReal
    _ = (Real.log (2 * Real.cos (π * alpha / 2)) : ℂ) := by
      rw [integral_inv_sq_sub_cosh_div_sinh alpha h]
theorem exp_doubleSineShiftLogIntegral_one (alpha : ℂ) (h : |alpha.re| < 1) :
    Complex.exp (doubleSineShiftLogIntegral 1 alpha) = 2 * Complex.cos (π * alpha / 2) := by
  let U : Set ℂ := {z : ℂ | |z.re| < 1}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hUc : IsPreconnected U := by
    have hUeq : U = {z : ℂ | (-1 : ℝ) < z.re} ∩ {z : ℂ | z.re < 1} := by
      ext z
      simp only [U, mem_ofPred_eq, mem_inter_iff, abs_lt]
    rw [hUeq]
    exact ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hf : DifferentiableOn ℂ (fun z => Complex.exp (doubleSineShiftLogIntegral 1 z)) U :=
    differentiableOn_doubleSineShiftLogIntegral_right 1 |>.cexp
  have hg : DifferentiableOn ℂ (fun z : ℂ => 2 * Complex.cos (π * z / 2)) U := by
    fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ U →
      Complex.exp (doubleSineShiftLogIntegral 1 x) = 2 * Complex.cos (π * x / 2) := by
    intro x hx
    have hx' : |x| < 1 := by simpa [U] using hx
    have hangle : -(π / 2) < π * x / 2 ∧ π * x / 2 < π / 2 := by
      obtain ⟨hxl, hxu⟩ := abs_lt.mp hx'
      constructor <;> nlinarith [Real.pi_pos]
    have hcos : 0 < 2 * Real.cos (π * x / 2) := mul_pos two_pos <|
      Real.cos_pos_of_mem_Ioo hangle
    rw [doubleSineShiftLogIntegral_one_ofReal x hx']
    rw [← Complex.ofReal_exp, Real.exp_log hcos]
    push_cast
    rfl
  exact eqOn_of_differentiableOn_of_eqOn_real hU hUc hf hg (x₀ := 0) (by simp [U]) hreal h
lemma doubleSineShiftLogIntegral_ofReal (tau : ℝ) (htau : 0 < tau) (beta : ℂ) :
    doubleSineShiftLogIntegral tau beta = doubleSineShiftLogIntegral 1 (beta / tau) := by
  unfold doubleSineShiftLogIntegral
  conv_lhs =>
    enter [2, t]
    rw [doubleSineShiftKernel_ofReal_mul tau htau beta t]
  rw [integral_const_mul]
  rw [integral_comp_mul_left_Ioi (doubleSineShiftKernel 1 (beta / tau)) 0 htau, mul_zero]
  simp [htau.ne']
theorem exp_doubleSineShiftLogIntegral (tau beta : ℂ) (h : |beta.re| < tau.re) :
    Complex.exp (doubleSineShiftLogIntegral tau beta) =
      2 * Complex.cos (π * beta / (2 * tau)) := by
  let U : Set ℂ := {z : ℂ | |beta.re| < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt |beta.re|).isPreconnected
  have hf : DifferentiableOn ℂ (fun z => Complex.exp (doubleSineShiftLogIntegral z beta)) U :=
    (differentiableOn_doubleSineShiftLogIntegral_left beta).cexp
  have hg : DifferentiableOn ℂ (fun z : ℂ => 2 * Complex.cos (π * beta / (2 * z))) U := by
    intro z hz
    have hzRe : 0 < z.re := (abs_nonneg beta.re).trans_lt hz
    have hzne : z ≠ 0 := Complex.ne_zero_of_re_pos hzRe
    have htwoz : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hzne
    fun_prop (disch := assumption)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ U →
      Complex.exp (doubleSineShiftLogIntegral x beta) =
        2 * Complex.cos (π * beta / (2 * x)) := by
    intro x hx
    have hx' : |beta.re| < x := by simpa [U] using hx
    have hx0 : 0 < x := (abs_nonneg beta.re).trans_lt hx'
    have hquot : |(beta / (x : ℂ)).re| < 1 := by
      rw [Complex.div_ofReal_re, abs_div, abs_of_pos hx0, div_lt_one hx0]
      exact hx'
    rw [doubleSineShiftLogIntegral_ofReal x hx0 beta]
    convert exp_doubleSineShiftLogIntegral_one (beta / (x : ℂ)) hquot using 1
    field_simp [Complex.ofReal_ne_zero.mpr hx0.ne']
  exact eqOn_of_differentiableOn_of_eqOn_real hU hUc hf hg
    (x₀ := |beta.re| + 1) (by simp [U]) hreal h
theorem exp_doubleSineShiftLogIntegral_sub_two_mul (z tau : ℂ) (hz : 0 < z.re)
    (hzUpper : z.re < tau.re) :
    Complex.exp (doubleSineShiftLogIntegral tau (tau - 2 * z)) =
      2 * Complex.sin (π * z / tau) := by
  have htau0 : tau ≠ 0 := Complex.ne_zero_of_re_pos (hz.trans hzUpper)
  have hbeta : |(tau - 2 * z).re| < tau.re := by
    simp only [sub_re, mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [abs_lt]
    constructor <;> linarith
  rw [exp_doubleSineShiftLogIntegral tau (tau - 2 * z) hbeta,
    show π * (tau - 2 * z) / (2 * tau) = π / 2 - π * z / tau by field_simp,
    Complex.cos_pi_div_two_sub]
theorem exp_doubleSineShiftLogIntegral_one_sub_two_mul (z : ℂ) (hz : 0 < z.re)
    (hzUpper : z.re < 1) :
    Complex.exp (doubleSineShiftLogIntegral 1 (1 - 2 * z)) = 2 * Complex.sin (π * z) := by
  have hbeta : |(1 - 2 * z).re| < (1 : ℂ).re := by
    simp only [sub_re, one_re, mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [abs_lt]
    constructor <;> linarith
  rw [exp_doubleSineShiftLogIntegral 1 (1 - 2 * z) hbeta,
    show π * (1 - 2 * z) / (2 * 1) = π / 2 - π * z by ring, Complex.cos_pi_div_two_sub]
end SIC
end
end

section
noncomputable section
open Complex Real MeasureTheory Set
namespace SIC
lemma doubleSineComplexKernel_add_one_sub (z tau : ℂ) (t : ℝ) (htau : tau ≠ 0) (ht : t ≠ 0)
    (hs : Complex.sinh (tau * t) ≠ 0) :
    doubleSineComplexKernel (z + 1) tau t - doubleSineComplexKernel z tau t =
      2 * doubleSineShiftKernel tau (tau - 2 * z) t := by
  have htC : (t : ℂ) ≠ 0 := by
    exact_mod_cast ht
  have hsinh_t : Complex.sinh (t : ℂ) ≠ 0 := sinh_ofReal_ne_zero ht
  have hsub :
      Complex.sinh ((tau + 1 - 2 * (z + 1)) * t) =
        Complex.sinh ((tau - 2 * z) * t) * Complex.cosh t -
          Complex.cosh ((tau - 2 * z) * t) * Complex.sinh t := by
    rw [← Complex.sinh_sub]
    congr 1
    ring
  have hadd :
      Complex.sinh ((tau + 1 - 2 * z) * t) =
        Complex.sinh ((tau - 2 * z) * t) * Complex.cosh t +
          Complex.cosh ((tau - 2 * z) * t) * Complex.sinh t := by
    rw [← Complex.sinh_add]
    congr 1
    ring
  unfold doubleSineComplexKernel doubleSineShiftKernel
  rw [hsub, hadd]
  field_simp
  ring
lemma doubleSineComplexKernel_add_tau_sub (z tau : ℂ) (t : ℝ) (htau : tau ≠ 0) (ht : t ≠ 0)
    (hs : Complex.sinh (tau * t) ≠ 0) :
    doubleSineComplexKernel (z + tau) tau t - doubleSineComplexKernel z tau t =
      2 * doubleSineShiftKernel 1 (1 - 2 * z) t := by
  have htC : (t : ℂ) ≠ 0 := by
    exact_mod_cast ht
  have hsinh_t : Complex.sinh (t : ℂ) ≠ 0 := sinh_ofReal_ne_zero ht
  have hs' : Complex.sinh ((t : ℂ) * tau) ≠ 0 := by
    simpa only [mul_comm] using hs
  have hsub :
      Complex.sinh ((tau + 1 - 2 * (z + tau)) * t) =
        Complex.sinh ((1 - 2 * z) * t) * Complex.cosh (tau * t) -
          Complex.cosh ((1 - 2 * z) * t) * Complex.sinh (tau * t) := by
    rw [← Complex.sinh_sub]
    congr 1
    ring
  have hadd :
      Complex.sinh ((tau + 1 - 2 * z) * t) =
        Complex.sinh ((1 - 2 * z) * t) * Complex.cosh (tau * t) +
          Complex.cosh ((1 - 2 * z) * t) * Complex.sinh (tau * t) := by
    rw [← Complex.sinh_add]
    congr 1
    ring
  unfold doubleSineComplexKernel doubleSineShiftKernel
  simp only [one_mul]
  rw [hsub, hadd]
  field_simp [hs']
  ring
theorem doubleSineComplexLogIntegral_add_one (z tau : ℂ) (hz : 0 < z.re)
    (hzUpper : z.re < tau.re) :
    doubleSineComplexLogIntegral (z + 1) tau =
      doubleSineComplexLogIntegral z tau + 2 * doubleSineShiftLogIntegral tau (tau - 2 * z) := by
  have htau : 0 < tau.re := hz.trans hzUpper
  have htau0 : tau ≠ 0 := Complex.ne_zero_of_re_pos htau
  have hzInt : IntegrableOn (doubleSineComplexKernel z tau) (Ioi 0) :=
    doubleSineComplexKernel_integrableOn z tau htau hz (by linarith)
  have hbeta : |(tau - 2 * z).re| < tau.re := by
    simp only [sub_re, mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [abs_lt]
    constructor <;> linarith
  have hshiftInt : IntegrableOn (doubleSineShiftKernel tau (tau - 2 * z)) (Ioi 0) :=
    integrableOn_doubleSineShiftKernel tau (tau - 2 * z) hbeta
  unfold doubleSineComplexLogIntegral doubleSineShiftLogIntegral
  calc
    ∫ t in Ioi (0 : ℝ), doubleSineComplexKernel (z + 1) tau t =
        ∫ t in Ioi (0 : ℝ),
          (doubleSineComplexKernel z tau t +
            2 * doubleSineShiftKernel tau (tau - 2 * z) t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hdiff := doubleSineComplexKernel_add_one_sub z tau t htau0 ht.ne'
        (sinh_mul_ofReal_ne_zero_of_re_pos tau htau ht)
      linear_combination hdiff
    _ = (∫ t in Ioi (0 : ℝ), doubleSineComplexKernel z tau t) +
        ∫ t in Ioi (0 : ℝ), 2 * doubleSineShiftKernel tau (tau - 2 * z) t := by
      exact MeasureTheory.integral_add hzInt (hshiftInt.const_mul 2)
    _ = (∫ t in Ioi (0 : ℝ), doubleSineComplexKernel z tau t) +
        2 * ∫ t in Ioi (0 : ℝ), doubleSineShiftKernel tau (tau - 2 * z) t := by
      rw [MeasureTheory.integral_const_mul]
theorem doubleSineComplexLogIntegral_add_tau (z tau : ℂ) (htau : 0 < tau.re) (hz : 0 < z.re)
    (hzUpper : z.re < 1) :
    doubleSineComplexLogIntegral (z + tau) tau =
      doubleSineComplexLogIntegral z tau + 2 * doubleSineShiftLogIntegral 1 (1 - 2 * z) := by
  have htau0 : tau ≠ 0 := Complex.ne_zero_of_re_pos htau
  have hzInt : IntegrableOn (doubleSineComplexKernel z tau) (Ioi 0) :=
    doubleSineComplexKernel_integrableOn z tau htau hz (by linarith)
  have hbeta : |(1 - 2 * z).re| < (1 : ℂ).re := by
    simp only [sub_re, one_re, mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [abs_lt]
    constructor <;> linarith
  have hshiftInt : IntegrableOn (doubleSineShiftKernel 1 (1 - 2 * z)) (Ioi 0) :=
    integrableOn_doubleSineShiftKernel 1 (1 - 2 * z) hbeta
  unfold doubleSineComplexLogIntegral doubleSineShiftLogIntegral
  calc
    ∫ t in Ioi (0 : ℝ), doubleSineComplexKernel (z + tau) tau t =
        ∫ t in Ioi (0 : ℝ),
          (doubleSineComplexKernel z tau t +
            2 * doubleSineShiftKernel 1 (1 - 2 * z) t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hdiff := doubleSineComplexKernel_add_tau_sub z tau t htau0 ht.ne'
        (sinh_mul_ofReal_ne_zero_of_re_pos tau htau ht)
      linear_combination hdiff
    _ = (∫ t in Ioi (0 : ℝ), doubleSineComplexKernel z tau t) +
        ∫ t in Ioi (0 : ℝ), 2 * doubleSineShiftKernel 1 (1 - 2 * z) t := by
      exact MeasureTheory.integral_add hzInt (hshiftInt.const_mul 2)
    _ = (∫ t in Ioi (0 : ℝ), doubleSineComplexKernel z tau t) +
        2 * ∫ t in Ioi (0 : ℝ), doubleSineShiftKernel 1 (1 - 2 * z) t := by
      rw [MeasureTheory.integral_const_mul]
theorem doubleSineComplexIntegral_add_one (z tau : ℂ) (hz : 0 < z.re)
    (hzUpper : z.re < tau.re) :
    doubleSineComplexIntegral (z + 1) tau =
      doubleSineComplexIntegral z tau / (2 * Complex.sin (π * z / tau)) := by
  unfold doubleSineComplexIntegral
  rw [doubleSineComplexLogIntegral_add_one z tau hz hzUpper,
    show -(doubleSineComplexLogIntegral z tau +
      2 * doubleSineShiftLogIntegral tau (tau - 2 * z)) / 2 =
        -doubleSineComplexLogIntegral z tau / 2 -
          doubleSineShiftLogIntegral tau (tau - 2 * z) by ring,
    Complex.exp_sub, exp_doubleSineShiftLogIntegral_sub_two_mul z tau hz hzUpper]
theorem doubleSineComplexIntegral_add_tau (z tau : ℂ) (htau : 0 < tau.re) (hz : 0 < z.re)
    (hzUpper : z.re < 1) :
    doubleSineComplexIntegral (z + tau) tau =
      doubleSineComplexIntegral z tau / (2 * Complex.sin (π * z)) := by
  unfold doubleSineComplexIntegral
  rw [doubleSineComplexLogIntegral_add_tau z tau htau hz hzUpper,
    show -(doubleSineComplexLogIntegral z tau +
      2 * doubleSineShiftLogIntegral 1 (1 - 2 * z)) / 2 =
        -doubleSineComplexLogIntegral z tau / 2 -
          doubleSineShiftLogIntegral 1 (1 - 2 * z) by ring,
    Complex.exp_sub, exp_doubleSineShiftLogIntegral_one_sub_two_mul z hz hzUpper]
end SIC
end
end

section
noncomputable section
open Complex Real Filter Topology
namespace SIC
set_option maxHeartbeats 5000000 in
private lemma differentiableOn_shintaniDoubleSineGamma (tau : ℂ) (htauRe : 0 < tau.re) :
    DifferentiableOn ℂ (fun z => shintaniDoubleSineGamma z tau)
      {z : ℂ | 0 < z.re ∧ z.re < tau.re + 1} := by
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  apply DifferentiableOn.div
  · exact (differentiable_barnesDoubleGammaInv tau
      (Complex.mem_slitPlane_iff.mpr (Or.inl htauRe))).differentiableOn
  · exact (differentiable_barnesDoubleGammaInv tau
      (Complex.mem_slitPlane_iff.mpr (Or.inl htauRe))).comp (by fun_prop) |>.differentiableOn
  · intro z hz
    apply barnesDoubleGammaInv_ne_zero_of_re_pos
      (1 + tau - z) tau (Complex.mem_slitPlane_iff.mpr (Or.inl htauRe)) htauRe.le
    simp only [sub_re, add_re, one_re]
    linarith [hz.2]
private lemma shintaniDoubleSineGamma_midpoint (tau : ℂ) (htauRe : 0 < tau.re) :
    shintaniDoubleSineGamma ((1 + tau) / 2) tau = 1 := by
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  rw [show 1 + tau - (1 + tau) / 2 = (1 + tau) / 2 by ring, div_self]
  apply barnesDoubleGammaInv_ne_zero_of_re_pos
    ((1 + tau) / 2) tau (Complex.mem_slitPlane_iff.mpr (Or.inl htauRe)) htauRe.le
  norm_num [div_re]
  linarith
private def integralGammaQuotient (tau z : ℂ) : ℂ :=
  doubleSineComplexIntegral z tau / shintaniDoubleSineGamma z tau
private lemma differentiableOn_integralGammaQuotient (tau : ℂ) (htauRe : 0 < tau.re) :
    DifferentiableOn ℂ (integralGammaQuotient tau) {z : ℂ | 0 < z.re ∧ z.re < tau.re + 1} := by
  apply (differentiableOn_doubleSineComplexIntegral tau htauRe).div
    (differentiableOn_shintaniDoubleSineGamma tau htauRe)
  intro z hz
  exact shintaniDoubleSineGamma_ne_zero_of_re_pos z tau htauRe hz.1 hz.2
private lemma integralGammaQuotient_add_one (tau z : ℂ) (hz : 0 < z.re)
    (hzUpper : z.re < tau.re) :
    integralGammaQuotient tau (z + 1) = integralGammaQuotient tau z := by
  have hsine : 2 * Complex.sin (π * z / tau) ≠ 0 := by
    intro hsine
    apply doubleSineComplexIntegral_ne_zero (z + 1) tau
    rw [doubleSineComplexIntegral_add_one z tau hz hzUpper, hsine, div_zero]
  unfold integralGammaQuotient
  rw [doubleSineComplexIntegral_add_one z tau hz hzUpper,
    shintaniDoubleSineGamma_add_one_of_source_chamber z tau hz hzUpper]
  exact div_div_div_cancel_right₀ hsine _ _
private lemma integralGammaQuotient_add_tau (tau z : ℂ) (htauRe : 0 < tau.re)
    (hz : 0 < z.re) (hzUpper : z.re < 1) :
    integralGammaQuotient tau (z + tau) = integralGammaQuotient tau z := by
  have hsine : 2 * Complex.sin (π * z) ≠ 0 := by
    intro hsine
    apply doubleSineComplexIntegral_ne_zero (z + tau) tau
    rw [doubleSineComplexIntegral_add_tau z tau htauRe hz hzUpper, hsine, div_zero]
  unfold integralGammaQuotient
  rw [doubleSineComplexIntegral_add_tau z tau htauRe hz hzUpper,
    shintaniDoubleSineGamma_add_tau_of_source_chamber z tau htauRe hz hzUpper]
  exact div_div_div_cancel_right₀ hsine _ _
private lemma integralGammaQuotient_doubly_periodic_extension (tau : ℂ) (htauRe : 0 < tau.re) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ Function.Periodic g 1 ∧ Function.Periodic g tau ∧
      ∀ z : ℂ, 0 < z.re → z.re < tau.re + 1 → g z = integralGammaQuotient tau z := by
  obtain ⟨g, hg, hgOne, hgEq⟩ := exists_differentiable_periodic_one_extension
    (L := tau.re + 1) (by linarith)
    (differentiableOn_integralGammaQuotient tau htauRe) (by
      intro w hw hwUpper
      exact integralGammaQuotient_add_one tau w hw (by linarith))
  have hgTau : Function.Periodic g tau := by
    refine periodic_of_differentiable_of_eqOn hg tau (U := {w : ℂ | 0 < w.re ∧ w.re < 1})
      (show IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} from by
        have h1 : IsOpen {w : ℂ | (0 : Real) < w.re} := isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : Real)) Complex.continuous_re
        have h2 : IsOpen {w : ℂ | w.re < (1 : Real)} := isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ => (1 : Real))
        simpa only [Set.setOf_and] using h1.inter h2)
      ⟨1 / 2, by constructor <;> norm_num [div_re]⟩ ?_
    intro w hw
    rw [hgEq (w + tau) (by simpa only [add_re] using add_pos hw.1 htauRe)
      (by simp only [add_re]; linarith [hw.2]),
      integralGammaQuotient_add_tau tau w htauRe hw.1 hw.2,
      ← hgEq w hw.1 (by linarith [hw.2])]
  exact ⟨g, hg, hgOne, hgTau, hgEq⟩
private lemma integralGammaQuotient_eq_one (tau : ℂ) (htau : tau.im ≠ 0)
    (htauRe : 0 < tau.re) (z : ℂ) (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    integralGammaQuotient tau z = 1 := by
  obtain ⟨g, hg, hgOne, hgTau, hgEq⟩ :=
    integralGammaQuotient_doubly_periodic_extension tau htauRe
  have hmidLower : 0 < ((1 + tau) / 2).re := by
    norm_num [div_re]
    linarith
  have hmidUpper : ((1 + tau) / 2).re < tau.re + 1 := by
    norm_num [div_re]
    linarith
  calc
    integralGammaQuotient tau z = g z := (hgEq z hz hzUpper).symm
    _ = g ((1 + tau) / 2) :=
      apply_eq_apply_of_differentiable_of_periodic tau htau
        hg hgOne hgTau z ((1 + tau) / 2)
    _ = integralGammaQuotient tau ((1 + tau) / 2) :=
      hgEq ((1 + tau) / 2) hmidLower hmidUpper
    _ = 1 := by
      unfold integralGammaQuotient
      rw [doubleSineComplexIntegral_midpoint tau,
        shintaniDoubleSineGamma_midpoint tau htauRe, div_one]
private lemma doubleSineGamma_eq_integral_of_im_ne_zero
    (z tau : ℂ) (htau : tau.im ≠ 0) (htauRe : 0 < tau.re)
    (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    shintaniDoubleSineGamma z tau = doubleSineComplexIntegral z tau := by
  have hquotient := integralGammaQuotient_eq_one tau htau htauRe z hz hzUpper
  have hgamma :=
    shintaniDoubleSineGamma_ne_zero_of_re_pos z tau htauRe hz hzUpper
  unfold integralGammaQuotient at hquotient
  exact ((div_eq_one_iff_eq hgamma).mp hquotient).symm
theorem shintaniDoubleSineGamma_eq_integral_ofReal (z : ℂ) (tau : ℝ)
    (htau : 0 < tau) (hz : 0 < z.re) (hzUpper : z.re < tau + 1) :
    shintaniDoubleSineGamma z tau = doubleSineComplexIntegral z tau := by
  have htauSlit : (tau : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr htau
  have hden : barnesDoubleGammaInv (1 + (tau : ℂ) - z) 1 tau ≠ 0 := by
    apply barnesDoubleGammaInv_ne_zero_of_re_pos _ _ htauSlit htau.le
    simp only [sub_re, add_re, one_re, ofReal_re]
    linarith
  have hpath : Tendsto (fun y : ℝ => (z, (tau : ℂ) + (y : ℂ) * I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (z, (tau : ℂ))) := by
    have hcont : Continuous (fun y : ℝ => (z, (tau : ℂ) + (y : ℂ) * I)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq
    ((continuousAt_shintaniDoubleSineGamma htauSlit hden).tendsto.comp hpath)
    ((continuousAt_doubleSineComplexIntegral htau hz hzUpper).tendsto.comp hpath)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact doubleSineGamma_eq_integral_of_im_ne_zero z
    ((tau : ℂ) + (y : ℂ) * I) (by simpa using hy.ne')
    (by simpa using htau) hz (by simpa using hzUpper)
theorem shintaniDoubleSineGamma_eq_integral_of_re_pos (z τ : ℂ)
    (hτ : 0 < τ.re) (hz : 0 < z.re) (hzτ : z.re < τ.re + 1) :
    shintaniDoubleSineGamma z τ = doubleSineComplexIntegral z τ := by
  by_cases hIm : τ.im = 0
  · have hτeq : (τ.re : ℂ) = τ := by
      apply Complex.ext <;> simp [hIm]
    rw [← hτeq]
    exact shintaniDoubleSineGamma_eq_integral_ofReal z τ.re
      hτ hz hzτ
  · exact doubleSineGamma_eq_integral_of_im_ne_zero z τ hIm
      hτ hz hzτ
theorem shintaniDoubleSineGamma_eq_integral (z tau : ℂ) (_htau : 0 < tau.im)
    (htauRe : 0 < tau.re) (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    shintaniDoubleSineGamma z tau = doubleSineComplexIntegral z tau := by
  exact shintaniDoubleSineGamma_eq_integral_of_re_pos z tau htauRe hz hzUpper
theorem shintaniDoubleSineGamma_eq_doubleSine' (z tau : ℝ)
    (htau : 0 < tau) (hz : 0 < z) (hzUpper : z < tau + 1) :
    shintaniDoubleSineGamma z tau = (doubleSine' z tau : ℂ) := by
  rw [shintaniDoubleSineGamma_eq_integral_ofReal z tau htau hz hzUpper,
    doubleSineComplexIntegral_ofReal]
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
theorem faddeevS_eq_inv_sigmaSBase (z τ : ℝ) (hτ : 0 < τ)
    (hz : -1 < z) (hzu : z < τ) :
    faddeevS z τ = (sigmaSBase z τ)⁻¹ := by
  have hS := shintaniDoubleSineGamma_eq_doubleSine' (z + 1) τ hτ
    (by linarith) (by linarith)
  have harg : ((z + 1 : ℝ) : ℂ) = (z : ℂ) + 1 := by push_cast; ring
  rw [harg] at hS
  have hX : faddeevSExpArg z τ = sfExpArg z τ := rfl
  rw [faddeevS, hS, hX, sigmaSBase_eq_exp_div, inv_div, Complex.exp_neg]
  ring
lemma SigmaSLatticeFree.faddeevS_den_ne_zero {z τ : ℝ}
    (hz : SigmaSLatticeFree τ z) (hτ : 0 < τ) :
    barnesDoubleGammaInv ((τ : ℂ) - z) 1 τ ≠ 0 := by
  exact faddeevS_denominator_ne_zero_of_not_mem_lattice (z : ℂ) (τ : ℂ)
    (Complex.ofReal_mem_slitPlane.mpr hτ)
    ((sigmaSLatticeFree_iff_not_isPeriodLatticePoint τ z).mp hz)
private lemma faddeevS_mul_sigmaSHonest_add_one (w τ : ℝ) (hτ : 0 < τ)
    (hw : SigmaSLatticeFree τ w) :
    faddeevS ((w + 1 : ℝ) : ℂ) τ * sigmaSHonest (w + 1) τ =
      faddeevS w τ * sigmaSHonest w τ := by
  have hslit : (τ : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hτ
  have hw1 : SigmaSLatticeFree τ (w + 1) := by
    simpa using hw.add 0 1
  have hden1 := hw1.faddeevS_den_ne_zero hτ
  have hden1' : barnesDoubleGammaInv ((τ : ℂ) - w - 1) 1 τ ≠ 0 := by
    have harg : (τ : ℂ) - w - 1 = (τ : ℂ) - ((w + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact hden1
  have hF : faddeevS ((w + 1 : ℝ) : ℂ) τ *
      (1 - Complex.exp (2 * π * I * (((w + 1 : ℝ) : ℂ) / τ))) = faddeevS w τ := by
    have h := faddeevS_add_one w τ hslit hden1'
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using h
  have hσ : sigmaSHonest (w + 1) τ = sigmaSHonest w τ *
      (1 - Complex.exp (2 * π * I * (((w + 1 : ℝ) : ℂ) / τ))) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      (sigmaSHonest_add_one w τ hτ hw)
  rw [hσ]
  calc
    faddeevS ((w + 1 : ℝ) : ℂ) τ *
        (sigmaSHonest w τ * (1 - Complex.exp (2 * π * I * (((w + 1 : ℝ) : ℂ) / τ)))) =
        (faddeevS ((w + 1 : ℝ) : ℂ) τ *
          (1 - Complex.exp (2 * π * I * (((w + 1 : ℝ) : ℂ) / τ)))) *
          sigmaSHonest w τ := by ring
    _ = _ := by rw [hF]
private lemma faddeevS_mul_sigmaSHonest_add_int (w τ : ℝ) (hτ : 0 < τ)
    (hw : SigmaSLatticeFree τ w) (n : ℤ) :
    faddeevS ((w + (n : ℝ) : ℝ) : ℂ) τ * sigmaSHonest (w + (n : ℝ)) τ =
      faddeevS w τ * sigmaSHonest w τ := by
  exact SigmaSLatticeFree.add_intCast_of_add_one_iff
    (P := fun u => faddeevS (u : ℂ) τ * sigmaSHonest u τ =
      faddeevS w τ * sigmaSHonest w τ)
    (by
      intro u hu
      rw [faddeevS_mul_sigmaSHonest_add_one u τ hτ hu]) hw (by rfl) n
private lemma faddeevS_mul_sigmaSHonest_base (w τ : ℝ) (hτ : 0 < τ)
    (hw : -1 < w) (hwu : w < τ) :
    faddeevS w τ * sigmaSHonest w τ = 1 := by
  have hσ : sigmaSHonest w τ = sigmaSBase w τ := by
    simpa only [sub_zero, Int.cast_zero, sigmaS_zero_zero] using
      sigmaSHonest_eq_sigmaS_of_mem w τ hτ 0 (by simpa using hw) (by simpa using hwu)
  have hbase : sigmaSBase w τ ≠ 0 := by
    rw [sigmaSBase_eq_exp_div]
    exact div_ne_zero (Complex.exp_ne_zero _)
      (by exact_mod_cast doubleSine_ne_zero (w + 1) τ 1)
  rw [faddeevS_eq_inv_sigmaSBase w τ hτ hw hwu, hσ]
  exact inv_mul_cancel₀ hbase
theorem faddeevS_eq_inv_sigmaSHonest (z τ : ℝ) (hτ : 0 < τ)
    (hz : SigmaSLatticeFree τ z) :
    faddeevS z τ = (sigmaSHonest z τ)⁻¹ := by
  let w : ℝ := z - sfShift z
  have hw : SigmaSLatticeFree τ w := by
    simpa [w, sub_eq_add_neg] using hz.add 0 (-sfShift z)
  have hwu : -1 < w := neg_one_lt_sub_sfShift z
  have hwτ : w < τ := sub_sfShift_lt z τ hτ
  have hshift := faddeevS_mul_sigmaSHonest_add_int w τ hτ hw (sfShift z)
  have harg : w + (sfShift z : ℝ) = z := by dsimp [w]; ring
  rw [harg] at hshift
  have hprod : faddeevS z τ * sigmaSHonest z τ = 1 :=
    hshift.trans (faddeevS_mul_sigmaSHonest_base w τ hτ hwu hwτ)
  exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hprod)).mp hprod
end SIC
end
end

section
noncomputable section
open Complex Filter Topology Set
namespace SIC
def removableQuotient (N D : ℂ → ℂ) (Z : Set ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Z then deriv N z / deriv D z else N z / D z
lemma removableQuotient_of_not_mem (N D : ℂ → ℂ) {Z : Set ℂ} {z : ℂ} (hz : z ∉ Z) :
    removableQuotient N D Z z = N z / D z := by
  simp [removableQuotient, hz]
lemma removableQuotient_of_mem (N D : ℂ → ℂ) {Z : Set ℂ} {z : ℂ} (hz : z ∈ Z) :
    removableQuotient N D Z z = deriv N z / deriv D z := by
  simp [removableQuotient, hz]
theorem differentiable_removableQuotient {N D : ℂ → ℂ} {Z : Set ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (hD₀ : ∀ z, z ∉ Z → D z ≠ 0)
    (hNZ : ∀ p ∈ Z, N p = 0) (hDZ : ∀ p ∈ Z, D p = 0) (hD' : ∀ p ∈ Z, deriv D p ≠ 0) :
    Differentiable ℂ (removableQuotient N D Z) := by
  intro z
  apply AnalyticAt.differentiableAt
  by_cases hz : z ∈ Z
  · have hZ := ((hD z).hasDerivAt.eventually_ne (hD' z hz) (c := 0)).mono
      fun w hw hwZ => hw (hDZ w hwZ)
    have haN : AnalyticAt ℂ (dslope N z) z :=
      ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
        hN.differentiableOn).analyticAt Filter.univ_mem
    have haD : AnalyticAt ℂ (dslope D z) z :=
      ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
        hD.differentiableOn).analyticAt Filter.univ_mem
    have hg : AnalyticAt ℂ (fun w => dslope N z w / dslope D z w) z :=
      haN.div haD (by simpa only [dslope_same] using hD' z hz)
    apply hg.congr
    filter_upwards [eventually_nhdsWithin_iff.1 hZ] with w hw
    by_cases hwz : w = z
    · subst w
      simp only [removableQuotient_of_mem N D hz, dslope_same]
    · have hwZ : w ∉ Z := hw hwz
      rw [removableQuotient_of_not_mem N D hwZ]
      simp only [dslope_of_ne _ hwz, slope_def_field, hNZ z hz, hDZ z hz, sub_zero]
      exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hwz) (N w) (D w)
  · have hZn := ((hD z).continuousAt.eventually_ne (hD₀ z hz)).mono
      fun w hw hwZ => hw (hDZ w hwZ)
    have heq : removableQuotient N D Z =ᶠ[nhds z] fun w => N w / D w :=
      hZn.mono fun w hw => removableQuotient_of_not_mem N D hw
    apply ((hN.analyticAt z).div (hD.analyticAt z) (hD₀ z hz)).congr heq.symm
lemma mul_removableQuotient {N D : ℂ → ℂ} {Z : Set ℂ}
    (hD₀ : ∀ z, z ∉ Z → D z ≠ 0) (hNZ : ∀ p ∈ Z, N p = 0) (hDZ : ∀ p ∈ Z, D p = 0) (z : ℂ) :
    D z * removableQuotient N D Z z = N z := by
  by_cases hz : z ∈ Z
  · rw [hDZ z hz, hNZ z hz]
    simp
  · rw [removableQuotient_of_not_mem N D hz]
    exact mul_div_cancel₀ (N z) (hD₀ z hz)
end SIC
end
end

section
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
noncomputable def qPochhammer (z τ : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - Complex.exp (2 * π * I * (z + j * τ)))
lemma qPochhammer_add_intCast (z τ : ℂ) (k : ℤ) :
    qPochhammer (z + k) τ = qPochhammer z τ := by
  unfold qPochhammer
  refine tprod_congr fun j => ?_
  congr 1
  exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by ring)
lemma qPochhammer_intCast_sub_natCast_mul_eq_zero (k : ℤ) (j : ℕ) (τ : ℂ) :
    qPochhammer ((k : ℂ) - (j : ℂ) * τ) τ = 0 := by
  unfold qPochhammer
  apply tprod_of_exists_eq_zero
  refine ⟨j, ?_⟩
  rw [show (2 : ℂ) * π * I * ((k : ℂ) - (j : ℂ) * τ + (j : ℂ) * τ) =
      (k : ℂ) * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, sub_self]
lemma qPochhammer_zero (τ : ℂ) : qPochhammer 0 τ = 0 := by
  simpa using qPochhammer_intCast_sub_natCast_mul_eq_zero 0 0 τ
lemma qPochhammer_exp_add_nat_mul (z τ : ℂ) (j : ℕ) :
    Complex.exp (2 * π * I * (z + j * τ)) =
      Complex.exp (2 * π * I * z) * Complex.exp (2 * π * I * τ) ^ j := by
  rw [show (2 : ℂ) * π * I * (z + j * τ) =
      2 * π * I * z + j * (2 * π * I * τ) by ring,
    Complex.exp_add, Complex.exp_nat_mul]
lemma qPochhammer_exp_period_norm_lt_one (τ : ℂ) (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * π * I * τ)‖ < 1 := by
  have hre : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.norm_exp, hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
lemma qPochhammer_tau_add_intCast (z τ : ℂ) (k : ℤ) :
    qPochhammer z (τ + k) = qPochhammer z τ := by
  unfold qPochhammer
  refine tprod_congr fun j => ?_
  congr 1
  exact exp_two_pi_I_eq_of_sub_intCast _ _ ((j : ℤ) * k) (by push_cast; ring)
lemma qPochhammer_summable_norm (z τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun j : ℕ => ‖Complex.exp (2 * π * I * (z + j * τ))‖) := by
  have hgeom : Summable (fun j : ℕ =>
      ‖Complex.exp (2 * π * I * z)‖ * ‖Complex.exp (2 * π * I * τ)‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _)
      (qPochhammer_exp_period_norm_lt_one τ hτ)).mul_left _
  apply hgeom.congr
  intro j
  rw [qPochhammer_exp_add_nat_mul, norm_mul, norm_pow]
lemma qPochhammer_multipliable (z τ : ℂ) (hτ : 0 < τ.im) :
    Multipliable (fun j : ℕ => 1 - Complex.exp (2 * π * I * (z + j * τ))) := by
  have hs := (qPochhammer_summable_norm z τ hτ).of_norm.neg
  simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
lemma qPochhammer_hasProdLocallyUniformly (τ : ℂ) (hτ : 0 < τ.im) :
    HasProdLocallyUniformly
      (fun j : ℕ => fun z : ℂ => 1 - Complex.exp (2 * π * I * (z + j * τ)))
      (fun z => qPochhammer z τ) := by
  apply hasProdLocallyUniformly_of_forall_compact
  intro K hK
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · subst K
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    exact tendstoUniformlyOn_empty
  · have hq := qPochhammer_exp_period_norm_lt_one τ hτ
    have hbound : BddAbove
        ((fun z : ℂ => ‖Complex.exp (2 * π * I * z)‖) '' K) :=
      hK.bddAbove_image (by fun_prop)
    obtain ⟨C, hC⟩ := bddAbove_def.mp hbound
    obtain ⟨z₀, hz₀⟩ := hKne
    have hC0 : 0 ≤ C :=
      (norm_nonneg (Complex.exp (2 * π * I * z₀))).trans
        (hC _ (show ‖Complex.exp (2 * π * I * z₀)‖ ∈
          (fun z : ℂ => ‖Complex.exp (2 * π * I * z)‖) '' K from ⟨z₀, hz₀, rfl⟩))
    let u : ℕ → ℝ := fun j => C * ‖Complex.exp (2 * π * I * τ)‖ ^ j
    have hu : Summable u :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left C
    have hmajor : ∀ j : ℕ, ∀ z ∈ K,
        ‖-Complex.exp (2 * π * I * (z + j * τ))‖ ≤ u j := by
      intro j z hz
      rw [norm_neg, qPochhammer_exp_add_nat_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (hC _ (show ‖Complex.exp (2 * π * I * z)‖ ∈
          (fun w : ℂ => ‖Complex.exp (2 * π * I * w)‖) '' K from ⟨z, hz, rfl⟩))
        (pow_nonneg (norm_nonneg _) _)
    simpa only [qPochhammer, sub_eq_add_neg] using
      hu.hasProdUniformlyOn_nat_one_add hK
      (Filter.Eventually.of_forall hmajor) (fun _ => by fun_prop)
lemma qPochhammer_differentiable (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z => qPochhammer z τ) := by
  rw [← differentiableOn_univ]
  apply (qPochhammer_hasProdLocallyUniformly τ hτ).tendstoLocallyUniformly_finsetRange
    |>.tendstoLocallyUniformlyOn.differentiableOn
  · exact Filter.Eventually.of_forall fun _ => by
      apply Differentiable.differentiableOn
      fun_prop
  · exact isOpen_univ
lemma qPochhammer_continuous (τ : ℂ) (hτ : 0 < τ.im) :
    Continuous (fun z => qPochhammer z τ) :=
  (qPochhammer_differentiable τ hτ).continuous
lemma qPochhammer_ne_zero_iff (z τ : ℂ) (hτ : 0 < τ.im) :
    qPochhammer z τ ≠ 0 ↔
      ∀ j : ℕ, 1 - Complex.exp (2 * π * I * (z + j * τ)) ≠ 0 := by
  constructor
  · intro hproduct j hfactor
    apply hproduct
    unfold qPochhammer
    exact tprod_of_exists_eq_zero ⟨j, hfactor⟩
  · intro hfactors
    unfold qPochhammer
    simpa only [sub_eq_add_neg] using
      tprod_one_add_ne_zero_of_summable
        (f := fun j : ℕ => -Complex.exp (2 * π * I * (z + j * τ)))
        (fun j => by simpa only [sub_eq_add_neg] using hfactors j)
        (by simpa only [norm_neg] using qPochhammer_summable_norm z τ hτ)
lemma qPochhammer_eq_zero_iff (z τ : ℂ) (hτ : 0 < τ.im) :
    qPochhammer z τ = 0 ↔
      ∃ j : ℕ, ∃ k : ℤ, z = k - j * τ := by
  constructor
  · intro hzero
    have hfactor : ¬ ∀ j : ℕ,
        1 - Complex.exp (2 * π * I * (z + j * τ)) ≠ 0 := by
      intro h
      exact (qPochhammer_ne_zero_iff z τ hτ).mpr h hzero
    push Not at hfactor
    obtain ⟨j, hj⟩ := hfactor
    rw [sub_eq_zero] at hj
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hj.symm
    have harg : z + (j : ℂ) * τ = (k : ℂ) := by
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      calc
        (z + (j : ℂ) * τ) * (2 * π * I) = 2 * π * I * (z + j * τ) := by ring
        _ = (k : ℂ) * (2 * π * I) := hk
    exact ⟨j, k, by linear_combination harg⟩
  · rintro ⟨j, k, rfl⟩
    exact qPochhammer_intCast_sub_natCast_mul_eq_zero k j τ
theorem isPeriodLatticePoint_of_qPochhammer_add_zero (τ : ℂ) (hτ : 0 < τ.im)
    (n : ℤ) {z : ℂ} (hz : qPochhammer (z + n * τ) τ = 0) :
    IsPeriodLatticePoint τ z := by
  obtain ⟨j, k, hrow⟩ := (qPochhammer_eq_zero_iff _ τ hτ).mp hz
  refine ⟨k, -(n + j), ?_⟩
  push_cast
  linear_combination hrow
theorem qPochhammer_ne_zero_of_not_isPeriodLatticePoint {z τ : ℂ} (hτ : 0 < τ.im)
    (h : ¬ IsPeriodLatticePoint τ z) : qPochhammer z τ ≠ 0 := by
  intro hzero
  exact h (isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ 0
    (by simpa using hzero))
theorem qPochhammer_intCast_mul_add_ofReal_ne_zero (τ : ℂ) (hτ : 0 < τ.im) (p : ℤ) (y : ℝ)
    (hy : ∀ n : ℤ, y ≠ n) : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0 := by
  intro hzero
  apply not_isPeriodLatticePoint_ofReal τ hτ.ne' y hy
  exact isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ p
    (by simpa only [add_comm] using hzero)
theorem eventually_qPochhammer_ne_zero (τ z : ℂ) (hτ : 0 < τ.im) :
    ∀ᶠ w in 𝓝[≠] z, qPochhammer w τ ≠ 0 :=
  (eventually_not_isPeriodLatticePoint τ hτ.ne' z).mono
    fun _ hw => qPochhammer_ne_zero_of_not_isPeriodLatticePoint hτ hw
theorem finite_qPochhammer_add_int_mul_zeros_inter_compact (τ y : ℂ)
    (hτ : 0 < τ.im) (n : ℤ) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z | qPochhammer (z + y + n * τ) τ = 0}).Finite := by
  let S := K ∩ {z | qPochhammer (z + y + n * τ) τ = 0}
  have hKy : IsCompact ((fun z : ℂ => z + y) '' K) := hK.image (continuous_add_const y)
  have hfinite : (((fun z : ℂ => z + y) '' K) ∩
      {z | IsPeriodLatticePoint τ z}).Finite := finite_periodLattice_inter_compact τ hτ.ne' hKy
  have hsubset : (fun z : ℂ => z + y) '' S ⊆
      ((fun z : ℂ => z + y) '' K) ∩ {z | IsPeriodLatticePoint τ z} := by
    rintro _ ⟨z, ⟨hzK, hz⟩, rfl⟩
    refine ⟨⟨z, hzK, rfl⟩, ?_⟩
    exact isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ n
      (by simpa [add_assoc] using hz)
  exact Set.Finite.of_finite_image (hfinite.subset hsubset)
    (fun _ _ _ _ h => add_right_cancel h)
theorem eventually_qPochhammer_div_add_ne_zero (a b σ z : ℂ) (ha : a ≠ 0)
    (hσ : 0 < σ.im) :
    ∀ᶠ w in 𝓝[≠] z, qPochhammer (w / a + b) σ ≠ 0 := by
  have ht : Tendsto (fun w : ℂ => w / a + b) (𝓝[≠] z) (𝓝[≠] (z / a + b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (((continuous_id.div_const a).add_const b).tendsto z).mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      exact hw ((div_left_inj' ha).mp (add_right_cancel h))
  exact ht.eventually (eventually_qPochhammer_ne_zero σ (z / a + b) hσ)
theorem eventually_qPochhammer_add_int_mul_ne_zero (τ y : ℂ)
    (hτ : 0 < τ.im) (n : ℤ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, qPochhammer (w + y + n * τ) τ ≠ 0 := by
  simpa only [div_one, add_assoc] using
    (eventually_qPochhammer_div_add_ne_zero 1 (y + n * τ) τ z (by simp) hτ)
lemma im_nonpos_of_qPochhammer_eq_zero {z τ : ℂ} (hτ : 0 < τ.im) (hz : qPochhammer z τ = 0) :
    z.im ≤ 0 := by
  obtain ⟨j, k, rfl⟩ := (qPochhammer_eq_zero_iff z τ hτ).mp hz
  simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hτ.le)
lemma neg_one_div_im_pos (τ : ℂ) (hτ : 0 < τ.im) : 0 < (-1 / τ : ℂ).im := by
  have hτne : τ ≠ 0 := fun h => by simp [h] at hτ
  have hnormSq : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτne
  rw [show (-1 / τ : ℂ) = -(τ⁻¹) by ring, Complex.neg_im, Complex.inv_im,
    neg_div, neg_neg]
  exact div_pos hτ hnormSq
lemma qPochhammerFin_natCast_mul_qPochhammer_add (k : ℕ) (z τ : ℂ)
    (hτ : 0 < τ.im) :
    qPochhammerFin (k : ℤ) z τ * qPochhammer (z + k * τ) τ = qPochhammer z τ := by
  set f : ℕ → ℂ := fun j => 1 - Complex.exp (2 * π * I * (z + j * τ)) with hf
  have hshift : (fun j : ℕ => f (j + k)) =
      fun j : ℕ => 1 - Complex.exp (2 * π * I * (z + k * τ + j * τ)) := by
    funext j
    simp only [hf]
    congr 2
    push_cast
    ring
  have hmul_shift : Multipliable (fun j : ℕ => f (j + k)) := by
    rw [hshift]
    exact qPochhammer_multipliable (z + k * τ) τ hτ
  have hsplit := hmul_shift.prod_mul_tprod_nat_mul'
  rw [show (∏' i, f (i + k)) = qPochhammer (z + k * τ) τ from by rw [hshift]; rfl,
      show (∏' i, f i) = qPochhammer z τ from rfl] at hsplit
  rw [← hsplit, qPochhammerFin_natCast]
theorem qPochhammer_add_natCast_mul_ne_zero (N : ℕ) (z τ : ℂ)
    (hτ : 0 < τ.im) (hz : qPochhammer z τ ≠ 0) :
    qPochhammer (z + (N : ℂ) * τ) τ ≠ 0 := by
  intro hzero
  apply hz
  rw [← qPochhammerFin_natCast_mul_qPochhammer_add N z τ hτ, hzero, mul_zero]
theorem qPochhammer_add_intCast_mul_ne_zero (N : ℤ) (z τ : ℂ)
    (hN : 0 ≤ N) (hτ : 0 < τ.im) (hz : qPochhammer z τ ≠ 0) :
    qPochhammer (z + (N : ℂ) * τ) τ ≠ 0 := by
  have hcast : (N.toNat : ℂ) = (N : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hN
  simpa only [hcast] using qPochhammer_add_natCast_mul_ne_zero N.toNat z τ hτ hz
theorem qPochhammer_add_intCast_mul_add_intCast (z τ : ℂ) (hτ : 0 < τ.im) (m n : ℤ)
    (hm : qPochhammerFin m z τ ≠ 0) :
    qPochhammer (z + m * τ + n) τ =
      (qPochhammerFin m z τ)⁻¹ * qPochhammer z τ := by
  rw [show z + (m : ℂ) * τ + (n : ℂ) = (z + (m : ℂ) * τ) + (n : ℂ) from by ring,
    qPochhammer_add_intCast]
  rcases Int.lt_or_le m 0 with hm0 | hm0
  case inr =>
    have hk : (m.toNat : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    have hcore := qPochhammerFin_natCast_mul_qPochhammer_add m.toNat z τ hτ
    rw [show ((m.toNat : ℤ)) = m from Int.toNat_of_nonneg hm0, hk] at hcore
    rw [← hcore, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  · set k := (-m).toNat with hkdef
    have hbase : z + (m : ℂ) * τ + (k : ℂ) * τ = z := by
      have hmk : m + (k : ℤ) = 0 := by rw [hkdef]; omega
      have hmk' : (m : ℂ) + (k : ℂ) = 0 := by exact_mod_cast hmk
      linear_combination τ * hmk'
    have hcore := qPochhammerFin_natCast_mul_qPochhammer_add k (z + (m : ℂ) * τ) τ hτ
    rw [hbase] at hcore
    have hHeq : qPochhammerFin (k : ℤ) (z + (m : ℂ) * τ) τ = (qPochhammerFin m z τ)⁻¹ := by
      rw [qPochhammerFin_natCast]
      unfold qPochhammerFin
      rw [ite_eq_right hm0.ne, ite_eq_right (by omega : ¬ (0 : ℤ) < m), ← hkdef, inv_inv]
      apply Finset.prod_congr rfl
      intro j _
      congr 2
      push_cast
      ring
    rw [← hcore, hHeq]
end SIC
end
end

section
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
lemma qPochhammer_tau_ne_zero (τ : ℂ) (hτ : 0 < τ.im) :
    qPochhammer τ τ ≠ 0 := by
  rw [ne_eq, qPochhammer_eq_zero_iff τ τ hτ, not_exists]
  intro n
  rw [not_exists]
  intro k h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, zero_sub] at him
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
lemma qPochhammer_hasDerivAt_zero (τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun z => qPochhammer z τ) (-2 * π * I * qPochhammer τ τ) 0 := by
  have htail : DifferentiableAt ℂ (fun z : ℂ => qPochhammer (z + τ) τ) 0 :=
    (qPochhammer_differentiable τ hτ).differentiableAt.comp 0 (by fun_prop)
  have hfactor : HasDerivAt (fun z : ℂ => 1 - Complex.exp (2 * π * I * z))
      (-2 * π * I) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => 2 * π * I * z) (2 * π * I) 0 := by
      exact hasDerivAt_const_mul (2 * π * I)
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (2 * π * I * z))
        (2 * π * I) 0 := by
      simpa only [mul_zero, Complex.exp_zero, one_mul] using hlin.cexp
    exact ((hasDerivAt_const (x := (0 : ℂ)) (c := (1 : ℂ))).sub hexp).congr_deriv
      (by ring)
  have hproduct := htail.hasDerivAt.mul hfactor
  refine (hproduct.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · simp
    ring
  have hsplit := qPochhammerFin_natCast_mul_qPochhammer_add 1 z τ hτ
  simpa [qPochhammerFin_one, mul_comm] using hsplit.symm
lemma qPochhammerFin_neg_nat_mul_ne_zero (τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) :
    qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ ≠ 0 := by
  rw [qPochhammerFin_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  apply one_sub_exp_two_pi_I_ne_zero_of_im_ne_zero
  have hjn : (j : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hj
  have him : (-(n : ℂ) * τ + (j : ℂ) * τ).im = ((j : ℝ) - n) * τ.im := by
    simp [Complex.add_im, Complex.mul_im]
    ring
  rw [him]
  exact ne_of_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hjn) hτ)
private lemma qPochhammer_hasDerivAt_neg_nat_mul (τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) :
    HasDerivAt (fun z => qPochhammer z τ)
      (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ * qPochhammer τ τ)
      (-(n : ℂ) * τ) := by
  have hprefix : DifferentiableAt ℂ (fun z : ℂ => qPochhammerFin (n : ℤ) z τ)
      (-(n : ℂ) * τ) := by
    rw [funext fun z => qPochhammerFin_natCast n z τ]
    fun_prop
  have htail : HasDerivAt (fun z : ℂ => qPochhammer (z + (n : ℂ) * τ) τ)
      (-2 * π * I * qPochhammer τ τ) (-(n : ℂ) * τ) := by
    have hbase : -(n : ℂ) * τ + (n : ℂ) * τ = 0 := by ring
    have hzeroDeriv : HasDerivAt (fun z => qPochhammer z τ)
        (-2 * π * I * qPochhammer τ τ) (-(n : ℂ) * τ + (n : ℂ) * τ) := by
      simpa only [hbase] using qPochhammer_hasDerivAt_zero τ hτ
    exact hzeroDeriv.comp_add_const (-(n : ℂ) * τ) ((n : ℂ) * τ)
  have hproduct := hprefix.hasDerivAt.mul htail
  have hzero : qPochhammer (-(n : ℂ) * τ + (n : ℂ) * τ) τ = 0 := by
    simpa using qPochhammer_zero τ
  refine (hproduct.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · rw [hzero]
    ring
  exact (qPochhammerFin_natCast_mul_qPochhammer_add n z τ hτ).symm
theorem qPochhammer_hasDerivAt_lattice (τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) (k : ℤ) :
    HasDerivAt (fun z => qPochhammer z τ)
      (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ * qPochhammer τ τ)
      ((k : ℂ) - n * τ) := by
  have hpoint : ((k : ℂ) - n * τ) + (-(k : ℤ) : ℂ) = -(n : ℂ) * τ := by
    ring
  have hbase : HasDerivAt (fun z => qPochhammer z τ)
      (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ * qPochhammer τ τ)
      (((k : ℂ) - n * τ) + (-(k : ℤ) : ℂ)) := by
    simpa only [hpoint] using qPochhammer_hasDerivAt_neg_nat_mul τ hτ n
  have hshift := hbase.comp_add_const ((k : ℂ) - n * τ) (-(k : ℤ) : ℂ)
  have hperiod : (fun z => qPochhammer (z + (-(k : ℤ) : ℂ)) τ) =
      (fun z => qPochhammer z τ) :=
    funext fun z => by simpa only [Int.cast_neg] using qPochhammer_add_intCast z τ (-k)
  simpa only [hperiod] using hshift
theorem qPochhammer_deriv_lattice_ne_zero (τ : ℂ) (hτ : 0 < τ.im) (n : ℕ) (k : ℤ) :
    deriv (fun z => qPochhammer z τ) ((k : ℂ) - n * τ) ≠ 0 := by
  rw [(qPochhammer_hasDerivAt_lattice τ hτ n k).deriv]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
      (qPochhammerFin_neg_nat_mul_ne_zero τ hτ n))
    (qPochhammer_tau_ne_zero τ hτ)
theorem qPochhammer_deriv_ne_zero_of_eq_zero (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : qPochhammer z τ = 0) : deriv (fun w => qPochhammer w τ) z ≠ 0 := by
  obtain ⟨n, k, rfl⟩ := (qPochhammer_eq_zero_iff z τ hτ).mp hz
  exact qPochhammer_deriv_lattice_ne_zero τ hτ n k
lemma tendsto_qPochhammer_reciprocal_residue (τ : ℂ) (hτ : 0 < τ.im)
    (n : ℕ) (k : ℤ) :
    Tendsto (fun z : ℂ => (z - ((k : ℂ) - n * τ)) / qPochhammer z τ)
      (𝓝[≠] ((k : ℂ) - n * τ))
      (𝓝 (1 / (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ *
        qPochhammer τ τ))) := by
  have hder := qPochhammer_hasDerivAt_lattice τ hτ n k
  have hzero : qPochhammer ((k : ℂ) - n * τ) τ = 0 :=
    (qPochhammer_eq_zero_iff _ τ hτ).mpr ⟨n, k, rfl⟩
  have hne : -2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ *
      qPochhammer τ τ ≠ 0 := by
    simpa only [hder.deriv] using qPochhammer_deriv_lattice_ne_zero τ hτ n k
  have hslope := hder.tendsto_slope
  have hslope' : Tendsto
      (fun z : ℂ => qPochhammer z τ / (z - ((k : ℂ) - n * τ)))
      (𝓝[≠] ((k : ℂ) - n * τ))
      (𝓝 (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ *
        qPochhammer τ τ)) := by
    convert hslope using 1
    ext z
    rw [slope_def_field, hzero, sub_zero]
  simpa only [inv_div, one_div] using hslope'.inv₀ hne
theorem tendsto_qPochhammer_quotient_residue (y τ : ℂ) (hτ : 0 < τ.im)
    (n : ℕ) (k : ℤ) :
    Tendsto (fun z : ℂ => (z - ((k : ℂ) - n * τ)) *
      (qPochhammer (z + y) τ / qPochhammer z τ))
      (𝓝[≠] ((k : ℂ) - n * τ))
      (𝓝 (qPochhammer ((k : ℂ) - n * τ + y) τ /
        (-2 * π * I * qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ *
          qPochhammer τ τ))) := by
  have hnum : Tendsto (fun z : ℂ => qPochhammer (z + y) τ)
      (𝓝[≠] ((k : ℂ) - n * τ))
      (𝓝 (qPochhammer ((k : ℂ) - n * τ + y) τ)) := by
    have hshift : ContinuousAt (fun z : ℂ => z + y) ((k : ℂ) - n * τ) := by
      fun_prop
    have hcont : ContinuousAt (fun z : ℂ => qPochhammer (z + y) τ)
        ((k : ℂ) - n * τ) :=
      (qPochhammer_continuous τ hτ).continuousAt.comp hshift
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hrecip := tendsto_qPochhammer_reciprocal_residue τ hτ n k
  convert hnum.mul hrecip using 1
  · ext z
    ring
  · simp [div_eq_mul_inv]
theorem tendsto_qPochhammer_quotient_residue_fin (y τ : ℂ) (hτ : 0 < τ.im)
    (n : ℕ) (k : ℤ) :
    Tendsto (fun z : ℂ => (z - ((k : ℂ) - n * τ)) *
      (qPochhammer (z + y) τ / qPochhammer z τ))
      (𝓝[≠] ((k : ℂ) - n * τ))
      (𝓝 (qPochhammer y τ / (-2 * π * I * qPochhammer τ τ) *
        (qPochhammerFin (n : ℤ) (y - (n : ℂ) * τ) τ /
          qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ))) := by
  have hperiod : qPochhammer ((k : ℂ) - n * τ + y) τ =
      qPochhammer (y - (n : ℂ) * τ) τ := by
    rw [show (k : ℂ) - n * τ + y = (y - (n : ℂ) * τ) + k by ring,
      qPochhammer_add_intCast]
  have hsplit : qPochhammer (y - (n : ℂ) * τ) τ =
      qPochhammerFin (n : ℤ) (y - (n : ℂ) * τ) τ * qPochhammer y τ := by
    simpa only [show y - (n : ℂ) * τ + (n : ℂ) * τ = y by ring] using
      (qPochhammerFin_natCast_mul_qPochhammer_add n (y - (n : ℂ) * τ) τ hτ).symm
  convert tendsto_qPochhammer_quotient_residue y τ hτ n k using 1
  rw [hperiod, hsplit]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
theorem tendsto_mul_qPochhammer_quotient_residue_div (g : ℂ → ℂ) (y τ ε : ℂ)
    (hτ : 0 < τ.im) (hε : ε ≠ 0) (n : ℕ) (k : ℤ)
    (hg : ContinuousAt g (ε * ((k : ℂ) - n * τ))) :
    Tendsto (fun z : ℂ => (z - ε * ((k : ℂ) - n * τ)) *
      (g z * (qPochhammer ((z + y) / ε) τ / qPochhammer (z / ε) τ)))
      (𝓝[≠] (ε * ((k : ℂ) - n * τ)))
      (𝓝 (g (ε * ((k : ℂ) - n * τ)) * ε *
        (qPochhammer (y / ε) τ / (-2 * π * I * qPochhammer τ τ) *
          (qPochhammerFin (n : ℤ) (y / ε - (n : ℂ) * τ) τ /
            qPochhammerFin (n : ℤ) (-(n : ℂ) * τ) τ)))) := by
  have hmap : Tendsto (fun z : ℂ => z / ε)
      (𝓝[≠] (ε * ((k : ℂ) - n * τ))) (𝓝[≠] ((k : ℂ) - n * τ)) := by
    have hder := ((hasDerivAt_id (ε * ((k : ℂ) - n * τ))).div_const ε)
    simpa [hε] using hder.tendsto_nhdsNE (one_div_ne_zero hε)
  have hres := (tendsto_qPochhammer_quotient_residue_fin (y / ε) τ hτ n k).comp hmap
  have hnum : Tendsto g (𝓝[≠] (ε * ((k : ℂ) - n * τ)))
      (𝓝 (g (ε * ((k : ℂ) - n * τ)))) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  convert (hnum.mul_const ε).mul hres using 1
  ext z
  dsimp only [Function.comp_def]
  have hdiff : (z / ε - ((k : ℂ) - n * τ)) * ε =
      z - ε * ((k : ℂ) - n * τ) := by
    rw [sub_mul, div_mul_cancel₀ z hε]
    ring
  rw [add_div, ← hdiff]
  ring
end SIC
end
end

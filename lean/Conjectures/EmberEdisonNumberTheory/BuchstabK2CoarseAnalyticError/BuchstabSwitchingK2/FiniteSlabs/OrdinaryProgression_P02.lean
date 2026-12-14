import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

open scoped BigOperators

noncomputable section

private lemma completedLFunction_two_pole_vertical_right {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hR1 : R ≤ σ₁ - a₁) (hR2' : R ≤ σ₁ - a₂) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hpt : ∀ y ∈ Set.uIcc (-T') T',
      ‖(-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂))‖ ≤
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2)) := by
    intro y _
    set w : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
    have hR_pos : 0 < R := by linarith
    have hw1 : w - s₁ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₁] at this; linarith
    have hw2 : w - s₂ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₂] at this; linarith
    have hL_ne : DirichletCharacter.LFunction ψ w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [w]; linarith)
    have hcomp_bd : ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)‖ ≤
        26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|) := by
      rw [norm_neg, completedLFunction_logDeriv_eq_right' ψ hψ (by simp [w]; linarith) hL_ne]
      have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := w) (by simp [w]; linarith)
      have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := w) (by simp [w]; linarith)
      have hnw : 2 + ‖w‖ ≤ (2 + σ₁) * (2 + R + |y|) := by
        have := norm_add_le (σ₁ : ℂ) ((y : ℂ) * I)
        have hw' : ‖w‖ ≤ σ₁ + |y| := by
          simpa [w, Complex.norm_real, abs_of_pos (show 0 < σ₁ by linarith)] using this
        nlinarith [abs_nonneg y]
      have hlogw : Real.log (2 + ‖w‖) ≤ Real.log (2 + σ₁) + Real.log (2 + R + |y|) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hnw
      have htri := norm_add_le
        (deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w)
        (deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w)
      linarith
    have hK_bd : ‖1 / (w - s₁) - 1 / (w - s₂)‖ ≤ |a₁ - a₂| / (R ^ 2 + (y - t) ^ 2) := by
      have hK_eq : 1 / (w - s₁) - 1 / (w - s₂) = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by
        field_simp [hw1, hw2]; ring
      rw [hK_eq, norm_div, norm_mul]
      have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
        have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hd1 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₁]; nlinarith
      have hd2 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₂‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₂]; nlinarith
      have hprod : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
        have hsq : (R ^ 2 + (y - t) ^ 2) ^ 2 ≤ (‖w - s₁‖ * ‖w - s₂‖) ^ 2 := by
          rw [mul_pow, sq]; exact mul_le_mul hd1 hd2 (by positivity) (by positivity)
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hnum]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    rw [norm_mul]
    have hlog_s1_nn : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
    have hlog_y_nn : 0 ≤ Real.log (2 + R + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    calc ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)‖ * ‖1 / (w - s₁) - 1 / (w - s₂)‖
        ≤ (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) *
          (|a₁ - a₂| / (R ^ 2 + (y - t) ^ 2)) :=
          mul_le_mul hcomp_bd hK_bd (norm_nonneg _) (by positivity)
      _ = |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) := by ring
  have hcont_dom : Continuous (fun y : ℝ =>
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_abs).log fun y => show 2 + R + |y| ≠ 0 by linarith [abs_nonneg y]))).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity))
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T' ≤ T')
    (Eventually.of_forall fun y hy => hpt y (Set.Ioc_subset_Icc_self hy |> fun h => by rwa [Set.uIcc_of_le (by linarith)]))
    (hcont_dom.intervalIntegrable (-T') T')
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hlog_s1_nn' : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
  have hlog_bd := integral_log_div_sq_le (A := 26 + (5 / 2 : ℝ) * Real.log (2 + σ₁)) (B := 5 / 2)
    (by positivity) (by norm_num) hR2 t T' hT'
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (|a₁ - a₂| * (((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)))) :=
        mul_le_mul_of_nonneg_left
          (hint_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg _)))
          (by positivity)
    _ = (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := by ring

private lemma continuous_one_div_vertical_sub (a : ℝ) (c : ℂ) (h : a ≠ c.re) :
    Continuous (fun y : ℝ => (1 : ℂ) / (((a : ℂ) + (y : ℂ) * I) - c)) := by
  have hline : Continuous (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c) := by fun_prop
  have hne : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I) - c ≠ 0 := fun y h0 =>
    h (by have := congrArg Complex.re h0; simp at this; linarith)
  simp only [one_div]
  exact continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (g := Inv.inv) (f := fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c)
      (continuousAt_inv₀ (hne y)) (hline.continuousAt (x := y))

private lemma analyticAt_one_div_sub (a b : ℂ) (h : b ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) b := by
  have hopen : IsOpen {w : ℂ | w ≠ a} := isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) {w : ℂ | w ≠ a} :=
    fun w hw => ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const a)
      (sub_ne_zero.mpr hw)).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds h)

private lemma completedLFunction_two_pole_vertical_left {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hL1 : R ≤ σ₁ + a₁ - 1) (hL2 : R ≤ σ₁ + a₂ - 1) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))) *
        (1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₂ : ℂ) + (t : ℂ) * I))) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₁ : ℂ) + (t : ℂ) * I))))‖ +
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1_ne : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  have hchg : ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T') (b := T')
      (fun y : ℝ => G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))).symm
  have hfe_pt : ∀ y : ℝ, G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))) +
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) := by
    intro y
    set w : ℂ := ((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (σ₁ : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [w]
    have hw_eq : w = 1 - ((σ₁ : ℂ) + (y : ℂ) * I) := by rw [← h1w]; ring
    have hw_ne0 : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
      intro h0
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
      simp [w] at this; linarith
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hw_ne0
    rw [h1w] at hfe
    have hK_flip : K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) =
        1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
      dsimp [K]
      have h1 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by ring
      have h2 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) := by ring
      rw [h1, h2, div_neg, div_neg]; ring
    dsimp [G]
    rw [hfe, hw_eq, add_mul]
    conv_lhs => arg 1; rw [hK_flip]
  have hcont1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) : ℂ) *
      (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))) :=
    continuous_const.mul
      ((continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
       (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith)))
  have hcont2 : Continuous (fun y : ℝ =>
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
      have han : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ⁻¹) z :=
        (DirichletCharacter.differentiable_completedLFunction hψinv).differentiableOn.analyticOnNhd
          isOpen_univ z (Set.mem_univ z)
      have hne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 := by
        intro h0
        have hL0 : DirichletCharacter.LFunction ψ⁻¹ z = 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ z (Or.inr hf1_ne), h0, zero_div]
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [z]; linarith) hL0
      have hline_cont : ContinuousAt (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) y :=
        ((continuous_const (y := (σ₁ : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).continuousAt
      exact ContinuousAt.comp
        (g := fun w : ℂ => deriv (DirichletCharacter.completedLFunction ψ⁻¹) w /
          DirichletCharacter.completedLFunction ψ⁻¹ w)
        (han.deriv.differentiableAt.fun_div han.differentiableAt hne).continuousAt hline_cont
    · have hK_eq_fun : (fun y : ℝ => K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
          fun y : ℝ => 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) -
            1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
        ext y; dsimp [K]
        rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
          show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
          div_neg, div_neg]; ring
      rw [hK_eq_fun]
      exact (continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
        (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith))
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [hchg]
  simp_rw [hfe_pt]
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) (-T') T')
      (hcont2.intervalIntegrable (μ := volume) (-T') T'),
    intervalIntegral.integral_const_mul, mul_add]
  have htri := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))))
    ((1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)))
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hp1 : ‖(1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))))‖ =
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖ := by
    rw [norm_mul, norm_mul, hnorm_fac, Complex.norm_real, Real.norm_of_nonneg hlogf_nn]; ring

  have hp2 : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
    have hflip_int : (∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
        ∫ y : ℝ in -T'..T',
          (-(deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : 1 - s₁ = ((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₁]
      have h2 : 1 - s₂ = ((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₂]
      dsimp [K]
      rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
        show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
        h1, h2, div_neg, div_neg]
      ring
    rw [hflip_int]
    have hbd := completedLFunction_two_pole_vertical_right ψ⁻¹ hψinv (a₁ := 1 - a₁) (a₂ := 1 - a₂) (t := -t)
      hσ1_ge3 hR2 (by linarith) (by linarith) hT'
    have habs_a : |(1 - a₁) - (1 - a₂)| = |a₁ - a₂| := by
      rw [show (1 - a₁) - (1 - a₂) = -(a₁ - a₂) by ring, abs_neg]
    rw [habs_a, abs_neg] at hbd
    exact hbd
  exact htri.trans (add_le_add (le_of_eq hp1) hp2)

private lemma tendsto_two_pole_vert_zero (dA A0 t : ℝ) (hdA : 0 ≤ dA) (hA0_ge1 : 1 ≤ A0) :
    Tendsto (fun n : ℕ =>
      (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ =>
      (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hr).const_mul _
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlog1 : Real.log (2 + (A0 + ((n : ℝ) + 2))) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + (A0 + ((n : ℝ) + 2)) by positivity)
    have h2 : 2 + (A0 + ((n : ℝ) + 2)) ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog2 : Real.log (2 + ((n : ℝ) + 2) + |t|) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + ((n : ℝ) + 2) + |t| by positivity)
    have h2 : 2 + ((n : ℝ) + 2) + |t| ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog3 : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    log_le_rpow_quarter' (by positivity)
  have hmul_rp : ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) =
      (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by linarith [abs_nonneg t]) (by positivity)
  have hge1 : 1 ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by norm_num)
  have hge1_c : 1 ≤ (1 + |t| + A0) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t| + A0) (by norm_num)
  have hbr_nn : 0 ≤ 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + (A0 + ((n : ℝ) + 2)))
    have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 2 + ((n : ℝ) + 2) + |t|)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbr_le : 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) ≤
      (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    rw [hmul_rp] at hlog1 hlog2
    nlinarith
  have hpow_div : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsplit : (n : ℝ) + 2 = ((n : ℝ) + 2) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hne1 : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hne2 : ((n : ℝ) + 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    conv_lhs => rhs; rw [hsplit]
    field_simp [hne1, hne2]
  calc (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))
      ≤ (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        ((31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2)) := by ring
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) := by rw [hpow_div]

theorem two_pole_residue_limit_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ : ℝ} (ha1 : a₁ ≠ 1 / 2) (ha2 : a₂ ≠ 1 / 2) (ha12 : a₁ ≠ a₂) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S_zeros : Finset ℂ, S ⊆ S_zeros ∧
      (∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖(deriv (DirichletCharacter.completedLFunction ψ) ((a₁ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₁ : ℂ) + (t : ℂ) * I)) -
       (deriv (DirichletCharacter.completedLFunction ψ) ((a₂ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₂ : ℂ) + (t : ℂ) * I)) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (((a₁ : ℂ) + (t : ℂ) * I) - ρ) - 1 / (((a₂ : ℂ) + (t : ℂ) * I) - ρ))‖ ≤ ε := by
  classical
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hs12_ne : s₁ ≠ s₂ := fun h => ha12 (by have := congrArg Complex.re h; simpa [s₁, s₂] using this)
  have hs1_ne0 : DirichletCharacter.completedLFunction ψ s₁ ≠ 0 := fun h0 =>
    ha1 (by simpa [s₁] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₁).mp h0).1)
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 =>
    ha2 (by simpa [s₂] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1)

  set A0 : ℝ := max |a₁| |a₂| + 1
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0]; linarith [le_max_left |a₁| |a₂|, abs_nonneg a₁]
  have hvert_tend := tendsto_two_pole_vert_zero |a₁ - a₂| A0 t (abs_nonneg _) hA0_ge1
  obtain ⟨n₀, hn₀⟩ := (hvert_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))).exists
  set R : ℝ := (n₀ : ℝ) + 2
  set σ₁ : ℝ := A0 + R
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hσ1_ge3 : 3 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hR1 : R ≤ σ₁ - a₁ := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, le_abs_self a₁]
  have hR2' : R ≤ σ₁ - a₂ := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, le_abs_self a₂]
  have hL1 : R ≤ σ₁ + a₁ - 1 := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, neg_abs_le a₁]
  have hL2 : R ≤ σ₁ + a₂ - 1 := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, neg_abs_le a₂]

  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_LFunction ψ hψ hLine (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM; exact (Classical.choose_spec (hgood M hM)).1; exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  let errLogf : ℕ → ℝ := fun M =>
    (Real.log (f : ℝ) / (2 * Real.pi)) *
      ‖∫ y : ℝ in -(Tseq M)..(Tseq M),
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖
  have herrLogf_tend : Tendsto errLogf atTop (𝓝 0) := by
    have h1s1 : (1 - s₁).re < σ₁ := by simp [s₁]; linarith
    have h1s2 : (1 - s₂).re < σ₁ := by simp [s₂]; linarith
    have ht := ((tendsto_vertical_two_pole_zero (1 - s₂) (1 - s₁) h1s2 h1s1).comp hTseq_top).norm
    simpa [errLogf, Function.comp_def] using ht.const_mul (Real.log (f : ℝ) / (2 * Real.pi))
  let C_hor : ℝ := (2 * σ₁ - 1) * |a₁ - a₂| / Real.pi
  let A_hor : ℝ := Real.log (f : ℝ) + Real.log (680 : ℝ) + 30
  let errHor : ℕ → ℝ := fun M =>
    C_hor * 12400 * ((A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 / ((M : ℝ) ^ 2))
  have herrHor_tend : Tendsto errHor atTop (𝓝 0) := by
    have h := tendsto_log_sq_div_sq_zero (A_hor + 2 * Real.log 2) 2
    simpa [errHor] using h.const_mul (C_hor * 12400)
  have herr_sum_tend : Tendsto (fun M => errLogf M + errHor M) atTop (𝓝 0) := by
    simpa [add_zero] using herrLogf_tend.add herrHor_tend
  let M0 : ℕ := max 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
  have hev_M : ∀ᶠ M : ℕ in atTop,
      M0 ≤ M ∧ (∀ ρ ∈ S, |ρ.im| < (M : ℝ)) ∧ errLogf M + errHor M < ε / 2 :=
    (Filter.eventually_ge_atTop M0).and
      ((eventually_abs_im_lt_natCast' S).and
        (herr_sum_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))))
  obtain ⟨M, hM, hS_M, herr_M⟩ := hev_M.exists
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 2 ≤ M := by lia
  have hM_ge_t : 2 * |t| + 2 ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hM_ge_s1 : σ₁ ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : σ₁ ≤ (Nat.ceil σ₁ : ℝ) := Nat.le_ceil σ₁
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM2, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM2)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_pos : 0 < T' := by linarith [abs_nonneg t]
  have hhor_comp := completedLFunction_horizontal_bound ψ hprim hψ hPrimLine hM4 hM_ge_s1 hTM1 hTM2 hTM_hor

  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc_of_bound hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit' hhalf) hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  have hS_zeros_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 :=
    fun ρ hρ => (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_iff ρ).mp hρ).2.2.2.2
  refine ⟨S_zeros, hS_sub, hS_zeros_crit, ?_⟩
  have hs1_not_Z : s₁ ∉ S_zeros := fun h => hs1_ne0 ((hS_iff s₁).mp h).2.2.2.2
  have hs2_not_Z : s₂ ∉ S_zeros := fun h => hs2_ne0 ((hS_iff s₂).mp h).2.2.2.2
  let S_all : Finset ℂ := insert s₁ (insert s₂ S_zeros)
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  let res : ℂ → ℂ := fun p =>
    if p = s₁ then -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁)
    else if p = s₂ then deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * K p)
  have hrect_ne : ∀ w ∈ (Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ),
      DirichletCharacter.completedLFunction ψ w ≠ 0 ∧ w ≠ s₁ ∧ w ≠ s₂ := by
    rintro w ⟨hwR, hwS⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
    rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hw1 : w ≠ s₁ := fun h => hwS (by rw [h]; exact Finset.mem_insert_self _ _)
    have hw2 : w ≠ s₂ := fun h => hwS (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    refine ⟨?_, hw1, hw2⟩
    intro h0
    have hcrit := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hne := (hhor_comp w.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hw_eq : ((w.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = w := by apply Complex.ext <;> simp [← hyeq1]
      rw [hw_eq] at hne; exact hne h0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hne := (hhor_comp w.re T' hx1 hx2 (Or.inl rfl)).1
        have hw_eq : ((w.re : ℂ) + (T' : ℂ) * I) = w := by apply Complex.ext <;> simp [hyeq2]
        rw [hw_eq] at hne; exact hne h0
      · have hmemZ : w ∈ S_zeros := (hS_iff w).mpr ⟨by linarith, by linarith, hylt1, hylt2, h0⟩
        exact hwS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemZ))
  have hG_diff : DifferentiableOn ℂ G
      ((Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro w hw
    rcases hrect_ne w hw with ⟨hne0, hw1, hw2⟩
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) w :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ w (Set.mem_univ w)
    have hdK : DifferentiableAt ℂ K w :=
      ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₁) (sub_ne_zero.mpr hw1)).sub
        ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₂) (sub_ne_zero.mpr hw2))
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul hdK).differentiableWithinAt
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, G w = res p / (w - p) + g w := by
    intro p hp
    have hanC : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction ψ) Set.univ :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
    by_cases hp1 : p = s₁
    · subst hp1
      let F : ℂ → ℂ := fun w => -(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)
      have hF : AnalyticAt ℂ F s₁ :=
        ((hanC s₁ (Set.mem_univ _)).deriv.div (hanC s₁ (Set.mem_univ _)) hs1_ne0).neg
      have h2 : AnalyticAt ℂ (fun w => -(1 / (w - s₂))) s₁ :=
        (analyticAt_one_div_sub s₂ s₁ hs12_ne).neg
      refine ⟨fun w => dslope F s₁ w + F w * (-(1 / (w - s₂))),
        (hF.dslope s₁).add (hF.mul h2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₁ ≠ 0 := sub_ne_zero.mpr hw
      have hds : F w = F s₁ + (w - s₁) * dslope F s₁ w := by
        have := sub_smul_dslope F s₁ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
      have hG_split : G w = F w / (w - s₁) + F w * (-(1 / (w - s₂))) := by
        dsimp [G, K, F]; ring
      rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
      simp only [res, ↓reduceIte, F]; ring
    · by_cases hp2 : p = s₂
      · subst hp2
        let F : ℂ → ℂ := fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
            DirichletCharacter.completedLFunction ψ w
        have hF : AnalyticAt ℂ F s₂ :=
          (hanC s₂ (Set.mem_univ _)).deriv.div (hanC s₂ (Set.mem_univ _)) hs2_ne0
        have h1 : AnalyticAt ℂ (fun w => 1 / (w - s₁)) s₂ :=
          analyticAt_one_div_sub s₁ s₂ hs12_ne.symm
        refine ⟨fun w => dslope F s₂ w + (-F w) * (1 / (w - s₁)),
          (hF.dslope s₂).add (hF.neg.mul h1), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w - s₂ ≠ 0 := sub_ne_zero.mpr hw
        have hds : F w = F s₂ + (w - s₂) * dslope F s₂ w := by
          have := sub_smul_dslope F s₂ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
        have hG_split : G w = F w / (w - s₂) + (-F w) * (1 / (w - s₁)) := by
          dsimp [G, K, F]; ring
        rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
        simp only [res, hp1, ↓reduceIte, F]; ring
      · have hpZ : p ∈ S_zeros := by
          rcases Finset.mem_insert.mp hp with h | h
          · exact (hp1 h).elim
          · rcases Finset.mem_insert.mp h with h | h
            · exact (hp2 h).elim
            · exact h
        have hp_crit := (hS_zeros_crit p hpZ).1
        have hp_re : 0 < p.re := by linarith
        have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
          (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
        have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
          (differentiableOn_gammaFactor_rightHalf' ψ).analyticOnNhd hopen
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
          intro hev
          have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_halfSpace_re_gt 0).isPreconnected hp_re hev (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
          have hlow := quarter_le_norm_LFunction_two_add_im ψ 0
          simp only [ofReal_zero, zero_mul, add_zero] at hlow
          rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
        obtain ⟨g₀, hg₀, hldL⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
        have hg_an : AnalyticAt ℂ
            (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
          (hanG p hp_re).deriv.div (hanG p hp_re) (gammaFactor_ne_zero_of_re_pos' ψ hp_re)
        have hldC : ∀ᶠ w in 𝓝[≠] p,
            deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w =
              ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℕ) : ℂ) / (w - p) +
              (g₀ w + deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w) := by
          filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with w hw hw_pos
          rw [completedLFunction_logDeriv_eq_right' ψ hψ hw_pos hw.1, hw.2, add_assoc]
        have hanK : AnalyticAt ℂ K p :=
          (analyticAt_one_div_sub s₁ p hp1).sub (analyticAt_one_div_sub s₂ p hp2)
        obtain ⟨g_p, hg_p, hev_p⟩ := neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) hanK hldC
        refine ⟨g_p, hg_p, ?_⟩
        filter_upwards [hev_p] with w hw
        simp only [res, hp1, hp2, ↓reduceIte]
        exact hw
  have hres_eq := residue_rectangle_simple_poles G (1 - σ₁) σ₁ (-T') T' S_all res
    (by linarith) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨by simp [s₁]; linarith, by simp [s₁]; linarith,
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')],
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
      · rcases Finset.mem_insert.mp h with rfl | hZ
        · exact ⟨by simp [s₂]; linarith, by simp [s₂]; linarith,
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')],
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
        · rcases (hS_iff p).mp hZ with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hG_diff hpoles
  have hshift := contour_vertical_shift_identity (1 - σ₁) σ₁ (-T') T' G (∑ p ∈ S_all, res p) hres_eq

  have hres_ident : -(∑ p ∈ S_all, res p) =
      (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁) -
       (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
          DirichletCharacter.completedLFunction ψ s₂) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
    have hs1_not : s₁ ∉ insert s₂ S_zeros := by simp [hs12_ne, hs1_not_Z]
    rw [show S_all = insert s₁ (insert s₂ S_zeros) from rfl,
      Finset.sum_insert hs1_not, Finset.sum_insert hs2_not_Z]
    have hr1 : res s₁ = -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by simp [res]
    have hr2 : res s₂ = deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ := by simp [res, hs12_ne.symm]
    have hrZ : ∑ ρ ∈ S_zeros, res ρ =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ s₁ := fun h => hs1_not_Z (h ▸ hρ)
      have hne2 : ρ ≠ s₂ := fun h => hs2_not_Z (h ▸ hρ)
      simp only [res, hne1, hne2, ↓reduceIte, K]
      rw [show ρ - s₁ = -(s₁ - ρ) by ring, show ρ - s₂ = -(s₂ - ρ) by ring, div_neg, div_neg]
      ring
    rw [hr1, hr2, hrZ]; ring
  have hV_right := completedLFunction_two_pole_vertical_right ψ hψ (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hR1 hR2' hT'_pos.le
  have hV_left := completedLFunction_two_pole_vertical_left ψ hprim hψ hPrimLine (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hL1 hL2 hT'_pos.le
  have hH_bd : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errHor M := by
    have hside' : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) := by
      intro yr hyr
      have habs_y : (M : ℝ) / 2 ≤ |yr - t| := by
        have hy_ge : (M : ℝ) ≤ |yr| := by
          rcases hyr with rfl | rfl
          · rw [abs_of_pos hT'_pos]; exact hTM1
          · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
        linarith [abs_sub_abs_le_abs_sub yr t]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
      have hlen : |σ₁ - (1 - σ₁)| = 2 * σ₁ - 1 := by rw [abs_of_nonneg (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun xr hxr => ?_
      rw [Set.uIoc_of_le (by linarith : 1 - σ₁ ≤ σ₁)] at hxr
      set w : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hw1 : w - s₁ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₁] at this; rw [this, abs_zero] at habs_y; linarith
      have hw2 : w - s₂ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₂] at this; rw [this, abs_zero] at habs_y; linarith
      have hcomp := (hhor_comp xr yr hxr.1.le hxr.2 hyr).2
      have hK : ‖K w‖ ≤ |a₁ - a₂| / ((M : ℝ) / 2) ^ 2 := by
        have hK_eq : K w = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by dsimp [K]; field_simp [hw1, hw2]; ring
        rw [hK_eq, norm_div, norm_mul]
        have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
          have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
          rw [heq, Complex.norm_real, Real.norm_eq_abs]
        have hd1 : (M : ℝ) / 2 ≤ ‖w - s₁‖ := by
          have := Complex.abs_im_le_norm (w - s₁); simp [w, s₁] at this; linarith
        have hd2 : (M : ℝ) / 2 ≤ ‖w - s₂‖ := by
          have := Complex.abs_im_le_norm (w - s₂); simp [w, s₂] at this; linarith
        have hprod : ((M : ℝ) / 2) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
          rw [sq]; exact mul_le_mul hd1 hd2 (by positivity) (by linarith)
        rw [hnum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
      dsimp [G]
      rw [norm_mul, norm_neg]
      exact mul_le_mul hcomp hK (norm_nonneg _) (by positivity)
    have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnI]
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (hside' (-T') (Or.inr rfl)) (hside' T' (Or.inl rfl)))
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have heq : (1 / (2 * Real.pi)) *
        ((3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) +
         (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1)) = errHor M := by
      dsimp [errHor, C_hor]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      field_simp [Real.pi_pos.ne', hM_ne]; ring
    linarith
  rw [← hres_ident, norm_neg]
  have hsolve : ∑ p ∈ S_all, res p =
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))) := by
    linear_combination -hshift
  rw [hsolve]
  have ht1 := norm_sub_le
    (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))
  have ht2 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))
  have h2vert : 2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
      (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
        (5 / 2 : ℝ) * (2 + Real.log R))) =
      (|a₁ - a₂| / Real.pi) * ((Real.pi + 32) / ((n₀ : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n₀ : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n₀ : ℝ) + 2))) := by
    dsimp [R, σ₁]; ring
  have htot : ‖((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))‖ ≤
      2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R))) + errLogf M + errHor M := by
    have hV1 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_right
    have hV2 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        errLogf M + (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_left
    have hstep := ht1.trans (add_le_add (ht2.trans (add_le_add hV1 hV2)) hH_bd)
    linarith
  exact htot.trans (by linarith [h2vert, hn₀, herr_M])

theorem hadamard_poisson_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((σ : ℂ) + (t : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((σ : ℂ) + (t : ℂ) * I)).re := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1
    simp [s₂] at this; linarith
  have h1s2 : 1 - s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hconj_comp : deriv (DirichletCharacter.completedLFunction ψ⁻¹) (starRingEnd ℂ s₁) /
      DirichletCharacter.completedLFunction ψ⁻¹ (starRingEnd ℂ s₁) =
      starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by
    have hs1_L : DirichletCharacter.LFunction ψ s₁ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₁]; linarith)
    have hs1_Linv : DirichletCharacter.LFunction ψ⁻¹ (starRingEnd ℂ s₁) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [s₁]; linarith)
    have hgam := logDeriv_gammaFactor_conj ψ (s := s₁) (by simp [s₁]; linarith)
    have hL := logDeriv_LFunction_inv_eq_conj ψ hψ (starRingEnd ℂ s₁)
    rw [Complex.conj_conj] at hL
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₁]; linarith) hs1_L,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [s₁]; linarith) hs1_Linv,
      hL, ← hgam, ← map_add]
  have hrhs_eq : (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁).re -
      (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂).re =
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁).re := by
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hs2_ne0
    rw [h1s2, hconj_comp] at hfe
    have hsub : deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ =
      (Real.log (f : ℝ) : ℂ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁ +
          starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁)) := by linear_combination hfe
    have hre := congrArg Complex.re hsub
    simp only [sub_re, add_re, ofReal_re, conj_re] at hre
    linarith
  have hK_crit : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 / (s₁ - ρ) - 1 / (s₂ - ρ)).re = 2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro ρ hρ
    have h1 : s₁ - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₁, hρ]
    have h2 : ρ - s₂ = ((σ - 1 / 2 : ℝ) : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₂, hρ]; ring
    have hre_inv : ∀ (a b : ℝ), ((1 : ℂ) / ((a : ℂ) + (b : ℂ) * I)).re = a / (a ^ 2 + b ^ 2) := by
      intro a b; rw [one_div, Complex.inv_re]; simp [Complex.normSq_apply, sq]
    rw [show s₂ - ρ = -(ρ - s₂) by ring, div_neg, sub_neg_eq_add, add_re, h1, h2, hre_inv, hre_inv]
    rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]; ring
  have hα_pos : 0 < σ - 1 / 2 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S_zeros, hS_sub, hS_crit, hbd⟩ := two_pole_residue_limit_primitive ψ hprim hψ hPrimLine
    (a₁ := σ) (a₂ := 1 - σ) (by linarith) (by linarith) (by linarith) t S hS hε
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by positivity
  have hre_sum : (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ))).re =
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [show (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) =
      ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hK_crit ρ (hS_crit ρ hρ).1]
  have hneg_re : (-(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ -
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))).re ≤ ε := by
    exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  simp only [neg_re, sub_re] at hneg_re
  rw [hrhs_eq, hre_sum] at hneg_re
  linarith

theorem norm_logDeriv_LFunction_quarter_sharp {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (t : ℝ) :
    ‖deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      (7 / 2 : ℝ) * Real.log (f : ℝ) + 220 + 23 * Real.log (5 + |t|) := by
  set s₁ : ℂ := ((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I
  set s₃ : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_eq : (1 / 4 : ℂ) + (t : ℂ) * I = s₁ := by dsimp [s₁]; push_cast; rfl
  rw [hs1_eq]
  have hs1_L_ne : DirichletCharacter.LFunction ψ s₁ ≠ 0 := fun h0 => by
    have := hPrimLine f ψ hprim s₁ (by simp [s₁]) (by simp [s₁]; norm_num) h0
    simp [s₁] at this
  have hs2_L_ne : DirichletCharacter.LFunction ψ s₂ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₂])
  have hs3_L_ne : DirichletCharacter.LFunction ψ s₃ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₃]; norm_num)

  have hdiff_le : ‖deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂‖ ≤
      (7 / 2 : ℝ) * (Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
              DirichletCharacter.completedLFunction ψ s₃).re) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S_zeros, _, hS_crit, hbd⟩ := two_pole_residue_limit_primitive ψ hprim hψ hPrimLine
      (a₁ := 1 / 4) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num) t ∅ (by simp) hε
    have hkern : ∀ ρ ∈ S_zeros,
        ‖1 / (s₁ - ρ) - 1 / (s₂ - ρ)‖ ≤ (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      intro ρ hρ
      have hre := (hS_crit ρ hρ).1
      have hd1 : s₁ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₁, hre] at this; norm_num at this
      have hd2 : s₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₂, hre] at this; norm_num at this
      have heq : 1 / (s₁ - ρ) - 1 / (s₂ - ρ) = (s₂ - s₁) / ((s₁ - ρ) * (s₂ - ρ)) := by
        field_simp [hd1, hd2]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖s₂ - s₁‖ = 7 / 4 := by
        have h : s₂ - s₁ = ((7 / 4 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [s₁, s₂]; norm_num
          · simp [s₁, s₂]
        rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hnum]
      set u : ℝ := (t - ρ.im) ^ 2
      have hu_nn : 0 ≤ u := sq_nonneg _
      have hn1 : ‖s₁ - ρ‖ ^ 2 = 1 / 16 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₁, hre, u]; ring
      have hn2 : ‖s₂ - ρ‖ ^ 2 = 9 / 4 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₂, hre, u]; ring
      have hprod_sq : ((1 + u) / 4) ^ 2 ≤ (‖s₁ - ρ‖ * ‖s₂ - ρ‖) ^ 2 := by
        rw [mul_pow, hn1, hn2]; nlinarith
      have hprod : (1 + u) / 4 ≤ ‖s₁ - ρ‖ * ‖s₂ - ρ‖ :=
        le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsimp : (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) =
          (7 / 4 : ℝ) / ((1 + u) / 4) := by field_simp [show (1 : ℝ) + u ≠ 0 by positivity]; ring
      rw [hsimp]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
    have hsum_bd : ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ ≤
        (7 / 2 : ℝ) * (Real.log (f : ℝ) +
          2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
                DirichletCharacter.completedLFunction ψ s₃).re) := by
      calc ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖
          ≤ ∑ ρ ∈ S_zeros, ‖(analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ((7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hkern ρ hρ) (Nat.cast_nonneg _)
        _ = (7 / 2 : ℝ) * ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
        _ ≤ (7 / 2 : ℝ) * (Real.log (f : ℝ) +
            2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
                  DirichletCharacter.completedLFunction ψ s₃).re) :=
            mul_le_mul_of_nonneg_left
              (hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 3 / 2) (by norm_num) t S_zeros hS_crit)
              (by norm_num)
    have htri := norm_add_le
      ((deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ /
          DirichletCharacter.completedLFunction ψ s₂) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
    rw [sub_add_cancel] at htri
    linarith

  have hsplit1 : deriv (DirichletCharacter.LFunction ψ) s₁ / DirichletCharacter.LFunction ψ s₁ =
      (deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂) +
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂ -
      deriv (DirichletCharacter.gammaFactor ψ) s₁ / DirichletCharacter.gammaFactor ψ s₁ := by
    have h := completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₁]) hs1_L_ne
    linear_combination -h
  have hL2 : ‖deriv (DirichletCharacter.completedLFunction ψ) s₂ /
      DirichletCharacter.completedLFunction ψ s₂‖ ≤ 26 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₂]) hs2_L_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := s₂) (by simp [s₂]; norm_num)
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := s₂) (by simp [s₂]; norm_num)
    have hns : 2 + ‖s₂‖ ≤ 5 + |t| := by
      have := norm_add_le ((2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₂‖ ≤ 2 + |t| := by simpa [s₂, Complex.norm_real] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s₂ / DirichletCharacter.LFunction ψ s₂)
      (deriv (DirichletCharacter.gammaFactor ψ) s₂ / DirichletCharacter.gammaFactor ψ s₂)
    linarith
  have hL3 : (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
      DirichletCharacter.completedLFunction ψ s₃).re ≤ 26 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₃]) hs3_L_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := s₃) (by simp [s₃])
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := s₃) (by simp [s₃]; norm_num)
    have hns : 2 + ‖s₃‖ ≤ 5 + |t| := by
      have := norm_add_le ((3 / 2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₃‖ ≤ 3 / 2 + |t| := by
        simpa [s₃, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s₃ / DirichletCharacter.LFunction ψ s₃)
      (deriv (DirichletCharacter.gammaFactor ψ) s₃ / DirichletCharacter.gammaFactor ψ s₃)
    linarith
  have hg1 : ‖deriv (DirichletCharacter.gammaFactor ψ) s₁ /
      DirichletCharacter.gammaFactor ψ s₁‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    have h := norm_logDeriv_gammaFactor_le_log_quarter ψ (s := s₁) (by simp [s₁])
    have hns : 3 + ‖s₁‖ ≤ 5 + |t| := by
      have := norm_add_le ((1 / 4 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₁‖ ≤ 1 / 4 + |t| := by
        simpa [s₁, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    linarith
  rw [hsplit1]
  have ht1 := norm_sub_le
    ((deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂) +
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
    (deriv (DirichletCharacter.gammaFactor ψ) s₁ / DirichletCharacter.gammaFactor ψ s₁)
  have ht2 := norm_add_le
    (deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
    (deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
  have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

end

end BuchstabSwitchingK2.FiniteSlabs

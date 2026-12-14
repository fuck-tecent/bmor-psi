import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinUniform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinLaplace
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ExpEnvelope
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaStirling

open scoped Topology
open Complex Set MeasureTheory

namespace GouComplexWeights
noncomputable section

def xiWeight (t : ℝ) : ℝ := (1 + |t|) ^ 2 * Real.exp (Real.pi * |t|)

theorem xiWeight_pos (t : ℝ) : 0 < xiWeight t := by
  unfold xiWeight
  positivity

theorem one_le_xiWeight (t : ℝ) : 1 ≤ xiWeight t := by
  unfold xiWeight
  have h1 : 1 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have h2 : 1 ≤ Real.exp (Real.pi * |t|) := Real.one_le_exp (by positivity)
  nlinarith

theorem gamma_strip_upper {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) (hb : b ≤ 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖Complex.Gamma z‖ ≤ K * (1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|) := by
  obtain ⟨c, C, hc, hcC, hG⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds a b
  have hC : 0 < C := hc.trans_le hcC
  let S : Set ℂ := Icc a b ×ℂ Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hgc : ContinuousOn Complex.Gamma S := fun z hz =>
    (GouGammaUniform.gamma_continuousAt (by linarith [hz.1.1])).continuousWithinAt
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hgc
  let K : ℝ := max 1 (max C (|M| * Real.exp (Real.pi / 2)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : |M| * Real.exp (Real.pi / 2) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by linarith, ?_⟩
  intro z hz0 hz1
  by_cases hy : 1 ≤ |z.im|
  · have hh := (hG ⟨hz0, hz1⟩ hy).2
    rw [Complex.re_add_im] at hh
    have hp : |z.im| ^ (z.re - 1 / 2) ≤ 1 + |z.im| := by
      calc
        |z.im| ^ (z.re - 1 / 2) ≤ |z.im| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy (by linarith)
        _ = |z.im| := Real.rpow_one _
        _ ≤ 1 + |z.im| := by linarith
    calc
      ‖Complex.Gamma z‖ ≤ C * Real.exp (-(Real.pi / 2) * |z.im|) * |z.im| ^ (z.re - 1 / 2) := hh
      _ ≤ K * Real.exp (-(Real.pi / 2) * |z.im|) * (1 + |z.im|) := by gcongr
      _ = K * (1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|) := by ring
  · have hys : |z.im| ≤ 1 := (lt_of_not_ge hy).le
    have hzS : z ∈ S := ⟨⟨hz0, hz1⟩, abs_le.mp hys⟩
    have he1 : Real.exp (Real.pi / 2 * |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    have hm1 : ‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * |z.im|) ≤ K * (1 + |z.im|) := by
      calc
        ‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * |z.im|)
            ≤ |M| * Real.exp (Real.pi / 2) :=
          mul_le_mul ((hM z hzS).trans (le_abs_self M))
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity) (abs_nonneg _)
        _ ≤ K := hKM
        _ ≤ K * (1 + |z.im|) := by nlinarith [abs_nonneg z.im]
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-(Real.pi / 2) * |z.im|)).le
    rw [mul_assoc, he1, mul_one] at hm2
    exact hm2

theorem gamma_strip_upper_sq {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) (hb : b ≤ 5 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖Complex.Gamma z‖ ≤ K * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |z.im|) := by
  obtain ⟨c, C, hc, hcC, hG⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds a b
  have hC : 0 < C := hc.trans_le hcC
  let S : Set ℂ := Icc a b ×ℂ Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hgc : ContinuousOn Complex.Gamma S := fun z hz =>
    (GouGammaUniform.gamma_continuousAt (by linarith [hz.1.1])).continuousWithinAt
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hgc
  let K : ℝ := max 1 (max C (|M| * Real.exp (Real.pi / 2)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKC : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : |M| * Real.exp (Real.pi / 2) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by linarith, ?_⟩
  intro z hz0 hz1
  by_cases hy : 1 ≤ |z.im|
  · have hh := (hG ⟨hz0, hz1⟩ hy).2
    rw [Complex.re_add_im] at hh
    have hp : |z.im| ^ (z.re - 1 / 2) ≤ (1 + |z.im|) ^ 2 := by
      calc
        |z.im| ^ (z.re - 1 / 2) ≤ |z.im| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy (by linarith)
        _ = |z.im| ^ 2 := Real.rpow_two _
        _ ≤ (1 + |z.im|) ^ 2 := by gcongr; linarith [abs_nonneg z.im]
    calc
      ‖Complex.Gamma z‖ ≤ C * Real.exp (-(Real.pi / 2) * |z.im|) * |z.im| ^ (z.re - 1 / 2) := hh
      _ ≤ K * Real.exp (-(Real.pi / 2) * |z.im|) * (1 + |z.im|) ^ 2 := by gcongr
      _ = K * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |z.im|) := by ring
  · have hys : |z.im| ≤ 1 := (lt_of_not_ge hy).le
    have hzS : z ∈ S := ⟨⟨hz0, hz1⟩, abs_le.mp hys⟩
    have he1 : Real.exp (Real.pi / 2 * |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    have hm1 : ‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * |z.im|) ≤ K * (1 + |z.im|) ^ 2 := by
      calc
        ‖Complex.Gamma z‖ * Real.exp (Real.pi / 2 * |z.im|)
            ≤ |M| * Real.exp (Real.pi / 2) :=
          mul_le_mul ((hM z hzS).trans (le_abs_self M))
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity) (abs_nonneg _)
        _ ≤ K := hKM
        _ ≤ K * (1 + |z.im|) ^ 2 :=
          le_mul_of_one_le_right (by linarith) (by nlinarith [abs_nonneg z.im])
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-(Real.pi / 2) * |z.im|)).le
    rw [mul_assoc, he1, mul_one] at hm2
    exact hm2

theorem gamma_shifted_ratio_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ s a α : ℂ,
      s.re = 1 / 2 + η → 0 ≤ α.re → α.re ≤ 1 / 2 →
      1 / 8 ≤ a.re → a.re ≤ 7 / 8 → |a.im - s.im| ≤ 1 →
      ‖Complex.Gamma (s - α) / Complex.Gamma a‖ ≤
        K * (1 + |α.im|) * Real.exp (Real.pi / 2 * |α.im|) * (1 + |s.im|) ^ 2 := by
  obtain ⟨K1, hK1, hG1⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
  obtain ⟨K2, hK2, hG2⟩ := GouGammaUniform.gamma_weighted_bounds
  refine ⟨2 * K1 * K2 * Real.exp (Real.pi / 2), by positivity, ?_⟩
  intro s a α hs hα0 hα1 ha0 ha1 him
  have h1 := hG1 (s - α) (by simp only [Complex.sub_re, hs]; linarith)
    (by simp only [Complex.sub_re, hs]; linarith)
  have h2 := (hG2 a ha0 ha1).2
  have him_sa : (s - α).im = s.im - α.im := Complex.sub_im s α
  rw [him_sa] at h1
  have h2' : ‖(Complex.Gamma a)⁻¹‖ ≤ K2 * (1 + |a.im|) * Real.exp (Real.pi / 2 * |a.im|) := by
    have hh := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (Real.pi / 2 * |a.im|)).le
    have he : Real.exp (-(Real.pi / 2) * |a.im|) * Real.exp (Real.pi / 2 * |a.im|) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    rw [mul_assoc, he, mul_one] at hh
    exact hh
  have ha_im : |a.im| ≤ |s.im| + 1 := by
    have hh := abs_add_le s.im (a.im - s.im)
    have he : s.im + (a.im - s.im) = a.im := by ring
    rw [he] at hh
    linarith
  have hdiff : |a.im| - |s.im - α.im| ≤ 1 + |α.im| := by
    have h1a := abs_add_le (s.im - α.im) ((a.im - s.im) + α.im)
    have h2a := abs_add_le (a.im - s.im) α.im
    have he : (s.im - α.im) + ((a.im - s.im) + α.im) = a.im := by ring
    rw [he] at h1a
    linarith
  have hpoly1 : 1 + |s.im - α.im| ≤ (1 + |α.im|) * (1 + |s.im|) := by
    nlinarith [abs_sub s.im α.im, abs_nonneg s.im, abs_nonneg α.im]
  have hpoly2 : 1 + |a.im| ≤ 2 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
  have hexp : Real.exp (-(Real.pi / 2) * |s.im - α.im|) * Real.exp (Real.pi / 2 * |a.im|) ≤
      Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2 * |α.im|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  rw [div_eq_mul_inv, norm_mul]
  calc
    ‖Complex.Gamma (s - α)‖ * ‖(Complex.Gamma a)⁻¹‖
        ≤ (K1 * (1 + |s.im - α.im|) * Real.exp (-(Real.pi / 2) * |s.im - α.im|)) *
          (K2 * (1 + |a.im|) * Real.exp (Real.pi / 2 * |a.im|)) := by gcongr
    _ = K1 * K2 * (1 + |s.im - α.im|) * (1 + |a.im|) *
        (Real.exp (-(Real.pi / 2) * |s.im - α.im|) * Real.exp (Real.pi / 2 * |a.im|)) := by ring
    _ ≤ K1 * K2 * ((1 + |α.im|) * (1 + |s.im|)) * (2 * (1 + |s.im|)) *
        (Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2 * |α.im|)) := by gcongr
    _ = _ := by ring

theorem doubleMellin_shifted_decay {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖GouDoubleMellin.doubleMellin (s - α) (t - β)‖ ≤
        K * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) *
          Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|)) := by
  obtain ⟨K, hK, hG⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
  refine ⟨K ^ 2 * Real.exp 20, by positivity, ?_⟩
  intro s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hsa : η ≤ (s - α).re ∧ (s - α).re ≤ 1 / 2 + η := by
    simp only [Complex.sub_re, hs]; constructor <;> linarith
  have htb : η ≤ (t - β).re ∧ (t - β).re ≤ 1 / 2 + η := by
    simp only [Complex.sub_re, ht]; constructor <;> linarith
  have hβim : β.im = -α.im := by linarith
  have hsum_re : 0 ≤ ((s - α) + (t - β)).re := by
    simp only [Complex.add_re]; linarith [hsa.1, htb.1]
  have hsum_im : ((s - α) + (t - β)).im = s.im + t.im := by
    simp only [Complex.add_im, Complex.sub_im]; linarith
  rw [GouMellinUniform.doubleMellin_eq_mixing (by linarith [hsa.1]) (by linarith [htb.1]),
    norm_mul, norm_mul]
  have hGs := hG (s - α) hsa.1 hsa.2
  have hGt := hG (t - β) htb.1 htb.2
  have hJ := GouMellinUniform.mixing_bound hsum_re
  rw [Complex.sub_im] at hGs hGt
  rw [hβim, sub_neg_eq_add] at hGt
  rw [hsum_im] at hJ
  have hp1 : 1 + |s.im - α.im| ≤ (1 + |α.im|) * (1 + |s.im|) := by
    nlinarith [abs_sub s.im α.im, abs_nonneg s.im, abs_nonneg α.im]
  have hp2 : 1 + |t.im + α.im| ≤ (1 + |α.im|) * (1 + |t.im|) := by
    nlinarith [abs_add_le t.im α.im, abs_nonneg t.im, abs_nonneg α.im]
  have htri1 : |s.im| - |α.im| ≤ |s.im - α.im| := by
    have hh := abs_add_le (s.im - α.im) α.im
    have he : s.im - α.im + α.im = s.im := by ring
    rw [he] at hh; linarith
  have htri2 : |t.im| - |α.im| ≤ |t.im + α.im| := by
    have hh := abs_add_le (t.im + α.im) (-α.im)
    have he : t.im + α.im + -α.im = t.im := by ring
    rw [he, abs_neg] at hh; linarith
  have hexp : Real.exp (-(Real.pi / 2) * |s.im - α.im|) *
      Real.exp (-(Real.pi / 2) * |t.im + α.im|) * Real.exp (Real.pi / 6 * |s.im + t.im|) ≤
      Real.exp (Real.pi * |α.im|) * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [abs_add_le s.im t.im, Real.pi_pos]
  calc
    ‖Complex.Gamma (s - α)‖ * ‖Complex.Gamma (t - β)‖ * ‖GouMellinUniform.mixing ((s - α) + (t - β))‖
        ≤ (K * (1 + |s.im - α.im|) * Real.exp (-(Real.pi / 2) * |s.im - α.im|)) *
          (K * (1 + |t.im + α.im|) * Real.exp (-(Real.pi / 2) * |t.im + α.im|)) *
          (Real.exp 20 * Real.exp (Real.pi / 6 * |s.im + t.im|)) := by gcongr
    _ = K ^ 2 * Real.exp 20 * (1 + |s.im - α.im|) * (1 + |t.im + α.im|) *
        (Real.exp (-(Real.pi / 2) * |s.im - α.im|) *
          Real.exp (-(Real.pi / 2) * |t.im + α.im|) * Real.exp (Real.pi / 6 * |s.im + t.im|)) := by
        ring
    _ ≤ K ^ 2 * Real.exp 20 * ((1 + |α.im|) * (1 + |s.im|)) * ((1 + |α.im|) * (1 + |t.im|)) *
        (Real.exp (Real.pi * |α.im|) * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) := by gcongr
    _ = _ := by unfold xiWeight; ring

def betaFactor (α β : ℂ) : ℂ :=
  Complex.Gamma (1 - α) * Complex.Gamma (1 - β) / Complex.Gamma (2 - α - β)

theorem betaFactor_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ α β : ℂ,
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖betaFactor α β‖ ≤ K := by
  obtain ⟨K1, hK1, hG⟩ := gamma_strip_upper (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) (by norm_num)
  obtain ⟨B, hB, hP⟩ := GouExpEnvelope.polynomial_decay 1 (c := Real.pi / 2) (b := 1)
    (by linarith [Real.pi_gt_three])
  have hcomp : IsCompact (Icc (1 : ℝ) 2) := isCompact_Icc
  have hcont : ContinuousOn (fun x : ℝ => ‖Complex.Gamma (x : ℂ)‖) (Icc (1 : ℝ) 2) := by
    intro x hx
    exact ((GouGammaUniform.gamma_continuousAt (by simp; linarith [hx.1])).comp
      Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := hcomp.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hcont
  have hm_pos : 0 < ‖Complex.Gamma (x0 : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [hx0.1]))
  refine ⟨(K1 * B) ^ 2 / ‖Complex.Gamma (x0 : ℂ)‖, by positivity, ?_⟩
  intro α β hα0 hα1 hβ0 hβ1 him
  have hga (w : ℂ) (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1 / 2) :
      ‖Complex.Gamma (1 - w)‖ ≤ K1 * B := by
    have hg := hG (1 - w) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hg
    have hp := hP |w.im| (abs_nonneg w.im)
    simp only [pow_one, neg_one_mul] at hp
    have he1 : Real.exp (-|w.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w.im])
    calc
      ‖Complex.Gamma (1 - w)‖ ≤ K1 * ((1 + |w.im|) * Real.exp (-(Real.pi / 2) * |w.im|)) := by
        linarith
      _ ≤ K1 * (B * Real.exp (-|w.im|)) := mul_le_mul_of_nonneg_left hp hK1.le
      _ ≤ K1 * (B * 1) := by gcongr
      _ = K1 * B := by ring
  have hreal : (2 : ℂ) - α - β = (((2 - α.re - β.re : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp
    · simp; linarith
  have hden : ‖Complex.Gamma (x0 : ℂ)‖ ≤ ‖Complex.Gamma (2 - α - β)‖ := by
    rw [hreal]
    exact hmin ⟨by linarith, by linarith⟩
  unfold betaFactor
  rw [norm_div, norm_mul]
  calc
    ‖Complex.Gamma (1 - α)‖ * ‖Complex.Gamma (1 - β)‖ / ‖Complex.Gamma (2 - α - β)‖
        ≤ (K1 * B) * (K1 * B) / ‖Complex.Gamma (x0 : ℂ)‖ :=
      div_le_div₀ (by positivity) (mul_le_mul (hga α hα0 hα1) (hga β hβ0 hβ1)
        (norm_nonneg _) (by positivity)) hm_pos hden
    _ = _ := by ring

theorem principalPole_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ α : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 →
      ∀ N v : ℝ, 32 ≤ N → |v| ≤ 2 * Real.pi →
        ‖Complex.Gamma (1 - α) * (GouSmoothedBounds.scaled N v) ^ (-(1 - α))‖ ≤ K * N := by
  obtain ⟨K1, hK1, hG⟩ := gamma_strip_upper (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) (by norm_num)
  obtain ⟨B, hB, hP⟩ := GouExpEnvelope.polynomial_decay 1 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  refine ⟨K1 * B, by positivity, ?_⟩
  intro α hα0 hα1 N v hN hv
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  rw [GouMellinLaplace.scaled_power hN0, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hN0]
  have hre : (1 - α).re = 1 - α.re := by simp
  have him : |(1 - α).im| = |α.im| := by simp
  have hNpow : N ^ (1 - α).re ≤ N := by
    rw [hre]
    calc
      N ^ (1 - α.re) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hga := hG (1 - α) (by linarith) (by linarith)
  rw [him] at hga
  have hrate := GouLaplaceDecay.rate_power_bound hv (1 - α) (by linarith)
  rw [him] at hrate
  have he : Real.exp (-(Real.pi / 2) * |α.im|) * Real.exp (Real.pi / 6 * |α.im|) =
      Real.exp (-(Real.pi / 3) * |α.im|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := hP |α.im| (abs_nonneg α.im)
  simp only [pow_one, neg_one_mul] at hp
  have he1 : Real.exp (-|α.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg α.im])
  calc
    ‖Complex.Gamma (1 - α)‖ * (N ^ (1 - α).re * ‖GouLaplaceDecay.rate v ^ (-(1 - α))‖)
        ≤ (K1 * (1 + |α.im|) * Real.exp (-(Real.pi / 2) * |α.im|)) *
          (N * Real.exp (Real.pi / 6 * |α.im|)) := by gcongr
    _ = K1 * ((1 + |α.im|) * Real.exp (-(Real.pi / 3) * |α.im|)) * N := by
        rw [← he]; ring
    _ ≤ K1 * (B * Real.exp (-|α.im|)) * N := by gcongr
    _ ≤ K1 * (B * 1) * N := by gcongr
    _ = K1 * B * N := by ring

end
end GouComplexWeights

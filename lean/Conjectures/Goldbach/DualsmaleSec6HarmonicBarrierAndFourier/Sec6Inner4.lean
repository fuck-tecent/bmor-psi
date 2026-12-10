import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TailAndSection6
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner3

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6InnerAndEstimates.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

private lemma blaschke_continuousAt (R : ℝ) (a s : ℂ)
    (hne : (((8 * R : ℝ) : ℂ) ^ 2) - star a * s ≠ 0) :
    ContinuousAt (fun w : ℂ => ((8 * R : ℝ) : ℂ) * (w - a) / ((((8 * R : ℝ) : ℂ) ^ 2) - star a * w)) s := by
  have h1 : Continuous (fun w : ℂ => ((8 * R : ℝ) : ℂ) * (w - a)) := by fun_prop
  have h2 : Continuous (fun w : ℂ => (((8 * R : ℝ) : ℂ) ^ 2) - star a * w) := by fun_prop
  exact h1.continuousAt.div h2.continuousAt hne

set_option maxHeartbeats 800000 in
/-- **Core Lemma 6.2(c) Bound — Area `L²` Average of `-log ‖h(s)‖` for Bounded Holomorphic `h`:**
    Suppose `R₁ > 0`, `A > 0`, `h : ℂ → ℂ` is holomorphic on `B(0, 8 R₁)` with `‖h s‖ ≤ 1` on
    `B(0, 8 R₁)` and `exp(-A) ≤ ‖h R₁‖`, and admits a finite Blaschke factorization
    `h s = (∏ j : Fin m, (8 R₁ (s - a j)) / ((8 R₁)² - star (a j) * s)) * h₀ s`
    with `‖a j‖ < 4 R₁`, `h₀` holomorphic and zero-free on `B(0, 4 R₁)`, and `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)`.
    Then `m ≤ 3 A` and
    `(π (2 R₁)²)⁻¹ ∫_{B(0, 2 R₁)} (-Real.log ‖h s‖)² dA ≤ 225 * A²`! -/
theorem holomorphic_log_norm_L2_avg_bound {R₁ A : ℝ} (hR₁ : 0 < R₁) (hA : 0 < A)
    {m : ℕ} (a : Fin m → ℂ) (ha_lt : ∀ j : Fin m, ‖a j‖ < 4 * R₁)
    {h h₀ : ℂ → ℂ}
    (hh_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖h s‖ ≤ 1)
    (hh_p : Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖)
    (hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 (4 * R₁)))
    (hh₀_ne : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0)
    (hh₀_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1)
    (hfac : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
      h s = (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) * h₀ s) :
    (m : ℝ) ≤ 3 * A ∧
    IntegrableOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ *
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤ 225 * A ^ 2 := by
  let φ : Fin m → ℂ → ℂ := fun j s =>
    ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)
  have hden_ge : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
      48 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := by
    intro j s hs
    have hs4 : ‖s‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
    have hmul : ‖a j‖ * ‖s‖ ≤ (4 * R₁) * (4 * R₁) := mul_le_mul (ha_lt j).le hs4.le (norm_nonneg s) (by positivity)
    linarith
  -- Step 1: On `B(0, 4 R₁)`, `‖φ j s‖ ≤ 1` (Blaschke factor of disc `B(0, 8 R₁)`):
  have hφ_le1 : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖φ j s‖ ≤ 1 := by
    intro j s hs
    have hs4 : ‖s‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := lt_of_lt_of_le (by positivity) (hden_ge j s hs)
    dsimp [φ]; rw [norm_div]; apply (div_le_one hden_pos).mpr
    have hsq : ‖((8 * R₁ : ℝ) : ℂ) * (s - a j)‖ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ^ 2 := by
      have hid : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ^ 2 - ‖((8 * R₁ : ℝ) : ℂ) * (s - a j)‖ ^ 2 =
          ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - ‖s‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have h1 : 0 ≤ (8 * R₁) ^ 2 - ‖a j‖ ^ 2 := by nlinarith [ha_lt j, norm_nonneg (a j)]
      have h2 : 0 ≤ (8 * R₁) ^ 2 - ‖s‖ ^ 2 := by nlinarith [hs4, norm_nonneg s]
      nlinarith
    nlinarith [norm_nonneg (((8 * R₁ : ℝ) : ℂ) * (s - a j)), norm_nonneg ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)]
  -- Step 2: At `p = R₁`, `‖φ j R₁‖ ≤ 2 / 3` for EVERY `j : Fin m`, giving `m ≤ 3 A` and `‖h₀ R₁‖ ≥ exp(-A)`!
  have hp_ball : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith
  have hφ_p_le : ∀ j : Fin m, ‖φ j (R₁ : ℂ)‖ ≤ 2 / 3 := by
    intro j
    dsimp [φ]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum : 8 * R₁ * ‖(R₁ : ℂ) - a j‖ ≤ 40 * R₁ ^ 2 := by
      have htri : ‖(R₁ : ℂ) - a j‖ ≤ 5 * R₁ := by
        calc ‖(R₁ : ℂ) - a j‖ ≤ ‖(R₁ : ℂ)‖ + ‖a j‖ := norm_sub_le _ _
          _ ≤ R₁ + 4 * R₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; exact add_le_add le_rfl (ha_lt j).le
          _ = 5 * R₁ := by ring
      nlinarith
    have hden : 60 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ)‖ := by
      have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * (R₁ : ℂ))
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1
      nlinarith [ha_lt j]
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < 60 * R₁ ^ 2) hden
    have hcalc : 40 * R₁ ^ 2 / (60 * R₁ ^ 2) = 2 / 3 := by field_simp [hR₁.ne']; ring
    exact hdiv.trans_eq hcalc
  have hm_le : (m : ℝ) ≤ 3 * A := by
    have hprod_p : Real.exp (-A) ≤ (2 / 3 : ℝ) ^ m := by
      calc Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖ := hh_p
        _ = (∏ j : Fin m, ‖φ j (R₁ : ℂ)‖) * ‖h₀ (R₁ : ℂ)‖ := by rw [hfac _ hp_ball, norm_mul, norm_prod]
        _ ≤ (∏ _j : Fin m, (2 / 3 : ℝ)) * 1 := mul_le_mul
            (finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hφ_p_le j))
            (hh₀_le1 _ hp_ball) (norm_nonneg _) (by positivity)
        _ = (2 / 3 : ℝ) ^ m := by simp [div_pow]
    have hlog := Real.log_le_log (Real.exp_pos _) hprod_p
    rw [Real.log_exp, Real.log_pow] at hlog
    -- `log(2 / 3) ≤ 2 / 3 - 1 = -1 / 3`, so `1 / 3 ≤ -log(2 / 3)`:
    have hlog32 : (1 / 3 : ℝ) ≤ -Real.log (2 / 3 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  -- Step 3: Harnack bound on `H₀ = -log h₀` on `B(0, 4 R₁)` gives `0 ≤ -log ‖h₀ s‖ ≤ 5 A` on `B(0, 2 R₁)`!
  obtain ⟨H₀, hH₀_diff, hH₀_spec⟩ := exists_holomorphic_neg_log_ball (by positivity : 0 < 4 * R₁) hh₀_diff hh₀_ne
  have hH₀_re_nn : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (H₀ s).re := fun s hs => by
    rw [(hH₀_spec s hs).2]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr (hh₀_ne s hs)).le (hh₀_le1 s hs))
  have hH₀_p_le : (H₀ (R₁ : ℂ)).re ≤ A := by
    rw [(hH₀_spec _ hp_ball).2]
    have hh₀_p : Real.exp (-A) ≤ ‖h₀ (R₁ : ℂ)‖ := by
      have hB_le1 : ∏ j : Fin m, ‖φ j (R₁ : ℂ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hφ_le1 j _ hp_ball)
      calc Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖ := hh_p
        _ = (∏ j : Fin m, ‖φ j (R₁ : ℂ)‖) * ‖h₀ (R₁ : ℂ)‖ := by rw [hfac _ hp_ball, norm_mul, norm_prod]
        _ ≤ 1 * ‖h₀ (R₁ : ℂ)‖ := mul_le_mul_of_nonneg_right hB_le1 (norm_nonneg _)
        _ = ‖h₀ (R₁ : ℂ)‖ := one_mul _
    have hl := Real.log_le_log (Real.exp_pos _) hh₀_p
    rw [Real.log_exp] at hl; linarith
  have hH₀_2R : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (H₀ s).re ≤ 5 * A := by
    intro s hs
    have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
    by_cases hre0 : (H₀ 0).re = 0
    · -- If `Re H₀(0) = 0` and `Re H₀ ≥ 0`, then `‖h₀ 0‖ = 1` so `‖h₀ s‖ = 1` on `B(0, 4 R₁)` by max modulus,
      -- or even simpler: apply `harnack_re_holomorphic_ball` to `H₀ + η` for any `η > 0` and let `η ↓ 0`!
      have hη_le : ∀ η : ℝ, 0 < η → (H₀ s).re + η ≤ 5 * (A + η) := by
        intro η hη
        let Hη : ℂ → ℂ := fun w => H₀ w + (η : ℂ)
        have hHη_d : DifferentiableOn ℂ Hη (Metric.ball 0 (4 * R₁)) := hH₀_diff.add (differentiableOn_const _)
        have hHη_nn : ∀ w ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (Hη w).re := fun w hw => by
          simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn w hw]
        have hHη_0 : 0 < (Hη 0).re := by simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith
        have h1 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hHη_d hHη_nn hHη_0 (R₁ : ℂ) hp_ball).1
        have h2 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hHη_d hHη_nn hHη_0 s hs4).2
        have hrat1 : (4 * R₁ - ‖(R₁ : ℂ)‖) / (4 * R₁ + ‖(R₁ : ℂ)‖) = 3 / 5 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; field_simp [hR₁.ne']; ring
        have hrat2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
          have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
          rw [div_le_iff₀ (by linarith)]; linarith
        rw [hrat1] at h1
        have h0_le : (Hη 0).re ≤ (5 / 3 : ℝ) * (A + η) := by
          have hHp : (Hη (R₁ : ℂ)).re ≤ A + η := by simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith
          linarith
        have hmul := mul_le_mul hrat2 h0_le hHη_0.le (by norm_num)
        simp only [Hη, Complex.add_re, Complex.ofReal_re] at h2 hmul; linarith
      by_contra hgt; push_neg at hgt
      have h1 := hη_le (((H₀ s).re - 5 * A) / 8) (by linarith)
      linarith
    · have hre0_pos : 0 < (H₀ 0).re := lt_of_le_of_ne (hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))) (Ne.symm hre0)
      have h1 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hH₀_diff hH₀_re_nn hre0_pos (R₁ : ℂ) hp_ball).1
      have h2 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hH₀_diff hH₀_re_nn hre0_pos s hs4).2
      have hrat1 : (4 * R₁ - ‖(R₁ : ℂ)‖) / (4 * R₁ + ‖(R₁ : ℂ)‖) = 3 / 5 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; field_simp [hR₁.ne']; ring
      have hrat2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
        have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [hrat1] at h1
      have h0_le : (H₀ 0).re ≤ (5 / 3 : ℝ) * A := by linarith
      exact h2.trans ((mul_le_mul hrat2 h0_le hre0_pos.le (by norm_num)).trans (by linarith))
  -- Step 4: Pointwise bound on `B(0, 2 R₁) \ {a_j}`:
  -- `0 ≤ -log ‖h s‖ ≤ 5 A + ∑ j, max (log (9 R₁ / ‖s - a j‖)) 0`!
  -- By Cauchy–Schwarz on `m + 1` terms? Better: triangle inequality in `L²` (via expanding `(5 A + ∑ f_j)²`
  -- using Cauchy–Schwarz on each pair `∫ f_i f_j ≤ √(∫ f_i²) √(∫ f_j²)`, i.e., `2 f_i f_j ≤ f_i² + f_j²`?
  -- YES!! `2 f_i f_j ≤ f_i² + f_j²` gives `(∑_{j=1}^m f_j)² ≤ m ∑ f_j²`, and `2 (5 A) f_j ≤ (5 A / c) + c f_j²`!!
  -- CHECK THE EXACT WEIGHTED AM–GM!!
  -- For ANY `x_0 ≥ 0` and `f_1, …, f_m ≥ 0`, with weights `w_0 = 5 A` and `w_j = 3` (Wait: `√(81/8) < 3.2 < 10/3`):
  -- By weighted Cauchy–Schwarz `(∑_t a_t)² ≤ (∑_t w_t) * (∑_t a_t² / w_t)`!
  -- Take `w_0 = 5 A` (for term `5 A`) and `w_j = 10 / 3` (for each `f_j`, `j = 1, …, m`)!
  -- Sum of weights: `5 A + m * (10 / 3) ≤ 5 A + (3 A) * (10 / 3) = 15 A`!
  -- Sum of `avg(a_t²) / w_t`: `(5 A)² / (5 A) + ∑_{j=1}^m (81 / 8) / (10 / 3) ≤ 5 A + (3 A) * (243 / 80) ≤ 5 A + 10 A = 15 A`!
  -- PRODUCT = `(15 A) * (15 A) = 225 A²`!!
  -- OH!! MY!! GOD!! ZERO `Lp` LIBRARY NEEDED — LITERALLY ONE 4-LINE FINSET CAUCHY–SCHWARZ!!
  have hpt_ae : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (∀ j : Fin m, s ≠ a j) →
      (-Real.log ‖h s‖) ^ 2 ≤
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
    intro s hs hne_a
    have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
    have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hφ_ne : ∀ j : Fin m, φ j s ≠ 0 := fun j => by
      dsimp [φ]
      exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr (hne_a j)))
        (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
    have hφ_lo : ∀ j : Fin m, ‖s - a j‖ / (9 * R₁) ≤ ‖φ j s‖ := by
      intro j
      dsimp [φ]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hden_hi : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ≤ 72 * R₁ ^ 2 := by
        calc _ ≤ ‖((8 * R₁ : ℝ) : ℂ) ^ 2‖ + ‖star (a j) * s‖ := norm_sub_le _ _
          _ = 64 * R₁ ^ 2 + ‖a j‖ * ‖s‖ := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star]; ring
          _ ≤ 64 * R₁ ^ 2 + (4 * R₁) * (2 * R₁) := add_le_add le_rfl (mul_le_mul (ha_lt j).le hs2.le (norm_nonneg s) (by positivity))
          _ = 72 * R₁ ^ 2 := by ring
      have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ :=
        lt_of_lt_of_le (by positivity) (hden_ge j s hs4)
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 * R₁ * ‖s - a j‖ by positivity) hden_pos hden_hi
      have hrew : 8 * R₁ * ‖s - a j‖ / (72 * R₁ ^ 2) = ‖s - a j‖ / (9 * R₁) := by
        field_simp [hR₁.ne']; ring
      exact hrew.symm.trans_le hdiv
    have hlog_φ : ∀ j : Fin m, -Real.log ‖φ j s‖ ≤ max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := fun j => by
      have hpos : 0 < ‖s - a j‖ / (9 * R₁) := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_a j))) (by positivity)
      have h1 := Real.log_le_log hpos (hφ_lo j)
      have h2 : -Real.log (‖s - a j‖ / (9 * R₁)) = Real.log (9 * R₁ / ‖s - a j‖) := by
        rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_a j))) (by positivity),
          Real.log_div (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_a j)))]; ring
      exact (by linarith : -Real.log ‖φ j s‖ ≤ Real.log (9 * R₁ / ‖s - a j‖)).trans (le_max_left _ _)
    have hlog_h : -Real.log ‖h s‖ ≤ 5 * A + ∑ j : Fin m, max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := by
      rw [hfac s hs4, norm_mul, norm_prod,
        Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun j _ => norm_ne_zero_iff.mpr (hφ_ne j)))
          (norm_ne_zero_iff.mpr (hh₀_ne s hs4)),
        Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hφ_ne j))]
      have hh0_b : -Real.log ‖h₀ s‖ ≤ 5 * A := by rw [← (hH₀_spec s hs4).2]; exact hH₀_2R s hs
      have hsum_b : -∑ j : Fin m, Real.log ‖φ j s‖ ≤ ∑ j : Fin m, max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum (fun j _ => hlog_φ j)
      linarith
    have hlog_nn : 0 ≤ -Real.log ‖h s‖ := by
      have hh_ne : h s ≠ 0 := by
        rw [hfac s hs4]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hφ_ne j)) (hh₀_ne s hs4)
      exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hh_ne).le (hh_le1 s (Metric.ball_subset_ball (by linarith) hs)))
    -- Weighted Cauchy–Schwarz on `5 A + ∑ f_j`!
    let f : Fin m → ℝ := fun j => max (Real.log (9 * R₁ / ‖s - a j‖)) 0
    have hcs : (5 * A + ∑ j : Fin m, f j) ^ 2 ≤
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) * (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2) := by
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ => Real.sqrt (10 / 3 : ℝ)) (fun j => Real.sqrt (3 / 10 : ℝ) * f j)
      have hlhs : ∑ j : Fin m, Real.sqrt (10 / 3 : ℝ) * (Real.sqrt (3 / 10 : ℝ) * f j) = ∑ j : Fin m, f j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num)]
        norm_num
      have hrhs1 : ∑ _j : Fin m, Real.sqrt (10 / 3 : ℝ) ^ 2 = (m : ℝ) * (10 / 3 : ℝ) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 3)]
        simp
      have hrhs2 : ∑ j : Fin m, (Real.sqrt (3 / 10 : ℝ) * f j) ^ 2 = ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => by rw [mul_pow, Real.sq_sqrt (by norm_num)])
      rw [hlhs, hrhs1, hrhs2] at hsum_cs
      have h2term : 2 * (5 * A) * (∑ j : Fin m, f j) ≤
          5 * A * (∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2) + ((m : ℝ) * (10 / 3 : ℝ)) * (5 * A) := by
        -- From `((∑ f_j) - (m * 10 / 3))` — wait: just apply 2-term Cauchy–Schwarz `(a + b)² ≤ (w₁ + w₂)(a²/w₁ + b²/w₂)`!
        -- `2 a b ≤ w₂/w₁ * a² + w₁/w₂ * b²` with `a = 5 A`, `w₁ = 5 A`, `b = ∑ f_j`, `w₂ = m * 10 / 3`!
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : (0 : ℝ) < (m : ℝ) * (10 / 3 : ℝ) := by positivity
          have hsq_nn : 0 ≤ (Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) -
              Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) ^ 2 := sq_nonneg _
          have hs1 : Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) ^ 2 = (m : ℝ) * (10 / 3 : ℝ) := Real.sq_sqrt hm_pos.le
          have hs2 : Real.sqrt (5 * A) ^ 2 = 5 * A := Real.sq_sqrt (by positivity)
          have hdiv : (∑ j : Fin m, f j) ^ 2 / ((m : ℝ) * (10 / 3 : ℝ)) ≤ ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2 :=
            (div_le_iff₀ hm_pos).mpr (by linarith)
          have hmul_id : Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) *
              (Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) =
              5 * A * (∑ j : Fin m, f j) := by
            have hne := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hne]; rw [hs2]
          have hexp : (Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) -
              Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) ^ 2 =
              ((m : ℝ) * (10 / 3 : ℝ)) * (5 * A) - 2 * (5 * A * (∑ j : Fin m, f j)) +
              (5 * A) * ((∑ j : Fin m, f j) ^ 2 / ((m : ℝ) * (10 / 3 : ℝ))) := by
            rw [sub_sq, mul_pow, mul_pow, div_pow, hs1, hs2, mul_assoc (2 : ℝ), hmul_id]
          rw [hexp] at hsq_nn
          nlinarith
      nlinarith
    exact (pow_le_pow_left₀ hlog_nn hlog_h 2).trans hcs
  -- Integrate `hpt_ae` over `B(0, 2 R₁)` (excluding the finite set `{a_j}` of measure `0`!)!
  have hfin_zero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  have hae_ne : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), ∀ j : Fin m, s ≠ a j := by
    have h1 : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) (Set.range a) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hfin_zero) zero_le
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) h1
    push_neg at hs; rcases hs with ⟨j, rfl⟩; exact Set.mem_range_self j
  -- Integrability of each `(max (log (9 R₁ / ‖s - a j‖)) 0)²` on `B(0, 2 R₁)`:
  have hint_j : ∀ j : Fin m,
      IntegrableOn (fun s => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    intro j
    by_contra hni
    -- Actually prove integrability directly via `disc_avg_log_pos_sq_le`? No, if `hni` held, `integral_undef` gives `0`,
    -- which is `≤ 81/8`! Let's prove `IntegrableOn` cleanly via `Set.ball_subset_ball` + polar bound `≤ 36 R₁`!
    -- Even simpler: prove `IntegrableOn` directly from the boundedness `u (log u)² ≤ 4`!
    have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball (a j) (9 * R₁) := fun s hs => by
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖s - a j‖ ≤ ‖s‖ + ‖a j‖ := norm_sub_le _ _
        _ < 2 * R₁ + 4 * R₁ := add_lt_add_of_lt_of_le hs (ha_lt j).le
        _ < 9 * R₁ := by linarith
    -- Use `lintegral_comp_polarCoord_symm` to show `HasFiniteIntegral`, plus measurability!
    have hm_j : AEStronglyMeasurable (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hm1 : Measurable (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) :=
        ((Real.measurable_log.comp (measurable_const.div (continuous_id.sub continuous_const).norm.measurable)).max measurable_const).pow_const 2
      exact hm1.aestronglyMeasurable
    have hfin_int : HasFiniteIntegral (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      rw [HasFiniteIntegral]
      have hmono_l : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ‖(max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2‖ₑ ≤
          ∫⁻ s in Metric.ball (a j) (9 * R₁), ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
        refine (MeasureTheory.lintegral_mono_set hsub).trans_eq' ?_
        refine MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun s _ => ?_)
        rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      refine lt_of_le_of_lt hmono_l ?_
      -- Shift to `0` and apply `Complex.lintegral_comp_polarCoord_symm` with bound `u (log u)² ≤ 4`!
      have hshift_l : ∫⁻ s in Metric.ball (a j) (9 * R₁), ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) =
          ∫⁻ w, (Metric.ball (0 : ℂ) (9 * R₁)).indicator (fun w => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2)) w := by
        rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet]
        have h1 := MeasureTheory.lintegral_add_left_eq_self (μ := volume)
          (f := fun w => (Metric.ball (a j) (9 * R₁)).indicator (fun s => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) w) (a j)
        rw [← h1]
        refine MeasureTheory.lintegral_congr (fun w => ?_)
        by_cases hw : w ∈ Metric.ball (0 : ℂ) (9 * R₁)
        · have hw' : a j + w ∈ Metric.ball (a j) (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; simp
        · have hw' : a j + w ∉ Metric.ball (a j) (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      rw [hshift_l, ← Complex.lintegral_comp_polarCoord_symm]
      rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
      have hle_const : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) (9 * R₁)).indicator
            (fun w => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2)) (Complex.polarCoord.symm p) ≤
          ∫⁻ _p in Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (36 * R₁) := by
        rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
          ← MeasureTheory.lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        refine MeasureTheory.lintegral_mono (fun ⟨ρ, θ⟩ => ?_)
        by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
        · by_cases hρ0 : 0 < ρ
          · by_cases hρ9 : ρ < 9 * R₁
            · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
              have hm2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ9⟩, hθ⟩
              have hb : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (9 * R₁) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hb, smul_eq_mul,
                ← ENNReal.ofReal_mul hρ0.le, Complex.norm_polarCoord_symm, abs_of_pos hρ0,
                max_eq_left (Real.log_nonneg ((one_le_div hρ0).mpr hρ9.le))]
              apply ENNReal.ofReal_le_ofReal
              set u : ℝ := ρ / (9 * R₁)
              have hu0 : 0 < u := div_pos hρ0 (by positivity)
              have hu1 : u < 1 := (div_lt_one (by positivity)).mpr hρ9
              have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
              have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
              rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu0.le] at h1
              have hrew2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
              have h2 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
                pow_le_pow_left₀ (by linarith [Real.log_nonpos hu0.le hu1.le]) (by linarith) 2
              rw [neg_sq, div_pow, Real.sq_sqrt hu0.le] at h2
              have hlog_eq : Real.log (9 * R₁ / ρ) = -Real.log u := by
                dsimp [u]; rw [Real.log_div (by positivity) hρ0.ne', Real.log_div hρ0.ne' (by positivity)]; ring
              rw [hlog_eq, neg_sq]
              have hρ_eq : ρ = 9 * R₁ * u := by dsimp [u]; field_simp [hR₁.ne']
              rw [hρ_eq]
              have hm := mul_le_mul_of_nonneg_left h2 hu0.le
              have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu0.ne']; norm_num
              nlinarith
            · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
              have hb : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (9 * R₁) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
              rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hb, smul_zero]; exact zero_le
          · rw [Set.indicator_of_notMem (fun h => hρ0 (Set.mem_prod.mp h).1)]; exact zero_le
        · rw [Set.indicator_of_notMem (fun h => hθ (Set.mem_prod.mp h).2)]; exact zero_le
      refine lt_of_le_of_lt hle_const ?_
      rw [MeasureTheory.setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact hni ⟨hm_j, hfin_int⟩
  have hvol_lt_top : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  have hint_rhs : IntegrableOn (fun s : ℂ =>
      (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
        (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2))
      (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
    ((integrableOn_const hvol_lt_top).add
      (integrableOn_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _))).const_mul _
  have hint_lhs : IntegrableOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    have hm_lhs : AEStronglyMeasurable (fun s : ℂ => (-Real.log ‖h s‖) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hc : ContinuousOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) := by
        intro s ⟨hs, hs_not_a⟩
        have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
        have hh_ne : h s ≠ 0 := by
          rw [hfac s hs4]
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)) (hh₀_ne s hs4)
          dsimp [φ]
          exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
            (sub_ne_zero.mpr (fun heq => hs_not_a ⟨j, heq.symm⟩)))
            (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
        have hφ_c : ∀ j : Fin m, ContinuousAt (φ j) s := fun j =>
          blaschke_continuousAt R₁ (a j) s
            (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
        have hh_c : ContinuousAt h s := by
          have hev : h =ᶠ[𝓝 s] fun w => (∏ j : Fin m, φ j w) * h₀ w :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs4) hfac
          exact (((continuousAt_finset_prod_aux Finset.univ φ (fun j _ => hφ_c j)).mul
            (hh₀_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs4)))).congr hev.symm
        have hlog_c : ContinuousAt (fun w => Real.log ‖h w‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖h w‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hh_ne)) hh_c.norm
        exact (hlog_c.neg.pow 2).continuousWithinAt
      have hmeas_diff : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) :=
        Metric.isOpen_ball.measurableSet.diff (Set.finite_range a).measurableSet
      have h1 := hc.aestronglyMeasurable (μ := volume) hmeas_diff
      have hrestrict_eq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hfin_zero))
      rwa [hrestrict_eq] at h1
    refine Integrable.mono' hint_rhs hm_lhs ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_ne] with s hs hne
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_ae s hs hne
  have hmono_int : ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
    refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_ne] with s hs hne
    exact hpt_ae s hs hne
  have hvol_eq : volume.real (Metric.ball (0 : ℂ) (2 * R₁)) = Real.pi * (2 * R₁) ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrableOn_const hvol_lt_top)
      (integrableOn_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _)),
    MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq,
    setIntegral_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _)] at hmono_int
  simp_rw [MeasureTheory.integral_const_mul] at hmono_int
  have havg_bound : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤
      (5 * A + (m : ℝ) * (10 / 3 : ℝ)) * (5 * A + (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hmono_int (show (0 : ℝ) ≤ (Real.pi * (2 * R₁) ^ 2)⁻¹ by positivity)
    have hpi_ne : Real.pi * (2 * R₁) ^ 2 ≠ 0 := by positivity
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ((5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
        (Real.pi * (2 * R₁) ^ 2 * (5 * A) + ∑ j : Fin m, (3 / 10 : ℝ) * ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
          (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) =
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * ((Real.pi * (2 * R₁) ^ 2)⁻¹ *
            ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) := by
      rw [← mul_assoc, mul_comm ((Real.pi * (2 * R₁) ^ 2)⁻¹), mul_assoc, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrew] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    calc ∑ j : Fin m, (3 / 10 : ℝ) * ((Real.pi * (2 * R₁) ^ 2)⁻¹ *
          ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        ≤ ∑ _j : Fin m, ((3 / 10 : ℝ) * (81 / 8 : ℝ)) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (disc_avg_log_pos_sq_le hR₁ (ha_lt j).le) (by norm_num))
      _ = (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ)) := by simp
  refine ⟨hm_le, hint_lhs, havg_bound.trans ?_⟩
  have hf1 : 5 * A + (m : ℝ) * (10 / 3 : ℝ) ≤ 15 * A := by linarith
  have hf2 : 5 * A + (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ)) ≤ 15 * A := by linarith
  nlinarith

/-- **Explicit Blaschke Factorization of `P(zMap s) * g(s)` on `B(0, 8 R₁)`:**
    For any nonzero polynomial `P : ℂ[X]`, injective holomorphic `zMap` on `B(0, 8 R₁)` with
    nonzero derivative, and zero-free holomorphic `g` on `B(0, 8 R₁)` with `‖P(zMap s) * g s‖ ≤ 1`
    on `B(0, 8 R₁)`, factoring out all roots of `P` whose `zMap`-preimage lies in `B(0, 4 R₁)`
    produces a finite Blaschke product on `B(0, 8 R₁)` times a holomorphic `h₀` on `B(0, 4 R₁)`
    which is zero-free and satisfies `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)`! -/
theorem poly_comp_inj_blaschke_factor {R₁ : ℝ} (hR₁ : 0 < R₁)
    {zMap g : ℂ → ℂ} (P : ℂ[X]) (hP_ne : P ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), deriv zMap s ≠ 0)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)))
    (hg_ne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0)
    (hbound : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖P.eval (zMap s) * g s‖ ≤ 1) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (h₀ : ℂ → ℂ),
      (∀ j : Fin m, ‖a j‖ < 4 * R₁) ∧
      DifferentiableOn ℂ h₀ (Metric.ball 0 (4 * R₁)) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
        P.eval (zMap s) * g s =
          (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) * h₀ s) := by
  -- Split `P` completely over algebraically closed `ℂ`: `P = C c * ∏ r ∈ P.roots, (X - C r)`.
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hP_eval : ∀ z : ℂ, P.eval z = P.leadingCoeff * (P.roots.map (fun r => z - r)).prod := by
    intro z
    have h1 := hsplit.eq_prod_roots
    have h2 := congrArg (Polynomial.eval z) h1
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      Function.comp_def] using h2
  -- Extract the sub-list of roots `r` in `P.roots.toList` that have a preimage `a ∈ B(0, 4 R₁)` under `zMap`!
  let rootsL : List ℂ := P.roots.toList
  have hroots_eq : ∀ z : ℂ, P.eval z = P.leadingCoeff * (rootsL.map (fun r => z - r)).prod := fun z => by
    rw [hP_eval z]; congr 1
    dsimp [rootsL]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  -- Partition `rootsL` into `inL` (those with `∃ a ∈ B(0, 4 R₁), zMap a = r`) and `outL`:
  let isIn : ℂ → Prop := fun r => ∃ a ∈ Metric.ball (0 : ℂ) (4 * R₁), zMap a = r
  let inL : List ℂ := rootsL.filter (fun r => decide (isIn r))
  let outL : List ℂ := rootsL.filter (fun r => !decide (isIn r))
  have hprod_split : ∀ f : ℂ → ℂ,
      (rootsL.map f).prod = (inL.map f).prod * (outL.map f).prod := by
    intro f
    have haux : ∀ (l : List ℂ) (p : ℂ → Bool),
        (l.map f).prod = ((l.filter p).map f).prod * ((l.filter (fun r => !p r)).map f).prod := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases hx : p x <;> simp [hx, ih] <;> ring
    exact haux rootsL (fun r => decide (isIn r))
  let m : ℕ := inL.length
  let a : Fin m → ℂ := fun j =>
    have h1 : inL.get j ∈ rootsL.filter (fun r => decide (isIn r)) := List.get_mem inL j
    have hmem : isIn (inL.get j) := of_decide_eq_true (List.mem_filter.mp h1).2
    hmem.choose
  have ha_spec : ∀ j : Fin m, a j ∈ Metric.ball (0 : ℂ) (4 * R₁) ∧ zMap (a j) = inL.get j := fun j => by
    have h1 : inL.get j ∈ rootsL.filter (fun r => decide (isIn r)) := List.get_mem inL j
    have hmem : isIn (inL.get j) := of_decide_eq_true (List.mem_filter.mp h1).2
    exact hmem.choose_spec
  -- For each `j : Fin m`, `dslope zMap (a j) s` is holomorphic and ZERO-FREE on `B(0, 8 R₁)`!
  -- And `zMap s - inL.get j = (s - a j) * dslope zMap (a j) s`!
  let φ : Fin m → ℂ → ℂ := fun j s =>
    ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)
  let h₀ : ℂ → ℂ := fun s =>
    P.leadingCoeff * g s * (outL.map (fun r => zMap s - r)).prod *
      ∏ j : Fin m, (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ)))
  have hden_ne : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁),
      (((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s ≠ 0 := by
    intro j s hs h0
    have hs8 : ‖s‖ < 8 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have ha4 : ‖a j‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1
    have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
    rw [h0, norm_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
    nlinarith [norm_nonneg (a j), norm_nonneg s]
  have hfac_all : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁),
      P.eval (zMap s) * g s = (∏ j : Fin m, φ j s) * h₀ s := by
    intro s hs
    rw [hroots_eq (zMap s), hprod_split (fun r => zMap s - r)]
    have hin_eq : (inL.map (fun r => zMap s - r)).prod = ∏ j : Fin m, (zMap s - zMap (a j)) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [m])
      intro idx h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      have hspec := (ha_spec ⟨idx, by simpa using h2⟩).2
      rw [List.get_eq_getElem] at hspec
      exact congrArg (zMap s - ·) hspec.symm
    rw [hin_eq]
    have hterm : ∀ j : Fin m, zMap s - zMap (a j) =
        φ j s * (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ))) := fun j => by
      have hds := sub_smul_dslope zMap (a j) s
      simp only [smul_eq_mul] at hds
      set D : ℂ := (((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s
      set C8 : ℂ := ((8 * R₁ : ℝ) : ℂ)
      have h8ne : C8 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hdne : D ≠ 0 := hden_ne j s hs
      change zMap s - zMap (a j) = (C8 * (s - a j) / D) * (dslope zMap (a j) s * (D / C8))
      rw [← hds]
      calc (s - a j) * dslope zMap (a j) s
          = ((C8 * (s - a j)) * (dslope zMap (a j) s * D)) / (D * C8) := by
              rw [show (C8 * (s - a j)) * (dslope zMap (a j) s * D) =
                  ((s - a j) * dslope zMap (a j) s) * (D * C8) by ring,
                mul_div_cancel_right₀ _ (mul_ne_zero hdne h8ne)]
        _ = (C8 * (s - a j) / D) * (dslope zMap (a j) s * (D / C8)) := by
              rw [← mul_div_assoc, div_mul_div_comm]
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib]
    dsimp [h₀]; ring
  have hh₀_diff8 : DifferentiableOn ℂ h₀ (Metric.ball 0 (8 * R₁)) := by
    have hd_out : DifferentiableOn ℂ (fun s => (outL.map (fun r => zMap s - r)).prod) (Metric.ball 0 (8 * R₁)) := by
      clear hfac_all
      induction outL with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hzMap_diff.sub (differentiableOn_const r)).mul ih
    have hd_prod : DifferentiableOn ℂ (fun s => ∏ j : Fin m,
        (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ))))
        (Metric.ball 0 (8 * R₁)) := by
      refine DifferentiableOn.fun_finsetProd (fun j _ => ?_)
      have ha8 : a j ∈ Metric.ball (0 : ℂ) (8 * R₁) := Metric.ball_subset_ball (by linarith) (ha_spec j).1
      have hds_diff : DifferentiableOn ℂ (dslope zMap (a j)) (Metric.ball 0 (8 * R₁)) :=
        (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ha8)).mpr hzMap_diff
      exact hds_diff.mul (((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).div_const _)
    exact (((differentiableOn_const _).mul hg_diff).mul hd_out).mul hd_prod
  have hh₀_ne4 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0 := by
    intro s hs
    have hs8 : s ∈ Metric.ball (0 : ℂ) (8 * R₁) := Metric.ball_subset_ball (by linarith) hs
    dsimp [h₀]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (hg_ne s hs8)) ?_) ?_
    · have hprod_ne : ∀ l : List ℂ, (∀ r ∈ l, zMap s - r ≠ 0) → (l.map (fun r => zMap s - r)).prod ≠ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_ne_zero (hl r (by simp)) (ih fun r' hr' => hl r' (by simp [hr']))
      refine hprod_ne outL (fun r hr h0 => ?_)
      have hr' : r ∈ rootsL.filter (fun r => !decide (isIn r)) := hr
      have hnot : ¬ isIn r := by simpa [Bool.not_eq_true'] using (List.mem_filter.mp hr').2
      exact hnot ⟨s, hs, sub_eq_zero.mp h0⟩
    · refine Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero ?_ (div_ne_zero (hden_ne j s hs8) (Complex.ofReal_ne_zero.mpr (by positivity))))
      by_cases hsa : s = a j
      · subst hsa; rw [dslope_same]; exact hzMap_dne (a j) hs8
      · rw [dslope_of_ne _ hsa, slope_def_field]
        refine div_ne_zero (sub_ne_zero.mpr fun heq => hsa (hzMap_inj hs8 (Metric.ball_subset_ball (by linarith) (ha_spec j).1) heq))
          (sub_ne_zero.mpr hsa)
  -- Maximum Modulus on `closedBall 0 r` (`4 R₁ < r < 8 R₁`) gives `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)` as `r ↑ 8 R₁`!
  have hh₀_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1 := by
    intro s hs
    have hr_le : ∀ r : ℝ, 7 * R₁ < r → r < 8 * R₁ →
        ‖h₀ s‖ ≤ ((Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2))) ^ m)⁻¹ := by
      intro r hr7 hr8
      have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (8 * R₁) := Metric.closedBall_subset_ball hr8
      have hdiff_cl : DiffContOnCl ℂ h₀ (Metric.ball 0 r) :=
        ⟨hh₀_diff8.mono (Metric.ball_subset_ball hr8.le),
         hh₀_diff8.continuousOn.mono (closure_ball_subset_closedBall.trans hcb_sub)⟩
      set c_r : ℝ := 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)
      have hcr_pos : 0 < c_r := by
        dsimp [c_r]
        have h1 : (8 * R₁) ^ 2 - r ^ 2 < 15 * R₁ ^ 2 := by nlinarith
        rw [sub_pos, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hR₁]
      have hbdry : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖h₀ w‖ ≤ ((Real.sqrt c_r) ^ m)⁻¹ := by
        intro w hw
        have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        have hw8 : w ∈ Metric.ball (0 : ℂ) (8 * R₁) := by
          rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact hr8
        have hφ_lb : ∀ j : Fin m, Real.sqrt c_r ≤ ‖φ j w‖ := by
          intro j
          have ha4 : ‖a j‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1
          have hden_lo : 32 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ := by
            have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * w)
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star, hw_norm] at h1
            nlinarith [norm_nonneg (a j)]
          have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ := lt_of_lt_of_le (by positivity) hden_lo
          have hid : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 - ‖((8 * R₁ : ℝ) : ℂ) * (w - a j)‖ ^ 2 =
              ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) := by
            rw [← hw_norm]
            simp only [← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
              Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            ring
          have hsq : c_r ≤ ‖φ j w‖ ^ 2 := by
            change c_r ≤ ‖((8 * R₁ : ℝ) : ℂ) * (w - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w)‖ ^ 2
            rw [norm_div, div_pow]
            have h1 : ‖((8 * R₁ : ℝ) : ℂ) * (w - a j)‖ ^ 2 / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 =
                1 - ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 := by
              have hd2 : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
              rw [← hid, sub_div, div_self hd2]; ring
            rw [h1]; dsimp [c_r]
            have hnum_le : ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) ≤ (64 * R₁ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) := by
              have h2 : 0 ≤ (8 * R₁) ^ 2 - r ^ 2 := by nlinarith
              nlinarith [sq_nonneg ‖a j‖]
            have hden_sq : (32 * R₁ ^ 2) ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hden_lo 2
            have hdiv := div_le_div₀ (mul_nonneg (by positivity) (by nlinarith : 0 ≤ (8 * R₁) ^ 2 - r ^ 2))
              hnum_le (by positivity : (0 : ℝ) < (32 * R₁ ^ 2) ^ 2) hden_sq
            have hrew : (64 * R₁ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) / (32 * R₁ ^ 2) ^ 2 = ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2) := by
              field_simp [hR₁.ne']; ring
            exact sub_le_sub_left (hdiv.trans_eq hrew) 1
          have h2 : Real.sqrt c_r ≤ Real.sqrt (‖φ j w‖ ^ 2) := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _)] at h2
        have hprod_lb : (Real.sqrt c_r) ^ m ≤ ∏ j : Fin m, ‖φ j w‖ := by
          calc (Real.sqrt c_r) ^ m = ∏ _j : Fin m, Real.sqrt c_r := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin m, ‖φ j w‖ := finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hφ_lb j)
        have hh_w := hbound w hw8
        rw [hfac_all w hw8, norm_mul, norm_prod] at hh_w
        rw [← one_div, le_div_iff₀' (pow_pos (Real.sqrt_pos.mpr hcr_pos) m)]
        calc (Real.sqrt c_r) ^ m * ‖h₀ w‖ ≤ (∏ j : Fin m, ‖φ j w‖) * ‖h₀ w‖ :=
              mul_le_mul_of_nonneg_right hprod_lb (norm_nonneg _)
          _ ≤ 1 := hh_w
      exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) r)
        isBounded_ball hdiff_cl (fun w hw => hbdry w (frontier_ball_subset_sphere hw))
        (subset_closure (Metric.ball_subset_ball (by linarith) hs))
    have hlim_rhs : Tendsto (fun r : ℝ => ((Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2))) ^ m)⁻¹)
        (𝓝[<] (8 * R₁)) (𝓝 1) := by
      have hbase : Tendsto (fun r : ℝ => 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)) (𝓝 (8 * R₁)) (𝓝 1) := by
        have h1 : Tendsto (fun r : ℝ => 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)) (𝓝 (8 * R₁))
            (𝓝 (1 - ((8 * R₁) ^ 2 - (8 * R₁) ^ 2) / (16 * R₁ ^ 2))) :=
          tendsto_const_nhds.sub ((tendsto_const_nhds.sub (tendsto_id.pow 2)).div_const _)
        simpa using h1
      have hsqrt : Tendsto (fun r : ℝ => Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)))
          (𝓝[<] (8 * R₁)) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp (hbase.mono_left nhdsWithin_le_nhds))
      simpa using (hsqrt.pow m).inv₀ (by norm_num)
    exact ge_of_tendsto hlim_rhs (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : 7 * R₁ < 8 * R₁))
      (fun r hr => hr_le r hr.1 hr.2))
  exact ⟨m, a, h₀, fun j => by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1,
    hh₀_diff8.mono (Metric.ball_subset_ball (by linarith)), hh₀_ne4, hh₀_le1,
    fun s hs => hfac_all s (Metric.ball_subset_ball (by linarith) hs)⟩

/-- **Full Lemma 6.2(c) — Area `L²` Averages of `(ℒ - Λ₀)²`, `(log ‖E‖ - Λ₀)²`, and `ℒ_Ψ²` on `B(0, 2 R₁)`:**
    Given `R₁ > 0`, `k ≥ 1`, `C₀ > 0`, `Λ₀ : ℝ`, `zMap` injective holomorphic with nonzero derivative on
    `B(0, 8 R₁)`, and polynomials `F_poly, E_poly : ℂ[X]` (representing `F` and `E`), suppose:
    - `log ‖F_poly(zMap s)‖ + Re s ≤ Λ₀ + C₀ k` on `B(0, 8 R₁)` and `≥ Λ₀ - C₀ k` at `s = R₁`,
    - `log ‖E_poly(zMap s)‖ ≤ Λ₀ + C₀ k` on `B(0, 8 R₁)` and `≥ Λ₀ - C₀ k` at `s = R₁`,
    - `|log ‖Z / N‖| ≤ C₀ k`.
    Then the normalized area averages over `B(0, 2 R₁)` of `(ℒ - Λ₀)²`, `(log ‖E‖ - Λ₀)²`, and
    `ℒ_Ψ²` (where `ℒ_Ψ = ℒ - log ‖Z/N‖ - log ‖E‖`) are ALL `≤ C * k²` with `C` depending ONLY on `C₀`
    (completely independent of `R₁` and `ϱ₁`)! -/
theorem lemma_6_2_c_L2_area_averages {R₁ C₀ Λ₀ logZN : ℝ} {k : ℕ}
    (hR₁ : 0 < R₁) (hC₀ : 0 < C₀) (hk : 1 ≤ k)
    {zMap : ℂ → ℂ} (F_poly E_poly : ℂ[X]) (hF_ne : F_poly ≠ 0) (hE_ne : E_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), F_poly.eval (zMap s) ≠ 0 → Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ Λ₀ + C₀ * (k : ℝ))
    (hF_p_ne : F_poly.eval (zMap (R₁ : ℂ)) ≠ 0)
    (hL_p : Λ₀ - C₀ * (k : ℝ) ≤ Real.log ‖F_poly.eval (zMap (R₁ : ℂ))‖ + ((R₁ : ℂ)).re)
    (hE_upper : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), Real.log ‖E_poly.eval (zMap s)‖ ≤ Λ₀ + C₀ * (k : ℝ))
    (hE_p_ne : E_poly.eval (zMap (R₁ : ℂ)) ≠ 0)
    (hE_p : Λ₀ - C₀ * (k : ℝ) ≤ Real.log ‖E_poly.eval (zMap (R₁ : ℂ))‖)
    (hZN : |logZN| ≤ C₀ * (k : ℝ)) :
    let ℒ : ℂ → ℝ := fun s => Real.log ‖F_poly.eval (zMap s)‖ + s.re
    let logE : ℂ → ℝ := fun s => Real.log ‖E_poly.eval (zMap s)‖
    let ℒ_Ψ : ℂ → ℝ := fun s => ℒ s - logZN - logE s
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ_Ψ s) ^ 2 ≤ 10815 * (C₀ * (k : ℝ)) ^ 2 := by
  intro ℒ logE ℒ_Ψ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := 2 * C₀ * (k : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set M₀ : ℝ := Λ₀ + C₀ * (k : ℝ)
  have hvol_lt_top : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  have hvol_eq : volume.real (Metric.ball (0 : ℂ) (2 * R₁)) = Real.pi * (2 * R₁) ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  -- Helper: apply `poly_comp_inj_blaschke_factor` + `holomorphic_log_norm_L2_avg_bound` to `P(zMap s) * g(s)`!
  have hbound_of : ∀ (P : ℂ[X]) (_ : P ≠ 0) (g : ℂ → ℂ)
      (_ : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)))
      (_ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0)
      (_ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖P.eval (zMap s) * g s‖ ≤ 1)
      (_ : Real.exp (-A) ≤ ‖P.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖),
      IntegrableOn (fun s : ℂ => (-Real.log ‖P.eval (zMap s) * g s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖P.eval (zMap s) * g s‖) ^ 2 ≤
        225 * A ^ 2 := by
    intro P hP g hg_d hg_ne hle1 hp_ge
    obtain ⟨m, a, h₀, ha_lt, hh₀_d, hh₀_ne, hh₀_le1, hfac⟩ :=
      poly_comp_inj_blaschke_factor hR₁ P hP hzMap_diff hzMap_inj hzMap_dne hg_d hg_ne hle1
    have hL2 := holomorphic_log_norm_L2_avg_bound hR₁ hA_pos a ha_lt hle1 hp_ge hh₀_d hh₀_ne hh₀_le1 hfac
    exact ⟨hL2.2.1, hL2.2.2⟩
  -- Apply to `h_F(s) := F_poly(zMap s) * exp(s - M₀)` and `h_E(s) := E_poly(zMap s) * exp(-M₀)`!
  let gF : ℂ → ℂ := fun s => Complex.exp (s - (M₀ : ℂ))
  let gE : ℂ → ℂ := fun _ => Complex.exp (-(M₀ : ℂ))
  have hgF_d : DifferentiableOn ℂ gF (Metric.ball 0 (8 * R₁)) :=
    (Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const _))).differentiableOn
  have hgE_d : DifferentiableOn ℂ gE (Metric.ball 0 (8 * R₁)) := differentiableOn_const _
  have hF_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖F_poly.eval (zMap s) * gF s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : F_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hpos : 0 < ‖F_poly.eval (zMap s)‖ * Real.exp (s.re - M₀) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      have hu := hL_upper s hs h0
      dsimp [M₀]; linarith
  have hF_p : Real.exp (-A) ≤ ‖F_poly.eval (zMap (R₁ : ℂ)) * gF (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hpos : 0 < ‖F_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (R₁ - M₀) :=
      mul_pos (norm_pos_iff.mpr hF_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hF_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    rw [Complex.ofReal_re] at hL_p
    dsimp [A, M₀]; linarith
  have hE_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖E_poly.eval (zMap s) * gE s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : E_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      have hpos : 0 < ‖E_poly.eval (zMap s)‖ * Real.exp (-M₀) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      have hu := hE_upper s hs
      dsimp [M₀]; linarith
  have hE_p' : Real.exp (-A) ≤ ‖E_poly.eval (zMap (R₁ : ℂ)) * gE (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 < ‖E_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (-M₀) :=
      mul_pos (norm_pos_iff.mpr hE_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hE_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    dsimp [A, M₀]; linarith
  obtain ⟨hint_vF, havg_vF⟩ := hbound_of F_poly hF_ne gF hgF_d (fun _ _ => Complex.exp_ne_zero _) hF_le1 hF_p
  obtain ⟨hint_vE, havg_vE⟩ := hbound_of E_poly hE_ne gE hgE_d (fun _ _ => Complex.exp_ne_zero _) hE_le1 hE_p'
  -- Relate `vF s := -log ‖F_poly(zMap s) * gF s‖ = M₀ - ℒ s` a.e. (off finite roots of `F_poly ∘ zMap`)!
  let vF : ℂ → ℝ := fun s => -Real.log ‖F_poly.eval (zMap s) * gF s‖
  let vE : ℂ → ℝ := fun s => -Real.log ‖E_poly.eval (zMap s) * gE s‖
  have hfinite_set : ∀ (P : ℂ[X]), P ≠ 0 →
      ({s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (zMap s) = 0}).Finite := by
    intro P hP
    let g_inv : ℂ → ℂ := fun r =>
      if h : ∃ w ∈ Metric.ball (0 : ℂ) (2 * R₁), zMap w = r then h.choose else 0
    refine ((P.roots.toFinset.finite_toSet).image g_inv).subset ?_
    intro s ⟨hs, h0⟩
    refine ⟨zMap s, ?_, ?_⟩
    · simp [Polynomial.mem_roots hP, h0]
    · dsimp [g_inv]
      split_ifs with hex
      · exact hzMap_inj (Metric.ball_subset_ball (by linarith) hex.choose_spec.1)
          (Metric.ball_subset_ball (by linarith) hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  have hfinite_zeros : ∀ (P : ℂ[X]), P ≠ 0 →
      volume {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (zMap s) = 0} = 0 :=
    fun P hP => (hfinite_set P hP).measure_zero volume
  have hae_F : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), ℒ s - Λ₀ = C₀ * (k : ℝ) - vF s := by
    have hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | F_poly.eval (zMap s) = 0} = 0 := by
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_comm]
      exact hfinite_zeros F_poly hF_ne
    filter_upwards [ae_iff.mpr (by simpa using hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | ¬ F_poly.eval (zMap s) ≠ 0} = 0)] with s hs_ne
    dsimp [ℒ, vF, gF, M₀]
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
      Real.log_mul (norm_ne_zero_iff.mpr hs_ne) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hae_E : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), logE s - Λ₀ = C₀ * (k : ℝ) - vE s := by
    have hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | E_poly.eval (zMap s) = 0} = 0 := by
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_comm]
      exact hfinite_zeros E_poly hE_ne
    filter_upwards [ae_iff.mpr (by simpa using hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | ¬ E_poly.eval (zMap s) ≠ 0} = 0)] with s hs_ne
    dsimp [logE, vE, gE, M₀]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.log_mul (norm_ne_zero_iff.mpr hs_ne) (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- Use `(a - b)² ≤ 2 a² + 2 b²` to bound `avg((ℒ - Λ₀)²)`, `avg((logE - Λ₀)²)`, and `avg(ℒ_Ψ²)`!
  have hpi_pos : 0 < Real.pi * (2 * R₁) ^ 2 := by positivity
  have hconst_int : IntegrableOn (fun _ : ℂ => 2 * (C₀ * (k : ℝ)) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
    integrableOn_const hvol_lt_top
  have hL_bound : IntegrableOn (fun s => (ℒ s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 := by
    have hdom_F : IntegrableOn (fun s => 2 * (C₀ * (k : ℝ)) ^ 2 + 2 * vF s ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      hconst_int.add (hint_vF.const_mul 2)
    have hint_L : IntegrableOn (fun s => (ℒ s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      have hc_L : ContinuousOn (fun s => (ℒ s - Λ₀) ^ 2)
          (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) := by
        intro s ⟨hs, hs_ne⟩
        have hne : F_poly.eval (zMap s) ≠ 0 := fun h0 => hs_ne ⟨hs, h0⟩
        have hc_comp : ContinuousAt (fun w => F_poly.eval (zMap w)) s :=
          (F_poly.continuous.continuousAt).comp
            (hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs)))
        have hlog_c : ContinuousAt (fun w => Real.log ‖F_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖F_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)) hc_comp.norm
        exact (((hlog_c.add Complex.continuous_re.continuousAt).sub continuousAt_const).pow 2).continuousWithinAt
      have hmeas_L : AEStronglyMeasurable (fun s => (ℒ s - Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hnull := hfinite_zeros F_poly hF_ne
        have hmeas_set : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) :=
          Metric.isOpen_ball.measurableSet.diff (hfinite_set F_poly hF_ne).measurableSet
        have h1 := hc_L.aestronglyMeasurable (μ := volume) hmeas_set
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) =
            volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
        rwa [hreq] at h1
      refine Integrable.mono' hdom_F hmeas_L ?_
      filter_upwards [hae_F] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
      nlinarith [sq_nonneg (C₀ * (k : ℝ) + vF s)]
    have hmono := MeasureTheory.integral_mono_ae hint_L hdom_F
      (hae_F.mono (fun s hs => by dsimp only; rw [hs]; nlinarith [sq_nonneg (C₀ * (k : ℝ) + vF s)]))
    rw [MeasureTheory.integral_add hconst_int (hint_vF.const_mul 2),
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq, MeasureTheory.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (Real.pi * (2 * R₁) ^ 2 * (2 * (C₀ * (k : ℝ)) ^ 2) +
        2 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vF s ^ 2) =
        2 * (C₀ * (k : ℝ)) ^ 2 + 2 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vF s ^ 2) := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hA2 : A ^ 2 = 4 * (C₀ * (k : ℝ)) ^ 2 := by dsimp [A]; ring
    refine ⟨hint_L, hmul.trans (by linarith [havg_vF])⟩
  have hE_bound : IntegrableOn (fun s => (logE s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 := by
    have hdom_E : IntegrableOn (fun s => 2 * (C₀ * (k : ℝ)) ^ 2 + 2 * vE s ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      hconst_int.add (hint_vE.const_mul 2)
    have hint_E : IntegrableOn (fun s => (logE s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      -- Continuous off finite zeros of `E_poly ∘ zMap`!
      have hc_E : ContinuousOn (fun s => (logE s - Λ₀) ^ 2)
          (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) := by
        intro s ⟨hs, hs_ne⟩
        have hne : E_poly.eval (zMap s) ≠ 0 := fun h0 => hs_ne ⟨hs, h0⟩
        have hc_comp : ContinuousAt (fun w => E_poly.eval (zMap w)) s :=
          (E_poly.continuous.continuousAt).comp
            (hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs)))
        have hlog_c : ContinuousAt (fun w => Real.log ‖E_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖E_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)) hc_comp.norm
        exact ((hlog_c.sub continuousAt_const).pow 2).continuousWithinAt
      have hmeas_E : AEStronglyMeasurable (fun s => (logE s - Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hnull := hfinite_zeros E_poly hE_ne
        have hmeas_set : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) :=
          Metric.isOpen_ball.measurableSet.diff (hfinite_set E_poly hE_ne).measurableSet
        have h1 := hc_E.aestronglyMeasurable (μ := volume) hmeas_set
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) =
            volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
        rwa [hreq] at h1
      refine Integrable.mono' hdom_E hmeas_E ?_
      filter_upwards [hae_E] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
      nlinarith [sq_nonneg (C₀ * (k : ℝ) + vE s)]
    have hmono := MeasureTheory.integral_mono_ae hint_E hdom_E
      (hae_E.mono (fun s hs => by dsimp only; rw [hs]; nlinarith [sq_nonneg (C₀ * (k : ℝ) + vE s)]))
    rw [MeasureTheory.integral_add hconst_int (hint_vE.const_mul 2),
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq, MeasureTheory.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (Real.pi * (2 * R₁) ^ 2 * (2 * (C₀ * (k : ℝ)) ^ 2) +
        2 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vE s ^ 2) =
        2 * (C₀ * (k : ℝ)) ^ 2 + 2 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vE s ^ 2) := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hA2 : A ^ 2 = 4 * (C₀ * (k : ℝ)) ^ 2 := by dsimp [A]; ring
    refine ⟨hint_E, hmul.trans (by linarith [havg_vE])⟩
  -- Finally bound `ℒ_Ψ² = ((ℒ - Λ₀) - (logE - Λ₀) - logZN)² ≤ 3 (ℒ - Λ₀)² + 3 (logE - Λ₀)² + 3 logZN²`!
  have hΨ_bound : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ_Ψ s) ^ 2 ≤
      10815 * (C₀ * (k : ℝ)) ^ 2 := by
    have h3LE : IntegrableOn (fun s => 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      (hL_bound.1.const_mul 3).add (hE_bound.1.const_mul 3)
    have hdom : IntegrableOn (fun s => 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2 + 3 * logZN ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      h3LE.add (integrableOn_const hvol_lt_top)
    have hpt_Ψ : ∀ s : ℂ, (ℒ_Ψ s) ^ 2 ≤ 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2 + 3 * logZN ^ 2 := fun s => by
      dsimp [ℒ_Ψ]
      nlinarith [sq_nonneg ((ℒ s - Λ₀) + (logE s - Λ₀)), sq_nonneg ((ℒ s - Λ₀) + logZN), sq_nonneg ((logE s - Λ₀) - logZN)]
    have hint_Ψ : IntegrableOn (fun s => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      -- Continuous off finite union of zeros of `F_poly` and `E_poly`!
      let Zset : Set ℂ := {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0} ∪
                          {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}
      have hZ_fin : Zset.Finite := (hfinite_set F_poly hF_ne).union (hfinite_set E_poly hE_ne)
      have hc_Ψ : ContinuousOn (fun s => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ Zset) := by
        intro s ⟨hs, hs_notZ⟩
        have hneF : F_poly.eval (zMap s) ≠ 0 := fun h0 => hs_notZ (Or.inl ⟨hs, h0⟩)
        have hneE : E_poly.eval (zMap s) ≠ 0 := fun h0 => hs_notZ (Or.inr ⟨hs, h0⟩)
        have hzc := hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs))
        have hcF_comp : ContinuousAt (fun w => F_poly.eval (zMap w)) s := (F_poly.continuous.continuousAt).comp hzc
        have hcE_comp : ContinuousAt (fun w => E_poly.eval (zMap w)) s := (E_poly.continuous.continuousAt).comp hzc
        have hcF : ContinuousAt (fun w => Real.log ‖F_poly.eval (zMap w)‖ + w.re) s :=
          (ContinuousAt.comp (g := Real.log) (f := fun w => ‖F_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hneF)) hcF_comp.norm).add Complex.continuous_re.continuousAt
        have hcE : ContinuousAt (fun w => Real.log ‖E_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖E_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hneE)) hcE_comp.norm
        exact (((hcF.sub continuousAt_const).sub hcE).pow 2).continuousWithinAt
      have hmeas_Ψ : AEStronglyMeasurable (fun s => (ℒ_Ψ s) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have h1 := hc_Ψ.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZ_fin.measurableSet)
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ Zset) = volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZ_fin.measure_zero volume)))
        rwa [hreq] at h1
      refine Integrable.mono' hdom hmeas_Ψ (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_Ψ s
    have hmono := MeasureTheory.integral_mono hint_Ψ hdom hpt_Ψ
    rw [MeasureTheory.integral_add h3LE (integrableOn_const hvol_lt_top),
      MeasureTheory.integral_add (hL_bound.1.const_mul 3) (hE_bound.1.const_mul 3),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (((3 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2) +
        3 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2) +
        Real.pi * (2 * R₁) ^ 2 * (3 * logZN ^ 2)) =
        3 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2) +
        3 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2) +
        3 * logZN ^ 2 := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hlogZN_sq : logZN ^ 2 ≤ (C₀ * (k : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg logZN) hZN 2
      rwa [sq_abs] at h1
    linarith [hL_bound.2, hE_bound.2]
  exact ⟨hL_bound.2, hE_bound.2, hΨ_bound⟩


end DualSmale.Proofs
end
end

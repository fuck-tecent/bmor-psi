import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner4
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier4

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6Barrier.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

lemma convex_reProdIm_Ioo (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  intro z₁ hz₁ z₂ hz₂ u v hu hv huv
  rcases hz₁ with ⟨⟨h1a, h1b⟩, ⟨h1c, h1d⟩⟩
  rcases hz₂ with ⟨⟨h2a, h2b⟩, ⟨h2c, h2d⟩⟩
  have hre : (u • z₁ + v • z₂).re = u * z₁.re + v * z₂.re := by simp [Complex.real_smul]
  have him : (u • z₁ + v • z₂).im = u * z₁.im + v * z₂.im := by simp [Complex.real_smul]
  have hconv : ∀ {L R x y : ℝ}, L < x → x < R → L < y → y < R → L < u * x + v * y ∧ u * x + v * y < R := by
    intro L R x y hLx hxR hLy hyR
    rcases eq_or_lt_of_le hu with rfl | hu0
    · have hv1 : v = 1 := by linarith
      subst hv1; exact ⟨by linarith, by linarith⟩
    · exact ⟨by
        have h1 := mul_lt_mul_of_pos_left hLx hu0
        have h2 := mul_le_mul_of_nonneg_left hLy.le hv
        have hL : u * L + v * L = L := by linear_combination L * huv
        linarith,
        by
        have h1 := mul_lt_mul_of_pos_left hxR hu0
        have h2 := mul_le_mul_of_nonneg_left hyR.le hv
        have hR : u * R + v * R = R := by linear_combination R * huv
        linarith⟩
  exact ⟨by rw [Set.mem_preimage, hre]; exact hconv h1a h1b h2a h2b,
    by rw [Set.mem_preimage, him]; exact hconv h1c h1d h2c h2d⟩

/-- Every nonempty open rectangle `Ioo a b ×ℂ Ioo c d` satisfies `HasNoHoles` (for global primitives). -/
lemma hasNoHoles_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasNoHoles (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  let R : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  refine ⟨isOpen_Ioo.reProdIm isOpen_Ioo,
    ⟨⟨((a + b) / 2 : ℝ) + ((c + d) / 2 : ℝ) * Complex.I, ⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩,
     (convex_reProdIm_Ioo a b c d).isPreconnected⟩,
    fun W hW_open _ hW_bdd hfront => ?_⟩
  -- For any `w ∈ W` and any unit direction `dir : ℂ` (`‖dir‖ = 1`), the ray `t ↦ w + t * dir` hits `frontier W`!
  have hray_front : ∀ w ∈ W, ∀ dir : ℂ, ‖dir‖ = 1 → ∃ t : ℝ, 0 ≤ t ∧ w + (t : ℂ) * dir ∈ frontier W := by
    intro w hw dir hdir
    obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall w
    let S : Set ℝ := {t ≥ 0 | ∀ u ∈ Set.Icc 0 t, w + (u : ℂ) * dir ∈ W}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, fun u hu => by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simpa using hw⟩
    have hS_bdd : BddAbove S := by
      refine ⟨max M 0 + 1, fun t ht => ?_⟩
      have hm := hM (ht.2 t ⟨ht.1, le_rfl⟩)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, hdir, mul_one] at hm
      linarith [le_max_left M 0]
    set t₀ := sSup S
    have ht₀_nn : 0 ≤ t₀ := le_csSup hS_bdd ⟨le_rfl, fun u hu => by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simpa using hw⟩
    refine ⟨t₀, ht₀_nn, ?_, ?_⟩
    · -- `w + t₀ * dir ∈ closure W`:
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t₀ - ε < t₀ by linarith)
      have ht_le : t ≤ t₀ := le_csSup hS_bdd htS
      refine ⟨w + (t : ℂ) * dir, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
      rw [dist_eq_norm, show (w + (t₀ : ℂ) * dir) - (w + (t : ℂ) * dir) = ((t₀ - t : ℝ) : ℂ) * dir by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht_le), hdir, mul_one]
      linarith
    · -- `w + t₀ * dir ∉ interior W = W`:
      rw [hW_open.interior_eq]
      intro hinW
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open _ hinW
      have hmem_ext : t₀ + r / 2 ∈ S := by
        refine ⟨by linarith, fun u hu => ?_⟩
        by_cases hlt : u < t₀
        · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne hlt
          exact htS.2 u ⟨hu.1, hut.le⟩
        · have hge : t₀ ≤ u := not_lt.mp hlt
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, show (w + (u : ℂ) * dir) - (w + (t₀ : ℂ) * dir) = ((u - t₀ : ℝ) : ℂ) * dir by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge), hdir, mul_one]
          linarith [hu.2]
      linarith [le_csSup hS_bdd hmem_ext]
  intro w hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra hle; push_neg at hle
    obtain ⟨t, ht, hfr⟩ := hray_front w hw (-1) (by simp)
    have hre := (hfront hfr).1.1; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
      mul_neg, mul_one, mul_zero, neg_zero, sub_zero] at hre; linarith
  · by_contra hge; push_neg at hge
    obtain ⟨t, ht, hfr⟩ := hray_front w hw 1 (by simp)
    have hre := (hfront hfr).1.2; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero] at hre; linarith
  · by_contra hle; push_neg at hle
    obtain ⟨t, ht, hfr⟩ := hray_front w hw (-Complex.I) (by simp)
    have him := (hfront hfr).2.1; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      mul_neg, mul_one, mul_zero, zero_mul, neg_zero, add_zero] at him; linarith
  · by_contra hge; push_neg at hge
    obtain ⟨t, ht, hfr⟩ := hray_front w hw Complex.I (by simp)
    have him := (hfront hfr).2.2; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero] at him; linarith


end DualSmale.Proofs
end
end





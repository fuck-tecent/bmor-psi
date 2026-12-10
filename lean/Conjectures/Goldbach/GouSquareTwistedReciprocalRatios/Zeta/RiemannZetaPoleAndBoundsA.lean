import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Meromorphic.Order
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsTransforms
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsSummationEulerMaclaurin
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaBasic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaStirling
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsComplexAnalysisPhragmenLindelof
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.DirichletSeriesVerticalOrder
-- Copyright 2026, contributors to the AnalyticNumberTheory project of lixiang90.
-- SPDX-License-Identifier: Apache-2.0
-- This copy relocates sibling modules from the MertensGuinandWeilAndLittlewoodS adaptation.
-- Ported from AnalyticNumberTheory.RiemannZeta.PoleAndBounds in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section

alias mgwRootRiemannZetaPoleAndBounds_riemannZeta_ne_zero_of_one_le_re := riemannZeta_ne_zero_of_one_le_re
alias mgwRootRiemannZetaPoleAndBounds_riemannZeta_eq_zero_iff_of_re_nonpos := riemannZeta_eq_zero_iff_of_re_nonpos

open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.RiemannZeta

section PoleAtOne

theorem tendsto_sub_one_mul_riemannZeta :
    Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  riemannZeta_residue_one

theorem tendsto_riemannZeta_sub_one_div_eulerMascheroni :
    Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
  tendsto_riemannZeta_sub_one_div

theorem differentiableOn_riemannZeta_sub_one_div :
    DifferentiableOn ℂ (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) ({1}ᶜ : Set ℂ) := by
  intro s hs
  have hne : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
  have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hne
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (z - 1)) s := by
    have hinv : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) s :=
      (differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hne)
    simpa only [one_div] using hinv
  exact (h1.sub h2).differentiableWithinAt

theorem riemannZeta_sub_one_div_eq_riemannZeta₀ {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) = riemannZeta₀ s := by
  rw [riemannZeta_eq_inv_sub_add hs, one_div]
  ring

theorem differentiable_riemannZeta₀_bridge : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

theorem differentiable_riemannZeta₁_bridge : Differentiable ℂ riemannZeta₁ :=
  differentiable_riemannZeta₁

theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  have hev : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun s : ℂ ↦ (s - 1)⁻¹ * riemannZeta₁ s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact riemannZeta_eq_inv_sub_mul hs
  rw [meromorphicOrderAt_congr hev]
  have hf_an : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 :=
    (differentiable_id.sub_const 1).analyticAt 1
  have hg_an : AnalyticAt ℂ riemannZeta₁ 1 :=
    differentiable_riemannZeta₁.analyticAt 1
  have hord_f : analyticOrderAt (fun s : ℂ ↦ s - 1) 1 = 1 :=
    hf_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)
  have hm_f : meromorphicOrderAt (fun s : ℂ ↦ s - 1) 1 = (1 : ℤ) := by
    rw [hf_an.meromorphicOrderAt_eq, hord_f]
    rfl
  have hm_inv : meromorphicOrderAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 = (-1 : ℤ) := by
    change meromorphicOrderAt ((fun s : ℂ ↦ s - 1)⁻¹) 1 = (-1 : ℤ)
    rw [meromorphicOrderAt_inv, hm_f]
    rfl
  have hord_g : analyticOrderAt riemannZeta₁ 1 = 0 :=
    hg_an.analyticOrderAt_eq_zero.mpr (by simp)
  have hm_g : meromorphicOrderAt riemannZeta₁ 1 = (0 : ℤ) := by
    rw [hg_an.meromorphicOrderAt_eq, hord_g]
    rfl
  have hm_inv_mer : MeromorphicAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 :=
    hf_an.meromorphicAt.inv
  change meromorphicOrderAt ((fun s : ℂ ↦ (s - 1)⁻¹) * riemannZeta₁) 1 = (-1 : ℤ)
  rw [meromorphicOrderAt_mul hm_inv_mer hg_an.meromorphicAt, hm_inv, hm_g]
  norm_num

theorem tendsto_sq_sub_one_mul_deriv_riemannZeta :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * deriv riemannZeta s) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hev : (fun s : ℂ ↦ (s - 1) ^ 2 * deriv riemannZeta s) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ ↦ -1 + (s - 1) ^ 2 * deriv riemannZeta₀ s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_add hs]
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hs']
  refine Tendsto.congr' hev.symm ?_
  have hd : Continuous (deriv riemannZeta₀) :=
    continuousOn_univ.mp (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd
      isOpen_univ).deriv.continuousOn
  have hcont : Continuous fun s : ℂ ↦ -1 + (s - 1) ^ 2 * deriv riemannZeta₀ s := by fun_prop
  have hlim : Tendsto (fun s : ℂ ↦ -1 + (s - 1) ^ 2 * deriv riemannZeta₀ s) (𝓝 (1 : ℂ))
      (𝓝 (-1 + ((1 : ℂ) - 1) ^ 2 * deriv riemannZeta₀ 1)) :=
    hcont.tendsto (1 : ℂ)
  rw [sub_self, zero_pow two_ne_zero, zero_mul, add_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

theorem tendsto_deriv_riemannZeta_add_sq_inv :
    Tendsto (fun s : ℂ ↦ deriv riemannZeta s + (s - 1)⁻¹ ^ 2) (𝓝[≠] 1)
      (𝓝 (deriv riemannZeta₀ 1)) := by
  have hev : (fun s : ℂ ↦ deriv riemannZeta s + (s - 1)⁻¹ ^ 2) =ᶠ[𝓝[≠] (1 : ℂ)]
      deriv riemannZeta₀ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_add hs]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hd : Continuous (deriv riemannZeta₀) :=
    continuousOn_univ.mp (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd
      isOpen_univ).deriv.continuousOn
  exact hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_logDeriv_riemannZeta_add_inv :
    Tendsto (fun s : ℂ ↦ logDeriv riemannZeta s + (s - 1)⁻¹) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have h0 : Tendsto (fun s : ℂ ↦
      deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ - (Real.eulerMascheroniConstant : ℂ))
      (𝓝[≠] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [log_deriv_riemannZeta_add_inv_sub_sub_isLittleO.bound (half_pos hε)] with s hs
    rw [dist_zero_right]
    exact lt_of_le_of_lt (by simpa using hs) (half_lt_self hε)
  have hlim : Tendsto (fun s : ℂ ↦ (deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ -
      (Real.eulerMascheroniConstant : ℂ)) + (Real.eulerMascheroniConstant : ℂ))
      (𝓝[≠] 1) (𝓝 (0 + (Real.eulerMascheroniConstant : ℂ))) :=
    h0.add tendsto_const_nhds
  simpa [logDeriv_apply] using hlim

end PoleAtOne

section TrivialZerosAndNonvanishing

theorem riemannZeta_trivial_zero (k : ℕ) :
    riemannZeta (-2 * ((k : ℂ) + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one k

theorem riemannZeta_trivial_zero_of_pos {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (-2 * (k : ℂ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simpa [Nat.cast_add, Nat.cast_one] using riemannZeta_trivial_zero m

theorem deriv_riemannZeta_neg_two_mul_nat_add_one (k : ℕ) :
    deriv riemannZeta (-2 * ((k : ℂ) + 1)) =
      (-1 : ℂ) ^ (k + 1) * (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (-2 * ((k : ℂ) + 1) - 1) *
        (((2 * k + 2)! : ℕ) : ℂ) * riemannZeta (2 * (k : ℂ) + 3) := by
  let s₀ : ℂ := -2 * ((k : ℂ) + 1)
  let g : ℂ → ℂ := fun s ↦ 2 * (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
    riemannZeta (1 - s)
  let h : ℂ → ℂ := fun s ↦ Complex.sin ((Real.pi : ℂ) * s / 2)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hre_s0 : s₀.re < 0 := by
    simp only [s₀, neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero]
    linarith
  have hev : riemannZeta =ᶠ[𝓝 s₀] fun s ↦ g s * h s := by
    have hopen : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hopen.mem_nhds hre_s0] with s hs
    have hs_re : s.re < 0 := hs
    have h1 : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [sub_re, one_re, neg_re, natCast_re] at hre
      linarith
    have h2 : 1 - s ≠ 1 := by
      intro hEq
      have hre := congrArg Complex.re hEq
      simp only [sub_re, one_re] at hre
      linarith
    have hfe := riemannZeta_one_sub h1 h2
    rw [sub_sub_cancel] at hfe
    have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = h s := by
      simp only [h]
      rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
        Complex.cos_pi_div_two_sub]
    have hexp : -(1 - s) = s - 1 := by ring
    rw [hfe, hcos, hexp]
    dsimp only [g, h]
    ring
  have hg_diff : DifferentiableAt ℂ g s₀ := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (s - 1)) s₀ :=
      ((differentiableAt_id.sub_const 1).const_cpow (Or.inl h2pi)).const_mul 2
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (1 - s)) s₀ := by
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp s₀
        ((differentiableAt_const 1).sub differentiableAt_id)
      have hre := congrArg Complex.re hm
      simp only [s₀, sub_re, one_re, neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re,
        im_ofNat, add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
      linarith
    have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ riemannZeta (1 - s)) s₀ := by
      refine (differentiableAt_riemannZeta ?_).comp s₀
        ((differentiableAt_const 1).sub differentiableAt_id)
      intro hEq
      have hre := congrArg Complex.re hEq
      simp only [s₀, sub_re, one_re, neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re,
        im_ofNat, add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
      linarith
    exact (h1.mul h2).mul h3
  have hh_deriv : HasDerivAt h ((Real.pi : ℂ) / 2 * Complex.cos ((Real.pi : ℂ) * s₀ / 2)) s₀ := by
    have hlin : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) s₀ := by
      have h1 := ((hasDerivAt_id s₀).const_mul (Real.pi : ℂ)).div_const 2
      simpa using h1
    convert hlin.csin using 1
    ring
  have hprod := hg_diff.hasDerivAt.mul hh_deriv
  have hs0_eq : h s₀ = 0 := by
    have harg : (Real.pi : ℂ) * s₀ / 2 = -(((k + 1 : ℕ) : ℂ) * Real.pi) := by
      dsimp only [s₀]; push_cast; ring
    dsimp only [h]
    rw [harg, Complex.sin_neg, neg_eq_zero]
    exact Complex.sin_nat_mul_pi (k + 1)
  have hcos_nat (n : ℕ) : Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Complex.cos_add_pi, ih, pow_succ]
      ring
  have hcos_eq : Complex.cos ((Real.pi : ℂ) * s₀ / 2) = (-1 : ℂ) ^ (k + 1) := by
    have harg : (Real.pi : ℂ) * s₀ / 2 = -(((k + 1 : ℕ) : ℂ) * Real.pi) := by
      dsimp only [s₀]; push_cast; ring
    rw [harg, Complex.cos_neg, hcos_nat]
  have h1_sub_s0 : 1 - s₀ = 2 * (k : ℂ) + 3 := by
    dsimp only [s₀]; ring
  have hG_eq : Complex.Gamma (1 - s₀) = (((2 * k + 2)! : ℕ) : ℂ) := by
    rw [h1_sub_s0, show 2 * (k : ℂ) + 3 = ((2 * k + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hgh : (fun s ↦ g s * h s) = g * h := rfl
  rw [hev.deriv_eq, hgh, hprod.deriv, hs0_eq, mul_zero, zero_add, hcos_eq]
  dsimp only [g]
  rw [hG_eq, h1_sub_s0]
  change (2 * (2 * (Real.pi : ℂ)) ^ (s₀ - 1) * (((2 * k + 2)! : ℕ) : ℂ) *
      riemannZeta (2 * (k : ℂ) + 3)) * ((Real.pi : ℂ) / 2 * (-1 : ℂ) ^ (k + 1)) = _
  ring

theorem deriv_riemannZeta_neg_two_mul_nat_add_one_ne_zero (k : ℕ) :
    deriv riemannZeta (-2 * ((k : ℂ) + 1)) ≠ 0 := by
  rw [deriv_riemannZeta_neg_two_mul_nat_add_one k]
  have h1 : (-1 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (2 * (Real.pi : ℂ)) ^ (-2 * ((k : ℂ) + 1) - 1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero h2))
  have h4 : (((2 * k + 2)! : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : riemannZeta (2 * (k : ℂ) + 3) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

theorem analyticOrderAt_riemannZeta_neg_two_mul_nat_add_one (k : ℕ) :
    analyticOrderAt riemannZeta (-2 * ((k : ℂ) + 1)) = 1 := by
  have han : AnalyticAt ℂ riemannZeta (-2 * ((k : ℂ) + 1)) := by
    refine analyticOn_riemannZeta _ ?_
    intro h
    have hre := congrArg Complex.re h
    simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
    linarith
  exact han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (riemannZeta_trivial_zero k) (deriv_riemannZeta_neg_two_mul_nat_add_one_ne_zero k)

theorem analyticOrderAt_riemannZeta_neg_two_mul {k : ℕ} (hk : 1 ≤ k) :
    analyticOrderAt riemannZeta (-2 * (k : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simpa [Nat.cast_add, Nat.cast_one] using analyticOrderAt_riemannZeta_neg_two_mul_nat_add_one m

theorem riemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  mgwRootRiemannZetaPoleAndBounds_riemannZeta_ne_zero_of_one_le_re hs.le

theorem riemannZeta_ne_zero_of_one_le_re_bridge {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  mgwRootRiemannZetaPoleAndBounds_riemannZeta_ne_zero_of_one_le_re hs

theorem riemannZeta_eq_zero_iff_of_re_nonpos_bridge {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) :=
  mgwRootRiemannZetaPoleAndBounds_riemannZeta_eq_zero_iff_of_re_nonpos hs

theorem nontrivial_zero_re_mem_Ioo {s : ℂ} (hz : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hle
    push Not at hle
    exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hz)
  · by_contra hge
    push Not at hge
    exact mgwRootRiemannZetaPoleAndBounds_riemannZeta_ne_zero_of_one_le_re hge hz

end TrivialZerosAndNonvanishing

section HalfPlaneAndVerticalLineBounds

end HalfPlaneAndVerticalLineBounds
end AnalyticNumberTheory.RiemannZeta
end

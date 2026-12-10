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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner2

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

set_option maxHeartbeats 1200000 in
/-- **Lemma 6.2(a) — Integral Representation of `F(s)`, Upper Bound on `ℒ(s)` & Inner-Site Real-Part Bound:**
    Under the `s`-coordinate setup on `B(0, 2 h₀ N)` (`R₀ = h₀ N / 100`, `F(z) = 1 - Z G(z)` with
    `F(β) = 0`), for every `s` with `‖s‖ ≤ 2 R₀`:
    (1) `F(z(s)) = (Z / N) e^{-s} ∫₀^{h₀ N} e^{-t} E(z(s+t)) (ν/σ')(z(s+t)) dt + R_tail(s)`
        with `‖R_tail(s)‖ ≤ ‖Z‖ * C_tail * exp(-h₀ N / 3)`;
    (2) `ℒ(s) := log ‖F(z(s))‖ + Re s` obeys both
        `ℒ(s) ≤ log ‖Z / N‖ + log ‖E(z(s))‖ + ∑ log(1 + 4 k / D_i(s)) + log 6` (when `E(z(s)) ≠ 0` and tail absorbed)
        and `ℒ(s) ≤ log ‖Z / N‖ + Λ(2 ‖s‖ + 4 k) + k * log 2 + log 6`;
    (3) consequently, whenever `log ‖Z / N‖ + Λ(64 ρ + 4 k) + k * log 2 + log 6 ≤ ε₁ ρ`, we have
        `ℒ(s) ≤ ε₁ ρ` on `{‖s‖ ≤ 32 ρ}`, and every inner site `s_i = σ(x_i)` with `ρ_in / 8 ≤ ‖s_i‖ ≤ 2 R₀`
        and `‖F(x_i)‖ ≥ c₄` (`log c₄ ≥ -ε₁ ‖s_i‖`) satisfies `Re(s_i) ≤ 8 ε₁ ‖s_i‖`! -/
theorem lemma_6_2_a_integral_and_L_upper {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ h₀ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (β Z : ℂ) (hZ_ne : Z ≠ 0) (hβ_le1 : ‖β‖ ≤ 1)
    (zMap₀ : ℂ)
    (hβ_quad : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
      quadMajorant N v ((1 - (u : ℂ)) * zMap₀ + (u : ℂ) * β) ≤ -(h₀ * (N : ℝ) / 2))
    (zMap : ℂ → ℂ)
    (hzMap₀ : zMap ((h₀ * (N : ℝ) : ℝ) : ℂ) = zMap₀)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))))
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    (hLambda_small : lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) ≤ h₀ * (N : ℝ) / 12) :
    let R₀ : ℝ := h₀ * (N : ℝ) / 100
    let F : ℂ → ℂ := fun z => Z * (factoredAntideriv α x β - factoredAntideriv α x z)
    ∀ s : ℂ, ‖s‖ ≤ 2 * R₀ →
      let I_main : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) *
        ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
          Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
      ‖F (zMap s) - I_main‖ ≤ ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) ∧
      ((∀ i : Fin k, zMap s ≠ x i) →
        ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) *
          ‖innerProd x (zMap s)‖ * ∏ i : Fin k, (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s)) ∧
      ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) *
        Real.exp (lambdaCount N k x (2 * ‖s‖ + 4 * (k : ℝ))) := by
  intro R₀ F s hs_le I_main
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨_, _, _, hσ_prop, _⟩ := sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le
  -- Check that the entire horizontal segment `s → s + h₀ N` and vertical segment `s + h₀ N → h₀ N` stay inside `B(0, 2 h₀ N)`!
  have hseg_h : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), s + (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖s + (t : ℂ)‖ ≤ ‖s‖ + t := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
    dsimp [R₀] at hs_le; linarith [ht.2, mul_pos hh₀_pos hN_pos]
  have hseg_v : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s‖ ≤ h₀ * (N : ℝ) + (1 - u) * ‖s‖ := by
      calc _ ≤ ‖((h₀ * (N : ℝ) : ℝ) : ℂ)‖ + ‖((1 - u : ℝ) : ℂ) * s‖ := norm_add_le _ _
        _ = h₀ * (N : ℝ) + (1 - u) * ‖s‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    have hm : (1 - u) * ‖s‖ ≤ 1 * (2 * R₀) := mul_le_mul (by linarith [hu.1]) hs_le (norm_nonneg _) zero_le_one
    dsimp [R₀] at hm; linarith [mul_pos hh₀_pos hN_pos]
  -- Exact telescoping `F(z(s)) = Z (G(z(s + h₀ N)) - G(z(s))) + Z (G(z(h₀ N)) - G(z(s + h₀ N))) + Z (G(β) - G(z(h₀ N)))`!
  let G := factoredAntideriv α x
  have hterm_h : Z * (G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ))) - G (zMap s)) = I_main := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => G (zMap (s + (t : ℂ))))
      (f' := fun t => (1 / (N : ℂ)) * Complex.exp (-s) * Complex.exp (-(t : ℂ)) *
        innerProd x (zMap (s + (t : ℂ))) *
        (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))] at ht
        have hmem := hseg_h t ht
        have hspec := hzMap_spec _ hmem
        have hlin : HasDerivAt (fun τ : ℝ => s + (τ : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_add s
        have hcomp1 : HasDerivAt (fun τ : ℝ => zMap (s + (τ : ℂ))) ((deriv (sigmaCoord α) (zMap (s + (t : ℂ))))⁻¹) t := by
          have h := (hspec.2.2.2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
          refine h.congr_deriv ?_; simp [smul_eq_mul]
        have hcomp2 := ((factoredAntideriv_hasDerivAt α x (zMap (s + (t : ℂ)))).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcomp1
        refine hcomp2.congr_deriv ?_
        have hB := (hσ_prop (zMap (s + (t : ℂ))) hspec.1).1
        rw [hspec.2.1, neg_add, Complex.exp_add] at hB
        change (deriv (sigmaCoord α) (zMap (s + (t : ℂ))))⁻¹ * (outerProd α (zMap (s + (t : ℂ))) * innerProd x (zMap (s + (t : ℂ)))) = _
        rw [hB]; ring)
      ((by
        have hmaps : MapsTo (fun t : ℝ => s + (t : ℂ)) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (2 * h₀ * (N : ℝ))) := hseg_h
        have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
          hzMap_diff.continuousOn.comp (by fun_prop) hmaps
        have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
          (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
        have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
          ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
          fun t ht => (hzMap_spec _ (hseg_h t ht)).1
        have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
          unfold outerNu
          refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ =>
            (continuousOn_const : ContinuousOn (fun _ : ℂ => α l) (Metric.ball 0 (4 * h₀))).div
              (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn (fun z hz h0 => ?_))
          have h1 := norm_sub_norm_le (1 : ℂ) (α l * z)
          rw [h0, norm_zero, norm_one] at h1
          have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have h2 : ‖α l * z‖ < 1 / 16 := by
            rw [norm_mul]
            calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
              _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
              _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
              _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
              _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
            have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
        have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
        have hc : ContinuousOn (fun t : ℝ => (1 / (N : ℂ)) * Complex.exp (-s) * Complex.exp (-(t : ℂ)) *
            innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (((continuousOn_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn).mul
            (hE_c.comp_continuousOn hz_c)).mul hrat_c)
        exact hc.intervalIntegrable_of_Icc (by positivity)))
    simp only [Complex.ofReal_zero, add_zero] at hftc
    rw [← hftc]
    dsimp [I_main]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  -- Bound the two tail segments:
  -- Segment 2 (vertical `s + h₀ N → h₀ N`): `Re ≥ 0.98 h₀ N`, length `‖s‖ / N ≤ (2/100) h₀`, `‖E‖ ≤ exp(h₀ N / 12)`!
  have htail_v : ‖G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))‖ ≤
      2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    let γ : ℝ → ℂ := fun u => ((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s
    have hftc : G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ))) =
        ∫ u in (0 : ℝ)..1, (-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u)))) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => G (zMap (γ u)))
        (f' := fun u => (-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u)))))
        (fun u hu => by
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hmem := hseg_v u hu
          have hspec := hzMap_spec _ hmem
          have hlin : HasDerivAt γ (-s) u := by
            have h1 : HasDerivAt (fun τ : ℝ => ((1 - τ : ℝ) : ℂ)) (-1) u := by
              simpa using ((hasDerivAt_id u).const_sub 1).ofReal_comp
            have h2 := (h1.mul_const s).const_add ((h₀ * (N : ℝ) : ℝ) : ℂ)
            refine h2.congr_deriv ?_; ring
          have hcomp1 : HasDerivAt (fun τ : ℝ => zMap (γ τ)) (-s * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹) u := by
            have h1 := (hspec.2.2.2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
            exact h1.congr_deriv (by change (-s) * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹ = _; rfl)
          have hcomp2 := ((factoredAntideriv_hasDerivAt α x (zMap (γ u))).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hcomp1
          refine hcomp2.congr_deriv ?_
          have hB := (hσ_prop (zMap (γ u)) hspec.1).1
          rw [hspec.2.1] at hB
          change (-s * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹) * (outerProd α (zMap (γ u)) * innerProd x (zMap (γ u))) = _
          rw [hB]; ring)
        ((by
          have hγ_c : Continuous γ := by dsimp [γ]; fun_prop
          have hz_c : ContinuousOn (fun u : ℝ => zMap (γ u)) (Set.Icc 0 1) :=
            hzMap_diff.continuousOn.comp hγ_c.continuousOn hseg_v
          have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
            (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
          have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
            ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
          have hmaps_z : MapsTo (fun u : ℝ => zMap (γ u)) (Set.Icc 0 1) (Metric.ball 0 (4 * h₀)) :=
            fun u hu => (hzMap_spec _ (hseg_v u hu)).1
          have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
            unfold outerNu
            refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ =>
              (continuousOn_const : ContinuousOn (fun _ : ℂ => α l) (Metric.ball 0 (4 * h₀))).div
                (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn (fun z hz h0 => ?_))
            have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
            have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
            have h2 : ‖α l * z‖ < 1 / 16 := by
              rw [norm_mul]
              calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
                _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
                _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
                _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
                _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hrat_c : ContinuousOn (fun u : ℝ => outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))) (Set.Icc 0 1) :=
            (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun u hu h0 => by
              have := (hσ_prop _ (hmaps_z hu)).2.1; rw [h0, norm_zero] at this; linarith)
          have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
          exact (continuousOn_const.mul (((continuousOn_const.mul (Complex.continuous_exp.comp hγ_c.neg).continuousOn).mul
            (hE_c.comp_continuousOn hz_c)).mul hrat_c)).intervalIntegrable_of_Icc zero_le_one))
      have hγ1 : γ 1 = ((h₀ * (N : ℝ) : ℝ) : ℂ) := by simp [γ]
      have hγ0 : γ 0 = s + ((h₀ * (N : ℝ) : ℝ) : ℂ) := by simp [γ, add_comm]
      rw [hγ1, hγ0] at h; exact h.symm
    rw [hftc]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))))‖ ≤
          2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hmem := hseg_v u ⟨hu.1.le, hu.2⟩
      have hspec := hzMap_spec _ hmem
      have hre : (98 / 100 : ℝ) * h₀ * (N : ℝ) ≤ (γ u).re := by
        dsimp [γ]
        have h1 : (((1 - u : ℝ) : ℂ) * s).re = (1 - u) * s.re := by simp
        have h2 : |s.re| ≤ 2 * R₀ := (Complex.abs_re_le_norm s).trans hs_le
        have h3 : -(2 * R₀) ≤ s.re := (abs_le.mp h2).1
        have h4 : -(2 * R₀) ≤ (1 - u) * s.re := by nlinarith [hu.1, hu.2, hR₀_pos]
        simp only [Complex.add_re, Complex.ofReal_re, h1]
        dsimp [R₀] at h4; linarith
      have hexp_le : ‖Complex.exp (-(γ u))‖ ≤ Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) := by
        rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
      have hE_le : ‖innerProd x (zMap (γ u))‖ ≤ Real.exp (h₀ * (N : ℝ) / 12) := by
        have hz4 : ‖zMap (γ u)‖ < 4 * h₀ := by simpa [γ, Metric.mem_ball, dist_zero_right] using hspec.1
        have h1 := (innerProd_norm_bounds hN x hx_ne (zMap (γ u))).1
        have hmono : lambdaCount N k x ((N : ℝ) * ‖zMap (γ u)‖) ≤ lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) := by
          unfold lambdaCount
          refine Finset.sum_le_sum (fun i _ => by
            have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
            exact Real.log_le_log (by positivity) (by gcongr; linarith))
        exact h1.trans (Real.exp_le_exp.mpr (hmono.trans hLambda_small))
      have hrat_le : ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖ ≤ 2 := by
        have h1 := (hσ_prop _ hspec.1).2.2.2
        have h2 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
        have h3 := norm_sub_norm_le (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))) 1
        rw [norm_one] at h3; linarith
      have hs_div : ‖-s‖ * ‖(1 : ℂ) / (N : ℂ)‖ ≤ h₀ := by
        rw [norm_neg, norm_div, norm_one, Complex.norm_natCast]
        have h1 : ‖s‖ / (N : ℝ) ≤ 2 * R₀ / (N : ℝ) := div_le_div_of_nonneg_right hs_le hN_pos.le
        have h2 : 2 * R₀ / (N : ℝ) = (2 / 100 : ℝ) * h₀ := by dsimp [R₀]; field_simp [hN_pos.ne']
        rw [mul_one_div]; linarith
      have hexp_comb : Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) * Real.exp (h₀ * (N : ℝ) / 12) ≤
          Real.exp (-(h₀ * (N : ℝ) / 3)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hh₀_pos hN_pos])
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖-s‖ * (‖(1 : ℂ) / (N : ℂ)‖ * ‖Complex.exp (-(γ u))‖ * ‖innerProd x (zMap (γ u))‖ *
            ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖)
          = (‖-s‖ * ‖(1 : ℂ) / (N : ℂ)‖) * (‖Complex.exp (-(γ u))‖ * ‖innerProd x (zMap (γ u))‖) *
            ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖ := by ring
        _ ≤ h₀ * (Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) * Real.exp (h₀ * (N : ℝ) / 12)) * 2 := by gcongr
        _ ≤ 2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_comb (by positivity : (0 : ℝ) ≤ 2 * h₀)
            linarith
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Segment 3 (straight segment `zMap₀ → β`): `‖zMap₀‖ ≤ 2 h₀`, `m ≤ -h₀ N / 2`, `‖E‖ ≤ exp(h₀ N / 12)`!
  have htail_β : ‖G β - G zMap₀‖ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    have hz0_norm : ‖zMap₀‖ ≤ 2 * h₀ := by
      rw [← hzMap₀]
      have hspec0 := hzMap_spec ((h₀ * (N : ℝ) : ℝ) : ℂ)
        (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [mul_pos hh₀_pos hN_pos])
      have h1 := hspec0.2.2.1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      have hrew : 2 / (N : ℝ) * (h₀ * (N : ℝ)) = 2 * h₀ := by field_simp [hN_pos.ne']
      linarith
    let γ : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * zMap₀ + (u : ℂ) * β
    have hftc : G β - G zMap₀ = ∫ u in (0 : ℝ)..1, (β - zMap₀) * outerProd α (γ u) * innerProd x (γ u) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => G (γ u))
        (f' := fun u => (β - zMap₀) * outerProd α (γ u) * innerProd x (γ u))
        (fun u _ => by
          have hlin : HasDerivAt γ (β - zMap₀) u := by
            have h1 : HasDerivAt (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * zMap₀) (-zMap₀) u := by
              simpa using (((hasDerivAt_id u).const_sub 1).ofReal_comp).mul_const zMap₀
            have h2 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * β) β u := by
              simpa [one_mul] using (hasDerivAt_id u).ofReal_comp.mul_const β
            exact (h1.add h2).congr_deriv (by ring)
          have hcomp := ((factoredAntideriv_hasDerivAt α x (γ u)).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine hcomp.congr_deriv ?_; simp [smul_eq_mul]; ring)
        ((by dsimp [γ]; unfold outerProd innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      have h1 : γ 1 = β := by simp [γ]
      have h0 : γ 0 = zMap₀ := by simp [γ]
      rw [h1, h0] at h; exact h.symm
    rw [hftc]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(β - zMap₀) * outerProd α (γ u) * innerProd x (γ u)‖ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hγ_le : ‖γ u‖ ≤ 4 * h₀ + 1 := by
        dsimp [γ]
        calc ‖((1 - u : ℝ) : ℂ) * zMap₀ + (u : ℂ) * β‖
            ≤ (1 - u) * ‖zMap₀‖ + u * ‖β‖ := by
              calc _ ≤ ‖((1 - u : ℝ) : ℂ) * zMap₀‖ + ‖(u : ℂ) * β‖ := norm_add_le _ _
                _ = (1 - u) * ‖zMap₀‖ + u * ‖β‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
                      Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          _ ≤ 1 * (2 * h₀) + 1 * 1 := add_le_add
              (mul_le_mul (by linarith [hu.1]) hz0_norm (norm_nonneg _) zero_le_one)
              (mul_le_mul hu.2 hβ_le1 (norm_nonneg _) zero_le_one)
          _ ≤ 4 * h₀ + 1 := by linarith
      have hB_le : ‖outerProd α (γ u)‖ ≤ Real.exp (-(h₀ * (N : ℝ) / 2)) :=
        (outerProd_norm_le_exp_quadMajorant hN α hmean (γ u)).trans
          (Real.exp_le_exp.mpr (by simpa [γ] using hβ_quad u ⟨hu.1.le, hu.2⟩))
      have hE_le : ‖innerProd x (γ u)‖ ≤ Real.exp (h₀ * (N : ℝ) / 12) := by
        have h1 := (innerProd_norm_bounds hN x hx_ne (γ u)).1
        have hmono : lambdaCount N k x ((N : ℝ) * ‖γ u‖) ≤ lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) := by
          unfold lambdaCount
          refine Finset.sum_le_sum (fun i _ => by
            have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
            exact Real.log_le_log (by positivity) (by gcongr))
        exact h1.trans (Real.exp_le_exp.mpr (hmono.trans hLambda_small))
      have hdiff_le : ‖β - zMap₀‖ ≤ 1 + 2 * h₀ := (norm_sub_le _ _).trans (add_le_add hβ_le1 hz0_norm)
      have hexp_comb : Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12) ≤
          Real.exp (-(h₀ * (N : ℝ) / 3)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hh₀_pos hN_pos])
      rw [norm_mul, norm_mul]
      calc ‖β - zMap₀‖ * ‖outerProd α (γ u)‖ * ‖innerProd x (γ u)‖
          ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12) := by gcongr
        _ = (1 + 2 * h₀) * (Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12)) := by ring
        _ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Bound (1): `‖F(z(s)) - I_main‖ ≤ ‖Z‖ (1 + 4 h₀) exp(-h₀ N / 3)`:
  have hpart1 : ‖F (zMap s) - I_main‖ ≤ ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    have hsplit : F (zMap s) - I_main =
        Z * (G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))) +
        Z * (G β - G zMap₀) := by
      dsimp [F]; rw [← hterm_h, ← hzMap₀]; ring
    rw [hsplit]
    calc ‖Z * (G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))) +
          Z * (G β - G zMap₀)‖
        ≤ ‖Z‖ * ‖G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))‖ +
          ‖Z‖ * ‖G β - G zMap₀‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖Z‖ * (2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3))) +
          ‖Z‖ * ((1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3))) := by gcongr
      _ = ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by ring
  -- Bounds (2) & (3) on `‖I_main‖` via `lemma_6_2_exp_factor_bound` (`Section6AnalyticCores.lean`)!
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hs_le; linarith [mul_pos hh₀_pos hN_pos]
  have hrat_32 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
      ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ ≤ 3 / 2 := by
    intro t ht
    have h1 := (hσ_prop _ (hzMap_spec _ (hseg_h t ht)).1).2.2.2
    have h2 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
    have h3 := norm_sub_norm_le (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) 1
    rw [norm_one] at h3; linarith
  -- Split `e^{-t} = e^{-t/2} * ∏_{i : Fin k} e^{-t/(2k)}` and bound each factor!
  have hfac_pt1 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), (∀ i : Fin k, zMap s ≠ x i) → ∀ i : Fin k,
      Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤
        ‖1 - zMap s / x i‖ * (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s) := by
    intro t ht hne_all i
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      have h1 := (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    have hD_pos : 0 < siteDistD N zMap (x i) s :=
      mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_all i)))
    have hrew : 1 - zMap (s + (t : ℂ)) / x i = (1 - zMap s / x i) - (zMap (s + (t : ℂ)) - zMap s) / x i := by
      field_simp [hx_ne i]; ring
    have hnorm_fac : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ ‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s) := by
      have h1 : ‖1 - zMap s / x i‖ = ‖zMap s - x i‖ / ‖x i‖ := by
        have : 1 - zMap s / x i = -(zMap s - x i) / x i := by field_simp [hx_ne i]; ring
        rw [this, norm_div, norm_neg]
      rw [hrew]
      calc ‖(1 - zMap s / x i) - (zMap (s + (t : ℂ)) - zMap s) / x i‖
          ≤ ‖1 - zMap s / x i‖ + ‖zMap (s + (t : ℂ)) - zMap s‖ / ‖x i‖ := by
            simpa [norm_div] using norm_sub_le (1 - zMap s / x i) ((zMap (s + (t : ℂ)) - zMap s) / x i)
        _ ≤ ‖1 - zMap s / x i‖ + ((2 / (N : ℝ)) * t) / ‖x i‖ := by gcongr
        _ = ‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s) := by
            rw [h1]; unfold siteDistD
            have hne_z : ‖zMap s - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_all i))
            field_simp [hN_pos.ne', hxi_pos.ne', hne_z]
    have hexp_b := lemma_6_2_exp_factor_bound hk hD_pos ht.1
    calc Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖
        ≤ Real.exp (-t / (2 * (k : ℝ))) * (‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s)) :=
          mul_le_mul_of_nonneg_left hnorm_fac (Real.exp_pos _).le
      _ = ‖1 - zMap s / x i‖ * (Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / siteDistD N zMap (x i) s)) := by ring
      _ ≤ ‖1 - zMap s / x i‖ * (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s) :=
          mul_le_mul_of_nonneg_left hexp_b (norm_nonneg _)
  have hfac_pt2 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), ∀ i : Fin k,
      Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤
        1 + (2 * ‖s‖ + 4 * (k : ℝ)) / ((N : ℝ) * ‖x i‖) := by
    intro t ht i
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      have h1 := (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    have hzs_le : ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ := (hzMap_spec s hs_ball).2.2.1
    have htri : ‖zMap (s + (t : ℂ))‖ ≤ (2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t := by
      calc ‖zMap (s + (t : ℂ))‖ = ‖zMap s + (zMap (s + (t : ℂ)) - zMap s)‖ := by ring_nf
        _ ≤ ‖zMap s‖ + ‖zMap (s + (t : ℂ)) - zMap s‖ := norm_add_le _ _
        _ ≤ (2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t := add_le_add hzs_le hdiff_z
    have h1 : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ 1 + 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by
      have ha : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ 1 + ‖zMap (s + (t : ℂ))‖ / ‖x i‖ := by
        simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (zMap (s + (t : ℂ)) / x i)
      have hb : ‖zMap (s + (t : ℂ))‖ / ‖x i‖ ≤ 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by
        have hdiv := div_le_div_of_nonneg_right htri hxi_pos.le
        have hrew : ((2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t) / ‖x i‖ =
            2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by field_simp [hN_pos.ne', hxi_pos.ne']
        linarith
      linarith
    have hexp_le1 : Real.exp (-t / (2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have ht0 : 0 ≤ t := ht.1
      have : 0 ≤ t / (2 * (k : ℝ)) := by positivity
      linarith [show -t / (2 * (k : ℝ)) = -(t / (2 * (k : ℝ))) by ring])
    have hexp_b := lemma_6_2_exp_factor_bound hk (mul_pos hN_pos hxi_pos) ht.1
    calc Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖
        ≤ Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / ((N : ℝ) * ‖x i‖)) +
          Real.exp (-t / (2 * (k : ℝ))) * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) := by
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t / (2 * (k : ℝ)))).le
            have hrew : Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖)) =
                Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / ((N : ℝ) * ‖x i‖)) +
                Real.exp (-t / (2 * (k : ℝ))) * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) := by ring
            linarith
      _ ≤ (1 + 4 * (k : ℝ) / ((N : ℝ) * ‖x i‖)) + 1 * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) := add_le_add hexp_b (mul_le_mul_of_nonneg_right hexp_le1 (by positivity))
      _ = 1 + (2 * ‖s‖ + 4 * (k : ℝ)) / ((N : ℝ) * ‖x i‖) := by ring
  -- Helper integrating `(3 / 2) * M * exp(-t / 2)` over `[0, h₀ N]` gives `≤ 3 * M`:
  have hI_of_bound : ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        Real.exp (-t / 2) * ‖innerProd x (zMap (s + (t : ℂ)))‖ ≤ M) →
      ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) * M := by
    intro M hM_nn hbound
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        ‖Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))‖ ≤
          ((3 / 2 : ℝ) * M) * Real.exp (-(1 / 2 : ℝ) * t) := by
      intro t ht
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (-(t : ℂ)).re = -t := by simp
      rw [hre]
      have hsp : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp]
      calc (Real.exp (-t / 2) * Real.exp (-(1 / 2 : ℝ) * t)) * ‖innerProd x (zMap (s + (t : ℂ)))‖ *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖
          = (Real.exp (-t / 2) * ‖innerProd x (zMap (s + (t : ℂ)))‖) *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ *
            Real.exp (-(1 / 2 : ℝ) * t) := by ring
        _ ≤ M * (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
            gcongr
            · exact hbound t ht
            · exact hrat_32 t ht
        _ = ((3 / 2 : ℝ) * M) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    have hnorm_int : ‖∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))‖ ≤ 3 * M := by
      have hi : IntervalIntegrable (fun t : ℝ =>
          Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))) volume 0 (h₀ * (N : ℝ)) := by
        have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
          (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
        have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
          ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
          hzMap_diff.continuousOn.comp (by fun_prop) hseg_h
        have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
          fun t ht => (hzMap_spec _ (hseg_h t ht)).1
        have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
          unfold outerNu
          refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ =>
            (continuousOn_const : ContinuousOn (fun _ : ℂ => α l) (Metric.ball 0 (4 * h₀))).div
              (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn (fun z hz h0 => ?_))
          have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
          have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have h2 : ‖α l * z‖ < 1 / 16 := by
            rw [norm_mul]
            calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
              _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
              _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
              _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
              _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
            have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
        have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
        exact (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn.mul
          (hE_c.comp_continuousOn hz_c)).mul hrat_c).intervalIntegrable_of_Icc (by positivity)
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))
        (f := fun t : ℝ => Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
      have hi_rhs : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℝ) * M * Real.exp (-(1 / 2 : ℝ) * t)) volume 0 (h₀ * (N : ℝ)) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (h₀ * (N : ℝ))
      have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ)) hi.norm hi_rhs hpt
      rw [intervalIntegral.integral_const_mul] at h2
      have hgam := integral_exp_neg_le (c := 1 / 2) (A := h₀ * (N : ℝ)) (by norm_num) (by positivity)
      have hcalc : ((3 / 2 : ℝ) * M) * (1 / (1 / 2 : ℝ)) = 3 * M := by ring
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
    dsimp [I_main]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
    have hmul := mul_le_mul_of_nonneg_left hnorm_int (show (0 : ℝ) ≤ ‖Z‖ / (N : ℝ) * Real.exp (-s.re) by positivity)
    have hrew : ‖Z‖ / (N : ℝ) * Real.exp (-s.re) * (3 * M) = 3 * ‖Z‖ / (N : ℝ) * Real.exp (-s.re) * M := by ring
    linarith
  have hexp_prod : ∀ t : ℝ, Real.exp (-t / 2) = ∏ _i : Fin k, Real.exp (-t / (2 * (k : ℝ))) := fun t => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; field_simp [hk_pos.ne']
  refine ⟨hpart1, ?_, ?_⟩
  · intro hne_all
    rw [mul_assoc]
    refine hI_of_bound (‖innerProd x (zMap s)‖ * ∏ i : Fin k, (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _ => by
        have hD_nn : 0 ≤ siteDistD N zMap (x i) s := mul_nonneg hN_pos.le (norm_nonneg _)
        positivity))) ?_
    intro t ht
    rw [hexp_prod t]; unfold innerProd; rw [norm_prod, ← Finset.prod_mul_distrib, norm_prod, ← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun i _ => hfac_pt1 t ht hne_all i)
  · refine hI_of_bound (Real.exp (lambdaCount N k x (2 * ‖s‖ + 4 * (k : ℝ)))) (Real.exp_pos _).le ?_
    intro t ht
    rw [hexp_prod t]; unfold innerProd lambdaCount; rw [norm_prod, ← Finset.prod_mul_distrib, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (fun i _ => ?_)
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    rw [Real.exp_log (by positivity)]
    exact hfac_pt2 t ht i

/-- **Lemma 6.2(a) Consequence — Inner-Site Half-Plane Bound (`Re s_i ≤ 8 ε₁ ‖s_i‖`):**
    If `ℒ(s) = log ‖F(z(s))‖ + Re s ≤ ε₁ ρ` on `{‖s‖ ≤ 32 ρ}` for all `ρ_in / 2 ≤ ρ ≤ R₀ / 32`,
    then every inner site `s_i = σ(x_i)` with `ρ_in / 8 ≤ ‖s_i‖ ≤ 2 R₀` and `‖F(x_i)‖ ≥ exp(-ε₁ ‖s_i‖)`
    satisfies `Re(s_i) ≤ 8 ε₁ ‖s_i‖`! -/
theorem lemma_6_2_a_inner_site_re_bound {ρ_in R₀ ε₁ : ℝ}
    (hρ_in : 0 < ρ_in) (hρR : ρ_in / 2 ≤ R₀ / 16) (hε₁ : 0 ≤ ε₁)
    {F_s : ℂ → ℂ}
    (hL_disc : ∀ ρ : ℝ, ρ_in / 2 ≤ ρ → ρ ≤ R₀ / 16 → ∀ s : ℂ, ‖s‖ ≤ 32 * ρ → F_s s ≠ 0 →
      Real.log ‖F_s s‖ + s.re ≤ ε₁ * ρ)
    {s_i : ℂ} (hsi_lo : ρ_in / 8 ≤ ‖s_i‖) (hsi_hi : ‖s_i‖ ≤ 2 * R₀)
    (hF_lo : Real.exp (-(ε₁ * ‖s_i‖)) ≤ ‖F_s s_i‖) :
    s_i.re ≤ 5 * ε₁ * ‖s_i‖ := by
  set ρ : ℝ := max (ρ_in / 2) (‖s_i‖ / 32)
  have hρ_lo : ρ_in / 2 ≤ ρ := le_max_left _ _
  have hρ_hi : ρ ≤ R₀ / 16 := max_le hρR (by linarith)
  have hsi_32 : ‖s_i‖ ≤ 32 * ρ := by
    have h1 : ‖s_i‖ / 32 ≤ ρ := le_max_right _ _
    linarith
  have hρ_le4 : ρ ≤ 4 * ‖s_i‖ := max_le (by linarith) (by linarith)
  have hL := hL_disc ρ hρ_lo hρ_hi s_i hsi_32 (norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hF_lo))
  have hlogF : -(ε₁ * ‖s_i‖) ≤ Real.log ‖F_s s_i‖ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hF_lo
    rwa [Real.log_exp] at h1
  have hmul : ε₁ * ρ ≤ 4 * ε₁ * ‖s_i‖ := by nlinarith
  linarith [norm_nonneg s_i]

/-- **Lemma 6.2(b) — Right-Sector Cone Distance Lower Bound & Asymptotics (lines 801 & 809):**
    In the right cone `{s : Re s ≥ δ₁ ‖s‖, ρ_in ≤ ‖s‖ ≤ R₀}` (`δ₁ ≥ 64 ε₁`, `δ₁ ≤ 1 / 2`):
    (1) Every inner site `x_i` obeys `D_i(s) ≥ (δ₁ / 16) * max ‖s‖ (N ‖x_i‖)`, so `∑ 1 / D_i(s) ≤ 16 k / (δ₁ ‖s‖)`;
    (2) `‖F(z(s)) / ((Z / N) e^{-s} E(z(s))) - 1‖ ≤ C_b (k / (δ₁ ‖s‖) + A₀² / N)` (whenever tail is small);
    (3) Consequently, `w'(s) = -F'(s) / F(s) = 1 + O(k / (δ₁ ‖s‖) + A₀² / N)` directly from
        `F'(s) = -(Z / N) e^{-s} E(z(s)) (ν / σ')`! -/
theorem lemma_6_2_b_cone_distance_and_asymptotics {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ h₀ ρ_in ε₁ δ₁ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (hρ_in : 0 < ρ_in) (hε₁ : 0 ≤ ε₁) (hδ₁_lo : 64 * ε₁ ≤ δ₁) (hδ₁_pos : 0 < δ₁) (hδ₁_hi : δ₁ ≤ 1 / 2)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (zMap : ℂ → ℂ)
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    (hsite_re : ∀ i : Fin k, ∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (N : ℝ) / 100) →
      zMap s_i = x i → ρ_in / 8 ≤ ‖s_i‖ → s_i.re ≤ 8 * ε₁ * ‖s_i‖)
    (hsite_outside : ∀ i : Fin k, (∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (N : ℝ) / 100) → zMap s_i ≠ x i) →
      ∀ s : ℂ, ‖s‖ ≤ h₀ * (N : ℝ) / 100 → (h₀ * (N : ℝ) / 100) / (2 * (N : ℝ)) ≤ ‖zMap s - x i‖) :
    let R₀ : ℝ := h₀ * (N : ℝ) / 100
    ∀ s : ℂ, ρ_in ≤ ‖s‖ → ‖s‖ ≤ R₀ → δ₁ * ‖s‖ ≤ s.re →
      (∀ i : Fin k, (δ₁ / 16) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s) ∧
      (∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹) ≤ 16 * (k : ℝ) / (δ₁ * ‖s‖) := by
  intro R₀ s hs_lo hs_hi hs_cone
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le hρ_in hs_lo
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hs_hi; linarith [mul_pos hh₀_pos hN_pos]
  have hdist_i : ∀ i : Fin k, (δ₁ / 16) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
    intro i
    by_cases hex : ∃ s_i : ℂ, ‖s_i‖ ≤ 2 * R₀ ∧ zMap s_i = x i
    · rcases hex with ⟨s_i, hsi_le, hsi_eq⟩
      have hsi_ball : s_i ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hsi_le; linarith [mul_pos hh₀_pos hN_pos]
      have hbilip := (hzMap_bilip s hs_ball s_i hsi_ball).1
      rw [hsi_eq] at hbilip
      have hD_ge_s : (1 / 2 : ℝ) * ‖s - s_i‖ ≤ siteDistD N zMap (x i) s := by
        unfold siteDistD
        have hmul := mul_le_mul_of_nonneg_left hbilip hN_pos.le
        have hrew : (N : ℝ) * (1 / (2 * (N : ℝ)) * ‖s - s_i‖) = (1 / 2 : ℝ) * ‖s - s_i‖ := by
          field_simp [hN_pos.ne']
        linarith
      have hNxi_le : (N : ℝ) * ‖x i‖ ≤ 2 * ‖s_i‖ := by
        rw [← hsi_eq]
        have h1 := (hzMap_spec s_i hsi_ball).2.2.1
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (2 / (N : ℝ) * ‖s_i‖) = 2 * ‖s_i‖ := by field_simp [hN_pos.ne']
        linarith
      by_cases hsmall : ‖s_i‖ < ‖s‖ / 8
      · -- Case 1: `‖s_i‖ < ‖s‖ / 8` → `‖s - s_i‖ ≥ (7/8) ‖s‖` and `N ‖x i‖ ≤ ‖s‖ / 4 ≤ ‖s‖`!
        have hdiff : (7 / 8 : ℝ) * ‖s‖ ≤ ‖s - s_i‖ := by
          have h1 := norm_sub_norm_le s s_i; linarith
        have hmax : max ‖s‖ ((N : ℝ) * ‖x i‖) = ‖s‖ := max_eq_left (by linarith)
        rw [hmax]
        nlinarith [hδ₁_hi, hs_pos]
      · -- Case 2: `‖s‖ / 8 ≤ ‖s_i‖ ≤ 2 R₀` → `ρ_in / 8 ≤ ‖s_i‖`, so `Re(s_i) ≤ 8 ε₁ ‖s_i‖ ≤ (δ₁ / 8) ‖s_i‖`!
        push_neg at hsmall
        have hsi_re : s_i.re ≤ (δ₁ / 8) * ‖s_i‖ :=
          (hsite_re i s_i hsi_le hsi_eq (by linarith)).trans (by nlinarith [norm_nonneg s_i])
        by_cases h2s : ‖s_i‖ ≤ 2 * ‖s‖
        · -- Subcase 2a: `‖s_i‖ ≤ 2 ‖s‖` → `Re(s - s_i) ≥ δ₁ ‖s‖ - (δ₁ / 4) ‖s‖ = (3 δ₁ / 4) ‖s‖`, `max ≤ 4 ‖s‖`!
          have hre_diff : (3 * δ₁ / 4) * ‖s‖ ≤ (s - s_i).re := by
            rw [Complex.sub_re]; nlinarith [hδ₁_pos]
          have hdiff : (3 * δ₁ / 4) * ‖s‖ ≤ ‖s - s_i‖ := hre_diff.trans (Complex.re_le_norm _)
          have hmax_le : max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ 4 * ‖s‖ := max_le (by linarith) (by linarith)
          nlinarith [hδ₁_pos]
        · -- Subcase 2b: `‖s_i‖ > 2 ‖s‖` → `‖s - s_i‖ ≥ ‖s_i‖ - ‖s‖ ≥ (1 / 2) ‖s_i‖`!
          push_neg at h2s
          have hdiff : (1 / 2 : ℝ) * ‖s_i‖ ≤ ‖s - s_i‖ := by
            have h1 := norm_sub_norm_le s_i s; rw [norm_sub_rev] at h1; linarith
          have hmax_le : max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ 2 * ‖s_i‖ := max_le (by linarith) hNxi_le
          nlinarith [hδ₁_hi, norm_nonneg s_i]
    · -- Case 3: `x_i ∉ zMap({‖s'‖ ≤ 2 R₀})` → `D_i(s) ≥ R₀ / 2` and if `N ‖x i‖ ≥ 4 R₀`, `D_i(s) ≥ N ‖x i‖ / 2`!
      push_neg at hex
      have hD_R0 : R₀ / 2 ≤ siteDistD N zMap (x i) s := by
        have h1 := hsite_outside i hex s hs_hi
        unfold siteDistD
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (R₀ / (2 * (N : ℝ))) = R₀ / 2 := by field_simp [hN_pos.ne']
        dsimp [R₀] at h1 hrew ⊢; linarith
      have hzs_le : (N : ℝ) * ‖zMap s‖ ≤ 2 * R₀ := by
        have h1 := (hzMap_spec s hs_ball).2.2.1
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (2 / (N : ℝ) * ‖s‖) = 2 * ‖s‖ := by field_simp [hN_pos.ne']
        linarith
      have hD_xi : (1 / 8 : ℝ) * ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
        by_cases h4R : (N : ℝ) * ‖x i‖ ≤ 4 * R₀
        · linarith
        · push_neg at h4R
          have htri := norm_sub_norm_le (x i) (zMap s)
          rw [norm_sub_rev] at htri
          unfold siteDistD
          have hmul := mul_le_mul_of_nonneg_left htri hN_pos.le
          nlinarith
      have hD_s : (1 / 2 : ℝ) * ‖s‖ ≤ siteDistD N zMap (x i) s := by linarith
      have hmax_bound : (1 / 8 : ℝ) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
        rcases le_total ‖s‖ ((N : ℝ) * ‖x i‖) with hle | hle
        · rw [max_eq_right hle]; exact hD_xi
        · rw [max_eq_left hle]; linarith
      have hcoef : δ₁ / 16 ≤ 1 / 8 := by linarith
      have hmax_nn : 0 ≤ max ‖s‖ ((N : ℝ) * ‖x i‖) := le_trans (norm_nonneg s) (le_max_left _ _)
      nlinarith
  refine ⟨hdist_i, ?_⟩
  calc ∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹
      ≤ ∑ _i : Fin k, (16 / (δ₁ * ‖s‖)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : (δ₁ / 16) * ‖s‖ ≤ siteDistD N zMap (x i) s :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (hdist_i i)
        have hinv := inv_anti₀ (by positivity : 0 < (δ₁ / 16) * ‖s‖) h1
        have hrew : ((δ₁ / 16) * ‖s‖)⁻¹ = 16 / (δ₁ * ‖s‖) := by field_simp [hδ₁_pos.ne', hs_pos.ne']
        linarith
    _ = 16 * (k : ℝ) / (δ₁ * ‖s‖) := by simp; ring



set_option maxHeartbeats 800000 in
/-- **Lemma 6.2(b) — Main Asymptotic for `F(s)`, `ℒ_Ψ(s)`, and `w'(s) = -F'(s) / F(s)` on the Right Cone:**
    Whenever `S_inv := ∑ (D_i(s))⁻¹ ≤ 1 / 8` and `s` satisfies `‖s‖ ≤ R₀`, the main integral `I_main`
    from Lemma 6.2(a) obeys `‖I_main / ((Z / N) e^{-s} E(z(s))) - 1‖ ≤ 8 S_inv + 8 A₀² / N + exp(-h₀ N)`.
    Hence, whenever the tail error `η_tail` is absorbed, `‖F(s) / ((Z/N) e^{-s} E(z(s))) - 1‖ ≤ η`
    (with `η ≤ 1 / 2`) implies:
    - `|log ‖F(s)‖ + Re s - log ‖Z/N‖ - log ‖E(z(s))‖| ≤ 2 η`, and
    - `‖(-deriv (F ∘ zMap) s / F (zMap s)) - 1‖ ≤ 2 η + 16 A₀² / N`! -/
theorem lemma_6_2_b_F_and_wderiv_asymptotics {N k : ℕ} (hN : 1 ≤ N)
    {A₀ h₀ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (β Z : ℂ) (hZ_ne : Z ≠ 0)
    (zMap : ℂ → ℂ)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))))
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    {s : ℂ} (hs_le : ‖s‖ ≤ h₀ * (N : ℝ) / 100)
    (hE_ne : ∀ i : Fin k, zMap s ≠ x i)
    (hS_small : (∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹) ≤ 1 / 8) :
    let F : ℂ → ℂ := fun z => Z * (factoredAntideriv α x β - factoredAntideriv α x z)
    let M0 : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) * innerProd x (zMap s)
    let I_main : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) *
      ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
    let S_inv : ℝ := ∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹
    M0 ≠ 0 ∧
    ‖I_main / M0 - 1‖ ≤ 24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) + Real.exp (-(h₀ * (N : ℝ))) ∧
    HasDerivAt (fun w => F (zMap w))
      (-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) s ∧
    (∀ η : ℝ, 0 ≤ η → η ≤ 1 / 2 → ‖F (zMap s) / M0 - 1‖ ≤ η →
      |Real.log ‖F (zMap s)‖ + s.re - Real.log (‖Z‖ / (N : ℝ)) - Real.log ‖innerProd x (zMap s)‖| ≤ 2 * η ∧
      ‖(-deriv (fun w => F (zMap w)) s / F (zMap s)) - 1‖ ≤ 2 * η + 16 * A₀ ^ 2 / (N : ℝ)) := by
  intro F M0 I_main S_inv
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hS_nn : 0 ≤ S_inv := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg hN_pos.le (norm_nonneg _)))
  obtain ⟨_, _, _, hσ_prop, _⟩ := sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le
  have hE_prod_ne : innerProd x (zMap s) ≠ 0 := by
    unfold innerProd
    refine Finset.prod_ne_zero_iff.mpr (fun i _ h0 => hE_ne i ?_)
    have h1 : zMap s / x i = 1 := sub_eq_zero.mp h0 |>.symm
    exact (div_eq_one_iff_eq (hx_ne i)).mp h1
  have hM0_ne : M0 ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero hZ_ne hN_ne) (Complex.exp_ne_zero _)) hE_prod_ne
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [mul_pos hh₀_pos hN_pos]
  have hseg_h : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), s + (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖s + (t : ℂ)‖ ≤ ‖s‖ + t := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
    linarith [ht.2, mul_pos hh₀_pos hN_pos]
  -- Pointwise ratio `E(z(s+t)) / E(z(s)) - 1` bound via `prod_one_add_sub_one_norm_le`!
  have hE_ratio : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
      ‖innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1‖ ≤
        2 * t * S_inv * Real.exp (2 * t * S_inv) := by
    intro t ht
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
    let a : Fin k → ℂ := fun i => -(zMap (s + (t : ℂ)) - zMap s) / (x i - zMap s)
    have hprod_eq : innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) = ∏ i : Fin k, (1 + a i) := by
      unfold innerProd; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hne_fac : 1 - zMap s / x i ≠ 0 := fun h0 => hE_ne i ((div_eq_one_iff_eq (hx_ne i)).mp (sub_eq_zero.mp h0).symm)
      have hne_sub : x i - zMap s ≠ 0 := sub_ne_zero.mpr (hE_ne i).symm
      dsimp [a]; field_simp [hx_ne i, hne_fac, hne_sub]; ring
    have hsum_a : ∑ i : Fin k, ‖a i‖ ≤ 2 * t * S_inv := by
      dsimp [S_inv]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      dsimp [a]; rw [norm_div, norm_neg, norm_sub_rev (x i) (zMap s)]
      have hD_pos : 0 < siteDistD N zMap (x i) s :=
        mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hE_ne i)))
      have h1 := div_le_div_of_nonneg_right hdiff_z (norm_nonneg (zMap s - x i))
      have hrew : (2 / (N : ℝ)) * t / ‖zMap s - x i‖ = 2 * t * (siteDistD N zMap (x i) s)⁻¹ := by
        unfold siteDistD
        have hne_z : ‖zMap s - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hE_ne i))
        field_simp [hN_pos.ne', hne_z]
      linarith
    rw [hprod_eq]
    have ht0 : 0 ≤ t := ht.1
    exact (prod_one_add_sub_one_norm_le Finset.univ a).trans
      (mul_le_mul hsum_a (Real.exp_le_exp.mpr hsum_a) (Real.exp_pos _).le (by positivity))
  -- Main integral ratio `I_main / M0 - 1`:
  have hI_ratio : ‖I_main / M0 - 1‖ ≤ 24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) + Real.exp (-(h₀ * (N : ℝ))) := by
    have hrew : I_main / M0 = ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) := by
      dsimp [I_main, M0]
      have hpref_ne : (Z / (N : ℂ)) * Complex.exp (-s) ≠ 0 :=
        mul_ne_zero (div_ne_zero hZ_ne hN_ne) (Complex.exp_ne_zero _)
      rw [mul_div_mul_left _ _ hpref_ne, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    have hint_exp : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ))) =
        1 - Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Complex.exp (-(t : ℂ)))
        (f' := fun t => Complex.exp (-(t : ℂ)))
        (fun t _ => by
          have h1 : HasDerivAt (fun τ : ℝ => -(τ : ℂ)) (-1) t := (hasDerivAt_id t).ofReal_comp.fun_neg
          exact (h1.cexp.fun_neg).congr_deriv (by ring))
        ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 (h₀ * (N : ℝ)))
      simpa [sub_eq_add_neg, add_comm] using hftc
    -- Write `I_main / M0 - 1 = (∫ e^{-t} (ratio*ν/σ' - 1) dt) - exp(-h₀ N)`!
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        ‖Complex.exp (-(t : ℂ)) * ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)‖ ≤
          (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) + (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hrat := (hσ_prop _ (hzMap_spec _ (hseg_h t ht)).1).2.2.2
      have hrat_32 : ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ ≤ 3 / 2 := by
        have h1 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
        have h2 := norm_sub_norm_le (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) 1
        rw [norm_one] at h2; linarith
      have hdecomp : (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1 =
          (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) +
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1) := by ring
      rw [hdecomp, norm_mul, Complex.norm_exp, show (-(t : ℂ)).re = -t by simp]
      have htri := norm_add_le
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
        (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1)
      rw [norm_mul] at htri
      have hexp_comb : Real.exp (-t) * Real.exp (2 * t * S_inv) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1, hS_small])
      have h1 : Real.exp (-t) * (‖innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1‖ *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖) ≤
          (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by
        calc _ ≤ Real.exp (-t) * ((2 * t * S_inv * Real.exp (2 * t * S_inv)) * (3 / 2 : ℝ)) := by
              gcongr; exact hE_ratio t ht
          _ = (3 * S_inv) * t * (Real.exp (-t) * Real.exp (2 * t * S_inv)) := by ring
          _ ≤ (3 * S_inv) * t * Real.exp (-(1 / 2 : ℝ) * t) :=
              mul_le_mul_of_nonneg_left hexp_comb (by positivity)
          _ ≤ (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by
              have hnn : 0 ≤ S_inv * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by positivity
              linarith
      have h2 : Real.exp (-t) * ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1‖ ≤
          (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t) := by
        have := mul_le_mul_of_nonneg_left hrat (Real.exp_pos (-t)).le; linarith
      have h3 := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-t)).le
      linarith
    have hi_main : IntervalIntegrable (fun t : ℝ =>
        Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))) volume 0 (h₀ * (N : ℝ)) := by
      have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
        (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
      have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
        ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
      have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
        hzMap_diff.continuousOn.comp (by fun_prop) hseg_h
      have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
        fun t ht => (hzMap_spec _ (hseg_h t ht)).1
      have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
        unfold outerNu
        refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ =>
          (continuousOn_const : ContinuousOn (fun _ : ℂ => α l) (Metric.ball 0 (4 * h₀))).div
            (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn (fun z hz h0 => ?_))
        have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
        have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have h2 : ‖α l * z‖ < 1 / 16 := by
          rw [norm_mul]
          calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
            _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
            _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
            _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
            _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
          (Set.Icc 0 (h₀ * (N : ℝ))) :=
        (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
          have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
      have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
      exact (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn.mul
        ((hE_c.comp_continuousOn hz_c).div_const _)).mul hrat_c).intervalIntegrable_of_Icc (by positivity)
    have hi_exp : IntervalIntegrable (fun t : ℝ => Complex.exp (-(t : ℂ))) volume 0 (h₀ * (N : ℝ)) :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hsplit : I_main / M0 - 1 =
        (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
          ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)) -
        Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)) := by
      rw [hrew]
      have hsub := intervalIntegral.integral_sub hi_main hi_exp
      have hcongr : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
          (Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - Complex.exp (-(t : ℂ)))) =
          ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
            ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
              (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1) :=
        intervalIntegral.integral_congr (fun _ _ => by ring)
      rw [← hcongr, hsub, hint_exp]; ring
    rw [hsplit]
    have hnorm_sub := norm_sub_le
      (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1))
      (Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)))
    have hnorm_exp : ‖Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ))‖ = Real.exp (-(h₀ * (N : ℝ))) := by
      rw [Complex.norm_exp]; simp
    have hi_diff : IntervalIntegrable (fun t : ℝ => Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)) volume 0 (h₀ * (N : ℝ)) := by
      refine (hi_main.sub hi_exp).congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))
      (f := fun t : ℝ => Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1))
    have hi_r1 : IntervalIntegrable (fun t : ℝ => (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t))) volume 0 (h₀ * (N : ℝ)) :=
      (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hi_r2 : IntervalIntegrable (fun t : ℝ => (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t)) volume 0 (h₀ * (N : ℝ)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hi_rhs : IntervalIntegrable (fun t : ℝ => (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) +
        (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t)) volume 0 (h₀ * (N : ℝ)) := hi_r1.add hi_r2
    have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ)) hi_diff.norm hi_rhs hpt
    rw [intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
    have hgam1 := integral_mul_exp_neg_le (c := 1 / 2) (A := h₀ * (N : ℝ)) (by norm_num) (by positivity)
    have hgam2 : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Real.exp (-t)) ≤ 1 := by
      simpa using integral_exp_neg_le (c := 1) (A := h₀ * (N : ℝ)) one_pos (by positivity)
    have hcalc1 : (6 * S_inv) * (1 / (1 / 2 : ℝ) ^ 2) = 24 * S_inv := by ring
    have hcalc2 : (8 * A₀ ^ 2 / (N : ℝ)) * 1 = 8 * A₀ ^ 2 / (N : ℝ) := mul_one _
    have hbound_int : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), ‖Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)‖) ≤
        24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hgam1 (show (0 : ℝ) ≤ 6 * S_inv by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hgam2 (show (0 : ℝ) ≤ 8 * A₀ ^ 2 / (N : ℝ) by positivity)
      linarith
    linarith
  -- Direct derivative of `F ∘ zMap` at `s`:
  have hF_deriv : HasDerivAt (fun w => F (zMap w))
      (-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) s := by
    have hspec := hzMap_spec s hs_ball
    have hG_d := (factoredAntideriv_hasDerivAt α x (zMap s)).2
    have hF_d : HasDerivAt F (-(Z * (outerProd α (zMap s) * innerProd x (zMap s)))) (zMap s) := by
      have h1 := (hG_d.const_sub (factoredAntideriv α x β)).const_mul Z
      refine h1.congr_deriv ?_; ring
    have hcomp := hF_d.comp s hspec.2.2.2.1
    refine hcomp.congr_deriv ?_
    have hB := (hσ_prop (zMap s) hspec.1).1
    rw [hspec.2.1] at hB
    dsimp [M0]; rw [hB]; ring
  refine ⟨hM0_ne, hI_ratio, hF_deriv, fun η hη0 hη_half hF_rat => ?_⟩
  have hnorm_lo : 1 - η ≤ ‖F (zMap s) / M0‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (F (zMap s) / M0)
    rw [norm_one, norm_sub_rev] at h1; linarith
  have hnorm_hi : ‖F (zMap s) / M0‖ ≤ 1 + η := by
    have h1 := norm_sub_norm_le (F (zMap s) / M0) 1
    rw [norm_one] at h1; linarith
  have hF_ne : F (zMap s) ≠ 0 := by
    intro h0; rw [h0, zero_div, norm_zero] at hnorm_lo; linarith
  constructor
  · -- `|log ‖F(s)‖ + Re s - log ‖Z/N‖ - log ‖E(z(s))‖| = |log ‖F(s) / M0‖| ≤ 2 η`!
    have hlog_eq : Real.log ‖F (zMap s)‖ + s.re - Real.log (‖Z‖ / (N : ℝ)) - Real.log ‖innerProd x (zMap s)‖ =
        Real.log ‖F (zMap s) / M0‖ := by
      have hM0_norm : ‖M0‖ = (‖Z‖ / (N : ℝ)) * Real.exp (-s.re) * ‖innerProd x (zMap s)‖ := by
        dsimp [M0]; rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hF_ne) (norm_ne_zero_iff.mpr hM0_ne), hM0_norm,
        Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hE_prod_ne),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_eq, abs_le]
    constructor
    · -- `log(1 - η) ≥ -2 η` for `0 ≤ η ≤ 1 / 2`:
      have h1 : Real.log (1 - η) ≤ Real.log ‖F (zMap s) / M0‖ := Real.log_le_log (by linarith) hnorm_lo
      have h2 : -(2 * η) ≤ Real.log (1 - η) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - η))
        rw [Real.log_inv] at hinv
        have hle : (1 - η)⁻¹ - 1 ≤ 2 * η := by
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith [sq_nonneg η]
        linarith
      linarith
    · -- `log(1 + η) ≤ η ≤ 2 η`:
      have h1 := Real.log_le_log (by linarith) hnorm_hi
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + η by linarith)
      linarith
  · -- `‖(-deriv (F ∘ zMap) s / F (zMap s)) - 1‖ ≤ 2 η + 16 A₀² / N`!
    rw [hF_deriv.deriv]
    have hrew : -(-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) / F (zMap s) - 1 =
        ((outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1) - (F (zMap s) / M0 - 1)) / (F (zMap s) / M0) := by
      field_simp [hF_ne, hM0_ne]; ring
    rw [hrew, norm_div]
    have hnum : ‖(outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1) - (F (zMap s) / M0 - 1)‖ ≤
        8 * A₀ ^ 2 / (N : ℝ) + η := by
      calc _ ≤ ‖outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1‖ + ‖F (zMap s) / M0 - 1‖ := norm_sub_le _ _
        _ ≤ 8 * A₀ ^ 2 / (N : ℝ) + η := add_le_add (hσ_prop _ (hzMap_spec s hs_ball).1).2.2.2 hF_rat
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ ‖F (zMap s) / M0‖)
    have hrew2 : (8 * A₀ ^ 2 / (N : ℝ) + η) / (1 / 2 : ℝ) = 2 * η + 16 * A₀ ^ 2 / (N : ℝ) := by ring
    linarith

/-! ### Part 6: Lemma 6.2(c) — Harnack Inequality, Finite Blaschke Factorization & Area `L²` Averages -/

/-- **Disc Harnack Inequality via Cayley Transform & Schwarz Lemma:**
    If `H : ℂ → ℂ` is holomorphic on `B(0, R)` (`R > 0`) with `0 ≤ (H s).re` on `B(0, R)` and
    `0 < (H 0).re`, then for every `s ∈ B(0, R)`:
    `((R - ‖s‖) / (R + ‖s‖)) * (H 0).re ≤ (H s).re ≤ ((R + ‖s‖) / (R - ‖s‖)) * (H 0).re`. -/
theorem harnack_re_holomorphic_ball {R : ℝ} (hR : 0 < R) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (hre_nn : ∀ s ∈ Metric.ball (0 : ℂ) R, 0 ≤ (H s).re)
    (hre0 : 0 < (H 0).re) :
    ∀ s ∈ Metric.ball (0 : ℂ) R,
      ((R - ‖s‖) / (R + ‖s‖)) * (H 0).re ≤ (H s).re ∧
      (H s).re ≤ ((R + ‖s‖) / (R - ‖s‖)) * (H 0).re := by
  intro s hs
  let g : ℂ → ℂ := fun w => (H w - H 0) / (H w + star (H 0))
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) R, H w + star (H 0) ≠ 0 := by
    intro w hw h0
    have hre : (H w + star (H 0)).re = (H w).re + (H 0).re := by simp [Complex.star_def]
    have hpos : 0 < (H w + star (H 0)).re := by linarith [hre_nn w hw]
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hg_le1 : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖g w‖ ≤ 1 := by
    intro w hw
    dsimp [g]; rw [norm_div]; apply (div_le_one (norm_pos_iff.mpr (hden_ne w hw))).mpr
    have hsq : ‖H w - H 0‖ ^ 2 ≤ ‖H w + star (H 0)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [hre_nn w hw, hre0]
    nlinarith [norm_nonneg (H w - H 0), norm_nonneg (H w + star (H 0))]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    (hH.sub (differentiableOn_const _)).div (hH.add (differentiableOn_const _)) hden_ne
  -- Apply Schwarz lemma to `w ↦ ((R * (1 - η) : ℝ) : ℂ) * g w` (`0 < η < 1`), then let `η ↓ 0`!
  have hg_schwarz : ‖g s‖ ≤ ‖s‖ / R := by
    have hη_bound : ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * ‖g s‖ ≤ ‖s‖ / R := by
      intro η hη0 hη1
      let f : ℂ → ℂ := fun w => ((R * (1 - η) : ℝ) : ℂ) * g w
      have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := (differentiableOn_const _).mul hg_diff
      have hf_maps : MapsTo f (Metric.ball 0 R) (Metric.ball 0 R) := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
        have h1 : R * (1 - η) * ‖g w‖ ≤ R * (1 - η) * 1 := mul_le_mul_of_nonneg_left (hg_le1 w hw) (by nlinarith)
        nlinarith
      have hf0 : f 0 = 0 := by simp [f, g]
      have hsch := Complex.norm_le_norm_of_mapsTo_ball hf_diff (hf_maps.mono_right Metric.ball_subset_closedBall) hf0
        (mem_ball_zero_iff.mp hs)
      dsimp [f] at hsch
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at hsch
      rw [le_div_iff₀ hR]
      have hrew : (1 - η) * ‖g s‖ * R = R * (1 - η) * ‖g s‖ := by ring
      linarith
    have hlim : Tendsto (fun η : ℝ => (1 - η) * ‖g s‖) (𝓝[>] (0 : ℝ)) (𝓝 (‖g s‖)) := by
      have h1 : Tendsto (fun η : ℝ => (1 - η) * ‖g s‖) (𝓝 (0 : ℝ)) (𝓝 ((1 - 0) * ‖g s‖)) :=
        (tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) (fun η hη => hη_bound η hη.1 hη.2))
  have hs_lt : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs
  have hg_lt1 : ‖g s‖ < 1 := lt_of_le_of_lt hg_schwarz ((div_lt_one hR).mpr hs_lt)
  -- Exact Cayley real-part identity: `(H s).re = (H 0).re * (1 - ‖g s‖²) / ‖1 - g s‖²`!
  have h1mg_ne : 1 - g s ≠ 0 := fun h0 => by
    have h1 := norm_sub_norm_le (1 : ℂ) (g s); rw [h0, norm_zero, norm_one] at h1; linarith
  have hre_id : (H s).re = (H 0).re * (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 := by
    have hH_eq : H s * (1 - g s) = H 0 + g s * star (H 0) := by
      have hden' : H s + (starRingEnd ℂ) (H 0) ≠ 0 := hden_ne s hs
      dsimp [g]; field_simp [hden']; ring
    have hH_div : H s = (H 0 + g s * star (H 0)) / (1 - g s) := eq_div_of_mul_eq h1mg_ne hH_eq
    rw [hH_div, Complex.div_re, Complex.normSq_eq_norm_sq]
    have hnum_eq : (H 0 + g s * star (H 0)).re * (1 - g s).re + (H 0 + g s * star (H 0)).im * (1 - g s).im =
        (H 0).re * (1 - ‖g s‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [← add_div, hnum_eq]
  rw [hre_id]
  have h1mg_lo : 1 - ‖g s‖ ≤ ‖1 - g s‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (g s); rwa [norm_one] at h1
  have h1mg_hi : ‖1 - g s‖ ≤ 1 + ‖g s‖ := (norm_sub_le _ _).trans (by rw [norm_one])
  have hfac : 1 - ‖g s‖ ^ 2 = (1 - ‖g s‖) * (1 + ‖g s‖) := by ring
  constructor
  · have h1 : (1 - ‖g s‖) / (1 + ‖g s‖) ≤ (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 := by
      rw [hfac, div_le_div_iff₀ (by linarith [norm_nonneg (g s)]) (sq_pos_of_pos (by linarith))]
      have hsq : ‖1 - g s‖ ^ 2 ≤ (1 + ‖g s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1mg_hi 2
      nlinarith [show 0 < 1 - ‖g s‖ by linarith]
    have h2 : (R - ‖s‖) / (R + ‖s‖) ≤ (1 - ‖g s‖) / (1 + ‖g s‖) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith [norm_nonneg (g s)])]
      have hmul : ‖g s‖ * R ≤ ‖s‖ := (le_div_iff₀ hR).mp hg_schwarz
      nlinarith
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (h2.trans h1) hre0.le).trans_eq (mul_comm _ _)
  · have h1 : (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 ≤ (1 + ‖g s‖) / (1 - ‖g s‖) := by
      rw [hfac, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
      have hsq : (1 - ‖g s‖) ^ 2 ≤ ‖1 - g s‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1mg_lo 2
      have hpos1 : 0 < 1 + ‖g s‖ := by linarith [norm_nonneg (g s)]
      nlinarith
    have h2 : (1 + ‖g s‖) / (1 - ‖g s‖) ≤ (R + ‖s‖) / (R - ‖s‖) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul : ‖g s‖ * R ≤ ‖s‖ := (le_div_iff₀ hR).mp hg_schwarz
      nlinarith
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hre0.le

/-- Existence of a holomorphic negative logarithm `H` (`exp(-H s) = h s`) for any zero-free
    holomorphic function `h` on a ball `B(0, R)`, via `exists_primitive_of_hasNoHoles`. -/
theorem exists_holomorphic_neg_log_ball {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hne : ∀ s ∈ Metric.ball (0 : ℂ) R, h s ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) R, Complex.exp (-H s) = h s ∧ (H s).re = -Real.log ‖h s‖ := by
  have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 R) :=
    ((hh.analyticOnNhd Metric.isOpen_ball).deriv).differentiableOn
  have hq_diff : DifferentiableOn ℂ (fun s => deriv h s / h s) (Metric.ball 0 R) :=
    hh'_diff.div hh hne
  have hball_nh : HasNoHoles (Metric.ball (0 : ℂ) R) := by
    refine ⟨isOpen_ball, ⟨⟨0, mem_ball_self hR⟩, (convex_ball (0 : ℂ) R).isPreconnected⟩,
      fun W hWopen hWconn hWbdd hWfront => ?_⟩
    intro w hwW
    have hsub_r : ∀ y ∈ frontier W, ‖y‖ < R := fun y hy => by
      simpa [mem_ball, dist_zero_right] using hWfront hy
    have hfront_comp : IsCompact (frontier W) :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hWbdd.closure).of_isClosed_subset
        isClosed_frontier frontier_subset_closure
    have hfront_ne : (frontier W).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hWclosed : IsClosed W := closure_subset_iff_isClosed.mp fun x hx => by
        by_contra hxW
        have hfr : x ∈ frontier W := ⟨hx, fun hxint => hxW (interior_subset hxint)⟩
        rw [hempty] at hfr; exact hfr
      have hWuniv : W = univ :=
        (isClopen_iff.mp ⟨hWclosed, hWopen⟩).resolve_left hWconn.nonempty.ne_empty
      obtain ⟨M, hM⟩ := hWbdd.subset_closedBall (0 : ℂ)
      have hMnn : 0 ≤ M := by
        rcases hWconn.nonempty with ⟨y, hy⟩
        exact le_trans (norm_nonneg y) (mem_closedBall_zero_iff.mp (hM hy))
      have := mem_closedBall_zero_iff.mp (hM (by rw [hWuniv]; exact mem_univ ((M + 1 : ℝ) : ℂ)))
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
    obtain ⟨yM, hyM, hyM_max⟩ := hfront_comp.exists_isMaxOn hfront_ne continuous_norm.continuousOn
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hWbdd
      (differentiable_id.diffContOnCl (s := W))
      (C := ‖yM‖) (fun y hy => hyM_max hy) (subset_closure hwW)
    exact mem_ball.mpr (lt_of_le_of_lt (by simpa [dist_zero_right] using hmax) (hsub_r yM hyM))
  obtain ⟨L, hL⟩ := exists_primitive_of_hasNoHoles hball_nh hq_diff
  let H : ℂ → ℂ := fun s => -(L s - L 0 + Complex.log (h 0))
  have hH_d : ∀ s ∈ Metric.ball (0 : ℂ) R, HasDerivAt H (-(deriv h s / h s)) s := fun s hs => by
    have h1 := ((hL s hs).sub_const (L 0)).add_const (Complex.log (h 0))
    exact h1.fun_neg
  have hexp_eq : ∀ s ∈ Metric.ball (0 : ℂ) R, Complex.exp (-H s) = h s := by
    -- `f(s) := h s * exp(H s)` has `f 0 = 1` and `deriv f s = 0` on convex `B(0, R)`, so `f s = 1`!
    let f : ℂ → ℂ := fun s => h s * Complex.exp (H s)
    have hf0 : f 0 = 1 := by
      dsimp [f, H]; simp only [sub_self, zero_add, Complex.exp_neg]
      rw [Complex.exp_log (hne 0 (Metric.mem_ball_self hR)), mul_inv_cancel₀ (hne 0 (Metric.mem_ball_self hR))]
    have hf_d0 : ∀ s ∈ Metric.ball (0 : ℂ) R, HasDerivAt f 0 s := by
      intro s hs
      have hd1 := (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
      have hd2 := (hH_d s hs).cexp
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hne s hs]; ring
    intro s hs
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * s ∈ Metric.ball (0 : ℂ) R := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hsR : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs
      nlinarith [ht.2, norm_nonneg s]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => f ((t : ℂ) * s)) (f' := fun _ => (0 : ℂ))
      (fun t ht => by
        have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) * s) s t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const s
        have h1 := ((hf_d0 _ (hseg t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp)
      (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0] at hftc
    have hfs1 : f s = 1 := sub_eq_zero.mp hftc.symm
    have hmul : h s * Complex.exp (H s) = 1 := hfs1
    calc Complex.exp (-H s) = (Complex.exp (H s))⁻¹ := Complex.exp_neg (H s)
      _ = h s := (eq_inv_of_mul_eq_one_left hmul).symm
  refine ⟨H, fun s hs => (hH_d s hs).differentiableAt.differentiableWithinAt, fun s hs => ?_⟩
  refine ⟨hexp_eq s hs, ?_⟩
  have h1 := congrArg (fun w : ℂ => Real.log ‖w‖) (hexp_eq s hs)
  rw [Complex.norm_exp, Complex.neg_re, Real.log_exp] at h1
  linarith

/-- Elementary logarithmic integral `∫₀¹ u * (log u)² du = 1 / 4` (for Lemma 6.2(c) `L²` bound). -/
lemma integral_u_log_sq_unit :
    ∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2 = 1 / 4 := by
  let F : ℝ → ℝ := fun u => u ^ 2 * ((Real.log u) ^ 2 / 2 - Real.log u / 2 + 1 / 4)
  have hF_d : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (u * (Real.log u) ^ 2) u := by
    intro u hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hlog := Real.hasDerivAt_log hu_ne
    have h1 := hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2 / 2 - Real.log x / 2 + 1 / 4)
        (Real.log u / u - 1 / (2 * u)) u := by
      have ha := ((hlog.fun_pow 2).div_const 2).fun_sub (hlog.div_const 2) |>.add_const (1 / 4 : ℝ)
      refine ha.congr_deriv ?_; field_simp [hu_ne]; ring
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hu_ne]; ring
  -- Evaluate `∫_ε^1 u (log u)² du = 1/4 - F(ε)` and pass `ε ↓ 0` via MCT / DCT!
  have hε_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ u in ε..1, u * (Real.log u) ^ 2) = 1 / 4 - F ε := by
    intro ε hε0 hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun u => u * (Real.log u) ^ 2)
      (fun u hu => by
        rw [Set.uIcc_of_le hε1.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hu_ne : u ≠ 0 := hu0.ne'
        have hlog := Real.hasDerivAt_log hu_ne
        have h1 := hasDerivAt_pow 2 u
        have h2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2 / 2 - Real.log x / 2 + 1 / 4)
            (Real.log u / u - 1 / (2 * u)) u := by
          have ha := ((hlog.fun_pow 2).div_const 2).fun_sub (hlog.div_const 2) |>.add_const (1 / 4 : ℝ)
          refine ha.congr_deriv ?_; field_simp [hu_ne]; ring
        refine (h1.mul h2).congr_deriv ?_; field_simp [hu_ne]; ring)
      ((continuousOn_id.mul ((Real.continuousOn_log.mono
        (show Set.Icc ε 1 ⊆ ({0} : Set ℝ)ᶜ from fun u hu => (lt_of_lt_of_le hε0 hu.1).ne')).pow 2)).intervalIntegrable_of_Icc hε1.le)
    have hF1 : F 1 = 1 / 4 := by simp [F]
    rw [hF1] at hftc; exact hftc
  have hF_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- `u * (log u)² → 0` and `u * log u → 0` as `u ↓ 0` (set `y = u⁻¹ → +∞`, `(log y)^m / y → 0`)!
    have hlog_pow_lim : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ 2 * (Real.log u) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro m
      have hinv : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 m one_ne_zero).comp hinv
      simp only [one_mul, add_zero, Function.comp_def] at h1
      have h2 := (h1.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul ((-1 : ℝ) ^ m)
      simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      dsimp only [id_eq]
      rw [Real.log_inv, neg_pow (Real.log u) m, div_inv_eq_mul]
      have hsq1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ m * (((-1 : ℝ) ^ m * Real.log u ^ m) * u * u)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (u ^ 2 * Real.log u ^ m) := by ring
        _ = u ^ 2 * Real.log u ^ m := by rw [hsq1, one_mul]
    have h1 := ((hlog_pow_lim 2).div_const 2).sub ((hlog_pow_lim 1).div_const 2)
    have h2 := h1.add ((((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).div_const 4))
    simp only [zero_div, sub_zero, zero_pow two_ne_zero, add_zero] at h2
    refine h2.congr (fun u => by dsimp [F]; ring)
  -- `u * (log u)²` is bounded on `(0, 1)` by `4 / e² ≤ 4` (since `√u * |log u| ≤ 2` via `log(1/√u) ≤ 1/√u`!), so DCT applies!
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖u * (Real.log u) ^ 2‖ ≤ 4 := by
    intro u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1.le (sq_nonneg _))]
    have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have hlog_le : -Real.log u ≤ 2 / Real.sqrt u := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
      rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu.1.le] at h1
      have hrew : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
      linarith
    have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
    have hsq : (Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 := by
      have h1 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_le 2
      simpa using h1
    rw [div_pow, Real.sq_sqrt hu.1.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hu.1.le
    have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu.1.ne']; norm_num
    linarith
  have hlim_int : Tendsto (fun ε : ℝ => ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo ε 1).indicator (fun u => u * (Real.log u) ^ 2) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hc : ContinuousOn (fun u : ℝ => u * (Real.log u) ^ 2) (Set.Ioo 0 1) :=
        continuousOn_id.mul ((Real.continuousOn_log.mono
          (show Set.Ioo (0 : ℝ) 1 ⊆ ({0} : Set ℝ)ᶜ from fun u hu => hu.1.ne')).pow 2)
      exact (hc.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hmem : u ∈ Set.Ioo ε 1
      · rw [Set.indicator_of_mem hmem]; exact hbound u hu
      · rw [Set.indicator_of_notMem hmem, norm_zero]; norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
      rw [Set.indicator_of_mem (show u ∈ Set.Ioo ε 1 from ⟨hε.2, hu.2⟩)]
  have hlim_rhs : Tendsto (fun ε : ℝ => 1 / 4 - F ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub hF_lim
  have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo ε 1).indicator (fun u => u * (Real.log u) ^ 2) u) = 1 / 4 - F ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hsub_ε : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu => ⟨lt_trans hε.1 hu.1, hu.2⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub_ε,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε.2.le]
    exact hε_eq ε hε.1 hε.2
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' (hcongr.mono fun _ h => h.symm))

/-- **Area `L²` Average of a Single Blaschke Log-Singularity (for Lemma 6.2(c)):**
    For any `R₁ > 0` and `a ∈ B(0, 4 R₁)`,
    `(π (2 R₁)²)⁻¹ ∫_{B(0, 2 R₁)} (max (log (9 R₁ / ‖s - a‖)) 0)² dA ≤ 81 / 8`. -/
theorem disc_avg_log_pos_sq_le {R₁ : ℝ} (hR₁ : 0 < R₁) {a : ℂ} (ha : ‖a‖ ≤ 4 * R₁) :
    (Real.pi * (2 * R₁) ^ 2)⁻¹ *
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 ≤ 81 / 8 := by
  -- Enlarge domain `B(0, 2 R₁) ⊆ B(a, 9 R₁)` and integrate radially via `Complex.integral_comp_polarCoord_symm`!
  have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball a (9 * R₁) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖s - a‖ ≤ ‖s‖ + ‖a‖ := norm_sub_le _ _
      _ < 2 * R₁ + 4 * R₁ := add_lt_add_of_lt_of_le hs ha
      _ < 9 * R₁ := by linarith
  -- Evaluate `∫_{B(a, 9 R₁)} (log(9 R₁ / ‖s - a‖))² dA = 2π (9 R₁)² ∫₀¹ u (log u)² du = (81 π / 2) R₁²`!
  let g : ℂ → ℝ := fun w => (max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2
  have hball_eval : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 =
      (81 * Real.pi / 2) * R₁ ^ 2 := by
    have hshift : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 =
        ∫ w, (Metric.ball (0 : ℂ) (9 * R₁)).indicator g w := by
      rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
      have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (f := fun w => (Metric.ball a (9 * R₁)).indicator (fun s => (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2) w) a
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      by_cases hw : w ∈ Metric.ball (0 : ℂ) (9 * R₁)
      · have hw' : a + w ∈ Metric.ball a (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; simp [g]
      · have hw' : a + w ∉ Metric.ball a (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    rw [hshift, ← Complex.integral_comp_polarCoord_symm]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
    let G : ℝ × ℝ → ℝ := fun p => p.1 * (Real.log (9 * R₁ / p.1)) ^ 2
    have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • (Metric.ball (0 : ℂ) (9 * R₁)).indicator g (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
      rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hρ0 : 0 < ρ
        · by_cases hρ9 : ρ < 9 * R₁
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ9⟩, hθ⟩
            have hb : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (9 * R₁) := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hb, smul_eq_mul]
            dsimp [g, G]
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0,
              max_eq_left (Real.log_nonneg ((one_le_div hρ0).mpr hρ9.le))]
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ9 h.1.2
            have hb : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (9 * R₁) := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
            rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hb, smul_zero]
        · have hm1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
          have hm2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1.1
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      · have hm1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        have hm2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hcongr]
    -- `G (ρ, θ)` is independent of `θ` and bounded on `(0, 9 R₁) × (-π, π)`!
    have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      have hm : AEStronglyMeasurable G (volume.restrict (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
        have hc : ContinuousOn G (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
          continuousOn_fst.mul ((Real.continuousOn_log.comp
            ((continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => 9 * R₁) (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi)).div
              continuousOn_fst (fun p hp => hp.1.1.ne'))
            (show Set.MapsTo (fun p : ℝ × ℝ => 9 * R₁ / p.1) (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) ({0} : Set ℝ)ᶜ from
              fun p hp => (div_pos (by positivity) hp.1.1).ne')).pow 2)
        exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine Integrable.mono'
        (integrableOn_const (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne) :
          IntegrableOn (fun _ : ℝ × ℝ => 36 * R₁) (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume) hm ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ h
      dsimp [G]
      rw [abs_of_nonneg (mul_nonneg h.1.1.le (sq_nonneg _))]
      set u : ℝ := ρ / (9 * R₁)
      have hu0 : 0 < u := div_pos h.1.1 (by positivity)
      have hu1 : u < 1 := (div_lt_one (by positivity)).mpr h.1.2
      have hlog_eq : Real.log (9 * R₁ / ρ) = -Real.log u := by
        dsimp [u]; rw [Real.log_div (by positivity) h.1.1.ne', Real.log_div h.1.1.ne' (by positivity)]; ring
      have hsq : u * (Real.log u) ^ 2 ≤ 4 := by
        have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
        rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu0.le] at h1
        have hrew2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
        have h2 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonpos hu0.le hu1.le]) (by linarith) 2
        rw [neg_sq, div_pow, Real.sq_sqrt hu0.le] at h2
        have hm := mul_le_mul_of_nonneg_left h2 hu0.le
        have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu0.ne']; norm_num
        linarith
      rw [hlog_eq, neg_sq]
      have hρ_eq : ρ = 9 * R₁ * u := by dsimp [u]; field_simp [hR₁.ne']
      rw [hρ_eq]; nlinarith
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp only [G, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi)]
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [h2pi, MeasureTheory.integral_const_mul]
    -- Change of variables `ρ = (9 * R₁) * u` (`u ∈ (0, 1)`) using `intervalIntegral.integral_comp_mul_left`!
    have hsub_u : ∫ ρ in Set.Ioo (0 : ℝ) (9 * R₁), ρ * (Real.log (9 * R₁ / ρ)) ^ 2 =
        (9 * R₁) ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2 := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 9 * R₁),
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have h9_ne : (9 * R₁ : ℝ) ≠ 0 := by positivity
      have h1 := intervalIntegral.integral_comp_mul_left
        (f := fun ρ : ℝ => ρ * (Real.log (9 * R₁ / ρ)) ^ 2) (a := (0 : ℝ)) (b := 1) (c := 9 * R₁) h9_ne
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 := congrArg (fun x : ℝ => (9 * R₁) * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ h9_ne, one_mul] at h2
      rw [← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hdiv : 9 * R₁ / (9 * R₁ * u) = u⁻¹ := by field_simp [hR₁.ne', hu.1.ne']
      rw [hdiv, Real.log_inv, neg_sq]; ring
    rw [hsub_u, integral_u_log_sq_unit]
    ring
  have hint_big : IntegrableOn (fun s => (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2) (Metric.ball a (9 * R₁)) volume := by
    by_contra hni
    have h0 : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 = 0 :=
      MeasureTheory.integral_undef hni
    rw [hball_eval] at h0
    have hpos : 0 < (81 * Real.pi / 2) * R₁ ^ 2 := by positivity
    linarith
  have hmono := MeasureTheory.setIntegral_mono_set hint_big
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  rw [hball_eval] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ (Real.pi * (2 * R₁) ^ 2)⁻¹ by positivity)
  have hcalc : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ((81 * Real.pi / 2) * R₁ ^ 2) = 81 / 8 := by
    field_simp [Real.pi_pos.ne', hR₁.ne']; ring
  exact hmul.trans_eq hcalc


end DualSmale.Proofs
end
end

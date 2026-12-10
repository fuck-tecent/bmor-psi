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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier6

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

set_option maxHeartbeats 2000000 in
/-- **Lemma 6.5(a) (`lem:barrier`, part (a)) — Boundary Trajectory Classification & Label Bounds:**
    For every `s₀ ∈ frontier ℬ ∩ closedBall 0 R` with `F_s s₀ ≠ 0` and `‖F_s s₀‖ < 1` (`g(s₀) > 0`):
    (1) `s₀` ascends to an inner critical site `s_i ∈ B(0, R₀)` with `‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in)`;
    (2) there exists `η > 0` such that for EVERY `s ∈ ℬ ∩ ball s₀ η`, the integer
        `m := round ((w_B s).im / (2 * Real.pi))` satisfies:
        - `‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2) * ‖zMap s_i‖`,
        - `S / 20 ≤ |(m : ℝ)|` and `|(m : ℝ)| ≤ 2 * R₀`,
        - if `‖s₀‖ ≤ K₂ * ρ_in`: `‖zMap s_i‖ ≤ 32 * K₂ * ρ_in / (N : ℝ)`,
        - if `K₂ * ρ_in ≤ ‖s₀‖`: `‖zMap s_i‖ ≤ 512 * Real.pi * |(m : ℝ)| / (N : ℝ)`! -/
theorem lemma_6_5_a_boundary_labels
    {F_s zMap w_B s_loc : ℂ → ℂ} {ρ_in R R₀ δ S K₂ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hρ_in : 0 < ρ_in) (hR : 0 < R) (hR_lo : 2 * ρ_in ≤ R)
    (h64R : 64 * R < R₀) (hδ : δ = 1 / 100) (hS : 40 < S) (hK₂ : 1024 ≤ K₂)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 → deriv F_s q ≠ 0)
    (hB_no_zero : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ,
      ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧ q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))
    (hzMap_le : ∀ s ∈ Metric.ball (0 : ℂ) R₀, ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖)
    (hcrit_F : ∀ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 →
      0 < ‖zMap s_i‖ ∧ ‖zMap s_i‖ ≤ 1 / 10 ∧ ‖F_s s_i - 1‖ ≤ (11 / 10 : ℝ) * ‖zMap s_i‖)
    (hblock : ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      ∀ (K : Set ℂ), IsPreconnected K →
        K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
        ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ ρ → 8 * ρ ≤ ‖z_out‖ → False)
    (hwB_exp : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, Complex.exp (-w_B s) = F_s s)
    (hwB_re : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, (w_B s).re = -Real.log ‖F_s s‖)
    (hwB_im_bdd : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, |(w_B s).im| ≤ 6 * R₀)
    (hwB_inj : InjOn w_B (posPhaseBasin F_s ρ_in R₀ δ))
    (hs_loc_cont : ContinuousOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_inB : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      s_loc w ∈ posPhaseBasin F_s ρ_in R₀ δ ∧ w_B (s_loc w) = w)
    (hwB_Sig_var : ∀ s ∈ rightSector ρ_in R₀ δ, s ∈ posPhaseBasin F_s ρ_in R₀ δ →
      ∀ s' ∈ rightSector ρ_in R₀ δ, s' ∈ posPhaseBasin F_s ρ_in R₀ δ →
      ‖(w_B s' - w_B s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4)
    (s_anchor : ℂ) (hs_anc : s_anchor ∈ rightSector ρ_in R₀ δ)
    (hs_anc_B : s_anchor ∈ posPhaseBasin F_s ρ_in R₀ δ)
    (hs_anc_norm : ‖s_anchor‖ ≤ 32 * ρ_in) (hs_anc_im : (w_B s_anchor).im = 0)
    (hSig_cl_inB : ∀ s ∈ closure (rightSector ρ_in R₀ δ) ∩ Metric.ball (0 : ℂ) R₀,
      2 * ρ_in ≤ ‖s‖ → s ∈ posPhaseBasin F_s ρ_in R₀ δ)
    (hlarge_entry : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, s ∉ rightSector ρ_in R₀ δ → (K₂ / 2) * ρ_in ≤ ‖s‖ → ‖s‖ ≤ 2 * R →
      ∃ s_e ∈ rightSector ρ_in R₀ δ, s_e ∈ posPhaseBasin F_s ρ_in R₀ δ ∧
        (w_B s_e).im = (w_B s).im ∧ (‖s‖ / 10) ≤ |(s_e).im| ∧ ‖s_e‖ ≤ 8 * ‖s‖) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    ∀ s₀ ∈ frontier ℬ, ‖s₀‖ ≤ R → F_s s₀ ≠ 0 → ‖F_s s₀‖ < 1 →
      ∃ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 ∧
        ‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in) ∧
        ∃ η > 0, ∀ s ∈ ℬ ∩ Metric.ball s₀ η,
          let m : ℤ := round ((w_B s).im / (2 * Real.pi))
          ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2 : ℝ) * ‖zMap s_i‖ ∧
          S / 20 ≤ |(m : ℝ)| ∧ |(m : ℝ)| ≤ R₀ + 1 ∧
          (‖s₀‖ ≤ K₂ * ρ_in → ‖zMap s_i‖ ≤ 32 * K₂ * ρ_in / (N : ℝ)) ∧
          (K₂ * ρ_in ≤ ‖s₀‖ → ‖zMap s_i‖ ≤ 1600 * Real.pi * |(m : ℝ)| / (N : ℝ)) := by
  intro ℬ s₀ hs₀_fr hs₀_R hFs₀_ne hFs₀_lt1
  have hR₀ : 0 < R₀ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₀_ball : s₀ ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hs₀_notB : s₀ ∉ ℬ := by
    have h := hs₀_fr.2; rwa [(posPhaseBasin_isOpen hF_diff).interior_eq] at h
  -- Step 1: Find the terminal inner critical site `s_i` (`‖s_i‖ ≤ 8 * max ‖s₀‖ (2 ρ_in)`) with `F_s s_i = exp(-T₀) * F_s s₀` (`T₀ ≥ 0`)!
  have hex_crit : ∃ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 ∧
      ‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in) ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ F_s s_i = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
    by_cases hd0 : deriv F_s s₀ = 0
    · exact ⟨s₀, hs₀_ball, hd0, le_trans (le_max_left _ _) (by linarith [le_max_right ‖s₀‖ (2 * ρ_in)]), 0, le_rfl, by simp⟩
    · obtain ⟨T_max, γ, hTmax_pos, hγ_lift, _, htrich⟩ :=
        maximal_ascLift_trichotomy hR₀ hF_diff hzeros_fin hcrits_fin hs₀_ball hFs₀_ne hd0
      set ρ_s := max ‖s₀‖ (2 * ρ_in)
      have hρs_lo : 2 * ρ_in ≤ ρ_s := le_max_right _ _
      have hρs_hi : 32 * ρ_s < R₀ := by
        have h1 : ρ_s ≤ R := max_le hs₀_R hR_lo
        linarith
      -- Show EVERY `t` in `[0, T_max)` has `γ t ∉ ℬ` and `‖γ t‖ < 8 * ρ_s`!
      have hγ_notB : ∀ (t T : ℝ), 0 ≤ t → t < T → ENNReal.ofReal T ≤ T_max → γ t ∉ ℬ := by
        intro t T ht htT hTle hγt_B
        apply hs₀_notB
        have hlift := hγ_lift T (by linarith) hTle
        rcases hγt_B.2.2.2 with hγt_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hlift.2.1] at hγt_Sig; exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inl hγt_Sig⟩
          · exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inr ⟨t, T, γ, lt_of_le_of_ne ht (Ne.symm ht0), htT, hlift, hγt_Sig⟩⟩
        · let γ_g : ℝ → ℂ := fun u => if u < t then γ u else γ_s (u - t)
          have hst := hlift.2.2.2 t ⟨ht, htT⟩
          have hlg : IsAscLift F_s R₀ s₀ (t + T_s) γ_g := by
            refine ⟨by linarith [hls.1], ?_, ?_, ?_⟩
            · dsimp [γ_g]; by_cases h0 : (0 : ℝ) < t
              · rw [if_pos h0]; exact hlift.2.1
              · have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht; subst ht0; simp [hls.2.1, hlift.2.1]
            · have hc1 : ContinuousOn γ (Set.Icc 0 t) := hlift.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩)
              have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - t)) (Set.Ico t (t + T_s)) :=
                hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
              intro u hu
              by_cases hlt : u < t
              · have hnh : Set.Ico 0 t ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                  rw [mem_nhdsWithin]; exact ⟨Set.Iio t, isOpen_Iio, hlt, fun v ⟨a, b⟩ => ⟨b.1, a⟩⟩
                exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt])
              · by_cases heq : u = t
                · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
                  obtain ⟨d1, hd1, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t ⟨ht, le_rfl⟩) ε hε
                  obtain ⟨d2, hd2, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t ⟨le_rfl, by linarith [hls.1]⟩) ε hε
                  refine ⟨min d1 d2, lt_min hd1 hd2, fun v hv hd => ?_⟩
                  simp only [γ_g, lt_irrefl, ite_false, sub_self, hls.2.1]
                  by_cases hv_lt : v < t
                  · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                  · rw [if_neg hv_lt, ← hls.2.1]; simpa [sub_self] using hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                · have hgt : t < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                  have hnh : Set.Ico t (t + T_s) ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Ioi t, isOpen_Ioi, hgt, fun v ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
                  exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, not_lt.mpr hv.1])) (by simp [γ_g, hlt])
            · intro u hu; dsimp [γ_g]; split_ifs with hlt
              · exact hlift.2.2.2 u ⟨hu.1, lt_trans hlt htT⟩
              · have hge : t ≤ u := not_lt.mp hlt
                have h2 := hls.2.2.2 (u - t) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
                refine ⟨h2.1, ?_, h2.2.2⟩
                rw [h2.2.1, hst.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inr ⟨t + T_e, t + T_s, γ_g, by linarith [hTe_pos], by linarith,
            hlg, by simp [γ_g, not_lt.mpr (show t ≤ t + T_e by linarith [hTe_pos]), hγs_Sig]⟩⟩
      have hγ_stay : ∀ (t T : ℝ), 0 ≤ t → t < T → ENNReal.ofReal T ≤ T_max → ‖γ t‖ < 8 * ρ_s := by
        intro t T ht htT hTle
        by_contra hge; push_neg at hge
        have hlift := hγ_lift T (by linarith) hTle
        let K : Set ℂ := γ '' Set.Icc 0 t
        have hK_conn : IsPreconnected K :=
          isPreconnected_Icc.image γ (hlift.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩))
        have hK_sub : K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ ℬ} := by
          rintro _ ⟨u, hu, rfl⟩
          have hsu := hlift.2.2.2 u ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩
          have hFu_ne : F_s (γ u) ≠ 0 := by rw [hsu.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFs₀_ne
          have hFu_lt1 : ‖F_s (γ u)‖ < 1 := by
            rw [hsu.2.1, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
            have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
            nlinarith [norm_nonneg (F_s s₀)]
          exact ⟨hsu.1, hFu_ne, hFu_lt1, hγ_notB u T hu.1 (lt_of_le_of_lt hu.2 htT) hTle⟩
        exact hblock ρ_s hρs_lo hρs_hi K hK_conn hK_sub s₀ ⟨0, ⟨le_rfl, ht⟩, hlift.2.1⟩
          (γ t) ⟨t, ⟨ht, le_rfl⟩, rfl⟩ (le_max_left _ _) hge
      rcases htrich with hesc | ⟨T₀, s_crit, hTm_eq, hT₀_pos, hsc_ball, hsc_d0, hsc_F, hsc_tend⟩ | ⟨hTtop, q, hq_ball, hFq, hγ_q⟩
      · exfalso
        obtain ⟨t_out, ht_nn, ht_lt, ht_gt⟩ := hesc (8 * ρ_s) (by linarith)
        obtain ⟨e, he_gt, he_lt⟩ := exists_between ht_lt
        have he_top : e ≠ ⊤ := ne_top_of_lt he_lt
        have hT₁_gt : t_out < e.toReal := by
          have he_pos : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le he_gt)) he_top
          rw [← ENNReal.ofReal_toReal he_top] at he_gt
          exact (ENNReal.ofReal_lt_ofReal_iff he_pos).mp he_gt
        have hstay := hγ_stay t_out e.toReal ht_nn hT₁_gt (by rw [ENNReal.ofReal_toReal he_top]; exact he_lt.le)
        linarith
      · have hsc_le : ‖s_crit‖ ≤ 8 * ρ_s :=
          le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsc_tend)
            (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₀_pos) (fun t ht =>
              (hγ_stay t T₀ ht.1 ht.2 (by rw [hTm_eq])).le))
        exact ⟨s_crit, hsc_ball, hsc_d0, hsc_le, T₀, hT₀_pos.le, hsc_F⟩
      · -- Converging to simple zero `q` contradicts `s₀ ∈ frontier ℬ` via `ascLift_open_simple_zero_basin`!
        exfalso
        obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq_ball hFq
          (hzeros_simple q hq_ball hFq) hFs₀_ne (fun T hT => hγ_lift T hT (by rw [hTtop]; exact le_top)) hγ_q
        obtain ⟨s, hsB, hs_ball⟩ := Metric.mem_closure_iff.mp hs₀_fr.1 η hη
        obtain ⟨γ_s, hγs_all, hγs_q⟩ := hopen_q s (by simpa [Metric.mem_ball, dist_comm] using hs_ball)
        exact hB_no_zero s hsB ⟨γ_s, q, hγs_all, hq_ball, hFq, hγs_q⟩
  -- Step 2: Using `s_i` (`‖zMap s_i‖ ≤ 1/10`, `‖F_s s_i - 1‖ ≤ 11/10 * ‖zMap s_i‖`), deduce `‖-Complex.log (F_s s_i)‖ ≤ 13/10 * ‖zMap s_i‖ < 3/2 * ‖zMap s_i‖`!
  rcases hex_crit with ⟨s_i, hsi_ball, hsi_d0, hsi_le, T₀, hT₀_nn, hFsi_eq⟩
  obtain ⟨hzi_pos, hzi_le, hFsi_close⟩ := hcrit_F s_i hsi_ball hsi_d0
  have hlog_si : ‖Complex.log (F_s s_i)‖ ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by
    have h1 := norm_clog_one_add_le_small (u := F_s s_i - 1) (hFsi_close.trans (by nlinarith))
    rw [add_sub_cancel] at h1
    exact h1.trans (by nlinarith)
  have hFsi_ne : F_s s_i ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hFsi_close; linarith
  -- Choose `η > 0` small enough that for EVERY `s ∈ ℬ ∩ ball s₀ η`:
  -- (a) `‖w_B s - 2π i m‖ ≤ 3/2 * ‖zMap s_i‖` (where `m = round ((w_B s).im / (2π))`),
  -- (b) if `K₂ * ρ_in ≤ ‖s₀‖`, then `‖s‖ ≥ (K₂ - 1) * ρ_in` (actually use `K₂ * ρ_in / 2` or handle `‖s‖ ≥ K₂ * ρ_in` cleanly!),
  -- (c) `|m| ≥ S / 20` (by univalence `hwB_inj` + `hwB_chart`!) and `|m| ≤ 2 * R₀` (by `hwB_im_bdd`!).
  set ε_w : ℝ := (1 / 20 : ℝ) * ‖zMap s_i‖
  have hεw_pos : 0 < ε_w := by dsimp [ε_w]; positivity
  -- Note `F_s s₀ / ‖F_s s₀‖ = F_s s_i / ‖F_s s_i‖` (since `F_s s_i = exp(-T₀) * F_s s₀` with `exp(-T₀) > 0`)!
  have hunit_eq : F_s s₀ / (‖F_s s₀‖ : ℂ) = F_s s_i / (‖F_s s_i‖ : ℂ) := by
    rw [hFsi_eq, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_mul]
    have hre_eq : Complex.exp (-(T₀ : ℂ)) = (Real.exp (-T₀) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [hre_eq, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  have hg₀_le_gi : -Real.log ‖F_s s₀‖ ≤ -Real.log ‖F_s s_i‖ := by
    rw [hFsi_eq, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hFs₀_ne), Real.log_exp]
    linarith
  -- By continuity of `F_s` at `s₀`, pick `η > 0` (`η ≤ ‖s₀‖ / 4` if `K₂ ρ_in ≤ ‖s₀‖`) so that for all `s ∈ ball s₀ η`:
  -- `|-log ‖F_s s‖ - (-log ‖F_s s₀‖)| < ε_w` AND `‖(F_s s / ‖F_s s‖) - (F_s s_i / ‖F_s s_i‖)‖ < ε_w / 2`!
  have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs₀_ball)
  have hev_re : ∀ᶠ s in 𝓝 s₀, |-Real.log ‖F_s s‖ - (-Real.log ‖F_s s₀‖)| < ε_w := by
    have h1 : ContinuousAt (fun s => -Real.log ‖F_s s‖) s₀ :=
      (ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg
    have h2 := h1.eventually (Metric.ball_mem_nhds (-Real.log ‖F_s s₀‖) hεw_pos)
    filter_upwards [h2] with s hs
    rw [Real.dist_eq] at hs; exact hs
  have hev_unit : ∀ᶠ s in 𝓝 s₀, ‖F_s s / (‖F_s s‖ : ℂ) - F_s s_i / (‖F_s s_i‖ : ℂ)‖ < ε_w / 2 := by
    have h1 : ContinuousAt (fun s => F_s s / (‖F_s s‖ : ℂ)) s₀ :=
      hFc.div (Complex.continuous_ofReal.continuousAt.comp hFc.norm) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFs₀_ne))
    have h2 := h1.eventually (by dsimp only; rw [hunit_eq]; exact Metric.ball_mem_nhds _ (half_pos hεw_pos))
    simpa [Metric.mem_ball, dist_eq_norm] using h2
  -- Also exclude `s_loc ({0 < Re w ≤ 2, |Im w| ≤ S})`: since `K_loc := s_loc '' ({w | g s₀ / 2 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ S})`
  -- is COMPACT and contained in `ℬ` (hence misses `s₀ ∉ ℬ`!), `dist s₀ K_loc > 0`!
  set g₀ : ℝ := -Real.log ‖F_s s₀‖
  have hg₀_pos : 0 < g₀ := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hFs₀_ne) hFs₀_lt1)
  have hg₀_lt1 : g₀ < 1 := by
    have hlog_re := (Complex.abs_re_le_norm (Complex.log (F_s s_i))).trans hlog_si
    rw [Complex.log_re] at hlog_re
    have hgi : -Real.log ‖F_s s_i‖ ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by linarith [(abs_le.mp hlog_re).1]
    linarith [hg₀_le_gi]
  let W_comp : Set ℂ := Set.Icc (g₀ / 2) 1 ×ℂ Set.Icc (-S) S
  have hW_sub : W_comp ⊆ {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S} := fun w ⟨h1, h2⟩ =>
    ⟨by linarith [h1.1], by linarith [h1.2], abs_le.mpr h2⟩
  have hK_loc_comp : IsCompact (s_loc '' W_comp) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hs_loc_cont.mono hW_sub)
  have hs₀_not_Kloc : s₀ ∉ s_loc '' W_comp := by
    rintro ⟨w, hw, rfl⟩
    exact hs₀_notB (hs_loc_inB w (hW_sub hw).1 (hW_sub hw).2.1 (hW_sub hw).2.2).1
  obtain ⟨η_loc, hη_loc, hball_disj_Kloc⟩ := Metric.isOpen_iff.mp hK_loc_comp.isClosed.isOpen_compl s₀ hs₀_not_Kloc
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hev_re.and hev_unit).and
      ((ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg.eventually
        (Ioo_mem_nhds (show g₀ / 2 < g₀ by linarith) hg₀_lt1)))
  -- Also if `K₂ * ρ_in ≤ ‖s₀‖`, then `s₀ ∉ closure (rightSector ρ_in R₀ δ)` (by `hΣ_cl_inB` since `s₀ ∉ ℬ`!),
  -- so pick `η_Σ > 0` such that `K₂ * ρ_in ≤ ‖s₀‖ → ball s₀ η_Σ ∩ rightSector ρ_in R₀ δ = ∅`!
  have hex_ηSig : ∃ η_Sig > 0, K₂ * ρ_in ≤ ‖s₀‖ → ∀ s ∈ Metric.ball s₀ η_Sig, s ∉ rightSector ρ_in R₀ δ := by
    by_cases hlg : K₂ * ρ_in ≤ ‖s₀‖
    · have hnot_cl : s₀ ∉ closure (rightSector ρ_in R₀ δ) := fun hcl =>
        hs₀_notB (hSig_cl_inB s₀ ⟨hcl, hs₀_ball⟩ (by nlinarith))
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl s₀ hnot_cl
      exact ⟨r, hr, fun _ s hs hsSig => hr_sub hs (subset_closure hsSig)⟩
    · exact ⟨1, one_pos, fun h => absurd h hlg⟩
  obtain ⟨η_Sig, hη_Sig, hball_notSig⟩ := hex_ηSig
  refine ⟨s_i, hsi_ball, hsi_d0, hsi_le, min (min (min η η_loc) η_Sig) (ρ_in / 2),
    lt_min (lt_min (lt_min hη hη_loc) hη_Sig) (half_pos hρ_in), fun s ⟨hsB, hs_ball⟩ => ?_⟩
  have hs_ball1 : s ∈ Metric.ball s₀ η := Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hs_ball
  have hs_ball_loc : s ∈ Metric.ball s₀ η_loc := Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) hs_ball
  have hs_ball_Sig : s ∈ Metric.ball s₀ η_Sig := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hs_ball
  have ⟨⟨hre_near, hunit_near⟩, hre_Ioo⟩ := hη_sub s hs_ball1
  set m : ℤ := round ((w_B s).im / (2 * Real.pi))
  -- Step 2a: Bound `‖w_B s - 2π i m‖ ≤ 3/2 * ‖zMap s_i‖`!
  -- Write `y_rem := (w_B s).im - 2 π m` (`|y_rem| ≤ π`). Note `exp(-i * y_rem) = F_s s / ‖F_s s‖`!
  -- And `exp(i * Complex.arg (F_s s_i)) = F_s s_i / ‖F_s s_i‖` (`|Complex.arg (F_s s_i)| ≤ ‖Complex.log (F_s s_i)‖ ≤ 13/100 < 1/2`)!
  set y_rem : ℝ := (w_B s).im - 2 * Real.pi * (m : ℝ)
  have hyrem_le_pi : |y_rem| ≤ Real.pi := by
    have h1 : |(w_B s).im / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2 : y_rem = 2 * Real.pi * ((w_B s).im / (2 * Real.pi) - (m : ℝ)) := by
      dsimp [y_rem]; field_simp [Real.pi_pos.ne']
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)]
  have hexp_yrem : Complex.exp (-(y_rem : ℂ) * Complex.I) = F_s s / (‖F_s s‖ : ℂ) := by
    have h1 := hwB_exp s hsB
    have hnorm_s : ‖F_s s‖ = Real.exp (-(w_B s).re) := by rw [← h1, Complex.norm_exp, Complex.neg_re]
    have hsplit : -w_B s = (-(w_B s).re : ℂ) + (-(y_rem : ℂ) * Complex.I - ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
      have hw := (Complex.re_add_im (w_B s)).symm
      conv_lhs => rw [hw]
      dsimp [y_rem]; push_cast; ring
    rw [hnorm_s, ← h1, hsplit, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one,
      show Complex.exp (-(w_B s).re : ℂ) = (Real.exp (-(w_B s).re) : ℂ) by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp],
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  -- Since `‖exp(-i y_rem) - exp(i arg(F_s s_i))‖ < ε_w / 2` and `|y_rem| ≤ π`, `|arg(F_s s_i)| ≤ 13/100`:
  -- `|y_rem + arg(F_s s_i)| ≤ (π / 2) * ‖exp(-i y_rem) - exp(i arg(F_s s_i))‖` (Wait: `|y_rem + arg| ≤ π + 13/100`,
  -- actually `|-y_rem - arg| ≤ π + 13/100` — if `y_rem` were near `±π`, `exp(-i y_rem)` would be near `-1`,
  -- whereas `exp(i arg(F_s s_i))` has `Re ≥ cos(13/100) > 0.9`, so `Re(exp(-i y_rem)) > 0.8`, forcing `|y_rem| < π / 2`!!)!
  have harg_le : |Complex.arg (F_s s_i)| ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by
    have h1 := Complex.abs_im_le_norm (Complex.log (F_s s_i))
    rw [Complex.log_im] at h1; exact h1.trans hlog_si
  have hcos_yrem : (1 / 2 : ℝ) < Real.cos y_rem := by
    have hre1 : (F_s s_i / (‖F_s s_i‖ : ℂ)).re = Real.cos (Complex.arg (F_s s_i)) :=
      (Complex.cos_arg hFsi_ne).symm ▸ by simp [Complex.div_ofReal_re]
    have hcos_si : (9 / 10 : ℝ) ≤ Real.cos (Complex.arg (F_s s_i)) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := Complex.arg (F_s s_i))
      have hsq : Complex.arg (F_s s_i) ^ 2 ≤ (13 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (harg_le.trans (by nlinarith)) 2
      linarith
    have hre2 : (F_s s / (‖F_s s‖ : ℂ)).re = Real.cos y_rem := by
      rw [← hexp_yrem, show -(y_rem : ℂ) * Complex.I = ((-y_rem : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
    have hdiff := (Complex.abs_re_le_norm _).trans hunit_near.le
    rw [Complex.sub_re, hre1, hre2] at hdiff
    have hε_small : ε_w / 2 ≤ 1 / 100 := by dsimp [ε_w]; nlinarith
    linarith [(abs_le.mp hdiff).1]
  have hyrem_lt_half : |y_rem| < Real.pi / 2 := by
    by_contra hge; push_neg at hge
    have hle : Real.cos y_rem ≤ 0 := by
      rw [← Real.cos_abs]
      have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by linarith, hyrem_le_pi⟩ hge
      rwa [Real.cos_pi_div_two] at h1
    linarith
  have hdiff_ang : |y_rem + Complex.arg (F_s s_i)| ≤ ε_w := by
    -- `‖exp(-i y_rem) - exp(i α)‖ = 2 * |sin((y_rem + α) / 2)| ≥ (2 / π) * |y_rem + α|` (since `|(y_rem + α)/2| ≤ π / 2`)!
    set α := Complex.arg (F_s s_i)
    have hsum_le : |y_rem + α| ≤ Real.pi := by
      have h1 : |y_rem + α| ≤ |y_rem| + |α| := abs_add_le _ _
      linarith [harg_le.trans (by nlinarith : (13 / 10 : ℝ) * ‖zMap s_i‖ ≤ 13 / 100), Real.pi_gt_three]
    have hsin_eq : ‖F_s s / (‖F_s s‖ : ℂ) - F_s s_i / (‖F_s s_i‖ : ℂ)‖ = 2 * |Real.sin ((y_rem + α) / 2)| := by
      have hsi_u : F_s s_i / (‖F_s s_i‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (F_s s_i)
        rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFsi_ne)), mul_comm]; exact h1.symm
      rw [← hexp_yrem, hsi_u]
      have hsq : ‖Complex.exp (-(y_rem : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
          (2 * |Real.sin ((y_rem + α) / 2)|) ^ 2 := by
        rw [show -(y_rem : ℂ) * Complex.I = ((-y_rem : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Real.cos_neg, Real.sin_neg, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
        rw [mul_pow, sq_abs]
        have hcos_add : Real.cos (y_rem + α) = Real.cos y_rem * Real.cos α - Real.sin y_rem * Real.sin α := Real.cos_add _ _
        have hhalf : Real.cos (y_rem + α) = 1 - 2 * Real.sin ((y_rem + α) / 2) ^ 2 := by
          have := Real.cos_two_mul ((y_rem + α) / 2); rw [show 2 * ((y_rem + α) / 2) = y_rem + α by ring] at this
          linarith [Real.sin_sq_add_cos_sq ((y_rem + α) / 2)]
        linear_combination Real.sin_sq_add_cos_sq y_rem + Real.sin_sq_add_cos_sq α + 2 * hcos_add - 2 * hhalf
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsin_lb : (1 / 2 : ℝ) * |y_rem + α| ≤ 2 * |Real.sin ((y_rem + α) / 2)| := by
      -- Since `|u| := |(y_rem + α) / 2| ≤ π / 2`, `|sin u| = sin |u| ≥ (2 / π) * |u| ≥ (1 / 2) * |u|`!
      set u := |y_rem + α| / 2
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have hu_le : u ≤ Real.pi / 2 := by dsimp [u]; linarith
      have hsin_abs : |Real.sin ((y_rem + α) / 2)| = Real.sin u := by
        have hu_eq : u = |(y_rem + α) / 2| := by dsimp [u]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        rw [hu_eq]
        rcases le_or_gt 0 ((y_rem + α) / 2) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by have := (abs_le.mp hsum_le).2; linarith [Real.pi_pos]))]
        · have hle : -((y_rem + α) / 2) ≤ Real.pi := by have := (abs_le.mp hsum_le).1; linarith [Real.pi_pos]
          have hsn : 0 ≤ Real.sin (-((y_rem + α) / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
          rw [Real.sin_neg] at hsn
          rw [abs_of_neg h, Real.sin_neg]
          exact abs_of_nonpos (by linarith)
      rw [hsin_abs]
      have hconc : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu_nn hu_le
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
      have hmul := mul_le_mul_of_nonneg_right h2pi hu_nn
      dsimp [u] at hconc hmul; linarith
    linarith
  have hwB_dist : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2 : ℝ) * ‖zMap s_i‖ := by
    have hre_pos : 0 < (w_B s).re := by rw [hwB_re s hsB]; exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hsB.2.1) hsB.2.2.1)
    have hre_le : (w_B s).re ≤ (-Real.log ‖F_s s_i‖) + ε_w := by
      rw [hwB_re s hsB]; linarith [(abs_lt.mp hre_near).2]
    have him_le : |y_rem| ≤ |Complex.arg (F_s s_i)| + ε_w := by
      have htri : |y_rem| ≤ |y_rem + Complex.arg (F_s s_i)| + |Complex.arg (F_s s_i)| := by
        conv_lhs => rw [show y_rem = (y_rem + Complex.arg (F_s s_i)) - Complex.arg (F_s s_i) by ring]
        exact abs_sub _ _
      linarith
    have htri_exact : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤
        ‖Complex.log (F_s s_i)‖ + 2 * ε_w := by
      have ha : (w_B s).re ^ 2 ≤ ((-Real.log ‖F_s s_i‖) + ε_w) ^ 2 := by nlinarith [hre_pos, hre_le]
      have hb : y_rem ^ 2 ≤ (|Complex.arg (F_s s_i)| + ε_w) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
      have hpyth : (-Real.log ‖F_s s_i‖) ^ 2 + |Complex.arg (F_s s_i)| ^ 2 = ‖Complex.log (F_s s_i)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.log_re, Complex.log_im, sq_abs]; ring
      have hnorm_ge1 : -Real.log ‖F_s s_i‖ ≤ ‖Complex.log (F_s s_i)‖ := by
        have h1 := Complex.abs_re_le_norm (Complex.log (F_s s_i)); rw [Complex.log_re] at h1; linarith [(abs_le.mp h1).1]
      have hnorm_ge2 : |Complex.arg (F_s s_i)| ≤ ‖Complex.log (F_s s_i)‖ := by
        have h1 := Complex.abs_im_le_norm (Complex.log (F_s s_i)); rwa [Complex.log_im] at h1
      have hsq_le : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ (‖Complex.log (F_s s_i)‖ + 2 * ε_w) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsub_re : (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I).re = (w_B s).re := by simp
        have hsub_im : (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I).im = y_rem := by simp [y_rem]
        rw [hsub_re, hsub_im]
        nlinarith [ha, hb, hpyth, hnorm_ge1, hnorm_ge2, hεw_pos]
      nlinarith [norm_nonneg (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I), norm_nonneg (Complex.log (F_s s_i))]
    dsimp [ε_w] at htri_exact; linarith
  -- Step 2b: `S / 20 ≤ |(m : ℝ)|` (since `s ∉ s_loc '' W_comp` and `w_B` is injective on `ℬ`, we MUST have `|(w_B s).im| > S`!)
  have hm_lo : S / 20 ≤ |(m : ℝ)| := by
    have him_gt_S : S < |(w_B s).im| := by
      by_contra hle; push_neg at hle
      have hw_in : w_B s ∈ W_comp := ⟨⟨by rw [hwB_re s hsB]; exact hre_Ioo.1.le, by rw [hwB_re s hsB]; exact hre_Ioo.2.le⟩, abs_le.mp hle⟩
      have hloc_spec := hs_loc_inB (w_B s) (hW_sub hw_in).1 (hW_sub hw_in).2.1 (hW_sub hw_in).2.2
      have hseq : s_loc (w_B s) = s := hwB_inj hloc_spec.1 hsB hloc_spec.2
      exact hball_disj_Kloc hs_ball_loc ⟨w_B s, hw_in, hseq⟩
    have h1 : |(w_B s).im| ≤ 2 * Real.pi * |(m : ℝ)| + Real.pi := by
      have htri : |(w_B s).im| ≤ |2 * Real.pi * (m : ℝ)| + |y_rem| := by
        rw [show (w_B s).im = 2 * Real.pi * (m : ℝ) + y_rem by dsimp [y_rem]; ring]; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri
      linarith
    have h2 : S - Real.pi < 2 * Real.pi * |(m : ℝ)| := by linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [abs_nonneg (m : ℝ)]
  have hm_hi : |(m : ℝ)| ≤ R₀ + 1 := by
    have h1 := abs_sub_round ((w_B s).im / (2 * Real.pi))
    have h2 : |(m : ℝ)| ≤ |(w_B s).im / (2 * Real.pi)| + 1 / 2 := by
      have htri : |(m : ℝ)| ≤ |(w_B s).im / (2 * Real.pi) - (m : ℝ)| + |(w_B s).im / (2 * Real.pi)| := by
        conv_lhs => rw [show (m : ℝ) = (w_B s).im / (2 * Real.pi) - ((w_B s).im / (2 * Real.pi) - (m : ℝ)) by ring]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
    have hdiv : |(w_B s).im| / (2 * Real.pi) ≤ 6 * R₀ / (2 * Real.pi) := div_le_div_of_nonneg_right (hwB_im_bdd s hsB) (by positivity)
    have h6pi : 6 * R₀ / (2 * Real.pi) ≤ R₀ := by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  refine ⟨hwB_dist, hm_lo, hm_hi, ?_, ?_⟩
  · -- Small-radius case `‖s₀‖ ≤ K₂ * ρ_in`:
    intro hsmall
    have hmax_le : max ‖s₀‖ (2 * ρ_in) ≤ K₂ * ρ_in := max_le hsmall (by nlinarith)
    have hsi_le2 : ‖s_i‖ ≤ 8 * (K₂ * ρ_in) := hsi_le.trans (by linarith)
    have h1 := (hzMap_le s_i hsi_ball).trans (mul_le_mul_of_nonneg_left hsi_le2 (by positivity))
    have h16 : (2 / (N : ℝ)) * (8 * (K₂ * ρ_in)) = 16 * K₂ * ρ_in / (N : ℝ) := by ring
    rw [h16] at h1
    have hle32 : 16 * K₂ * ρ_in / (N : ℝ) ≤ 32 * K₂ * ρ_in / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [hK₂, hρ_in]) hN_pos.le
    exact h1.trans hle32
  · -- Large-radius case `K₂ * ρ_in ≤ ‖s₀‖`:
    intro hlarge
    have hd : ‖s - s₀‖ < ρ_in / 2 := by
      have h1 := lt_of_lt_of_le (Metric.mem_ball.mp hs_ball) (min_le_right _ _)
      rwa [dist_eq_norm] at h1
    have htri_lo : ‖s₀‖ - ‖s - s₀‖ ≤ ‖s‖ := by
      have h1 := norm_sub_norm_le s₀ s; rw [norm_sub_rev] at h1; linarith
    have htri_hi : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      have h1 := norm_add_le (s - s₀) s₀; rwa [sub_add_cancel] at h1
    have hK2_rho : 1024 * ρ_in ≤ K₂ * ρ_in := by nlinarith [hK₂, hρ_in]
    have hhalf : (K₂ / 2) * ρ_in = (1 / 2 : ℝ) * (K₂ * ρ_in) := by ring
    have hs_ge : (K₂ / 2) * ρ_in ≤ ‖s‖ := by linarith [hhalf, hlarge, htri_lo, hd, hK2_rho]
    have hs_norm_hi : ‖s‖ ≤ 2 * ‖s₀‖ := by linarith [hlarge, htri_hi, hd, hK2_rho]
    obtain ⟨s_e, hse_Sig, hse_B, hse_im, hse_im_ge, hse_norm_le⟩ :=
      hlarge_entry s hsB (hball_notSig hlarge s hs_ball_Sig) hs_ge (hs_norm_hi.trans (by linarith))
    -- By `hwB_Σ_var` between `s_anchor` and `s_e`: `|(w_B s_e).im - (s_e - s_anchor).im| ≤ (δ / 100) * 4 * (‖s_e‖ + ‖s_anchor‖)`!
    have hvar := hwB_Sig_var s_anchor hs_anc hs_anc_B s_e hse_Sig hse_B
    have him_var := (Complex.abs_im_le_norm _).trans hvar
    rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, hs_anc_im, sub_zero] at him_var
    have hanc_im : |s_anchor.im| ≤ 32 * ρ_in := (Complex.abs_im_le_norm s_anchor).trans hs_anc_norm
    have hs_norm_34 : (3 / 4 : ℝ) * ‖s₀‖ ≤ ‖s‖ := by linarith [hlarge, htri_lo, hd, hK2_rho]
    have hanc_small : 32 * ρ_in ≤ (1 / 32 : ℝ) * ‖s₀‖ := by linarith [hlarge, hK2_rho]
    have herr_small : (δ / 100) * (‖s_e‖ + ‖s_anchor‖) * 4 ≤ (1 / 100 : ℝ) * ‖s₀‖ := by
      rw [hδ]; linarith [hse_norm_le, hs_anc_norm, hs_norm_hi, hanc_small]
    have him_ge : (1 / 32 : ℝ) * ‖s₀‖ ≤ |(w_B s).im| := by
      rw [← hse_im]
      have htri1 : |(s_e.im - s_anchor.im)| - |(w_B s_e).im - (s_e.im - s_anchor.im)| ≤ |(w_B s_e).im| := by
        have h1 := abs_sub_abs_le_abs_sub (s_e.im - s_anchor.im) (w_B s_e).im
        rw [abs_sub_comm (s_e.im - s_anchor.im) (w_B s_e).im] at h1; linarith
      have htri2 : |s_e.im| - |s_anchor.im| ≤ |s_e.im - s_anchor.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h2pim_ge : (1 / 40 : ℝ) * ‖s₀‖ ≤ 2 * Real.pi * |(m : ℝ)| := by
      have h1 : |(w_B s).im| ≤ 2 * Real.pi * |(m : ℝ)| + Real.pi := by
        have htri : |(w_B s).im| ≤ |2 * Real.pi * (m : ℝ)| + |y_rem| := by
          rw [show (w_B s).im = 2 * Real.pi * (m : ℝ) + y_rem by dsimp [y_rem]; ring]; exact abs_add_le _ _
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri; linarith
      have him_gt40 : 40 < |(w_B s).im| := by
        by_contra hle; push_neg at hle
        have hleS : |(w_B s).im| ≤ S := by linarith
        have hw_in : w_B s ∈ W_comp := ⟨⟨by rw [hwB_re s hsB]; exact hre_Ioo.1.le, by rw [hwB_re s hsB]; exact hre_Ioo.2.le⟩, abs_le.mp hleS⟩
        have hloc_spec := hs_loc_inB (w_B s) (hW_sub hw_in).1 (hW_sub hw_in).2.1 (hW_sub hw_in).2.2
        exact hball_disj_Kloc hs_ball_loc ⟨w_B s, hw_in, hwB_inj hloc_spec.1 hsB hloc_spec.2⟩
      linarith [Real.pi_lt_four]
    have hmax_eq : max ‖s₀‖ (2 * ρ_in) = ‖s₀‖ := max_eq_left (by nlinarith)
    have hsi_m : ‖s_i‖ ≤ 800 * Real.pi * |(m : ℝ)| := by rw [hmax_eq] at hsi_le; linarith
    have hz_m := (hzMap_le s_i hsi_ball).trans (mul_le_mul_of_nonneg_left hsi_m (by positivity))
    exact hz_m.trans_eq (by ring)

set_option maxHeartbeats 1600000 in
/-- **Lemma 6.5(b) (`lem:barrier`, part (b)) — Harmonic Barrier `V`, Two-Phase `IsSubharmonicPhase`s,
    & ACF Lower Bound:**
    Given the finite label set `ℳ : Finset ℤ` (`∀ m ∈ ℳ, m ≠ 0`), radii `ρ_m : ℤ → ℝ` (`0 < ρ_m m`),
    the univalent holomorphic logarithm `w_B` on `ℬ = posPhaseBasin F_s ρ_in R₀ δ` agreeing near `0`
    with local holomorphic `w₀` (`w₀ 0 = 0`, `deriv w₀ 0 = Z / σ'(0)`), and the boundary shielding
    property from Lemma 6.5(a), define:
    - `V(s) := ∑ m ∈ ℳ, (ρ_m m)² * Re(1 / (w_B s - 2π i m))`,
    - `u₁(s) := if s ∈ ℬ then max (-log ‖F_s s‖ - V s) 0 else 0`,
    - `u₂(s) := max (log ‖F_s s‖) 0`,
    - `η_V := ∑ m ∈ ℳ, (ρ_m m)² / (2 π m)²` (`η_V < 1 / 2`).
    Then:
    (1) `u₁` and `u₂` are disjoint `IsSubharmonicPhase`s on `B(0, R)`, continuous on `closedBall 0 R`,
        with `u₁ s ≤ max (-Real.log ‖F_s s‖) 0`;
    (2) **`Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) ≤ circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R`**! -/
theorem lemma_6_5_b_barrier_and_acf_lower
    {F_s w_B w₀ : ℂ → ℂ} {ρ_in R R₀ δ δ₀ : ℝ} {Z σ'₀ : ℂ}
    (hR : 0 < R) (hRR₀ : R < R₀) (hδ₀ : 0 < δ₀) (hδ₀R : δ₀ ≤ R)
    (hZ_ne : Z ≠ 0) (hσ'_ne : σ'₀ ≠ 0)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hwB_diff : DifferentiableOn ℂ w_B (posPhaseBasin F_s ρ_in R₀ δ))
    (hwB_re : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, (w_B s).re = -Real.log ‖F_s s‖)
    (hwB_deriv : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, deriv w_B s = -deriv F_s s / F_s s)
    (hno_zero_cl : ∀ s ∈ closure (posPhaseBasin F_s ρ_in R₀ δ) ∩ Metric.closedBall (0 : ℂ) R, F_s s ≠ 0)
    (ℳ : Finset ℤ) (hℳ_ne0 : ∀ m ∈ ℳ, m ≠ 0)
    (ρ_m : ℤ → ℝ) (hρm_pos : ∀ m ∈ ℳ, 0 < ρ_m m)
    -- Boundary shielding from Lemma 6.5(a):
    (hshield : ∀ s₀ ∈ frontier (posPhaseBasin F_s ρ_in R₀ δ), ‖s₀‖ ≤ R → F_s s₀ ≠ 0 → ‖F_s s₀‖ < 1 →
      ∃ η > 0, ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ ∩ Metric.ball s₀ η,
        ∃ m ∈ ℳ, ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ ρ_m m)
    -- Local germ near `0` (from Lemma 6.4):
    (hw₀_diff : DifferentiableOn ℂ w₀ (Metric.ball 0 δ₀))
    (hw₀_0 : w₀ 0 = 0)
    (hw₀_d0 : deriv w₀ 0 = Z / σ'₀)
    (hw₀_re : ∀ s ∈ Metric.ball (0 : ℂ) δ₀, (w₀ s).re = -Real.log ‖F_s s‖ ∧ F_s s ≠ 0)
    (hloc_B : ∀ s ∈ Metric.ball (0 : ℂ) δ₀,
      s ∈ posPhaseBasin F_s ρ_in R₀ δ ↔ 0 < (w₀ s).re)
    (hloc_eq : ∀ s ∈ Metric.ball (0 : ℂ) δ₀, s ∈ posPhaseBasin F_s ρ_in R₀ δ → w_B s = w₀ s)
    (hη_lt : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) < 1 / 2) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    let V : ℂ → ℝ := fun s => ∑ m ∈ ℳ, (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re
    let u₁ : ℂ → ℝ := fun s => if s ∈ ℬ then max (-Real.log ‖F_s s‖ - V s) 0 else 0
    let u₂ : ℂ → ℝ := fun s => max (Real.log ‖F_s s‖) 0
    let η_V : ℝ := ∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
    IsSubharmonicPhase u₁ 0 R ∧
    IsSubharmonicPhase u₂ 0 R ∧
    ContinuousOn u₁ (Metric.closedBall 0 R) ∧
    ContinuousOn u₂ (Metric.closedBall 0 R) ∧
    (∀ s : ℂ, u₁ s * u₂ s = 0) ∧
    (∀ s : ℂ, u₁ s ≤ max (-Real.log ‖F_s s‖) 0) ∧
    Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) ≤ circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R := by
  intro ℬ V u₁ u₂ η_V
  have hℬ_open : IsOpen ℬ := posPhaseBasin_isOpen hF_diff
  -- Helper: on `ℬ`, `(w_B s).re > 0`, so EVERY denominator `w_B s - 2π i m` has `Re > 0` (nonzero!) and `V s ≥ 0`!
  have hwB_re_pos : ∀ s ∈ ℬ, 0 < (w_B s).re := fun s hs => by
    rw [hwB_re s hs]; exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs.2.1) hs.2.2.1)
  have hden_ne : ∀ s ∈ ℬ, ∀ m ∈ ℳ, w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro s hs m _ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, Complex.zero_re] at hre
    linarith [hwB_re_pos s hs]
  have hterm_nn : ∀ s ∈ ℬ, ∀ m ∈ ℳ,
      0 ≤ (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
    intro s hs m _
    have hre : (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re =
        (w_B s).re / ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]; simp
    rw [hre]; have := hwB_re_pos s hs; positivity
  have hV_nn : ∀ s ∈ ℬ, 0 ≤ V s := fun s hs => Finset.sum_nonneg (fun m hm => hterm_nn s hs m hm)
  -- Holomorphic potential `Φ₁(s) := w_B s - ∑ m ∈ ℳ, (ρ_m m)² / (w_B s - 2π i m)` on `ℬ`:
  let Φ₁ : ℂ → ℂ := fun s => w_B s - ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ ℬ := by
    refine hwB_diff.sub (DifferentiableOn.fun_sum (fun m hm => ?_))
    exact (differentiableOn_const _).div (hwB_diff.sub (differentiableOn_const _)) (fun s hs => hden_ne s hs m hm)
  have hΦ₁_re : ∀ s ∈ ℬ, (Φ₁ s).re = -Real.log ‖F_s s‖ - V s := by
    intro s hs
    dsimp [Φ₁, V]
    rw [hwB_re s hs, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [show (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((ρ_m m) ^ 2 : ℝ) : ℂ) * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- (A) `u₁ ≤ (-log ‖F_s‖)_+` and `u₁ * u₂ = 0` everywhere!
  have hu₁_le : ∀ s : ℂ, u₁ s ≤ max (-Real.log ‖F_s s‖) 0 := by
    intro s; dsimp [u₁]; split_ifs with hs
    · exact max_le_max_right 0 (by linarith [hV_nn s hs])
    · exact le_max_right _ _
  have hdisj : ∀ s : ℂ, u₁ s * u₂ s = 0 := by
    intro s; dsimp [u₁, u₂]; split_ifs with hs
    · have hlog_neg : Real.log ‖F_s s‖ < 0 := Real.log_neg (norm_pos_iff.mpr hs.2.1) hs.2.2.1
      rw [max_eq_right hlog_neg.le, mul_zero]
    · rw [zero_mul]
  -- (B) `ContinuousOn u₁ (closedBall 0 R)` and `ContinuousOn u₂ (closedBall 0 R)`!
  have hu₂_phase : IsSubharmonicPhase u₂ 0 R :=
    isSubharmonicPhase_log_norm_pos (hF_diff.mono (Metric.ball_subset_ball hRR₀.le))
  have hu₂_cont : ContinuousOn u₂ (Metric.closedBall 0 R) :=
    (isSubharmonicPhase_log_norm_pos (hF_diff.mono (Metric.ball_subset_ball (by linarith : (R + R₀) / 2 ≤ R₀)))).continuousOn.mono
      (Metric.closedBall_subset_ball (by linarith))
  have hu₁_cont : ContinuousOn u₁ (Metric.closedBall 0 R) := by
    intro s₀ hs₀
    by_cases hs₀_B : s₀ ∈ ℬ
    · have hnh : ℬ ∈ 𝓝 s₀ := hℬ_open.mem_nhds hs₀_B
      have hc : ContinuousAt (fun s => max (Φ₁ s).re 0) s₀ :=
        ((Complex.continuous_re.continuousAt.comp (hΦ₁_diff.continuousOn.continuousAt hnh)).max continuousAt_const)
      refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [hnh] with s hs
      simp [u₁, hs, hΦ₁_re s hs]
    · by_cases hs₀_cl : s₀ ∈ closure ℬ
      · -- `s₀ ∈ frontier ℬ ∩ closedBall 0 R`: `F_s s₀ ≠ 0` by `hno_zero_cl`!
        have hs₀_fr : s₀ ∈ frontier ℬ := ⟨hs₀_cl, by rwa [hℬ_open.interior_eq]⟩
        have hFs₀_ne : F_s s₀ ≠ 0 := hno_zero_cl s₀ ⟨hs₀_cl, hs₀⟩
        have hs₀_R : ‖s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs₀
        by_cases hlt1 : ‖F_s s₀‖ < 1
        · -- Shielded by `V`: `u₁ = 0` on ALL of `ball s₀ η` via `lemma_6_5_barrier_dominance`!
          obtain ⟨η, hη, hη_sh⟩ := hshield s₀ hs₀_fr hs₀_R hFs₀_ne hlt1
          have hev0 : u₁ =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
            filter_upwards [Metric.ball_mem_nhds s₀ hη] with s hs_b
            dsimp [u₁]; split_ifs with hsB
            · obtain ⟨m, hm, hdist⟩ := hη_sh s ⟨hsB, hs_b⟩
              have hdom := lemma_6_5_barrier_dominance (w_B s) m (ρ_m m) (hwB_re_pos s hsB) (hden_ne s hsB m hm) hdist
              have hsingle : (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re ≤ V s :=
                Finset.single_le_sum (fun m' hm' => hterm_nn s hsB m' hm') hm
              rw [hwB_re s hsB] at hdom
              exact max_eq_right (by linarith)
            · rfl
          exact (continuousAt_const.congr hev0.symm).continuousWithinAt
        · -- `1 ≤ ‖F_s s₀‖`: `0 ≤ u₁ s ≤ max (-log ‖F_s s‖) 0 → 0`!
          push_neg at hlt1
          have hu₁0 : u₁ s₀ = 0 := by simp [u₁, hs₀_B]
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hRR₀ hs₀))
          have hlog_c : ContinuousAt (fun s => max (-Real.log ‖F_s s‖) 0) s₀ :=
            ((ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
              (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg).max continuousAt_const
          have hlog0 : max (-Real.log ‖F_s s₀‖) 0 = 0 := max_eq_right (by linarith [Real.log_nonneg hlt1])
          obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp
            (hlog_c.eventually (by dsimp only; rw [hlog0]; exact Metric.ball_mem_nhds (0 : ℝ) hε))
          refine ⟨η, hη, fun s _ hdist => ?_⟩
          have hu_nn : 0 ≤ u₁ s := by dsimp [u₁]; split_ifs <;> simp [le_max_right]
          have h1 := hball s (Metric.mem_ball.mpr hdist)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at h1
          rw [hu₁0, Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
          exact lt_of_le_of_lt (hu₁_le s) h1
      · -- `s₀ ∉ closure ℬ`: `u₁ = 0` on the open neighborhood `(closure ℬ)ᶜ`!
        have hev0 : u₁ =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs₀_cl] with s hs_notcl
          have hnotB : s ∉ ℬ := fun hB => hs_notcl (subset_closure hB)
          simp [u₁, hnotB]
        exact (continuousAt_const.congr hev0.symm).continuousWithinAt
  -- (C) Prove `IsSubharmonicPhase u₁ 0 R`!
  have hu₁_phase : IsSubharmonicPhase u₁ 0 R := {
    nonneg := fun s _ => by dsimp [u₁]; split_ifs <;> simp [le_max_right]
    continuousOn := hu₁_cont.mono Metric.ball_subset_closedBall
    grad_bounded := fun r hr0 hrR => by
      -- On `{u₁ > 0} ∩ closedBall 0 r`: `s ∈ ℬ`, `‖F_s s‖ ≥ c_min > 0` (by compactness of `closure ℬ ∩ closedBall 0 R` + `hno_zero_cl`!),
      -- AND for every `m ∈ ℳ`, `‖w_B s - 2π i m‖ > ρ_m m` (by `lemma_6_5_barrier_dominance`, since `g s > V s ≥ term_m`!)!
      -- Therefore `‖deriv Φ₁ s‖ = ‖deriv w_B s‖ * ‖1 + ∑ (ρ_m m)² / (w_B s - 2π i m)²‖` is UNIFORMLY BOUNDED!
      have hcomp : IsCompact (closure ℬ ∩ Metric.closedBall (0 : ℂ) R) :=
        (isCompact_closedBall (0 : ℂ) R).inter_left isClosed_closure
      have hF_cb_cont : ContinuousOn (fun s => ‖F_s s‖) (closure ℬ ∩ Metric.closedBall (0 : ℂ) R) :=
        (hF_diff.continuousOn.mono (Set.inter_subset_right.trans (Metric.closedBall_subset_ball hRR₀))).norm
      have hF'_cb_cont : ContinuousOn (deriv F_s) (Metric.closedBall (0 : ℂ) R) :=
        (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn).mono (Metric.closedBall_subset_ball hRR₀)
      obtain ⟨M_d, hM_d⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hF'_cb_cont
      have hc_min : ∃ c_min > 0, ∀ s ∈ closure ℬ ∩ Metric.closedBall (0 : ℂ) R, c_min ≤ ‖F_s s‖ := by
        by_cases hne : (closure ℬ ∩ Metric.closedBall (0 : ℂ) R).Nonempty
        · obtain ⟨s_min, hs_min, hmin⟩ := hcomp.exists_isMinOn hne hF_cb_cont
          exact ⟨‖F_s s_min‖, norm_pos_iff.mpr (hno_zero_cl s_min hs_min), fun s hs => hmin hs⟩
        · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
      obtain ⟨c_min, hc_min_pos, hc_min_le⟩ := hc_min
      set L : ℝ := (max M_d 0 / c_min) * (1 + (ℳ.card : ℝ))
      refine ⟨L, by dsimp [L]; positivity, fun s hs hpos => ?_⟩
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hpos
      have hs_R : s ∈ Metric.closedBall (0 : ℂ) R := Metric.closedBall_subset_closedBall hrR.le hs
      -- On the open neighborhood `ℬ ∩ {u₁ > 0}` of `s`, `u₁ = (Φ₁ ·).re`!
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩
        dsimp [u₁] at hpos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hpos
        exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
      have hev_eq : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]
        exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      have hgrad_eq : gradSqReal u₁ s = ‖deriv Φ₁ s‖ ^ 2 := by
        have h1 : fderiv ℝ u₁ s = fderiv ℝ (fun z => (Φ₁ z).re) s := hev_eq.fderiv_eq
        have h2 : gradSqReal u₁ s = gradSqReal (fun z => (Φ₁ z).re) s := by simp [gradSqReal, partialX, partialY, h1]
        rw [h2, ((re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).2 s hsB).2.2.1]
      rw [hgrad_eq]
      -- Compute `deriv Φ₁ s = deriv w_B s * (1 + ∑ m ∈ ℳ, (ρ_m m)² / (w_B s - 2π i m)²)`!
      have hdΦ₁ : HasDerivAt Φ₁ (deriv w_B s * (1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2)) s := by
        have hw_d := (hwB_diff.differentiableAt (hℬ_open.mem_nhds hsB)).hasDerivAt
        have hsum_d : HasDerivAt (fun z => ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B z - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I))
            (∑ m ∈ ℳ, -((((ρ_m m) ^ 2 : ℝ) : ℂ) * deriv w_B s) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2) s := by
          refine HasDerivAt.fun_sum (fun m hm => ?_)
          have hsub_d := hw_d.sub_const (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
          have hdiv_d := (hasDerivAt_const s ((((ρ_m m) ^ 2 : ℝ) : ℂ))).div hsub_d (hden_ne s hsB m hm)
          refine hdiv_d.congr_deriv ?_; ring
        refine (hw_d.fun_sub hsum_d).congr_deriv ?_
        rw [mul_add, mul_one, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_); ring
      rw [hdΦ₁.deriv, norm_mul]
      -- For EVERY `m ∈ ℳ`, `ρ_m m < ‖w_B s - 2π i m‖` (else `lemma_6_5_barrier_dominance` gives `u₁ s = 0`, contradicting `hpos`!)!
      have hterm_le1 : ∀ m ∈ ℳ, ‖(((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 1 := by
        intro m hm
        have hgt : ρ_m m < ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
          by_contra hle; push_neg at hle
          have hdom := lemma_6_5_barrier_dominance (w_B s) m (ρ_m m) (hwB_re_pos s hsB) (hden_ne s hsB m hm) hle
          have hsingle : (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re ≤ V s :=
            Finset.single_le_sum (fun m' hm' => hterm_nn s hsB m' hm') hm
          rw [hwB_re s hsB] at hdom
          dsimp [u₁] at hpos; rw [if_pos hsB] at hpos
          linarith [max_eq_right (show -Real.log ‖F_s s‖ - V s ≤ 0 by linarith)]
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          div_le_one (sq_pos_of_pos (norm_pos_iff.mpr (hden_ne s hsB m hm)))]
        exact pow_le_pow_left₀ (hρm_pos m hm).le hgt.le 2
      have hfac_le : ‖1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 1 + (ℳ.card : ℝ) := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ := norm_add_le _ _
          _ ≤ 1 + ∑ m ∈ ℳ, ‖(((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ := by rw [norm_one]; exact add_le_add le_rfl (norm_sum_le _ _)
          _ ≤ 1 + ∑ _m ∈ ℳ, (1 : ℝ) := add_le_add le_rfl (Finset.sum_le_sum hterm_le1)
          _ = 1 + (ℳ.card : ℝ) := by simp
      have hdw_le : ‖deriv w_B s‖ ≤ max M_d 0 / c_min := by
        rw [hwB_deriv s hsB, norm_div, norm_neg]
        exact div_le_div₀ (le_max_right _ _) ((hM_d s hs_R).trans (le_max_left _ _)) hc_min_pos (hc_min_le s ⟨subset_closure hsB, hs_R⟩)
      have hprod_le : ‖deriv w_B s‖ * ‖1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ L :=
        mul_le_mul hdw_le hfac_le (norm_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hprod_le 2
    contDiffOn_pos := by
      intro s ⟨hs_ball, hs_pos⟩
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hs_pos
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩; dsimp [u₁] at hs_pos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hs_pos
        exact (lt_max_iff.mp hs_pos).resolve_right (lt_irrefl 0)
      have hcd_re := (re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).1.contDiffAt (hℬ_open.mem_nhds hsB)
      have hev : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]; exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      exact (hcd_re.congr_of_eventuallyEq hev).contDiffWithinAt
    laplacian_nonneg_pos := fun s _ hs_pos => by
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hs_pos
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩; dsimp [u₁] at hs_pos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hs_pos
        exact (lt_max_iff.mp hs_pos).resolve_right (lt_irrefl 0)
      have hev : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]; exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      have hpx_ev : partialX u₁ =ᶠ[𝓝 s] partialX (fun z => (Φ₁ z).re) :=
        (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono (fun z hz => by simp [partialX, hz])
      have hpy_ev : partialY u₁ =ᶠ[𝓝 s] partialY (fun z => (Φ₁ z).re) :=
        (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono (fun z hz => by simp [partialY, hz])
      have hlap_eq : laplacianReal u₁ s = laplacianReal (fun z => (Φ₁ z).re) s := by
        simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
      rw [hlap_eq, ((re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).2 s hsB).2.2.2] }
  -- (D) Local `C¹` germs `h₁, h₂` near `0` and application of `PlanarACF.lemma_4_1_c_acf_monotone_and_lower`!
  -- Shrink `δ₀` to `δ₁ > 0` so `‖w₀ s‖ < π` on `ball 0 δ₁` (avoiding ALL poles `2π i m` for `m ∈ ℳ` since `m ≠ 0`!)!
  have hc_w₀ : ContinuousAt w₀ 0 := hw₀_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hδ₀)
  obtain ⟨δ_p, hδ_p, hball_p⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc_w₀.eventually (by rw [hw₀_0]; exact Metric.ball_mem_nhds (0 : ℂ) (half_pos Real.pi_pos)))
  set δ₁ : ℝ := min δ₀ δ_p
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ_p
  have hδ₁R : δ₁ ≤ R := le_trans (min_le_left _ _) hδ₀R
  have hden0_ne : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, ∀ m ∈ ℳ, w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro s hs m hm h0
    have hw_lt : ‖w₀ s‖ < Real.pi / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball_p s (Metric.ball_subset_ball (min_le_right _ _) hs)
    have heq : w₀ s = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := sub_eq_zero.mp h0
    rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hw_lt
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (hℳ_ne0 m hm)
    nlinarith [Real.pi_pos]
  let H₁ : ℂ → ℂ := fun s => w₀ s - ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
  let H₂ : ℂ → ℂ := fun s => -w₀ s
  have hH₁_diff : DifferentiableOn ℂ H₁ (Metric.ball 0 δ₁) := by
    refine (hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).sub (DifferentiableOn.fun_sum (fun m hm => ?_))
    exact (differentiableOn_const _).div ((hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).sub (differentiableOn_const _))
      (fun s hs => hden0_ne s hs m hm)
  have hH₂_diff : DifferentiableOn ℂ H₂ (Metric.ball 0 δ₁) := (hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).neg
  let h₁ : ℂ → ℝ := fun s => (H₁ s).re
  let h₂ : ℂ → ℝ := fun s => (H₂ s).re
  have hh₁0 : h₁ 0 = 0 := by
    dsimp [h₁, H₁]; rw [hw₀_0, Complex.zero_re, zero_sub, Complex.re_sum]
    have hsum0 : ∑ m ∈ ℳ, ((((ρ_m m) ^ 2 : ℝ) : ℂ) / (0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hrew : (((ρ_m m) ^ 2 : ℝ) : ℂ) / (0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) * Complex.I := by
        have hm_ne : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (hℳ_ne0 m hm)))
        rw [zero_sub, Complex.ofReal_div]; field_simp [hm_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hsum0, neg_zero]
  have hh₂0 : h₂ 0 = 0 := by simp [h₂, H₂, hw₀_0]
  have hdH₁_0 : deriv H₁ 0 = (Z / σ'₀) * ((1 - η_V : ℝ) : ℂ) := by
    have hw_d := (hw₀_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ₀)).hasDerivAt
    have hsum_d : HasDerivAt (fun s => ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I))
        (∑ m ∈ ℳ, -((((ρ_m m) ^ 2 : ℝ) : ℂ) * deriv w₀ 0) / (w₀ 0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2) 0 := by
      refine HasDerivAt.fun_sum (fun m hm => ?_)
      have hdiv_d := (hasDerivAt_const (0 : ℂ) ((((ρ_m m) ^ 2 : ℝ) : ℂ))).div
        (hw_d.sub_const (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) (hden0_ne 0 (Metric.mem_ball_self hδ₁) m hm)
      refine hdiv_d.congr_deriv ?_; ring
    rw [(hw_d.fun_sub hsum_d).deriv, hw₀_0, hw₀_d0]
    dsimp [η_V]; push_cast
    rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_ne : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (hℳ_ne0 m hm)))
    rw [zero_sub, neg_sq, mul_pow, Complex.I_sq]; field_simp [hm_ne]; all_goals ring
  have hdH₂_0 : deriv H₂ 0 = -(Z / σ'₀) := by
    have hw_d := (hw₀_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ₀)).hasDerivAt
    rw [hw_d.fun_neg.deriv, hw₀_d0]
  have hgsq₁ : gradSqReal h₁ 0 = (1 - η_V) ^ 2 * (‖Z‖ / ‖σ'₀‖) ^ 2 := by
    rw [((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₁_diff).2 0 (Metric.mem_ball_self hδ₁)).2.2.1,
      hdH₁_0, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - η_V), mul_pow, mul_comm]
  have hgsq₂ : gradSqReal h₂ 0 = (‖Z‖ / ‖σ'₀‖) ^ 2 := by
    rw [((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₂_diff).2 0 (Metric.mem_ball_self hδ₁)).2.2.1,
      hdH₂_0, norm_neg, norm_div]
  have hloc₁ : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, u₁ s = max (h₁ s) 0 := by
    intro s hs
    have hs₀ : s ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball (min_le_left _ _) hs
    by_cases hsB : s ∈ ℬ
    · have hw_eq := hloc_eq s hs₀ hsB
      have hre_eq : h₁ s = -Real.log ‖F_s s‖ - V s := by
        dsimp [h₁, H₁, V]; rw [← hw_eq, hwB_re s hsB, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [show (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((ρ_m m) ^ 2 : ℝ) : ℂ) * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) by ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp [u₁, hsB, hre_eq]
    · have hw_le : (w₀ s).re ≤ 0 := not_lt.mp (fun hgt => hsB ((hloc_B s hs₀).mpr hgt))
      have hw_half : ‖w₀ s‖ < Real.pi / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball_p s (Metric.ball_subset_ball (min_le_right _ _) hs)
      have hfactor_pos : 0 ≤ 1 - ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
        have hterm_le : ∀ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤
            (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := by
          intro m hm
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (hℳ_ne0 m hm)
          have hden_ge : (3 / 4 : ℝ) * (2 * Real.pi * |(m : ℝ)|) ≤ ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
            have h1 := norm_sub_norm_le (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) (w₀ s)
            rw [norm_sub_rev, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
            nlinarith [Real.pi_pos]
          have hden_sq : (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 ≤ ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hden_ge 2
            have hrew : ((3 / 4 : ℝ) * (2 * Real.pi * |(m : ℝ)|)) ^ 2 = (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
            linarith
          have hpos_rhs : 0 < (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 := by
            have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hℳ_ne0 m hm)
            positivity
          calc (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2
              ≤ (ρ_m m) ^ 2 / ((9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg _) hpos_rhs hden_sq
            _ = (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := by ring
        have hsum_le : ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ (16 / 9 : ℝ) * η_V := by
          calc _ ≤ ∑ m ∈ ℳ, (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := Finset.sum_le_sum hterm_le
            _ = (16 / 9 : ℝ) * η_V := by rw [← Finset.mul_sum]
        linarith [hη_lt]
      have hh₁_eq : h₁ s = (w₀ s).re * (1 - ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2) := by
        dsimp [h₁, H₁]; rw [Complex.re_sum, mul_sub, mul_one, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]; ring
      have hh₁_le : h₁ s ≤ 0 := by rw [hh₁_eq]; exact mul_nonpos_of_nonpos_of_nonneg hw_le hfactor_pos
      simp [u₁, hsB, max_eq_right hh₁_le]
  have hloc₂ : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, u₂ s = max (h₂ s) 0 := fun s hs => by
    have hre := (hw₀_re s (Metric.ball_subset_ball (min_le_left _ _) hs)).1
    dsimp [u₂, h₂, H₂]; rw [hre, neg_neg]
  have hacf := lemma_4_1_c_acf_monotone_and_lower hu₁_phase hu₂_phase
    (fun s _ => hdisj s) hδ₁ hδ₁R
    ((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₁_diff).1.of_le (by norm_num))
    ((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₂_diff).1.of_le (by norm_num))
    hh₁0 hh₂0
    (by rw [hgsq₁]; exact mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (div_pos (norm_pos_iff.mpr hZ_ne) (norm_pos_iff.mpr hσ'_ne))))
    (by rw [hgsq₂]; exact sq_pos_of_pos (div_pos (norm_pos_iff.mpr hZ_ne) (norm_pos_iff.mpr hσ'_ne)))
    hloc₁ hloc₂
  have hfinal := hacf.2.2.2.2 hu₁_cont hu₂_cont
  have hsqrt1 : Real.sqrt (gradSqReal h₁ 0) = (1 - η_V) * (‖Z‖ / ‖σ'₀‖) := by
    rw [hgsq₁, ← mul_pow, Real.sqrt_sq (mul_nonneg (by linarith) (div_nonneg (norm_nonneg _) (norm_nonneg _)))]
  have hsqrt2 : Real.sqrt (gradSqReal h₂ 0) = ‖Z‖ / ‖σ'₀‖ := by
    rw [hgsq₂, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hsqrt1, hsqrt2] at hfinal
  refine ⟨hu₁_phase, hu₂_phase, hu₁_cont, hu₂_cont, hdisj, hu₁_le, ?_⟩
  have hrew : Real.pi * R ^ 2 * ((1 - η_V) * (‖Z‖ / ‖σ'₀‖)) * (‖Z‖ / ‖σ'₀‖) =
      Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) := by ring
  linarith

/-- **Lemma 6.5(b) Barrier Tail Sum Bound (`η_V ≤ C₁ (k L / N)² / S + C₂ / N`):**
    If every `m ∈ ℳ` satisfies `S / 20 ≤ |(m : ℝ)| ≤ R₀ + 1` (`40 < S`) and either
    `ρ_m m ≤ C_small / N` or `ρ_m m ≤ C_large * |(m : ℝ)| / N`, then
    `∑ m ∈ ℳ, (ρ_m m)² / (2 π m)² ≤ (20 * C_small²) / (π² * S * N²) + (2 R₀ + 3) * C_large² / (4 π² * N²)`. -/
theorem lemma_6_5_eta_sum_bound
    (ℳ : Finset ℤ) (ρ_m : ℤ → ℝ) {S R₀ C_small C_large : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hS : 40 < S) (hR₀ : 0 < R₀) (hCs : 0 ≤ C_small) (hCl : 0 ≤ C_large)
    (hℳ_lo : ∀ m ∈ ℳ, S / 20 ≤ |(m : ℝ)|)
    (hℳ_hi : ∀ m ∈ ℳ, |(m : ℝ)| ≤ R₀ + 1)
    (hρm_nn : ∀ m ∈ ℳ, 0 ≤ ρ_m m)
    (hρm_split : ∀ m ∈ ℳ, ρ_m m ≤ C_small / (N : ℝ) ∨ ρ_m m ≤ C_large * |(m : ℝ)| / (N : ℝ)) :
    (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) ≤
      (40 * C_small ^ 2) / (Real.pi ^ 2 * S * (N : ℝ) ^ 2) +
      (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Split `ℳ` into `ℳ_small` (`ρ_m m ≤ C_small / N`) and `ℳ_large` (rest):
  let ℳ_s := ℳ.filter (fun m => ρ_m m ≤ C_small / (N : ℝ))
  let ℳ_l := ℳ.filter (fun m => ¬ (ρ_m m ≤ C_small / (N : ℝ)))
  have hsplit_sum : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) =
      (∑ m ∈ ℳ_s, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) +
      (∑ m ∈ ℳ_l, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not ℳ _ _).symm
  rw [hsplit_sum]
  refine add_le_add ?_ ?_
  · -- Small part: `∑_{m ∈ ℳ_s} 1 / m² ≤ 2 * ∑_{n = ⌊S/20⌋}^{⌈R₀+1⌉} 1 / n² ≤ 2 * (2 / (S / 20 - 1)) ≤ 160 / S`!
    set M₀ : ℕ := Nat.floor (S / 20)
    have hM₀_ge2 : 2 ≤ M₀ := Nat.le_floor (by linarith)
    set M₁ : ℕ := Nat.ceil (R₀ + 1) + 1
    -- Telescoping bound: `∑_{n ∈ Ico M₀ M₁} (1 / (n : ℝ)²) ≤ 1 / (M₀ - 1 : ℝ)`!
    have htele : ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ ≤ 1 / ((M₀ - 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ ≤
          1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := le_trans hM₀_ge2 (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        rw [hcast] at hnm1_pos ⊢
        have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
          field_simp [hnm1_pos.ne', hn_pos.ne']; ring
        rw [hdiff, ← one_div, one_div_le_one_div (sq_pos_of_pos hn_pos) (mul_pos hnm1_pos hn_pos)]
        nlinarith
      calc ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹
          ≤ ∑ n ∈ Finset.Ico M₀ M₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ 1 / ((M₀ - 1 : ℕ) : ℝ) := by
            by_cases hle : M₀ ≤ M₁
            · have hsum_tele' : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.range k,
                  (1 / ((M₀ + j - 1 : ℕ) : ℝ) - 1 / ((M₀ + j : ℕ) : ℝ)) =
                  1 / ((M₀ - 1 : ℕ) : ℝ) - 1 / ((M₀ + k - 1 : ℕ) : ℝ) := by
                intro k hk; induction k with
                | zero => omega
                | succ j ih =>
                  by_cases hj0 : j = 0
                  · subst hj0; simp
                  · rw [Finset.sum_range_succ, ih (Nat.one_le_iff_ne_zero.mpr hj0)]
                    have heq2 : M₀ + (j + 1) - 1 = M₀ + j := by omega
                    rw [heq2]; ring
              by_cases hlt : M₀ < M₁
              · have hbij : ∑ n ∈ Finset.Ico M₀ M₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                    ∑ j ∈ Finset.range (M₁ - M₀), (1 / ((M₀ + j - 1 : ℕ) : ℝ) - 1 / ((M₀ + j : ℕ) : ℝ)) := by
                  refine Finset.sum_bij (fun n _ => n - M₀) ?_ ?_ ?_ ?_
                  · intro n hn; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hn; omega
                  · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨M₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro n hn
                    have := Finset.mem_Ico.mp hn
                    have h1 : M₀ + (n - M₀) = n := by omega
                    rw [h1]
                rw [hbij, hsum_tele' (M₁ - M₀) (by omega)]
                have hnn : 0 ≤ 1 / ((M₀ + (M₁ - M₀) - 1 : ℕ) : ℝ) := by positivity
                linarith
              · have heq : M₀ = M₁ := le_antisymm hle (not_lt.mp hlt)
                rw [heq, Finset.Ico_self, Finset.sum_empty]; positivity
            · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    -- Map `ℳ_s` to positive and negative halves inside `Ico M₀ M₁`!
    have hsum_inv : ∑ m ∈ ℳ_s, ((m : ℝ) ^ 2)⁻¹ ≤ 2 * (1 / ((M₀ - 1 : ℕ) : ℝ)) := by
      let posM := ℳ_s.filter (fun m : ℤ => 0 < m)
      let negM := ℳ_s.filter (fun m : ℤ => ¬ (0 < m))
      rw [← Finset.sum_filter_add_sum_filter_not ℳ_s (fun m : ℤ => 0 < m)]
      have hpos_le : ∑ m ∈ posM, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := by
        have hinj : ∀ a ∈ posM, ∀ b ∈ posM, a.toNat = b.toNat → a = b := fun a ha b hb h => by
          have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2; omega
        have hmaps : Finset.image Int.toNat posM ⊆ Finset.Ico M₀ M₁ := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hmM := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hm0 := (Finset.mem_filter.mp hm).2
          have hcast : (m.toNat : ℝ) = |(m : ℝ)| := by
            rw [abs_of_pos (Int.cast_pos.mpr hm0)]; exact_mod_cast Int.toNat_of_nonneg hm0.le
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · have hfl : (M₀ : ℝ) ≤ S / 20 := Nat.floor_le (by linarith)
            have hle : (M₀ : ℝ) ≤ (m.toNat : ℝ) := hfl.trans (by rw [hcast]; exact hℳ_lo m hmM)
            exact_mod_cast hle
          · have h1 : (m.toNat : ℝ) ≤ R₀ + 1 := by rw [hcast]; exact hℳ_hi m hmM
            have h2 : m.toNat ≤ Nat.ceil (R₀ + 1) := by exact_mod_cast h1.trans (Nat.le_ceil _)
            omega
        calc ∑ m ∈ posM, ((m : ℝ) ^ 2)⁻¹ = ∑ n ∈ posM.image Int.toNat, ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
              refine Finset.sum_congr rfl (fun m hm => ?_)
              have hm0 := (Finset.mem_filter.mp hm).2
              have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0.le
              rw [hcast]
          _ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      have hneg_le : ∑ m ∈ negM, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := by
        have hm_lt0 : ∀ m ∈ negM, m < 0 := fun m hm => by
          have h1 := (Finset.mem_filter.mp hm).2
          have h2 := hℳ_lo m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hne : m ≠ 0 := by intro h0; subst h0; simp at h2; linarith
          omega
        have hinj : ∀ a ∈ negM, ∀ b ∈ negM, (-a).toNat = (-b).toNat → a = b := fun a ha b hb h => by
          have ha0 := hm_lt0 a ha; have hb0 := hm_lt0 b hb; omega
        have hmaps : Finset.image (fun m : ℤ => (-m).toNat) negM ⊆ Finset.Ico M₀ M₁ := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hmM := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hm0 := hm_lt0 m hm
          have hcast : ((-m).toNat : ℝ) = |(m : ℝ)| := by
            rw [abs_of_neg (Int.cast_lt_zero.mpr hm0)]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · have hfl : (M₀ : ℝ) ≤ S / 20 := Nat.floor_le (by linarith)
            have hle : (M₀ : ℝ) ≤ ((-m).toNat : ℝ) := hfl.trans (by rw [hcast]; exact hℳ_lo m hmM)
            exact_mod_cast hle
          have h1 : ((-m).toNat : ℝ) ≤ R₀ + 1 := by rw [hcast]; exact hℳ_hi m hmM
          have h2 : (-m).toNat ≤ Nat.ceil (R₀ + 1) := by exact_mod_cast h1.trans (Nat.le_ceil _)
          omega
        calc ∑ m ∈ negM, ((m : ℝ) ^ 2)⁻¹ = ∑ n ∈ negM.image (fun m : ℤ => (-m).toNat), ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
              refine Finset.sum_congr rfl (fun m hm => ?_)
              have hm0 := hm_lt0 m hm
              have hcast : ((-m).toNat : ℝ) = -(m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
              rw [hcast, neg_sq]
          _ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      linarith
    -- Since `S > 40`, `M₀ = ⌊S / 20⌋ > S / 20 - 1`, so `M₀ - 1 ≥ S / 20 - 2 ≥ S / 80`?
    -- Wait: at `S = 40.1`, `M₀ = 2`, `M₀ - 1 = 1` and `S / 80 = 0.501 < 1`! Check `∀ S > 40`, `S / 80 ≤ ⌊S / 20⌋ - 1`!
    -- If `40 < S < 60`: `M₀ = 2`, `M₀ - 1 = 1 ≥ 60 / 80 = 3/4 > S / 80`!
    -- If `60 ≤ S`: `M₀ > S / 20 - 1`, so `M₀ - 1 > S / 20 - 2 ≥ S / 20 - S / 30 = S / 60 > S / 80`!!
    -- Therefore `2 / (M₀ - 1) ≤ 160 / S`, and dividing by `(2 π)² = 4 π²` gives **`40 / (π² * S)`**!! EXACT CONSTANT `40`!!
    have hM0_lb : S / 80 ≤ ((M₀ - 1 : ℕ) : ℝ) := by
      have hcast : ((M₀ - 1 : ℕ) : ℝ) = (M₀ : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ M₀ by omega), Nat.cast_one]
      rw [hcast]
      by_cases h60 : S < 60
      · have hge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge2
        linarith
      · push_neg at h60
        have hfl : S / 20 - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor (S / 20)
        linarith
    have hinv_le : 2 * (1 / ((M₀ - 1 : ℕ) : ℝ)) ≤ 160 / S := by
      rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by linarith)]; linarith
    calc ∑ m ∈ ℳ_s, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
        ≤ ∑ m ∈ ℳ_s, ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM := (Finset.mem_filter.mp hm).1
          have hle := (Finset.mem_filter.mp hm).2
          have hsq : (ρ_m m) ^ 2 ≤ (C_small / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (hρm_nn m hmM) hle 2
          have hrew : (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2 = ((ρ_m m) ^ 2 / (4 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
      _ = ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * ∑ m ∈ ℳ_s, ((m : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * (160 / S) :=
          mul_le_mul_of_nonneg_left (hsum_inv.trans hinv_le) (by positivity)
      _ = (40 * C_small ^ 2) / (Real.pi ^ 2 * S * (N : ℝ) ^ 2) := by
          rw [div_pow]; field_simp [Real.pi_pos.ne', hN_pos.ne', (show S ≠ 0 by linarith)]; ring
  · -- Large part: each `m ∈ ℳ_l` has `ρ_m m ≤ C_large * |m| / N`, so each term is `≤ C_large² / (4 π² N²)`,
    -- and `ℳ_l.card ≤ 2 * ⌊R₀ + 1⌋ + 1 ≤ 2 * R₀ + 5`!
    have hcard_le : (ℳ_l.card : ℝ) ≤ 2 * R₀ + 5 := by
      set B : ℤ := Int.ceil (R₀ + 1)
      have hsub : ℳ_l ⊆ Finset.Icc (-B) B := by
        intro m hm
        have hmM := (Finset.mem_filter.mp hm).1
        have hhi := hℳ_hi m hmM
        have hB : R₀ + 1 ≤ (B : ℝ) := Int.le_ceil _
        rw [Finset.mem_Icc]
        have habs := abs_le.mp (hhi.trans hB)
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      have h1 : ℳ_l.card ≤ (Finset.Icc (-B) B).card := Finset.card_le_card hsub
      have h2 : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ B + 1 - -B := by
          have : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by linarith) (Int.le_ceil _)
          have : 0 < B := by exact_mod_cast this
          omega
        have hcast : ((B + 1 - -B).toNat : ℝ) = ((B + 1 - -B : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; push_cast; ring
      have hB_lt : (B : ℝ) < R₀ + 2 := Int.ceil_lt_add_one (R₀ + 1) |>.trans_eq (by ring)
      have h1' : (ℳ_l.card : ℝ) ≤ ((Finset.Icc (-B) B).card : ℝ) := by exact_mod_cast h1
      linarith
    calc ∑ m ∈ ℳ_l, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
        ≤ ∑ _m ∈ ℳ_l, C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM := (Finset.mem_filter.mp hm).1
          have hnot := (Finset.mem_filter.mp hm).2
          have hle := (hρm_split m hmM).resolve_left hnot
          have hsq : (ρ_m m) ^ 2 ≤ (C_large * |(m : ℝ)| / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (hρm_nn m hmM) hle 2
          have hm_ne : (m : ℝ) ≠ 0 := by intro h0; have := hℳ_lo m hmM; rw [h0, abs_zero] at this; linarith
          calc (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
              ≤ (C_large * |(m : ℝ)| / (N : ℝ)) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right hsq (by positivity)
            _ = C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
                rw [div_pow, mul_pow, sq_abs]; field_simp [Real.pi_pos.ne', hN_pos.ne', hm_ne]; ring
      _ = (ℳ_l.card : ℝ) * (C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2)) := by simp
      _ ≤ (2 * R₀ + 5) * (C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by ring


end DualSmale.Proofs
end
end





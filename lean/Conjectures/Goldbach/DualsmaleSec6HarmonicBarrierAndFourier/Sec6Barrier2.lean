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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier1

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

/-- **Openness of Reaching an Open Target Set along an Ascending Lift:**
    If `s₀` has an ascending lift `γ` on `[0, T]` (`T > 0`, `γ T ∈ V` open), then every `s` in a
    neighborhood of `s₀` also has an ascending lift on `[0, T]` ending in `V`, depending
    holomorphically on `s`! -/
theorem ascLift_open_reach {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T_end : ℝ} (hT_end : 0 < T_end) {T : ℝ} (hT : T_end < T)
    {γ : ℝ → ℂ} (hγ : IsAscLift F_s R₀ s₀ T γ) {V : Set ℂ} (hV : IsOpen V) (hreach : γ T_end ∈ V) :
    ∃ η > 0, Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      ∀ s ∈ Metric.ball s₀ η, ∃ T' > T_end, ∃ γ_s : ℝ → ℂ, IsAscLift F_s R₀ s T' γ_s ∧ γ_s T_end ∈ V := by
  -- Induction on finite step count `n` covering `[0, T_end]` by local-inverse balls!
  -- First, for EVERY `t ∈ [0, T_end]`, `ascLift_local_holomorphic` at `γ t` gives a step radius `ε_t > 0`
  -- and a holomorphic transition map `(s, τ) ↦ φ_t(exp(-τ) F_s s)` for `s ∈ ball (γ t) μ_t` and `|τ| < ε_t / 2`!
  have hstep_loc : ∀ t ∈ Set.Icc (0 : ℝ) T_end,
      ∃ (ε μ : ℝ) (Ψ : ℂ → ℂ → ℂ), 0 < ε ∧ 0 < μ ∧
        Metric.ball (γ t) μ ⊆ Metric.ball (0 : ℂ) R₀ ∧
        (∀ s ∈ Metric.ball (γ t) μ, ∀ w ∈ Metric.ball (0 : ℂ) ε,
          Ψ s w ∈ Metric.ball (0 : ℂ) R₀ ∧
          F_s (Ψ s w) = Complex.exp (-w) * F_s s ∧
          deriv F_s (Ψ s w) ≠ 0 ∧
          Ψ s 0 = s) ∧
        ContinuousOn (fun p : ℂ × ℂ => Ψ p.1 p.2) (Metric.ball (γ t) μ ×ˢ Metric.ball 0 ε) := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩
    have hsp := hγ.2.2.2 t ht_Ico
    have hFt : F_s (γ t) ≠ 0 := by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
    have hF_an : AnalyticAt ℂ F_s (γ t) := (hF_diff.analyticOnNhd Metric.isOpen_ball) (γ t) hsp.1
    set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s (γ t)) (γ t) hsp.2.2
    have hloc_an : AnalyticAt ℂ loc (F_s (γ t)) := hF_an.analyticAt_localInverse hsp.2.2
    have hloc_val : loc (F_s (γ t)) = γ t := by
      simpa [loc] using HasStrictFDerivAt.localInverse_apply_image
        (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hsp.2.2)
    have hright : ∀ᶠ u in 𝓝 (F_s (γ t)), F_s (loc u) = u :=
      HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp.2.2)
    have hleft : ∀ᶠ s in 𝓝 (γ t), loc (F_s s) = s :=
      HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp.2.2)
    have hloc_in : ∀ᶠ u in 𝓝 (F_s (γ t)), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
      hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hsp.1)
    have hloc_dne : ∀ᶠ u in 𝓝 (F_s (γ t)), deriv F_s (loc u) ≠ 0 :=
      hloc_an.continuousAt.eventually (by rw [hloc_val]; exact (hF_an.deriv).continuousAt.eventually_ne hsp.2.2)
    have hloc_cont : ∀ᶠ u in 𝓝 (F_s (γ t)), ContinuousAt loc u :=
      hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)
    let target : ℂ × ℂ → ℂ := fun p => Complex.exp (-p.2) * F_s p.1
    have ht_cont : ContinuousAt target (γ t, 0) :=
      ((Complex.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_snd).mul
        (ContinuousAt.comp (g := F_s) (f := Prod.fst) hF_an.continuousAt continuousAt_fst)
    have ht0 : target (γ t, 0) = F_s (γ t) := by simp [target]
    have hev_p : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0),
        p.1 ∈ Metric.ball (0 : ℂ) R₀ ∧ loc (F_s p.1) = p.1 ∧
        loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
        deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) := by
      have h1a : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0), p.1 ∈ Metric.ball (0 : ℂ) R₀ :=
        continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hsp.1)
      have h1b : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0), loc (F_s p.1) = p.1 := by
        have hmem : {s : ℂ | loc (F_s s) = s} ∈ 𝓝 (γ t) := hleft
        exact Filter.eventually_of_mem (continuousAt_fst.preimage_mem_nhds hmem) (fun p hp => hp)
      have h1 := h1a.and h1b
      have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0),
          loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
          deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) := by
        rw [← ht0] at hloc_in hright hloc_dne hloc_cont
        exact ht_cont.eventually (hloc_in.and (hright.and (hloc_dne.and hloc_cont)))
      exact h1.and h2 |>.mono (fun p ⟨⟨a, b⟩, ⟨c, d, e, f⟩⟩ => ⟨a, b, c, d, e, f⟩)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_p
    -- Extract product balls `(ball (γ t) μ) ×ˢ (ball 0 ε)` directly via `Metric.eventually_nhds_iff_ball`!
    rcases hev_p with ⟨P₁, hP₁, P₂, hP₂, hP_imp⟩
    obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₁
    obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₂
    refine ⟨ε, μ, fun s w => loc (Complex.exp (-w) * F_s s), hε, hμ, ?_, ?_, ?_⟩
    · intro s hs; exact (hP_imp (hμ_sub s hs) (hε_sub 0 (Metric.mem_ball_self hε))).1
    · intro s hs w hw
      have hp := hP_imp (hμ_sub s hs) (hε_sub w hw)
      refine ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
      simpa using hp.2.1
    · intro p hp
      have hp_spec := hP_imp (hμ_sub p.1 hp.1) (hε_sub p.2 hp.2)
      have ht_c : ContinuousAt target p :=
        ((Complex.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_snd).mul
          ((hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_spec.1)).comp continuousAt_fst)
      exact (hp_spec.2.2.2.2.2.comp ht_c).continuousWithinAt
  -- By Lebesgue number lemma on compact `[0, T_end]`, pick a uniform mesh `0 = t_0 < t_1 < ... < t_m = T_end`
  -- where each interval `[t_j, t_{j+1}]` has length `< ε_j` AND `γ([t_j, t_{j+1}]) ⊆ ball (γ t_j) μ_j`!
  choose ε μ Ψ hε hμ hμ_R₀ hΨ_prop hΨ_cont using hstep_loc
  -- Actually, even simpler: prove the openness statement for ALL `t ∈ [0, T_end]` by supremum of good times!
  let Good : Set ℝ := {t ∈ Set.Icc 0 T_end |
    ∃ (η : ℝ) (Φ : ℂ → ℝ → ℂ), 0 < η ∧ Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      (∀ s ∈ Metric.ball s₀ η, ∃ T' > t, IsAscLift F_s R₀ s T' (Φ s)) ∧
      ContinuousOn (fun s => Φ s t) (Metric.ball s₀ η)}
  -- Wait: for `t = T_end`, once `T_end ∈ Good`, `ContinuousOn (fun s => Φ s T_end) (ball s₀ η)` + `Φ s₀ T_end = γ T_end ∈ V`
  -- immediately gives `η' ≤ η` with `Φ s T_end ∈ V`! And to get lift on `[0, T)` we just note `T_end < T`!
  -- Actually, let's check if we need `T` or just `T_end + δ`! Let's prove `∀ t ∈ Icc 0 T_end, t ∈ Good` cleanly by induction on `n` uniform steps `k * (T_end / N)`!
  -- Find a uniform `δ_step > 0` via compactness of `[0, T_end]` such that for EVERY `t ∈ [0, T_end]`,
  -- `∃ t' ∈ [0, T_end]` with `t ∈ ball t' δ_step` and `ε t' > 2 * δ_step` and `γ t ∈ ball (γ t') (μ t' / 2)`!
  have hcov : Set.Icc (0 : ℝ) T_end ⊆ ⋃ t : Set.Icc (0 : ℝ) T_end,
      (Metric.ball t.1 (ε t.1 t.2 / 2) ∩
        {τ : ℝ | τ ∈ Set.Ico 0 T → γ τ ∈ Metric.ball (γ t.1) (μ t.1 t.2 / 2)}) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hε t ht)),
      fun _ => Metric.mem_ball_self (half_pos (hμ t ht))⟩
  -- For each `t ∈ Icc 0 T_end`, pick `r_t > 0` (`r_t < ε t / 2`) so `γ '' (Icc 0 T_end ∩ ball t r_t) ⊆ ball (γ t) (μ t / 2)`.
  have hrt : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T_end), ∃ r > 0, r < ε t ht / 2 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) T_end, |τ - t| < r → γ τ ∈ Metric.ball (γ t) (μ t ht / 2) := by
    intro t ht
    have hc := (hγ.2.2.1.mono (fun τ (hτ : τ ∈ Set.Icc 0 T_end) => ⟨hτ.1, lt_of_le_of_lt hτ.2 hT⟩)) t ht
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousWithinAt_iff.mp hc (μ t ht / 2) (half_pos (hμ t ht))
    refine ⟨min r₁ (ε t ht / 3), lt_min hr₁ (by linarith [hε t ht]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hε t ht]), fun τ hτ hdist => ?_⟩
    exact Metric.mem_ball.mpr (hr₁_sub hτ (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)))
  choose r_t hr_pos hr_lt hr_maps using hrt
  obtain ⟨s_fin, hs_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun t => Metric.ball t (if ht : t ∈ Set.Icc 0 T_end then r_t t ht else 1))
    (fun t ht => by rw [dif_pos ht]; exact Metric.ball_mem_nhds t (hr_pos t ht))
  -- Wait: simpler than Lebesgue number: use a finite cover `s_fin` of `[0, T_end]` directly via `Nat.find` / strong induction!
  -- Actually, since `s_fin` is finite, there exists `δ_min > 0` (Lebesgue number via `IsCompact.exists_lebesgue_number` or explicit minimal overlap)
  -- such that for EVERY `t ∈ [0, T_end]`, `∃ c ∈ s_fin` with `c ∈ Icc 0 T_end` and `ball t δ_min ⊆ ball c (r_t c hc)`!
  -- Even simpler: prove by strong induction on `n : ℕ` that if `T_end ≤ n * δ_min`, then `Good` holds at `T_end`!
  -- Let's use `exists_lebesgue_number` from Mathlib (or prove the 10-line Lebesgue number directly)!
  have hleb : ∃ δ_step > 0, ∀ t ∈ Set.Icc (0 : ℝ) T_end, ∃ c ∈ Set.Icc (0 : ℝ) T_end,
      ∃ (hc : c ∈ Set.Icc (0 : ℝ) T_end), |t - c| < r_t c hc ∧ δ_step < ε c hc ∧
        ∀ τ ∈ Set.Icc t (min T_end (t + δ_step)), |τ - c| < r_t c hc := by
    -- Direct compactness proof of Lebesgue number on `[0, T_end]`!
    by_contra hnot; push_neg at hnot
    -- For each `n : ℕ`, pick `t_n ∈ [0, T_end]` failing at `δ_step = 1 / (n + 1)`!
    have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) T_end, ∀ (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) T_end),
        |t - c| < r_t c hc → 1 / ((n + 1 : ℕ) : ℝ) < ε c hc →
        ∃ τ ∈ Set.Icc t (min T_end (t + 1 / ((n + 1 : ℕ) : ℝ))), r_t c hc ≤ |τ - c| := fun n => by
      obtain ⟨t, ht, hfail⟩ := hnot (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
      refine ⟨t, ht, fun c hc h1 h2 => ?_⟩
      by_contra hall; push_neg at hall
      obtain ⟨τ, hτ, hge⟩ := hfail c hc hc h1 h2
      exact not_lt_of_ge hge (hall τ hτ)
    choose tn htn_Icc htn_fail using hex
    obtain ⟨c₀, hc₀_Icc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq htn_Icc
    have hε_pos : 0 < ε c₀ hc₀_Icc := hε c₀ hc₀_Icc
    have hr_c0 : 0 < r_t c₀ hc₀_Icc := hr_pos c₀ hc₀_Icc
    set m0 : ℝ := min (r_t c₀ hc₀_Icc / 3) (ε c₀ hc₀_Icc / 3)
    have hm0 : 0 < m0 := lt_min (by positivity) (by positivity)
    have hev1 := hφ_tend.eventually (Metric.ball_mem_nhds c₀ hm0)
    have hev2 : ∀ᶠ k in atTop, 1 / ((φ k + 1 : ℕ) : ℝ) < m0 := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        refine h0.congr (fun k => ?_)
        simp [Function.comp_def, Nat.cast_add, Nat.cast_one]
      exact h1.eventually (Iio_mem_nhds hm0)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hdist_c0 : |tn (φ k) - c₀| < m0 := by simpa [Metric.mem_ball, Real.dist_eq] using hk1
    have h1 : |tn (φ k) - c₀| < r_t c₀ hc₀_Icc := lt_of_lt_of_le hdist_c0 ((min_le_left _ _).trans (by linarith))
    have h2 : 1 / ((φ k + 1 : ℕ) : ℝ) < ε c₀ hc₀_Icc :=
      lt_of_lt_of_le hk2 ((min_le_right _ _).trans (by linarith))
    obtain ⟨τ, hτ_Icc, hτ_ge⟩ := htn_fail (φ k) c₀ hc₀_Icc h1 h2
    have hτ_le : τ ≤ tn (φ k) + 1 / ((φ k + 1 : ℕ) : ℝ) := hτ_Icc.2.trans (min_le_right _ _)
    have hτ_dist : |τ - c₀| ≤ |τ - tn (φ k)| + |tn (φ k) - c₀| := abs_sub_le _ _ _
    have hτ_tn : |τ - tn (φ k)| ≤ 1 / ((φ k + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hτ_Icc.1)]; linarith
    have hm0_r : m0 ≤ r_t c₀ hc₀_Icc / 3 := min_le_left _ _
    linarith
  obtain ⟨δ_step, hδ_step, hleb_spec⟩ := hleb
  -- Now prove by induction on `n : ℕ` that for every `t_k = min T_end (n * δ_step)`, there exists an open ball around `s₀`
  -- carrying a lift up to `t_k` depending continuously on `s` at `t_k`!
  have hind : ∀ n : ℕ, ∃ (η : ℝ) (Φ : ℂ → ℝ → ℂ), 0 < η ∧
      Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      (∀ s ∈ Metric.ball s₀ η, ∃ T' > min T_end ((n : ℝ) * δ_step),
        IsAscLift F_s R₀ s T' (Φ s)) ∧
      ContinuousOn (fun s => Φ s (min T_end ((n : ℝ) * δ_step))) (Metric.ball s₀ η) ∧
      Φ s₀ (min T_end ((n : ℝ) * δ_step)) = γ (min T_end ((n : ℝ) * δ_step)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT_end.le]
      -- At `t = 0`, use `hstep_loc 0`:
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T_end := ⟨le_rfl, hT_end.le⟩
      refine ⟨μ 0 h0_Icc, fun s τ => Ψ 0 h0_Icc s (τ : ℂ), hμ 0 h0_Icc, ?_, ?_, ?_, ?_⟩
      · rw [← hγ.2.1]; exact hμ_R₀ 0 h0_Icc
      · intro s hs
        rw [← hγ.2.1] at hs
        refine ⟨ε 0 h0_Icc, hε 0 h0_Icc, hε 0 h0_Icc, ?_, ?_, ?_⟩
        · exact (hΨ_prop 0 h0_Icc s hs 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
        · refine (hΨ_cont 0 h0_Icc).comp
            (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun τ hτ => ?_)
          exact ⟨hs, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2⟩
        · intro τ hτ
          have hw : (τ : ℂ) ∈ Metric.ball (0 : ℂ) (ε 0 h0_Icc) := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2
          rcases hΨ_prop 0 h0_Icc s hs (τ : ℂ) hw with ⟨a, b, c, _⟩
          exact ⟨a, b, c⟩
      · intro s hs
        have h1 : ∀ w ∈ Metric.ball s₀ (μ 0 h0_Icc), Ψ 0 h0_Icc w 0 = w := fun w hw => by
          rw [← hγ.2.1] at hw
          exact (hΨ_prop 0 h0_Icc w hw 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
        exact continuousWithinAt_id.congr (fun w hw => by simpa using h1 w hw) (by simpa using h1 s hs)
      · have hs0 : s₀ ∈ Metric.ball (γ 0) (μ 0 h0_Icc) := by rw [hγ.2.1]; exact Metric.mem_ball_self (hμ 0 h0_Icc)
        simpa [hγ.2.1] using (hΨ_prop 0 h0_Icc s₀ hs0 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
    | succ k ih =>
      rcases ih with ⟨η_k, Φ_k, hη_k, hη_R₀, hlift_k, hcont_k, hval_k⟩
      set t_k : ℝ := min T_end ((k : ℝ) * δ_step)
      set t_next : ℝ := min T_end (((k + 1 : ℕ) : ℝ) * δ_step)
      by_cases hdone : t_k = T_end
      · have hnext_eq : t_next = T_end := by
          dsimp [t_next, t_k] at hdone ⊢
          rw [min_eq_left_iff] at hdone ⊢
          push_cast; nlinarith
        rw [hnext_eq]; rw [hdone] at hlift_k hcont_k hval_k
        exact ⟨η_k, Φ_k, hη_k, hη_R₀, hlift_k, hcont_k, hval_k⟩
      · have htk_Icc : t_k ∈ Set.Icc (0 : ℝ) T_end := ⟨le_min hT_end.le (by positivity), min_le_left _ _⟩
        have htk_le_next : t_k ≤ t_next := min_le_min_left T_end (by push_cast; linarith)
        have hdt_eq : t_next ≤ t_k + δ_step := by
          dsimp [t_k, t_next]
          have htk_eq : min T_end ((k : ℝ) * δ_step) = (k : ℝ) * δ_step := by
            rcases min_cases T_end ((k : ℝ) * δ_step) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hdone
            · exact h
          rw [htk_eq]
          exact (min_le_right _ _).trans (by push_cast; linarith)
        obtain ⟨c, _, hc_Icc, htk_c, hstep_ε, _⟩ := hleb_spec t_k htk_Icc
        -- `γ t_k ∈ ball (γ c) (μ c / 2)`!
        have hγ_tk_in : γ t_k ∈ Metric.ball (γ c) (μ c hc_Icc / 2) :=
          hr_maps c hc_Icc t_k htk_Icc htk_c
        -- Since `Φ_k s t_k → Φ_k s₀ t_k = γ t_k`, shrink `η_k` to `η' > 0` so `Φ_k s t_k ∈ ball (γ c) (μ c)`!
        have hc_at : ContinuousAt (fun s => Φ_k s t_k) s₀ :=
          hcont_k.continuousAt (Metric.ball_mem_nhds s₀ hη_k)
        have hmem_tk : Φ_k s₀ t_k ∈ Metric.ball (γ c) (μ c hc_Icc) := by
          rw [hval_k]; exact Metric.ball_subset_ball (by linarith [hμ c hc_Icc]) hγ_tk_in
        have hev_in : ∀ᶠ s in 𝓝 s₀, Φ_k s t_k ∈ Metric.ball (γ c) (μ c hc_Icc) :=
          hc_at.eventually (Metric.isOpen_ball.mem_nhds hmem_tk)
        obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_in
        set η' : ℝ := min η_k η₁
        have hη' : 0 < η' := lt_min hη_k hη₁
        have hdt_lt_ε : t_next - t_k < ε c hc_Icc := by linarith [hdt_eq, hstep_ε]
        -- Extend `Φ_k s` from `[0, t_k]` to `[0, t_k + ε c)` via `Ψ c (Φ_k s t_k) (τ - t_k)`!
        let Φ_next : ℂ → ℝ → ℂ := fun s τ =>
          if τ < t_k then Φ_k s τ else Ψ c hc_Icc (Φ_k s t_k) ((τ - t_k : ℝ) : ℂ)
        refine ⟨η', Φ_next, hη', (Metric.ball_subset_ball (min_le_left _ _)).trans hη_R₀, ?_, ?_, ?_⟩
        · intro s hs
          have hs_k : s ∈ Metric.ball s₀ η_k := Metric.ball_subset_ball (min_le_left _ _) hs
          have hs_in : Φ_k s t_k ∈ Metric.ball (γ c) (μ c hc_Icc) := hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)
          obtain ⟨T_k, hTk_gt, hlift_s⟩ := hlift_k s hs_k
          refine ⟨t_k + ε c hc_Icc, by linarith, by linarith [htk_Icc.1, hε c hc_Icc], ?_, ?_, ?_⟩
          · dsimp [Φ_next]
            by_cases h0 : (0 : ℝ) < t_k
            · rw [if_pos h0]; exact hlift_s.2.1
            · have htk0 : t_k = 0 := le_antisymm (not_lt.mp h0) htk_Icc.1
              rw [if_neg h0, htk0, sub_self, Complex.ofReal_zero]
              rw [htk0] at hs_in
              rw [(hΨ_prop c hc_Icc (Φ_k s 0) hs_in 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2]
              exact hlift_s.2.1
          · -- Continuity of `Φ_next s` on `[0, t_k + ε c)`:
            have hc1 : ContinuousOn (Φ_k s) (Set.Icc 0 t_k) :=
              hlift_s.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hTk_gt⟩)
            have hc2 : ContinuousOn (fun τ : ℝ => Ψ c hc_Icc (Φ_k s t_k) ((τ - t_k : ℝ) : ℂ))
                (Set.Ico t_k (t_k + ε c hc_Icc)) :=
              (hΨ_cont c hc_Icc).comp
                (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                (fun τ hτ => ⟨hs_in, by
                  show ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
                  linarith [hτ.2]⟩)
            have hglue : Ψ c hc_Icc (Φ_k s t_k) 0 = Φ_k s t_k :=
              (hΨ_prop c hc_Icc (Φ_k s t_k) hs_in 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2
            intro τ hτ
            by_cases hlt : τ < t_k
            · have hnh : Set.Ico 0 t_k ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio t_k, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              exact ((hc1.mono Set.Ico_subset_Icc_self τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, hu.2])) (by simp [Φ_next, hlt])
            · by_cases heq : τ = t_k
              · subst heq
                rw [Metric.continuousWithinAt_iff]
                intro δ hδ
                obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_k ⟨htk_Icc.1, le_rfl⟩) δ hδ
                obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_k ⟨le_rfl, by linarith [hε c hc_Icc]⟩) δ hδ
                refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
                simp only [Φ_next, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero]
                by_cases hu_lt : u < t_k
                · rw [if_pos hu_lt, hglue]
                  exact hL ⟨hu.1, hu_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                · rw [if_neg hu_lt]
                  simpa [sub_self] using hR ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
              · have hgt : t_k < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                have hnh : Set.Ico t_k (t_k + ε c hc_Icc) ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Ioi t_k, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, not_lt.mpr hu.1])) (by simp [Φ_next, hlt])
          · intro τ hτ
            dsimp [Φ_next]
            split_ifs with hlt
            · exact hlift_s.2.2.2 τ ⟨hτ.1, lt_trans hlt hTk_gt⟩
            · have hge : t_k ≤ τ := not_lt.mp hlt
              have hw : ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
                linarith [hτ.2]
              rcases hΨ_prop c hc_Icc (Φ_k s t_k) hs_in _ hw with ⟨h1, h2, h3, _⟩
              refine ⟨h1, ?_, h3⟩
              have hF_tk := (hlift_s.2.2.2 t_k ⟨htk_Icc.1, hTk_gt⟩).2.1
              rw [h2, hF_tk, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
        · -- `ContinuousOn (fun s => Φ_next s t_next) (ball s₀ η')`:
          have hnot_lt : ¬ t_next < t_k := not_lt.mpr htk_le_next
          have hrew : ∀ s, Φ_next s t_next = Ψ c hc_Icc (Φ_k s t_k) ((t_next - t_k : ℝ) : ℂ) := fun s => by
            simp [Φ_next, hnot_lt]
          simp_rw [hrew]
          refine (hΨ_cont c hc_Icc).comp
            ((hcont_k.mono (Metric.ball_subset_ball (min_le_left _ _))).prodMk continuousOn_const) (fun s hs => ?_)
          refine ⟨hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs), ?_⟩
          show ((t_next - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr htk_le_next)]
          exact hdt_lt_ε
        · -- `Φ_next s₀ t_next = γ t_next` by `ascLift_unique`!
          have hs0_mem : s₀ ∈ Metric.ball s₀ η' := Metric.mem_ball_self hη'
          have hnot_lt : ¬ t_next < t_k := not_lt.mpr htk_le_next
          -- Use `hlift_k s₀` and extend to `t_k + ε c > t_next` then apply `ascLift_unique`!
          have htk_s0 : Φ_k s₀ t_k ∈ Metric.ball (γ c) (μ c hc_Icc) :=
            hη₁_sub s₀ (Metric.ball_subset_ball (min_le_right _ _) hs0_mem)
          obtain ⟨T_k, hTk_gt, hlift_s0⟩ := hlift_k s₀ (Metric.mem_ball_self hη_k)
          -- Construct lift of `Φ_next s₀` on `[0, t_k + ε c)` (already proved in goal 1; reuse via `have`? Let's directly verify `Φ_next s₀ t_next = γ t_next` via `ascLift_unique`!)
          have hlift_next_s0 : IsAscLift F_s R₀ s₀ (t_k + ε c hc_Icc) (Φ_next s₀) := by
            refine ⟨by linarith [htk_Icc.1, hε c hc_Icc], ?_, ?_, ?_⟩
            · dsimp [Φ_next]
              by_cases h0 : (0 : ℝ) < t_k
              · rw [if_pos h0]; exact hlift_s0.2.1
              · have htk0 : t_k = 0 := le_antisymm (not_lt.mp h0) htk_Icc.1
                rw [if_neg h0, htk0, sub_self, Complex.ofReal_zero]
                rw [htk0] at htk_s0
                rw [(hΨ_prop c hc_Icc (Φ_k s₀ 0) htk_s0 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2]
                exact hlift_s0.2.1
            · have hc1 : ContinuousOn (Φ_k s₀) (Set.Icc 0 t_k) :=
                hlift_s0.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hTk_gt⟩)
              have hc2 : ContinuousOn (fun τ : ℝ => Ψ c hc_Icc (Φ_k s₀ t_k) ((τ - t_k : ℝ) : ℂ))
                  (Set.Ico t_k (t_k + ε c hc_Icc)) :=
                (hΨ_cont c hc_Icc).comp
                  (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                  (fun τ hτ => ⟨htk_s0, by
                    show ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
                    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
                    linarith [hτ.2]⟩)
              have hglue : Ψ c hc_Icc (Φ_k s₀ t_k) 0 = Φ_k s₀ t_k :=
                (hΨ_prop c hc_Icc (Φ_k s₀ t_k) htk_s0 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2
              intro τ hτ
              by_cases hlt : τ < t_k
              · have hnh : Set.Ico 0 t_k ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Iio t_k, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                exact ((hc1.mono Set.Ico_subset_Icc_self τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, hu.2])) (by simp [Φ_next, hlt])
              · by_cases heq : τ = t_k
                · subst heq
                  rw [Metric.continuousWithinAt_iff]
                  intro δ hδ
                  obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_k ⟨htk_Icc.1, le_rfl⟩) δ hδ
                  obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_k ⟨le_rfl, by linarith [hε c hc_Icc]⟩) δ hδ
                  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
                  simp only [Φ_next, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero]
                  by_cases hu_lt : u < t_k
                  · rw [if_pos hu_lt, hglue]
                    exact hL ⟨hu.1, hu_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                  · rw [if_neg hu_lt]
                    simpa [sub_self] using hR ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
                · have hgt : t_k < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                  have hnh : Set.Ico t_k (t_k + ε c hc_Icc) ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                    rw [mem_nhdsWithin]
                    exact ⟨Set.Ioi t_k, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                  exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, not_lt.mpr hu.1])) (by simp [Φ_next, hlt])
            · intro τ hτ
              dsimp [Φ_next]
              split_ifs with hlt
              · exact hlift_s0.2.2.2 τ ⟨hτ.1, lt_trans hlt hTk_gt⟩
              · have hge : t_k ≤ τ := not_lt.mp hlt
                have hw : ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc) := by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
                  linarith [hτ.2]
                rcases hΨ_prop c hc_Icc (Φ_k s₀ t_k) htk_s0 _ hw with ⟨h1, h2, h3, _⟩
                refine ⟨h1, ?_, h3⟩
                have hF_tk := (hlift_s0.2.2.2 t_k ⟨htk_Icc.1, hTk_gt⟩).2.1
                rw [h2, hF_tk, ← mul_assoc, ← Complex.exp_add]
                congr 2; push_cast; ring
          exact ascLift_unique hF_diff hF₀ hlift_next_s0 hγ t_next
            ⟨le_trans htk_Icc.1 htk_le_next, lt_min (by linarith) (lt_of_le_of_lt (min_le_left _ _) hT)⟩
  -- Pick `n` with `T_end ≤ n * δ_step`!
  obtain ⟨n, hn⟩ := exists_nat_gt (T_end / δ_step)
  have hmin_eq : min T_end ((n : ℝ) * δ_step) = T_end :=
    min_eq_left (by have := (div_lt_iff₀ hδ_step).mp hn; linarith)
  obtain ⟨η, Φ, hη, hη_R₀, hlift_n, hcont_n, hval_n⟩ := hind n
  rw [hmin_eq] at hlift_n hcont_n hval_n
  -- Shrink `η` to `η₁` so `Φ s T_end ∈ V`!
  have hc0 : ContinuousAt (fun s => Φ s T_end) s₀ := hcont_n.continuousAt (Metric.ball_mem_nhds s₀ hη)
  have hevV : ∀ᶠ s in 𝓝 s₀, Φ s T_end ∈ V := hc0.eventually (by dsimp only; rw [hval_n]; exact hV.mem_nhds hreach)
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hevV
  refine ⟨min η η₁, lt_min hη hη₁, (Metric.ball_subset_ball (min_le_left _ _)).trans hη_R₀, fun s hs => ?_⟩
  obtain ⟨T', hT', hls⟩ := hlift_n s (Metric.ball_subset_ball (min_le_left _ _) hs)
  exact ⟨T', hT', Φ s, hls, hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)⟩

/-- **Openness of the Ascending Basin of a Simple Zero `q`:**
    If `q ∈ B(0, R₀)` is a simple zero (`F_s q = 0`, `deriv F_s q ≠ 0`) and `s₀` has a global
    ascending lift `γ` on `[0, ∞)` converging to `q`, then every `s` in a neighborhood of `s₀` also
    has a global ascending lift converging to the SAME zero `q`! -/
theorem ascLift_open_simple_zero_basin {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) R₀) (hFq : F_s q = 0) (hdq : deriv F_s q ≠ 0)
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {γ : ℝ → ℂ}
    (hγ_all : ∀ T > 0, IsAscLift F_s R₀ s₀ T γ)
    (hγ_tend : Tendsto γ atTop (𝓝 q)) :
    ∃ η > 0, Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      ∀ s ∈ Metric.ball s₀ η, ∃ γ_s : ℝ → ℂ,
        (∀ T > 0, IsAscLift F_s R₀ s T γ_s) ∧ Tendsto γ_s atTop (𝓝 q) := by
  have hF_an : AnalyticAt ℂ F_s q := (hF_diff.analyticOnNhd Metric.isOpen_ball) q hq
  set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s q) q hdq
  have hloc_an : AnalyticAt ℂ loc (F_s q) := hF_an.analyticAt_localInverse hdq
  rw [hFq] at hloc_an
  have hloc0 : loc 0 = q := by
    simpa [loc, hFq] using HasStrictFDerivAt.localInverse_apply_image
      (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hdq)
  have hright : ∀ᶠ u in 𝓝 (0 : ℂ), F_s (loc u) = u := by
    simpa [hFq] using HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq)
  have hleft : ∀ᶠ z in 𝓝 q, loc (F_s z) = z :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq)
  have hloc_in : ∀ᶠ u in 𝓝 (0 : ℂ), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
    hloc_an.continuousAt.eventually (by rw [hloc0]; exact Metric.isOpen_ball.mem_nhds hq)
  have hloc_dne : ∀ᶠ u in 𝓝 (0 : ℂ), deriv F_s (loc u) ≠ 0 :=
    hloc_an.continuousAt.eventually (by rw [hloc0]; exact (hF_an.deriv).continuousAt.eventually_ne hdq)
  have hloc_cont : ∀ᶠ u in 𝓝 (0 : ℂ), ContinuousAt loc u :=
    hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.eventually_nhds_iff_ball.mp
    (hright.and (hloc_in.and (hloc_dne.and hloc_cont)))
  obtain ⟨r_q, hr_q, hball_q⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hq) (hleft.and
      (hF_an.continuousAt.eventually (by rw [hFq]; exact Metric.ball_mem_nhds (0 : ℂ) hr_u))))
  -- Since `γ t → q`, pick `T_end > 0` with `γ T_end ∈ ball q r_q`!
  obtain ⟨T_end, hT_end_pos, hγ_in⟩ : ∃ T_end > 0, γ T_end ∈ Metric.ball q r_q := by
    have hev := (hγ_tend.eventually (Metric.ball_mem_nhds q hr_q)).and (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨T_end, h1, h2⟩ := hev.exists
    exact ⟨T_end, h2, h1⟩
  obtain ⟨η, hη, hη_R₀, hopen⟩ := ascLift_open_reach hF_diff hF₀ hT_end_pos (lt_add_one T_end)
    (hγ_all (T_end + 1) (by linarith)) Metric.isOpen_ball hγ_in
  refine ⟨η, hη, hη_R₀, fun s hs => ?_⟩
  obtain ⟨T', hT'_gt, γ_s, hlift_s, hreach_s⟩ := hopen s hs
  have hF_reach : F_s (γ_s T_end) ∈ Metric.ball (0 : ℂ) r_u := (hball_q _ hreach_s).2.2
  have hloc_reach : loc (F_s (γ_s T_end)) = γ_s T_end := (hball_q _ hreach_s).2.1
  -- Glue `γ_s` on `[0, T_end)` with `t ↦ loc (exp(-(t - T_end)) * F_s (γ_s T_end))` on `[T_end, ∞)`!
  let γ_full : ℝ → ℂ := fun t =>
    if t < T_end then γ_s t else loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))
  have htarget_in : ∀ t ≥ T_end, Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end) ∈ Metric.ball (0 : ℂ) r_u := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hexp_le1 : Real.exp (-(t - T_end)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hFr : ‖F_s (γ_s T_end)‖ < r_u := by simpa [Metric.mem_ball, dist_zero_right] using hF_reach
    nlinarith [norm_nonneg (F_s (γ_s T_end))]
  refine ⟨γ_full, fun T hT => ?_, ?_⟩
  · refine ⟨hT, by simp [γ_full, hT_end_pos, hlift_s.2.1], ?_, ?_⟩
    · have hc1 : ContinuousOn γ_s (Set.Icc 0 T_end) :=
        hlift_s.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hT'_gt⟩)
      have hc2 : ContinuousOn (fun t : ℝ => loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)))
          (Set.Ici T_end) := fun t ht => by
        have ht_c : ContinuousAt (fun τ : ℝ => Complex.exp (-((τ - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)) t :=
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg).mul
            continuous_const).continuousAt
        exact (ContinuousAt.comp (g := loc) (f := fun τ : ℝ => Complex.exp (-((τ - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))
          (hball_u _ (htarget_in t ht)).2.2.2 ht_c).continuousWithinAt
      intro t ht
      by_cases hlt : t < T_end
      · have hnh : Set.Ico 0 (min T T_end) ∈ 𝓝[Set.Ico 0 T] t := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio T_end, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ => ⟨h2.1, lt_min h2.2 h1⟩⟩
        exact ((hc1.mono (fun τ (hτ : τ ∈ Set.Ico 0 (min T T_end)) => ⟨hτ.1, (lt_of_lt_of_le hτ.2 (min_le_right _ _)).le⟩)
          t ⟨ht.1, lt_min ht.2 hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_full, lt_of_lt_of_le hτ.2 (min_le_right _ _)]))
          (by simp [γ_full, hlt])
      · by_cases heq : t = T_end
        · subst t
          rw [Metric.continuousWithinAt_iff]
          intro δ hδ
          obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 T_end ⟨hT_end_pos.le, le_rfl⟩) δ hδ
          obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 T_end (Set.mem_Ici.mpr le_rfl)) δ hδ
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
          simp only [γ_full, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul]
          by_cases hτ_lt : τ < T_end
          · rw [if_pos hτ_lt, hloc_reach]
            exact hL ⟨hτ.1, hτ_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
          · rw [if_neg hτ_lt]
            simpa [sub_self] using hR (not_lt.mp hτ_lt) (lt_of_lt_of_le hdist (min_le_right _ _))
        · have hgt : T_end < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hnh : Set.Ico T_end T ∈ 𝓝[Set.Ico 0 T] t := by
            rw [mem_nhdsWithin]
            exact ⟨Set.Ioi T_end, isOpen_Ioi, hgt, fun τ ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
          exact ((hc2.mono (fun τ (hτ : τ ∈ Set.Ico T_end T) => hτ.1) t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_full, not_lt.mpr hτ.1]))
            (by simp [γ_full, hlt])
    · intro t ht
      dsimp [γ_full]
      split_ifs with hlt
      · exact hlift_s.2.2.2 t ⟨ht.1, lt_trans hlt hT'_gt⟩
      · have hge : T_end ≤ t := not_lt.mp hlt
        rcases hball_u _ (htarget_in t hge) with ⟨hright_t, hin_t, hdne_t, _⟩
        refine ⟨hin_t, ?_, hdne_t⟩
        have hF_Tend := (hlift_s.2.2.2 T_end ⟨hT_end_pos.le, hT'_gt⟩).2.1
        rw [hright_t, hF_Tend, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
  · -- `γ_full t → loc 0 = q` as `t → ∞`!
    have htend0 : Tendsto (fun t : ℝ => Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hreal : Tendsto (fun t : ℝ => Real.exp (-(t - T_end)) * ‖F_s (γ_s T_end)‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Real.exp (-t) * (Real.exp T_end * ‖F_s (γ_s T_end)‖)) atTop (𝓝 0) := by
          simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.exp T_end * ‖F_s (γ_s T_end)‖)
        refine h1.congr (fun t => ?_)
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      filter_upwards [hreal.eventually (Iio_mem_nhds hε)] with t ht
      rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact ht
    have hloc_tend : Tendsto (fun t : ℝ => loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))) atTop (𝓝 q) := by
      rw [← hloc0]; exact hloc_an.continuousAt.tendsto.comp htend0
    refine hloc_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T_end] with t ht
    simp [γ_full, not_lt.mpr ht]

/-- Right sector `Σ := {ρ_in < ‖s‖ < R₀, s.re > ‖s‖ * sin δ}` (Section 6.2, line 816). -/
def rightSector (ρ_in R₀ δ : ℝ) : Set ℂ :=
  {s : ℂ | ρ_in < ‖s‖ ∧ ‖s‖ < R₀ ∧ ‖s‖ * Real.sin δ < s.re}

lemma isOpen_rightSector (ρ_in R₀ δ : ℝ) : IsOpen (rightSector ρ_in R₀ δ) := by
  unfold rightSector
  have h1 : IsOpen {s : ℂ | ρ_in < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {s : ℂ | ‖s‖ < R₀} := isOpen_lt continuous_norm continuous_const
  have h3 : IsOpen {s : ℂ | ‖s‖ * Real.sin δ < s.re} :=
    isOpen_lt (continuous_norm.mul continuous_const) Complex.continuous_re
  simpa [Set.setOf_and] using h1.inter (h2.inter h3)

/-- Positive-phase basin `ℬ` (Section 6.2, line 817): points `s ∈ B(0, R₀)` with `g(s) = -log ‖F_s s‖ > 0`
    (equivalently `0 < ‖F_s s‖ < 1`) that either already lie in `Σ` or have an ascending `∇g`-trajectory
    reaching `Σ` inside `B(0, R₀)`. -/
def posPhaseBasin (F_s : ℂ → ℂ) (ρ_in R₀ δ : ℝ) : Set ℂ :=
  {s : ℂ | s ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧
    (s ∈ rightSector ρ_in R₀ δ ∨
      ∃ (T_end T : ℝ) (γ : ℝ → ℂ), 0 < T_end ∧ T_end < T ∧
        IsAscLift F_s R₀ s T γ ∧ γ T_end ∈ rightSector ρ_in R₀ δ)}

lemma posPhaseBasin_isOpen {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀)) :
    IsOpen (posPhaseBasin F_s ρ_in R₀ δ) := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  rcases hs₀ with ⟨hs₀_ball, hF₀_ne, hF₀_lt1, hreach⟩
  have hFc : ContinuousAt F_s s₀ := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs₀_ball)
  have hev_g : ∀ᶠ s in 𝓝 s₀, s ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s s ≠ 0 ∧ ‖F_s s‖ < 1 :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₀_ball)
      ((hFc.eventually_ne hF₀_ne).and (hFc.norm.eventually (Iio_mem_nhds hF₀_lt1)))
  rcases hreach with hs₀_Sig | ⟨T_end, T, γ, hT_end, hT, hγ, hγ_Sig⟩
  · have hev := hev_g.and ((isOpen_rightSector ρ_in R₀ δ).mem_nhds hs₀_Sig)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨η, hη, fun s hs => let ⟨⟨a, b, c⟩, d⟩ := hball s hs; ⟨a, b, c, Or.inl d⟩⟩
  · obtain ⟨η₁, hη₁, _, hopen⟩ := ascLift_open_reach hF_diff hF₀_ne hT_end hT hγ
      (isOpen_rightSector ρ_in R₀ δ) hγ_Sig
    obtain ⟨η₂, hη₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hev_g
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs => ?_⟩
    rcases hball₂ s (Metric.ball_subset_ball (min_le_right _ _) hs) with ⟨a, b, c⟩
    obtain ⟨T', hT', γ_s, hls, hSig⟩ := hopen s (Metric.ball_subset_ball (min_le_left _ _) hs)
    exact ⟨a, b, c, Or.inr ⟨T_end, T', γ_s, hT_end, hT', hls, hSig⟩⟩



/-! ### Part 3: Lemma 6.3 (`lem:blocking`) — Cartan Disc Exclusion, Descending Trajectory & Blocking Curve -/

/-- Auxiliary 1D angular-shadow bound: if `|sin(α - θ)| ≤ η` on a subset `S ⊆ Ioo a b` with
    `b - a ≤ 1 / 20` and `0 ≤ η ≤ 1 / 4`, then `volume S ≤ ENNReal.ofReal (4 * η)`. -/
lemma volume_angular_shadow_le {a b α η : ℝ} (hab : a < b) (hlen : b - a ≤ 1 / 20)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) :
    volume {θ ∈ Set.Ioo a b | |Real.sin (α - θ)| ≤ η} ≤ ENNReal.ofReal (4 * η) := by
  let S : Set ℝ := {θ ∈ Set.Ioo a b | |Real.sin (α - θ)| ≤ η}
  by_cases hne : S.Nonempty
  · -- Any two points `θ, θ₀ ∈ S` satisfy `|θ - θ₀| ≤ 4 * η`!
    have hdiam : ∀ θ ∈ S, ∀ θ₀ ∈ S, |θ - θ₀| ≤ 4 * η := by
      intro θ ⟨hθ_Ioo, hθ_sin⟩ θ₀ ⟨hθ₀_Ioo, hθ₀_sin⟩
      set u : ℝ := min θ θ₀
      set v : ℝ := max θ θ₀
      have huv : u ≤ v := min_le_max
      have hvu_le : v - u ≤ 1 / 20 := by
        have hu_gt : a < u := lt_min hθ_Ioo.1 hθ₀_Ioo.1
        have hv_lt : v < b := max_lt hθ_Ioo.2 hθ₀_Ioo.2
        linarith
      have hsin_half : ∀ τ ∈ Set.Icc u v, |Real.sin (α - τ)| ≤ 1 / 2 := by
        intro τ hτ
        have hlip : |Real.sin (α - τ) - Real.sin (α - θ₀)| ≤ |(α - τ) - (α - θ₀)| :=
          Real.abs_sin_sub_sin_le _ _
        have hdist : |(α - τ) - (α - θ₀)| ≤ 1 / 20 := by
          have heq : (α - τ) - (α - θ₀) = θ₀ - τ := by ring
          rw [heq, abs_le]
          have h1 : u ≤ θ₀ := min_le_right _ _
          have h2 : θ₀ ≤ v := le_max_right _ _
          constructor <;> linarith [hτ.1, hτ.2]
        have htri := abs_sub_abs_le_abs_sub (Real.sin (α - τ)) (Real.sin (α - θ₀))
        linarith
      have hcos_ge : ∀ τ ∈ Set.Icc u v, (1 / 2 : ℝ) ≤ |Real.cos (α - τ)| := by
        intro τ hτ
        have hsq : Real.cos (α - τ) ^ 2 = 1 - Real.sin (α - τ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (α - τ)]
        have hsin2 : Real.sin (α - τ) ^ 2 ≤ 1 / 4 := by
          have h1 := hsin_half τ hτ
          have h2 : Real.sin (α - τ) ^ 2 = |Real.sin (α - τ)| ^ 2 := (sq_abs _).symm
          rw [h2]; nlinarith [abs_nonneg (Real.sin (α - τ))]
        have hcos2 : (1 / 2 : ℝ) ^ 2 ≤ |Real.cos (α - τ)| ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg (Real.cos (α - τ))]
      have hconst_sign : (∀ τ ∈ Set.Icc u v, (1 / 2 : ℝ) ≤ Real.cos (α - τ)) ∨
          (∀ τ ∈ Set.Icc u v, Real.cos (α - τ) ≤ -(1 / 2 : ℝ)) := by
        have hu_mem : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
        rcases le_or_gt 0 (Real.cos (α - u)) with hpos | hneg
        · left
          intro τ hτ
          have hge := hcos_ge τ hτ
          rcases le_or_gt 0 (Real.cos (α - τ)) with hp | hn
          · rwa [abs_of_nonneg hp] at hge
          · exfalso
            have hu_pos : 0 < Real.cos (α - u) := by
              have h1 := hcos_ge u hu_mem; rw [abs_of_nonneg hpos] at h1; linarith
            have hivt := intermediate_value_Icc' (f := fun x : ℝ => Real.cos (α - x)) hτ.1
              (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
            obtain ⟨c, hc, hc0⟩ := hivt ⟨hn.le, hu_pos.le⟩
            have hc_ge := hcos_ge c ⟨hc.1, hc.2.trans hτ.2⟩
            dsimp only at hc0; rw [hc0, abs_zero] at hc_ge; linarith
        · right
          intro τ hτ
          have hge := hcos_ge τ hτ
          rcases le_or_gt 0 (Real.cos (α - τ)) with hp | hn
          · exfalso
            have hivt := intermediate_value_Icc (f := fun x : ℝ => Real.cos (α - x)) hτ.1
              (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
            obtain ⟨c, hc, hc0⟩ := hivt ⟨hneg.le, hp⟩
            have hc_ge := hcos_ge c ⟨hc.1, hc.2.trans hτ.2⟩
            dsimp only at hc0; rw [hc0, abs_zero] at hc_ge; linarith
          · rw [abs_of_neg hn] at hge; linarith
      have hftc : Real.sin (α - u) - Real.sin (α - v) = ∫ τ in u..v, Real.cos (α - τ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
          (f := fun τ : ℝ => -Real.sin (α - τ)) (f' := fun τ : ℝ => Real.cos (α - τ))
          ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).neg.continuousOn)
          (fun τ _ => by
            have h1 : HasDerivAt (fun x : ℝ => α - x) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub α
            have h2 := ((Real.hasDerivAt_sin (α - τ)).comp τ h1).neg
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring))
          ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v)
        linarith
      have hdiff_le : |Real.sin (α - u) - Real.sin (α - v)| ≤ 2 * η := by
        have hu_s : |Real.sin (α - u)| ≤ η := by
          dsimp [u]; rcases min_cases θ θ₀ with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩ <;> rw [hu_eq]
          · exact hθ_sin
          · exact hθ₀_sin
        have hv_s : |Real.sin (α - v)| ≤ η := by
          dsimp [v]; rcases max_cases θ θ₀ with ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩ <;> rw [hv_eq]
          · exact hθ_sin
          · exact hθ₀_sin
        have htri := abs_sub (Real.sin (α - u)) (Real.sin (α - v))
        linarith
      have hvu_bound : (1 / 2 : ℝ) * (v - u) ≤ |Real.sin (α - u) - Real.sin (α - v)| := by
        rw [hftc]
        rcases hconst_sign with hpos | hneg
        · have hint_ge : (1 / 2 : ℝ) * (v - u) ≤ ∫ τ in u..v, Real.cos (α - τ) := by
            have h1 := intervalIntegral.integral_mono_on huv (intervalIntegrable_const (μ := volume))
              ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v) hpos
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
          exact hint_ge.trans (le_abs_self _)
        · have hint_le : ∫ τ in u..v, Real.cos (α - τ) ≤ -(1 / 2 : ℝ) * (v - u) := by
            have h1 := intervalIntegral.integral_mono_on huv
              ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v)
              (intervalIntegrable_const (μ := volume)) hneg
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
          have h2 : (1 / 2 : ℝ) * (v - u) ≤ -(∫ τ in u..v, Real.cos (α - τ)) := by linarith
          exact h2.trans (neg_le_abs _)
      have hvu_eq : v - u = |θ - θ₀| := by
        dsimp [u, v]
        rcases le_total θ θ₀ with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    have hbdd : BddBelow S := ⟨a, fun θ hθ => hθ.1.1.le⟩
    have hsub : S ⊆ Set.Icc (sInf S) (sInf S + 4 * η) := by
      intro θ hθ
      refine ⟨csInf_le hbdd hθ, ?_⟩
      by_contra hgt; push_neg at hgt
      obtain ⟨θ₀, hθ₀S, hθ₀_lt⟩ := Real.lt_sInf_add_pos hne (show 0 < θ - (sInf S + 4 * η) by linarith)
      have h1 := hdiam θ hθ θ₀ hθ₀S
      rw [abs_le] at h1
      linarith
    calc volume S ≤ volume (Set.Icc (sInf S) (sInf S + 4 * η)) := measure_mono hsub
      _ = ENNReal.ofReal ((sInf S + 4 * η) - sInf S) := Real.volume_Icc
      _ = ENNReal.ofReal (4 * η) := by ring_nf
  · change volume S ≤ ENNReal.ofReal (4 * η)
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

set_option maxHeartbeats 1600000 in
/-- **Lemma 6.3(i) (`lem:blocking`, part (i)) — Cartan Disc Exclusion & Good Circle/Rays:**
    On `{‖s‖ ≤ 32 ρ}` (`ρ > 0`), given `ℒ(s) = log ‖F_poly(zMap s)‖ + Re s ≤ ε₁ ρ` and
    `ℒ(4 ρ) ≥ -C_b ε₁ ρ` with `ε₁` sufficiently small relative to `δ ∈ (0, 1/50]`, there exist
    a good radius `r ∈ (ρ, 8 ρ)` and good ray angles `δ_+, δ_- ∈ (δ, 2 δ)` such that:
    - `g(s) = -log ‖F_poly(zMap s)‖ < 0` on the ENTIRE left circular arc
      `{r * exp(θ * I) | θ ∈ [π/2 + δ, 3π/2 - δ]}`;
    - `g(s) < 0` on the ENTIRE upper ray `{t * exp((π/2 + δ_+) * I) | t ∈ (ρ, 8 ρ)}` and
      lower ray `{t * exp(-(π/2 + δ_-) * I) | t ∈ (ρ, 8 ρ)}`! -/
theorem lemma_6_3_i_cartan_good_circle_and_rays {ρ δ ε₁ C_b : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 50) (hε₁ : 0 < ε₁) (hCb : 0 < C_b)
    (hε_small : ((1 + 5 * (C_b + 1)) + 3 * (C_b + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ <
      Real.sin δ / 2)
    {zMap : ℂ → ℂ} (F_poly : ℂ[X]) (hF_ne : F_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (32 * ρ)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (32 * ρ)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ ε₁ * ρ)
    (hF_p_ne : F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0)
    (hL_p : -(C_b * ε₁ * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re) :
    ∃ (r δ_p δ_m : ℝ),
      r ∈ Set.Ioo ρ (8 * ρ) ∧ δ_p ∈ Set.Ioo δ (2 * δ) ∧ δ_m ∈ Set.Ioo δ (2 * δ) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2 + δ) (3 * Real.pi / 2 - δ),
        1 < ‖F_poly.eval (zMap ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖) ∧
      (∀ t ∈ Set.Ioo ρ (8 * ρ),
        1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I)))‖) ∧
      (∀ t ∈ Set.Ioo ρ (8 * ρ),
        1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)))‖) := by
  set R₁ : ℝ := 4 * ρ
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  have h8R₁ : 8 * R₁ = 32 * ρ := by dsimp [R₁]; ring
  have h4R₁ : 4 * R₁ = 16 * ρ := by dsimp [R₁]; ring
  set A : ℝ := (C_b + 1) * ε₁ * ρ
  have hA : 0 < A := by dsimp [A]; positivity
  let g : ℂ → ℂ := fun s => Complex.exp (s - ((ε₁ * ρ : ℝ) : ℂ))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)) :=
    (Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const _))).differentiableOn
  have hg_ne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hbound : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖F_poly.eval (zMap s) * g s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : F_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hpos : 0 < ‖F_poly.eval (zMap s)‖ * Real.exp (s.re - ε₁ * ρ) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      rw [h8R₁] at hs; linarith [hL_upper s hs h0]
  have hp_ge : Real.exp (-A) ≤ ‖F_poly.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hpos : 0 < ‖F_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (R₁ - ε₁ * ρ) :=
      mul_pos (norm_pos_iff.mpr hF_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hF_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    rw [Complex.ofReal_re] at hL_p
    dsimp [A, R₁]; linarith
  obtain ⟨m, a, h₀, ha_lt, hh₀_diff, hh₀_ne, hh₀_le1, hfac⟩ :=
    poly_comp_inj_blaschke_factor hR₁ F_poly hF_ne
      (by rwa [h8R₁]) (by rwa [h8R₁]) (by rwa [h8R₁]) hg_diff hg_ne hbound
  -- From `holomorphic_log_norm_L2_avg_bound` we get `m ≤ 3 * A`, AND directly `‖h₀ R₁‖ ≥ exp(-A)`!
  have hm_le : (m : ℝ) ≤ 3 * A :=
    (holomorphic_log_norm_L2_avg_bound hR₁ hA a ha_lt hbound hp_ge hh₀_diff hh₀_ne hh₀_le1 hfac).1
  have hp_in4 : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith
  -- Bound `-log ‖h₀ s‖ ≤ 5 * A` on `B(0, 8 ρ)` via `exists_holomorphic_neg_log_ball` + `harnack_re_holomorphic_ball`!
  obtain ⟨H₀, hH₀_diff, hH₀_prop⟩ := exists_holomorphic_neg_log_ball (by positivity : 0 < 4 * R₁) hh₀_diff hh₀_ne
  have hH₀_re_nn : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (H₀ s).re := fun s hs => by
    rw [(hH₀_prop s hs).2]
    have hpos : 0 < ‖h₀ s‖ := norm_pos_iff.mpr (hh₀_ne s hs)
    linarith [Real.log_nonpos hpos.le (hh₀_le1 s hs)]
  have hH₀_p_le : (H₀ (R₁ : ℂ)).re ≤ A := by
    -- `‖h₀ R₁‖ ≥ ‖F_poly(zMap R₁) * g R₁‖ ≥ exp(-A)` since every Blaschke factor has `‖φ_j‖ ≤ 1`!
    have hφ_le1 : ∀ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ))‖ ≤ 1 := by
      intro j
      have hden_ge : 48 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ)‖ := by
        have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * (R₁ : ℂ))
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star,
          Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1
        nlinarith [ha_lt j, norm_nonneg (a j)]
      rw [norm_div, div_le_one (lt_of_lt_of_le (by positivity) hden_ge)]
      have hnum : ‖((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j)‖ ≤ 40 * R₁ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htri : ‖(R₁ : ℂ) - a j‖ ≤ 5 * R₁ :=
          (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith [ha_lt j])
        nlinarith
      linarith [sq_nonneg R₁]
    have hprod_le1 : ‖∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ))‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hφ_le1 j)
    have hh₀_p_ge : Real.exp (-A) ≤ ‖h₀ (R₁ : ℂ)‖ := by
      have h1 := hfac (R₁ : ℂ) hp_in4
      have h2 := congrArg norm h1
      conv_rhs at h2 => rw [norm_mul]
      have h3 : ‖F_poly.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖ ≤ 1 * ‖h₀ (R₁ : ℂ)‖ := by
        rw [h2]; exact mul_le_mul_of_nonneg_right hprod_le1 (norm_nonneg _)
      linarith
    rw [(hH₀_prop (R₁ : ℂ) hp_in4).2]
    have hlog := Real.log_le_log (Real.exp_pos _) hh₀_p_ge
    rw [Real.log_exp] at hlog; linarith
  have hH₀_ball8 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * ρ), (H₀ s).re ≤ 5 * A := by
    intro s hs
    have hs_in4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
      rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
    have hs_lt : ‖s‖ < 8 * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    -- Apply `harnack_re_holomorphic_ball` to `H₀ + η` (`η > 0`) and let `η ↓ 0`!
    have hη_le : ∀ η > 0, (H₀ s).re + η ≤ 5 * (A + η) := by
      intro η hη
      have hh := harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁)
        (hH₀_diff.add (differentiableOn_const (η : ℂ)))
        (fun w hw => by simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn w hw])
        (by simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))])
      have h1 := (hh (R₁ : ℂ) hp_in4).1
      have h2 := (hh s hs_in4).2
      simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1 h2
      have hc1 : (4 * R₁ - R₁) / (4 * R₁ + R₁) = 3 / 5 := by field_simp [hR₁.ne']; ring
      have hc2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
        rw [div_le_iff₀ (by dsimp [R₁]; linarith)]; dsimp [R₁]; linarith
      rw [hc1] at h1
      have h0_nn : 0 ≤ (H₀ 0).re + η := by linarith [hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))]
      have h2' : (H₀ s).re + η ≤ 3 * ((H₀ 0).re + η) := h2.trans (mul_le_mul_of_nonneg_right hc2 h0_nn)
      linarith [h1, h2', hH₀_p_le]
    by_contra hgt; push_neg at hgt
    set η : ℝ := ((H₀ s).re - 5 * A) / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hle := hη_le η hη
    dsimp [η] at hle; linarith
  -- Apply `cartan_lemma_monic_poly` (with `H = δ ρ / 200`) to get `discs` of total radius `≤ δ ρ / 100`!
  have hdiscs : ∃ discs : List (ℂ × ℝ),
      (∀ d ∈ discs, 0 < d.2) ∧
      (discs.map Prod.snd).sum ≤ δ * ρ / 100 ∧
      ∀ s ∈ Metric.ball (0 : ℂ) (8 * ρ), (∀ d ∈ discs, d.2 < ‖s - d.1‖) →
        -(Real.sin δ * ρ / 2) < Real.log ‖F_poly.eval (zMap s)‖ + s.re ∧ F_poly.eval (zMap s) ≠ 0 := by
    by_cases hm0 : m = 0
    · refine ⟨[], by simp, by simp; positivity, fun s hs _ => ?_⟩
      have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
      have hfac_s := hfac s hs4
      have hprod1 : (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) = 1 := by
        subst hm0; simp
      rw [hprod1, one_mul] at hfac_s
      have hFs_ne : F_poly.eval (zMap s) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfac_s; exact hh₀_ne s hs4 hfac_s.symm
      refine ⟨?_, hFs_ne⟩
      have hnorm := congrArg (fun w => Real.log ‖w‖) hfac_s
      rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
        Real.log_mul (norm_ne_zero_iff.mpr hFs_ne) (Real.exp_pos _).ne', Real.log_exp] at hnorm
      have hh0_log : -Real.log ‖h₀ s‖ ≤ 5 * A := by rw [← (hH₀_prop s hs4).2]; exact hH₀_ball8 s hs
      have hlog_pos : 0 ≤ Real.log (7200 * Real.exp 1 / δ) := Real.log_nonneg (by
        rw [one_le_div hδ0]; linarith [Real.exp_one_gt_d9])
      have hlt_sin : (1 + 5 * (C_b + 1)) * ε₁ * ρ < Real.sin δ * ρ / 2 := by
        have h1 : (1 + 5 * (C_b + 1)) * ε₁ < Real.sin δ / 2 := by nlinarith
        nlinarith
      have hring : ε₁ * ρ + 5 * ((C_b + 1) * ε₁ * ρ) = (1 + 5 * (C_b + 1)) * ε₁ * ρ := by ring
      dsimp [A] at hh0_log; linarith [mul_pos hε₁ hρ]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      set H : ℝ := δ * ρ / 200
      have hH : 0 < H := by dsimp [H]; positivity
      obtain ⟨discs, hdiscs_pos, hdiscs_sum, hcartan⟩ := cartan_lemma_monic_poly hm1 a hH
      refine ⟨discs, hdiscs_pos, by rw [hdiscs_sum]; dsimp [H]; linarith, fun s hs hout => ?_⟩
      have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
      have hs8 : ‖s‖ < 8 * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      have hprod_dist : (H / Real.exp 1) ^ m ≤ ∏ j : Fin m, ‖s - a j‖ := hcartan s hout
      have hden_le : ∀ j : Fin m, ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ≤ 36 * (8 * R₁) * ρ := by
        intro j
        have h1 := norm_sub_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
        have ha16 : ‖a j‖ < 16 * ρ := by rw [← h4R₁]; exact ha_lt j
        have hmul : ‖a j‖ * ‖s‖ ≤ (16 * ρ) * (8 * ρ) :=
          mul_le_mul ha16.le hs8.le (norm_nonneg s) (by positivity)
        dsimp [R₁] at h1 ⊢; nlinarith
      have hφ_lb : (δ / (7200 * Real.exp 1)) ^ m ≤
          ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ := by
        have hfac_each : ∀ j : Fin m, ‖s - a j‖ / (36 * ρ) ≤
            ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ := by
          intro j
          have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := by
            have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
            have ha16 : ‖a j‖ < 16 * ρ := by rw [← h4R₁]; exact ha_lt j
            have hmul : ‖a j‖ * ‖s‖ ≤ (16 * ρ) * (8 * ρ) :=
              mul_le_mul ha16.le hs8.le (norm_nonneg s) (by positivity)
            dsimp [R₁] at h1 ⊢; nlinarith
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc ‖s - a j‖ / (36 * ρ)
              = (8 * R₁) * ‖s - a j‖ / (36 * (8 * R₁) * ρ) := by field_simp [hR₁.ne', hρ.ne']
            _ ≤ (8 * R₁) * ‖s - a j‖ / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ :=
                div_le_div_of_nonneg_left (by positivity) hden_pos (hden_le j)
        calc (δ / (7200 * Real.exp 1)) ^ m
            = (H / Real.exp 1) ^ m / (36 * ρ) ^ m := by
                rw [← div_pow]; congr 1; dsimp [H]; field_simp [hρ.ne', (Real.exp_pos 1).ne']; ring
          _ ≤ (∏ j : Fin m, ‖s - a j‖) / (36 * ρ) ^ m := div_le_div_of_nonneg_right hprod_dist (by positivity)
          _ = ∏ j : Fin m, (‖s - a j‖ / (36 * ρ)) := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ :=
                bar_finset_prod_le_prod_nonneg Finset.univ _ _ (fun j _ => by positivity) (fun j _ => hfac_each j)
      have hfac_s := hfac s hs4
      have hnorm_s := congrArg norm hfac_s
      rw [norm_mul, norm_mul, norm_prod] at hnorm_s
      have hprod_pos : 0 < ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ :=
        lt_of_lt_of_le (by positivity) hφ_lb
      have hh₀_pos : 0 < ‖h₀ s‖ := norm_pos_iff.mpr (hh₀_ne s hs4)
      have hFs_ne : F_poly.eval (zMap s) ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_mul] at hnorm_s; linarith [mul_pos hprod_pos hh₀_pos]
      refine ⟨?_, hFs_ne⟩
      have hlog_eq := congrArg Real.log hnorm_s
      rw [Real.log_mul (norm_ne_zero_iff.mpr hFs_ne) (norm_ne_zero_iff.mpr (hg_ne s (Metric.ball_subset_ball (by linarith) hs4))),
        Real.log_mul hprod_pos.ne' hh₀_pos.ne', Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.log_exp] at hlog_eq
      have hlog_φ : -(m : ℝ) * Real.log (7200 * Real.exp 1 / δ) ≤
          Real.log (∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖) := by
        have h1 := Real.log_le_log (by positivity) hφ_lb
        rw [Real.log_pow, Real.log_div hδ0.ne' (by positivity)] at h1
        rw [Real.log_div (by positivity) hδ0.ne']
        linarith
      have hlog_h₀ : -(5 * A) ≤ Real.log ‖h₀ s‖ := by
        have h1 := hH₀_ball8 s hs; rw [(hH₀_prop s hs4).2] at h1; linarith
      have hlog_const_nn : 0 ≤ Real.log (7200 * Real.exp 1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith [Real.exp_one_gt_d9])
      have hm_mul : (m : ℝ) * Real.log (7200 * Real.exp 1 / δ) ≤ (3 * A) * Real.log (7200 * Real.exp 1 / δ) :=
        mul_le_mul_of_nonneg_right hm_le hlog_const_nn
      have hfinal_lt : (ε₁ * ρ + 5 * A + 3 * A * Real.log (7200 * Real.exp 1 / δ)) < Real.sin δ * ρ / 2 := by
        have h1 := mul_lt_mul_of_pos_right hε_small hρ
        dsimp [A]; linarith
      rw [neg_mul] at hlog_φ; linarith [mul_pos hε₁ hρ]
  rcases hdiscs with ⟨discs, hdiscs_pos, hdiscs_sum, hdiscs_good⟩
  -- Pick `r ∈ Ioo ρ (8 ρ)` avoiding all radial shadows `[‖c‖ - r_d, ‖c‖ + r_d]`!
  let BadR : Set ℝ := ⋃ d ∈ discs, Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2)
  have hBadR_vol : volume BadR ≤ ENNReal.ofReal (2 * (discs.map Prod.snd).sum) := by
    clear hdiscs_sum hdiscs_good
    induction discs with
    | nil => simp [BadR]
    | cons d tl ih =>
      have h1 : (⋃ x ∈ d :: tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2)) =
          Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) ∪ ⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2) := by
        ext t; simp
      rw [show BadR = _ from rfl]; dsimp [BadR]; rw [h1]
      have hd_pos := hdiscs_pos d List.mem_cons_self
      have htl_pos : ∀ x ∈ tl, 0 < x.2 := fun x hx => hdiscs_pos x (List.mem_cons_of_mem _ hx)
      have htl_nn : 0 ≤ (tl.map Prod.snd).sum :=
        List.sum_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (htl_pos x hx).le)
      calc volume (Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) ∪ ⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2))
          ≤ volume (Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2)) + volume (⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2)) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * d.2) + ENNReal.ofReal (2 * (tl.map Prod.snd).sum) := by
            rw [Real.volume_Icc, show (‖d.1‖ + d.2) - (‖d.1‖ - d.2) = 2 * d.2 by ring]
            exact add_le_add le_rfl (ih htl_pos)
        _ = ENNReal.ofReal (2 * ((d :: tl).map Prod.snd).sum) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            simp only [List.map_cons, List.sum_cons]; ring_nf
  have hBadR_lt : volume BadR < volume (Set.Ioo ρ (8 * ρ)) := by
    rw [Real.volume_Ioo]
    exact lt_of_le_of_lt hBadR_vol (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by nlinarith))
  have hr_ne : (Set.Ioo ρ (8 * ρ) \ BadR).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    exact not_le_of_gt hBadR_lt (measure_mono hempty)
  obtain ⟨r, hr_Ioo, hr_good⟩ := hr_ne
  -- Helper: pick a good angle `θ ∈ Ioo a b` (`b - a = δ`) such that the ray `{t e^{iθ} | t ∈ (ρ, 8 ρ)}` misses all discs!
  have hpick_angle : ∀ a : ℝ, ∃ θ ∈ Set.Ioo a (a + δ),
      ∀ t ∈ Set.Ioo ρ (8 * ρ), ∀ d ∈ discs, d.2 < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ := by
    intro a
    let BadA : Set ℝ := ⋃ d ∈ discs,
      {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ), ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2}
    have hBadA_vol : volume BadA ≤ ENNReal.ofReal (8 * (discs.map Prod.snd).sum / ρ) := by
      have hterm : ∀ d ∈ discs,
          volume {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ≤ ENNReal.ofReal (8 * d.2 / ρ) := by
        intro d hd
        have hd_pos : 0 < d.2 := hdiscs_pos d hd
        have hd_le_sum : d.2 ≤ (discs.map Prod.snd).sum :=
          List.single_le_sum (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hdiscs_pos y hy).le)
            d.2 (List.mem_map.mpr ⟨d, hd, rfl⟩)
        have hd_small : d.2 ≤ δ * ρ / 100 := hd_le_sum.trans hdiscs_sum
        by_cases hc_small : ‖d.1‖ ≤ ρ / 2
        · -- Disjoint from `{t > ρ}`!
          have hempty : {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} = ∅ := by
            ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
            intro _ t ht hle
            have h1 := norm_sub_norm_le ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) d.1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ ht.1).le,
              Complex.norm_exp_ofReal_mul_I, mul_one] at h1
            nlinarith [ht.1]
          rw [hempty, measure_empty]; exact zero_le
        · push_neg at hc_small
          have hsub : {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ⊆
              {θ ∈ Set.Ioo a (a + δ) | |Real.sin (Complex.arg d.1 - θ)| ≤ 2 * d.2 / ρ} := by
            intro θ ⟨hθ_Ioo, t, _, hle⟩
            refine ⟨hθ_Ioo, ?_⟩
            -- Rotate by `exp(-θ * I)`: `‖t - d.1 * exp(-θ * I)‖ ≤ d.2`, so `|Im(d.1 * exp(-θ * I))| ≤ d.2`!
            have hrot : ‖(t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ d.2 := by
              have hfac : (t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I)) =
                  ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
                rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
              rw [hfac, norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hle
            have him_eq : ((t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I))).im =
                -‖d.1‖ * Real.sin (Complex.arg d.1 - θ) := by
              have hd_polar := Complex.norm_mul_exp_arg_mul_I d.1
              conv_lhs => rw [← hd_polar]
              rw [mul_assoc, ← Complex.exp_add,
                show ((Complex.arg d.1 : ℂ) * Complex.I + -((θ : ℂ) * Complex.I)) =
                  ((Complex.arg d.1 - θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]; ring
            have him_le : |‖d.1‖ * Real.sin (Complex.arg d.1 - θ)| ≤ d.2 := by
              have h1 := Complex.abs_im_le_norm ((t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I)))
              rw [him_eq, show -‖d.1‖ * Real.sin (Complex.arg d.1 - θ) = -(‖d.1‖ * Real.sin (Complex.arg d.1 - θ)) by ring,
                abs_neg] at h1
              exact h1.trans hrot
            rw [abs_mul, abs_of_pos (lt_trans (half_pos hρ) hc_small)] at him_le
            rw [le_div_iff₀ hρ]
            nlinarith [abs_nonneg (Real.sin (Complex.arg d.1 - θ))]
          refine (measure_mono hsub).trans ?_
          have hvol := volume_angular_shadow_le (a := a) (b := a + δ) (α := Complex.arg d.1) (η := 2 * d.2 / ρ)
            (by linarith) (by linarith) (by positivity) (by rw [div_le_iff₀ hρ]; nlinarith)
          simpa [show 4 * (2 * d.2 / ρ) = 8 * d.2 / ρ by ring] using hvol
      have hsum_union : ∀ l : List (ℂ × ℝ), (∀ x ∈ l, 0 < x.2) →
          (∀ x ∈ l, volume {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2} ≤ ENNReal.ofReal (8 * x.2 / ρ)) →
          volume (⋃ x ∈ l, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2}) ≤
            ENNReal.ofReal (8 * (l.map Prod.snd).sum / ρ) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons d tl ih =>
          intro hpos htm
          have h1 : (⋃ x ∈ d :: tl, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2}) =
              {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
                ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ∪
              ⋃ x ∈ tl, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
                ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2} := by ext θ; simp
          rw [h1]
          have hd_pos := hpos d List.mem_cons_self
          have htl_pos : ∀ x ∈ tl, 0 < x.2 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
          have htl_nn : 0 ≤ (tl.map Prod.snd).sum :=
            List.sum_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (htl_pos x hx).le)
          calc volume _ ≤ volume _ + volume _ := measure_union_le _ _
            _ ≤ ENNReal.ofReal (8 * d.2 / ρ) + ENNReal.ofReal (8 * (tl.map Prod.snd).sum / ρ) := add_le_add (htm d List.mem_cons_self) (ih htl_pos (fun x hx => htm x (List.mem_cons_of_mem _ hx)))
            _ = ENNReal.ofReal (8 * ((d :: tl).map Prod.snd).sum / ρ) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                simp only [List.map_cons, List.sum_cons]; ring_nf
      exact hsum_union discs hdiscs_pos hterm
    have hBadA_lt : volume BadA < volume (Set.Ioo a (a + δ)) := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact lt_of_le_of_lt hBadA_vol (ENNReal.ofReal_lt_ofReal_iff hδ0 |>.mpr (by
        rw [div_lt_iff₀ hρ]; nlinarith))
    have hne : (Set.Ioo a (a + δ) \ BadA).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
      exact not_le_of_gt hBadA_lt (measure_mono hempty)
    obtain ⟨θ, hθ_Ioo, hθ_good⟩ := hne
    refine ⟨θ, hθ_Ioo, fun t ht d hd => ?_⟩
    by_contra hle; push_neg at hle
    exact hθ_good (Set.mem_iUnion₂.mpr ⟨d, hd, hθ_Ioo, t, ht, hle⟩)
  obtain ⟨θ_p, hθp_Ioo, hθp_good⟩ := hpick_angle (Real.pi / 2 + δ)
  obtain ⟨θ_m, hθm_Ioo, hθm_good⟩ := hpick_angle (-(Real.pi / 2 + 2 * δ))
  set δ_p : ℝ := θ_p - Real.pi / 2
  set δ_m : ℝ := -(θ_m + Real.pi / 2)
  -- Helper: any `s = t * exp(θ * I)` with `t ∈ (ρ, 8 ρ)`, `cos θ ≤ -sin δ`, and outside `discs` has `1 < ‖F_poly(zMap s)‖`!
  have hgt1_of : ∀ (t θ : ℝ), t ∈ Set.Ioo ρ (8 * ρ) → Real.cos θ ≤ -Real.sin δ →
      (∀ d ∈ discs, d.2 < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖) →
      1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ := by
    intro t θ ht hcos hout
    set s : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hs_ball : s ∈ Metric.ball (0 : ℂ) (8 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ ht.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht.2
    obtain ⟨hL_gt, hFs_ne⟩ := hdiscs_good s hs_ball hout
    have hs_re : s.re = t * Real.cos θ := by
      dsimp [s]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hs_re_le : s.re ≤ -(Real.sin δ * ρ) := by rw [hs_re]; nlinarith [ht.1]
    have hlog_pos : 0 < Real.log ‖F_poly.eval (zMap s)‖ := by linarith [mul_pos hsin_pos hρ]
    exact (Real.log_pos_iff (norm_pos_iff.mpr hFs_ne).le).mp hlog_pos
  have hcos_left : ∀ θ ∈ Set.Icc (Real.pi / 2 + δ) (3 * Real.pi / 2 - δ), Real.cos θ ≤ -Real.sin δ := by
    intro θ hθ
    -- `cos θ = -sin(θ - π/2)` and `θ - π/2 ∈ [δ, π - δ]` → `sin(θ - π/2) ≥ sin δ`!
    have hrew : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [hrew, neg_le_neg_iff]
    by_cases hmid : θ - Real.pi / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hmid (by linarith [hθ.1])
    · push_neg at hmid
      have hsym : Real.sin (θ - Real.pi / 2) = Real.sin (Real.pi - (θ - Real.pi / 2)) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith) (by linarith [hθ.2])
  refine ⟨r, δ_p, δ_m, hr_Ioo, ⟨by dsimp [δ_p]; linarith [hθp_Ioo.1], by dsimp [δ_p]; linarith [hθp_Ioo.2]⟩,
    ⟨by dsimp [δ_m]; linarith [hθm_Ioo.2], by dsimp [δ_m]; linarith [hθm_Ioo.1]⟩, ?_, ?_, ?_⟩
  · intro θ hθ
    refine hgt1_of r θ hr_Ioo (hcos_left θ hθ) (fun d hd => ?_)
    have hnot : r ∉ Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) := fun h => hr_good (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)
    have hnorm_s : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ hr_Ioo.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) d.1
    have h2 := norm_sub_norm_le d.1 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_sub_rev] at h2
    rw [hnorm_s] at h1 h2
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt <;> linarith
  · intro t ht
    have hθ_eq : Real.pi / 2 + δ_p = θ_p := by dsimp [δ_p]; ring
    rw [hθ_eq]
    exact hgt1_of t θ_p ht (hcos_left θ_p ⟨hθp_Ioo.1.le, by linarith [hθp_Ioo.2, Real.pi_gt_three]⟩) (hθp_good t ht)
  · intro t ht
    have hθ_eq : -(Real.pi / 2 + δ_m) = θ_m := by dsimp [δ_m]; ring
    rw [hθ_eq]
    have hcos_m : Real.cos θ_m ≤ -Real.sin δ := by
      have hper : Real.cos θ_m = Real.cos (θ_m + 2 * Real.pi) := (Real.cos_add_two_pi θ_m).symm
      rw [hper]
      exact hcos_left (θ_m + 2 * Real.pi) ⟨by linarith [hθm_Ioo.1, Real.pi_gt_three], by linarith [hθm_Ioo.2]⟩
    exact hgt1_of t θ_m ht hcos_m (hθm_good t ht)

/-- Upper transition wedge `𝔸_+ = {ρ < ‖s‖ < 8 ρ, s.im > 0, -‖s‖ sin δ_p < s.re < ‖s‖ sin δ}`
    from Lemma 6.3(ii) (line 883). -/
def upperWedge (ρ δ δ_p : ℝ) : Set ℂ :=
  {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re ∧ s.re < ‖s‖ * Real.sin δ}

lemma isOpen_upperWedge (ρ δ δ_p : ℝ) : IsOpen (upperWedge ρ δ δ_p) := by
  unfold upperWedge
  have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
  have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
    isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
  have h5 : IsOpen {s : ℂ | s.re < ‖s‖ * Real.sin δ} :=
    isOpen_lt Complex.continuous_re (continuous_norm.mul continuous_const)
  simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Bounding rectangle area of `upperWedge ρ δ δ_p`: `volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ²`. -/
lemma volume_upperWedge_le {ρ δ δ_p : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδp_lo : δ < δ_p)
    (hδp_hi : δ_p < 2 * δ) :
    volume (upperWedge ρ δ δ_p) ≠ ⊤ ∧ volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ ^ 2 := by
  let R : Set ℂ := Set.Icc (-(16 * δ * ρ)) (8 * δ * ρ) ×ℂ Set.Icc 0 (8 * ρ)
  have hsub : upperWedge ρ δ δ_p ⊆ R := by
    intro s ⟨_, hs8, him0, hre_lo, hre_hi⟩
    refine ⟨⟨?_, ?_⟩, him0.le, (Complex.im_le_norm s).trans hs8.le⟩
    · have h1 : -(‖s‖ * Real.sin δ_p) ≥ -(8 * ρ * (2 * δ)) := by
        have habs : |Real.sin δ_p| ≤ 2 * δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos (lt_trans hδ0 hδp_lo)]; exact hδp_hi.le)
        have hmul : ‖s‖ * Real.sin δ_p ≤ 8 * ρ * (2 * δ) := by
          calc ‖s‖ * Real.sin δ_p ≤ ‖s‖ * |Real.sin δ_p| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
            _ ≤ (8 * ρ) * (2 * δ) := mul_le_mul hs8.le habs (abs_nonneg _) (by positivity)
        linarith
      linarith
    · have h1 : ‖s‖ * Real.sin δ ≤ (8 * ρ) * δ := by
        have habs : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
        calc ‖s‖ * Real.sin δ ≤ ‖s‖ * |Real.sin δ| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
          _ ≤ (8 * ρ) * δ := mul_le_mul hs8.le habs (abs_nonneg _) (by positivity)
      linarith
  have hvol_R : volume R = ENNReal.ofReal (192 * δ * ρ ^ 2) := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-(16 * δ * ρ)) (8 * δ * ρ) ×ˢ Set.Icc 0 (8 * ρ)) = R := rfl
    rw [← hpre, hmp.measure_preimage (by measurability), Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [mul_pos hδ0 hρ])]
    congr 1; ring
  have hR_ne_top : volume R ≠ ⊤ := by rw [hvol_R]; exact ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top hR_ne_top (measure_mono hsub), ?_⟩
  have h1 := MeasureTheory.measureReal_mono hsub hR_ne_top
  conv_rhs at h1 => rw [Measure.real, hvol_R, ENNReal.toReal_ofReal (by positivity)]
  exact h1

/-- Iterated integral over an open complex rectangle `Ioo a b ×ℂ Ioo c d` for a continuous function
    on the closed rectangle `Icc a b ×ℂ Icc c d`. -/
lemma bar_integral_Ioo_rect_eq_iterated {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {h : ℂ → ℝ} (hcont : ContinuousOn h (Set.Icc a b ×ℂ Set.Icc c d)) :
    ∫ z in (Set.Ioo a b ×ℂ Set.Ioo c d), h z =
      ∫ y in c..d, ∫ x in a..b, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) =
      Set.Ioo a b ×ℂ Set.Ioo c d := rfl
  have hint_cc : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume :=
    hcont.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
  have hint_oo : IntegrableOn h (Set.Ioo a b ×ℂ Set.Ioo c d) volume :=
    hint_cc.mono_set (fun z hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩)
  have h1 : ∫ z in (Set.Ioo a b ×ℂ Set.Ioo c d), h z =
      ∫ p in (Set.Ioo a b ×ˢ Set.Ioo c d), h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [← hpre]
    have hcomp := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Ioo a b ×ˢ Set.Ioo c d)
    rw [← hcomp]
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [hpre]; exact (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet) (fun z _ => ?_)
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [h1]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Ioo a b ×ˢ Set.Ioo c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Ioo a b ×ˢ Set.Ioo c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint_oo.congr_fun (fun z _ => ?_) (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hinner : ∀ x : ℝ, ∫ y in Set.Ioo c d, h ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := fun x => by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd.le]
  simp_rw [hinner]
  exact intervalIntegral_swap_continuous hab.le hcd.le (by
    refine hcont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩; exact ⟨by simpa using hx, by simpa using hy⟩)


end DualSmale.Proofs
end
end





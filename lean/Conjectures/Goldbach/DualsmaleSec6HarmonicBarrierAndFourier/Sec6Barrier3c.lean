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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier2
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier3a
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier3b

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

set_option maxHeartbeats 4000000 in
/-- **Lemma 6.3(ii) (`lem:blocking`, part (ii)) — Area-Length Existence of Descending Trajectory `ℓ_+`:**
    Given holomorphic `F_s` on `B(0, R₀)` (`8 ρ < R₀`, finitely many critical points in `B(0, R₀)`),
    `δ = 1 / 100`, `δ_p ∈ (δ, 2 δ)`, `0 < ε₁ ≤ δ / 100`, with:
    - `ℒ(s) = log ‖F_s s‖ + Re s ≤ ε₁ ρ` on `upperWedge ρ δ δ_p`,
    - along the starting segment `s₀(t) = t * exp((π/2 - δ) * I)` (`t ∈ [3 ρ, 5 ρ]`),
      `F_s(s₀ t) ≠ 0`, `‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100` on an open neighborhood of the
      ray `{t * exp((π/2 - δ) * I) | t ∈ [ρ, 8 ρ]}`, and `-log ‖F_s (s₀ t)‖ ≤ 5.1 * δ * ρ`:
    then there exists a descending trajectory `segP : SmoothSeg` staying inside `upperWedge ρ δ δ_p`
    (on its interior), starting at `t_p * exp((π/2 - δ) * I)` (`t_p ∈ (3 ρ, 5 ρ)`), ending at
    `r_p * exp((π/2 + δ_p) * I)` (`r_p ∈ (ρ, 8 ρ)`), such that `F_s (segP.γ τ) = exp(τ) * F_s segP.start`
    and `deriv F_s (segP.γ τ) ≠ 0` on `[segP.a, segP.b]`! -/
theorem lemma_6_3_ii_descending_trajectory_exists
    {F_s : ℂ → ℂ} {ρ R₀ δ δ_p ε₁ : ℝ}
    (hρ : 0 < ρ) (h8ρ : 8 * ρ < R₀) (hδ : δ = 1 / 100)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ) (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ δ / 100)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hL_upper : ∀ s ∈ upperWedge ρ δ δ_p, F_s s ≠ 0 → Real.log ‖F_s s‖ + s.re ≤ ε₁ * ρ)
    (hray_Fne : ∀ t ∈ Set.Icc ρ (8 * ρ), F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ≠ 0)
    (hray_w' : ∀ t ∈ Set.Icc ρ (8 * ρ),
      ‖(-deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
          F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) - 1‖ ≤ δ / 100)
    (hstart_g : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
      -Real.log ‖F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))‖ ≤ 51 / 10 * δ * ρ) :
    ∃ (t_p r_p : ℝ) (segP : SmoothSeg),
      t_p ∈ Set.Ioo (3 * ρ) (5 * ρ) ∧ r_p ∈ Set.Ioo ρ (8 * ρ) ∧
      segP.a = 0 ∧ 0 < segP.b ∧
      segP.start = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) ∧
      segP.stop = (r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I) ∧
      (∀ τ ∈ Set.Ioo segP.a segP.b, segP.γ τ ∈ upperWedge ρ δ δ_p) ∧
      (∀ τ ∈ Set.Icc segP.a segP.b, 0 < (segP.γ τ).im ∧ ρ < ‖segP.γ τ‖ ∧ ‖segP.γ τ‖ < 8 * ρ ∧
        F_s (segP.γ τ) = Complex.exp (τ : ℂ) * F_s segP.start ∧ deriv F_s (segP.γ τ) ≠ 0) := by
  by_contra hno_exit
  have hδ_pos : 0 < δ := by rw [hδ]; norm_num
  obtain ⟨D⟩ := lemma_6_3_ii_flow_setup hρ h8ρ hδ hδp_lo hδp_hi hε₁0 hε₁_le hF_diff hcrits_fin hL_upper hray_Fne hray_w' hstart_g hno_exit
  let y₁ : ℝ := D.y₁
  let y₂ : ℝ := D.y₂
  have hy_span : (9 / 5 : ℝ) * ρ ≤ y₂ - y₁ := D.hy_span
  let F_bad_set : Set ℝ := D.F_bad_set
  have hF_bad_fin : F_bad_set.Finite := D.hF_bad_fin
  let Y_good : Set ℝ := Set.Ioo y₁ y₂ \ F_bad_set
  have hYg : D.Y_good = Y_good := D.hY_good_eq
  let U_flow : Set ℂ := D.U_flow
  let Φ_flow : ℂ → ℂ := D.Φ_flow
  have hΦ_maps : MapsTo Φ_flow U_flow (upperWedge ρ δ δ_p) := D.hΦ_maps
  have hΦ_inj : InjOn Φ_flow U_flow := D.hΦ_inj
  have hrect_at : ∀ y (_ : y ∈ Y_good), ∃ η > 0, ∃ a b : ℝ,
      a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc (y - η) (y + η) ⊆ Y_good ∧
      Set.Icc a b ×ℂ Set.Icc (y - η) (y + η) ⊆ U_flow ∧
      DifferentiableOn ℂ Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y - 2 * η) (y + 2 * η)) ∧
      (∀ y' ∈ Set.Icc (y - η) (y + η),
        (18 / 10 : ℝ) * ρ ≤ ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖) := by
    have h0 := lemma_6_3_ii_rect_at hρ h8ρ hδ hδp_lo hδp_hi hF_diff hray_Fne hray_w' D
    rwa [hYg] at h0
  -- Step E: Finite sorted-endpoint rectangle partition of a compact subset `K_Y ⊆ Y_good` of measure `≥ 1.75 * ρ`!
  let F_bad : Finset ℝ := hF_bad_fin.toFinset
  set ε_pad : ℝ := ρ / (100 * ((F_bad.card : ℝ) + 2))
  have hε_pad : 0 < ε_pad := by dsimp [ε_pad]; positivity
  have hε_pad_small : (2 * ((F_bad.card : ℝ) + 1)) * ε_pad ≤ (5 / 100 : ℝ) * ρ := by
    dsimp [ε_pad]
    have hden : 0 < 100 * ((F_bad.card : ℝ) + 2) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [Nat.cast_nonneg (α := ℝ) F_bad.card]
  let BadPad : Set ℝ := ⋃ yb ∈ (F_bad : Set ℝ), Metric.ball yb ε_pad
  let K_Y : Set ℝ := Set.Icc (y₁ + ε_pad) (y₂ - ε_pad) \ BadPad
  have hKY_comp : IsCompact K_Y := isCompact_Icc.diff (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
  have hKY_sub : K_Y ⊆ Y_good := by
    intro y ⟨hy_Icc, hy_not⟩
    refine ⟨⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩, fun hbad => ?_⟩
    exact hy_not (Set.mem_iUnion₂.mpr ⟨y, hF_bad_fin.mem_toFinset.mpr hbad, Metric.mem_ball_self hε_pad⟩)
  have hKY_vol : (175 / 100 : ℝ) * ρ ≤ volume.real K_Y := by
    have hBad_vol : volume BadPad ≤ ENNReal.ofReal ((2 * (F_bad.card : ℝ)) * ε_pad) := by
      calc volume BadPad ≤ ∑ yb ∈ F_bad, volume (Metric.ball yb ε_pad) := measure_biUnion_finset_le _ _
        _ = ∑ _yb ∈ F_bad, ENNReal.ofReal (2 * ε_pad) := Finset.sum_congr rfl (fun _ _ => by rw [Real.volume_ball])
        _ = (F_bad.card : ENNReal) * ENNReal.ofReal (2 * ε_pad) := by simp
        _ = ENNReal.ofReal ((2 * (F_bad.card : ℝ)) * ε_pad) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    have hIcc_le : volume (Set.Icc (y₁ + ε_pad) (y₂ - ε_pad)) ≤ volume K_Y + volume BadPad :=
      (measure_mono (Set.subset_diff_union _ _)).trans (measure_union_le _ _)
    have hIcc_vol : volume (Set.Icc (y₁ + ε_pad) (y₂ - ε_pad)) = ENNReal.ofReal (y₂ - y₁ - 2 * ε_pad) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hKY_fin : volume K_Y ≠ ⊤ := ne_top_of_le_ne_top (by rw [hIcc_vol]; exact ENNReal.ofReal_ne_top) (measure_mono Set.diff_subset)
    have hBad_fin : volume BadPad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBad_vol
    have hsum_pad : (2 * (F_bad.card : ℝ)) * ε_pad + 2 * ε_pad ≤ (5 / 100 : ℝ) * ρ := by
      have hring : (2 * ((F_bad.card : ℝ) + 1)) * ε_pad = (2 * (F_bad.card : ℝ)) * ε_pad + 2 * ε_pad := by ring
      linarith [hε_pad_small]
    have hspan_nn : 0 ≤ y₂ - y₁ - 2 * ε_pad := by
      have hnn : 0 ≤ (2 * (F_bad.card : ℝ)) * ε_pad :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hε_pad.le
      linarith [hy_span, hsum_pad]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKY_fin, hBad_fin⟩) hIcc_le
    rw [ENNReal.toReal_add hKY_fin hBad_fin, hIcc_vol, ENNReal.toReal_ofReal hspan_nn] at h1
    have h2 : (volume BadPad).toReal ≤ (2 * (F_bad.card : ℝ)) * ε_pad := by
      have hnn : 0 ≤ (2 * (F_bad.card : ℝ)) * ε_pad :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hε_pad.le
      have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_vol
      rw [ENNReal.toReal_ofReal hnn] at hle'
      exact hle'
    rw [Measure.real]; linarith [hy_span, hsum_pad, h1, h2]
  -- Extract a finite subcover of compact `K_Y` by open intervals `(y - η y, y + η y)` from `hrect_at`!
  choose η_of hη_pos_of a_of b_of hab_of hba_of hIccY_of hrectU_of hdiffR_of hdispR_of using hrect_at
  obtain ⟨S_set, hS_set_sub, hS_set_fin, hS_cov⟩ := hKY_comp.elim_finite_subcover_image
    (b := K_Y)
    (c := fun (y : ℝ) => if hy : y ∈ Y_good then Set.Ioo (y - η_of y hy) (y + η_of y hy) else ∅)
    (fun y hy => by rw [dif_pos (hKY_sub hy)]; exact isOpen_Ioo)
    (fun y hy => Set.mem_iUnion₂.mpr ⟨y, hy, by
      rw [dif_pos (hKY_sub hy)]
      exact ⟨by linarith [hη_pos_of y (hKY_sub hy)], by linarith [hη_pos_of y (hKY_sub hy)]⟩⟩)
  let S_fin : Finset ℝ := hS_set_fin.toFinset
  have hS_sub : ∀ {y}, y ∈ S_fin → y ∈ K_Y := fun hy => hS_set_sub (hS_set_fin.mem_toFinset.mp hy)
  -- Build a finite sorted list `pts` of all endpoints `{y - η_of y, y + η_of y | y ∈ S_fin} ∪ {y₁ + ε_pad, y₂ - ε_pad}`:
  let endptsFin : Finset ℝ :=
    ({y₁ + ε_pad, y₂ - ε_pad} : Finset ℝ) ∪
      S_fin.attach.biUnion (fun y =>
        {y.1 - η_of y.1 (hKY_sub (hS_sub y.2)), y.1 + η_of y.1 (hKY_sub (hS_sub y.2))})
  have hex_sorted : ∀ s : Finset ℝ, ∃ l : List ℝ, l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x ∈ s := by
    intro s
    induction hn : s.card using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      by_cases hne : s.Nonempty
      · set m := s.min' hne
        have hm : m ∈ s := Finset.min'_mem s hne
        have hlt_card : (s.erase m).card < n := by
          have hpos : 0 < n := hn ▸ Finset.card_pos.mpr hne
          rw [Finset.card_erase_of_mem hm, hn]; omega
        obtain ⟨l', hl'_p, hl'_m⟩ := ih (s.erase m).card hlt_card (s.erase m) rfl
        refine ⟨m :: l', List.pairwise_cons.mpr ⟨fun x hx => ?_, hl'_p⟩, fun x => ?_⟩
        · have hx' := Finset.mem_erase.mp ((hl'_m x).mp hx)
          exact lt_of_le_of_ne (Finset.min'_le s x hx'.2) (Ne.symm hx'.1)
        · simp only [List.mem_cons, hl'_m, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun heq => heq ▸ hm) (fun h => h.2), fun hx => by
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr ⟨hxm, hx⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨[], List.Pairwise.nil, by simp⟩
  have hmem_get : ∀ {l : List ℝ} {x : ℝ}, x ∈ l → ∃ i : Fin l.length, l.get i = x := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · obtain ⟨⟨i, hi⟩, h⟩ := ih ht
        exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
  have hpairwise_get : ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ (i j : Fin l.length), i.1 < j.1 → l.get i < l.get j := by
    intro l hp
    induction l with
    | nil => intro i; exact Fin.elim0 i
    | cons a t ih =>
      rcases List.pairwise_cons.mp hp with ⟨ha, ht⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' => exact ha _ (List.get_mem t ⟨j', Nat.lt_of_succ_lt_succ hj⟩)
      | succ i' =>
        cases j with
        | zero => dsimp only at hij; omega
        | succ j' => exact ih ht ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)
  obtain ⟨pts, hpts_sorted, hpts_mem⟩ := hex_sorted endptsFin
  have hpts_lt : ∀ (i j : Fin pts.length), i.1 < j.1 → pts.get i < pts.get j := hpairwise_get hpts_sorted
  -- Every elementary interval `(pts[i], pts[i+1])` that intersects `K_Y` is COMPLETELY contained in
  -- `(y_c - η_of y_c, y_c + η_of y_c)` for some `y_c ∈ S_fin`!
  let idxs : Finset (Fin (pts.length - 1)) :=
    Finset.univ.filter (fun i =>
      ∃ y_c : ℝ, ∃ hy_c : y_c ∈ S_fin,
        Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆
          Set.Icc (y_c - η_of y_c (hKY_sub (hS_sub hy_c))) (y_c + η_of y_c (hKY_sub (hS_sub hy_c))))
  -- Show `K_Y \ (endptsFin : Set ℝ) ⊆ ⋃ i ∈ idxs, Ioo (pts[i]) (pts[i+1])`!
  have hKY_covered : K_Y \ (endptsFin : Set ℝ) ⊆
      ⋃ i ∈ idxs, Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) := by
    intro w ⟨hwK, hw_not_end⟩
    -- `w ∈ [y₁ + ε_pad, y₂ - ε_pad]` and `w ∉ endptsFin`: find the largest index `i` with `pts[i] < w`!
    have hlo_mem : y₁ + ε_pad ∈ pts := (hpts_mem _).mpr (Finset.mem_union_left _ (by simp))
    have hhi_mem : y₂ - ε_pad ∈ pts := (hpts_mem _).mpr (Finset.mem_union_left _ (by simp))
    have hlo_lt : y₁ + ε_pad < w := lt_of_le_of_ne hwK.1.1 (fun h => hw_not_end (h ▸ Finset.mem_union_left _ (by simp)))
    have hhi_gt : w < y₂ - ε_pad := lt_of_le_of_ne hwK.1.2 (fun h => hw_not_end (h.symm ▸ Finset.mem_union_left _ (by simp)))
    let below : Finset (Fin pts.length) := Finset.univ.filter (fun j => pts.get j < w)
    have hbelow_ne : below.Nonempty := by
      obtain ⟨j, hj⟩ := hmem_get hlo_mem
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hj]⟩⟩
    let jmax : Fin pts.length := below.max' hbelow_ne
    have hjmax_lt : pts.get jmax < w := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
    -- `jmax.1 + 1 < pts.length` because `y₂ - ε_pad ∈ pts` has `w < y₂ - ε_pad`!
    have hj_succ : jmax.1 + 1 < pts.length := by
      obtain ⟨k, hk⟩ := hmem_get hhi_mem
      have hjk : jmax.1 < k.1 := by
        by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : jmax = k := Fin.ext heq.symm; rw [this, hk] at hjmax_lt; linarith
        · have hlt_val := hpts_lt k jmax hlt
          rw [hk] at hlt_val; linarith
      omega
    have hnext_gt : w < pts.get ⟨jmax.1 + 1, hj_succ⟩ := by
      have hnot_below : ¬ pts.get ⟨jmax.1 + 1, hj_succ⟩ < w := fun hlt => by
        have hmem : (⟨jmax.1 + 1, hj_succ⟩ : Fin pts.length) ∈ below :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.le_max' below ⟨jmax.1 + 1, hj_succ⟩ hmem
        exact Nat.not_succ_le_self jmax.1 hle
      exact lt_of_le_of_ne (not_lt.mp hnot_below) (fun h => hw_not_end ((hpts_mem _).mp (h ▸ List.get_mem pts _)))
    -- Since `w ∈ K_Y`, `hS_cov` gives `y_c ∈ S_fin` with `y_c - η_c < w < y_c + η_c`!
    obtain ⟨y_c, hy_c_set, hw_in⟩ := Set.mem_iUnion₂.mp (hS_cov hwK)
    have hy_c : y_c ∈ S_fin := hS_set_fin.mem_toFinset.mpr hy_c_set
    rw [dif_pos (hKY_sub (hS_sub hy_c))] at hw_in
    -- Because `y_c - η_c` and `y_c + η_c` are BOTH in `pts` (no elements of `pts` lie strictly between `pts[jmax]` and `pts[jmax+1]`!),
    -- we MUST have `y_c - η_c ≤ pts[jmax]` and `pts[jmax + 1] ≤ y_c + η_c`!
    have hL_le : y_c - η_of y_c (hKY_sub (hS_sub hy_c)) ≤ pts.get jmax := by
      have hmem : y_c - η_of y_c (hKY_sub (hS_sub hy_c)) ∈ pts := (hpts_mem _).mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨y_c, hy_c⟩, Finset.mem_attach _ _, by simp⟩))
      obtain ⟨k, hk⟩ := hmem_get hmem
      have hk_in : k ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]; exact hw_in.1⟩
      have hkj : k ≤ jmax := Finset.le_max' below k hk_in
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · rw [hk]
      · rw [← hk]; exact (hpts_lt k jmax hlt).le
    have hR_ge : pts.get ⟨jmax.1 + 1, hj_succ⟩ ≤ y_c + η_of y_c (hKY_sub (hS_sub hy_c)) := by
      have hmem : y_c + η_of y_c (hKY_sub (hS_sub hy_c)) ∈ pts := (hpts_mem _).mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨y_c, hy_c⟩, Finset.mem_attach _ _, by simp⟩))
      obtain ⟨k, hk⟩ := hmem_get hmem
      have hjk : jmax.1 + 1 ≤ k.1 := by
        by_contra hlt; push_neg at hlt
        have hle_j : k ≤ jmax := Fin.le_def.mpr (by omega)
        rcases eq_or_lt_of_le hle_j with rfl | hlt'
        · rw [hk] at hjmax_lt; linarith [hw_in.2]
        · have h1 := hpts_lt k jmax hlt'
          rw [hk] at h1; linarith [hw_in.2]
      rcases eq_or_lt_of_le hjk with heq | hlt
      · have : (⟨jmax.1 + 1, hj_succ⟩ : Fin pts.length) = k := Fin.ext heq
        rw [this, hk]
      · rw [← hk]; exact (hpts_lt ⟨jmax.1 + 1, hj_succ⟩ k hlt).le
    refine Set.mem_iUnion₂.mpr ⟨⟨jmax.1, by omega⟩, ?_, hjmax_lt, hnext_gt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y_c, hy_c, fun u hu => ⟨le_trans hL_le hu.1, le_trans hu.2 hR_ge⟩⟩
  -- Total length of `idxs` is `≥ volume.real K_Y ≥ 1.75 * ρ`!
  have hsum_len : (175 / 100 : ℝ) * ρ ≤
      ∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) := by
    have hvol_le : volume K_Y ≤ ∑ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) := by
      have h1 : volume (K_Y \ (endptsFin : Set ℝ)) = volume K_Y :=
        MeasureTheory.measure_diff_null (endptsFin.finite_toSet.measure_zero volume)
      rw [← h1]
      exact (measure_mono hKY_covered).trans (measure_biUnion_finset_le _ _)
    have hsum_eq : (∑ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩))) =
        ENNReal.ofReal (∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩)) := by
      have hterm : ∀ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) =
          ENNReal.ofReal (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) := fun i _ => Real.volume_Ioo
      rw [Finset.sum_congr rfl hterm, ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact sub_nonneg.mpr (hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)).le
    rw [hsum_eq] at hvol_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
      (hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)).le))] at hto
    exact hKY_vol.trans hto
  -- For each `i ∈ idxs`, choose a witness `y_c i ∈ S_fin` and build its open rectangle `R_i ⊆ U_flow`!
  have hrect_i : ∀ i ∈ idxs, ∃ a b : ℝ, a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆ U_flow ∧
      DifferentiableOn ℂ Φ_flow (Set.Ioo a b ×ℂ Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) ∧
      ContinuousOn (fun w => ‖deriv Φ_flow w‖ ^ 2)
        (Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) ∧
      (∀ y' ∈ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩),
        ((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ) ≤
          ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨y_c, hy_c, hsub_Icc⟩
    have hyc_Y : y_c ∈ Y_good := hKY_sub (hS_sub hy_c)
    set a := a_of y_c hyc_Y
    set b := b_of y_c hyc_Y
    set η := η_of y_c hyc_Y
    have hη_p : 0 < η := hη_pos_of y_c hyc_Y
    have hopen_big : IsOpen (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hcc_sub_big : Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆
        Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η) := fun w ⟨hw1, hw2⟩ => by
      have h2 := hsub_Icc hw2
      exact ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hd_big : DifferentiableOn ℂ Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      hdiffR_of y_c hyc_Y
    have hderiv_cont : ContinuousOn (deriv Φ_flow) (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      ((hd_big.analyticOnNhd hopen_big).deriv).continuousOn
    refine ⟨a, b, hab_of y_c hyc_Y, hba_of y_c hyc_Y,
      (fun w ⟨hw1, hw2⟩ => hrectU_of y_c hyc_Y ⟨hw1, hsub_Icc hw2⟩),
      hd_big.mono (fun w ⟨hw1, hw2⟩ => hcc_sub_big ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨hw2.1.le, hw2.2.le⟩⟩),
      (hderiv_cont.mono hcc_sub_big).norm.pow 2, fun y' hy' => ?_⟩
    -- Apply `bar_cauchy_schwarz_curve_length` along `x ↦ Φ_flow (x + i y')` on `[a, b]`!
    have hline_in : ∀ x ∈ Set.Icc a b, (x : ℂ) + (y' : ℂ) * Complex.I ∈
        Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η) := fun x hx =>
      hcc_sub_big ⟨by simpa using hx, by simpa using hy'⟩
    have hcs := bar_cauchy_schwarz_curve_length (hab_of y_c hyc_Y).le
      (γ := fun x : ℝ => Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I))
      (γ' := fun x : ℝ => deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I))
      (hd_big.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hline_in)
      (fun x hx => by
        have hd_at := (hd_big.differentiableAt (hopen_big.mem_nhds (hline_in x ⟨hx.1.le, hx.2.le⟩))).hasDerivAt
        have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) + (y' : ℂ) * Complex.I) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y' : ℂ) * Complex.I)
        refine ((hd_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin).congr_deriv ?_
        simp)
      (hderiv_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hline_in)
    have hdisp := hdispR_of y_c hyc_Y y' (hsub_Icc hy')
    have hsq_disp : ((18 / 10 : ℝ) * ρ) ^ 2 ≤
        ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdisp 2
    have hba_pos : 0 < b - a := sub_pos.mpr (hab_of y_c hyc_Y)
    have hint_nn : 0 ≤ ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (hab_of y_c hyc_Y).le (fun x _ => sq_nonneg _)
    rw [div_le_iff₀ (by positivity : 0 < 23 * δ * ρ)]
    calc ((18 / 10 : ℝ) * ρ) ^ 2
        ≤ (b - a) * ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 := hsq_disp.trans hcs
      _ ≤ (23 * δ * ρ) * ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hba_of y_c hyc_Y) hint_nn
      _ = (∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) * (23 * δ * ρ) := mul_comm _ _
  -- Sum over all `i ∈ idxs`: pairwise-disjoint open rectangles `R_i ⊆ U_flow`, mapped injectively by holomorphic `Φ_flow` into `upperWedge`!
  choose a_i b_i hab_i hba_i hRsub_i hRdiff_i hRcont_i hRcs_i using hrect_i
  let R_set : ∀ i ∈ idxs, Set ℂ := fun i hi =>
    Set.Ioo (a_i i hi) (b_i i hi) ×ℂ Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)
  have hR_open : ∀ i (hi : i ∈ idxs), IsOpen (R_set i hi) := fun _ _ => isOpen_Ioo.reProdIm isOpen_Ioo
  have hR_disj : ∀ i (hi : i ∈ idxs) j (hj : j ∈ idxs), i ≠ j → Disjoint (R_set i hi) (R_set j hj) := by
    intro i hi j hj hne
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : pts.get ⟨i.1 + 1, by omega⟩ ≤ pts.get ⟨j.1, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · exact le_of_eq (congrArg pts.get (Fin.ext heq))
        · exact (hpts_lt ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ hlt').le
      linarith [hwi.2.2, hwj.2.1]
    · have hle : pts.get ⟨j.1 + 1, by omega⟩ ≤ pts.get ⟨i.1, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · exact le_of_eq (congrArg pts.get (Fin.ext heq))
        · exact (hpts_lt ⟨j.1 + 1, by omega⟩ ⟨i.1, by omega⟩ hlt').le
      linarith [hwj.2.2, hwi.2.1]
  have harea_each : ∀ i (hi : i ∈ idxs),
      (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤
        volume.real (Φ_flow '' R_set i hi) := by
    intro i hi
    have hpt_lt : pts.get ⟨i.1, by omega⟩ < pts.get ⟨i.1 + 1, by omega⟩ :=
      hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)
    have hRsub_U : R_set i hi ⊆ U_flow := fun w hw => hRsub_i i hi ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    have hchg := bar_integral_image_holomorphic (hR_open i hi)
      (hRdiff_i i hi) (hΦ_inj.mono hRsub_U) (fun _ => (1 : ℝ))
    simp only [mul_one, MeasureTheory.setIntegral_const, smul_eq_mul] at hchg
    rw [hchg, bar_integral_Ioo_rect_eq_iterated (hab_i i hi) hpt_lt (hRcont_i i hi)]
    have hint_y : IntervalIntegrable (fun y' => ∫ x in a_i i hi..b_i i hi, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
        volume (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) := by
      -- Continuous on compact `Icc` by parametric continuity of integral of continuous function on compact rectangle!
      have hc : ContinuousOn (fun (y' : ℝ) => ∫ x in a_i i hi..b_i i hi, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
          (Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) := by
        -- Uniform continuity of `hRcont_i i hi` on compact `Icc a b ×ℂ Icc c d`!
        have hcomp : IsCompact (Set.Icc (a_i i hi) (b_i i hi) ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) :=
          isCompact_Icc.reProdIm isCompact_Icc
        have huc := hcomp.uniformContinuousOn_of_continuous (hRcont_i i hi)
        rw [Metric.uniformContinuousOn_iff] at huc
        intro y₀ hy₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hba_pos : 0 < b_i i hi - a_i i hi := sub_pos.mpr (hab_i i hi)
        obtain ⟨δ_u, hδ_u, hδ_spec⟩ := huc (ε / (b_i i hi - a_i i hi + 1)) (by positivity)
        refine ⟨δ_u, hδ_u, fun y' hy' hdist => ?_⟩
        rw [Real.dist_eq]
        have hc1 : ContinuousOn (fun x : ℝ => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
            (Set.Icc (a_i i hi) (b_i i hi)) :=
          (hRcont_i i hi).comp (Complex.continuous_ofReal.add (continuous_const (y := (y' : ℂ) * Complex.I))).continuousOn
            (fun x hx => ⟨by simpa using hx, by simpa using hy'⟩)
        have hi1 : IntervalIntegrable (fun x => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) volume (a_i i hi) (b_i i hi) :=
          (hc1.mono (by rw [Set.uIcc_of_le (hab_i i hi).le])).intervalIntegrable
        have hc2 : ContinuousOn (fun x : ℝ => ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2)
            (Set.Icc (a_i i hi) (b_i i hi)) :=
          (hRcont_i i hi).comp (Complex.continuous_ofReal.add (continuous_const (y := (y₀ : ℂ) * Complex.I))).continuousOn
            (fun x hx => ⟨by simpa using hx, by simpa using hy₀⟩)
        have hi2 : IntervalIntegrable (fun x => ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2) volume (a_i i hi) (b_i i hi) :=
          (hc2.mono (by rw [Set.uIcc_of_le (hab_i i hi).le])).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_i i hi) (b := b_i i hi)
          (f := fun x => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 - ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2)
          (C := ε / (b_i i hi - a_i i hi + 1)) (fun x hx => by
            rw [Set.uIoc_of_le (hab_i i hi).le] at hx
            have h1 := hδ_spec ((x : ℂ) + (y' : ℂ) * Complex.I) ⟨by simp [hx.1.le, hx.2], by simpa using hy'⟩
              ((x : ℂ) + (y₀ : ℂ) * Complex.I) ⟨by simp [hx.1.le, hx.2], by simpa using hy₀⟩ (by
                rw [dist_eq_norm, show ((x : ℂ) + (y' : ℂ) * Complex.I) - ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
                  ((y' - y₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using hdist)
            simpa [Real.dist_eq] using h1.le)
        rw [Real.norm_eq_abs, abs_of_nonneg hba_pos.le] at hbd
        calc |∫ x in a_i i hi..b_i i hi, _| ≤ ε / (b_i i hi - a_i i hi + 1) * (b_i i hi - a_i i hi) := hbd
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      exact (hc.mono (by rw [Set.uIcc_of_le hpt_lt.le])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hpt_lt.le (intervalIntegrable_const (μ := volume)) hint_y (hRcs_i i hi)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  -- Sum `volume.real (Φ_flow '' R_set i hi) ≤ volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ²`!
  have hvol_W := volume_upperWedge_le hρ hδ_pos hδp_lo hδp_hi
  have hsum_img_le : (∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2)) ≤ volume.real (upperWedge ρ δ δ_p) := by
    have hdisj_img : Set.Pairwise (idxs.attach : Set {x // x ∈ idxs}) (fun i j => Disjoint (Φ_flow '' R_set i.1 i.2) (Φ_flow '' R_set j.1 j.2)) := by
      intro i _ j _ hne
      rw [Set.disjoint_left]
      rintro s ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
      have hw₁U : w₁ ∈ U_flow := hRsub_i i.1 i.2 ⟨⟨hw₁.1.1.le, hw₁.1.2.le⟩, ⟨hw₁.2.1.le, hw₁.2.2.le⟩⟩
      have hw₂U : w₂ ∈ U_flow := hRsub_i j.1 j.2 ⟨⟨hw₂.1.1.le, hw₂.1.2.le⟩, ⟨hw₂.2.1.le, hw₂.2.2.le⟩⟩
      have hweq : w₁ = w₂ := hΦ_inj hw₁U hw₂U heq.symm
      exact Set.disjoint_left.mp (hR_disj i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hne)) hw₁ (hweq ▸ hw₂)
    have hmeas_img : ∀ i ∈ idxs.attach, MeasurableSet (Φ_flow '' R_set i.1 i.2) := fun i _ =>
      (hR_open i.1 i.2).measurableSet.image_of_continuousOn_injOn
        ((hRdiff_i i.1 i.2).continuousOn)
        (hΦ_inj.mono (fun w hw => hRsub_i i.1 i.2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩))
    have hsub_W : (⋃ i ∈ idxs.attach, Φ_flow '' R_set i.1 i.2) ⊆ upperWedge ρ δ δ_p := by
      intro s hs
      rcases Set.mem_iUnion₂.mp hs with ⟨i, _, w, hw, rfl⟩
      exact hΦ_maps (hRsub_i i.1 i.2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩)
    have heq_vol : volume (⋃ i ∈ idxs.attach, Φ_flow '' R_set i.1 i.2) =
        ∑ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2) :=
      MeasureTheory.measure_biUnion_finset hdisj_img (fun i hi => hmeas_img i hi)
    have hle_W : (∑ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2)) ≤ volume (upperWedge ρ δ δ_p) := by
      rw [← heq_vol]; exact measure_mono hsub_W
    have hfin_each : ∀ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2) ≠ ⊤ := fun i hi =>
      ne_top_of_le_ne_top hvol_W.1 ((Finset.single_le_sum (fun _ _ => zero_le) hi).trans hle_W)
    have hto := ENNReal.toReal_mono hvol_W.1 hle_W
    rw [ENNReal.toReal_sum hfin_each] at hto
    exact hto
  have hlower : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤
      ∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2) := by
    calc (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ))
        ≤ (∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩)) *
            (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) :=
          mul_le_mul_of_nonneg_right hsum_len (by positivity)
      _ = ∑ i ∈ idxs.attach, (pts.get ⟨i.1.1 + 1, by omega⟩ - pts.get ⟨i.1.1, by omega⟩) *
            (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) := by
          rw [Finset.sum_mul]
          exact (Finset.sum_attach idxs (fun i =>
            (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)))).symm
      _ ≤ ∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2) :=
          Finset.sum_le_sum (fun i _ => harea_each i.1 i.2)
  -- Final numerical contradiction: `1.75 * 3.24 / (23 * 0.01) * ρ² > 24 * ρ² > 1.92 * ρ² = 192 * δ * ρ²`!
  have hcontra : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤ 192 * δ * ρ ^ 2 :=
    hlower.trans (hsum_img_le.trans hvol_W.2)
  have hsimp : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) =
      (175 / 100 * (18 / 10) ^ 2 / (23 * δ)) * ρ ^ 2 := by
    field_simp [hρ.ne', hδ_pos.ne']
  rw [hsimp, hδ] at hcontra
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  nlinarith


end DualSmale.Proofs
end
end





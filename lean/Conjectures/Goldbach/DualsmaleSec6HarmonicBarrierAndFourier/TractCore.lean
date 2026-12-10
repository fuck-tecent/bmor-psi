import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.TangentCont
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source files: lean/DualSmale/Proofs/Theorem1_2Part1.lean and Theorem1_2Cores.lean
-/

noncomputable section
namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

lemma cayley_poisson_re_eq {e ξ : ℂ} (he : ‖e‖ = 1) (hne : e - ξ ≠ 0) :
    ((e + ξ) / (e - ξ)).re = (1 - ‖ξ‖ ^ 2) / ‖e - ξ‖ ^ 2 := by
  have h1 : (e + ξ) / (e - ξ) = ((e + ξ) * star (e - ξ)) / ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hmc : (e - ξ) * star (e - ξ) = ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnsq_ne : ((‖e - ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    field_simp [hne, hnsq_ne]
    linear_combination -(e + ξ) * hmc
  rw [h1, Complex.div_ofReal_re]
  congr 1
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, one_pow, Complex.normSq_apply] at this; linarith
  have hξ2 : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  linarith

set_option maxHeartbeats 1600000 in
theorem exists_tangentDisc_unit_uniformization
    {d : ℕ} (hd : 2 ≤ d) {Q : ℂ[X]} (hQ : IsNormalized d Q)
    {v p₀ : ℂ} (hv : 0 < ‖v‖) (hp₀ : Q.eval p₀ ∈ tangentDisc v 1)
    {loc : ℂ → ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀))
    (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, Q.eval (loc w) = w)
    (hloc_in : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 → loc ((t : ℂ) * v) ∈ connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) p₀) :
    let U := connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) p₀
    HasNoHoles U ∧
    ∃ ξ : ℂ → ℂ,
      DifferentiableOn ℂ ξ U ∧
      BijOn ξ U rightHalfPlane ∧
      Tendsto (fun w => (v / Q.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[U] 0) (𝓝 1) ∧
      ∀ z ∈ U, 2 * (ξ z).re / (d : ℝ) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 := by
  intro U
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv
  have hΔ_eq : tangentDisc v 1 = Metric.ball v ‖v‖ := by
    ext w; simp [tangentDisc, mem_ball, dist_eq_norm]
  have hU_noHoles : HasNoHoles U := by
    have hset : (Q.eval ⁻¹' tangentDisc v 1) = {z : ℂ | ‖Q.eval z - v‖ < ‖v‖} := by
      ext z; simp [tangentDisc]
    dsimp [U]; rw [hset]
    exact hasNoHoles_polySublevel_component Q v ‖v‖ (by rw [hQ.1]; omega) (by simpa [tangentDisc] using hp₀)
  have hU_open : IsOpen U := hU_noHoles.1
  have hU_ne_univ : U ≠ Set.univ := fun h => by
    have h0U : (0 : ℂ) ∈ U := h.symm ▸ Set.mem_univ 0
    have h0Δ : Q.eval 0 ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ h0U
    simp [tangentDisc, hQ.2.1] at h0Δ
  -- Shrink `δ₁ ≤ min δ₀ ‖v‖` so `loc '' (ball 0 δ₁ ∩ tangentDisc v 1) ⊆ U`!
  set δ₁ : ℝ := min (δ₀ / 2) (‖v‖ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos hv)
  have hloc_inter_U : ∀ w ∈ Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1, loc w ∈ U := by
    have hconv : IsPreconnected (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) := by
      rw [hΔ_eq]; exact ((convex_ball (0 : ℂ) δ₁).inter (convex_ball v ‖v‖)).isPreconnected
    have himg_conn : IsPreconnected (loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1)) :=
      hconv.image loc (hloc_diff.continuousOn.mono (Set.inter_subset_left.trans (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]))))
    set t₀ : ℝ := δ₁ / (2 * ‖v‖)
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    have ht₀_lt2 : t₀ < 2 := by dsimp [t₀, δ₁]; rw [div_lt_iff₀ (by positivity)]; linarith [min_le_right (δ₀ / 2) (‖v‖ / 2)]
    have ht₀_mem : (t₀ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1 := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        dsimp [t₀]; field_simp [hv.ne']; linarith
      · rw [hΔ_eq, mem_ball, dist_eq_norm]
        have heq : (t₀ : ℂ) * v - v = -(((1 - t₀ : ℝ) : ℂ) * v) := by push_cast; ring
        have ht₀_lt1 : t₀ < 1 := by dsimp [t₀, δ₁]; rw [div_lt_iff₀ (by positivity)]; linarith [min_le_right (δ₀ / 2) (‖v‖ / 2)]
        rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
    have ht₀_U : loc ((t₀ : ℂ) * v) ∈ U := hloc_in t₀ ht₀_pos
      (by dsimp [t₀]; field_simp [hv.ne']; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) ht₀_lt2
    have hsub_pre : loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) ⊆ Q.eval ⁻¹' tangentDisc v 1 := by
      rintro z ⟨w, hw, rfl⟩
      change Q.eval (loc w) ∈ tangentDisc v 1
      rw [hloc_inv w (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) hw.1)]
      exact hw.2
    have hsub_U : loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) ⊆ U := by
      have heq_cc : U = connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) (loc ((t₀ : ℂ) * v)) :=
        connectedComponentIn_eq ht₀_U
      rw [heq_cc]
      exact himg_conn.subset_connectedComponentIn ⟨(t₀ : ℂ) * v, ht₀_mem, rfl⟩ hsub_pre
    exact fun w hw => hsub_U ⟨w, hw, rfl⟩
  -- Riemann map `φ : U ≃ 𝔻` (`ψ : 𝔻 ≃ U`, `φ p₀ = 0`)!
  have hp₀_U : p₀ ∈ U := mem_connectedComponentIn hp₀
  obtain ⟨φ, ψ, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, hφ0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hU_noHoles) hU_ne_univ hp₀_U
  -- Map right half-disc `closedBall 0 η₀ ∩ {Re u > 0}` into `ball 0 δ₁ ∩ tangentDisc v 1` via
  -- `wMap u := 2 v u / (1 + u)` (wait: `w = 2 v u / (1 + u)` ↔ `v / w - 1/2 = 1 / (2 u)`!).
  let wMap : ℂ → ℂ := fun u => 2 * v * u / (1 + u)
  set η₀ : ℝ := min (1 / 4) (δ₁ / (8 * ‖v‖))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hwMap_den : ∀ u : ℂ, ‖u‖ ≤ η₀ → 1 + u ≠ 0 := fun u hu h0 => by
    have h1 : ‖u‖ = 1 := by have : u = -1 := eq_neg_of_add_eq_zero_right h0; simp [this]
    have h2 : η₀ ≤ 1 / 4 := min_le_left _ _
    linarith
  have hwMap_ball : ∀ u : ℂ, ‖u‖ ≤ η₀ → wMap u ∈ Metric.ball (0 : ℂ) δ₁ := fun u hu => by
    rw [mem_ball_zero_iff]; dsimp [wMap]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden_ge : 1 / 2 ≤ ‖1 + u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-u); rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith [min_le_left (1 / 4 : ℝ) (δ₁ / (8 * ‖v‖))]
    have hnum_le : 2 * ‖v‖ * ‖u‖ ≤ δ₁ / 4 := by
      have h1 : ‖u‖ ≤ δ₁ / (8 * ‖v‖) := hu.trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * ‖v‖)).mp h1
      linarith
    rw [div_lt_iff₀ (by linarith)]
    have hden_mul : δ₁ / 2 ≤ δ₁ * ‖1 + u‖ := by nlinarith
    linarith
  have hwMap_in_Δ : ∀ u : ℂ, ‖u‖ ≤ η₀ → 0 < u.re → wMap u ∈ tangentDisc v 1 := fun u hu hre => by
    rw [hΔ_eq, mem_ball, dist_eq_norm]
    have hden := hwMap_den u hu
    have hden' : u + 1 ≠ 0 := by rwa [add_comm]
    have hsub : wMap u - v = v * ((u - 1) / (u + 1)) := by dsimp [wMap]; field_simp [hden, hden']; ring
    rw [hsub, norm_mul, norm_div]
    have hlt : ‖u - 1‖ < ‖u + 1‖ := by
      have hsq : ‖u + 1‖ ^ 2 - ‖u - 1‖ ^ 2 = 4 * u.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (u + 1), norm_nonneg (u - 1)]
    have hdiv_lt : ‖u - 1‖ / ‖u + 1‖ < 1 := (div_lt_one (by rw [add_comm]; exact norm_pos_iff.mpr hden)).mpr hlt
    nlinarith
  have hwMap_not_Δ_im : ∀ y : ℝ, |y| ≤ η₀ → wMap ((y : ℂ) * Complex.I) ∉ tangentDisc v 1 := fun y hy hmem => by
    rw [hΔ_eq, mem_ball, dist_eq_norm] at hmem
    have hnorm_y : ‖(y : ℂ) * Complex.I‖ ≤ η₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    have hden := hwMap_den _ hnorm_y
    have hden' : (y : ℂ) * Complex.I + 1 ≠ 0 := by rwa [add_comm]
    have hsub : wMap ((y : ℂ) * Complex.I) - v = v * (((y : ℂ) * Complex.I - 1) / ((y : ℂ) * Complex.I + 1)) := by
      dsimp [wMap]; field_simp [hden, hden']; ring
    rw [hsub, norm_mul, norm_div] at hmem
    have heq_norm : ‖(y : ℂ) * Complex.I - 1‖ = ‖(y : ℂ) * Complex.I + 1‖ := by
      have hsq : ‖(y : ℂ) * Complex.I + 1‖ ^ 2 - ‖(y : ℂ) * Complex.I - 1‖ ^ 2 = 0 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]; ring
      nlinarith [norm_nonneg ((y : ℂ) * Complex.I + 1), norm_nonneg ((y : ℂ) * Complex.I - 1)]
    rw [heq_norm, div_self (by rw [add_comm]; exact norm_ne_zero_iff.mpr hden), mul_one] at hmem
    exact lt_irrefl ‖v‖ hmem
  -- Pull back `φ` to `g(u) := φ(loc(wMap u))` on `closedBall 0 η₀ ∩ {Re u > 0}`: `‖g u‖ → 1` along `iℝ`!
  let g : ℂ → ℂ := fun u => φ (loc (wMap u))
  have hg_lt1 : ∀ u : ℂ, ‖u‖ ≤ η₀ → 0 < u.re → ‖g u‖ < 1 := fun u hu hre =>
    mem_ball_zero_iff.mp (hφ_bij.mapsTo (hloc_inter_U _ ⟨hwMap_ball u hu, hwMap_in_Δ u hu hre⟩))
  have hg_bdry : ∀ y : ℝ, |y| ≤ η₀ →
      Tendsto (fun u => ‖g u‖) (𝓝[Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re}] ((y : ℂ) * Complex.I)) (𝓝 1) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
    have hex : ∀ n : ℕ, ∃ u ∈ Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re},
        dist u ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧ ε ≤ |‖g u‖ - 1| := by
      intro n
      have hfreq := Filter.frequently_iff.mp hnot
        (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      rcases hfreq with ⟨u, ⟨hu_dom, hu_ball⟩, hu_bad⟩
      push_neg at hu_bad
      exact ⟨u, hu_dom, by simpa [mem_ball] using hu_ball, by simpa [Real.dist_eq] using hu_bad⟩
    choose u hu_dom hu_dist hu_bad using hex
    have hu_lim : Tendsto u atTop (𝓝 ((y : ℂ) * Complex.I)) := by
      rw [Metric.tendsto_atTop]; intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      exact ⟨N, fun n hn => (hu_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
    have hgu_cb : ∀ n, g (u n) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := fun n => by
      have hlt := hg_lt1 (u n) (mem_closedBall_zero_iff.mp (hu_dom n).1) (hu_dom n).2
      have hge := hu_bad n
      rw [abs_of_neg (by linarith)] at hge
      rw [mem_closedBall_zero_iff]; linarith [min_le_left ε (1 / 2)]
    obtain ⟨ζ₀, hζ₀_cb, τ, hτ_mono, hζ_lim⟩ := (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hgu_cb
    have hζ₀_B : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hζ₀_cb; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlim1 : Tendsto (fun k => loc (wMap (u (τ k)))) atTop (𝓝 (ψ ζ₀)) :=
      ((hψ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ₀_B)).tendsto.comp hζ_lim).congr fun k =>
        hψφ _ (hloc_inter_U _ ⟨hwMap_ball _ (mem_closedBall_zero_iff.mp (hu_dom (τ k)).1), hwMap_in_Δ _ (mem_closedBall_zero_iff.mp (hu_dom (τ k)).1) (hu_dom (τ k)).2⟩)
    have hy_norm : ‖(y : ℂ) * Complex.I‖ ≤ η₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    have hlim2 : Tendsto (fun k => loc (wMap (u (τ k)))) atTop (𝓝 (loc (wMap ((y : ℂ) * Complex.I)))) := by
      have hw_c : ContinuousAt wMap ((y : ℂ) * Complex.I) :=
        ContinuousAt.div (f := fun u : ℂ => 2 * v * u) (g := fun u : ℂ => 1 + u)
          ((continuous_const.mul continuous_id).continuousAt)
          ((continuous_const.add continuous_id).continuousAt) (hwMap_den _ hy_norm)
      have hloc_c : ContinuousAt loc (wMap ((y : ℂ) * Complex.I)) :=
        hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball _ hy_norm)))
      exact (hloc_c.comp hw_c).tendsto.comp (hu_lim.comp hτ_mono.tendsto_atTop)
    have hmemU : loc (wMap ((y : ℂ) * Complex.I)) ∈ U := (tendsto_nhds_unique hlim1 hlim2) ▸ hψ_bij.mapsTo hζ₀_B
    have hP_in : Q.eval (loc (wMap ((y : ℂ) * Complex.I))) ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hmemU
    rw [hloc_inv _ (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball _ hy_norm))] at hP_in
    exact hwMap_not_Δ_im y hy hP_in
  -- Apply `odd_reflection_holomorphic_extension` to `h(u) = -log ‖g u‖` on `ball 0 η ∩ {Re u > 0}`!
  obtain ⟨η₁, hη₁_pos, hη₁_half⟩ : ∃ η₁ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re},
      ‖u‖ < η₁ → 1 / 2 < ‖g u‖ := by
    have h0 := Metric.tendsto_nhds.mp (hg_bdry 0 (by simp [hη₀_pos.le])) (1 / 2) (by norm_num)
    obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.eventually_iff.mp (by simpa using h0))
    refine ⟨η₁, hη₁, fun u hu hnorm => ?_⟩
    have hdist : |‖g u‖ - 1| < 1 / 2 := by simpa [Real.dist_eq] using hball ⟨by simpa [mem_ball_zero_iff] using hnorm, hu⟩
    linarith [(abs_lt.mp hdist).1]
  set η : ℝ := min (η₀ / 2) (η₁ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hη₁_pos)
  have hη_lt0 : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀_pos)
  have hη_lt1 : η < η₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁_pos)
  let h : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖g u‖ else 0
  have hg_diff_H : DifferentiableOn ℂ g (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    have hw_d : DifferentiableOn ℂ wMap (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) :=
      ((differentiableOn_const _).mul differentiableOn_id).div ((differentiableOn_const 1).add differentiableOn_id)
        (fun u hu => hwMap_den u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le))
    have hloc_d : DifferentiableOn ℂ (loc ∘ wMap) (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) :=
      hloc_diff.comp hw_d (fun u hu => Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)])
        (hwMap_ball u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le)))
    exact hφ_diff.comp hloc_d (fun u hu => hloc_inter_U _ ⟨hwMap_ball u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le),
      hwMap_in_Δ u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le) hu.2⟩)
  have hg_nz_H : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 1 / 2 < ‖g u‖ := fun u hu hre =>
    hη₁_half u ⟨Metric.closedBall_subset_closedBall hη_lt0.le hu, hre⟩ (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hη_lt1)
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u hu
    have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {x : ℂ | 0 < x.re}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hev : h =ᶠ[𝓝 u] fun x => -Real.log ‖g x‖ :=
      Filter.eventually_of_mem (hopen.mem_nhds hu) (fun x hx => if_pos hx.2)
    have h1 : InnerProductSpace.HarmonicAt (fun x => -Real.log ‖g x‖) u := by
      have hgnz : g u ≠ 0 := norm_pos_iff.mp (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])
      exact ((hg_diff_H.analyticAt (hopen.mem_nhds hu)).harmonicAt_log_norm hgnz).neg
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr h1
  have hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u hu
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u.re from hu.2) with hre0 | hre_pos
    · have hu_im : u = ((u.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [← hre0]
      have hy_le : |u.im| ≤ η₀ := (Complex.abs_im_le_norm u).trans ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le)
      have hlim_g := hg_bdry u.im hy_le
      have hlim_log : Tendsto (fun x => -Real.log ‖g x‖) (𝓝[Metric.closedBall (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re}] u) (𝓝 0) := by
        rw [hu_im]
        have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_g).neg
        simpa [Function.comp_def, Real.log_one] using h1
      have hhu : h u = 0 := by dsimp [h]; rw [if_neg (by linarith)]
      rw [ContinuousWithinAt, hhu, Metric.tendsto_nhds]
      intro ε hε
      have hev1 := (Metric.tendsto_nhds.mp hlim_log) ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev1
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨r, hr, fun x ⟨hx_r, hx_dom⟩ => ?_⟩
      by_cases hxre : 0 < x.re
      · have h1 := hball ⟨hx_r, Metric.closedBall_subset_closedBall hη_lt0.le hx_dom.1, hxre⟩
        simpa [h, if_pos hxre] using h1
      · simp [h, if_neg hxre, hε]
    · have hopen_p : IsOpen (Metric.ball (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re}) :=
        isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hu_in : u ∈ Metric.ball (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re} :=
        ⟨closedBall_subset_ball hη_lt0 hu.1, hre_pos⟩
      have hg_c : ContinuousAt g u := by
        have hw_c : ContinuousAt wMap u :=
          ContinuousAt.div (f := fun x : ℂ => 2 * v * x) (g := fun x : ℂ => 1 + x)
            ((continuous_const.mul continuous_id).continuousAt)
            ((continuous_const.add continuous_id).continuousAt)
            (hwMap_den u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le))
        have hloc_c : ContinuousAt loc (wMap u) :=
          hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball
            (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le))))
        have hφ_c : ContinuousAt φ (loc (wMap u)) :=
          hφ_diff.continuousOn.continuousAt (hU_open.mem_nhds (hloc_inter_U _ ⟨hwMap_ball u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le),
            hwMap_in_Δ u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le) hre_pos⟩))
        exact ContinuousAt.comp (g := φ) (f := fun x => loc (wMap x)) hφ_c (hloc_c.comp hw_c)
      have hgnz : ‖g u‖ ≠ 0 := by linarith [hg_nz_H u hu.1 hre_pos]
      have hlog_c : ContinuousAt (fun x => -Real.log ‖g x‖) u :=
        ContinuousAt.neg (ContinuousAt.comp (g := Real.log) (f := fun x => ‖g x‖) (Real.continuousAt_log hgnz)
          (continuous_norm.continuousAt.comp hg_c))
      have hev : h =ᶠ[𝓝 u] fun x => -Real.log ‖g x‖ :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds hre_pos) (fun x hx => if_pos hx)
      exact (hlog_c.congr hev.symm).continuousWithinAt
  obtain ⟨F_ref, α, hα_pos, hF_diff, hF0, hdF0, hF_re⟩ :=
    odd_reflection_holomorphic_extension hη_pos hh_harm hh_cont
      (fun u hu hre => by
        dsimp [h]; rw [if_pos hre]
        exact neg_pos.mpr (Real.log_neg (by linarith [hg_nz_H u hu hre]) (hg_lt1 u ((mem_closedBall_zero_iff.mp hu).trans hη_lt0.le) hre)))
      (fun y hy => by dsimp [h]; simp)
  -- `g u * exp(F_ref u)` has modulus `1` on `ball 0 η ∩ {Re u > 0}`, hence equals a constant `ζ₀ ∈ 𝕋`!
  have hex_ζ0 : ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ ∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → g u = ζ₀ * Complex.exp (-F_ref u) := by
    let H_op : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
    have hH_open : IsOpen H_op := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hH_conn : IsPreconnected H_op := ((convex_ball (0 : ℂ) η).inter (convex_halfSpace_re_gt 0)).isPreconnected
    let Mfn : ℂ → ℂ := fun u => g u * Complex.exp (F_ref u)
    have hM_diff : DifferentiableOn ℂ Mfn H_op := hg_diff_H.mul (hF_diff.mono Set.inter_subset_left).cexp
    have hM_norm1 : ∀ u ∈ H_op, ‖Mfn u‖ = 1 := fun u hu => by
      dsimp [Mfn]; rw [norm_mul, Complex.norm_exp, hF_re u hu.1 hu.2]
      dsimp [h]; rw [if_pos (show (0 : ℝ) < u.re from hu.2), Real.exp_neg, Real.exp_log (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])]
      exact mul_inv_cancel₀ (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])
    set u₀ : ℂ := ((η / 2 : ℝ) : ℂ)
    have hu₀_H : u₀ ∈ H_op := ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hη_pos).le]; exact half_lt_self hη_pos,
      by simp [u₀, half_pos hη_pos]⟩
    have hM_max : IsMaxOn (fun u => ‖Mfn u‖) H_op u₀ := fun u hu => by
      change ‖Mfn u‖ ≤ ‖Mfn u₀‖; rw [hM_norm1 u hu, hM_norm1 u₀ hu₀_H]
    have hM_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hH_conn hH_open hM_diff hu₀_H hM_max
    refine ⟨Mfn u₀, hM_norm1 u₀ hu₀_H, fun u hu hre => ?_⟩
    have h1 := hM_eq ⟨hu, hre⟩
    dsimp [Mfn] at h1
    calc g u = g u * Complex.exp (F_ref u) * Complex.exp (-F_ref u) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = Mfn u₀ * Complex.exp (-F_ref u) := by rw [h1]
  rcases hex_ζ0 with ⟨ζ₀, hζ₀_norm, hg_eq_exp⟩
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀_norm]; exact one_ne_zero)
  -- Define `ξ(z) := (α / 4) * ((ζ₀ + φ z) / (ζ₀ - φ z))` on `U`!
  -- Wait: check `ζ₀ + φ z` vs `ζ₀ - φ z`!
  -- Near `u = 0`, `φ(loc(wMap u)) = g u = ζ₀ * exp(-F_ref u) = ζ₀ * (1 - α u + O(u²))`!
  -- So `(ζ₀ + g u) / (ζ₀ - g u) = (2 - α u + O(u²)) / (α u + O(u²)) = 2 / (α u) + O(1)`!
  -- Multiply by `α / 4`: `ξ(loc(wMap u)) = 1 / (2 u) + O(1) = (v / wMap u - 1/2) + O(1)`!!
  -- EXACT MATCH!!
  let ξ : ℂ → ℂ := fun z => ((α / 4 : ℝ) : ℂ) * ((ζ₀ + φ z) / (ζ₀ - φ z))
  have hξ_den : ∀ z ∈ U, ζ₀ - φ z ≠ 0 := fun z hz h0 => by
    have h1 : φ z = ζ₀ := (sub_eq_zero.mp h0).symm
    have h2 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
    rw [h1, hζ₀_norm] at h2; exact lt_irrefl 1 h2
  have hξ_diff : DifferentiableOn ℂ ξ U :=
    (differentiableOn_const _).mul (((differentiableOn_const ζ₀).add hφ_diff).div ((differentiableOn_const ζ₀).sub hφ_diff) hξ_den)
  have hξ_bij : BijOn ξ U rightHalfPlane := by
    have hα4_pos : 0 < α / 4 := by positivity
    have hα4_ne : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα4_pos.ne'
    refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_, fun W hW => ?_⟩
    · change 0 < (ξ z).re; dsimp [ξ]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        cayley_poisson_re_eq hζ₀_norm (hξ_den z hz)]
      have hlt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
      have hnum : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
      have hden : 0 < ‖ζ₀ - φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hξ_den z hz))
      positivity
    · have h1 := mul_left_cancel₀ hα4_ne heq
      have hd1 := hξ_den z₁ hz₁; have hd2 := hξ_den z₂ hz₂
      have hcross : (ζ₀ + φ z₁) * (ζ₀ - φ z₂) = (ζ₀ + φ z₂) * (ζ₀ - φ z₁) :=
        (div_eq_div_iff hd1 hd2).mp h1
      have hφ_eq : φ z₁ = φ z₂ := by
        have : 2 * ζ₀ * (φ z₁ - φ z₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hζ₀_ne))
      exact hφ_bij.injOn hz₁ hz₂ hφ_eq
    · -- Solve `((α / 4) * (ζ₀ + w) / (ζ₀ - w)) = W` → `w = ζ₀ * (W - α/4) / (W + α/4) ∈ 𝔻`!
      set W' : ℂ := W / ((α / 4 : ℝ) : ℂ)
      have hW'_re : 0 < W'.re := by
        dsimp [W']; rw [Complex.div_ofReal_re]; exact div_pos hW hα4_pos
      have hW'_den : W' + 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      set w : ℂ := ζ₀ * ((W' - 1) / (W' + 1))
      have hw_B : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; dsimp [w]; rw [norm_mul, hζ₀_norm, one_mul, norm_div, div_lt_one (norm_pos_iff.mpr hW'_den)]
        have hsq : ‖W' + 1‖ ^ 2 - ‖W' - 1‖ ^ 2 = 4 * W'.re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
        nlinarith [norm_nonneg (W' + 1), norm_nonneg (W' - 1)]
      refine ⟨ψ w, hψ_bij.mapsTo hw_B, ?_⟩
      dsimp [ξ]; rw [hφψ w hw_B]
      have hw_num : ζ₀ + w = 2 * ζ₀ * W' / (W' + 1) := by dsimp [w]; field_simp [hW'_den]; ring
      have hw_den : ζ₀ - w = 2 * ζ₀ / (W' + 1) := by dsimp [w]; field_simp [hW'_den]; ring
      rw [hw_num, hw_den]
      have h2z : 2 * ζ₀ ≠ 0 := mul_ne_zero two_ne_zero hζ₀_ne
      have hW_den : W + ((α / 4 : ℝ) : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith [show 0 < W.re from hW]
      dsimp [W']; field_simp [hα4_ne, hW_den, h2z]
  -- Verify `((v / Q z - 1/2) / ξ z) → 1` as `z → 0` within `U`!
  have hξ_asymp : Tendsto (fun z => (v / Q.eval z - (1 / 2 : ℂ)) / ξ z) (𝓝[U] 0) (𝓝 1) := by
    -- Express via `u(z) := Q z / (2 v - Q z)` (inverse of `wMap`!), which tends to `0` in `ball 0 η ∩ {Re u > 0}` as `z → 0` in `U`!
    let uOf : ℂ → ℂ := fun z => Q.eval z / (2 * v - Q.eval z)
    have huOf_tend : Tendsto uOf (𝓝[U] 0) (𝓝 (0 : ℂ)) := by
      have hc : ContinuousAt uOf 0 :=
        Q.continuous.continuousAt.div ((continuousAt_const.sub Q.continuous.continuousAt))
          (by rw [hQ.2.1, sub_zero]; exact mul_ne_zero two_ne_zero hv_ne)
      have h0 : uOf 0 = 0 := by simp [uOf, hQ.2.1]
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    -- Check `Tendsto (fun u => (1 / (2 u)) / ((α / 4) * ((1 + exp(-F_ref u)) / (1 - exp(-F_ref u))))) (𝓝[≠] 0) (𝓝 1)`!
    have hF_slope : Tendsto (fun u : ℂ => (1 - Complex.exp (-F_ref u)) / u) (𝓝[≠] 0) (𝓝 (α : ℂ)) := by
      have hFd : HasDerivAt F_ref (α : ℂ) 0 := by
        rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
      have hexpd : HasDerivAt (fun u => 1 - Complex.exp (-F_ref u)) (α : ℂ) 0 := by
        have h1 := ((Complex.hasDerivAt_exp (-F_ref 0)).comp 0 hFd.neg).const_sub (1 : ℂ)
        simpa [hF0] using h1
      simpa [slope_def_field, hF0, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hexpd
    have hrat_lim : Tendsto (fun u : ℂ => ((1 - Complex.exp (-F_ref u)) / u) / ((α / 2 : ℝ) * (1 + Complex.exp (-F_ref u))))
        (𝓝[≠] 0) (𝓝 1) := by
      have hnum := hF_slope
      have hden : Tendsto (fun u : ℂ => (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref u)))) (𝓝[≠] 0) (𝓝 (α : ℂ)) := by
        have hFc : ContinuousAt F_ref 0 := (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).continuousAt
        have h1 : (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref 0))) = (α : ℂ) := by
          simp [hF0]; push_cast; ring
        have hcont : ContinuousAt (fun u : ℂ => (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref u)))) 0 :=
          continuousAt_const.mul (continuousAt_const.add (Complex.continuous_exp.continuousAt.comp hFc.neg))
        exact (h1 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
      have hdiv := hnum.div hden (Complex.ofReal_ne_zero.mpr hα_pos.ne')
      rwa [div_self (Complex.ofReal_ne_zero.mpr hα_pos.ne')] at hdiv
    -- Near `z = 0` in `U`, `loc (Q z) = z`, `wMap (uOf z) = Q z`, `uOf z ∈ ball 0 η ∩ {Re > 0}`, and `uOf z ≠ 0`!
    have hQ'_ne0 : Q.derivative.eval 0 ≠ 0 := by rw [hQ.2.2]; exact one_ne_zero
    have hleft := (Q.hasStrictDerivAt 0).eventually_left_inverse hQ'_ne0
    obtain ⟨δQ, hδQ, hQ_left⟩ := Metric.eventually_nhds_iff_ball.mp hleft
    have hloc_c0 : ContinuousAt loc 0 := hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))
    have hloc_cQ : ContinuousAt loc (Q.eval 0) := by rwa [hQ.2.1]
    have hQ_c0 : ContinuousAt (fun x => Q.eval x) 0 := Q.continuous.continuousAt
    have hloc_ball : ∀ᶠ z in 𝓝 (0 : ℂ), loc (Q.eval z) ∈ Metric.ball (0 : ℂ) δQ :=
      (ContinuousAt.comp (g := loc) (f := fun x => Q.eval x) hloc_cQ hQ_c0).tendsto.eventually
        (by rw [Function.comp_apply, hQ.2.1, hloc0]; exact Metric.ball_mem_nhds 0 hδQ)
    have hQ_ball : ∀ᶠ z in 𝓝 (0 : ℂ), Q.eval z ∈ Metric.ball (0 : ℂ) δ₀ :=
      Q.continuous.continuousAt.tendsto.eventually (by rw [hQ.2.1]; exact Metric.ball_mem_nhds 0 hδ₀)
    have huOf_in : Tendsto uOf (𝓝[U] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨huOf_tend, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Q.continuous.continuousAt.tendsto.eventually (by rw [hQ.2.1]; exact Metric.ball_mem_nhds 0 hv))] with z hzU hzQv
      have hQz_Δ : Q.eval z ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hzU
      have hQz_ne0 : Q.eval z ≠ 0 := fun h0 => by rw [h0] at hQz_Δ; simp [tangentDisc] at hQz_Δ
      have h2v_ne : 2 * v - Q.eval z ≠ 0 := fun h0 => by
        have h1 : Q.eval z = 2 * v := (sub_eq_zero.mp h0).symm
        have h2 : ‖Q.eval z‖ < ‖v‖ := mem_ball_zero_iff.mp hzQv
        rw [h1, norm_mul, Complex.norm_ofNat] at h2; linarith
      exact div_ne_zero hQz_ne0 h2v_ne
    refine (hrat_lim.comp huOf_in).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδQ),
      nhdsWithin_le_nhds hloc_ball,
      nhdsWithin_le_nhds hQ_ball,
      huOf_tend.eventually (Metric.ball_mem_nhds (0 : ℂ) (lt_min hη_pos (by norm_num : (0 : ℝ) < 1 / 2)))] with z hzU hz_δQ hloc_δQ hQ_δ0 hu_small
    have hz_loc : loc (Q.eval z) = z := by
      have e1 := hQ_left z hz_δQ
      have e2 := hQ_left (loc (Q.eval z)) hloc_δQ
      rw [hloc_inv (Q.eval z) hQ_δ0] at e2; exact e2.symm.trans e1
    have hQz_Δ : Q.eval z ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hzU
    have hQz_ne0 : Q.eval z ≠ 0 := fun h0 => by rw [h0] at hQz_Δ; simp [tangentDisc] at hQz_Δ
    have hu_lt_η : uOf z ∈ Metric.ball (0 : ℂ) η := Metric.ball_subset_ball (min_le_left _ _) hu_small
    have h1pu_ne : 1 + uOf z ≠ 0 := by
      have hlt : ‖uOf z‖ < 1 / 2 := mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_right _ _) hu_small)
      intro h0; have : uOf z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hlt; linarith
    have h2v_ne : 2 * v - Q.eval z ≠ 0 := fun h0 => by
      have h1 : Q.eval z = 2 * v := (sub_eq_zero.mp h0).symm
      rw [h1, hΔ_eq, mem_ball, dist_eq_norm] at hQz_Δ
      have : 2 * v - v = v := by ring
      rw [this] at hQz_Δ; exact lt_irrefl ‖v‖ hQz_Δ
    have hwMap_u : wMap (uOf z) = Q.eval z := by
      dsimp [wMap, uOf]; field_simp [h2v_ne]; ring
    have hu_re_pos : 0 < (uOf z).re := by
      -- `Q z ∈ ball v ‖v‖` ↔ `Re (v / Q z - 1/2) > 0` ↔ `Re(1 / (2 uOf z)) > 0` ↔ `Re(uOf z) > 0`!
      have hu_inv : v / Q.eval z - (1 / 2 : ℂ) = 1 / (2 * uOf z) := by
        dsimp [uOf]; field_simp [hQz_ne0, h2v_ne]
      have hre_vQ : 0 < (v / Q.eval z - (1 / 2 : ℂ)).re := by
        rw [hΔ_eq, mem_ball, dist_eq_norm] at hQz_Δ
        have hsq : ‖Q.eval z - v‖ ^ 2 < ‖v‖ ^ 2 := by nlinarith [norm_nonneg (Q.eval z - v)]
        have hexp : ‖v‖ ^ 2 - ‖Q.eval z - v‖ ^ 2 = 2 * ‖Q.eval z‖ ^ 2 * (v / Q.eval z - (1 / 2 : ℂ)).re := by
          have h1 : (v / Q.eval z - (1 / 2 : ℂ)).re = (v.re * (Q.eval z).re + v.im * (Q.eval z).im) / ‖Q.eval z‖ ^ 2 - 1 / 2 := by
            rw [Complex.sub_re, Complex.div_re, Complex.normSq_eq_norm_sq]; norm_num; ring
          rw [h1]
          have hnsq1 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hnsq2 : ‖Q.eval z‖ ^ 2 = (Q.eval z).re ^ 2 + (Q.eval z).im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hnsq3 : ‖Q.eval z - v‖ ^ 2 = ((Q.eval z).re - v.re) ^ 2 + ((Q.eval z).im - v.im) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
          have hQ2_ne : ‖Q.eval z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hQz_ne0).ne'
          field_simp [hQ2_ne]; linarith
        have hQ2_pos : 0 < 2 * ‖Q.eval z‖ ^ 2 := by positivity
        nlinarith
      rw [hu_inv, one_div, Complex.inv_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre_vQ
      have hden_pos : 0 < Complex.normSq (2 * uOf z) :=
        Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero (div_ne_zero hQz_ne0 h2v_ne))
      have := (div_pos_iff_of_pos_right hden_pos).mp hre_vQ
      linarith
    have hφz_eq : φ z = ζ₀ * Complex.exp (-F_ref (uOf z)) := by
      have h1 := hg_eq_exp (uOf z) hu_lt_η hu_re_pos
      dsimp [g] at h1; rwa [hwMap_u, hz_loc] at h1
    have hu_inv : v / Q.eval z - (1 / 2 : ℂ) = 1 / (2 * uOf z) := by
      dsimp [uOf]; field_simp [hQz_ne0, h2v_ne]
    dsimp [ξ]; rw [hu_inv, hφz_eq]
    have h1me : 1 - Complex.exp (-F_ref (uOf z)) ≠ 0 := by
      have hden := hξ_den z hzU
      rw [hφz_eq] at hden
      intro h0; apply hden; rw [show ζ₀ - ζ₀ * Complex.exp (-F_ref (uOf z)) = ζ₀ * (1 - Complex.exp (-F_ref (uOf z))) by ring, h0, mul_zero]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hu_ne : uOf z ≠ 0 := div_ne_zero hQz_ne0 h2v_ne
    push_cast
    field_simp [hζ₀_ne, h1me, hα_ne, hu_ne]
    ring
  -- Invoke `cor_2_2_kernel_secant_bound` (`s = 1`)!
  refine ⟨hU_noHoles, ξ, hξ_diff, hξ_bij, hξ_asymp, fun z hz => ?_⟩
  have hcor := cor_2_2_kernel_secant_bound hd hQ hv (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨p₀, hp₀, rfl⟩ ⟨loc, δ₀, hδ₀, hloc_diff, hloc0, hloc_inv, fun t ht0 ht1 ht2 => hloc_in t ht0 ht1 (by linarith)⟩
    hξ_diff hξ_bij (by simpa using hξ_asymp) hz
  simpa using hcor.1

/-- **Green-Function Right-Derivative Formula Along `Ψ_k`:**
    If `W : ℝ → ℂ` maps `(0, ε)` into `{Re > 0}` with `s * W s → 1` as `s ↓ 0`, then for every
    `a ∈ {Re > 0}`:
    `Tendsto (fun s : ℝ => (-Real.log ‖(W s - a) / (W s + star a)‖) / s) (𝓝[>] 0) (𝓝 (2 * a.re))`! -/

lemma tendsto_rhp_green_div_t {W : ℝ → ℂ} {a : ℂ} (ha : 0 < a.re)
    (hW_rhp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (W s).re)
    (hW_asymp : Tendsto (fun s : ℝ => (s : ℂ) * W s) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun s : ℝ => (-Real.log ‖(W s - a) / (W s + star a)‖) / s) (𝓝[>] (0 : ℝ)) (𝓝 (2 * a.re)) := by
  -- Set `x s := 1 - ‖(W s - a) / (W s + star a)‖² = 4 * a.re * s * (s * W s).re / ‖s * W s + s * star a‖²`!
  -- Show `x s / s → 4 * a.re`, and since `log(1 - x) / (-x) → 1`, `-log(‖...‖) / s = -(1/2) * (log(1 - x s) / x s) * (x s / s) → 2 * a.re`!
  let x : ℝ → ℝ := fun s => 1 - ‖(W s - a) / (W s + star a)‖ ^ 2
  have hx_div_lim : Tendsto (fun s : ℝ => x s / s) (𝓝[>] (0 : ℝ)) (𝓝 (4 * a.re)) := by
    have hnum : Tendsto (fun s : ℝ => 4 * a.re * ((s : ℂ) * W s).re) (𝓝[>] (0 : ℝ)) (𝓝 (4 * a.re)) := by
      simpa using tendsto_const_nhds.mul ((Complex.continuous_re.tendsto 1).comp hW_asymp)
    have hden : Tendsto (fun s : ℝ => ‖(s : ℂ) * W s + (s : ℂ) * star a‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ => (s : ℂ) * W s + (s : ℂ) * star a) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
        hW_asymp.add (by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      rw [add_zero] at h1
      simpa using ((continuous_norm.tendsto 1).comp h1).pow 2
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hW_rhp] with s hs hWre
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hWpa_ne : W s + star a ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hdiff_sq : ‖W s + star a‖ ^ 2 - ‖W s - a‖ ^ 2 = 4 * a.re * (W s).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hsc_den : ‖(s : ℂ) * W s + (s : ℂ) * star a‖ ^ 2 = s ^ 2 * ‖W s + star a‖ ^ 2 := by
      rw [← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow]
    have hsc_re : ((s : ℂ) * W s).re = s * (W s).re := by simp
    dsimp only [x, Pi.div_apply]; simp only [Complex.star_def] at hWpa_ne hdiff_sq hsc_den ⊢
    rw [norm_div, div_pow, hsc_den, hsc_re]
    have hWpa2 : ‖W s + (starRingEnd ℂ) a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hWpa_ne)
    field_simp [hs_pos.ne', hWpa2]
    linear_combination -hdiff_sq
  have hx_zero : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := hx_div_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (Set.mem_Ioi.mp hs).ne'
  have hx_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < x s ∧ x s < 1 := by
    filter_upwards [self_mem_nhdsWithin, hx_div_lim.eventually (Ioi_mem_nhds (by linarith : 0 < 4 * a.re)),
      hx_zero.eventually (Iio_mem_nhds zero_lt_one)] with s hs hxdiv hxlt1
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    exact ⟨(div_pos_iff_of_pos_right hs_pos).mp hxdiv, hxlt1⟩
  -- `Real.log (1 - t) / (-t) → 1` as `t → 0` (`t ≠ 0`), via `HasDerivAt (fun t => Real.log (1 - t)) (-1) 0`!
  have hlog_slope : Tendsto (fun t : ℝ => -Real.log (1 - t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) 1 0 := by
      have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hlog1 : HasDerivAt Real.log 1⁻¹ (1 - (0 : ℝ)) := by simpa using Real.hasDerivAt_log one_ne_zero
      have h1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) ((-1 : ℝ) * (1⁻¹ * (-1))) 0 :=
        ((hlog1.comp (0 : ℝ) h0).const_mul (-1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [Function.comp_def])
      simpa using h1
    simpa [slope_def_field, div_eq_inv_mul, mul_neg] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hx_ne0 : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]; exact ⟨hx_zero, hx_pos.mono fun s hs => hs.1.ne'⟩
  have hprod := ((hlog_slope.comp hx_ne0).mul hx_div_lim).const_mul (1 / 2 : ℝ)
  have hlim_val : (1 / 2 : ℝ) * (1 * (4 * a.re)) = 2 * a.re := by ring
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hx_pos] with s hs ⟨hxp, hxl⟩
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hnorm_pos : 0 < ‖(W s - a) / (W s + star a)‖ := by
    have hsq : 0 < ‖(W s - a) / (W s + star a)‖ ^ 2 := by
      dsimp only [x] at hxl; linarith [hxl]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hsq; norm_num at hsq)
  have h1mx : 1 - x s = ‖(W s - a) / (W s + star a)‖ ^ 2 := by dsimp [x]; ring
  rw [Function.comp_apply, h1mx, Real.log_pow]
  push_cast
  field_simp [hxp.ne', hs_pos.ne']

/-! ### Part 2: Sublevel Blaschke Hyperbolic-Derivative Lower Bound on `u_d` -/

set_option maxHeartbeats 1200000 in
/-- **Blaschke Hyperbolic-Derivative Lower Bound on `u(z) = ∑_{c ∈ K} G_U(z, c)` (line 666):**
    Given a normalized polynomial `P_poly` (`deg = d ≥ 2`), `A` (`‖A‖ = 1`), `0 < δ < r < 1`,
    domains `V := connectedComponentIn {|P_poly - A| < δ} y₀ ⊆ U`, a biholomorphism
    `ξ_U : U ≃ rightHalfPlane`, and a Riemann map `φ_V : V ≃ 𝔻` (`ψ_V : 𝔻 ≃ V`, `ψ_V 0 = y₀`):
    for every `Y ∈ V` with `P_poly'(Y) ≠ 0`, setting `K := (criticalCopies P_poly).filter (· ∈ V)`
    and `u(z) := (K.map (fun c => -Real.log ‖(ξ_U z - ξ_U c) / (ξ_U z + star (ξ_U c))‖)).sum`:
    `-Real.log ((1 - ‖φ_V Y‖ ^ 2) * ‖P_poly.derivative.eval Y‖ / (δ * ‖deriv φ_V Y‖ * (1 - ‖(P_poly.eval Y - A) / δ‖ ^ 2))) ≤ u Y`! -/
theorem blaschke_hyperbolic_deriv_le_green_sum
    {d : ℕ} (hd : 2 ≤ d) {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    {A y₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hy₀ : ‖P_poly.eval y₀ - A‖ < δ)
    {U : Set ℂ} (hV_sub_U : connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀ ⊆ U)
    {ξ_U : ℂ → ℂ} (hξU_diff : DifferentiableOn ℂ ξ_U U) (hξU_inj : InjOn ξ_U U)
    (hξU_rhp : ∀ z ∈ U, 0 < (ξ_U z).re)
    {φ_V ψ_V : ℂ → ℂ}
    (hφV_diff : DifferentiableOn ℂ φ_V (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀))
    (hψV_diff : DifferentiableOn ℂ ψ_V (Metric.ball 0 1))
    (hφV_bij : BijOn φ_V (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀) (Metric.ball 0 1))
    (hψV_bij : BijOn ψ_V (Metric.ball 0 1) (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀))
    (hψφ : ∀ z ∈ connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀, ψ_V (φ_V z) = z)
    (hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ_V (ψ_V ζ) = ζ)
    {Y : ℂ} (hY : Y ∈ connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀)
    (hY_reg : P_poly.derivative.eval Y ≠ 0) :
    let V := connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀
    let K := (criticalCopies P_poly).filter (fun c => c ∈ V)
    let u : ℂ → ℝ := fun z => (K.map (fun c => -Real.log ‖(ξ_U z - ξ_U c) / (ξ_U z + star (ξ_U c))‖)).sum
    let β : ℝ := (1 - ‖φ_V Y‖ ^ 2) * ‖P_poly.derivative.eval Y‖ /
      (δ * ‖deriv φ_V Y‖ * (1 - ‖(P_poly.eval Y - A) / (δ : ℂ)‖ ^ 2))
    (-Real.log β) ≤ u Y := by
  intro V K u β
  have hV_open : IsOpen V := (isOpen_ball.preimage P_poly.continuous).connectedComponentIn
  let μ : ℂ → ℂ := fun w => (w - A) / (δ : ℂ)
  let μ_inv : ℂ → ℂ := fun w => A + (δ : ℂ) * w
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hμ_bij : BijOn μ (Metric.ball A δ) (Metric.ball 0 1) := by
    refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ heq => sub_left_inj.mp ((div_left_inj' hδ_ne).mp heq), fun ζ hζ => ?_⟩
    · rw [mem_ball_zero_iff]; dsimp [μ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_lt_one hδ]
      simpa [mem_ball, dist_eq_norm] using hw
    · refine ⟨μ_inv ζ, ?_, by dsimp [μ, μ_inv]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδ_ne]⟩
      rw [mem_ball, dist_eq_norm]; dsimp [μ_inv]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have := mem_ball_zero_iff.mp hζ; nlinarith
  let hB : ℂ → ℂ := fun ζ => μ (P_poly.eval (ψ_V ζ))
  have hhB_diff : DifferentiableOn ℂ hB (Metric.ball 0 1) :=
    (((P_poly.differentiable.differentiableOn.comp hψV_diff (mapsTo_univ _ _)).sub (differentiableOn_const A)).div_const _)
  have hhB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖hB ζ‖ < 1 := fun ζ hζ =>
    mem_ball_zero_iff.mp (hμ_bij.mapsTo (connectedComponentIn_subset (P_poly.eval ⁻¹' Metric.ball A δ) y₀ (hψV_bij.mapsTo hζ)))
  have hhB_prop : ∀ ε > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖ζ‖ → 1 - ε < ‖hB ζ‖ :=
    proper_of_component_riemann_map hd hP isOpen_ball isBounded_ball (by simpa [mem_ball, dist_eq_norm] using hy₀)
      hφV_diff hψV_bij hφψ hμ_bij (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun ζ hζ => by
        rw [mem_ball, dist_eq_norm]; dsimp [μ_inv]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        have := mem_ball_zero_iff.mp hζ; nlinarith)
      (fun w _ => by dsimp [μ, μ_inv]; rw [mul_div_cancel₀ _ hδ_ne, add_sub_cancel])
  obtain ⟨mB, lam, aB, hlam, haB, hhB_eq⟩ := proper_holomorphic_disk_is_blaschke hhB_diff hhB_maps hhB_prop
  -- `mB ≥ 1` since `hB` is nonconstant (otherwise `P_poly` is constant on open `V`, contradicting `deg P = d ≥ 2`)!
  have hmB_pos : 0 < mB := by
    by_contra hm0; have hm : mB = 0 := by omega
    subst hm
    have hconst : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, hB ζ = lam := fun ζ hζ => by simpa using hhB_eq ζ hζ
    have hnorm1 := hhB_maps 0 (mem_ball_self zero_lt_one)
    rw [hconst 0 (mem_ball_self zero_lt_one), hlam] at hnorm1; exact lt_irrefl 1 hnorm1
  have hS_ne : (Finset.univ : Finset (Fin mB)).Nonempty := ⟨⟨0, hmB_pos⟩, Finset.mem_univ _⟩
  -- Factor `B'(ζ) = C(ζ) * q(ζ)` via `blaschke_critical_factorization`!
  obtain ⟨mC, uC, qC, huC, hqC_diff, hqC_nz, hB'_fac, _⟩ :=
    blaschke_critical_factorization (Finset.univ : Finset (Fin mB)) hS_ne lam hlam aB (fun j _ => haB j)
  -- Identify `K` with `(List.ofFn (ψ_V ∘ uC) : Multiset ℂ)` via `analyticOrderAt_blaschke_crit_fac` and `analyticOrderAt_poly_comp_bihol`!
  have hP'_ne : P_poly.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hK_eq : ((List.ofFn (fun j : Fin mC => ψ_V (uC j)) : List ℂ) : Multiset ℂ) = K := by
    ext c
    by_cases hcV : c ∈ V
    · set ζ : ℂ := φ_V c
      have hζB : ζ ∈ Metric.ball (0 : ℂ) 1 := hφV_bij.mapsTo hcV
      have hψζ : ψ_V ζ = c := hψφ c hcV
      -- Count on LHS = `#{j | uC j = ζ}` = `analyticOrderAt (deriv B) ζ`!
      have hlhs : Multiset.count c ((List.ofFn (fun j : Fin mC => ψ_V (uC j)) : List ℂ) : Multiset ℂ) =
          Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) := by
        rw [multiset_count_ofFn, multiset_count_ofFn]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← hφψ (uC j) (mem_ball_zero_iff.mpr (huC j)), h], fun h => by rw [h, hψζ]⟩
      rw [hlhs]
      have hord_B : analyticOrderAt (deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w))) ζ =
          ((((List.ofFn uC : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
        rw [analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζB) hB'_fac)]
        exact analyticOrderAt_blaschke_crit_fac huC hqC_diff hqC_nz hζB
      -- `deriv B = deriv hB = (1 / δ) * (P_poly' ∘ ψ_V) * deriv ψ_V` near `ζ`!
      have hB_eq_hB : (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζ] hB :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hζB) (fun w hw => (hhB_eq w hw).symm)
      have hderiv_eq : deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζ]
          fun w => (P_poly.derivative.eval (ψ_V w)) * (deriv ψ_V w / (δ : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hζB] with w hw
        have hevBw : (fun x => lam * ∏ k : Fin mB, (x - aB k) / (1 - star (aB k) * x)) =ᶠ[𝓝 w] hB :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (fun x hx => by simpa [mobiusDisk] using (hhB_eq x hx).symm)
        have h1 : deriv (fun x => lam * ∏ k : Fin mB, (x - aB k) / (1 - star (aB k) * x)) w = deriv hB w := hevBw.deriv_eq
        have h2 : HasDerivAt hB (P_poly.derivative.eval (ψ_V w) * deriv ψ_V w / (δ : ℂ)) w :=
          ((((P_poly.hasDerivAt (ψ_V w)).comp w ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)).sub_const A).div_const (δ : ℂ))
        rw [h1, h2.deriv]; ring
      have hdψ_nz : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn ζ hζB
      have hord_eq : analyticOrderAt (deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w))) ζ =
          analyticOrderAt (fun w => P_poly.derivative.eval (ψ_V w)) ζ := by
        rw [analyticOrderAt_congr hderiv_eq]
        have hf1 : AnalyticAt ℂ (fun w => P_poly.derivative.eval (ψ_V w)) ζ :=
          (P_poly.derivative.differentiable.analyticAt _).comp (hψV_diff.analyticAt (isOpen_ball.mem_nhds hζB))
        have hf2 : AnalyticAt ℂ (fun w => deriv ψ_V w / (δ : ℂ)) ζ :=
          ((hψV_diff.analyticOnNhd isOpen_ball).deriv ζ hζB).div analyticAt_const hδ_ne
        have hmul := analyticOrderAt_mul hf1 hf2
        have hord2 : analyticOrderAt (fun w => deriv ψ_V w / (δ : ℂ)) ζ = 0 :=
          hf2.analyticOrderAt_eq_zero.mpr (div_ne_zero hdψ_nz hδ_ne)
        rw [hord2, add_zero] at hmul
        exact hmul
      have hord_poly := analyticOrderAt_poly_comp_bihol hP'_ne (hψV_diff.analyticAt (isOpen_ball.mem_nhds hζB)) hdψ_nz
      rw [hψζ] at hord_poly
      have hnat_eq : Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) = P_poly.derivative.rootMultiplicity c := by
        have h1 : ((Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) : ℕ) : ENat) =
            ((P_poly.derivative.rootMultiplicity c : ℕ) : ENat) := by
          rw [← hord_B, hord_eq, hord_poly, Polynomial.count_roots]
        exact_mod_cast h1
      dsimp [K, criticalCopies]
      rw [Multiset.count_filter_of_pos hcV, Polynomial.count_roots, hnat_eq]
    · dsimp [K]; rw [Multiset.count_filter_of_neg hcV]
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, rfl⟩
      exact hcV (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j)))
  -- Apply `lemma_2_3_blaschke_hyperbolic_deriv` at `ζY := φ_V Y`!
  set ζY : ℂ := φ_V Y
  have hζY_B : ζY ∈ Metric.ball (0 : ℂ) 1 := hφV_bij.mapsTo hY
  have hblaschke := lemma_2_3_blaschke_hyperbolic_deriv (Finset.univ : Finset (Fin mB)) hS_ne lam hlam aB (fun j _ => haB j)
    (Finset.univ : Finset (Fin mC)) 1 (by simp) uC (fun j _ => huC j) qC hqC_diff hqC_nz
    (fun z hz => by simpa using hB'_fac z hz) ζY hζY_B
  -- Relate the RHS of `hblaschke` to `β`!
  have hB_ζY : (lam * ∏ k : Fin mB, (ζY - aB k) / (1 - star (aB k) * ζY)) = (P_poly.eval Y - A) / (δ : ℂ) := by
    have h := hhB_eq ζY hζY_B
    dsimp [hB, μ, mobiusDisk, ζY] at h
    rw [hψφ Y hY] at h; exact h.symm
  have hdB_ζY : ‖deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY‖ =
      ‖P_poly.derivative.eval Y‖ / (δ * ‖deriv φ_V Y‖) := by
    have hevB : (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζY] hB :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζY_B) (fun w hw => by simpa [mobiusDisk] using (hhB_eq w hw).symm)
    have h1 : deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY = deriv hB ζY := hevB.deriv_eq
    have h2 : HasDerivAt hB (P_poly.derivative.eval Y * deriv ψ_V ζY / (δ : ℂ)) ζY := by
      have := ((((P_poly.hasDerivAt (ψ_V ζY)).comp ζY ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζY_B)).hasDerivAt)).sub_const A).div_const (δ : ℂ))
      rwa [hψφ Y hY] at this
    have hchain : deriv φ_V Y * deriv ψ_V ζY = 1 := by
      have hφd := (hφV_diff.differentiableAt (hV_open.mem_nhds hY)).hasDerivAt
      have hψd := (hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζY_B)).hasDerivAt
      have hcomp := (hψφ Y hY ▸ hφd).comp ζY hψd
      have hev : (fun w => φ_V (ψ_V w)) =ᶠ[𝓝 ζY] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds hζY_B) hφψ
      simpa [Function.comp_def, hψφ Y hY] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id ζY)
    have hdψ_norm : ‖deriv ψ_V ζY‖ = ‖deriv φ_V Y‖⁻¹ := by
      have := congrArg norm hchain; rw [norm_mul, norm_one] at this; exact eq_inv_of_mul_eq_one_right this
    rw [h1, h2.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, hdψ_norm]
    ring
  have hrhs_eq_β : (1 - ‖ζY‖ ^ 2) * ‖deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY‖ /
      (1 - ‖lam * ∏ k : Fin mB, (ζY - aB k) / (1 - star (aB k) * ζY)‖ ^ 2) = β := by
    rw [hB_ζY, hdB_ζY]; dsimp [β, ζY]; rw [← mul_div_assoc, div_div]
  rw [hrhs_eq_β] at hblaschke
  -- Since `|C(ζY)| ≤ 1`, `|C(ζY)| ≤ 2 |C(ζY)| / (1 + |C(ζY)|²) ≤ β`!
  set Cval : ℝ := ‖(1 : ℂ) * ∏ j : Fin mC, (ζY - uC j) / (1 - star (uC j) * ζY)‖
  have hCval_eq : Cval = ∏ j : Fin mC, ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
    dsimp [Cval]; rw [one_mul, norm_prod]
  have hC_le1 : Cval ≤ 1 := by
    rw [hCval_eq]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have h1 := mem_ball_zero_iff.mp hζY_B
    have h2 := huC j
    have hden_pos : 0 < ‖1 - star (uC j) * ζY‖ := norm_pos_iff.mpr fun h0 => by
      have heq : star (uC j) * ζY = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq; rw [norm_mul, norm_star, norm_one] at hn; nlinarith [norm_nonneg (uC j), norm_nonneg ζY]
    rw [norm_div, div_le_one hden_pos]
    have hsq : ‖1 - star (uC j) * ζY‖ ^ 2 - ‖ζY - uC j‖ ^ 2 = (1 - ‖uC j‖ ^ 2) * (1 - ‖ζY‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]; ring
    have hnn : 0 ≤ (1 - ‖uC j‖ ^ 2) * (1 - ‖ζY‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg (uC j)]) (by nlinarith [norm_nonneg ζY])
    nlinarith [norm_nonneg (1 - star (uC j) * ζY), norm_nonneg (ζY - uC j)]
  have hC_le_β : Cval ≤ β := by
    have h1 : Cval ≤ 2 * Cval / (1 + Cval ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + Cval ^ 2)]
      nlinarith [norm_nonneg ((1 : ℂ) * ∏ j : Fin mC, (ζY - uC j) / (1 - star (uC j) * ζY))]
    exact h1.trans hblaschke
  have hC_pos : 0 < Cval := by
    rw [hCval_eq]; refine Finset.prod_pos fun j _ => norm_pos_iff.mpr (div_ne_zero ?_ ?_)
    · intro h0
      have heq : ζY = uC j := sub_eq_zero.mp h0
      have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 :=
        (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
      rw [← heq, hψφ Y hY] at hc_crit; exact hY_reg hc_crit
    · intro h0
      have heq : star (uC j) * ζY = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq; rw [norm_mul, norm_star, norm_one] at hn
      nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B]
  -- Domain monotonicity via `schwarz_pick_rhp`: for each `j : Fin mC`,
  -- `‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ ≤ ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖`!
  have hsp_j : ∀ j : Fin mC,
      -Real.log ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ ≤
      -Real.log ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
    intro j
    -- Map `rightHalfPlane → ball 0 1` by Cayley `C_inv w = (w - 1) / (w + 1)`?
    -- Even easier: `f_j(ζ) := ξ_U (ψ_V ((ζ + uC j) / (1 + star (uC j) * ζ)))`? No, just use `schwarz_pick_rhp`
    -- on `G(w) := ξ_U (ψ_V ((w - 1) / (w + 1)))` from `rightHalfPlane → rightHalfPlane`!
    let cay : ℂ → ℂ := fun w => (w - 1) / (w + 1)
    have hcay_den : ∀ w ∈ rightHalfPlane, w + 1 ≠ 0 := fun w hw h0 => by
      have := congrArg Complex.re h0; simp at this; linarith [show 0 < w.re from hw]
    have hcay_maps : MapsTo cay rightHalfPlane (Metric.ball 0 1) := fun w hw => by
      rw [mem_ball_zero_iff]; dsimp [cay]; rw [norm_div, div_lt_one (norm_pos_iff.mpr (hcay_den w hw))]
      have hsq : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (w + 1), norm_nonneg (w - 1), show 0 < w.re from hw]
    have hcay_diff : DifferentiableOn ℂ cay rightHalfPlane := by
      dsimp [cay]
      exact (differentiableOn_id.sub (differentiableOn_const 1)).div (differentiableOn_id.add (differentiableOn_const 1)) hcay_den
    let G : ℂ → ℂ := fun w => ξ_U (ψ_V (cay w))
    have hG_diff : DifferentiableOn ℂ G rightHalfPlane :=
      hξU_diff.comp (hψV_diff.comp hcay_diff hcay_maps) (fun w hw => hV_sub_U (hψV_bij.mapsTo (hcay_maps hw)))
    have hG_rhp : ∀ w ∈ rightHalfPlane, 0 < (G w).re := fun w hw =>
      hξU_rhp _ (hV_sub_U (hψV_bij.mapsTo (hcay_maps hw)))
    set w₁ : ℂ := (1 + ζY) / (1 - ζY)
    set w₂ : ℂ := (1 + uC j) / (1 - uC j)
    have h1m1 : 1 - ζY ≠ 0 := fun h0 => by have h1 : ζY = 1 := (sub_eq_zero.mp h0).symm; have h2 := mem_ball_zero_iff.mp hζY_B; rw [h1, norm_one] at h2; exact lt_irrefl 1 h2
    have h1m2 : 1 - uC j ≠ 0 := fun h0 => by have h1 : uC j = 1 := (sub_eq_zero.mp h0).symm; have h2 := huC j; rw [h1, norm_one] at h2; exact lt_irrefl 1 h2
    have hw₁_rhp : w₁ ∈ rightHalfPlane := by
      change 0 < w₁.re; dsimp [w₁]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m1]
      have : ‖ζY‖ < 1 := mem_ball_zero_iff.mp hζY_B; have : 0 < 1 - ‖ζY‖ ^ 2 := by nlinarith [norm_nonneg ζY]
      positivity
    have hw₂_rhp : w₂ ∈ rightHalfPlane := by
      change 0 < w₂.re; dsimp [w₂]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m2]
      have : ‖uC j‖ < 1 := huC j; have : 0 < 1 - ‖uC j‖ ^ 2 := by nlinarith [norm_nonneg (uC j)]
      positivity
    have hcay1 : cay w₁ = ζY := by dsimp [cay, w₁]; field_simp [h1m1, hcay_den w₁ hw₁_rhp]; ring
    have hcay2 : cay w₂ = uC j := by dsimp [cay, w₂]; field_simp [h1m2, hcay_den w₂ hw₂_rhp]; ring
    have hsp := schwarz_pick_rhp hG_diff hG_rhp hw₁_rhp hw₂_rhp
    have hG1 : G w₁ = ξ_U Y := by dsimp [G]; rw [hcay1, hψφ Y hY]
    have hG2 : G w₂ = ξ_U (ψ_V (uC j)) := by dsimp [G]; rw [hcay2]
    rw [hG1, hG2] at hsp
    have hrhs_eq : ‖(w₁ - w₂) / (w₁ + star w₂)‖ = ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
      have hstar2 : star w₂ = (1 + star (uC j)) / (1 - star (uC j)) := by simp [w₂]
      have h1ms2 : 1 - star (uC j) ≠ 0 := by intro h0; apply h1m2; have := congrArg star h0; simpa using this
      have hden_s : 1 - star (uC j) * ζY ≠ 0 := fun h0 => by
        have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
        nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B]
      have hden_w : w₁ + star w₂ ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith [show 0 < w₁.re from hw₁_rhp, show 0 < w₂.re from hw₂_rhp]
      have halg : (w₁ - w₂) / (w₁ + star w₂) = ((1 - star (uC j)) / (1 - uC j)) * ((ζY - uC j) / (1 - star (uC j) * ζY)) := by
        rw [hstar2] at hden_w ⊢; dsimp [w₁, w₂] at hden_w ⊢
        simp only [Complex.star_def] at h1ms2 hden_s hden_w ⊢
        field_simp [h1m1, h1m2, h1ms2, hden_s, hden_w]
        rw [div_eq_div_iff]
        · ring
        · intro h0; apply hden_s; linear_combination h0 / 2
        · intro h0; apply hden_s; linear_combination h0
      rw [halg, norm_mul, norm_div]
      have hnorm_conj : ‖1 - star (uC j)‖ = ‖1 - uC j‖ := by
        have : 1 - star (uC j) = star (1 - uC j) := by simp
        rw [this, norm_star]
      rw [hnorm_conj, div_self (norm_ne_zero_iff.mpr h1m2), one_mul]
    rw [hrhs_eq] at hsp
    have hpos_l : 0 < ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
      refine norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 => ?_) fun h0 => ?_)
      · have hYc : Y = ψ_V (uC j) :=
          hξU_inj (hV_sub_U hY) (hV_sub_U (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j)))) h0
        have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
        have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 :=
          (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
        rw [← hYc] at hc_crit; exact hY_reg hc_crit
      · have := congrArg Complex.re h0; simp at this
        linarith [hξU_rhp Y (hV_sub_U hY), hξU_rhp _ (hV_sub_U (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j))))]
    exact neg_le_neg (Real.log_le_log hpos_l hsp)
  have hlog_C : -Real.log β ≤ -Real.log Cval := neg_le_neg (Real.log_le_log hC_pos hC_le_β)
  have hlog_prod : -Real.log Cval = ∑ j : Fin mC, -Real.log ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
    rw [hCval_eq, Real.log_prod (fun j _ => by
      refine norm_ne_zero_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 => ?_) fun h0 => ?_)
      · have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
        have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 := (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
        rw [← h0, hψφ Y hY] at hc_crit; exact hY_reg hc_crit
      · have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
        nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B])]
    rw [← Finset.sum_neg_distrib]
  have hu_eq : u Y = ∑ j : Fin mC, -Real.log ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
    dsimp [u]; rw [← hK_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hu_eq]
  exact hlog_C.trans (hlog_prod.le.trans (Finset.sum_le_sum fun j _ => hsp_j j))

lemma closedBall_contraction_unique {y : ℂ} {δ : ℝ} (hδ : 0 < δ) {T : ℂ → ℂ}
    (hlip : ∀ z₁ ∈ Metric.closedBall y δ, ∀ z₂ ∈ Metric.closedBall y δ,
      ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖)
    (hy : ‖T y - y‖ ≤ δ / 2) :
    ∃ z ∈ Metric.closedBall y δ, T z = z ∧ ‖z - y‖ ≤ 2 * ‖T y - y‖ ∧
      ∀ z' ∈ Metric.closedBall y δ, T z' = z' → z' = z := by
  let x : ℕ → ℂ := fun n => T^[n] y
  have hx_ind : ∀ n : ℕ, x n ∈ Metric.closedBall y δ ∧
      ‖x (n + 1) - x n‖ ≤ ‖T y - y‖ * (1 / 2 : ℝ) ^ n ∧
      ‖x n - y‖ ≤ 2 * (1 - (1 / 2 : ℝ) ^ n) * ‖T y - y‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨mem_closedBall_self hδ.le, by simp [x], by simp [x]⟩
    | succ n ih =>
      rcases ih with ⟨hmem, hstep, hdist⟩
      have hdist_next : ‖x (n + 1) - y‖ ≤ 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖T y - y‖ := by
        have htri : ‖x (n + 1) - y‖ ≤ ‖x (n + 1) - x n‖ + ‖x n - y‖ := by
          calc ‖x (n + 1) - y‖ = ‖(x (n + 1) - x n) + (x n - y)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have halg : ‖T y - y‖ * (1 / 2 : ℝ) ^ n + 2 * (1 - (1 / 2 : ℝ) ^ n) * ‖T y - y‖ =
            2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖T y - y‖ := by rw [pow_succ]; ring
        linarith
      have hmem_next : x (n + 1) ∈ Metric.closedBall y δ := by
        rw [mem_closedBall, dist_eq_norm]
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        nlinarith [norm_nonneg (T y - y)]
      have hstep_next : ‖x (n + 2) - x (n + 1)‖ ≤ ‖T y - y‖ * (1 / 2 : ℝ) ^ (n + 1) := by
        have h1 : x (n + 2) = T (x (n + 1)) := Function.iterate_succ_apply' T (n + 1) y
        have h2 : x (n + 1) = T (x n) := Function.iterate_succ_apply' T n y
        have hsub : x (n + 2) - x (n + 1) = T (x (n + 1)) - T (x n) := by rw [h1]; congr 1
        rw [hsub]
        calc ‖T (x (n + 1)) - T (x n)‖ ≤ (1 / 2 : ℝ) * ‖x (n + 1) - x n‖ := hlip _ hmem_next _ hmem
          _ ≤ (1 / 2 : ℝ) * (‖T y - y‖ * (1 / 2 : ℝ) ^ n) := by linarith
          _ = ‖T y - y‖ * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      exact ⟨hmem_next, hstep_next, hdist_next⟩
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric (1 / 2) ‖T y - y‖ (by norm_num) (fun n => by
    rw [dist_eq_norm, norm_sub_rev]; exact (hx_ind n).2.1)
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z ∈ Metric.closedBall y δ :=
    isClosed_closedBall.mem_of_tendsto hz_lim (Eventually.of_forall fun n => (hx_ind n).1)
  have hz_dist : ‖z - y‖ ≤ 2 * ‖T y - y‖ := by
    have hlim_n : Tendsto (fun n => ‖x n - y‖) atTop (𝓝 ‖z - y‖) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto z).comp hz_lim
    refine le_of_tendsto hlim_n (Eventually.of_forall fun n => ?_)
    have h1 := (hx_ind n).2.2
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [norm_nonneg (T y - y)]
  have hz_fix : T z = z := by
    have hlim_next : Tendsto (fun n => x (n + 1)) atTop (𝓝 z) := hz_lim.comp (tendsto_add_atTop_nat 1)
    have hlim_T : Tendsto (fun n => x (n + 1)) atTop (𝓝 (T z)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim (2 * ε) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, show x (n + 1) = T (x n) from Function.iterate_succ_apply' T n y]
      have h1 : ‖T (x n) - T z‖ ≤ (1 / 2 : ℝ) * ‖x n - z‖ := hlip _ (hx_ind n).1 z hz_mem
      have h2 : ‖x n - z‖ < 2 * ε := by simpa [dist_eq_norm] using hN n hn
      linarith
    exact tendsto_nhds_unique hlim_T hlim_next
  refine ⟨z, hz_mem, hz_fix, hz_dist, fun z' hz' hfix' => ?_⟩
  have h1 : ‖z' - z‖ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
    calc ‖z' - z‖ = ‖T z' - T z‖ := by rw [hfix', hz_fix]
      _ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := hlip z' hz' z hz_mem
  have h0 : ‖z' - z‖ = 0 := by linarith [norm_nonneg (z' - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Self-contained Montel compactness theorem on the unit disc `Metric.ball 0 1`:
    if `h : ℕ → ℂ → ℂ` are holomorphic on `ball 0 1` and locally uniformly bounded (`∀ ρ < 1,
    ∃ M, ∀ᶠ m, ∀ z ∈ closedBall 0 ρ, ‖h m z‖ ≤ M`), then `h` has a locally uniformly convergent
    subsequence on `ball 0 1`! -/

lemma hasNoHoles_ball (c : ℂ) {R : ℝ} (hR : 0 < R) : HasNoHoles (Metric.ball c R) := by
  refine ⟨isOpen_ball, ⟨⟨c, mem_ball_self hR⟩, (convex_ball c R).isPreconnected⟩, ?_⟩
  intro W hW_open hW_conn hW_bdd hW_fr z hzW
  have hfr_comp : IsCompact (frontier W) := (hW_bdd.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hfr_ne : (frontier W).Nonempty
  · obtain ⟨wM, hwM_fr, hwM⟩ := hfr_comp.exists_isMaxOn hfr_ne (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    have hlt : ‖wM - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hW_fr hwM_fr
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hW_bdd
      (f := fun u : ℂ => u - c) (differentiable_id.sub (differentiable_const c)).diffContOnCl
      (fun u hu => hwM hu) (subset_closure hzW)
    rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hle hlt
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hfr_ne
    have hW_cl : IsClosed W := by
      rw [← closure_subset_iff_isClosed]
      intro x hx; by_contra hnx
      have hmem : x ∈ frontier W := ⟨hx, fun h => hnx (interior_subset h)⟩
      rw [hfr_ne] at hmem; exact hmem
    have hWuniv : W = univ := (isClopen_iff.mp ⟨hW_cl, hW_open⟩).resolve_left hW_conn.nonempty.ne_empty
    obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall (0 : ℂ)
    have hMnn : 0 ≤ M := le_trans (norm_nonneg z) (mem_closedBall_zero_iff.mp (hM hzW))
    have h1 := mem_closedBall_zero_iff.mp (hM (by rw [hWuniv]; exact mem_univ (((M + 1 : ℝ) : ℂ))))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1; linarith

/-- Every nonvanishing holomorphic function `g` on a disc `ball c R` (`R > 0`) admits a holomorphic
    logarithm `L` with `exp (L z) = g z` on `ball c R` (and prescribed value `w₀` at `z₀` if `exp w₀ = g z₀`). -/

lemma exists_holomorphic_log_on_ball {c z₀ w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hz₀ : z₀ ∈ Metric.ball c R) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball c R))
    (hg_nz : ∀ z ∈ Metric.ball c R, g z ≠ 0) (hw₀ : Complex.exp w₀ = g z₀) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧
      L z₀ = w₀ ∧ ∀ z ∈ Metric.ball c R, Complex.exp (L z) = g z := by
  have hlog_d : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball c R) :=
    (hg_diff.deriv isOpen_ball).div hg_diff hg_nz
  obtain ⟨P, hP⟩ := exists_primitive_of_hasNoHoles (hasNoHoles_ball c hR) hlog_d
  let L : ℂ → ℂ := fun z => P z - P z₀ + w₀
  have hL_d : ∀ z ∈ Metric.ball c R, HasDerivAt L (deriv g z / g z) z := fun z hz => by
    simpa [L] using ((hP z hz).sub_const (P z₀)).add_const w₀
  let q : ℂ → ℂ := fun z => g z * Complex.exp (-L z)
  have hq_d : ∀ z ∈ Metric.ball c R, HasDerivAt q 0 z := fun z hz => by
    have h1 := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (hL_d z hz).neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1
    have hnz := hg_nz z hz; field_simp [hnz]; ring
  have hq_const : ∀ z ∈ Metric.ball c R, q z = 1 := fun z hz => by
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Metric.ball c R := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hconv := (convex_ball c R) hz₀ hz (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      have heq : (1 - t : ℝ) • z₀ + t • z = z₀ + (t : ℂ) * (z - z₀) := by simp [Complex.real_smul]; ring
      rwa [heq] at hconv
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => q (z₀ + (u : ℂ) * (z - z₀))) 0 t := fun t ht => by
      have h1 := hq_d _ (hseg t ht)
      have h2 : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z - z₀)) (z - z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - z₀)).const_add z₀
      simpa [Function.comp_def, zero_mul] using h1.comp t h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
      Complex.ofReal_zero, zero_mul, add_zero] at hftc
    have hqz0 : q z₀ = 1 := by
      dsimp [q, L]; rw [sub_self, zero_add, ← hw₀, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -hftc + hqz0
  refine ⟨L, fun z hz => (hL_d z hz).differentiableAt.differentiableWithinAt, by simp [L], fun z hz => ?_⟩
  have h1 := hq_const z hz
  dsimp [q] at h1
  calc Complex.exp (L z) = (g z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1, one_mul]
    _ = g z * (Complex.exp (-L z) * Complex.exp (L z)) := by ring
    _ = g z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Part 4: Theorem 1.2 Part 1 Main Theorems (`liminf ∂_in u_d(b_d) ≥ 1`, `q ≥ 1`, `d * D_min(d) → 1`) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.2 Part 1 Core (`thm_1_2_subseq_sharp_lower`, eqs. (eq:ud-lower), (eq:hd-upper), (eq:directional-in-ge1)):**
    Along any normalized first-inverse-unit sequence `P_k` (`d_k → ∞`, `d_k * D(P_k) ≤ J`,
    `f_k → g` locally uniformly on `𝔻`, first singular targets `A_k`), let `A, Ω, F, Ψ` be the
    limiting tract from Proposition 4.4 (`prop_4_4_covering_and_tract`). For EVERY fixed
    `δ ∈ (0, 1 / 4)` and EVERY sequence of levels `r_k ∈ (0, 1)` with `r_k → 1`, setting:
    - `b_k := f k ((1 - r_k) * A_k)`
    - `U_k := connectedComponentIn ((P k)⁻¹' ball (A_k k) (r_k k)) (f k ((1 - r_k / 2) * A_k))`
    - `V_k := connectedComponentIn ((P k)⁻¹' ball (A_k k) δ) (Ψ (Real.log (1 / δ) + 1))`
    - `K_k := (criticalCopies (P k)).filter (· ∈ V_k)`
    there exist uniformizing biholomorphisms `ξ_k : U_k ≃ rightHalfPlane` (for large `k`) such that:
    1. `∀ᶠ k, V_k ⊆ U_k`;
    2. `∀ᶠ k, ∀ z ∈ U_k, 2 * (ξ_k k z).re ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / ‖z - b_k k‖ ^ 2`;
    3. `∀ᶠ k, Tendsto (fun z => ((((r_k k : ℂ) * A_k k) / ((P k).eval z - (P k).eval (b_k k))) - (1 / 2 : ℂ)) / ξ_k k z) (𝓝[U_k] (b_k k)) (𝓝 1)`;
    4. **`liminf ∂_in u_k(b_k) ≥ 1`**:
       `∀ ε > 0, ∀ᶠ k, 1 - ε ≤ ((K_k.map (fun c => 2 * (ξ_k k c).re)).sum) * (‖(P k).derivative.eval (b_k k)‖ / r_k k)`;
    5. **Target-concentration reciprocal-square lower bound (`eq:directional-in-ge1`):**
       `∀ ε > 0, ∀ᶠ k, 1 - ε ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) * ((K_k.map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum)`! -/

theorem harnack_tangent_disc_origin {L x h'0 : ℝ} (hL : 0 < L) (hx0 : 0 < x) (hx2L : x < 2 * L)
    {H : ℂ → ℂ} (hH_diff : DifferentiableOn ℂ H (Metric.ball (L : ℂ) L))
    (hH_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < (H s).re)
    (hH0_re : (H 0).re = 0)
    (hH_deriv0 : HasDerivAt (fun t : ℝ => (H (t : ℂ)).re) h'0 0) :
    (1 - x / (2 * L)) * ((H (x : ℂ)).re / x) ≤ h'0 := by
  -- Map `rightHalfPlane → ball (L : ℂ) L` via `ψ(w) = 2 L w / (w + 2 L)`.
  let ψ : ℂ → ℂ := fun w => ((2 * L : ℝ) : ℂ) * w / (w + ((2 * L : ℝ) : ℂ))
  have hψ_den : ∀ w ∈ rightHalfPlane, w + ((2 * L : ℝ) : ℂ) ≠ 0 := fun w hw h0 => by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hw_pos : 0 < w.re := hw
    linarith
  have hψ_maps : MapsTo ψ rightHalfPlane (Metric.ball (L : ℂ) L) := by
    intro w hw
    have hw_pos : 0 < w.re := hw
    have hden := hψ_den w hw
    rw [mem_ball, dist_eq_norm]
    have hsub : ψ w - (L : ℂ) = (L : ℂ) * ((w - ((2 * L : ℝ) : ℂ)) / (w + ((2 * L : ℝ) : ℂ))) := by
      dsimp [ψ]; field_simp [hden]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, norm_div]
    have hlt : ‖w - ((2 * L : ℝ) : ℂ)‖ < ‖w + ((2 * L : ℝ) : ℂ)‖ := by
      have hsq : ‖w + ((2 * L : ℝ) : ℂ)‖ ^ 2 - ‖w - ((2 * L : ℝ) : ℂ)‖ ^ 2 = 8 * L * w.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]
        ring
      have hpos : 0 < 8 * L * w.re := by positivity
      nlinarith [norm_nonneg (w + ((2 * L : ℝ) : ℂ)), norm_nonneg (w - ((2 * L : ℝ) : ℂ))]
    have hdiv_lt : ‖w - ((2 * L : ℝ) : ℂ)‖ / ‖w + ((2 * L : ℝ) : ℂ)‖ < 1 :=
      (div_lt_one (norm_pos_iff.mpr hden)).mpr hlt
    nlinarith
  have hψ_diff : DifferentiableOn ℂ ψ rightHalfPlane :=
    ((differentiableOn_const _).mul differentiableOn_id).div
      (differentiableOn_id.add (differentiableOn_const _)) hψ_den
  let G : ℂ → ℂ := H ∘ ψ
  have hG_diff : DifferentiableOn ℂ G rightHalfPlane := hH_diff.comp hψ_diff hψ_maps
  have hG_rhp : ∀ w ∈ rightHalfPlane, 0 < (G w).re := fun w hw => hH_pos _ (hψ_maps hw)
  -- Set `w₂ := x / (1 - x / (2 * L)) > 0`; then `ψ w₂ = x`!
  have h1mx : 0 < 1 - x / (2 * L) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hx2L
  set w₂ : ℝ := x / (1 - x / (2 * L))
  have hw₂_pos : 0 < w₂ := div_pos hx0 h1mx
  have hψ_w₂ : ψ (w₂ : ℂ) = (x : ℂ) := by
    dsimp [ψ, w₂]
    have hden_r : x / (1 - x / (2 * L)) + 2 * L ≠ 0 := by positivity
    have hden_c : ((x / (1 - x / (2 * L)) : ℝ) : ℂ) + ((2 * L : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hden_r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1
    field_simp [h1mx.ne', hL.ne']
    ring
  -- For every `ε ∈ (0, w₂)`, apply `schwarz_pick_rhp` + `abs_re_sub_div_add_le_rhp_cayley` to `(w₂, ε)`!
  have hineq_eps : ∀ ε : ℝ, 0 < ε → ε < w₂ →
      (H (x : ℂ)).re / w₂ ≤ (G (ε : ℂ)).re / ε := by
    intro ε hε0 hεw
    have hsp := schwarz_pick_rhp hG_diff hG_rhp (z := (w₂ : ℂ)) (w := (ε : ℂ))
      (by simpa [rightHalfPlane] using hw₂_pos) (by simpa [rightHalfPlane] using hε0)
    have hlow := abs_re_sub_div_add_le_rhp_cayley
      (hG_rhp (w₂ : ℂ) (by simpa [rightHalfPlane] using hw₂_pos))
      (hG_rhp (ε : ℂ) (by simpa [rightHalfPlane] using hε0))
    have hcomb := hlow.trans hsp
    have hrhs_eq : ‖((w₂ : ℂ) - (ε : ℂ)) / ((w₂ : ℂ) + star (ε : ℂ))‖ = (w₂ - ε) / (w₂ + ε) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_add,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
    rw [hrhs_eq] at hcomb
    have hg1 := hG_rhp (w₂ : ℂ) (by simpa [rightHalfPlane] using hw₂_pos)
    have hg2 := hG_rhp (ε : ℂ) (by simpa [rightHalfPlane] using hε0)
    have hsub_le : ((G (w₂ : ℂ)).re - (G (ε : ℂ)).re) / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) ≤
        (w₂ - ε) / (w₂ + ε) := by
      have h1 : ((G (w₂ : ℂ)).re - (G (ε : ℂ)).re) / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) ≤
          |(G (w₂ : ℂ)).re - (G (ε : ℂ)).re| / ((G (w₂ : ℂ)).re + (G (ε : ℂ)).re) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hg1, hg2])
      exact h1.trans hcomb
    have hcross := (div_le_div_iff₀ (by linarith) (by linarith)).mp hsub_le
    have hG_w2 : G (w₂ : ℂ) = H (x : ℂ) := by dsimp [G]; rw [hψ_w₂]
    rw [hG_w2] at hcross
    rw [div_le_div_iff₀ hw₂_pos hε0]
    nlinarith
  -- Compute `lim_{ε ↓ 0} (G ε).re / ε = h'0` (since `ψ'(0) = 1`)!
  have hψ_real : ∀ ε : ℝ, 0 < ε → ψ (ε : ℂ) = ((2 * L * ε / (ε + 2 * L) : ℝ) : ℂ) := fun ε _ => by
    dsimp [ψ]; rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div]
  have hG_deriv0 : HasDerivAt (fun ε : ℝ => (H ((2 * L * ε / (ε + 2 * L) : ℝ) : ℂ)).re) h'0 0 := by
    have hφ : HasDerivAt (fun ε : ℝ => 2 * L * ε / (ε + 2 * L)) 1 0 := by
      have hnum : HasDerivAt (fun ε : ℝ => 2 * L * ε) (2 * L) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * L)
      have hden : HasDerivAt (fun ε : ℝ => ε + 2 * L) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (2 * L)
      have hq := hnum.div hden (by linarith)
      convert hq using 1; field_simp [hL.ne']; ring
    have hφ0 : (fun ε : ℝ => 2 * L * ε / (ε + 2 * L)) 0 = 0 := by simp
    have hcomp := (hφ0 ▸ hH_deriv0).comp (0 : ℝ) hφ
    simpa [Function.comp_def, mul_one] using hcomp
  have hslope_lim : Tendsto (fun ε : ℝ => (G (ε : ℂ)).re / ε) (𝓝[>] 0) (𝓝 h'0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv0).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := Set.mem_Ioi.mp hε
    simp [G, hψ_real ε hεp, hH0_re, div_eq_inv_mul]
  have hfinal : (H (x : ℂ)).re / w₂ ≤ h'0 :=
    ge_of_tendsto hslope_lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hw₂_pos) fun ε hε => hineq_eps ε hε.1 hε.2)
  have hrew : (1 - x / (2 * L)) * ((H (x : ℂ)).re / x) = (H (x : ℂ)).re / w₂ := by
    dsimp [w₂]; field_simp [hx0.ne', h1mx.ne']
  linarith

end DualSmale.Proofs
end

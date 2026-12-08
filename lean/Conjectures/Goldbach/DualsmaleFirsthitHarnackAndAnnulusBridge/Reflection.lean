import Mathlib

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This adaptation selects dependencies, reorganizes declarations and supports version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

private lemma harmonic_le_zero_of_boundary {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ w ∈ frontier Ω, u w ≤ 0) :
    ∀ w ∈ Ω, u w ≤ 0 := by
  intro w₀ hw₀
  by_contra hpos
  push Not at hpos
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨zmax, hzmax_cl, hzmax_max⟩ :=
    hcl_comp.exists_isMaxOn ⟨w₀, subset_closure hw₀⟩ hu_cont
  set M : ℝ := u zmax
  have hM_pos : 0 < M := lt_of_lt_of_le hpos (hzmax_max (subset_closure hw₀))
  have hzmax_in : zmax ∈ Ω := by
    by_contra hnot
    have hfront : zmax ∈ frontier Ω := ⟨hzmax_cl, by rwa [hΩ_open.interior_eq]⟩
    linarith [hu_bdry zmax hfront]
  set C : Set ℂ := connectedComponentIn Ω zmax
  have hC_open : IsOpen C := hΩ_open.connectedComponentIn
  have hC_conn : IsConnected C := ⟨⟨zmax, mem_connectedComponentIn hzmax_in⟩, isPreconnected_connectedComponentIn⟩
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω zmax
  -- `{z ∈ C | u z = M}` is both open and closed in `C`, hence equals `C`!
  have hS_open : IsOpen {z ∈ C | u z = M} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzC, huz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_open z hzC
    have hharm_ball : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
      hu_harm.mono (hball.trans hC_sub)
    obtain ⟨F, hF_an, hF_re⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm_ball
    have hmax_exp : IsMaxOn (norm ∘ fun w => Complex.exp (F w)) (Metric.ball z r) z := by
      intro w hw
      show ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
      have hw' : (F w).re = u w := hF_re hw
      have hz' : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
      rw [Complex.norm_exp, Complex.norm_exp, hw', hz', huz]
      exact Real.exp_le_exp.mpr (hzmax_max (subset_closure (hC_sub (hball hw))))
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball z r).isPreconnected Metric.isOpen_ball
      (hF_an.cexp.differentiableOn) (Metric.mem_ball_self hr) hmax_exp
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) (fun w hw => ⟨hball hw, ?_⟩)
    have h1 := congr_arg (fun c : ℂ => Real.log ‖c‖) (hconst hw)
    simp only [Function.const_apply, Complex.norm_exp, Real.log_exp, hF_re hw, hF_re (Metric.mem_ball_self hr), huz] at h1
    exact h1
  have hS_compl_open : IsOpen {z ∈ C | u z ≠ M} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzC, huz⟩
    have hc : ContinuousAt u z := (hu_cont z (subset_closure (hC_sub hzC))).continuousAt
      (Filter.mem_of_superset (hΩ_open.mem_nhds (hC_sub hzC)) subset_closure)
    exact Filter.inter_mem (hC_open.mem_nhds hzC) (hc.eventually_ne huz)
  have hC_const : ∀ z ∈ C, u z = M := by
    intro z hzC
    by_contra hne
    have hcov : C ⊆ {w ∈ C | u w = M} ∪ {w ∈ C | u w ≠ M} := fun w hw => by
      by_cases h : u w = M <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
    rcases hC_conn.isPreconnected _ _ hS_open hS_compl_open hcov
        ⟨zmax, mem_connectedComponentIn hzmax_in, mem_connectedComponentIn hzmax_in, rfl⟩
        ⟨z, hzC, hzC, hne⟩ with ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact h2 h1
  -- `frontier C` is nonempty (since `C` is nonempty and bounded in `ℂ`) and contained in `frontier Ω`!
  have hC_bdd : Bornology.IsBounded C := hΩ_bdd.subset hC_sub
  have hfront_ne : (frontier C).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen C :=
      ⟨isClosed_of_closure_subset (fun x hx => by
        by_contra hnot
        have hxf : x ∈ frontier C := ⟨hx, fun hi => hnot (interior_subset hi)⟩
        rw [hempty] at hxf; exact hxf), hC_open⟩
    have hC_univ : C = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hC_conn.nonempty.ne_empty
    obtain ⟨R, hR⟩ := hC_bdd.subset_closedBall (0 : ℂ)
    have hbig : ((max R 0 + 1 : ℝ) : ℂ) ∈ C := by rw [hC_univ]; trivial
    have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hbig
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left R 0]
  obtain ⟨b, hb_front⟩ := hfront_ne
  have hb_clΩ : b ∈ closure Ω := closure_mono hC_sub hb_front.1
  have hb_notin_Ω : b ∉ Ω := by
    intro hbΩ
    -- If `b ∈ Ω`, then a small ball around `b` lies in `Ω` and meets `C`, so `b ∈ C = interior C`, contradicting `b ∈ frontier C`!
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open b hbΩ
    obtain ⟨y, hyC, hy_dist⟩ := Metric.mem_closure_iff.mp hb_front.1 r hr
    have hy_ball : y ∈ Metric.ball b r := by rw [Metric.mem_ball, dist_comm]; exact hy_dist
    have hball_conn : IsPreconnected (Metric.ball b r) := (convex_ball b r).isPreconnected
    have hU_conn : IsPreconnected (C ∪ Metric.ball b r) :=
      hC_conn.isPreconnected.union y hyC hy_ball hball_conn
    have hbC : b ∈ C :=
      hU_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hzmax_in))
        (union_subset hC_sub hball) (Or.inr (Metric.mem_ball_self hr))
    exact hb_front.2 (by rwa [hC_open.interior_eq])
  have hb_frontΩ : b ∈ frontier Ω := ⟨hb_clΩ, by rwa [hΩ_open.interior_eq]⟩
  have hub_eq : u b = M := by
    have hlim : Tendsto u (𝓝[C] b) (𝓝 (u b)) :=
      (hu_cont b hb_clΩ).mono_left (nhdsWithin_mono b (hC_sub.trans subset_closure))
    have : (𝓝[C] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_front.1
    have hconst_lim : Tendsto u (𝓝[C] b) (𝓝 M) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => (hC_const z hz).symm))
    exact tendsto_nhds_unique hlim hconst_lim
  linarith [hu_bdry b hb_frontΩ]

set_option maxHeartbeats 1500000 in
lemma odd_reflection_radial_deriv_eq_semicircle_integral {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}))
    (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_zero : ∀ y : ℝ, |y| ≤ η → h ((y : ℂ) * Complex.I) = 0) :
    Tendsto (fun t : ℝ => h (t : ℂ) / t) (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  have htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η → htilde (-star u) = -htilde u := by
    intro u hu
    dsimp [htilde]
    rcases lt_trichotomy u.re 0 with hlt | heq | hgt
    · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr hlt), neg_neg]
    · set y : ℝ := u.im
      have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u) hu
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith), hneg_im, hu_im, hh_zero y hle, neg_zero]
    · rw [ite_eq_right (by linarith), ite_eq_left (le_of_lt hgt)]
      have hinv : -(starRingEnd ℂ) (-(starRingEnd ℂ) u) = u := by simp
      rw [hinv]
  have htilde_cont : ContinuousOn htilde (Metric.closedBall 0 η) := by
    have hleft_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re}) :=
      Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
    have hright_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | u.re ≤ 0}) :=
      Metric.isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)
    have hright_cont : ContinuousOn (fun u => -h (-star u)) (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine (hh_cont.comp (Complex.continuous_conj.neg).continuousOn ?_).neg
      intro u hu
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1, ?_⟩
      change 0 ≤ (-star u).re
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      have hu2 : u.re ≤ 0 := hu.2
      linarith
    have hcov : Metric.closedBall (0 : ℂ) η =
        (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) ∪ (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      ext u; constructor
      · intro hu; rcases le_total 0 u.re with h1 | h2 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h2⟩]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have h1 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) :=
      hh_cont.congr (fun u hu => by dsimp [htilde]; rw [ite_eq_left (show 0 ≤ u.re from hu.2)])
    have h2 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine hright_cont.congr (fun u hu => ?_)
      dsimp [htilde]
      split_ifs with h0
      · have hre0 : u.re = 0 := le_antisymm hu.2 h0
        set y : ℝ := u.im
        have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1)
        rw [hneg_im, hu_im, hh_zero y hle, neg_zero]
      · rfl
    rw [hcov]
    exact h1.union_of_isClosed h2 hleft_cl hright_cl
  -- Poisson integral `P(u)` of `htilde` on `ball 0 η`
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have htilde_ci : CircleIntegrable (fun z : ℂ => (htilde z : ℂ)) 0 η :=
    (Complex.continuous_ofReal.comp_continuousOn
      (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball 0 η) := by
    let F : ℂ → ℂ := fun u =>
      Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 η) :=
      (differentiableOn_circleAverage_herglotzRieszKernel_smul htilde_ci).mono (fun w hw => by
        rw [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right, abs_of_pos hη]
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact ne_of_lt hw)
    have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 η) := hF_diff.analyticOnNhd Metric.isOpen_ball
    intro u hu
    have hev : P =ᶠ[𝓝 u] fun w => (F w).re := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (fun w hw => ?_)
      dsimp only [P, F]
      rw [ite_eq_left hw, re_circleAverage_herglotzRieszKernel_smul
        ((htilde_cont.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hη))
        (by rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hη]; rw [Metric.mem_ball, dist_zero_right] at hw; exact ne_of_lt hw)]
      refine Real.circleAverage_congr_sphere (fun z _ => ?_)
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hF_an u hu).harmonicAt_re
  -- Symmetry `P (-star u) = -P u` on `ball 0 η`, hence `P (i y) = 0` for `|y| < η`
  have hP_odd : ∀ u ∈ Metric.ball (0 : ℂ) η, P (-star u) = -P u := by
    intro u hu
    have hu_neg : -(starRingEnd ℂ) u ∈ Metric.ball (0 : ℂ) η := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [P]
    rw [ite_eq_left hu_neg, ite_eq_left hu]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    -- Change of variables `θ ↦ π - θ` on `[0, 2π]` sends `circleMap 0 η θ ↦ -star (circleMap 0 η θ)`!
    have hper : Function.Periodic
        (fun θ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by
        simp only [circleMap, h1]
      dsimp only; rw [hcm]
    have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η (Real.pi - θ)) * htilde (circleMap 0 η (Real.pi - θ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η φ) * htilde (circleMap 0 η φ)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      have h2 : Real.pi - 2 * Real.pi = -Real.pi := by ring
      have h3 : Real.pi - 0 = Real.pi := by ring
      rw [h2, h3] at h1
      have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h5 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h6 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h5, h6] at h4
      linarith [h1, h4]
    simp only [Complex.star_def] at href
    rw [href]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
      simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
      rw [hexp]; ring
    have hcm_norm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    rw [hcm_ref, htilde_odd (circleMap 0 η θ) (le_of_eq hcm_norm)]
    have hpk : poissonKernel 0 (-star u) (-star (circleMap 0 η θ)) = poissonKernel 0 u (circleMap 0 η θ) := by
      simp only [poissonKernel_def, sub_zero, norm_neg, norm_star]
      have hsub : -star (circleMap 0 η θ) - -star u = -star (circleMap 0 η θ - u) := by
        simp; ring
      rw [hsub, norm_neg, norm_star]
    simp only [Complex.star_def] at hpk ⊢
    rw [hpk]; ring
  have hP_imag_zero : ∀ y : ℝ, |y| < η → P ((y : ℂ) * Complex.I) = 0 := by
    intro y hy
    have hmem : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hy
    have hself : -star ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    have h1 := hP_odd ((y : ℂ) * Complex.I) hmem
    rw [hself] at h1
    linarith
  -- Boundary continuity of `P` on `closedBall 0 η`: standard approximate-identity estimate for `poissonKernel`
  have hP_cont : ContinuousOn P (Metric.closedBall 0 η) := by
    intro ζ hζ
    by_cases hζ_in : ζ ∈ Metric.ball (0 : ℂ) η
    · exact ((hP_harm ζ hζ_in).1.continuousAt).continuousWithinAt
    · have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ_in
        rw [Metric.mem_sphere, dist_zero_right]; linarith
      have hPζ : P ζ = htilde ζ := by dsimp [P]; rw [ite_eq_right hζ_in]
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
      have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
        le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
      rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (htilde_cont ζ hζ) (ε / 2) (half_pos hε)
      have hδ_rad : 0 < min (δ / 2) (ε * (δ / 2) ^ 2 / (16 * η * max M 1)) := by
        refine lt_min (half_pos hδ) (div_pos (by positivity) ?_)
        have : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        positivity
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hδ_rad)) ?_
      rintro u ⟨hu_cb, hu_near⟩
      by_cases hu_ball : u ∈ Metric.ball (0 : ℂ) η
      · have hpk_cont : ContinuousOn (poissonKernel 0 u) (Metric.sphere 0 η) := by
          have heq : poissonKernel 0 u = fun z => (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 := by
            ext z; simp [poissonKernel_def]
          rw [heq]
          refine ((continuousOn_id.norm.pow 2).sub continuousOn_const).div
            ((continuousOn_id.sub continuousOn_const).norm.pow 2) (fun z hz => ?_)
          have hzu : z - u ≠ 0 := by
            intro h0
            have h1 : z = u := sub_eq_zero.mp h0
            rw [Metric.mem_sphere, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            rw [h1] at hz; linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzu)
        have hpk_one : Real.circleAverage (poissonKernel 0 u) 0 η = 1 := by
          have h1 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
            (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := η) (InnerProductSpace.harmonicOnNhd_const 1) hu_ball
          have heq : (poissonKernel 0 u • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 u := funext fun _ => mul_one _
          rw [heq] at h1
          exact h1
        have hdiff : P u - htilde ζ =
            Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η := by
          dsimp [P]; rw [ite_eq_left hu_ball]
          have hci1 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde z) 0 η :=
            (hpk_cont.mul (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
          have hci2 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde ζ) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have hsub : Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η =
              Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η -
                Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η := by
            have heq : (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) =
                (fun z => poissonKernel 0 u z * htilde z) - (fun z => poissonKernel 0 u z * htilde ζ) := by
              ext z; simp [mul_sub]
            rw [heq, Real.circleAverage_sub hci1 hci2]
          have hconst : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η = htilde ζ := by
            have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η =
                Real.circleAverage (poissonKernel 0 u) 0 η * htilde ζ := by
              simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]
              ring
            rw [h1, hpk_one, one_mul]
          change Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η - htilde ζ = _
          linarith [hsub, hconst]
        rw [Real.dist_eq, hdiff]
        have hu_norm_lt : ‖u‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hu_dist_δ : ‖u - ζ‖ < δ / 2 := by
          have := Metric.ball_subset_ball (min_le_left _ _) hu_near
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have hu_dist_eps : ‖u - ζ‖ < ε * (δ / 2) ^ 2 / (16 * η * max M 1) := by
          have := Metric.ball_subset_ball (min_le_right _ _) hu_near
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) η,
            |poissonKernel 0 u z * (htilde z - htilde ζ)| ≤
              poissonKernel 0 u z * (ε / 2) + (ε / 4) := by
          intro z hz
          have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hpk_nn : 0 ≤ poissonKernel 0 u z := by
            simp only [poissonKernel_def, sub_zero, hz_norm]
            exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
          rw [abs_mul, abs_of_nonneg hpk_nn]
          by_cases hclose : dist z ζ < δ
          · have hlt := hδ_cont (Metric.sphere_subset_closedBall hz) hclose
            rw [Real.dist_eq] at hlt
            have h1 : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ poissonKernel 0 u z * (ε / 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) hpk_nn
            linarith
          · push Not at hclose
            have hzu_ge : δ / 2 ≤ ‖z - u‖ := by
              rw [dist_eq_norm] at hclose
              have htri : ‖z - ζ‖ ≤ ‖z - u‖ + ‖u - ζ‖ := by
                calc ‖z - ζ‖ = ‖(z - u) + (u - ζ)‖ := by ring_nf
                  _ ≤ ‖z - u‖ + ‖u - ζ‖ := norm_add_le _ _
              linarith
            have hpk_small : poissonKernel 0 u z ≤ 2 * η * ‖u - ζ‖ / (δ / 2) ^ 2 := by
              simp only [poissonKernel_def, sub_zero, hz_norm]
              have hnum : η ^ 2 - ‖u‖ ^ 2 ≤ 2 * η * ‖u - ζ‖ := by
                have h1 : η - ‖u‖ ≤ ‖u - ζ‖ := by
                  have := norm_sub_norm_le ζ u
                  rw [show ‖ζ‖ = η by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph, norm_sub_rev] at this
                  exact this
                nlinarith [norm_nonneg u, hη]
              exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ))
                (pow_le_pow_left₀ (le_of_lt (half_pos hδ)) hzu_ge 2)
            have hdiff_le : |htilde z - htilde ζ| ≤ 2 * max M 1 := by
              have h1 := hM_bound z (Metric.sphere_subset_closedBall hz)
              have h2 := hM_bound ζ hζ
              have := abs_sub (htilde z) (htilde ζ)
              linarith
            have hprod_le : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ ε / 4 := by
              have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              have hlt1 := (lt_div_iff₀ (by positivity : 0 < 16 * η * max M 1)).mp hu_dist_eps
              calc
                poissonKernel 0 u z * |htilde z - htilde ζ|
                    ≤ (2 * η * ‖u - ζ‖ / (δ / 2) ^ 2) * (2 * max M 1) :=
                      mul_le_mul hpk_small hdiff_le (abs_nonneg _) (by positivity)
                _ = (4 * η * max M 1 * ‖u - ζ‖) / (δ / 2) ^ 2 := by ring
                _ ≤ ε / 4 := by
                      rw [div_le_div_iff₀ (sq_pos_of_pos (half_pos hδ)) (by norm_num : (0 : ℝ) < 4)]
                      linarith
            linarith [mul_nonneg hpk_nn (le_of_lt (half_pos hε))]
        have havg_le : |Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η| ≤
            Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + (ε / 4)) 0 η := by
          simp only [Real.circleAverage, smul_eq_mul]
          have h2pi : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
          rw [abs_mul, abs_of_pos h2pi]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt h2pi)
          refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by positivity)) ?_
          have hc : Continuous (fun θ : ℝ => circleMap 0 η θ) := by fun_prop
          have hcm_sph : ∀ θ : ℝ, circleMap 0 η θ ∈ Metric.sphere (0 : ℂ) η := fun θ => by simp [abs_of_pos hη]
          have hpk_c : Continuous (fun θ : ℝ => poissonKernel 0 u (circleMap 0 η θ)) :=
            hpk_cont.comp_continuous hc hcm_sph
          have hh_c : Continuous (fun θ : ℝ => htilde (circleMap 0 η θ)) :=
            (htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous hc hcm_sph
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hpk_c.mul (hh_c.sub continuous_const)).abs.intervalIntegrable _ _)
            (((hpk_c.mul continuous_const).add continuous_const).intervalIntegrable _ _)
            (fun θ _ => hptwise _ (hcm_sph θ))
        have havg_val : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + (ε / 4)) 0 η =
            ε / 2 + ε / 4 := by
          have hci_pk : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2)) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          change Real.circleAverage ((fun z => poissonKernel 0 u z * (ε / 2)) + fun _ => ε / 4) 0 η = _
          rw [Real.circleAverage_add hci_pk (circleIntegrable_const (ε / 4) 0 η)]
          have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2)) 0 η =
              Real.circleAverage (poissonKernel 0 u) 0 η * (ε / 2) := by
            simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
          rw [h1, hpk_one, one_mul, Real.circleAverage_const]
        linarith [havg_le, havg_val]
      · have hPu : P u = htilde u := by dsimp [P]; rw [ite_eq_right hu_ball]
        rw [hPu]
        have hu_δ : dist u ζ < δ := lt_trans (lt_of_lt_of_le (Metric.mem_ball.mp hu_near) (min_le_left _ _)) (half_lt_self hδ)
        exact lt_trans (hδ_cont hu_cb hu_δ) (half_lt_self hε)
  -- Identify `P = h` on the half-disc `Ω_+ = ball 0 η ∩ {Re u > 0}` by `harmonic_le_zero_of_boundary`!
  set Ωp : Set ℂ := Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}
  have hΩp_open : IsOpen Ωp := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hΩp_bdd : Bornology.IsBounded Ωp := Metric.isBounded_ball.subset inter_subset_left
  have hcl_sub : closure Ωp ⊆ Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re} :=
    closure_minimal (fun u hu => ⟨Metric.ball_subset_closedBall hu.1, le_of_lt (show 0 < u.re from hu.2)⟩)
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
  have hfront_eq : ∀ w ∈ frontier Ωp, P w = h w := by
    intro w hw
    have hw_cl := hcl_sub hw.1
    by_cases hw_ball : w ∈ Metric.ball (0 : ℂ) η
    · have hw_re0 : w.re = 0 := by
        have hnot_pos : ¬ 0 < w.re := fun hpos => hw.2 (by rw [hΩp_open.interior_eq]; exact ⟨hw_ball, hpos⟩)
        have hw2 : 0 ≤ w.re := hw_cl.2
        linarith
      have hw_im : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw_re0]
      have hw_im_lt : |w.im| < η := by
        have := Complex.abs_im_le_norm w
        rw [Metric.mem_ball, dist_zero_right] at hw_ball; linarith
      rw [hw_im, hP_imag_zero w.im hw_im_lt, hh_zero w.im (le_of_lt hw_im_lt)]
    · dsimp [P]; rw [ite_eq_right hw_ball]; dsimp [htilde]; rw [ite_eq_left (show 0 ≤ w.re from hw_cl.2)]
  have hP_eq_h : ∀ u ∈ Ωp, P u = h u := by
    have h1 := harmonic_le_zero_of_boundary hΩp_open hΩp_bdd
      ((hP_harm.mono inter_subset_left).sub hh_harm)
      ((hP_cont.mono (hcl_sub.trans inter_subset_left)).sub (hh_cont.mono hcl_sub))
      (fun w hw => by simp [hfront_eq w hw])
    have h2 := harmonic_le_zero_of_boundary hΩp_open hΩp_bdd
      (hh_harm.sub (hP_harm.mono inter_subset_left))
      ((hh_cont.mono hcl_sub).sub (hP_cont.mono (hcl_sub.trans inter_subset_left)))
      (fun w hw => by simp [hfront_eq w hw])
    intro u hu
    have ha := h1 u hu
    have hb := h2 u hu
    simp only [Pi.sub_apply] at ha hb
    linarith
  -- Compute radial derivative `h t / t = P t / t` as `t ↓ 0` directly from `poissonKernel`!
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      h (t : ℂ) / t = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
          htilde (circleMap 0 η θ) := by
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    have ht_mem : (t : ℂ) ∈ Ωp := by
      refine ⟨?_, by simp [ht.1]⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    rw [← hP_eq_h (t : ℂ) ht_mem]
    have hP0 : P 0 = 0 := by simpa using hP_imag_zero 0 (by simpa using hη)
    have hP0_avg : Real.circleAverage htilde 0 η = 0 := by
      have h1 : P 0 = Real.circleAverage (poissonKernel 0 0 • htilde) 0 η := by
        dsimp [P]; rw [ite_eq_left (Metric.mem_ball_self hη)]
      rw [hP0] at h1
      have hpk0 : ∀ z ∈ Metric.sphere (0 : ℂ) η, poissonKernel 0 0 z = 1 := fun z hz => by
        have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simp [poissonKernel_def, hz_norm, ne_of_gt hη]
      have hcongr := Real.circleAverage_congr_sphere (c := 0) (R := η)
        (f₁ := poissonKernel 0 0 • htilde) (f₂ := htilde) (fun z hz => by
          rw [abs_of_pos hη] at hz; simp [hpk0 z hz])
      rw [hcongr] at h1
      exact h1.symm
    dsimp [P]; rw [ite_eq_left ht_mem.1]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply] at hP0_avg ⊢
    have hsub_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), htilde (circleMap 0 η θ) = 0 := by
      have h2pi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      exact (mul_eq_zero.mp hP0_avg).resolve_left h2pi
    have hci1 : IntervalIntegrable (fun θ : ℝ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ))
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 η θ) := by fun_prop
      have hpk_c : Continuous (fun θ : ℝ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) := by
        simp only [poissonKernel_def, sub_zero]
        refine ((hc.norm.pow 2).sub continuous_const).div ((hc.sub continuous_const).norm.pow 2) (fun θ => ?_)
        have hne : circleMap 0 η θ - (t : ℂ) ≠ 0 := by
          intro h0
          have h1 : ‖circleMap 0 η θ‖ = ‖(t : ℂ)‖ := congr_arg norm (sub_eq_zero.mp h0)
          simp [abs_of_pos hη, Real.norm_of_nonneg (le_of_lt ht.1)] at h1; linarith [ht.2]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact hpk_c.mul ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous hc (fun θ => by simp [abs_of_pos hη]))
    have hci2 : IntervalIntegrable (fun θ : ℝ => htilde (circleMap 0 η θ)) volume 0 (2 * Real.pi) :=
      ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
        (fun θ => by simp [abs_of_pos hη])).intervalIntegrable _ _
    have hrew : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) / t =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 η θ) - 1) / t) * htilde (circleMap 0 η θ) := by
      have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernel 0 (t : ℂ) (circleMap 0 η θ) - 1) * htilde (circleMap 0 η θ) := by
        have h2 := intervalIntegral.integral_sub hci1 hci2
        rw [hsub_int, sub_zero] at h2
        rw [← h2]
        refine intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [h1, mul_div_assoc, ← intervalIntegral.integral_div]
      congr 1
      refine intervalIntegral.integral_congr (fun θ _ => by ring)
    rw [hrew]
    congr 1
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    congr 1
    have hnorm_cm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    have hnorm_t : ‖(t : ℂ)‖ = t := by simp [Real.norm_of_nonneg (le_of_lt ht.1)]
    have hden_eq : ‖circleMap 0 η θ - (t : ℂ)‖ ^ 2 = η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hden_pos : 0 < η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
      have ht1 : 0 < t := ht.1
      have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
        mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
      have hsq : 0 < (η - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht.2)
      linarith
    simp only [poissonKernel_def, sub_zero, hnorm_cm, hnorm_t, hden_eq]
    rw [div_sub_one (ne_of_gt hden_pos), div_div,
      div_eq_div_iff (mul_ne_zero (ne_of_gt hden_pos) (ne_of_gt ht.1)) (ne_of_gt hden_pos)]
    ring
  -- Pass `t ↓ 0` via dominated convergence on `[0, 2π]`!
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
  have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
    le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
  have htend_full :
      Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
            htilde (circleMap 0 η θ))
        (𝓝[>] 0)
        (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.cos θ / η) * htilde (circleMap 0 η θ))) := by
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (4 * η / (η / 2) ^ 2) * max M 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
      have hden_ne : ∀ θ : ℝ, η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 ≠ 0 := fun θ =>
        ne_of_gt (by
          have ht1 : 0 < t := ht.1
          have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
            mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
          have hsq : 0 < (η - t) ^ 2 := sq_pos_of_pos (by linarith [ht.2, hη])
          linarith)
      have hc1 : Continuous (fun θ : ℝ => (2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) :=
        ((continuous_const.mul Real.continuous_cos).sub continuous_const).div
          ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const) hden_ne
      have hc2 : Continuous (fun θ : ℝ => htilde (circleMap 0 η θ)) :=
        (htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
          (fun θ => by simp [abs_of_pos hη])
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
      refine Filter.Eventually.of_forall (fun θ _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div]
      have hnum : |2 * η * Real.cos θ - 2 * t| ≤ 4 * η := by
        have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have h2 : |2 * η * Real.cos θ| ≤ 2 * η := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * η)]; nlinarith
        have ht1 : 0 < t := ht.1
        have h3 : |2 * t| ≤ 2 * η := by rw [abs_of_pos (by positivity : 0 < 2 * t)]; linarith [ht.2]
        linarith [abs_sub (2 * η * Real.cos θ) (2 * t)]
      have hden : (η / 2) ^ 2 ≤ η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
        have ht1 : 0 < t := ht.1
        have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
          mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
        nlinarith [ht.1, ht.2, hη]
      have hht : |htilde (circleMap 0 η θ)| ≤ max M 1 :=
        hM_bound _ (Metric.sphere_subset_closedBall (by simp [abs_of_pos hη]))
      have hdiv : |2 * η * Real.cos θ - 2 * t| / |η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2| ≤
          4 * η / (η / 2) ^ 2 := by
        rw [abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos (half_pos hη)) hden)]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hη)) hden
      exact mul_le_mul hdiv hht (abs_nonneg _) (by positivity)
    · refine Filter.Eventually.of_forall (fun θ _ => ?_)
      have hc : ContinuousAt (fun t : ℝ =>
          ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
            htilde (circleMap 0 η θ)) 0 := by
        have hn : Continuous (fun t : ℝ => 2 * η * Real.cos θ - 2 * t) := by fun_prop
        have hd : Continuous (fun t : ℝ => η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2) := by fun_prop
        have hne : η ^ 2 - 2 * (0 : ℝ) * η * Real.cos θ + 0 ^ 2 ≠ 0 := by
          simp [ne_of_gt hη]
        exact (hn.continuousAt.div hd.continuousAt hne).mul continuousAt_const
      have hval : ((2 * η * Real.cos θ - 2 * (0 : ℝ)) / (η ^ 2 - 2 * 0 * η * Real.cos θ + 0 ^ 2)) *
          htilde (circleMap 0 η θ) = (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) := by
        field_simp [ne_of_gt hη]; ring
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hval] at ht
  -- Simplify `(2π)⁻¹ ∫_0^{2π} (2 cos θ / η) htilde(η e^{iθ}) dθ = (2 / (π η)) ∫_{-π/2}^{π/2} cos θ h(η e^{iθ}) dθ`!
  have hsemi :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
      (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hper : Function.Periodic (fun θ : ℝ => (2 * Real.cos θ / η) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      dsimp only
      rw [circleMap, circleMap, h1, Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    have hlim1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    have hlim2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [hlim1, hlim2] at hshift
    rw [← hshift]
    have hcont_fn : Continuous (fun θ : ℝ => (2 * Real.cos θ / η) * htilde (circleMap 0 η θ)) :=
      ((continuous_const.mul Real.continuous_cos).div_const η).mul
        ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
          (fun θ => by simp [abs_of_pos hη]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_fn.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
      (hcont_fn.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
    -- Second half `[π/2, 3π/2]` equals first half `[-π/2, π/2]` under `θ ↦ π - θ`!
    have hhalf2 :
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => (2 * Real.cos φ / η) * htilde (circleMap 0 η φ)) Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hb : Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 := by ring
      rw [ha, hb] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
        rw [hexp]; ring
      rw [Real.cos_pi_sub, hcm_ref, htilde_odd (circleMap 0 η θ) (by simp [abs_of_pos hη])]
      ring
    rw [hhalf2, ← two_mul]
    have hcongr_pos :
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
        (2 / η) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hre_nn : 0 ≤ (circleMap 0 η θ).re := by
        simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        exact mul_nonneg (le_of_lt hη) hcos_nn
      dsimp [htilde]
      rw [ite_eq_left hre_nn]
      simp only [circleMap, zero_add]
      ring
    rw [hcongr_pos]
    have hcoeff : (2 * Real.pi)⁻¹ * 2 * (2 / η) = 2 / (Real.pi * η) := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη]
    rw [← mul_assoc, ← mul_assoc, hcoeff]
  rw [← hsemi]
  exact htend_full.congr' (hslope_eq.mono (fun _ h => h.symm))

end DualSmale.Proofs
end

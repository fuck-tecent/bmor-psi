import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Foundations
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Cauchy
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.BlaschkeCt
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.HalfPlane

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2Discharge.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

lemma s2_harmonic_le_of_frontier_le {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℝ} {M : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ z ∈ frontier Ω, u z ≤ M) :
    ∀ z ∈ Ω, u z ≤ M := by
  intro z₀ hz₀
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨z_max, hz_max_cl, hmax⟩ :=
    hcl_comp.exists_isMaxOn ⟨z₀, subset_closure hz₀⟩ hu_cont
  suffices hle : u z_max ≤ M from le_trans (hmax (subset_closure hz₀)) hle
  by_cases hfr : z_max ∈ frontier Ω
  · exact hu_bdry z_max hfr
  · have hz_max_in : z_max ∈ Ω := by
      have h1 : z_max ∈ closure Ω \ frontier Ω := ⟨hz_max_cl, hfr⟩
      rwa [closure_sdiff_frontier, hΩ_open.interior_eq] at h1
    set U : Set ℂ := connectedComponentIn Ω z_max
    have hU_open : IsOpen U := hΩ_open.connectedComponentIn
    have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω z_max
    have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU_zmax : z_max ∈ U := mem_connectedComponentIn hz_max_in
    have hconst : ∀ z ∈ U, u z = u z_max := by
      have hA_open : IsOpen {z ∈ U | u z = u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzeq⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
        have hharm_ball : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
          hu_harm.mono (hball.trans hU_sub)
        obtain ⟨F, hF_an, hF_re⟩ :=
          InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm_ball
        have hexp_diff : DifferentiableOn ℂ (fun w => Complex.exp (F w)) (Metric.ball z r) :=
          (hF_an.differentiableOn).cexp
        have hexp_max : IsMaxOn (fun w => ‖Complex.exp (F w)‖) (Metric.ball z r) z := by
          intro w hw
          change ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
          have hFw : (F w).re = u w := hF_re hw
          have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
          rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz, hzeq]
          exact Real.exp_le_exp.mpr (hmax (subset_closure (hU_sub (hball hw))))
        have hexp_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball z r).isPreconnected Metric.isOpen_ball hexp_diff (Metric.mem_ball_self hr) hexp_max
        filter_upwards [Metric.ball_mem_nhds z hr] with w hw
        refine ⟨hball hw, ?_⟩
        have hnorm_eq := congrArg norm (hexp_eq hw)
        simp only [Function.const_apply] at hnorm_eq
        have hFw : (F w).re = u w := hF_re hw
        have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
        rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz] at hnorm_eq
        exact (Real.exp_injective hnorm_eq).trans hzeq
      have hB_open : IsOpen {z ∈ U | u z ≠ u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzne⟩
        have hcont_z : ContinuousAt u z :=
          (hu_cont z (subset_closure (hU_sub hzU))).continuousAt
            (Filter.mem_of_superset (hΩ_open.mem_nhds (hU_sub hzU)) subset_closure)
        exact Filter.inter_mem (hU_open.mem_nhds hzU) (hcont_z.eventually_ne hzne)
      intro z hz
      by_contra hne
      have hcov : U ⊆ {w ∈ U | u w = u z_max} ∪ {w ∈ U | u w ≠ u z_max} := by
        intro w hw; by_cases h : u w = u z_max <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
      obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ :=
        hU_conn _ _ hA_open hB_open hcov ⟨z_max, hU_zmax, hU_zmax, rfl⟩ ⟨z, hz, hz, hne⟩
      exact hwne hweq
    have hfront_U_ne : (frontier U).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hU_cl : IsClosed U := isClosed_of_closure_subset (fun x hx => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hU_open.interior_eq]⟩)
      have hU_univ : U = univ :=
        (isClopen_iff.mp ⟨hU_cl, hU_open⟩).resolve_left (Set.nonempty_of_mem hU_zmax).ne_empty
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
      have hbig : ((max R 0 + 1 : ℝ) : ℂ) ∈ Ω := hU_sub (by rw [hU_univ]; trivial)
      have hle := mem_closedBall_zero_iff.mp (hR hbig)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left R 0]
    obtain ⟨b, hb_frontU⟩ := hfront_U_ne
    have hb_clU : b ∈ closure U := frontier_subset_closure hb_frontU
    have hb_notU : b ∉ U := by
      intro hmem; exact hb_frontU.2 (hU_open.interior_eq.symm ▸ hmem)
    have hb_frontΩ : b ∈ frontier Ω := by
      refine ⟨closure_mono hU_sub hb_clU, ?_⟩
      rw [hΩ_open.interior_eq]
      intro hbΩ
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hbΩ)
      obtain ⟨w, hwU, hw_ball⟩ := Metric.mem_closure_iff.mp hb_clU r hr
      have hw_ball' : w ∈ Metric.ball b r := Metric.mem_ball.mpr (by rwa [dist_comm])
      have hconn_union : IsPreconnected (U ∪ Metric.ball b r) :=
        hU_conn.union w hwU hw_ball' (convex_ball b r).isPreconnected
      have hsub_union : U ∪ Metric.ball b r ⊆ Ω := union_subset hU_sub hball
      exact hb_notU (hconn_union.subset_connectedComponentIn (Or.inl hU_zmax) hsub_union
        (Or.inr (Metric.mem_ball_self hr)))
    have hub_eq : u b = u z_max := by
      have hne_nhds : (𝓝[U] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_clU
      have hlim : Tendsto u (𝓝[U] b) (𝓝 (u b)) :=
        (hu_cont b (closure_mono hU_sub hb_clU)).mono_left
          (nhdsWithin_mono b (hU_sub.trans subset_closure))
      have hconst_lim : Tendsto u (𝓝[U] b) (𝓝 (u z_max)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hconst x hx).symm))
      exact tendsto_nhds_unique hlim hconst_lim
    linarith [hu_bdry b hb_frontΩ]

private lemma odd_reflection_deriv_re_pos {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η →
      (if 0 ≤ (-star u).re then h (-star u) else -h (-star (-star u))) =
        -(if 0 ≤ u.re then h u else -h (-star u)))
    (htilde_cont : ContinuousOn (fun u => if 0 ≤ u.re then h u else -h (-star u)) (Metric.closedBall 0 η))
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0)
    (hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η,
      (F u).re = if u ∈ Metric.ball (0 : ℂ) η then
        Real.circleAverage (poissonKernel 0 u • fun v => if 0 ≤ v.re then h v else -h (-star v)) 0 η
      else if 0 ≤ u.re then h u else -h (-star u)) :
    0 < (deriv F 0).re := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hre_d : HasDerivAt (fun t : ℝ => (F (t : ℂ)).re) (deriv F 0).re (0 : ℝ) := by
    have hcomp : HasDerivAt (fun t : ℝ => F (t : ℂ)) (deriv F 0) (0 : ℝ) := by
      simpa using hF_hasDeriv0.comp_ofReal
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have htend : Tendsto (fun t : ℝ => P (t : ℂ) / t) (𝓝[>] 0) (𝓝 (deriv F 0).re) := by
    have hslope' := (hasDerivAt_iff_tendsto_slope.mp hre_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht)))
    refine hslope'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    simp only [slope_def_field, sub_zero, Complex.ofReal_zero, hF0, Complex.zero_re,
      hF_re_P _ ht_ball]; rfl
  -- Compute lower bound on `P (t : ℂ) / t` on `(0, η / 2)` by folding the Poisson integral to `[-π/2, π/2]`!
  set g_bd : ℝ → ℝ := fun θ => Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : ContinuousOn g_bd (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine Real.continuous_cos.continuousOn.mul ?_
    refine hh_cont.comp (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn ?_
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    · change 0 ≤ ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
  have hsub_int : Icc (-(Real.pi / 4)) (Real.pi / 4) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro θ hθ; constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩ (hg_cont.mono hsub_int)
  have hmin_pos : 0 < g_bd θ₀ := by
    dsimp [g_bd]
    have hcos_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2, Real.pi_pos]⟩
    have hre_pos : 0 < ((η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_pos hη hcos_pos
    have hcb : (η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_pos hcos_pos (hh_pos _ hcb hre_pos)
  have hint_pos : 0 < ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ := by
    have hnn : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ g_bd θ := by
      intro θ hθ
      dsimp [g_bd]
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hc0 : Real.cos θ = 0
      · rw [hc0, zero_mul]
      · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
        have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
        exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
    have hint_full : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
      hg_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    have h1 : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) =
        (∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ) +
        (∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ) +
        (∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ) := by
      have hI1 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (-(Real.pi / 4)) :=
        (hg_cont.mono (fun θ hθ => ⟨(Set.mem_Icc.mp hθ).1, by linarith [(Set.mem_Icc.mp hθ).2, Real.pi_pos]⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI2 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 4)) (Real.pi / 4) :=
        (hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI3 : IntervalIntegrable g_bd MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) :=
        (hg_cont.mono (fun θ hθ => ⟨by linarith [(Set.mem_Icc.mp hθ).1, Real.pi_pos], (Set.mem_Icc.mp hθ).2⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hA := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
      have hB := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
      linarith
    have hL : 0 ≤ ∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
    have hR : 0 ≤ ∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have hM : (Real.pi / 2) * g_bd θ₀ ≤ ∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ := by
      have hconst_int : ∫ _ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ₀ = (Real.pi / 2) * g_bd θ₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const
        ((hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        (fun θ hθ => hmin hθ)
    have hpos_M : 0 < (Real.pi / 2) * g_bd θ₀ := mul_pos (by linarith [Real.pi_pos]) hmin_pos
    linarith
  set c_low : ℝ := (24 / (25 * Real.pi * η)) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hlow_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, c_low ≤ P (t : ℂ) / t := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
    have ht_lt : t < η := by linarith [ht.2]
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht_lt
    -- Express `P (t : ℂ)` as an integral over `[-π/2, π/2]` using periodicity + oddness of `htilde`
    let f_pk : ℝ → ℝ := fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)
    have hf_per : Function.Periodic f_pk (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
      dsimp [f_pk]; rw [hcm]
    have hf_cont : Continuous f_pk := by
      have hcm : Continuous (circleMap (0 : ℂ) η) := continuous_circleMap 0 η
      have hht : Continuous (fun θ => htilde (circleMap 0 η θ)) :=
        htilde_cont.comp_continuous hcm (fun θ => by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [abs_of_pos hη])
      have hpk : Continuous (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) := by
        have heq : (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) =
            fun θ => (‖circleMap 0 η θ‖ ^ 2 - ‖(t : ℂ)‖ ^ 2) / ‖circleMap 0 η θ - (t : ℂ)‖ ^ 2 := by
          ext θ; simp [poissonKernel_def]
        rw [heq]
        refine Continuous.div ((hcm.norm.pow 2).sub continuous_const)
          (((hcm.sub continuous_const).norm.pow 2)) (fun θ => ?_)
        have hne : circleMap (0 : ℂ) η θ - (t : ℂ) ≠ 0 := by
          intro h0
          have h1 := congrArg norm (sub_eq_zero.mp h0)
          simp [abs_of_pos hη, abs_of_pos ht.1] at h1
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact hpk.mul hht
    have hPt_eq : P (t : ℂ) = (2 * Real.pi)⁻¹ * ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ := by
      dsimp [P]; rw [ite_eq_left ht_ball]
      simp only [Real.circleAverage, smul_eq_mul]
      congr 1
      have hshift := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
      have h1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h1, h2] at hshift
      exact hshift.symm
    have hsplit : (∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ) =
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hfold : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk (Real.pi - θ) := by
      have h1 := intervalIntegral.integral_comp_sub_left f_pk Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have h2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have h3 : Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 := by ring
      rw [h2, h3] at h1
      exact h1.symm
    have hPt_semi : P (t : ℂ) = (2 * Real.pi)⁻¹ *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      have hadd := intervalIntegral.integral_add (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((hf_cont.comp ((continuous_const (y := Real.pi)).sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      dsimp only [Function.comp_def, Pi.sub_apply, id_eq] at hadd
      rw [hPt_eq, hsplit, hfold, ← hadd]
    have hintegrand_ge : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (48 * t / (25 * η)) * g_bd θ ≤ f_pk θ + f_pk (Real.pi - θ) := by
      intro θ hθ
      have hcm_eq : circleMap (0 : ℂ) η θ = (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm_ref : circleMap (0 : ℂ) η (Real.pi - θ) = -star (circleMap (0 : ℂ) η θ) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
        rw [hexp]; ring
      have hcm_norm : ‖circleMap (0 : ℂ) η θ‖ = η := by simp [abs_of_pos hη]
      have hht_pos : htilde (circleMap (0 : ℂ) η θ) = h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        dsimp [htilde]
        rw [hcm_eq, ite_eq_left]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
      have hht_ref : htilde (circleMap (0 : ℂ) η (Real.pi - θ)) =
          -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [hcm_ref]
        have hodd : htilde (-star (circleMap (0 : ℂ) η θ)) = -htilde (circleMap (0 : ℂ) η θ) :=
          htilde_odd (circleMap (0 : ℂ) η θ) (le_of_eq hcm_norm)
        rw [hodd, hht_pos]
      have hD1 : ‖circleMap (0 : ℂ) η θ - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        rw [hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD2 : ‖circleMap (0 : ℂ) η (Real.pi - θ) - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        rw [hcm_ref, hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD1_pos : 0 < η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith [sq_pos_of_pos (sub_pos.mpr ht_lt), mul_pos hη ht.1]
      have hD2_pos : 0 < η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        have hnn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        nlinarith [sq_pos_of_pos hη, mul_pos hη ht.1]
      have hsum_eq : f_pk θ + f_pk (Real.pi - θ) =
          (4 * η * t * (η ^ 2 - t ^ 2) / ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) *
            (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ))) * g_bd θ := by
        dsimp [f_pk, g_bd]
        rw [hht_pos, hht_ref]
        simp only [poissonKernel_def, sub_zero, hcm_norm,
          show ‖circleMap (0 : ℂ) η (Real.pi - θ)‖ = η by simp [abs_of_pos hη],
          show ‖(t : ℂ)‖ = t by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)],
          hD1, hD2]
        have hfrac : (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
            (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            4 * η * t * (η ^ 2 - t ^ 2) * Real.cos θ /
              ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) := by
          rw [div_sub_div _ _ (ne_of_gt hD1_pos) (ne_of_gt hD2_pos)]; congr 1; ring
        calc
          (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) * -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              = ((η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
                  (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) *
                  h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hfrac]; ring
      rw [hsum_eq]
      have hg_nn : 0 ≤ g_bd θ := by
        dsimp [g_bd]
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        by_cases hc0 : Real.cos θ = 0
        · rw [hc0, zero_mul]
        · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
          have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
          exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
      refine mul_le_mul_of_nonneg_right ?_ hg_nn
      have hden_le : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) ≤
          (5 / 4 * η ^ 2) ^ 2 := by
        have hprod : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            (η ^ 2 + t ^ 2) ^ 2 - (2 * η * t * Real.cos θ) ^ 2 := by ring
        rw [hprod]
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : η ^ 2 + t ^ 2 ≤ 5 / 4 * η ^ 2 := by linarith
        have h2 : (η ^ 2 + t ^ 2) ^ 2 ≤ (5 / 4 * η ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [sq_nonneg (2 * η * t * Real.cos θ)]
      have hnum_ge : 4 * η * t * (3 / 4 * η ^ 2) ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : 3 / 4 * η ^ 2 ≤ η ^ 2 - t ^ 2 := by linarith
        have ht1 : 0 < t := ht.1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have ht1 : 0 < t := ht.1
      have h4nn : 0 ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have h0 : 0 ≤ 4 * η * t * (3 / 4 * η ^ 2) := by positivity
        linarith
      have hstep1 := div_le_div₀ h4nn hnum_ge (mul_pos hD1_pos hD2_pos) hden_le
      have hstep2 : 48 * t / (25 * η) = 4 * η * t * (3 / 4 * η ^ 2) / (5 / 4 * η ^ 2) ^ 2 := by
        field_simp [ne_of_gt hη]; ring
      exact le_trans (le_of_eq hstep2) hstep1
    have hint_ge : (48 * t / (25 * η)) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) ≤
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        ((hf_cont.add (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        hintegrand_ge
    rw [hPt_semi]
    have hdiv_ge := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.pi)))
      (le_of_lt ht.1)
    have halg : (2 * Real.pi)⁻¹ * (48 * t / (25 * η) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) / t =
        c_low := by
      dsimp [c_low]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη, ne_of_gt ht.1]
      ring
    linarith
  have hge : c_low ≤ (deriv F 0).re := ge_of_tendsto htend hlow_ev
  linarith

set_option maxHeartbeats 1500000 in
lemma odd_reflection_holomorphic_extension {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}))
    (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (hh_zero : ∀ y : ℝ, |y| ≤ η → h ((y : ℂ) * Complex.I) = 0) :
    ∃ (F : ℂ → ℂ) (α : ℝ),
      0 < α ∧
      DifferentiableOn ℂ F (Metric.ball 0 η) ∧
      F 0 = 0 ∧
      deriv F 0 = (α : ℂ) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u) := by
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
      linarith [show u.re ≤ 0 from hu.2]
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
  let F₀ : ℂ → ℂ := fun u =>
    Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η
  have htilde_ci_C : CircleIntegrable (fun z : ℂ => (htilde z : ℂ)) 0 η :=
    (Complex.continuous_ofReal.comp_continuousOn
      (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
  have htilde_ci_R : CircleIntegrable htilde 0 η :=
    (htilde_cont.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hη)
  have hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball 0 η) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul htilde_ci_C).mono (fun z hz hs => by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hF₀_re : ∀ u ∈ Metric.ball (0 : ℂ) η, (F₀ u).re = P u := by
    intro u hu
    dsimp [P]; rw [ite_eq_left hu]
    change (Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η).re = _
    have hu_ns : u ∉ Metric.sphere (0 : ℂ) |η| := by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hu; linarith
    rw [re_circleAverage_herglotzRieszKernel_smul htilde_ci_R hu_ns]
    refine Real.circleAverage_congr_sphere (fun z _ => ?_)
    simp [poissonKernel_eq_re_herglotzRieszKernel]
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball 0 η) := by
    have hF₀_an : AnalyticOnNhd ℂ F₀ (Metric.ball 0 η) := hF₀_diff.analyticOnNhd Metric.isOpen_ball
    intro u hu
    have hev : P =ᶠ[𝓝 u] fun w => (F₀ w).re :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (fun w hw => (hF₀_re w hw).symm)
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hF₀_an u hu).harmonicAt_re
  -- Odd symmetry of `P` on `ball 0 η`
  have hP_odd : ∀ u ∈ Metric.ball (0 : ℂ) η, P (-star u) = -P u := by
    intro u hu
    have hu_neg : -(starRingEnd ℂ) u ∈ Metric.ball (0 : ℂ) η := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [P]
    rw [ite_eq_left hu_neg, ite_eq_left hu]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    have hper : Function.Periodic
        (fun θ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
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
  -- Boundary continuity of `P` on `closedBall 0 η`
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
      have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ_rad : 0 < min (δ / 2) (ε * (δ / 2) ^ 2 / (16 * η * max M 1)) :=
        lt_min (half_pos hδ) (by positivity)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hδ_rad)) ?_
      rintro u ⟨hu_cb, hu_near⟩
      by_cases hu_ball : u ∈ Metric.ball (0 : ℂ) η
      · have hpk_one : Real.circleAverage (poissonKernel 0 u) 0 η = 1 := by
          have h1 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
            (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := η) (InnerProductSpace.harmonicOnNhd_const 1) hu_ball
          have heq : (poissonKernel 0 u • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 u := funext fun _ => mul_one _
          rw [heq] at h1; exact h1
        have hpk_cont : ContinuousOn (poissonKernel 0 u) (Metric.sphere 0 η) := by
          have heq : poissonKernel 0 u = fun z => (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 := by
            ext z; simp [poissonKernel_def]
          rw [heq]
          refine ((continuousOn_id.norm.pow 2).sub continuousOn_const).div
            (((continuousOn_id.sub continuousOn_const).norm.pow 2)) (fun z hz => ?_)
          have hzu : z - u ≠ 0 := by
            intro h0; have h1 : z = u := sub_eq_zero.mp h0
            rw [Metric.mem_sphere, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            rw [h1] at hz; linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzu)
        have hdiff : P u - htilde ζ =
            Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η := by
          dsimp [P]; rw [ite_eq_left hu_ball]
          have hci1 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde z) 0 η :=
            (hpk_cont.mul (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
          have hci2 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde ζ) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have heq : (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) =
              (fun z => poissonKernel 0 u z * htilde z) - (fun z => poissonKernel 0 u z * htilde ζ) := by
            ext z; simp [mul_sub]
          rw [heq, Real.circleAverage_sub hci1 hci2]
          have hconst : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η = htilde ζ := by
            have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η =
                Real.circleAverage (poissonKernel 0 u) 0 η * htilde ζ := by
              simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
            rw [h1, hpk_one, one_mul]
          change Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η - htilde ζ = _
          linarith
        rw [Real.dist_eq, hdiff]
        have hu_norm_lt : ‖u‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hu_dist_δ : ‖u - ζ‖ < δ / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hu_near
        have hu_dist_eps : ‖u - ζ‖ < ε * (δ / 2) ^ 2 / (16 * η * max M 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hu_near
        have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) η,
            |poissonKernel 0 u z * (htilde z - htilde ζ)| ≤ poissonKernel 0 u z * (ε / 2) + (ε / 4) := by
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
              linarith [abs_sub (htilde z) (htilde ζ)]
            have hprod_le : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ ε / 4 := by
              have hlt1 := (lt_div_iff₀ (by positivity : 0 < 16 * η * max M 1)).mp hu_dist_eps
              have hlt2 : (2 * η * ‖u - ζ‖ / (δ / 2) ^ 2) * (2 * max M 1) < ε / 4 := by
                have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
                rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
                linarith
              have h1 := mul_le_mul hpk_small hdiff_le (abs_nonneg _) (by positivity)
              linarith
            have h2 : 0 ≤ poissonKernel 0 u z * (ε / 2) := mul_nonneg hpk_nn (by linarith)
            linarith
        have hci_abs : CircleIntegrable (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η :=
          ((hpk_cont.mul ((htilde_cont.mono Metric.sphere_subset_closedBall).sub continuousOn_const)).abs).circleIntegrable (le_of_lt hη)
        have hci_rhs : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          ((hpk_cont.mul continuousOn_const).add continuousOn_const).circleIntegrable (le_of_lt hη)
        have habs_le : |Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η| ≤
            Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η := by
          simpa [Real.norm_eq_abs] using Real.norm_circleAverage_le_circleAverage_norm
            (f := fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) (c := 0) (R := η)
        have hmono : Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η ≤
            Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          Real.circleAverage_mono hci_abs hci_rhs (fun z hz => hptwise z (by rwa [abs_of_pos hη] at hz))
        have hrhs_val : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η =
            3 * ε / 4 := by
          have hci_a : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2)) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have hci_b : CircleIntegrable (fun _ : ℂ => ε / 4) 0 η := circleIntegrable_const _ _ _
          have hadd := Real.circleAverage_add hci_a hci_b
          have hmul : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2)) 0 η =
              Real.circleAverage (poissonKernel 0 u) 0 η * (ε / 2) := by
            simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
          have hcst := Real.circleAverage_const (a := ε / 4) (c := 0) (R := η)
          change Real.circleAverage ((fun z => poissonKernel 0 u z * (ε / 2)) + (fun _ => ε / 4)) 0 η = _
          rw [hadd, hmul, hpk_one, hcst]
          ring
        linarith
      · have hPu : P u = htilde u := by dsimp [P]; rw [ite_eq_right hu_ball]
        rw [hPu]
        have hlt : dist u ζ < δ := lt_trans
          (by simpa [Metric.mem_ball] using Metric.ball_subset_ball (min_le_left _ _) hu_near)
          (by linarith)
        exact lt_trans (hδ_cont hu_cb hlt) (by linarith)
  -- Identify `P = h` on `H_η := ball 0 η ∩ {Re > 0}` by the harmonic max/min principle!
  set H : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
  have hH_open : IsOpen H := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hH_bdd : Bornology.IsBounded H := Metric.isBounded_ball.subset inter_subset_left
  have hclH_sub : closure H ⊆ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re} := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
    rintro u ⟨hu1, hu2⟩
    exact ⟨Metric.ball_subset_closedBall hu1, le_of_lt (show 0 < u.re from hu2)⟩
  have hfrontH_eq : ∀ u ∈ frontier H, P u = h u := by
    intro u hu
    have hu_cl := hclH_sub (frontier_subset_closure hu)
    have hu_notH : u ∉ H := by intro hm; exact hu.2 (hH_open.interior_eq.symm ▸ hm)
    by_cases hre0 : u.re = 0
    · have hu_im : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      have him_le : |u.im| ≤ η := le_trans (Complex.abs_im_le_norm u)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cl.1)
      rw [hu_im, hh_zero u.im him_le]
      by_cases hlt : |u.im| < η
      · exact hP_imag_zero u.im hlt
      · have hnotball : (u.im : ℂ) * Complex.I ∉ Metric.ball (0 : ℂ) η := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]; linarith
        dsimp [P]; rw [ite_eq_right hnotball]; dsimp [htilde]
        rw [ite_eq_left (by simp), hh_zero u.im him_le]
    · have hu_re_pos : 0 < u.re := lt_of_le_of_ne hu_cl.2 (Ne.symm hre0)
      have hnotball : u ∉ Metric.ball (0 : ℂ) η := fun hb => hu_notH ⟨hb, hu_re_pos⟩
      dsimp [P]; rw [ite_eq_right hnotball]; dsimp [htilde]; rw [ite_eq_left (show 0 ≤ u.re from hu_cl.2)]
  have hP_eq_h : ∀ u ∈ H, P u = h u := by
    have h1 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      ((hP_harm.mono inter_subset_left).sub hh_harm)
      ((hP_cont.mono (hclH_sub.trans inter_subset_left)).sub (hh_cont.mono hclH_sub))
      (fun u hu => by simp [hfrontH_eq u hu])
    have h2 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      (hh_harm.sub (hP_harm.mono inter_subset_left))
      ((hh_cont.mono hclH_sub).sub (hP_cont.mono (hclH_sub.trans inter_subset_left)))
      (fun u hu => by simp [hfrontH_eq u hu])
    intro u hu
    have ha := h1 u hu; have hb := h2 u hu
    simp only [Pi.sub_apply] at ha hb
    linarith
  -- Set `F u := F₀ u - F₀ 0`
  let F : ℂ → ℂ := fun u => F₀ u - F₀ 0
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 η) := hF₀_diff.sub (differentiableOn_const _)
  have hF0 : F 0 = 0 := sub_self _
  have hF0_re : (F₀ 0).re = 0 := by
    rw [hF₀_re 0 (Metric.mem_ball_self hη)]
    simpa using hP_imag_zero 0 (by simpa using hη)
  have hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η, (F u).re = P u := by
    intro u hu
    change (F₀ u - F₀ 0).re = P u
    rw [Complex.sub_re, hF₀_re u hu, hF0_re, sub_zero]
  have hF_re_h : ∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u := fun u hu hre =>
    (hF_re_P u hu).trans (hP_eq_h u ⟨hu, hre⟩)
  -- Show `(deriv F 0).im = 0` from `(F (y * I)).re = 0` for `|y| < η`
  have hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0 :=
    (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))).hasDerivAt
  have hderiv_im : (deriv F 0).im = 0 := by
    have hpath : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have hF_fd : HasFDerivAt F (deriv F 0 • (1 : ℂ →L[ℝ] ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hF_hasDeriv0.complexToReal_fderiv
    have hcomp : HasDerivAt (fun y : ℝ => F ((y : ℂ) * Complex.I)) (deriv F 0 * Complex.I) (0 : ℝ) := by
      simpa [Function.comp_def, smul_apply, one_apply_eq_self, smul_eq_mul] using hF_fd.comp_hasDerivAt (0 : ℝ) hpath
    have hre_d : HasDerivAt (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) (deriv F 0 * Complex.I).re (0 : ℝ) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hre_zero : (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with y hy
      have hy_abs : |y| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hy_ball : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]; exact hy_abs
      rw [hF_re_P _ hy_ball, hP_imag_zero y hy_abs]
    have h0 := hre_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hre_zero)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at h0
    linarith
  have hderiv_re_pos : 0 < (deriv F 0).re :=
    odd_reflection_deriv_re_pos hη hh_cont hh_pos htilde_odd htilde_cont hF0 hF_hasDeriv0 hF_re_P
  refine ⟨F, (deriv F 0).re, hderiv_re_pos, hF_diff, hF0, ?_, hF_re_h⟩
  apply Complex.ext <;> simp [hderiv_im]

lemma mem_tangentDisc_iff_re_pos {v w : ℂ} {s : ℝ} (hs : 0 < s) (hw : w ≠ 0) :
    w ∈ tangentDisc v s ↔ 0 < ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have h1 : ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ ‖w - (s : ℂ) * v‖ ^ 2 < (s * ‖v‖) ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
  have h2 : ‖w - (s : ℂ) * v‖ ^ 2 - (s * ‖v‖) ^ 2 =
      -2 * Complex.normSq w * ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
    have hns_sub : ‖w - (s : ℂ) * v‖ ^ 2 = Complex.normSq (w - (s : ℂ) * v) :=
      (Complex.normSq_eq_norm_sq _).symm
    have hns_v : ‖v‖ ^ 2 = Complex.normSq v := (Complex.normSq_eq_norm_sq _).symm
    rw [hns_sub, mul_pow, hns_v, Complex.sub_re, Complex.div_re,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hne : w.re * w.re + w.im * w.im ≠ 0 := by
      simpa [Complex.normSq_apply] using ne_of_gt hw_pos
    have hne2 : w.re ^ 2 + w.im ^ 2 ≠ 0 := fun h0 => hne (by linear_combination h0)
    field_simp [hne, hne2]
    ring
  change ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ _
  rw [h1]
  constructor
  · intro h; nlinarith [h2, hw_pos]
  · intro h; nlinarith [h2, hw_pos]

end DualSmale.Proofs
end

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2Discharge.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

set_option maxHeartbeats 600000 in
lemma section2_layer_mu_bij {v : ℂ} (hv_ne : v ≠ 0) {s T U₀ : ℝ}
    (hs_pos : 0 < s) (hT_pos : 0 < T) (hU₀_pos : 0 < U₀) :
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T ((U₀ : ℂ) * (1 + ζ) / (1 - ζ)) + (1 / 2 : ℂ))
    DifferentiableOn ℂ μ D_half ∧ BijOn μ D_half (Metric.ball 0 1) ∧
    ContinuousOn μ_inv (Metric.ball 0 1) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half) ∧
    (∀ z ∈ D_half, μ_inv (μ z) = z) := by
  intro W_targ D_half μ μ_inv
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  have hκ_den : ∀ u ∈ rightHalfPlane, u + (U₀ : ℂ) ≠ 0 := by
    intro u hu h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith [show 0 < u.re from hu]
  have hκ_maps : ∀ u ∈ rightHalfPlane, κ u ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [κ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hκ_den u hu))]
    have hdiff : ‖u + (U₀ : ℂ)‖ ^ 2 - ‖u - (U₀ : ℂ)‖ ^ 2 = 4 * u.re * U₀ := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hu_re : 0 < u.re := hu
    have hpos : 0 < 4 * u.re * U₀ := by positivity
    nlinarith [norm_nonneg (u + (U₀ : ℂ)), norm_nonneg (u - (U₀ : ℂ))]
  have hκ_inv_den : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := by
    intro ζ hζ h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, Metric.mem_ball, dist_zero_right, norm_one] at hζ; exact lt_irrefl 1 hζ
  have hκ_inv_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ_inv ζ ∈ rightHalfPlane := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hne := hκ_inv_den ζ hζ
    have hre : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have hnum : (1 + ζ).re * (1 - ζ).re + (1 + ζ).im * (1 - ζ).im = 1 - ‖ζ‖ ^ 2 := by
        have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
          have := Complex.normSq_eq_norm_sq ζ; rw [Complex.normSq_apply] at this; linarith
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]; linarith
      rw [← add_div, hnum]
    change 0 < (κ_inv ζ).re
    dsimp [κ_inv]
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    exact mul_pos hU₀_pos (div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have hκ_left : ∀ u ∈ rightHalfPlane, κ_inv (κ u) = u := by
    intro u hu
    have hd := hκ_den u hu
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : 1 + (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * u / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    have h2 : 1 - (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * (U₀ : ℂ) / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hκ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ (κ_inv ζ) = ζ := by
    intro ζ hζ
    have hd := hκ_inv_den ζ hζ
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) - (U₀ : ℂ) = 2 * (U₀ : ℂ) * ζ / (1 - ζ) := by field_simp [hd]; ring
    have h2 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) + (U₀ : ℂ) = 2 * (U₀ : ℂ) / (1 - ζ) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hW_maps_HT : ∀ z ∈ D_half, W_targ z ∈ H_T := fun z hz =>
    ⟨(mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 z hz)).mp hz.1, hz.2⟩
  have hμ_diff : DifferentiableOn ℂ μ D_half := by
    intro z hz
    have hW_at : DifferentiableAt ℂ W_targ z :=
      ((differentiableAt_const _).div differentiableAt_id (hD_ne0 z hz)).sub (differentiableAt_const _)
    have hHT_open : IsOpen H_T := by
      change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | ‖z‖ < T})
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hU_at : DifferentiableAt ℂ (halfDiscU T) (W_targ z) :=
      hU_diff.differentiableAt (hHT_open.mem_nhds (hW_maps_HT z hz))
    have hu_rhp : halfDiscU T (W_targ z) ∈ rightHalfPlane := hU_bij.mapsTo (hW_maps_HT z hz)
    have hκ_at : DifferentiableAt ℂ κ (halfDiscU T (W_targ z)) :=
      (differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _)) (hκ_den _ hu_rhp)
    exact ((hκ_at.comp _ hU_at).comp z hW_at).differentiableWithinAt
  have hμ_inv_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hz_ne : μ_inv ζ ≠ 0 := div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    exact ⟨(mem_tangentDisc_iff_re_pos hs_pos hz_ne).mpr (by rw [← hW_id] at hW_mem; exact hW_mem.1),
      by rw [← hW_id] at hW_mem; exact hW_mem.2⟩
  have hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1) := by
    intro ζ hζ
    have hκi_c : ContinuousAt κ_inv ζ := by
      have hnum : ContinuousAt (fun z : ℂ => (U₀ : ℂ) * (1 + z)) ζ := by fun_prop
      have hden : ContinuousAt (fun z : ℂ => 1 - z) ζ := by fun_prop
      exact hnum.div hden (hκ_inv_den ζ hζ)
    have hUi_c : ContinuousAt (halfDiscUInv T) (κ_inv ζ) :=
      (hUinv_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds (hκ_inv_maps ζ hζ))).continuousAt
    have hW_re : 0 < (halfDiscUInv T (κ_inv ζ)).re := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rw [← hUW, hU_left W hW_HT]; exact hW_HT.1
    have hden_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith
    exact (continuousAt_const.div ((hUi_c.comp hκi_c).add continuousAt_const) hden_ne).continuousWithinAt
  have hμ_left : ∀ z ∈ D_half, μ_inv (μ z) = z := by
    intro z hz
    change (s : ℂ) * v / (halfDiscUInv T (κ_inv (κ (halfDiscU T (W_targ z)))) + (1 / 2 : ℂ)) = z
    rw [hκ_left _ (hU_bij.mapsTo (hW_maps_HT z hz)), hU_left _ (hW_maps_HT z hz)]
    dsimp [W_targ]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hz_ne := hD_ne0 z hz
    have h1 : (s : ℂ) * v / z - (1 / 2 : ℂ) + (1 / 2 : ℂ) = (s : ℂ) * v / z := by ring
    rw [h1]; field_simp [hsc, hv_ne, hz_ne]
  have hμ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ (μ_inv ζ) = ζ := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    change κ (halfDiscU T (W_targ (μ_inv ζ))) = ζ
    rw [hW_id, hU_right _ (hκ_inv_maps ζ hζ), hκ_right ζ hζ]
  have hμ_bij : BijOn μ D_half (Metric.ball 0 1) :=
    ⟨fun z hz => hκ_maps _ (hU_bij.mapsTo (hW_maps_HT z hz)),
     fun z₁ hz₁ z₂ hz₂ heq => by rw [← hμ_left z₁ hz₁, ← hμ_left z₂ hz₂, heq],
     fun ζ hζ => ⟨μ_inv ζ, hμ_inv_mem ζ hζ, hμ_right ζ hζ⟩⟩
  exact ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩

lemma section2_layer_lift_gamma {P : ℂ[X]}
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs_gt : 1 / 2 < ratPosS r) (hσ0 : 0 < ratPosSigma r) (hσ1 : ratPosSigma r < 1)
    (hU_sigma : (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 -
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) /
      (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 +
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) = ratPosSigma r)
    (hc₁_D : P.eval c₁ ∈ {z ∈ tangentDisc v (ratPosS r) | ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r})
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' {z ∈ tangentDisc v (ratPosS r) |
      ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r}) c₁)) :
    let s : ℝ := ratPosS r
    let T : ℝ := ratPosUpperT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    let U₀ : ℝ := 1 / w - w / T ^ 2
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let zstar : ℂ := f ((r : ℂ) * v)
    zstar ∈ V_half ∧ μ (P.eval zstar) = 0 ∧
    ∃ γ₀ : ℝ → ℂ,
      ContinuousOn γ₀ (Ico 0 1) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half) ∧
      γ₀ 0 = zstar ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ)) ∧
      Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
  intro s T w σ U₀ W_targ D_half V_half μ zstar
  let t : ℝ := ratPosLowerT r
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  -- Step 4: Radial lift along `[r, 1)` inside `V_half`!
  have hrad_Vhalf : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ V_half := by
    have hball_m : ∀ a ∈ Ico r 1, (a : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun a ha => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ha.1]), hv_norm]; nlinarith [ha.2, hρ]
    have hpre : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ P.eval ⁻¹' D_half := fun a ha => by
      change P.eval (f ((a : ℂ) * v)) ∈ D_half
      rw [hinv.2.2.2.1 _ (hball_m a ha)]
      have ha_pos : 0 < a := lt_of_lt_of_le hr0 ha.1
      have hWa : W_targ ((a : ℂ) * v) = ((s / a - 1 / 2 : ℝ) : ℂ) := by
        dsimp [W_targ]; push_cast
        rw [show (s : ℂ) * v / ((a : ℂ) * v) = (s : ℂ) / (a : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)]]
      have hWa_pos : 0 < s / a - 1 / 2 := by
        have : s < s / a := (lt_div_iff₀ ha_pos).mpr (by nlinarith [ha.2])
        linarith
      have hWa_lt_T : s / a - 1 / 2 < T := by
        dsimp [T, ratPosUpperT]
        have : s / a ≤ s / r := div_le_div_of_nonneg_left (le_of_lt hs_pos) hr0 ha.1
        have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
        have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
        linarith
      refine ⟨?_, ?_⟩
      · change ‖(a : ℂ) * v - (s : ℂ) * v‖ < s * ‖v‖
        have : (a : ℂ) * v - (s : ℂ) * v = ((a - s : ℝ) : ℂ) * v := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith [ha.2]⟩) hv_pos
      · rw [hWa, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hWa_pos)]
        exact hWa_lt_T
    have hcont : ContinuousOn (fun a : ℝ => f ((a : ℂ) * v)) (Ico r 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_m
    obtain ⟨a₀, ha₀_mem, ha₀_V⟩ : ∃ a₀ ∈ Ico r 1, f ((a₀ : ℂ) * v) ∈ V_half := by
      have hev := hsing.2.2.2.eventually (hV_noHoles.1.mem_nhds (mem_connectedComponentIn hc₁_D))
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let a₀ : ℝ := (max a r + 1) / 2
      have hmax_lt : max a r < 1 := max_lt ha1 hr1
      exact ⟨a₀, ⟨by dsimp [a₀]; linarith [le_max_right a r], by dsimp [a₀]; linarith⟩,
        ha_ev ⟨by dsimp [a₀]; linarith [le_max_left a r], by dsimp [a₀]; linarith⟩⟩
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' D_half) (f ((a₀ : ℂ) * v)) = V_half :=
      (connectedComponentIn_eq ha₀_V).symm
    intro a ha
    rw [← hcomp_eq]
    exact ((convex_Ico r 1).isPreconnected.image _ hcont).subset_connectedComponentIn ⟨a₀, ha₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨a, ha, rfl⟩
  have hzstar_V : zstar ∈ V_half := hrad_Vhalf r ⟨le_rfl, hr1⟩
  have hμ_zstar : μ (P.eval zstar) = 0 := by
    have hPz : P.eval zstar = (r : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr0), hv_norm]; nlinarith)
    have hWr : W_targ ((r : ℂ) * v) = (w : ℂ) := by
      dsimp [W_targ, w, ratPosW]; push_cast
      rw [show (s : ℂ) * v / ((r : ℂ) * v) = (s : ℂ) / (r : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)]]
    have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
    dsimp [μ, κ]; rw [hPz, hWr, hUw, sub_self, zero_div]
  -- Explicit continuous lift `γ₀(τ) = f (λ(τ) * v)` with `μ(P(γ₀ τ)) = τ * σ` and `λ(τ) → 1⁻`!
  let y_fn : ℝ → ℝ := fun τ => U₀ * (1 + τ * σ) / (1 - τ * σ)
  let W_fnR : ℝ → ℝ := fun τ => (T ^ 2 / 2) * (Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) - y_fn τ)
  let lam_fn : ℝ → ℝ := fun τ => s / (W_fnR τ + 1 / 2)
  let γ₀ : ℝ → ℂ := fun τ => f ((lam_fn τ : ℂ) * v)
  have hy_mem : ∀ τ ∈ Ico (0 : ℝ) 1, U₀ ≤ y_fn τ ∧ y_fn τ < U₁ := by
    intro τ hτ
    have hden_pos : 0 < 1 - τ * σ := by nlinarith [hτ.2, hσ0, hσ1]
    have h1mσ_pos : 0 < 1 - σ := by linarith
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    refine ⟨?_, ?_⟩
    · dsimp [y_fn]; rw [le_div_iff₀ hden_pos]
      have h1 : 0 ≤ τ * σ := mul_nonneg hτ.1 (le_of_lt hσ0)
      nlinarith [hU₀_pos]
    · rw [← hU1_eq]; dsimp [y_fn]
      rw [div_lt_div_iff₀ hden_pos h1mσ_pos]
      have h1 : τ * σ < σ := mul_lt_of_lt_one_left hσ0 hτ.2
      nlinarith [hU₀_pos]
  have hW_inv_real : ∀ y : ℝ, 0 < y →
      halfDiscUInv T (y : ℂ) = (((T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y) : ℝ) : ℂ) := by
    intro y hy
    have hD_pos : 0 < y ^ 2 + 4 / T ^ 2 := by positivity
    have hroot : Complex.exp (Complex.log ((y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) =
        (Real.sqrt (y ^ 2 + 4 / T ^ 2) : ℂ) := by
      have h1 : (y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) = (((y ^ 2 + 4 / T ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, ← Complex.ofReal_log (le_of_lt hD_pos)]
      have h2 : (Real.log (y ^ 2 + 4 / T ^ 2) : ℂ) / 2 = ((Real.log (y ^ 2 + 4 / T ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp]; congr 1
      rw [show Real.log (y ^ 2 + 4 / T ^ 2) / 2 = Real.log (y ^ 2 + 4 / T ^ 2) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    dsimp [halfDiscUInv]; rw [hroot]; push_cast; ring
  have hW_fnR_bounds : ∀ τ ∈ Ico (0 : ℝ) 1, t < W_fnR τ ∧ W_fnR τ ≤ w := by
    intro τ hτ
    have hy := hy_mem τ hτ
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos hy.1
    have hW_pos : 0 < W_fnR τ := by
      dsimp [W_fnR]
      have hsq_gt : y_fn τ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := by
        calc y_fn τ = Real.sqrt (y_fn τ ^ 2) := (Real.sqrt_sq (le_of_lt hy_pos)).symm
          _ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
      exact mul_pos (by positivity) (sub_pos.mpr hsq_gt)
    have hU_eq : 1 / W_fnR τ - W_fnR τ / T ^ 2 = y_fn τ := by
      have hC := hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
      rw [hW_inv_real (y_fn τ) hy_pos] at hC
      have hreal : halfDiscU T (W_fnR τ : ℂ) = (((1 / W_fnR τ - W_fnR τ / T ^ 2 : ℝ) : ℂ)) := by
        dsimp [halfDiscU]; push_cast; ring
      change halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) at hC
      rw [hreal] at hC
      exact Complex.ofReal_injective hC
    have hstrict_dec : ∀ a b : ℝ, 0 < a → 0 < b → 1 / a - a / T ^ 2 < 1 / b - b / T ^ 2 → b < a := by
      intro a b ha hb hlt
      by_contra hle; push Not at hle
      have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hle
      have h2 : a / T ^ 2 ≤ b / T ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg T)
      linarith
    refine ⟨hstrict_dec (W_fnR τ) t hW_pos ht_pos (by rw [hU_eq]; exact hy.2), ?_⟩
    by_contra hgt; push Not at hgt
    have h1 : 1 / W_fnR τ < 1 / w := one_div_lt_one_div_of_lt hw_pos hgt
    have h2 : w / T ^ 2 < W_fnR τ / T ^ 2 := div_lt_div_of_pos_right hgt (sq_pos_of_pos hT_pos)
    have : y_fn τ < U₀ := by dsimp [U₀]; linarith
    linarith [hy.1]
  have hlam_fn_mem : ∀ τ ∈ Ico (0 : ℝ) 1, lam_fn τ ∈ Ico r 1 := by
    intro τ hτ
    have hWb := hW_fnR_bounds τ hτ
    have hW12_pos : 0 < W_fnR τ + 1 / 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [lam_fn]
      have h1 : s / (w + 1 / 2) ≤ s / (W_fnR τ + 1 / 2) :=
        div_le_div_of_nonneg_left (le_of_lt hs_pos) hW12_pos (by linarith [hWb.2])
      have h2 : s / (w + 1 / 2) = r := by
        dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
      linarith
    · dsimp [lam_fn]
      rw [div_lt_one hW12_pos]
      have : t + 1 / 2 = s := by dsimp [t, ratPosLowerT]; ring
      linarith [hWb.1]
  have hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half := fun τ hτ => hrad_Vhalf (lam_fn τ) (hlam_fn_mem τ hτ)
  have hy_cont : ContinuousOn y_fn (Ico 0 1) :=
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.mul continuousOn_const))).div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      (fun τ hτ => by
        change 1 - τ * σ ≠ 0
        apply ne_of_gt (sub_pos.mpr _)
        calc
          τ * σ < 1 * σ := mul_lt_mul_of_pos_right hτ.2 hσ0
          _ < 1 := by simpa only [one_mul] using hσ1)
  have hW_cont : ContinuousOn W_fnR (Ico 0 1) :=
    continuousOn_const.mul (((hy_cont.pow 2).add continuousOn_const).sqrt.sub hy_cont)
  have hlam_fn_cont : ContinuousOn lam_fn (Ico 0 1) :=
    continuousOn_const.div (hW_cont.add continuousOn_const)
      (fun τ hτ => by
        change W_fnR τ + 1 / 2 ≠ 0
        exact (add_pos ((lt_trans ht_pos (hW_fnR_bounds τ hτ).1)) (by norm_num)).ne')
  have hγ₀_cont : ContinuousOn γ₀ (Ico 0 1) := by
    refine hinv.2.1.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn.comp hlam_fn_cont (mapsTo_univ _ _)).mul continuousOn_const) ?_
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ]
  have hγ₀_0 : γ₀ 0 = zstar := by
    have hy0 : y_fn 0 = U₀ := by dsimp [y_fn]; ring
    have hW0 : W_fnR 0 = w := by
      have hC := hW_inv_real U₀ hU₀_pos
      have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
      have hw_HT : (w : ℂ) ∈ H_T := ⟨by simpa using hw_pos, by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]; exact hT_gt_w⟩
      have hleft := hU_left (w : ℂ) hw_HT
      rw [hUw, hC] at hleft
      have hEq := Complex.ofReal_injective hleft
      simpa [W_fnR, hy0] using hEq
    have hlam0 : lam_fn 0 = r := by
      dsimp [lam_fn]; rw [hW0]; dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
    dsimp [γ₀, zstar]; rw [hlam0]
  have hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    have hPγ : P.eval (γ₀ τ) = (lam_fn τ : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ])
    have hWlam : W_targ ((lam_fn τ : ℂ) * v) = (W_fnR τ : ℂ) := by
      have hlam_fn_pos : 0 < lam_fn τ := lt_of_lt_of_le hr0 h1.1
      have hW12_ne : (W_fnR τ : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at hre
        linarith [(hW_fnR_bounds τ hτ).1]
      dsimp [W_targ, lam_fn]
      push_cast
      field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos), hW12_ne]
      ring
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos (hy_mem τ hτ).1
    have hU_W : halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) := by
      rw [← hW_inv_real (y_fn τ) hy_pos]
      exact hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
    dsimp [μ, κ]
    rw [hPγ, hWlam, hU_W]
    dsimp [y_fn]
    have hden_ne : (1 - (τ : ℂ) * (σ : ℂ)) ≠ 0 := by
      have : (1 - τ * σ : ℝ) ≠ 0 := by nlinarith [hτ.2, hσ0, hσ1]
      exact_mod_cast this
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    push_cast
    field_simp [hden_ne, hU0c]
    ring
  have hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    have hy_lim : Tendsto y_fn (𝓝[<] 1) (𝓝 U₁) := by
      have hc : ContinuousAt y_fn 1 :=
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).div
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by
            change 1 - 1 * σ ≠ 0
            simpa only [one_mul] using (sub_pos.mpr hσ1).ne')
      have hval : y_fn 1 = U₁ := by dsimp [y_fn]; simpa [one_mul] using hU1_eq
      exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hW_lim : Tendsto W_fnR (𝓝[<] 1) (𝓝 t) := by
      have ht_HT : (t : ℂ) ∈ H_T := ⟨by simpa using ht_pos,
        by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; exact lt_trans hw_gt_t hT_gt_w⟩
      have hUt : halfDiscU T (t : ℂ) = (U₁ : ℂ) := by dsimp [halfDiscU, U₁]; push_cast; ring
      have hW_U1 : (T ^ 2 / 2) * (Real.sqrt (U₁ ^ 2 + 4 / T ^ 2) - U₁) = t := by
        have hleft := hU_left (t : ℂ) ht_HT
        rw [hUt, hW_inv_real U₁ hU₁_pos] at hleft
        exact Complex.ofReal_injective hleft
      have hc : ContinuousAt (fun y : ℝ => (T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y)) U₁ :=
        continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).sqrt.sub continuousAt_id)
      exact (hW_U1 ▸ hc.tendsto).comp hy_lim
    have hlam_fn_lim : Tendsto lam_fn (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun W : ℝ => s / (W + 1 / 2)) t :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by
            change t + 1 / 2 ≠ 0
            exact (add_pos ht_pos (by norm_num)).ne')
        have hval : s / (t + 1 / 2) = 1 := by
          dsimp [t, ratPosLowerT]; field_simp [ne_of_gt hs_pos]; ring
        exact (hval ▸ hc.tendsto).comp hW_lim
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact (hlam_fn_mem τ ⟨le_of_lt hτ.1, hτ.2⟩).2
    exact hsing.2.2.2.comp hlam_fn_lim
  exact ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩

end DualSmale.Proofs
end

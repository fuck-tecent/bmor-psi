import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5bGreenMarkov1
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

private lemma blaschke_div_step (g : ℂ → ℂ) (hg_d : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1)
    (a : ℂ) (ha : ‖a‖ < 1) (hga0 : g a = 0) :
    ∃ g₁ : ℂ → ℂ, DifferentiableOn ℂ g₁ (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g₁ ζ‖ ≤ 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - star a * ζ)) * g₁ ζ) := by
  have h1m_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - star a * ζ ≠ 0 := fun ζ hζ h0 => by
    have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
    nlinarith [norm_nonneg a, norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  let g₁ : ℂ → ℂ := fun ζ => dslope g a ζ * (1 - star a * ζ)
  have hg₁_d : DifferentiableOn ℂ g₁ (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha))).mpr hg_d).mul
      ((differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul differentiableOn_id))
  have hg_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - star a * ζ)) * g₁ ζ := fun ζ hζ => by
    dsimp [g₁]
    have h1 : (ζ - a) * dslope g a ζ = g ζ := by
      have := sub_smul_dslope g a ζ; rw [hga0, sub_zero, smul_eq_mul] at this; exact this
    have h1m' : 1 - (starRingEnd ℂ) a * ζ ≠ 0 := h1m_ne ζ hζ
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ h1m', h1]
  have hg₁_le1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g₁ ζ‖ ≤ 1 := by
    intro ζ hζ
    have hbd_ρ : ∀ ρ : ℝ, max ‖a‖ ‖ζ‖ < ρ → ρ < 1 → ‖g₁ ζ‖ ≤ (1 - ‖a‖ * ρ) / (ρ - ‖a‖) := by
      intro ρ hρ_lo hρ1
      have ha_lt_ρ : ‖a‖ < ρ := lt_of_le_of_lt (le_max_left _ _) hρ_lo
      have hζ_lt_ρ : ‖ζ‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hρ_lo
      have hsph : ∀ u ∈ Metric.sphere (0 : ℂ) ρ, ‖g₁ u‖ ≤ (1 - ‖a‖ * ρ) / (ρ - ‖a‖) := fun u hu => by
        have hu_n : ‖u‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hu
        have hu_B : u ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu_n]; exact hρ1
        have hmob_lo : (ρ - ‖a‖) / (1 - ‖a‖ * ρ) ≤ ‖(u - a) / (1 - star a * u)‖ := by
          have h1ma_pos : 0 < 1 - ‖a‖ * ρ := by nlinarith [norm_nonneg a]
          have hden_pos : 0 < ‖1 - star a * u‖ := norm_pos_iff.mpr (h1m_ne u hu_B)
          rw [norm_div, div_le_div_iff₀ h1ma_pos hden_pos]
          have hsq_diff : (1 - ‖a‖ * ρ) ^ 2 * ‖u - a‖ ^ 2 - (ρ - ‖a‖) ^ 2 * ‖1 - star a * u‖ ^ 2 =
              2 * (1 - ρ ^ 2) * (1 - ‖a‖ ^ 2) * (‖a‖ * ρ - (star a * u).re) := by
            have h1' : ‖u - a‖ ^ 2 = ρ ^ 2 + ‖a‖ ^ 2 - 2 * (star a * u).re := by
              rw [← hu_n, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
                Complex.conj_re, Complex.conj_im]; ring
            have h2' : ‖1 - star a * u‖ ^ 2 = 1 + ‖a‖ ^ 2 * ρ ^ 2 - 2 * (star a * u).re := by
              have h3 : ‖star a * u‖ ^ 2 = ‖a‖ ^ 2 * ρ ^ 2 := by rw [norm_mul, norm_star, hu_n, mul_pow]
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
              have h4 : (star a * u).re ^ 2 + (star a * u).im ^ 2 = ‖a‖ ^ 2 * ρ ^ 2 := by
                rw [← h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              linarith
            rw [h1', h2']; ring
          have hre_le : (star a * u).re ≤ ‖a‖ * ρ := by
            calc (star a * u).re ≤ ‖star a * u‖ := Complex.re_le_norm _
              _ = ‖a‖ * ρ := by rw [norm_mul, norm_star, hu_n]
          have hnn : 0 ≤ (1 - ‖a‖ * ρ) ^ 2 * ‖u - a‖ ^ 2 - (ρ - ‖a‖) ^ 2 * ‖1 - star a * u‖ ^ 2 := by
            rw [hsq_diff]
            have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
            have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
            have : 0 ≤ ‖a‖ * ρ - (star a * u).re := by linarith
            positivity
          nlinarith [mul_nonneg h1ma_pos.le (norm_nonneg (u - a)), mul_nonneg (sub_pos.mpr ha_lt_ρ).le hden_pos.le]
        have h1 := congrArg norm (hg_eq u hu_B)
        rw [norm_mul] at h1
        have hle1 := hg_le1 u hu_B
        rw [h1] at hle1
        have hprod : ((ρ - ‖a‖) / (1 - ‖a‖ * ρ)) * ‖g₁ u‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hmob_lo (norm_nonneg _)).trans hle1
        rw [le_div_iff₀ (by linarith : 0 < ρ - ‖a‖)]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith [norm_nonneg a] : 0 < 1 - ‖a‖ * ρ)] at hprod
        linarith
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ⟨hg₁_d.mono (Metric.ball_subset_ball hρ1.le), (hg₁_d.mono (closedBall_subset_ball hρ1)).continuousOn.mono closure_ball_subset_closedBall⟩
        (fun u hu => hsph u (frontier_ball_subset_sphere hu)) (subset_closure (by rw [mem_ball_zero_iff]; exact hζ_lt_ρ))
    have hlim_1 : Tendsto (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) 1 :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.div
          ((continuous_id : Continuous fun ρ : ℝ => ρ).sub continuous_const).continuousAt (sub_ne_zero.mpr ha.ne')
      have hval : (1 - ‖a‖ * 1) / (1 - ‖a‖) = 1 := by rw [mul_one, div_self (sub_ne_zero.mpr ha.ne')]
      have ht1 : Tendsto (fun ρ : ℝ => (1 - ‖a‖ * ρ) / (ρ - ‖a‖)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 - ‖a‖ * 1) / (1 - ‖a‖))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at ht1
    exact ge_of_tendsto hlim_1 (Filter.eventually_of_mem (Ioo_mem_nhdsLT (max_lt ha (mem_ball_zero_iff.mp hζ)))
      fun ρ hρ => hbd_ρ ρ hρ.1 hρ.2)
  exact ⟨g₁, hg₁_d, hg₁_le1, hg_eq⟩

private lemma blaschke_prod_analyticOrderAt {U : Set ℂ} {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ U (Metric.ball 0 1)) (hφ_inj : InjOn φ U)
    {c₀ : ℂ} (hc₀_U : c₀ ∈ U) (T : Multiset ℂ) (hT : ∀ c ∈ T, c ∈ U) :
    AnalyticAt ℂ (fun ζ => (T.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) (φ c₀) ∧
    analyticOrderAt (fun ζ => (T.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) (φ c₀) =
      ((Multiset.count c₀ T : ℕ) : ENat) := by
  have ha₀ : ‖φ c₀‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hc₀_U)
  induction T using Multiset.induction_on with
  | empty =>
    refine ⟨analyticAt_const, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero, Nat.cast_zero]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | cons c T' ihT =>
    have hcU := hT c (Multiset.mem_cons_self c T')
    have h1m : 1 - star (φ c) * φ c₀ ≠ 0 := fun h0 => by
      have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (φ c), norm_nonneg (φ c₀), mem_ball_zero_iff.mp (hφ_maps hcU), ha₀]
    have hnum_an : AnalyticAt ℂ (fun ζ => ζ - φ c) (φ c₀) := analyticAt_id.sub analyticAt_const
    have hden_an : AnalyticAt ℂ (fun ζ => 1 - star (φ c) * ζ) (φ c₀) :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hfac_an : AnalyticAt ℂ (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c₀) :=
      hnum_an.div hden_an h1m
    obtain ⟨hT'_an, hT'_ord⟩ := ihT (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc'))
    have hmul_eq : (fun ζ => ((c ::ₘ T').map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) =
        (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) * (fun ζ => (T'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) := by
      ext ζ; simp
    rw [hmul_eq]
    refine ⟨hfac_an.mul hT'_an, ?_⟩
    rw [analyticOrderAt_mul hfac_an hT'_an, hT'_ord]
    by_cases hceq : c = c₀
    · subst hceq
      have hfac_ord : analyticOrderAt (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c) = 1 := by
        have hfeq : (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) =
            (fun ζ => ζ - φ c) * (fun ζ => (1 - star (φ c) * ζ)⁻¹) := by ext ζ; simp [div_eq_mul_inv]
        have hsub_an : AnalyticAt ℂ (fun ζ => ζ - φ c) (φ c) := analyticAt_id.sub analyticAt_const
        have hinv_an : AnalyticAt ℂ (fun ζ => (1 - star (φ c) * ζ)⁻¹) (φ c) :=
          (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv h1m
        have hsub_ord : analyticOrderAt (fun ζ => ζ - φ c) (φ c) = 1 :=
          (hsub_an.analyticOrderAt_eq_natCast (n := 1)).mpr
            ⟨fun _ => (1 : ℂ), analyticAt_const, one_ne_zero, Eventually.of_forall fun ζ => by simp⟩
        rw [hfeq, analyticOrderAt_mul hsub_an hinv_an,
          hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero h1m), add_zero, hsub_ord]
      rw [hfac_ord, Multiset.count_cons_self]; push_cast; ring
    · have hne_φ : φ c₀ - φ c ≠ 0 := sub_ne_zero.mpr fun h0 => hceq (hφ_inj hc₀_U hcU h0).symm
      have hfac_ord : analyticOrderAt (fun ζ => (ζ - φ c) / (1 - star (φ c) * ζ)) (φ c₀) = 0 :=
        hfac_an.analyticOrderAt_eq_zero.mpr (div_ne_zero hne_φ h1m)
      rw [hfac_ord, zero_add, Multiset.count_cons_of_ne (Ne.symm hceq)]

set_option maxHeartbeats 3200000 in
theorem greenSum_le_log_markov_div_deriv
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {A p₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (hp₀ : P.eval p₀ ∈ Metric.ball A r)
    (hbound : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀, ‖P.derivative.eval z‖ ≤ M)
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    (hξ_bij : BijOn ξ (connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) rightHalfPlane)
    (K : Multiset ℂ) (hK_le : K ≤ (criticalCopies P).filter (fun c => c ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀))
    {z : ℂ} (hz : z ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀) (hz_reg : P.derivative.eval z ≠ 0) :
    (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum ≤
      Real.log M - Real.log ‖P.derivative.eval z‖ := by
  let U := connectedComponentIn (P.eval ⁻¹' Metric.ball A r) p₀
  have hU_open : IsOpen U := (isOpen_ball.preimage P.continuous).connectedComponentIn
  have hU_nh : HasNoHoles U := by
    convert hasNoHoles_polySublevel_component P A r (by rw [hP.1]; omega) (by simpa [mem_ball, dist_eq_norm] using hp₀) using 2
    ext z; simp [mem_ball, dist_eq_norm]

  let cay : ℂ → ℂ := fun W => (W - 1) / (W + 1)
  have hcay_den : ∀ W ∈ rightHalfPlane, W + 1 ≠ 0 := fun W hW h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [show 0 < W.re from hW]
  let φ : ℂ → ℂ := fun w => cay (ξ w)
  have hφ_bij : BijOn φ U (Metric.ball 0 1) := by
    refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun ζ hζ => ?_⟩
    · rw [mem_ball_zero_iff]; dsimp [φ, cay]; rw [norm_div, div_lt_one (norm_pos_iff.mpr (hcay_den _ (hξ_bij.mapsTo hw)))]
      have hsq : ‖ξ w + 1‖ ^ 2 - ‖ξ w - 1‖ ^ 2 = 4 * (ξ w).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (ξ w + 1), norm_nonneg (ξ w - 1), show 0 < (ξ w).re from hξ_bij.mapsTo hw]
    · have hd1 := hcay_den _ (hξ_bij.mapsTo hw₁); have hd2 := hcay_den _ (hξ_bij.mapsTo hw₂)
      have hcross := (div_eq_div_iff hd1 hd2).mp heq
      exact hξ_bij.injOn hw₁ hw₂ (by linear_combination hcross / 2)
    · have h1m : 1 - ζ ≠ 0 := fun h0 => by
        have hlt := mem_ball_zero_iff.mp hζ; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
      set W : ℂ := (1 + ζ) / (1 - ζ)
      have hW : W ∈ rightHalfPlane := by
        change 0 < W.re; dsimp [W]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m]
        have hlt := mem_ball_zero_iff.mp hζ; have hnum : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
        have hden : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m); positivity
      obtain ⟨w, hwU, hξw⟩ := hξ_bij.surjOn hW
      refine ⟨w, hwU, ?_⟩; dsimp [φ, cay]; rw [hξw]; dsimp [W]; field_simp [h1m, hcay_den W hW]; ring
  let ψ : ℂ → ℂ := Function.invFunOn φ U
  have hψ_bij : BijOn ψ (Metric.ball 0 1) U :=
    ⟨fun ζ hζ => Function.invFunOn_mem (hφ_bij.surjOn hζ),
      hφ_bij.invOn_invFunOn.2.injOn,
      fun w hw => ⟨φ w, hφ_bij.mapsTo hw, hφ_bij.invOn_invFunOn.1 hw⟩⟩
  have hψφ : ∀ w ∈ U, ψ (φ w) = w := fun w hw => hφ_bij.injOn (hψ_bij.mapsTo (hφ_bij.mapsTo hw)) hw (hφ_bij.invOn_invFunOn.2 (hφ_bij.mapsTo hw))
  have hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ (ψ ζ) = ζ := fun ζ hζ => hφ_bij.invOn_invFunOn.2 hζ
  have hφ_diff : DifferentiableOn ℂ φ U :=
    (hξ_diff.sub (differentiableOn_const 1)).div (hξ_diff.add (differentiableOn_const 1)) (fun w hw => hcay_den _ (hξ_bij.mapsTo hw))
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    intro ζ hζ
    set w := ψ ζ
    have hwU : w ∈ U := hψ_bij.mapsTo hζ
    have hd_ne : deriv φ w ≠ 0 := deriv_ne_zero_of_injOn hU_open hφ_diff hφ_bij.injOn w hwU
    have hsd : HasStrictDerivAt φ (deriv φ w) w := (hφ_diff.analyticAt (hU_open.mem_nhds hwU)).hasStrictDerivAt
    let hsf := hsd.hasStrictFDerivAt_equiv hd_ne
    let e := hsf.toOpenPartialHomeomorph φ
    have hw_src : w ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
    have hζ_tgt : ζ ∈ e.target := by rw [← hφψ ζ hζ]; exact e.map_source hw_src
    have hev : ψ =ᶠ[𝓝 ζ] e.symm := by
      have hc := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hζ_tgt)
      have hleft : e.symm ζ = w := by rw [← hφψ ζ hζ]; exact e.left_inv hw_src
      filter_upwards [e.open_target.mem_nhds hζ_tgt,
        hc.tendsto.eventually (by rw [hleft]; exact hU_open.mem_nhds hwU)] with u hu1 hu2
      have h1 : φ (e.symm u) = u := e.right_inv hu1
      conv_lhs => rw [← h1]
      exact hψφ _ hu2
    have hloc := hsd.to_localInverse hd_ne
    rw [hφψ ζ hζ] at hloc
    exact (hloc.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

  have hmob_eq : ∀ w ∈ U, ∀ c ∈ U,
      ‖(ξ w - ξ c) / (ξ w + star (ξ c))‖ = ‖(φ w - φ c) / (1 - star (φ c) * φ w)‖ := by
    intro w hw c hc
    have h1 := hcay_den _ (hξ_bij.mapsTo hw); have h2 := hcay_den _ (hξ_bij.mapsTo hc)
    have h2s : star (ξ c) + 1 ≠ 0 := by intro h0; apply h2; have := congrArg star h0; simpa using this
    have hden_w : ξ w + star (ξ c) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this
      linarith [show 0 < (ξ w).re from hξ_bij.mapsTo hw, show 0 < (ξ c).re from hξ_bij.mapsTo hc]
    have hden_φ : 1 - star (φ c) * φ w ≠ 0 := fun h0 => by
      have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (φ c), norm_nonneg (φ w), mem_ball_zero_iff.mp (hφ_bij.mapsTo hc), mem_ball_zero_iff.mp (hφ_bij.mapsTo hw)]
    have halg : (φ w - φ c) / (1 - star (φ c) * φ w) =
        ((star (ξ c) + 1) / (ξ c + 1)) * ((ξ w - ξ c) / (ξ w + star (ξ c))) := by
      dsimp [φ, cay] at hden_φ ⊢
      simp only [Complex.star_def, map_div₀, map_sub, map_add, map_one] at h2s hden_w hden_φ ⊢
      rw [div_eq_iff hden_φ]; field_simp [h1, h2, h2s, hden_w]; ring
    have hns : ‖star (ξ c) + 1‖ = ‖ξ c + 1‖ := by
      have : star (ξ c) + 1 = star (ξ c + 1) := by simp
      rw [this, norm_star]
    have hunit : ‖(star (ξ c) + 1) / (ξ c + 1)‖ = 1 := by
      rw [norm_div, hns, div_self (norm_ne_zero_iff.mpr h2)]
    rw [halg, norm_mul, hunit, one_mul]

  have hP'_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hfac_ind : ∀ (S : Multiset ℂ), S ≤ (criticalCopies P).filter (fun c => c ∈ U) →
      ∃ gS : ℂ → ℂ, DifferentiableOn ℂ gS (Metric.ball 0 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖gS ζ‖ ≤ 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, P.derivative.eval (ψ ζ) / (M : ℂ) =
          (S.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS ζ) := by
    intro S hS
    induction S using Multiset.induction_on with
    | empty =>
      refine ⟨fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ),
        (P.derivative.differentiable.differentiableOn.comp hψ_diff (mapsTo_univ _ _)).div_const _,
        fun ζ hζ => by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]; exact hbound _ (hψ_bij.mapsTo hζ),
        fun _ _ => by simp⟩
    | cons c₀ S' ih =>
      obtain ⟨gS', hgS'_d, hgS'_le1, hgS'_eq⟩ := ih ((Multiset.le_cons_self S' c₀).trans hS)
      have hc₀_U : c₀ ∈ U := (Multiset.mem_filter.mp (Multiset.subset_of_le hS (Multiset.mem_cons_self c₀ S'))).2
      have ha₀ : ‖φ c₀‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hc₀_U)

      have hgS'_zero : gS' (φ c₀) = 0 := by
        by_contra hnz
        have hLHS_ord : analyticOrderAt (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) (φ c₀) =
            ((P.derivative.rootMultiplicity c₀ : ℕ) : ENat) := by
          have h1 : AnalyticAt ℂ (fun ζ => P.derivative.eval (ψ ζ)) (φ c₀) :=
            (P.derivative.differentiable.analyticAt _).comp (hψ_diff.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U)))
          have hdiv_eq : (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) = (fun ζ => P.derivative.eval (ψ ζ)) * (fun _ => ((M : ℂ)⁻¹)) := by
            ext ζ; simp [div_eq_mul_inv]
          rw [hdiv_eq, analyticOrderAt_mul h1 analyticAt_const,
            analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')), add_zero]
          have hdψ_nz : deriv ψ (φ c₀) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_bij.injOn (φ c₀) (hφ_bij.mapsTo hc₀_U)
          have hord := analyticOrderAt_poly_comp_bihol hP'_ne (hψ_diff.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U))) hdψ_nz
          rw [← Polynomial.count_roots]
          rwa [hψφ c₀ hc₀_U] at hord

        have hRHS_ord : analyticOrderAt (fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS' ζ) (φ c₀) =
            ((Multiset.count c₀ S' : ℕ) : ENat) := by
          obtain ⟨hpa, hpo⟩ := blaschke_prod_analyticOrderAt hφ_bij.mapsTo hφ_bij.injOn hc₀_U S'
            (fun c hc => (Multiset.mem_filter.mp (Multiset.subset_of_le ((Multiset.le_cons_self S' c₀).trans hS) hc)).2)
          have hgS'_an : AnalyticAt ℂ gS' (φ c₀) := hgS'_d.analyticAt (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U))
          change analyticOrderAt ((fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod) * gS') (φ c₀) = _
          rw [analyticOrderAt_mul hpa hgS'_an, hpo, hgS'_an.analyticOrderAt_eq_zero.mpr hnz, add_zero]
        have heq_ord : analyticOrderAt (fun ζ => P.derivative.eval (ψ ζ) / (M : ℂ)) (φ c₀) =
            analyticOrderAt (fun ζ => (S'.map (fun c => (ζ - φ c) / (1 - star (φ c) * ζ))).prod * gS' ζ) (φ c₀) :=
          analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hφ_bij.mapsTo hc₀_U)) hgS'_eq)
        rw [hLHS_ord, hRHS_ord] at heq_ord
        have hcnt_eq : P.derivative.rootMultiplicity c₀ = Multiset.count c₀ S' := by exact_mod_cast heq_ord
        have hcnt_le : Multiset.count c₀ (c₀ ::ₘ S') ≤ Multiset.count c₀ ((criticalCopies P).filter (fun c => c ∈ U)) :=
          Multiset.count_le_of_le c₀ hS
        rw [Multiset.count_cons_self, Multiset.count_filter_of_pos hc₀_U, criticalCopies, Polynomial.count_roots] at hcnt_le
        omega
      obtain ⟨gS, hgS_d, hgS_le1, hgS'_fac⟩ := blaschke_div_step gS' hgS'_d hgS'_le1 (φ c₀) ha₀ hgS'_zero
      refine ⟨gS, hgS_d, hgS_le1, fun ζ hζ => ?_⟩
      rw [hgS'_eq ζ hζ, hgS'_fac ζ hζ, Multiset.map_cons, Multiset.prod_cons]; ring
  obtain ⟨gK, _, hgK_le1, hgK_eq⟩ := hfac_ind K hK_le

  have hζB : φ z ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hz
  have hnorm_eq := congrArg norm (hgK_eq (φ z) hζB)
  rw [hψφ z hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, norm_mul] at hnorm_eq
  have hprod_norm : ‖(K.map (fun c => (φ z - φ c) / (1 - star (φ c) * φ z))).prod‖ =
      (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    have h1 : ∀ (T : Multiset ℂ), (∀ c ∈ T, c ∈ U) →
        ‖(T.map (fun c => (φ z - φ c) / (1 - star (φ c) * φ z))).prod‖ =
        (T.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := fun T hT => by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons c T' ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          ih (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc')), hmob_eq z hz c (hT c (Multiset.mem_cons_self c T'))]
    exact h1 K (fun c hc => (Multiset.mem_filter.mp (Multiset.subset_of_le hK_le hc)).2)
  rw [hprod_norm] at hnorm_eq
  have hprod_pos : 0 < (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    have h1 : 0 < ‖P.derivative.eval z‖ / M := div_pos (norm_pos_iff.mpr hz_reg) hM
    rw [hnorm_eq] at h1
    by_contra hle; push_neg at hle
    have hnn : 0 ≤ (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod :=
      Multiset.prod_nonneg fun y hy => by rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    have h0 : (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod = 0 := le_antisymm hle hnn
    rw [h0, zero_mul] at h1; exact lt_irrefl 0 h1
  have hle_prod : ‖P.derivative.eval z‖ / M ≤ (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod := by
    rw [hnorm_eq]; exact mul_le_of_le_one_right hprod_pos.le (hgK_le1 (φ z) hζB)
  have hlog := Real.log_le_log (div_pos (norm_pos_iff.mpr hz_reg) hM) hle_prod
  rw [Real.log_div (norm_ne_zero_iff.mpr hz_reg) hM.ne'] at hlog
  have hlog_prod : -Real.log (K.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod =
      (K.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum := by
    have h1 : ∀ (T : Multiset ℂ), (∀ c ∈ T, ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖ ≠ 0) →
        -Real.log (T.map (fun c => ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).prod =
        (T.map (fun c => -Real.log ‖(ξ z - ξ c) / (ξ z + star (ξ c))‖)).sum := fun T hT => by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons c T' ih =>
        have hnz1 := hT c (Multiset.mem_cons_self c T')
        have hnz2 : (T'.map (fun x => ‖(ξ z - ξ x) / (ξ z + star (ξ x))‖)).prod ≠ 0 := by
          intro h0; rcases Multiset.prod_eq_zero_iff.mp h0 with hm
          rcases Multiset.mem_map.mp hm with ⟨x, hx, hx0⟩; exact hT x (Multiset.mem_cons_of_mem hx) hx0
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.log_mul hnz1 hnz2, neg_add,
          ih (fun c' hc' => hT c' (Multiset.mem_cons_of_mem hc'))]
    exact h1 K fun c hc h0 => by
      have : (0 : ℝ) ∈ K.map (fun x => ‖(ξ z - ξ x) / (ξ z + star (ξ x))‖) := Multiset.mem_map.mpr ⟨c, hc, h0⟩
      rw [Multiset.prod_eq_zero this] at hprod_pos; exact lt_irrefl 0 hprod_pos
  linarith

lemma integral_ball_one_log_norm_sq :
    (∫ w in Metric.ball (0 : ℂ) 1, (Real.log ‖w‖) ^ 2) = Real.pi / 2 := by

  rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]

  have hr_int : IntegrableOn (fun r : ℝ => r * (Real.log r) ^ 2) (Set.Ioo 0 1) volume ∧
      (∫ r in Set.Ioo (0 : ℝ) 1, r * (Real.log r) ^ 2) = 1 / 4 := by
    let F : ℝ → ℝ := fun r => (r ^ 2 / 4) * (2 * (Real.log r) ^ 2 - 2 * Real.log r + 1)
    have hF_d : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (r * (Real.log r) ^ 2) r := fun r hr => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (r / 2) r := by
        have := (hasDerivAt_pow 2 r).div_const 4; convert this using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => 2 * (Real.log x) ^ 2 - 2 * Real.log x + 1)
          (4 * Real.log r / r - 2 / r) r := by
        have hl := Real.hasDerivAt_log hr.1.ne'
        have ha := ((hl.pow 2).const_mul 2).sub (hl.const_mul 2) |>.add_const 1
        convert ha using 1; field_simp [hr.1.ne']; ring
      have h3 := h1.mul h2
      convert h3 using 1; field_simp [hr.1.ne']; ring
    have hlog_bd : ∀ r : ℝ, 0 < r → r < 1 → |Real.log r| ≤ 2 / Real.sqrt r := fun r hr0 hr1 => by
      rw [abs_of_neg (Real.log_neg hr0 hr1)]
      have h1 : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr0))
      rw [Real.log_inv, Real.log_sqrt hr0.le] at h1
      rw [div_eq_mul_inv]; linarith
    have hF_lim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h5 : Tendsto (fun r : ℝ => 5 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (5 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (a := fun r => 5 * r) ?_ h5
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      rw [Real.norm_eq_abs]; dsimp [F]
      have h1 := hlog_bd r hr.1 hr.2
      have hsq_rt : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
      have h2 : (Real.log r) ^ 2 ≤ 4 / r := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, hsq_rt] at this; norm_num at this; exact this
      have h3 : |Real.log r| ≤ 2 / r := by
        have hrt_ge : r ≤ Real.sqrt r := by nlinarith [hr.1, hr.2, Real.sqrt_nonneg r, hsq_rt]
        exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hr.1 hrt_ge)
      have habs : |2 * (Real.log r) ^ 2 - 2 * Real.log r + 1| ≤ 8 / r + 4 / r + 1 := by
        have h8 : 2 * (4 / r) = 8 / r := by ring
        have h4 : 2 * (2 / r) = 4 / r := by ring
        calc |2 * (Real.log r) ^ 2 - 2 * Real.log r + 1|
            ≤ |2 * (Real.log r) ^ 2 - 2 * Real.log r| + |1| := abs_add_le _ _
          _ ≤ |2 * (Real.log r) ^ 2| + |2 * Real.log r| + 1 := by rw [abs_one]; linarith [abs_sub (2 * (Real.log r) ^ 2) (2 * Real.log r)]
          _ = 2 * (Real.log r) ^ 2 + 2 * |Real.log r| + 1 := by rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 8 / r + 4 / r + 1 := by linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 4)]
      have hmul := mul_le_mul_of_nonneg_left habs (show 0 ≤ r ^ 2 / 4 by positivity)
      have hrew : r ^ 2 / 4 * (8 / r + 4 / r + 1) = 3 * r + r ^ 2 / 4 := by field_simp [hr.1.ne']; ring
      rw [hrew] at hmul; nlinarith [hr.1, hr.2]
    have hF_c1 : ContinuousAt F 1 := by
      dsimp [F]
      exact ((continuous_pow 2).div_const 4).continuousAt.mul
        ((((Real.continuousAt_log one_ne_zero).pow 2).const_mul 2).sub ((Real.continuousAt_log one_ne_zero).const_mul 2) |>.add continuousAt_const)
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 1 / 4 := by simp [F]
    have hint : IntegrableOn (fun r : ℝ => r * (Real.log r) ^ 2) (Set.Ioo 0 1) volume := by
      have hdom : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Set.Ioo 0 1) volume := integrableOn_const (by simp)
      refine hdom.mono' (measurable_id.mul ((Real.measurable_log).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
      have h1 := hlog_bd r hr.1 hr.2
      have h2 : (Real.log r) ^ 2 ≤ 4 / r := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, Real.sq_sqrt hr.1.le] at this; norm_num at this; exact this
      have h3 := mul_le_mul_of_nonneg_left h2 hr.1.le
      rwa [mul_div_cancel₀ _ hr.1.ne'] at h3
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [ContinuousWithinAt, hF0]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hF_lim0 ε hε)
        rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨δ, hδ, fun x ⟨hxB, hxI⟩ => ?_⟩
        rcases eq_or_lt_of_le hxI.1 with rfl | hx0
        · simpa [hF0] using hε
        · exact hδ_sub ⟨hxB, hx0⟩
      · rcases eq_or_lt_of_le hr.2 with rfl | hr1
        · exact hF_c1.continuousWithinAt
        · exact (hF_d r ⟨hr0, hr1⟩).continuousAt.continuousWithinAt
    have heq : (∫ r in Set.Ioo (0 : ℝ) 1, r * (Real.log r) ^ 2) = 1 / 4 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_d
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint),
        hF1, hF0, sub_zero]
    exact ⟨hint, heq⟩
  have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * (Real.log p.1) ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (by simp)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [mul_one] using hr_int.1.mul_prod hconst
  have heq_ind : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun w => (Real.log ‖w‖) ^ 2) (Complex.polarCoord.symm p))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => p.1 * (Real.log p.1) ^ 2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
    have hρ_pos : 0 < ρ := hρ0
    dsimp only
    by_cases hρ1 : ρ < 1
    · have hmem : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]; exact hρ1
      have hmemP : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hρ1⟩, hθ⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmemP, smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]
    · have hnot : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ_pos]; exact hρ1
      have hnotP : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ1 h.1.2
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnotP, smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq_ind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl),
    Measure.volume_eq_prod, setIntegral_prod _ hint_box]
  simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
    show Real.pi - -Real.pi = 2 * Real.pi by ring, integral_const_mul, hr_int.2]
  ring

lemma integral_ball_log_sub_sq_le {u : ℂ} (hu : ‖u‖ < 1 / 2) {t : ℝ} (ht0 : 0 < t) (ht12 : t ≤ 1 / 2) :
    IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball (0 : ℂ) t) volume ∧
    (∫ z in Metric.ball (0 : ℂ) t, (Real.log ‖z - u‖) ^ 2) ≤ Real.pi / 2 := by
  have hsub : Metric.ball (0 : ℂ) t ⊆ Metric.ball u 1 := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z‖ < t := mem_ball_zero_iff.mp hz
    calc ‖z - u‖ ≤ ‖z‖ + ‖u‖ := norm_sub_le _ _
      _ < 1 := by linarith
  have hint_ball1 : IntegrableOn (fun w : ℂ => (Real.log ‖w‖) ^ 2) (Metric.ball (0 : ℂ) 1) volume := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [integral_ball_one_log_norm_sq] at h0
    linarith [Real.pi_pos]
  have hind_eq : ∀ z : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2) (z - u) =
      (Metric.ball u 1).indicator (fun w : ℂ => (Real.log ‖w - u‖) ^ 2) z := fun z => by
    by_cases hz : z ∈ Metric.ball u 1
    · have hz' : z - u ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
    · have hz' : z - u ∉ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
  have hint_shift : IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball u 1) volume := by
    have h1 : Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => (Real.log ‖w‖) ^ 2)) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_ball1
    exact (integrable_indicator_iff isOpen_ball.measurableSet).mp
      ((h1.comp_sub_right u).congr (Eventually.of_forall hind_eq))
  have hint_t : IntegrableOn (fun z : ℂ => (Real.log ‖z - u‖) ^ 2) (Metric.ball (0 : ℂ) t) volume :=
    hint_shift.mono_set hsub
  refine ⟨hint_t, ?_⟩
  have hmono : (∫ z in Metric.ball (0 : ℂ) t, (Real.log ‖z - u‖) ^ 2) ≤
      ∫ z in Metric.ball u 1, (Real.log ‖z - u‖) ^ 2 :=
    setIntegral_mono_set hint_shift (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hsub hx)
  have hshift_eq : (∫ z in Metric.ball u 1, (Real.log ‖z - u‖) ^ 2) =
      ∫ w in Metric.ball (0 : ℂ) 1, (Real.log ‖w‖) ^ 2 := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator isOpen_ball.measurableSet,
      ← MeasureTheory.integral_sub_right_eq_self (f := fun w : ℂ => (Metric.ball (0 : ℂ) 1).indicator (fun x => (Real.log ‖x‖) ^ 2) w) u]
    congr 1; ext z; exact (hind_eq z).symm
  rw [hshift_eq, integral_ball_one_log_norm_sq] at hmono
  exact hmono

lemma integral_ball_re_linear_sq (a : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ z in Metric.ball (0 : ℂ) t, ((a * z).re) ^ 2) = Real.pi * ‖a‖ ^ 2 * t ^ 4 / 4 := by
  rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  have hpc : Continuous Complex.polarCoord.symm := by
    have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
      ext ⟨ρ, θ⟩; simp [Complex.polarCoord_symm_apply]
    rw [this]; fun_prop
  have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * ((a * Complex.polarCoord.symm p).re) ^ 2)
      (Set.Ioo 0 t ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hcomp : IsCompact (Set.Icc 0 t ×ˢ Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
    exact ((continuous_fst.mul ((Complex.continuous_re.comp (continuous_const.mul hpc)).pow 2)).continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) t).indicator (fun z => ((a * z).re) ^ 2) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * ((a * Complex.polarCoord.symm p).re) ^ 2 := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hρ0 : 0 < ρ
      · by_cases hρt : ρ < t
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρt⟩, hθ⟩
          have hball : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) t := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρt
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Set.indicator_of_mem hball, smul_eq_mul]
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρt h.1.2
          have hball : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) t := by
            rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρt
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hball, smul_zero]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
        have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [htarget, hcongr, Measure.volume_eq_prod, setIntegral_prod _ hint_box]
  have hinner : ∀ ρ : ℝ, (∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ((a * Complex.polarCoord.symm (ρ, θ)).re) ^ 2) =
      Real.pi * ‖a‖ ^ 2 * ρ ^ 3 := by
    intro ρ
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hpt : ∀ θ : ℝ, ρ * ((a * Complex.polarCoord.symm (ρ, θ)).re) ^ 2 =
        ρ ^ 3 * (a.re ^ 2 * Real.cos θ ^ 2 - 2 * a.re * a.im * (Real.cos θ * Real.sin θ) + a.im ^ 2 * Real.sin θ ^ 2) := by
      intro θ
      simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hcos2 : (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2) = Real.pi := by
      have h1 : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
        rw [Real.cos_two_mul]; ring
      simp_rw [h1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ => θ / 2 + Real.sin (2 * θ) / 4) (f' := fun θ => (1 + Real.cos (2 * θ)) / 2)
        (fun θ _ => by
          have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
          have hd2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
            have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
            exact (hmul.sin.div_const 4).congr_deriv (by ring)
          exact (hd1.add hd2).congr_deriv (by ring))
        ((by fun_prop : Continuous (fun θ : ℝ => (1 + Real.cos (2 * θ)) / 2)).intervalIntegrable (-Real.pi) Real.pi)
      rw [hftc]
      simp [Real.sin_neg, show 2 * Real.pi = (2 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi]; ring
    have hsin2 : (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2) = Real.pi := by
      have h1 : ∀ θ : ℝ, Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := fun θ => by linarith [Real.sin_sq_add_cos_sq θ]
      simp_rw [h1]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        ((by fun_prop : Continuous (fun θ : ℝ => Real.cos θ ^ 2)).intervalIntegrable (-Real.pi) Real.pi),
        intervalIntegral.integral_const, smul_eq_mul, hcos2]; ring
    have hcs0 : (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ) = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ => Real.sin θ ^ 2 / 2) (f' := fun θ => Real.cos θ * Real.sin θ)
        (fun θ _ => (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv (by ring))
        ((by fun_prop : Continuous (fun θ : ℝ => Real.cos θ * Real.sin θ)).intervalIntegrable (-Real.pi) Real.pi)
      rw [hftc]; simp [Real.sin_neg, Real.sin_pi]
    have hi1 : IntervalIntegrable (fun θ => a.re ^ 2 * Real.cos θ ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => 2 * a.re * a.im * (Real.cos θ * Real.sin θ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => a.im ^ 2 * Real.sin θ ^ 2) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcos2, hcs0, hsin2]
    have ha2 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linear_combination Real.pi * ρ ^ 3 * ha2
  simp_rw [hinner]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_const_mul]
  have hpow3 : (∫ ρ in (0 : ℝ)..t, ρ ^ 3) = t ^ 4 / 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ : ℝ => ρ ^ 4 / 4) (f' := fun ρ => ρ ^ 3)
      (fun ρ _ => ((hasDerivAt_pow 4 ρ).div_const 4).congr_deriv (by ring))
      ((continuous_pow 3).intervalIntegrable 0 t)
    simpa using hftc
  rw [hpow3]; ring

end DualSmale.Step5a
end

import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3e1
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3e2a
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner4
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TailAndSection6

/-!
# Section 6 Regime 3 Final Assembly (`10^15 < k → False`)

Combines:
- `build_regime3_setup` (`Regime3d.lean`),
- `lemma_6_2_c_L2_area_averages` (`Sec6Inner4.lean`) and `r3_site_inv_ball_avg` (`Regime3e2a.lean`),
- `r3_radial_avg_of_ball` (`Regime3e2a.lean`) + `markov_four_good_radius` (`Section6Analytic.lean`),
- `r3_acf_lower_for_radius` (`Regime3e1.lean`),
- `r3_Lpsi_good_bound` + `r3_Lpsi_cos_bound` (proved below via `lemma_6_2_b_F_and_wderiv_asymptotics`,
  FTC on `[0, R₀ / 2]`, `r3_sum_cube_le_sq_three_halves`, and Cauchy–Schwarz on the bad angle set),
- `r3_zlog_inside_bound` and `r3_zlog_outside_bound` (`Regime3e2a.lean`),
- `thm_1_1_fourier_upper_bound_assembly` (`TailAndSection6.lean`),
to derive `1.98 ≤ 1.60` and hence `False`.
-/

noncomputable section

namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

private lemma r3_N_big {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) : (10 : ℝ) ^ 99 ≤ (S.N : ℝ) := by
  have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (S.N : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith [S.hd_big])) S.hN_ge
  have h3 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
  exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left S.hd_big (by norm_num)) h1)

set_option maxHeartbeats 4000000 in
/-- On the good circle set (`S_inv ≤ 1/64` and `log ‖E_s‖ ≥ -R₀/4`), the tail term
    `F(z(s)) - I_main(s) = F(z(s + R₀/2))` is exponentially small compared to `M0(s)`, so
    `lemma_6_2_b_F_and_wderiv_asymptotics` yields `|ℒ_Ψ(s)| ≤ 48 * S_inv(s) + 150 / N`. -/
lemma r3_Lpsi_good_bound {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) {s : ℂ}
    (hs_le : ‖s‖ ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ))
    (hE_ne : ∀ i : Fin D.S.k, D.zMap s ≠ D.S.x i)
    (hS_le : (∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹) ≤ 1 / 64)
    (hlogE_ge : -((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800) ≤ Real.log ‖D.E_poly.eval (D.zMap s)‖) :
    |Real.log ‖D.F_poly.eval (D.zMap s)‖ + s.re - Real.log (‖D.Z‖ / (D.S.N : ℝ)) -
      Real.log ‖D.E_poly.eval (D.zMap s)‖| ≤
      48 * (∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹) + 150 / (D.S.N : ℝ) := by
  have hN1 : 1 ≤ D.S.N := by have := D.S.hN_ge2; omega
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, hN_ge_A₀, _, _, _, _, hρin_pos, h1e7_lt, h2ρ_lt, _, _, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (D.S.N : ℝ) := r3_N_big D.S
  have hN_ne : (D.S.N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  set h₁ : ℝ := (10 : ℝ)⁻¹ ^ 3 / 400
  set R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200
  have hh₁_pos : 0 < h₁ := by dsimp [h₁]; positivity
  have hh₁_le : h₁ ≤ 1 / (64 * (3 : ℝ) ^ 2) := by dsimp [h₁]; norm_num
  have h2h₁_le : 2 * h₁ * (D.S.N : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [h₁]; nlinarith only [hN_pos]
  have hs_h₁ : ‖s‖ ≤ h₁ * (D.S.N : ℝ) / 100 := by
    have hc : (10 : ℝ)⁻¹ ^ 9 ≤ h₁ / 100 := by dsimp [h₁]; norm_num
    exact hs_le.trans (by nlinarith only [hc, hN_pos])
  have h62b := lemma_6_2_b_F_and_wderiv_asymptotics hN1 (A₀ := 3) (h₀ := h₁)
    (by norm_num) hh₁_pos hh₁_le hN_ge_A₀ D.S.α D.S.hmean D.S.hα_bdd
    (D.S.hvc_le.trans (by norm_num)) D.S.x D.S.hx_ne D.β D.Z D.hZ_ne D.zMap
    (D.hzMap_diff.mono (Metric.ball_subset_ball h2h₁_le))
    (fun w hw => by
      have hs := D.hzMap_spec w (Metric.ball_subset_ball h2h₁_le hw)
      refine ⟨?_, hs.2⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw' : ‖w‖ < 2 * h₁ * (D.S.N : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
      calc ‖D.zMap w‖ ≤ (2 / (D.S.N : ℝ)) * ‖w‖ := hs.2.2.1
        _ < (2 / (D.S.N : ℝ)) * (2 * h₁ * (D.S.N : ℝ)) := mul_lt_mul_of_pos_left hw' (by positivity)
        _ = 4 * h₁ := by field_simp [hN_pos.ne']; ring)
    (fun w₁ hw₁ w₂ hw₂ => D.hzMap_bilip w₁ (Metric.ball_subset_ball h2h₁_le hw₁)
      w₂ (Metric.ball_subset_ball h2h₁_le hw₂))
    hs_h₁ hE_ne (hS_le.trans (by norm_num))
  obtain ⟨hM0_ne, hI_rat, _, hlog_step⟩ := h62b
  set F : ℂ → ℂ := fun z => D.Z * (factoredAntideriv D.S.α D.S.x D.β - factoredAntideriv D.S.α D.S.x z)
  set M0 : ℂ := (D.Z / (D.S.N : ℂ)) * Complex.exp (-s) * innerProd D.S.x (D.zMap s)
  set I_main : ℂ := (D.Z / (D.S.N : ℂ)) * Complex.exp (-s) *
    ∫ t in (0 : ℝ)..(h₁ * (D.S.N : ℝ)),
      Complex.exp (-(t : ℂ)) * innerProd D.S.x (D.zMap (s + (t : ℂ))) *
        (outerNu D.S.α (D.zMap (s + (t : ℂ))) / deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))))
  set S_inv : ℝ := ∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹
  -- Step 1: Exact FTC identity `F (D.zMap s) - I_main = F (D.zMap (s + h₁ N))`:
  have hσ_info := sigmaCoord_univalent_inverse (A₀ := 3) (h₀ := (10 : ℝ)⁻¹ ^ 3)
    (by norm_num) (by positivity) (by norm_num) hN_ge_A₀ D.S.α D.S.hmean D.S.hα_bdd
    (D.S.hvc_le.trans (by norm_num))
  obtain ⟨_, _, hσ_diff, hσ_prop, _⟩ := hσ_info
  have hseg_big : ∀ t ∈ Set.Icc (0 : ℝ) (h₁ * (D.S.N : ℝ)),
      s + (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖s + (t : ℂ)‖ ≤ ‖s‖ + t :=
      (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
    dsimp [h₁] at hs_h₁ ht ⊢; linarith only [htri, hs_h₁, ht.2, hN_pos]
  have hftc_eq : F (D.zMap s) - I_main = F (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ))) := by
    let g : ℝ → ℂ := fun t => -F (D.zMap (s + (t : ℂ)))
    let g' : ℝ → ℂ := fun t => (D.Z / (D.S.N : ℂ)) * Complex.exp (-s) *
      (Complex.exp (-(t : ℂ)) * innerProd D.S.x (D.zMap (s + (t : ℂ))) *
        (outerNu D.S.α (D.zMap (s + (t : ℂ))) / deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ)))))
    have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (h₁ * (D.S.N : ℝ)), HasDerivAt g (g' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ h₁ * (D.S.N : ℝ))] at ht
      have hw_big := hseg_big t ht
      have hw_sp := D.hzMap_spec (s + (t : ℂ)) hw_big
      have hσp := hσ_prop (D.zMap (s + (t : ℂ))) hw_sp.1
      have hd_add : HasDerivAt (fun w : ℂ => s + w) 1 (t : ℂ) :=
        (hasDerivAt_id (t : ℂ)).const_add s
      have hd_z : HasDerivAt (fun w : ℂ => D.zMap (s + w)) ((deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))))⁻¹) (t : ℂ) := by
        simpa [Function.comp_def, mul_one] using hw_sp.2.2.2.1.comp (t : ℂ) hd_add
      have hd_ant_c : HasDerivAt (fun w : ℂ => factoredAntideriv D.S.α D.S.x (D.zMap (s + w)))
          (outerProd D.S.α (D.zMap (s + (t : ℂ))) * innerProd D.S.x (D.zMap (s + (t : ℂ))) *
            (deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))))⁻¹) (t : ℂ) := by
        simpa [Function.comp_def] using (factoredAntideriv_hasDerivAt D.S.α D.S.x (D.zMap (s + (t : ℂ)))).2.comp (t : ℂ) hd_z
      have hd_ant : HasDerivAt (fun u : ℝ => factoredAntideriv D.S.α D.S.x (D.zMap (s + (u : ℂ))))
          (outerProd D.S.α (D.zMap (s + (t : ℂ))) * innerProd D.S.x (D.zMap (s + (t : ℂ))) *
            (deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))))⁻¹) t :=
        hd_ant_c.comp_ofReal
      have hg_eq : g = fun u : ℝ => D.Z * factoredAntideriv D.S.α D.S.x (D.zMap (s + (u : ℂ))) -
          D.Z * factoredAntideriv D.S.α D.S.x D.β := by ext u; dsimp [g, F]; ring
      rw [hg_eq]
      refine ((hd_ant.const_mul D.Z).sub_const _).congr_deriv ?_
      dsimp [g']
      rw [hσp.1, hw_sp.2.1, neg_add, Complex.exp_add]
      ring
    have hg'_int : IntervalIntegrable g' volume 0 (h₁ * (D.S.N : ℝ)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ h₁ * (D.S.N : ℝ))]
      have hz_cont : ContinuousOn (fun t : ℝ => D.zMap (s + (t : ℂ))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
        ContinuousOn.comp (g := D.zMap) (f := fun t : ℝ => s + (t : ℂ))
          D.hzMap_diff.continuousOn (continuousOn_const.add Complex.continuous_ofReal.continuousOn) hseg_big
      have hmaps_4h0 : Set.MapsTo (fun t : ℝ => D.zMap (s + (t : ℂ))) (Set.Icc 0 (h₁ * (D.S.N : ℝ)))
          (Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3)) := fun t ht => (D.hzMap_spec _ (hseg_big t ht)).1
      have hE_cont : ContinuousOn (fun t : ℝ => innerProd D.S.x (D.zMap (s + (t : ℂ)))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) := by
        have h1 : ContinuousOn (fun t : ℝ => D.E_poly.eval (D.zMap (s + (t : ℂ)))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
          D.E_poly.continuous.comp_continuousOn hz_cont
        exact h1.congr (fun t _ => (D.hE_eq _).symm)
      have hnu_cont : ContinuousOn (fun t : ℝ => outerNu D.S.α (D.zMap (s + (t : ℂ)))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) := by
        unfold outerNu
        refine continuousOn_finset_sum_aux Finset.univ
          (fun l (t : ℝ) => D.S.α l / (1 - D.S.α l * D.zMap (s + (t : ℂ)))) (fun l _ => ?_)
        have hden_c : ContinuousOn (fun t : ℝ => 1 - D.S.α l * D.zMap (s + (t : ℂ))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
          ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const hz_cont)
        refine ContinuousOn.div (f := fun _ : ℝ => D.S.α l)
          (g := fun t : ℝ => 1 - D.S.α l * D.zMap (s + (t : ℂ))) continuousOn_const hden_c (fun t ht h0 => ?_)
        have hz4 : ‖D.zMap (s + (t : ℂ))‖ < 4 * (10 : ℝ)⁻¹ ^ 3 := by
          simpa [Metric.mem_ball, dist_zero_right] using hmaps_4h0 ht
        have h1 : ‖D.S.α l * D.zMap (s + (t : ℂ))‖ = 1 := by
          have := sub_eq_zero.mp h0; rw [← this, norm_one]
        rw [norm_mul] at h1
        have hm := mul_le_mul (D.S.hα_bdd l) hz4.le (norm_nonneg _) (by norm_num)
        have hc : (3 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) < 1 := by norm_num
        linarith only [h1, hm, hc]
      have hσ'_diff : DifferentiableOn ℂ (deriv (sigmaCoord D.S.α)) (Metric.ball 0 (4 * (10 : ℝ)⁻¹ ^ 3)) :=
        hσ_diff.deriv Metric.isOpen_ball
      have hσ'_cont : ContinuousOn (fun t : ℝ => deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ)))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
        ContinuousOn.comp (g := deriv (sigmaCoord D.S.α)) (f := fun t : ℝ => D.zMap (s + (t : ℂ)))
          hσ'_diff.continuousOn hz_cont hmaps_4h0
      have hσ'_ne : ∀ t ∈ Set.Icc (0 : ℝ) (h₁ * (D.S.N : ℝ)), deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))) ≠ 0 := by
        intro t ht h0
        have hlo := (hσ_prop _ (hmaps_4h0 ht)).2.1
        rw [h0, norm_zero] at hlo; linarith only [hlo, hN_pos]
      have hexp_c : ContinuousOn (fun t : ℝ => Complex.exp (-(t : ℂ))) (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
        (Complex.continuous_exp.comp (continuous_neg.comp Complex.continuous_ofReal)).continuousOn
      have hq_c : ContinuousOn (fun t : ℝ => outerNu D.S.α (D.zMap (s + (t : ℂ))) / deriv (sigmaCoord D.S.α) (D.zMap (s + (t : ℂ))))
          (Set.Icc 0 (h₁ * (D.S.N : ℝ))) :=
        ContinuousOn.div hnu_cont hσ'_cont hσ'_ne
      exact ContinuousOn.mul continuousOn_const (ContinuousOn.mul (ContinuousOn.mul hexp_c hE_cont) hq_c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
    have hI_eq : I_main = ∫ t in (0 : ℝ)..(h₁ * (D.S.N : ℝ)), g' t := by
      dsimp [I_main, g']; rw [intervalIntegral.integral_const_mul]
    rw [hI_eq, hftc]; dsimp [g]; simp
  -- Step 2: Exponential bound on `‖F (D.zMap (s + h₁ N))‖` via `D.hL_upper_disc (R₀ / 16)`:
  have hF_end_le : ‖F (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)))‖ ≤
      Real.exp (-s.re - h₁ * (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 7 * R₀) := by
    by_cases h0 : F (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ))) = 0
    · rw [h0, norm_zero]; positivity
    · have hne : D.F_poly.eval (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ))) ≠ 0 := by
        rw [D.hF_eq]; exact h0
      have hρ_lo : (10 : ℝ) ^ 10 * (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) / 2 ≤ R₀ / 16 := by
        dsimp [R₀]
        have hc : (10 : ℝ)⁻¹ ^ 9 / 2 ≤ (10 : ℝ)⁻¹ ^ 3 / 200 / 16 := by norm_num
        have h1 : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200 / 16 := by
          nlinarith only [hc, hN_pos]
        nlinarith only [h1e7_lt, hρin_pos, h1]
      have hnorm_end : ‖s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)‖ ≤ 32 * (R₀ / 16) := by
        have htri : ‖s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)‖ ≤ ‖s‖ + h₁ * (D.S.N : ℝ) :=
          (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
        dsimp [h₁, R₀] at htri ⊢; linarith only [htri, hs_le, hN_pos]
      have hup := D.hL_upper_disc (R₀ / 16) hρ_lo le_rfl (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)) hnorm_end hne
      rw [D.hF_eq] at hup
      have hre : (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)).re = s.re + h₁ * (D.S.N : ℝ) := by simp
      rw [hre] at hup
      have hlog_le : Real.log ‖F (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)))‖ ≤
          -s.re - h₁ * (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 7 * R₀ := by
        have hR0_pos : 0 < R₀ := by dsimp [R₀]; positivity
        linarith only [hup, hR0_pos]
      rw [← Real.exp_log (norm_pos_iff.mpr h0)]
      exact Real.exp_le_exp.mpr hlog_le
  -- Step 3: Compare `‖(F (D.zMap s) - I_main) / M0‖` and `exp (-h₁ N)` against `1 / N`:
  have hM0_lo : Real.exp (-s.re - (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800) ≤ ‖M0‖ := by
    have hZ_ge_N : (1 : ℝ) ≤ ‖D.Z‖ / (D.S.N : ℝ) := by
      rw [one_le_div hN_pos]
      have h1 : (D.S.N : ℝ) ≤ ((D.S.N + D.S.k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D.S.N ≤ D.S.N + D.S.k + 1)
      exact h1.trans D.hZ_lo
    have hE_ne0 : innerProd D.S.x (D.zMap s) ≠ 0 := by
      rw [← D.hE_eq]; exact fun h0 => hM0_ne (by dsimp [M0]; rw [← D.hE_eq, h0, mul_zero])
    have hE_lo : Real.exp (-((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800)) ≤ ‖innerProd D.S.x (D.zMap s)‖ := by
      rw [← D.hE_eq, ← Real.exp_log (norm_pos_iff.mpr (by rw [D.hE_eq]; exact hE_ne0))]
      exact Real.exp_le_exp.mpr hlogE_ge
    have hnormM0 : ‖M0‖ = (‖D.Z‖ / (D.S.N : ℝ)) * Real.exp (-s.re) * ‖innerProd D.S.x (D.zMap s)‖ := by
      dsimp [M0]; rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
    rw [hnormM0, sub_eq_add_neg, Real.exp_add]
    calc Real.exp (-s.re) * Real.exp (-((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800))
        = 1 * Real.exp (-s.re) * Real.exp (-((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800)) := by ring
      _ ≤ (‖D.Z‖ / (D.S.N : ℝ)) * Real.exp (-s.re) * ‖innerProd D.S.x (D.zMap s)‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hZ_ge_N (Real.exp_pos _).le) hE_lo (Real.exp_pos _).le (by positivity)
  have hexp_inv_N : ∀ x : ℝ, (10 : ℝ)⁻¹ ^ 7 * (D.S.N : ℝ) ≤ x → Real.exp (-x) ≤ 1 / (D.S.N : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := by linarith only [hx, hN_pos]
    have hhalf : x / 2 ≤ Real.exp (x / 2) := by linarith only [Real.add_one_le_exp (x / 2)]
    have hsq : (x / 2) ^ 2 ≤ Real.exp x := by
      have h1 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; ring_nf
      rw [h1, sq]; exact mul_le_mul hhalf hhalf (by positivity) (Real.exp_pos _).le
    have hN_le_sq : (D.S.N : ℝ) ≤ (x / 2) ^ 2 := by
      have h1 : ((10 : ℝ)⁻¹ ^ 7 * (D.S.N : ℝ) / 2) ^ 2 ≤ (x / 2) ^ 2 :=
        sq_le_sq' (by linarith only [hx, hN_pos]) (by linarith only [hx])
      have h2 : (D.S.N : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 7 * (D.S.N : ℝ) / 2) ^ 2 := by
        have hc : (1 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 7 / 2) ^ 2 * (10 : ℝ) ^ 99 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 7 / 2) ^ 2)
        have h3 : (1 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 7 / 2) ^ 2 * (D.S.N : ℝ) := hc.trans hm
        nlinarith only [h3, hN_pos]
      exact h2.trans h1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hN_pos (hN_le_sq.trans hsq)
  have htail_rat : ‖(F (D.zMap s) - I_main) / M0‖ ≤ 1 / (D.S.N : ℝ) := by
    rw [hftc_eq, norm_div]
    have h1 : ‖F (D.zMap (s + ((h₁ * (D.S.N : ℝ) : ℝ) : ℂ)))‖ / ‖M0‖ ≤
        Real.exp (-s.re - h₁ * (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 7 * R₀) /
          Real.exp (-s.re - (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800) :=
      div_le_div₀ (Real.exp_pos _).le hF_end_le (Real.exp_pos _) hM0_lo
    rw [← Real.exp_sub] at h1
    have hexp_arg : (-s.re - h₁ * (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 7 * R₀) -
        (-s.re - (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800) ≤ -((10 : ℝ)⁻¹ ^ 7 * (D.S.N : ℝ)) := by
      dsimp [h₁, R₀]; nlinarith only [hN_pos]
    exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans (hexp_inv_N _ le_rfl))
  have hexp_h1 : Real.exp (-(h₁ * (D.S.N : ℝ))) ≤ 1 / (D.S.N : ℝ) :=
    hexp_inv_N (h₁ * (D.S.N : ℝ)) (by dsimp [h₁]; nlinarith only [hN_pos])
  -- Step 4: Combine via `hlog_step`:
  set η : ℝ := 24 * S_inv + 74 / (D.S.N : ℝ)
  have hS_nn : 0 ≤ S_inv := Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (by unfold siteDistD; positivity))
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 2 := by
    have h74 : 74 / (D.S.N : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hN_pos]; linarith only [hN_big]
    dsimp [η]; linarith only [hS_le, h74]
  have hF_rat : ‖F (D.zMap s) / M0 - 1‖ ≤ η := by
    have hid : F (D.zMap s) / M0 - 1 = (I_main / M0 - 1) + (F (D.zMap s) - I_main) / M0 := by
      field_simp [hM0_ne]; ring
    rw [hid]
    have htri := norm_add_le (I_main / M0 - 1) ((F (D.zMap s) - I_main) / M0)
    have h72 : 8 * (3 : ℝ) ^ 2 / (D.S.N : ℝ) = 72 / (D.S.N : ℝ) := by ring
    rw [h72] at hI_rat
    have hsum : 72 / (D.S.N : ℝ) + 1 / (D.S.N : ℝ) + 1 / (D.S.N : ℝ) = 74 / (D.S.N : ℝ) := by ring
    dsimp [η]; linarith only [htri, hI_rat, htail_rat, hexp_h1, hsum]
  have hres := (hlog_step η hη_nn hη_le hF_rat).1
  dsimp only [F] at hres
  rw [← D.hF_eq, ← D.hE_eq] at hres
  have h2η : 2 * η ≤ 48 * S_inv + 150 / (D.S.N : ℝ) := by
    dsimp [η]
    have h1 : (148 : ℝ) / (D.S.N : ℝ) ≤ 150 / (D.S.N : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hN_pos.le
    linarith only [h1, show 2 * (24 * S_inv + 74 / (D.S.N : ℝ)) = 48 * S_inv + 148 / (D.S.N : ℝ) by ring]
  exact hres.trans h2η

set_option maxHeartbeats 4000000 in
/-- Fourier cosine bound for the remainder `ℒ_Ψ` on a Markov-good circle `|s| = R`:
    splits `[0, 2π]` into the good set (`S_inv ≤ 1/64 ∧ log ‖E_s‖ ≥ -R₀/4`) and bad set `B₁ ∪ B₂`,
    using `r3_Lpsi_good_bound` on `G` and Cauchy–Schwarz + `r3_sum_cube_le_sq_three_halves` on `B`. -/
lemma r3_Lpsi_cos_bound {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) {R : ℝ}
    (hR_lo : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ R)
    (hR_hi : R ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ))
    (hF_ne_R : ∀ θ : ℝ, D.F_poly.eval (D.zMap (circleMap 0 R θ)) ≠ 0)
    (hE_ne_R : ∀ θ : ℝ, ∀ i : Fin D.S.k, D.zMap (circleMap 0 R θ) ≠ D.S.x i)
    (h_Lpsi2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖D.F_poly.eval (D.zMap (circleMap 0 R θ))‖ + (circleMap 0 R θ).re -
        Real.log (‖D.Z‖ / (D.S.N : ℝ)) - Real.log ‖D.E_poly.eval (D.zMap (circleMap 0 R θ))‖) ^ 2 ≤
      160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2))
    (h_E2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖D.E_poly.eval (D.zMap (circleMap 0 R θ))‖ - D.Λ₀) ^ 2 ≤
      160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2))
    (h_K : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin D.S.k, ((siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ +
        Real.sqrt ((10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)) *
          (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹)) ≤
      160 * Real.pi * (40 * (D.S.k : ℝ) / ((10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)))) :
    let L_Ψ : ℝ → ℝ := fun θ =>
      Real.log ‖D.F_poly.eval (D.zMap (circleMap 0 R θ))‖ + (circleMap 0 R θ).re -
        Real.log (‖D.Z‖ / (D.S.N : ℝ)) - Real.log ‖D.E_poly.eval (D.zMap (circleMap 0 R θ))‖;
    -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ θ) ≤
      Real.pi * R ^ 2 * (1 / 100 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
  intro L_Ψ
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, _, _, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (D.S.N : ℝ) := r3_N_big D.S
  set R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
  set R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR_pos : 0 < R := by linarith only [hR_lo, hR1_pos]
  have h2R1_le : 2 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; nlinarith only [hN_pos]
  have hcm_big : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := by
    intro θ; rw [Metric.mem_ball, dist_zero_right]; simp only [circleMap, zero_add, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith only [hR_hi, h2R1_le, hR1_pos]
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 R θ‖ = R := fun θ => by
    simp [circleMap, abs_of_pos hR_pos]
  have hz_cont : Continuous (fun θ : ℝ => D.zMap (circleMap 0 R θ)) := by
    refine continuous_iff_continuousAt.mpr (fun θ => ?_)
    exact (D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcm_big θ))).comp
      (continuous_circleMap 0 R).continuousAt
  have hE_ne0 : ∀ θ : ℝ, D.E_poly.eval (D.zMap (circleMap 0 R θ)) ≠ 0 := by
    intro θ; rw [D.hE_eq]; unfold innerProd
    refine Finset.prod_ne_zero_iff.mpr (fun i _ h0 => hE_ne_R θ i ?_)
    exact (div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
  let logE_θ : ℝ → ℝ := fun θ => Real.log ‖D.E_poly.eval (D.zMap (circleMap 0 R θ))‖
  let S_inv_θ : ℝ → ℝ := fun θ => ∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹
  let K_θ : ℝ → ℝ := fun θ => ∑ i : Fin D.S.k, ((siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ +
    Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
      Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹)
  have hlogE_cont : Continuous logE_θ := by
    refine continuous_iff_continuousAt.mpr (fun θ => ?_)
    exact ContinuousAt.comp (g := Real.log) (f := fun t => ‖D.E_poly.eval (D.zMap (circleMap 0 R t))‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (hE_ne0 θ)))
      (D.E_poly.continuous.comp hz_cont).norm.continuousAt
  have hLΨ_cont : Continuous L_Ψ := by
    have hlogF_cont : Continuous (fun θ : ℝ => Real.log ‖D.F_poly.eval (D.zMap (circleMap 0 R θ))‖) := by
      refine continuous_iff_continuousAt.mpr (fun θ => ?_)
      exact ContinuousAt.comp (g := Real.log) (f := fun t => ‖D.F_poly.eval (D.zMap (circleMap 0 R t))‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (hF_ne_R θ)))
        (D.F_poly.continuous.comp hz_cont).norm.continuousAt
    exact ((hlogF_cont.add (Complex.continuous_re.comp (continuous_circleMap 0 R))).sub continuous_const).sub hlogE_cont
  have hd_pos : ∀ (i : Fin D.S.k) (θ : ℝ), 0 < siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) := by
    intro i θ; unfold siteDistD
    exact mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hE_ne_R θ i)))
  have hS_cont : Continuous S_inv_θ := by
    have ht : ∀ i : Fin D.S.k, Continuous (fun θ : ℝ => (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹) := fun i =>
      (continuous_const.mul (hz_cont.sub continuous_const).norm).inv₀ (fun θ => (hd_pos i θ).ne')
    have hs : ∀ t : Finset (Fin D.S.k), Continuous (fun θ : ℝ => ∑ i ∈ t, (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹) :=
      fun t => Finset.induction_on t continuous_const (fun a s' ha ih => by simp_rw [Finset.sum_insert ha]; exact (ht a).add ih)
    exact hs Finset.univ
  have hK_cont : Continuous K_θ := by
    have ht : ∀ i : Fin D.S.k, Continuous (fun θ : ℝ =>
        (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹) := fun i => by
      have hd_c : Continuous (fun θ : ℝ => siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)) :=
        continuous_const.mul (hz_cont.sub continuous_const).norm
      exact (hd_c.inv₀ (fun θ => (hd_pos i θ).ne')).add
        (continuous_const.mul ((hd_c.mul (Real.continuous_sqrt.comp hd_c)).inv₀
          (fun θ => mul_ne_zero (hd_pos i θ).ne' (Real.sqrt_pos.mpr (hd_pos i θ)).ne')))
    have hs : ∀ t : Finset (Fin D.S.k), Continuous (fun θ : ℝ => ∑ i ∈ t,
        ((siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹)) :=
      fun t => Finset.induction_on t continuous_const (fun a s' ha ih => by simp_rw [Finset.sum_insert ha]; exact (ht a).add ih)
    exact hs Finset.univ
  -- Split `I := Ioc 0 (2 * π)` into `G` and `B = I \ G`:
  set I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  set G : Set ℝ := {θ ∈ I | S_inv_θ θ ≤ 1 / 64 ∧ -(R₀ / 4) ≤ logE_θ θ}
  set B : Set ℝ := I \ G
  have hI_meas : MeasurableSet I := measurableSet_Ioc
  have hG_meas : MeasurableSet G :=
    hI_meas.inter ((isClosed_le hS_cont continuous_const).measurableSet.inter
      (isClosed_le continuous_const hlogE_cont).measurableSet)
  have hB_meas : MeasurableSet B := hI_meas.diff hG_meas
  have hGB_union : G ∪ B = I := Set.union_diff_cancel (fun _ h => h.1)
  have hGB_disj : Disjoint G B := disjoint_sdiff_self_right
  have habs_int_I : IntegrableOn (fun θ : ℝ => |L_Ψ θ|) I volume :=
    (hLΨ_cont.abs.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hLΨ2_int_I : IntegrableOn (fun θ : ℝ => (L_Ψ θ) ^ 2) I volume :=
    ((hLΨ_cont.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hK_int_I : IntegrableOn K_θ I volume :=
    (hK_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hE2_int_I : IntegrableOn (fun θ : ℝ => (logE_θ θ - D.Λ₀) ^ 2) I volume :=
    (((hlogE_cont.sub continuous_const).pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- First, `-2 R ∫ cos θ L_Ψ θ ≤ 2 R ∫_I |L_Ψ θ| = 2 R ∫_G |L_Ψ| + 2 R ∫_B |L_Ψ|`:
  have hsplit_int : -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ θ) ≤
      2 * R * (∫ θ in G, |L_Ψ θ|) + 2 * R * (∫ θ in B, |L_Ψ θ|) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h1 : -(∫ θ in I, Real.cos θ * L_Ψ θ) ≤ ∫ θ in I, |L_Ψ θ| := by
      have hneg : -(∫ θ in I, Real.cos θ * L_Ψ θ) = ∫ θ in I, -(Real.cos θ * L_Ψ θ) := by
        rw [MeasureTheory.integral_neg]
      rw [hneg]
      refine MeasureTheory.setIntegral_mono_on
        (((Real.continuous_cos.mul hLΨ_cont).neg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        habs_int_I hI_meas (fun θ _ => ?_)
      calc -(Real.cos θ * L_Ψ θ) ≤ |Real.cos θ * L_Ψ θ| := neg_le_abs _
        _ = |Real.cos θ| * |L_Ψ θ| := abs_mul _ _
        _ ≤ 1 * |L_Ψ θ| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _)
        _ = |L_Ψ θ| := one_mul _
    have hun : ∫ θ in I, |L_Ψ θ| = (∫ θ in G, |L_Ψ θ|) + (∫ θ in B, |L_Ψ θ|) := by
      rw [← hGB_union, MeasureTheory.setIntegral_union hGB_disj hB_meas
        (habs_int_I.mono_set (fun _ h => h.1)) (habs_int_I.mono_set Set.diff_subset)]
    have hm := mul_le_mul_of_nonneg_left (h1.trans_eq hun) (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith only [hm]
  -- Part A: Good set bound `2 R ∫_G |L_Ψ| ≤ (1 / 200) * π * R² * (k / N)`:
  have hgood_bound : 2 * R * (∫ θ in G, |L_Ψ θ|) ≤
      Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
    have hpt_G : ∀ θ ∈ G, |L_Ψ θ| ≤ 48 * K_θ θ + 150 / (D.S.N : ℝ) := by
      intro θ hθ
      have hgb := r3_Lpsi_good_bound D (by rw [hcm_norm]; exact hR_hi) (hE_ne_R θ) hθ.2.1
        (by have hR0_4 : R₀ / 4 = (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 800 := by dsimp [R₀]; ring
            rw [← hR0_4]; exact hθ.2.2)
      have hS_le_K : S_inv_θ θ ≤ K_θ θ := Finset.sum_le_sum (fun i _ => by
        have : 0 ≤ Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹ := by unfold siteDistD; positivity
        linarith only [this])
      exact hgb.trans (by linarith only [hS_le_K])
    have hI_fin : volume I ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hint_rhs : IntegrableOn (fun θ : ℝ => 48 * K_θ θ + 150 / (D.S.N : ℝ)) I volume :=
      (hK_int_I.const_mul 48).add (integrableOn_const hI_fin)
    have hG_le : ∫ θ in G, |L_Ψ θ| ≤ ∫ θ in I, (48 * K_θ θ + 150 / (D.S.N : ℝ)) := by
      have h1 : ∫ θ in G, |L_Ψ θ| ≤ ∫ θ in G, (48 * K_θ θ + 150 / (D.S.N : ℝ)) :=
        MeasureTheory.setIntegral_mono_on (habs_int_I.mono_set (fun _ h => h.1))
          (hint_rhs.mono_set (fun _ h => h.1)) hG_meas hpt_G
      have h2 : ∫ θ in G, (48 * K_θ θ + 150 / (D.S.N : ℝ)) ≤ ∫ θ in I, (48 * K_θ θ + 150 / (D.S.N : ℝ)) :=
        MeasureTheory.setIntegral_mono_set hint_rhs
          (Filter.Eventually.of_forall (fun θ => add_nonneg (mul_nonneg (by norm_num)
            (Finset.sum_nonneg (fun i _ => by unfold siteDistD; positivity))) (by positivity)))
          (MeasureTheory.ae_of_all _ (fun _ h => h.1))
      exact h1.trans h2
    have hrhs_eq : ∫ θ in I, (48 * K_θ θ + 150 / (D.S.N : ℝ)) =
        48 * (∫ θ in (0 : ℝ)..(2 * Real.pi), K_θ θ) + 300 * Real.pi / (D.S.N : ℝ) := by
      rw [MeasureTheory.integral_add (hK_int_I.const_mul 48) (integrableOn_const hI_fin),
        MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    have hG_num : 2 * R * (∫ θ in G, |L_Ψ θ|) ≤
        2 * R * (48 * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) + 300 * Real.pi / (D.S.N : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (hG_le.trans ?_) (by positivity)
      rw [hrhs_eq]
      have hK' : ∫ θ in (0 : ℝ)..(2 * Real.pi), K_θ θ ≤ 160 * Real.pi * (40 * (D.S.k : ℝ) / R₁) := h_K
      exact add_le_add (mul_le_mul_of_nonneg_left hK' (by norm_num : (0 : ℝ) ≤ 48)) le_rfl
    -- Compare against `(1 / 200) * π * R² * (k / N)`:
    have ht1 : 2 * R * (48 * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁))) ≤
        Real.pi * R ^ 2 * (1 / 400 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
      have hR_ge : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ R := hR_lo
      have h1 : 2 * R * (48 * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁))) =
          Real.pi * R * ((D.S.k : ℝ) / (D.S.N : ℝ)) * (614400 * (10 : ℝ) ^ 9) := by
        dsimp [R₁]; field_simp [hN_pos.ne']; ring
      have h2 : Real.pi * R ^ 2 * (1 / 400 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) =
          Real.pi * R * ((D.S.k : ℝ) / (D.S.N : ℝ)) * (R / 400) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hc : 614400 * (10 : ℝ) ^ 9 ≤ ((10 : ℝ)⁻¹ ^ 9 * (10 : ℝ) ^ 99 / 2) / 400 := by norm_num
      have hN99 : (10 : ℝ)⁻¹ ^ 9 * (10 : ℝ) ^ 99 / 2 ≤ R :=
        (by nlinarith only [hN_big] : (10 : ℝ)⁻¹ ^ 9 * (10 : ℝ) ^ 99 / 2 ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2).trans hR_ge
      linarith only [hc, hN99]
    have ht2 : 2 * R * (300 * Real.pi / (D.S.N : ℝ)) ≤
        Real.pi * R ^ 2 * (1 / 400 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (D.S.k : ℝ) := by exact_mod_cast (show 1 ≤ D.S.k by have := D.hk_big; omega)
      have h1 : 2 * R * (300 * Real.pi / (D.S.N : ℝ)) = Real.pi * R / (D.S.N : ℝ) * 600 := by ring
      have h2 : Real.pi * R ^ 2 * (1 / 400 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) =
          Real.pi * R / (D.S.N : ℝ) * (R * (D.S.k : ℝ) / 400) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hR_big : (10 : ℝ) ^ 80 ≤ R := by
        have hc : (10 : ℝ) ^ 80 ≤ (10 : ℝ)⁻¹ ^ 9 * (10 : ℝ) ^ 99 / 2 := by norm_num
        exact hc.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_big (by positivity)) (by norm_num)).trans hR_lo)
      nlinarith only [hR_big, hk1]
    have hexp : 2 * R * (48 * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) + 300 * Real.pi / (D.S.N : ℝ)) =
        2 * R * (48 * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁))) + 2 * R * (300 * Real.pi / (D.S.N : ℝ)) := by ring
    linarith only [hG_num, hexp, ht1, ht2]
  -- Part B: Bad set bound `2 R ∫_B |L_Ψ| ≤ (1 / 200) * π * R² * (k / N)`:
  have hbad_bound : 2 * R * (∫ θ in B, |L_Ψ θ|) ≤
      Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
    set B₁ : Set ℝ := {θ ∈ I | (1 / 64 : ℝ) < S_inv_θ θ}
    set B₂ : Set ℝ := {θ ∈ I | logE_θ θ < -(R₀ / 4)}
    have hB_sub : B ⊆ B₁ ∪ B₂ := by
      intro θ ⟨hI, hnotG⟩
      by_cases h1 : (1 / 64 : ℝ) < S_inv_θ θ
      · exact Or.inl ⟨hI, h1⟩
      · right; refine ⟨hI, ?_⟩
        by_contra h2; exact hnotG ⟨hI, le_of_not_gt h1, le_of_not_gt h2⟩
    have hB1_meas : MeasurableSet B₁ := hI_meas.inter (isOpen_lt (continuous_const (y := (1 / 64 : ℝ))) hS_cont).measurableSet
    have hB2_meas : MeasurableSet B₂ := hI_meas.inter (isOpen_lt hlogE_cont continuous_const).measurableSet
    have hI_fin : volume I ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    -- Measure of `B₁`: on `B₁`, `K_θ θ ≥ √R₁ / (512 √k)` by `r3_sum_cube_le_sq_three_halves`!
    have hvol_B1 : volume.real B₁ ≤ 512 * Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁ *
        (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) := by
      set c₁ : ℝ := Real.sqrt R₁ / (512 * Real.sqrt (D.S.k : ℝ))
      have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
      have hK_ge_c1 : ∀ θ ∈ B₁, c₁ ≤ K_θ θ := by
        intro θ hθ
        have hcube := r3_sum_cube_le_sq_three_halves
          (fun i : Fin D.S.k => (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹)
          (fun i => (hd_pos i θ).le |> inv_nonneg.mpr)
        have hS3 : ((1 / 64 : ℝ)) ^ 3 < (S_inv_θ θ) ^ 3 :=
          pow_lt_pow_left₀ hθ.2 (by norm_num) (by norm_num)
        have hsum_eq : ∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ =
            ∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Real.sqrt_inv, mul_inv]
        set S32 : ℝ := ∑ i : Fin D.S.k, (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ) *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ)))⁻¹
        have hS32_nn : 0 ≤ S32 := Finset.sum_nonneg (fun i _ => by unfold siteDistD; positivity)
        have hsq_lt : (1 / (512 * Real.sqrt (D.S.k : ℝ))) ^ 2 ≤ S32 ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]
          rw [div_le_iff₀ (by positivity)]
          have h64 : (512 : ℝ) ^ 2 * (1 / 64 : ℝ) ^ 3 = 1 := by norm_num
          have h2 : (1 / 64 : ℝ) ^ 3 ≤ (D.S.k : ℝ) * S32 ^ 2 := by
            rw [← hsum_eq]; exact hS3.le.trans hcube
          nlinarith only [h2, h64]
        have hS32_ge : 1 / (512 * Real.sqrt (D.S.k : ℝ)) ≤ S32 := by
          by_contra hlt; push_neg at hlt
          have h1 : S32 ^ 2 < (1 / (512 * Real.sqrt (D.S.k : ℝ))) ^ 2 :=
            sq_lt_sq' (by linarith only [hS32_nn, show (0 : ℝ) < 1 / (512 * Real.sqrt (D.S.k : ℝ)) by positivity]) hlt
          linarith only [h1, hsq_lt]
        have hK_ge : Real.sqrt R₁ * S32 ≤ K_θ θ := by
          dsimp [K_θ, S32]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun i _ => ?_)
          have : 0 ≤ (siteDistD D.S.N D.zMap (D.S.x i) (circleMap 0 R θ))⁻¹ := by unfold siteDistD; positivity
          linarith only [this]
        calc c₁ = Real.sqrt R₁ * (1 / (512 * Real.sqrt (D.S.k : ℝ))) := by dsimp [c₁]; ring
          _ ≤ Real.sqrt R₁ * S32 := mul_le_mul_of_nonneg_left hS32_ge (Real.sqrt_nonneg _)
          _ ≤ K_θ θ := hK_ge
      have hB1_fin : volume B₁ ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono (fun _ h => h.1))
      have hmark : c₁ * volume.real B₁ ≤ ∫ θ in I, K_θ θ := by
        have h1 : ∫ θ in B₁, c₁ ≤ ∫ θ in B₁, K_θ θ :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const hB1_fin)
            (hK_int_I.mono_set (fun _ h => h.1)) hB1_meas hK_ge_c1
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at h1
        have h2 : ∫ θ in B₁, K_θ θ ≤ ∫ θ in I, K_θ θ :=
          MeasureTheory.setIntegral_mono_set hK_int_I
            (Filter.Eventually.of_forall (fun θ => Finset.sum_nonneg (fun i _ => by unfold siteDistD; positivity)))
            (MeasureTheory.ae_of_all _ (fun _ h => h.1))
        exact h1.trans h2
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmark
      have hcomb := hmark.trans h_K
      have hdiv := (le_div_iff₀' hc₁_pos).mpr hcomb
      have hrew : (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) / c₁ =
          512 * Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁ * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) := by
        dsimp [c₁]; field_simp [(Real.sqrt_pos.mpr hR1_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne']
      rwa [hrew] at hdiv
    -- Measure of `B₂`: on `B₂`, `(logE_θ θ - D.Λ₀)² ≥ (R₀ / 4)²`!
    have hvol_B2 : volume.real B₂ ≤ (160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2)) / (R₀ / 4) ^ 2 := by
      have hR0_pos : 0 < R₀ := by dsimp [R₀]; positivity
      have hE2_ge : ∀ θ ∈ B₂, (R₀ / 4) ^ 2 ≤ (logE_θ θ - D.Λ₀) ^ 2 := by
        intro θ hθ
        have hneg : R₀ / 4 ≤ D.Λ₀ - logE_θ θ := by linarith only [hθ.2, D.hΛ₀_le.1]
        have hsq : (R₀ / 4) ^ 2 ≤ (D.Λ₀ - logE_θ θ) ^ 2 :=
          sq_le_sq' (by linarith only [hneg, hR0_pos]) hneg
        linarith only [hsq, show (logE_θ θ - D.Λ₀) ^ 2 = (D.Λ₀ - logE_θ θ) ^ 2 by ring]
      have hB2_fin : volume B₂ ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono (fun _ h => h.1))
      have hmark : (R₀ / 4) ^ 2 * volume.real B₂ ≤ ∫ θ in I, (logE_θ θ - D.Λ₀) ^ 2 := by
        have h1 : ∫ θ in B₂, (R₀ / 4) ^ 2 ≤ ∫ θ in B₂, (logE_θ θ - D.Λ₀) ^ 2 :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const hB2_fin)
            (hE2_int_I.mono_set (fun _ h => h.1)) hB2_meas hE2_ge
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at h1
        have h2 : ∫ θ in B₂, (logE_θ θ - D.Λ₀) ^ 2 ≤ ∫ θ in I, (logE_θ θ - D.Λ₀) ^ 2 :=
          MeasureTheory.setIntegral_mono_set hE2_int_I
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (MeasureTheory.ae_of_all _ (fun _ h => h.1))
        exact h1.trans h2
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmark
      exact (le_div_iff₀' (by positivity : 0 < (R₀ / 4) ^ 2)).mpr (hmark.trans h_E2)
    have hvol_B_le : volume.real B ≤ volume.real B₁ + volume.real B₂ := by
      have hB1_fin : volume B₁ ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono (fun _ h => h.1))
      have hB2_fin : volume B₂ ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono (fun _ h => h.1))
      have h1 : volume B ≤ volume B₁ + volume B₂ := (measure_mono hB_sub).trans (measure_union_le B₁ B₂)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB1_fin, hB2_fin⟩) h1
      rw [ENNReal.toReal_add hB1_fin hB2_fin] at h2
      exact h2
    -- Elementary Cauchy–Schwarz on `B`: `(∫_B |L_Ψ|)² ≤ volume.real B * ∫_I L_Ψ²`:
    have hcs_B : (∫ θ in B, |L_Ψ θ|) ^ 2 ≤ volume.real B * (∫ θ in (0 : ℝ)..(2 * Real.pi), (L_Ψ θ) ^ 2) := by
      have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono Set.diff_subset)
      have hL2_B_le : ∫ θ in B, (L_Ψ θ) ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (L_Ψ θ) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact MeasureTheory.setIntegral_mono_set hLΨ2_int_I
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (MeasureTheory.ae_of_all _ (fun _ h => h.1))
      have hcs0 : (∫ θ in B, |L_Ψ θ|) ^ 2 ≤ volume.real B * (∫ θ in B, (L_Ψ θ) ^ 2) := by
        by_cases hvol0 : volume.real B = 0
        · have hB0 : volume B = 0 := by
            have := (ENNReal.toReal_eq_zero_iff (volume B)).mp hvol0
            exact this.resolve_right hB_fin
          rw [MeasureTheory.setIntegral_measure_zero _ hB0, hvol0]; simp
        · have hvol_pos : 0 < volume.real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol0)
          set t : ℝ := (∫ θ in B, |L_Ψ θ|) / volume.real B
          have hnn : 0 ≤ ∫ θ in B, (|L_Ψ θ| - t) ^ 2 :=
            MeasureTheory.setIntegral_nonneg hB_meas (fun _ _ => sq_nonneg _)
          have hexp : ∀ θ : ℝ, (|L_Ψ θ| - t) ^ 2 = (L_Ψ θ) ^ 2 - 2 * t * |L_Ψ θ| + t ^ 2 := by
            intro θ; rw [sub_sq, sq_abs]; ring
          simp_rw [hexp] at hnn
          have hi1 : IntegrableOn (fun θ : ℝ => (L_Ψ θ) ^ 2) B volume := hLΨ2_int_I.mono_set Set.diff_subset
          have hi2 : IntegrableOn (fun θ : ℝ => 2 * t * |L_Ψ θ|) B volume := (habs_int_I.mono_set Set.diff_subset).const_mul (2 * t)
          have hi12 : IntegrableOn (fun θ : ℝ => (L_Ψ θ) ^ 2 - 2 * t * |L_Ψ θ|) B volume := hi1.sub hi2
          have hi3 : IntegrableOn (fun _ : ℝ => t ^ 2) B volume := integrableOn_const hB_fin
          rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_sub hi1 hi2,
            MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul] at hnn
          have ht_eq : t * volume.real B = ∫ θ in B, |L_Ψ θ| := div_mul_cancel₀ _ hvol_pos.ne'
          have hq : -2 * t * (∫ θ in B, |L_Ψ θ|) + volume.real B * t ^ 2 =
              -((∫ θ in B, |L_Ψ θ|) ^ 2 / volume.real B) := by
            dsimp [t]; field_simp [hvol_pos.ne']; ring
          have h3 : (∫ θ in B, |L_Ψ θ|) ^ 2 / volume.real B ≤ ∫ θ in B, (L_Ψ θ) ^ 2 := by linarith only [hnn, hq]
          exact (div_le_iff₀' hvol_pos).mp h3
      exact hcs0.trans (mul_le_mul_of_nonneg_left hL2_B_le ENNReal.toReal_nonneg)
    -- Square both sides to avoid `rpow`: `(2 R ∫_B |L_Ψ|)² ≤ ((1 / 200) * π * R² * (k / N))²`:
    have hsq_goal : (2 * R * (∫ θ in B, |L_Ψ θ|)) ^ 2 ≤
        (Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ))) ^ 2 := by
      have hB_nn : 0 ≤ volume.real B := ENNReal.toReal_nonneg
      have hL2_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (L_Ψ θ) ^ 2 :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
      have hLHS_le : (2 * R * (∫ θ in B, |L_Ψ θ|)) ^ 2 ≤
          4 * R ^ 2 * (volume.real B₁ + volume.real B₂) * (160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2)) := by
        calc (2 * R * (∫ θ in B, |L_Ψ θ|)) ^ 2
            = 4 * R ^ 2 * (∫ θ in B, |L_Ψ θ|) ^ 2 := by ring
          _ ≤ 4 * R ^ 2 * (volume.real B * (∫ θ in (0 : ℝ)..(2 * Real.pi), (L_Ψ θ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs_B (by positivity)
          _ ≤ 4 * R ^ 2 * ((volume.real B₁ + volume.real B₂) * (160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hvol_B_le h_Lpsi2 hL2_nn (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) (by positivity)
          _ = 4 * R ^ 2 * (volume.real B₁ + volume.real B₂) * (160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2)) := by ring
      -- Bound `volume.real B₁ ≤ 4 * 10⁶ * π * (k / R₁) * √(k / R₁)` and `√(k / R₁) ≤ 10⁻¹⁵`:
      have hkR1_le : (D.S.k : ℝ) / R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 31 := by
        have hrew : (D.S.k : ℝ) / R₁ = (10 : ℝ) ^ 9 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
          dsimp [R₁]; field_simp [hN_pos.ne']
        rw [hrew]
        calc (10 : ℝ) ^ 9 * ((D.S.k : ℝ) / (D.S.N : ℝ))
            ≤ (10 : ℝ) ^ 9 * (2 * (10 : ℝ)⁻¹ ^ 40) := mul_le_mul_of_nonneg_left hkN_le (by positivity)
          _ = 2 * (10 : ℝ)⁻¹ ^ 31 := by norm_num
      have hsqrt_kR1 : Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁ ≤ (10 : ℝ)⁻¹ ^ 15 := by
        rw [← Real.sqrt_div hk_pos.le, Real.sqrt_le_left (by norm_num)]
        exact hkR1_le.trans (by norm_num)
      have hB1_clean : volume.real B₁ ≤ 4 * (10 : ℝ) ^ 6 * Real.pi * (10 : ℝ)⁻¹ ^ 45 := by
        have h1 : 512 * Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁ * (160 * Real.pi * (40 * (D.S.k : ℝ) / R₁)) =
            3276800 * Real.pi * ((Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁) * ((D.S.k : ℝ) / R₁)) := by ring
        rw [h1] at hvol_B1
        have h2 : (Real.sqrt (D.S.k : ℝ) / Real.sqrt R₁) * ((D.S.k : ℝ) / R₁) ≤ (10 : ℝ)⁻¹ ^ 15 * (2 * (10 : ℝ)⁻¹ ^ 31) :=
          mul_le_mul hsqrt_kR1 hkR1_le (by positivity) (by positivity)
        have h3 : 3276800 * Real.pi * ((10 : ℝ)⁻¹ ^ 15 * (2 * (10 : ℝ)⁻¹ ^ 31)) ≤
            4 * (10 : ℝ) ^ 6 * Real.pi * (10 : ℝ)⁻¹ ^ 45 := by
          have hc : (3276800 : ℝ) * ((10 : ℝ)⁻¹ ^ 15 * (2 * (10 : ℝ)⁻¹ ^ 31)) ≤ 4 * (10 : ℝ) ^ 6 * (10 : ℝ)⁻¹ ^ 45 := by norm_num
          nlinarith only [hc, Real.pi_pos]
        exact hvol_B1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
      have hB2_clean : volume.real B₂ ≤ (10 : ℝ) ^ 20 * Real.pi * (4 * (10 : ℝ)⁻¹ ^ 80) := by
        have h1 : (160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2)) / (R₀ / 4) ^ 2 =
            (160 * 1802 * 100 * 16 * 200 ^ 2 * (10 : ℝ) ^ 6) * Real.pi * ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 2 := by
          dsimp [R₀]; field_simp [hN_pos.ne']; ring
        rw [h1] at hvol_B2
        have hsq_kN : ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 2 ≤ 4 * (10 : ℝ)⁻¹ ^ 80 := by
          have h2 : ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 2 ≤ (2 * (10 : ℝ)⁻¹ ^ 40) ^ 2 :=
            sq_le_sq' (by linarith only [hkN_le, div_pos hk_pos hN_pos]) hkN_le
          linarith only [h2, show (2 * (10 : ℝ)⁻¹ ^ 40) ^ 2 = 4 * (10 : ℝ)⁻¹ ^ 80 by norm_num]
        have hc : (160 * 1802 * 100 * 16 * 200 ^ 2 * (10 : ℝ) ^ 6 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
        have h3 : (160 * 1802 * 100 * 16 * 200 ^ 2 * (10 : ℝ) ^ 6) * Real.pi * ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 2 ≤
            (10 : ℝ) ^ 20 * Real.pi * (4 * (10 : ℝ)⁻¹ ^ 80) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc Real.pi_pos.le) hsq_kN (sq_nonneg _) (by positivity)
        exact hvol_B2.trans h3
      have hvol_sum : volume.real B₁ + volume.real B₂ ≤ 5 * (10 : ℝ)⁻¹ ^ 39 * Real.pi := by
        have hc : 4 * (10 : ℝ) ^ 6 * (10 : ℝ)⁻¹ ^ 45 + (10 : ℝ) ^ 20 * (4 * (10 : ℝ)⁻¹ ^ 80) ≤ 5 * (10 : ℝ)⁻¹ ^ 39 := by norm_num
        nlinarith only [hB1_clean, hB2_clean, hc, Real.pi_pos]
      have hRHS_lo : Real.pi ^ 2 * R ^ 2 * (D.S.k : ℝ) ^ 2 * ((10 : ℝ)⁻¹ ^ 24) ≤
          (Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ))) ^ 2 := by
        have hrew : (Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ))) ^ 2 =
            Real.pi ^ 2 * R ^ 2 * (D.S.k : ℝ) ^ 2 * ((R / (D.S.N : ℝ)) ^ 2 / 40000) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hRN : (10 : ℝ)⁻¹ ^ 9 / 2 ≤ R / (D.S.N : ℝ) := by
          rw [le_div_iff₀ hN_pos]
          calc (10 : ℝ)⁻¹ ^ 9 / 2 * (D.S.N : ℝ) = (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 := by ring
            _ ≤ R := hR_lo
        have hsq : ((10 : ℝ)⁻¹ ^ 9 / 2) ^ 2 ≤ (R / (D.S.N : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith only [hRN, div_pos hR_pos hN_pos]) hRN
        have hc : (10 : ℝ)⁻¹ ^ 24 ≤ ((10 : ℝ)⁻¹ ^ 9 / 2) ^ 2 / 40000 := by norm_num
        linarith only [hsq, hc]
      have hmid : 4 * R ^ 2 * (volume.real B₁ + volume.real B₂) * (160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2)) ≤
          Real.pi ^ 2 * R ^ 2 * (D.S.k : ℝ) ^ 2 * ((10 : ℝ)⁻¹ ^ 24) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hvol_sum (by positivity : (0 : ℝ) ≤ 4 * R ^ 2))
          (by positivity : (0 : ℝ) ≤ 160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2))
        have h2 : 4 * R ^ 2 * (5 * (10 : ℝ)⁻¹ ^ 39 * Real.pi) * (160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2)) =
            Real.pi ^ 2 * R ^ 2 * (D.S.k : ℝ) ^ 2 * (4 * 5 * 160 * 10815 * 100 * (10 : ℝ)⁻¹ ^ 39) := by ring
        rw [h2] at h1
        have hc : (4 * 5 * 160 * 10815 * 100 * (10 : ℝ)⁻¹ ^ 39 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 24 := by norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))
      exact hLHS_le.trans (hmid.trans hRHS_lo)
    have hnn_L : 0 ≤ 2 * R * (∫ θ in B, |L_Ψ θ|) :=
      mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg hB_meas (fun _ _ => abs_nonneg _))
    have hnn_R : 0 ≤ Real.pi * R ^ 2 * (1 / 200 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by positivity
    exact (sq_le_sq₀ hnn_L hnn_R).mp hsq_goal
  linarith only [hsplit_int, hgood_bound, hbad_bound]

set_option maxHeartbeats 6000000 in
/-- **Regime 3 (`10^15 < k`) Contradiction**:
    On a Markov-good circle `|s| = R ∈ [R₁ / 2, R₁]` avoiding all zeros of `F_s` and `E_s`,
    the barrier/ACF lower bound (`Regime3e1`) gives `circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R ≥ π R² (1 + 1.98 k / N)`,
    while the Fourier upper bound (`thm_1_1_fourier_upper_bound_assembly` + `r3_zlog_inside/outside_bound` + `r3_Lpsi_cos_bound`)
    gives `≤ π R² (1 + 1.60 k / N)`, contradicting `k > 0`. -/
theorem sec6_regime3_large_k {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k)
    (hA : ‖A_d‖ = 1)
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)))) :
    False := by
  obtain ⟨D⟩ := build_regime3_setup S hk_big hA happrox
  have hN1 : 1 ≤ D.S.N := by have := D.S.hN_ge2; omega
  have hk1 : 1 ≤ D.S.k := by have := D.hk_big; omega
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, hlog_ge1, _, hkN_log2, _, _, _, _, _, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (D.S.N : ℝ) := r3_N_big D.S
  set R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have h8R1_le : 8 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; nlinarith only [hN_pos]
  have h2R1_le : 2 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; nlinarith only [hN_pos]
  -- Step 1: Ball L² area averages from `lemma_6_2_c_L2_area_averages` + site kernel average from `r3_site_inv_ball_avg`:
  have h62c := lemma_6_2_c_L2_area_averages (R₁ := R₁) (C₀ := 10) (Λ₀ := D.Λ₀)
    (logZN := Real.log (‖D.Z‖ / (D.S.N : ℝ))) (k := D.S.k)
    hR1_pos (by norm_num) hk1 D.F_poly D.E_poly D.hF_ne D.hE_ne
    (D.hzMap_diff.mono (Metric.ball_subset_ball h8R1_le))
    (D.hzMap_inj.mono (Metric.ball_subset_ball h8R1_le))
    (fun s hs => D.hzMap_dne s (Metric.ball_subset_ball h8R1_le hs))
    D.hL_upper_R₁ D.hF_p_ne_R₁ D.hL_p_R₁ D.hE_upper_R₁ D.hE_p_ne_R₁ D.hE_p_R₁ D.hZN_R₁
  obtain ⟨havg_L2, havg_E2, havg_Lpsi2⟩ := h62c
  obtain ⟨hK_int, havg_K⟩ := r3_site_inv_ball_avg D
  -- Define the 4 ball functions `g₀, g₁, g₂, g₃ : ℂ → ℝ`:
  let ℒ : ℂ → ℝ := fun s => Real.log ‖D.F_poly.eval (D.zMap s)‖ + s.re
  let logE : ℂ → ℝ := fun s => Real.log ‖D.E_poly.eval (D.zMap s)‖
  let ℒ_Ψ : ℂ → ℝ := fun s => ℒ s - Real.log (‖D.Z‖ / (D.S.N : ℝ)) - logE s
  let K_site : ℂ → ℝ := fun s =>
    ∑ i : Fin D.S.k, ((siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
      Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
        Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)
  -- Finite set `Z_all` of zeros of `F_s` and `E_s` in `B(0, 2 R₁)`, and their norms `F_rad : Finset ℝ`:
  let g_inv : ℂ → ℂ := fun r => if h : ∃ w ∈ Metric.ball (0 : ℂ) (2 * R₁), D.zMap w = r then h.choose else 0
  have hZF_fin : {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.F_poly.eval (D.zMap s) = 0}.Finite := by
    refine ((D.F_poly.roots.toFinset.finite_toSet).image g_inv).subset (fun s ⟨hs, h0⟩ => ⟨D.zMap s, ?_, ?_⟩)
    · simp [Polynomial.mem_roots D.hF_ne, h0]
    · dsimp [g_inv]; split_ifs with hex
      · exact D.hzMap_inj (Metric.ball_subset_ball h2R1_le hex.choose_spec.1)
          (Metric.ball_subset_ball h2R1_le hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  have hZE_fin : {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.E_poly.eval (D.zMap s) = 0}.Finite := by
    refine ((D.E_poly.roots.toFinset.finite_toSet).image g_inv).subset (fun s ⟨hs, h0⟩ => ⟨D.zMap s, ?_, ?_⟩)
    · simp [Polynomial.mem_roots D.hE_ne, h0]
    · dsimp [g_inv]; split_ifs with hex
      · exact D.hzMap_inj (Metric.ball_subset_ball h2R1_le hex.choose_spec.1)
          (Metric.ball_subset_ball h2R1_le hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  let F_rad : Finset ℝ := (hZF_fin.toFinset ∪ hZE_fin.toFinset).image norm
  -- Helper: `(Real.log ‖P.eval (D.zMap s)‖)²` is integrable on `B(0, 2 R₁)` for any nonzero `P : ℂ[X]`!
  have hpoly_log_sq_int : ∀ (P : ℂ[X]), P ≠ 0 →
      IntegrableOn (fun s : ℂ => (Real.log ‖P.eval (D.zMap s)‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    intro P hP
    have hvol_lt : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
      rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hZP_fin : {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (D.zMap s) = 0}.Finite := by
      refine ((P.roots.toFinset.finite_toSet).image g_inv).subset (fun s ⟨hs, h0⟩ => ⟨D.zMap s, ?_, ?_⟩)
      · simp [Polynomial.mem_roots hP, h0]
      · dsimp [g_inv]; split_ifs with hex
        · exact D.hzMap_inj (Metric.ball_subset_ball h2R1_le hex.choose_spec.1)
            (Metric.ball_subset_ball h2R1_le hs) hex.choose_spec.2
        · exact absurd ⟨s, hs, rfl⟩ hex
    have hlog_sq_le : ∀ u : ℝ, 0 < u → (Real.log u) ^ 2 ≤ 4 / u + u ^ 2 := by
      intro u hu
      by_cases hu1 : 1 ≤ u
      · have h1 : 0 ≤ Real.log u := Real.log_nonneg hu1
        have h2 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
        have hsq : (Real.log u) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h1 h2 2
        have h4 : 0 ≤ 4 / u := by positivity
        linarith only [hsq, h4]
      · push_neg at hu1
        have ht : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hlu : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
          rw [one_div, Real.log_inv, Real.log_sqrt hu.le]; ring
        have hnn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.le hu1.le)
        have hle : -Real.log u ≤ 2 / Real.sqrt u := by
          have h2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
          linarith only [hlu, ht, h2]
        have hsq : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 := pow_le_pow_left₀ hnn hle 2
        rw [neg_sq, div_pow, Real.sq_sqrt hu.le] at hsq
        have h4 : (2 : ℝ) ^ 2 / u = 4 / u := by ring
        nlinarith only [hsq, h4, sq_nonneg u]
    have hfactor : ∀ r : ℂ, IntegrableOn (fun s : ℂ => (Real.log ‖D.zMap s - r‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      intro r
      have hZr_fin : {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.zMap s - r = 0}.Finite := by
        refine ((Set.finite_singleton r).image g_inv).subset (fun s ⟨hs, h0⟩ => ⟨r, rfl, ?_⟩)
        dsimp [g_inv]; split_ifs with hex
        · exact D.hzMap_inj (Metric.ball_subset_ball h2R1_le hex.choose_spec.1)
            (Metric.ball_subset_ball h2R1_le hs) (hex.choose_spec.2.trans (sub_eq_zero.mp h0).symm)
        · exact absurd ⟨s, hs, sub_eq_zero.mp h0⟩ hex
      have hmeas_r : AEStronglyMeasurable (fun s : ℂ => (Real.log ‖D.zMap s - r‖) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hc : ContinuousOn (fun s : ℂ => (Real.log ‖D.zMap s - r‖) ^ 2)
            (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.zMap s - r = 0}) := by
          intro s ⟨hs, hne⟩
          have hne0 : D.zMap s - r ≠ 0 := fun h0 => hne ⟨hs, h0⟩
          have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
          have hcl := ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.zMap w - r‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hne0)) (hzAt.sub continuousAt_const).norm
          exact (hcl.pow 2).continuousWithinAt
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.zMap s - r = 0}) =
            volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZr_fin.measure_zero volume)))
        rw [← hreq]
        exact hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZr_fin.measurableSet)
      have hM_bdd : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), ‖D.zMap s - r‖ ≤ 4 * (10 : ℝ)⁻¹ ^ 3 + ‖r‖ := fun s hs => by
        have hz4 : ‖D.zMap s‖ < 4 * (10 : ℝ)⁻¹ ^ 3 := by
          simpa [Metric.mem_ball, dist_zero_right] using (D.hzMap_spec s (Metric.ball_subset_ball h2R1_le hs)).1
        exact (norm_sub_le _ _).trans (by linarith only [hz4])
      set M_r : ℝ := 4 * (10 : ℝ)⁻¹ ^ 3 + ‖r‖
      by_cases hex : ∃ s_r ∈ Metric.ball (0 : ℂ) (4 * R₁), D.zMap s_r = r
      · obtain ⟨s_r, hsr_4R, hsr_eq⟩ := hex
        have hsr_big : s_r ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
          Metric.ball_subset_ball (by linarith only [h8R1_le, hR1_pos]) hsr_4R
        have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball s_r (6 * R₁) := fun s hs => by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
          have h2 : ‖s_r‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hsr_4R
          exact (norm_sub_le s s_r).trans_lt (by linarith only [h1, h2])
        have hi_inv := ((r3_inv_norm_ball_bound s_r (by positivity : 0 < 6 * R₁)).1).mono_set hsub
        have hdom : IntegrableOn (fun s : ℂ => (8 * (D.S.N : ℝ)) * ‖s - s_r‖⁻¹ + M_r ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
          (hi_inv.const_mul (8 * (D.S.N : ℝ))).add (integrableOn_const hvol_lt)
        refine Integrable.mono' hdom hmeas_r ?_
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s_r}) = volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton s_r)))
        rw [← hreq]
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton s_r))] with s ⟨hs, hne⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hne_sr : s ≠ s_r := by simpa using hne
        have hpos_sr : 0 < ‖s - s_r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_sr)
        have hbil := (D.hzMap_bilip s (Metric.ball_subset_ball h2R1_le hs) s_r hsr_big).1
        rw [hsr_eq] at hbil
        have hpos_d : 0 < ‖D.zMap s - r‖ := lt_of_lt_of_le (by positivity) hbil
        have h1 := hlog_sq_le ‖D.zMap s - r‖ hpos_d
        have hinv : 4 / ‖D.zMap s - r‖ ≤ (8 * (D.S.N : ℝ)) * ‖s - s_r‖⁻¹ := by
          calc 4 / ‖D.zMap s - r‖ ≤ 4 / ((1 / (2 * (D.S.N : ℝ))) * ‖s - s_r‖) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hbil
            _ = (8 * (D.S.N : ℝ)) * ‖s - s_r‖⁻¹ := by field_simp [hN_pos.ne', hpos_sr.ne']; ring
        have hsq_M : ‖D.zMap s - r‖ ^ 2 ≤ M_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_bdd s hs) 2
        linarith only [h1, hinv, hsq_M]
      · -- No preimage in `B(0, 4 R₁)`: then `‖D.zMap s - r‖` is bounded away from `0` on `B(0, 2 R₁)`!
        -- Wait: `r ∉ D.zMap '' closedBall 0 (3 R₁)`, compact image, so `∃ δ > 0, ∀ s ∈ closedBall 0 (2 R₁), δ ≤ ‖D.zMap s - r‖`!
        have hcb_sub : Metric.closedBall (0 : ℂ) (2 * R₁) ⊆ Metric.ball (0 : ℂ) (4 * R₁) :=
          Metric.closedBall_subset_ball (by linarith only [hR1_pos])
        have hcb_big : Metric.closedBall (0 : ℂ) (2 * R₁) ⊆ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
          hcb_sub.trans (Metric.ball_subset_ball (by linarith only [h8R1_le, hR1_pos]))
        have hc_norm : ContinuousOn (fun s : ℂ => ‖D.zMap s - r‖) (Metric.closedBall (0 : ℂ) (2 * R₁)) :=
          ((D.hzMap_diff.continuousOn.mono hcb_big).sub continuousOn_const).norm
        obtain ⟨s_min, hs_min_cb, hs_min⟩ := isCompact_closedBall (0 : ℂ) (2 * R₁) |>.exists_isMinOn
          ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hc_norm
        have hδ_pos : 0 < ‖D.zMap s_min - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h0 => hex ⟨s_min, hcb_sub hs_min_cb, h0⟩))
        set δ_r : ℝ := ‖D.zMap s_min - r‖
        refine Integrable.mono' (integrableOn_const hvol_lt : IntegrableOn (fun _ : ℂ => 4 / δ_r + M_r ^ 2) _ _) hmeas_r ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hge : δ_r ≤ ‖D.zMap s - r‖ := hs_min (Metric.ball_subset_closedBall hs)
        have h1 := hlog_sq_le ‖D.zMap s - r‖ (lt_of_lt_of_le hδ_pos hge)
        have hinv : 4 / ‖D.zMap s - r‖ ≤ 4 / δ_r := div_le_div_of_nonneg_left (by norm_num) hδ_pos hge
        have hsq_M : ‖D.zMap s - r‖ ^ 2 ≤ M_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_bdd s hs) 2
        linarith only [h1, hinv, hsq_M]
    -- Factor `P` into linear factors over `ℂ`:
    have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    set m := P.roots.card
    let rList := P.roots.toList
    have hlen : rList.length = m := Multiset.length_toList P.roots
    let rFn : Fin m → ℂ := fun j => rList.get (j.cast hlen.symm)
    have hPeval : ∀ z : ℂ, P.eval z = P.leadingCoeff * ∏ j : Fin m, (z - rFn j) := by
      intro z
      have h1 := congrArg (Polynomial.eval z) hsplit.symm
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at h1
      rw [h1]; congr 1
      have h2 : (Multiset.map (fun a => Polynomial.X - Polynomial.C a) P.roots).map (Polynomial.eval z) =
          P.roots.map (fun a => z - a) := by
        rw [Multiset.map_map]; congr 1; ext a; simp
      rw [h2]
      have h3 : (P.roots.map (fun a => z - a)).prod = (rList.map (fun a => z - a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rw [h3]
      have h4 : rList.map (fun a => z - a) = List.ofFn (fun j : Fin m => z - rFn j) := by
        apply List.ext_get (by simp [hlen])
        intro i hi1 hi2
        simp [rFn]
      rw [h4, List.prod_ofFn]
    have hmeas_P : AEStronglyMeasurable (fun s : ℂ => (Real.log ‖P.eval (D.zMap s)‖) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hc : ContinuousOn (fun s : ℂ => (Real.log ‖P.eval (D.zMap s)‖) ^ 2)
          (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (D.zMap s) = 0}) := by
        intro s ⟨hs, hne⟩
        have hPne : P.eval (D.zMap s) ≠ 0 := fun h0 => hne ⟨hs, h0⟩
        have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
        have hcl := ContinuousAt.comp (g := Real.log) (f := fun w => ‖P.eval (D.zMap w)‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hPne)) (P.continuous.continuousAt.comp hzAt).norm
        exact (hcl.pow 2).continuousWithinAt
      have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (D.zMap s) = 0}) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZP_fin.measure_zero volume)))
      rw [← hreq]
      exact hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZP_fin.measurableSet)
    have hdom_P : IntegrableOn (fun s : ℂ => 2 * (Real.log ‖P.leadingCoeff‖) ^ 2 +
        2 * (m : ℝ) * ∑ j : Fin m, (Real.log ‖D.zMap s - rFn j‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      (integrableOn_const hvol_lt).add
        ((integrableOn_finset_sum_aux Finset.univ _ (fun j _ => hfactor (rFn j))).const_mul (2 * (m : ℝ)))
    refine Integrable.mono' hdom_P hmeas_P ?_
    have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (D.zMap s) = 0}) =
        volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
      Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZP_fin.measure_zero volume)))
    rw [← hreq]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff hZP_fin.measurableSet)] with s ⟨hs, hne⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hPne : P.eval (D.zMap s) ≠ 0 := fun h0 => hne ⟨hs, h0⟩
    rw [hPeval] at hPne ⊢
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hprod_ne : (∏ j : Fin m, (D.zMap s - rFn j)) ≠ 0 := (mul_ne_zero_iff.mp hPne).2
    have hlog_eq : Real.log ‖P.leadingCoeff * ∏ j : Fin m, (D.zMap s - rFn j)‖ =
        Real.log ‖P.leadingCoeff‖ + ∑ j : Fin m, Real.log ‖D.zMap s - rFn j‖ := by
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr hprod_ne),
        norm_prod, Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)))]
    rw [hlog_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) (fun j => Real.log ‖D.zMap s - rFn j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    set a := Real.log ‖P.leadingCoeff‖
    set b := ∑ j : Fin m, Real.log ‖D.zMap s - rFn j‖
    nlinarith only [sq_nonneg (a - b), hcs]
  -- Integrability on `B(0, 2 R₁)` for `(ℒ - Λ₀)²`, `(logE - Λ₀)²`, `ℒ_Ψ²`:
  have hL2_int : IntegrableOn (fun s => (ℒ s - D.Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    have h1 := hpoly_log_sq_int D.F_poly D.hF_ne
    have hre_int : IntegrableOn (fun s : ℂ => (s.re - D.Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      (((Complex.continuous_re.sub continuous_const).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) (2 * R₁))).mono_set Metric.ball_subset_closedBall
    have hdom : IntegrableOn (fun s : ℂ => 2 * (Real.log ‖D.F_poly.eval (D.zMap s)‖) ^ 2 + 2 * (s.re - D.Λ₀) ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume := (h1.const_mul 2).add (hre_int.const_mul 2)
    have hmeas : AEStronglyMeasurable (fun s : ℂ => (ℒ s - D.Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hc : ContinuousOn (fun s : ℂ => (ℒ s - D.Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.F_poly.eval (D.zMap s) = 0}) := by
        intro s ⟨hs, hne⟩
        have hFne : D.F_poly.eval (D.zMap s) ≠ 0 := fun h0 => hne ⟨hs, h0⟩
        have hcF : ContinuousAt (fun w => ‖D.F_poly.eval (D.zMap w)‖) s :=
          (D.F_poly.continuous.continuousAt.comp (D.hzMap_diff.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs)))).norm
        have hcl : ContinuousAt (fun w => Real.log ‖D.F_poly.eval (D.zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.F_poly.eval (D.zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hFne)) hcF
        exact (((hcl.add Complex.continuous_re.continuousAt).sub continuousAt_const).pow 2).continuousWithinAt
      have hnull : volume {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.F_poly.eval (D.zMap s) = 0} = 0 :=
        hZF_fin.measure_zero volume
      have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.F_poly.eval (D.zMap s) = 0}) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
      rw [← hreq]
      exact hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZF_fin.measurableSet)
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [ℒ]
    set a := Real.log ‖D.F_poly.eval (D.zMap s)‖
    set b := s.re - D.Λ₀
    nlinarith only [sq_nonneg (a - b)]
  have hE2_int : IntegrableOn (fun s => (logE s - D.Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    have h1 := hpoly_log_sq_int D.E_poly D.hE_ne
    have hvol_lt : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
      rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hdom : IntegrableOn (fun s : ℂ => 2 * (Real.log ‖D.E_poly.eval (D.zMap s)‖) ^ 2 + 2 * D.Λ₀ ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume := (h1.const_mul 2).add (integrableOn_const hvol_lt)
    have hmeas : AEStronglyMeasurable (fun s : ℂ => (logE s - D.Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hc : ContinuousOn (fun s : ℂ => (logE s - D.Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.E_poly.eval (D.zMap s) = 0}) := by
        intro s ⟨hs, hne⟩
        have hEne : D.E_poly.eval (D.zMap s) ≠ 0 := fun h0 => hne ⟨hs, h0⟩
        have hcE : ContinuousAt (fun w => ‖D.E_poly.eval (D.zMap w)‖) s :=
          (D.E_poly.continuous.continuousAt.comp (D.hzMap_diff.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs)))).norm
        have hcl : ContinuousAt (fun w => Real.log ‖D.E_poly.eval (D.zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.E_poly.eval (D.zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hEne)) hcE
        exact ((hcl.sub continuousAt_const).pow 2).continuousWithinAt
      have hnull : volume {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.E_poly.eval (D.zMap s) = 0} = 0 :=
        hZE_fin.measure_zero volume
      have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.E_poly.eval (D.zMap s) = 0}) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
      rw [← hreq]
      exact hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZE_fin.measurableSet)
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [logE]
    set a := Real.log ‖D.E_poly.eval (D.zMap s)‖
    set b := D.Λ₀
    nlinarith only [sq_nonneg (a + b)]
  have hLpsi2_int : IntegrableOn (fun s => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    have hvol_lt : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
      rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hdom : IntegrableOn (fun s : ℂ => 3 * (ℒ s - D.Λ₀) ^ 2 + 3 * (logE s - D.Λ₀) ^ 2 +
        3 * (Real.log (‖D.Z‖ / (D.S.N : ℝ))) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      ((hL2_int.const_mul 3).add (hE2_int.const_mul 3)).add (integrableOn_const hvol_lt)
    have hmeas : AEStronglyMeasurable (fun s : ℂ => (ℒ_Ψ s) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      set Z_both : Set ℂ := {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.F_poly.eval (D.zMap s) = 0} ∪
        {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | D.E_poly.eval (D.zMap s) = 0}
      have hZ_fin : Z_both.Finite := hZF_fin.union hZE_fin
      have hc : ContinuousOn (fun s : ℂ => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ Z_both) := by
        intro s ⟨hs, hne⟩
        have hFne : D.F_poly.eval (D.zMap s) ≠ 0 := fun h0 => hne (Or.inl ⟨hs, h0⟩)
        have hEne : D.E_poly.eval (D.zMap s) ≠ 0 := fun h0 => hne (Or.inr ⟨hs, h0⟩)
        have hzAt : ContinuousAt D.zMap s :=
          D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
        have hclF : ContinuousAt (fun w => Real.log ‖D.F_poly.eval (D.zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.F_poly.eval (D.zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hFne)) (D.F_poly.continuous.continuousAt.comp hzAt).norm
        have hclE : ContinuousAt (fun w => Real.log ‖D.E_poly.eval (D.zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.E_poly.eval (D.zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hEne)) (D.E_poly.continuous.continuousAt.comp hzAt).norm
        exact ((((hclF.add Complex.continuous_re.continuousAt).sub continuousAt_const).sub hclE).pow 2).continuousWithinAt
      have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ Z_both) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZ_fin.measure_zero volume)))
      rw [← hreq]
      exact hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZ_fin.measurableSet)
    refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hid : ℒ_Ψ s = (ℒ s - D.Λ₀) - (logE s - D.Λ₀) - Real.log (‖D.Z‖ / (D.S.N : ℝ)) := by dsimp [ℒ_Ψ]; ring
    rw [hid]
    set a := ℒ s - D.Λ₀
    set b := logE s - D.Λ₀
    set c := Real.log (‖D.Z‖ / (D.S.N : ℝ))
    nlinarith only [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  -- Helper for `AEStronglyMeasurable` on `S_ann := Ioo (R₁ / 2) R₁ ×ˢ Ioo (-π) π` (continuous off finitely many radii!):
  set S_ann : Set (ℝ × ℝ) := Set.Ioo (R₁ / 2) R₁ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_ann_m : MeasurableSet S_ann := measurableSet_Ioo.prod measurableSet_Ioo
  have hbad_rad_null : volume (S_ann ∩ (Prod.fst ⁻¹' (F_rad : Set ℝ))) = 0 := by
    have hsub : S_ann ∩ (Prod.fst ⁻¹' (F_rad : Set ℝ)) ⊆ (F_rad : Set ℝ) ×ˢ Set.univ := fun p hp => ⟨hp.2, trivial⟩
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, F_rad.finite_toSet.measure_zero volume, zero_mul]
  have hreq_ann : volume.restrict (S_ann \ (Prod.fst ⁻¹' (F_rad : Set ℝ))) = volume.restrict S_ann :=
    Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr hbad_rad_null)
  have hann_maps : ∀ p ∈ S_ann, circleMap 0 p.1 p.2 ∈ Metric.ball (0 : ℂ) (2 * R₁) := by
    intro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    rw [Metric.mem_ball, dist_zero_right]
    simp only [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans (half_pos hR1_pos) hr.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2.trans (by linarith only [hR1_pos])
  have hann_ne : ∀ p ∈ S_ann \ (Prod.fst ⁻¹' (F_rad : Set ℝ)),
      D.F_poly.eval (D.zMap (circleMap 0 p.1 p.2)) ≠ 0 ∧ D.E_poly.eval (D.zMap (circleMap 0 p.1 p.2)) ≠ 0 := by
    intro p ⟨hp, hnot⟩
    have hm := hann_maps p hp
    have hnorm_p : ‖circleMap 0 p.1 p.2‖ = p.1 := by
      simp [circleMap, abs_of_pos (lt_trans (half_pos hR1_pos) hp.1.1)]
    constructor
    · intro h0; apply hnot
      simp only [Set.mem_preimage, Finset.mem_coe, F_rad, Finset.mem_image, Finset.mem_union]
      exact ⟨circleMap 0 p.1 p.2, Or.inl (hZF_fin.mem_toFinset.mpr ⟨hm, h0⟩), hnorm_p⟩
    · intro h0; apply hnot
      simp only [Set.mem_preimage, Finset.mem_coe, F_rad, Finset.mem_image, Finset.mem_union]
      exact ⟨circleMap 0 p.1 p.2, Or.inr (hZE_fin.mem_toFinset.mpr ⟨hm, h0⟩), hnorm_p⟩
  have hcm_cont2 : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap; fun_prop
  have hae_of_cont_ann : ∀ (g : ℂ → ℝ),
      (∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), D.F_poly.eval (D.zMap s) ≠ 0 → D.E_poly.eval (D.zMap s) ≠ 0 → ContinuousAt g s) →
      AEStronglyMeasurable (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2)) (volume.restrict S_ann) := by
    intro g hg_c
    rw [← hreq_ann]
    have hc : ContinuousOn (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2)) (S_ann \ (Prod.fst ⁻¹' (F_rad : Set ℝ))) :=
      fun p hp => (ContinuousAt.comp (g := g) (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
        (hg_c _ (hann_maps p hp.1) (hann_ne p hp).1 (hann_ne p hp).2) hcm_cont2.continuousAt).continuousWithinAt
    exact hc.aestronglyMeasurable (μ := volume)
      (hS_ann_m.diff (F_rad.finite_toSet.measurableSet.preimage measurable_fst))
  -- Step 2: Convert all 4 ball averages to radial averages on `[R₁ / 2, R₁]` via `r3_radial_avg_of_ball`:
  have hrad0 := r3_radial_avg_of_ball hR1_pos (fun _ => sq_nonneg _) hL2_int
    (hae_of_cont_ann (fun s => (ℒ s - D.Λ₀) ^ 2) (fun s hs hF _ => by
      have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
      have hcl := ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.F_poly.eval (D.zMap w)‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hF)) (D.F_poly.continuous.continuousAt.comp hzAt).norm
      exact (((hcl.add Complex.continuous_re.continuousAt).sub continuousAt_const).pow 2)))
    havg_L2
  have hrad1 := r3_radial_avg_of_ball hR1_pos (fun _ => sq_nonneg _) hLpsi2_int
    (hae_of_cont_ann (fun s => (ℒ_Ψ s) ^ 2) (fun s hs hF hE => by
      have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
      have hclF := ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.F_poly.eval (D.zMap w)‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hF)) (D.F_poly.continuous.continuousAt.comp hzAt).norm
      have hclE := ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.E_poly.eval (D.zMap w)‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hE)) (D.E_poly.continuous.continuousAt.comp hzAt).norm
      exact ((((hclF.add Complex.continuous_re.continuousAt).sub continuousAt_const).sub hclE).pow 2)))
    havg_Lpsi2
  have hrad2 := r3_radial_avg_of_ball hR1_pos (fun _ => sq_nonneg _) hE2_int
    (hae_of_cont_ann (fun s => (logE s - D.Λ₀) ^ 2) (fun s hs _ hE => by
      have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
      have hclE := ContinuousAt.comp (g := Real.log) (f := fun w => ‖D.E_poly.eval (D.zMap w)‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hE)) (D.E_poly.continuous.continuousAt.comp hzAt).norm
      exact ((hclE.sub continuousAt_const).pow 2)))
    havg_E2
  have hrad3 := r3_radial_avg_of_ball hR1_pos
    (fun s => Finset.sum_nonneg (fun i _ => by unfold siteDistD; positivity)) hK_int
    (hae_of_cont_ann K_site (fun s hs _ hE => by
      have hzAt := D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball h2R1_le hs))
      have hne_i : ∀ i : Fin D.S.k, D.zMap s ≠ D.S.x i := by
        intro i heq; apply hE; rw [D.hE_eq]; unfold innerProd
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heq, div_self (D.S.hx_ne i), sub_self])
      have hterm_c : ∀ i : Fin D.S.k, ContinuousAt (fun w =>
          (siteDistD D.S.N D.zMap (D.S.x i) w)⁻¹ +
            Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) w *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) w))⁻¹) s := fun i => by
        have hd_c : ContinuousAt (fun w => siteDistD D.S.N D.zMap (D.S.x i) w) s :=
          continuousAt_const.mul (hzAt.sub continuousAt_const).norm
        have hd_p : 0 < siteDistD D.S.N D.zMap (D.S.x i) s := by
          unfold siteDistD; exact mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_i i)))
        exact (hd_c.inv₀ hd_p.ne').add (continuousAt_const.mul
          ((hd_c.mul (Real.continuous_sqrt.continuousAt.comp hd_c)).inv₀
            (mul_ne_zero hd_p.ne' (Real.sqrt_pos.mpr hd_p).ne')))
      have hsum_c : ∀ (t : Finset (Fin D.S.k)), ContinuousAt (fun w => ∑ i ∈ t,
          ((siteDistD D.S.N D.zMap (D.S.x i) w)⁻¹ +
            Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) w *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) w))⁻¹)) s := fun t =>
        Finset.induction_on t continuousAt_const (fun a s' ha ih => by
          simp_rw [Finset.sum_insert ha]
          exact (hterm_c a).add ih)
      exact hsum_c Finset.univ))
    havg_K
  -- Step 3: Select good radius `R ∈ [R₁ / 2, R₁] \ F_rad` via `markov_four_good_radius`:
  let f : Fin 4 → ℝ → ℝ
    | ⟨0, _⟩ => fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), (ℒ (circleMap 0 r θ) - D.Λ₀) ^ 2
    | ⟨1, _⟩ => fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), (ℒ_Ψ (circleMap 0 r θ)) ^ 2
    | ⟨2, _⟩ => fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), (logE (circleMap 0 r θ) - D.Λ₀) ^ 2
    | ⟨3, _⟩ => fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), K_site (circleMap 0 r θ)
  have hf_nn : ∀ (j : Fin 4) (r : ℝ), r ∈ Set.Icc (R₁ / 2) R₁ → 0 ≤ f j r := by
    intro j r _
    fin_cases j
    · exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    · exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    · exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    · exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by unfold siteDistD; positivity))
  have hf_int : ∀ j : Fin 4, IntegrableOn (f j) (Set.Icc (R₁ / 2) R₁) volume := by
    intro j
    fin_cases j
    · exact hrad0.1
    · exact hrad1.1
    · exact hrad2.1
    · exact hrad3.1
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_notF, hR_good⟩ :=
    markov_four_good_radius (by linarith only [hR1_pos] : R₁ / 2 < R₁) F_rad f hf_nn hf_int
  have hR_pos : 0 < R := by linarith only [hR_lo, hR1_pos]
  have hF_ne_R : ∀ θ : ℝ, D.F_poly.eval (D.zMap (circleMap 0 R θ)) ≠ 0 := by
    intro θ h0; apply hR_notF
    simp only [F_rad, Finset.mem_image, Finset.mem_union]
    refine ⟨circleMap 0 R θ, Or.inl (hZF_fin.mem_toFinset.mpr ⟨?_, h0⟩), by simp [circleMap, abs_of_pos hR_pos]⟩
    rw [Metric.mem_ball, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos]; linarith only [hR_hi, hR1_pos]
  have hE_ne_R : ∀ θ : ℝ, ∀ i : Fin D.S.k, D.zMap (circleMap 0 R θ) ≠ D.S.x i := by
    intro θ i heq; apply hR_notF
    simp only [F_rad, Finset.mem_image, Finset.mem_union]
    have hE0 : D.E_poly.eval (D.zMap (circleMap 0 R θ)) = 0 := by
      rw [D.hE_eq]; unfold innerProd
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [heq, div_self (D.S.hx_ne i), sub_self])
    refine ⟨circleMap 0 R θ, Or.inr (hZE_fin.mem_toFinset.mpr ⟨?_, hE0⟩), by simp [circleMap, abs_of_pos hR_pos]⟩
    rw [Metric.mem_ball, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos]; linarith only [hR_hi, hR1_pos]
  have h0_R : f 0 R ≤ 160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2) :=
    (hR_good 0).trans (by linarith only [hrad0.2])
  have h1_R : f 1 R ≤ 160 * Real.pi * (10815 * (10 * (D.S.k : ℝ)) ^ 2) :=
    (hR_good 1).trans (by linarith only [hrad1.2])
  have h2_R : f 2 R ≤ 160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2) :=
    (hR_good 2).trans (by linarith only [hrad2.2])
  have h3_R : f 3 R ≤ 160 * Real.pi * (40 * (D.S.k : ℝ) / R₁) := by
    have h1 := hR_good 3
    have h2 : (R₁ - R₁ / 2)⁻¹ * ∫ r in (R₁ / 2)..R₁, f 3 r ≤ 16 * Real.pi * (40 * (D.S.k : ℝ) / R₁) := hrad3.2
    linarith only [h1, h2]
  -- Step 4: Barrier/ACF lower bound at radius `R`:
  obtain ⟨u₁, u₂, hu₁_cont, hu₂_cont, hu₁_nn, hu_disj, hu₁_le, hu₂_eq, hacf_lower⟩ :=
    r3_acf_lower_for_radius D R hR_lo hR_hi
  -- Step 5: Reindex `Fin D.S.k` into inside (`In i`) and outside (`¬ In i`):
  let In : Fin D.S.k → Prop := fun i => ∃ s_i : ℂ, ‖s_i‖ < R ∧ D.zMap s_i = D.S.x i
  let e_in := Fintype.equivFin {i : Fin D.S.k // In i}
  let e_out := Fintype.equivFin {i : Fin D.S.k // ¬ In i}
  set k_in : ℕ := Fintype.card {i : Fin D.S.k // In i}
  set k_out : ℕ := Fintype.card {i : Fin D.S.k // ¬ In i}
  let e_sum : Fin (k_in + k_out) ≃ Fin D.S.k :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e_in.symm e_out.symm)).trans (Equiv.sumCompl In)
  have hk_sum : k_in + k_out = D.S.k := by
    have := Fintype.card_congr e_sum; simpa using this
  have he_in_prop : ∀ j : Fin (k_in + k_out), j.1 < k_in → In (e_sum j) := by
    intro j hj
    have h1 : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv_apply_left]
    dsimp [e_sum]; rw [h1]; exact (e_in.symm ⟨j.1, hj⟩).2
  have he_out_prop : ∀ j : Fin (k_in + k_out), k_in ≤ j.1 → ¬ In (e_sum j) := by
    intro j hj
    have hlt : j.1 - k_in < k_out := by omega
    have h1 : finSumFinEquiv.symm j = Sum.inr ⟨j.1 - k_in, hlt⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv_apply_right]; omega
    dsimp [e_sum]; rw [h1]; exact (e_out.symm ⟨j.1 - k_in, hlt⟩).2
  -- Step 6: Prepare `thm_1_1_fourier_upper_bound_assembly` arguments:
  let u₁_θ : ℝ → ℝ := fun θ => u₁ (circleMap 0 R θ)
  let u₂_θ : ℝ → ℝ := fun θ => u₂ (circleMap 0 R θ)
  let L_θ : ℝ → ℝ := fun θ => ℒ (circleMap 0 R θ)
  let L_Ψ_θ : ℝ → ℝ := fun θ => ℒ_Ψ (circleMap 0 R θ)
  let z_log : Fin (k_in + k_out) → ℝ → ℝ := fun j θ =>
    Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x (e_sum j)‖
  have hcm_cb : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.closedBall (0 : ℂ) R := fun θ => by
    rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos]
  have hcm_bigR : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := fun θ => by
    rw [Metric.mem_ball, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos]; linarith only [hR_hi, h2R1_le, hR1_pos]
  have hz_cont_R : Continuous (fun θ : ℝ => D.zMap (circleMap 0 R θ)) := continuous_iff_continuousAt.mpr (fun θ =>
    (D.hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcm_bigR θ))).comp (continuous_circleMap 0 R).continuousAt)
  have hE_ne0_R : ∀ θ : ℝ, D.E_poly.eval (D.zMap (circleMap 0 R θ)) ≠ 0 := by
    intro θ; rw [D.hE_eq]; unfold innerProd
    exact Finset.prod_ne_zero_iff.mpr (fun i _ h0 => hE_ne_R θ i ((div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm))
  have hL_cont : Continuous L_θ := by
    have hlogF : Continuous (fun θ : ℝ => Real.log ‖D.F_poly.eval (D.zMap (circleMap 0 R θ))‖) :=
      continuous_iff_continuousAt.mpr (fun θ => ContinuousAt.comp (g := Real.log)
        (f := fun t => ‖D.F_poly.eval (D.zMap (circleMap 0 R t))‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (hF_ne_R θ))) (D.F_poly.continuous.comp hz_cont_R).norm.continuousAt)
    exact hlogF.add (Complex.continuous_re.comp (continuous_circleMap 0 R))
  have hLΨ_cont : Continuous L_Ψ_θ := by
    have hlogE : Continuous (fun θ : ℝ => Real.log ‖D.E_poly.eval (D.zMap (circleMap 0 R θ))‖) :=
      continuous_iff_continuousAt.mpr (fun θ => ContinuousAt.comp (g := Real.log)
        (f := fun t => ‖D.E_poly.eval (D.zMap (circleMap 0 R t))‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (hE_ne0_R θ))) (D.E_poly.continuous.comp hz_cont_R).norm.continuousAt)
    exact (hL_cont.sub continuous_const).sub hlogE
  have hu₁_cont_θ : Continuous u₁_θ :=
    continuousOn_univ.mp (hu₁_cont.comp (continuous_circleMap 0 R).continuousOn (fun θ _ => hcm_cb θ))
  have hu₂_cont_θ : Continuous u₂_θ :=
    continuousOn_univ.mp (hu₂_cont.comp (continuous_circleMap 0 R).continuousOn (fun θ _ => hcm_cb θ))
  have hdom : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u₁_θ θ ^ 2 + u₂_θ θ ^ 2 ≤ (R * Real.cos θ - L_θ θ) ^ 2 := by
    intro θ _
    set s : ℂ := circleMap 0 R θ
    have hs_re : s.re = R * Real.cos θ := by
      have h1 : s = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp [s, circleMap]
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hRcos_sub : R * Real.cos θ - L_θ θ = -Real.log ‖D.F_poly.eval (D.zMap s)‖ := by
      dsimp [L_θ, ℒ]; rw [hs_re]; ring
    rw [hRcos_sub]
    have h1 := hu₁_le s
    have h2 := hu₂_eq s
    have hnn1 := hu₁_nn s
    by_cases hpos : 0 ≤ -Real.log ‖D.F_poly.eval (D.zMap s)‖
    · have hu20 : u₂ s = 0 := by rw [h2]; exact max_eq_right (by linarith only [hpos])
      have hu1_le' : u₁ s ≤ -Real.log ‖D.F_poly.eval (D.zMap s)‖ := by rwa [max_eq_left hpos] at h1
      dsimp [u₁_θ, u₂_θ]; rw [hu20]; nlinarith only [hnn1, hu1_le']
    · push_neg at hpos
      have hu10 : u₁ s = 0 := le_antisymm (by rwa [max_eq_right hpos.le] at h1) hnn1
      have hu2_val : u₂ s = Real.log ‖D.F_poly.eval (D.zMap s)‖ := by rw [h2]; exact max_eq_left (by linarith only [hpos])
      dsimp [u₁_θ, u₂_θ]; rw [hu10, hu2_val]
      set a := Real.log ‖D.F_poly.eval (D.zMap s)‖
      nlinarith only []
  have hdecomp : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      L_θ θ = Real.log (‖D.Z‖ / (D.S.N : ℝ)) + (∑ j : Fin (k_in + k_out), z_log j θ) + L_Ψ_θ θ := by
    intro θ _
    set s : ℂ := circleMap 0 R θ
    have hsum_log : ∑ j : Fin (k_in + k_out), z_log j θ = logE s := by
      have h1 : ∑ j : Fin (k_in + k_out), z_log j θ = ∑ i : Fin D.S.k, Real.log ‖1 - D.zMap s / D.S.x i‖ :=
        Equiv.sum_comp e_sum (fun i : Fin D.S.k => Real.log ‖1 - D.zMap s / D.S.x i‖)
      rw [h1, ← Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (fun h0 =>
        hE_ne_R θ i ((div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm)))]
      dsimp [logE]; rw [D.hE_eq]; unfold innerProd; rw [norm_prod]
    rw [hsum_log]; dsimp [L_θ, L_Ψ_θ, ℒ_Ψ]; ring
  -- Sharp `(k / N) * (1 + log(N / k))² ≤ 10⁻²⁸` via 5th-power trick (no `rpow`):
  have hkN_log2_sharp : ((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) ^ 2 ≤ (10 : ℝ)⁻¹ ^ 28 := by
    set u : ℝ := (D.S.N : ℝ) / (D.S.k : ℝ)
    set y : ℝ := Real.log u
    have hu_pos : 0 < u := div_pos hN_pos hk_pos
    have hy1 : (1 : ℝ) ≤ y := hlog_ge1
    have h10 : (y / 10) ^ 10 ≤ u := by
      have h1 : y / 10 ≤ Real.exp (y / 10) := by linarith only [Real.add_one_le_exp (y / 10)]
      have h2 := pow_le_pow_left₀ (by linarith only [hy1]) h1 10
      rw [← Real.exp_nat_mul] at h2
      have h3 : (10 : ℕ) * (y / 10) = y := by push_cast; ring
      rw [h3, Real.exp_log hu_pos] at h2
      exact h2
    have hpow5 : (((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + y) ^ 2) ^ 5 ≤ ((10 : ℝ)⁻¹ ^ 28) ^ 5 := by
      have h1y : (1 + y) ^ 10 ≤ (20 : ℝ) ^ 10 * u := by
        have hle2 : 1 + y ≤ 20 * (y / 10) := by linarith only [hy1]
        calc (1 + y) ^ 10 ≤ (20 * (y / 10)) ^ 10 := pow_le_pow_left₀ (by linarith only [hy1]) hle2 10
          _ = (20 : ℝ) ^ 10 * (y / 10) ^ 10 := mul_pow _ _ _
          _ ≤ (20 : ℝ) ^ 10 * u := mul_le_mul_of_nonneg_left h10 (by positivity)
      have hrew : (((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + y) ^ 2) ^ 5 = ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 5 * (1 + y) ^ 10 := by ring
      rw [hrew]
      have hmul : ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 5 * (1 + y) ^ 10 ≤ ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 5 * ((20 : ℝ) ^ 10 * u) :=
        mul_le_mul_of_nonneg_left h1y (by positivity)
      have hcancel : ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 5 * ((20 : ℝ) ^ 10 * u) = (20 : ℝ) ^ 10 * ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 4 := by
        dsimp [u]; field_simp [hk_pos.ne', hN_pos.ne']
      rw [hcancel] at hmul
      have hk4 : ((D.S.k : ℝ) / (D.S.N : ℝ)) ^ 4 ≤ (2 * (10 : ℝ)⁻¹ ^ 40) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hkN_le 4
      have hc : (20 : ℝ) ^ 10 * (2 * (10 : ℝ)⁻¹ ^ 40) ^ 4 ≤ ((10 : ℝ)⁻¹ ^ 28) ^ 5 := by norm_num
      exact hmul.trans ((mul_le_mul_of_nonneg_left hk4 (by positivity)).trans hc)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp hpow5
  -- L² bound `∫ L_θ² ≤ π R² * 10⁻⁴ * ((k_in + k_out) / N)`:
  have hsq : (∫ θ in (0 : ℝ)..(2 * Real.pi), L_θ θ ^ 2) ≤
      Real.pi * R ^ 2 * (10 : ℝ)⁻¹ ^ 4 * (((k_in + k_out : ℕ) : ℝ) / (D.S.N : ℝ)) := by
    rw [hk_sum]
    have hpt : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), L_θ θ ^ 2 ≤ 2 * (L_θ θ - D.Λ₀) ^ 2 + 2 * D.Λ₀ ^ 2 := fun θ _ => by
      set a := L_θ θ; set b := D.Λ₀; nlinarith only [sq_nonneg (a - 2 * b)]
    have hL2_ii : IntervalIntegrable (fun θ : ℝ => L_θ θ ^ 2) volume 0 (2 * Real.pi) :=
      (hL_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hLsub_ii : IntervalIntegrable (fun θ : ℝ => 2 * (L_θ θ - D.Λ₀) ^ 2) volume 0 (2 * Real.pi) :=
      (((hL_cont.sub continuous_const).pow 2).const_mul 2).intervalIntegrable 0 (2 * Real.pi)
    have hmono : (∫ θ in (0 : ℝ)..(2 * Real.pi), L_θ θ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * (L_θ θ - D.Λ₀) ^ 2 + 2 * D.Λ₀ ^ 2) :=
      intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hL2_ii
        (hLsub_ii.add intervalIntegrable_const)
        (fun θ hθ => hpt θ (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hθ))
    rw [intervalIntegral.integral_add hLsub_ii intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hmono
    have hΛ2 : D.Λ₀ ^ 2 ≤ (10 * (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ D.hΛ₀_le.1 D.hΛ₀_le.2 2
    have hR2_lo : (10 : ℝ)⁻¹ ^ 18 * (D.S.N : ℝ) ^ 2 / 4 ≤ R ^ 2 := by
      have h1 : ((10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by positivity) hR_lo 2
      linarith only [h1, show ((10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2) ^ 2 = (10 : ℝ)⁻¹ ^ 18 * (D.S.N : ℝ) ^ 2 / 4 by ring]
    have hRHS_lo : (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 22 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) ≤
        Real.pi * R ^ 2 * (10 : ℝ)⁻¹ ^ 4 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
      have h1 : Real.pi * ((10 : ℝ)⁻¹ ^ 18 * (D.S.N : ℝ) ^ 2 / 4) * (10 : ℝ)⁻¹ ^ 4 * ((D.S.k : ℝ) / (D.S.N : ℝ)) =
          (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 22 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) := by
        field_simp [hN_pos.ne'] <;> ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR2_lo Real.pi_pos.le) (by positivity)) (by positivity)
    have ht1 : 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), (L_θ θ - D.Λ₀) ^ 2) ≤
        (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) := by
      have h1 : 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), (L_θ θ - D.Λ₀) ^ 2) ≤
          2 * (160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_left h0_R (by norm_num)
      have h2 : 2 * (160 * Real.pi * (1802 * (10 * (D.S.k : ℝ)) ^ 2)) =
          (57664000 : ℝ) * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by
        field_simp [hN_pos.ne'] <;> ring
      rw [h2] at h1
      have h3 : (57664000 : ℝ) * ((D.S.k : ℝ) / (D.S.N : ℝ)) ≤ (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 := by
        have hc : (57664000 : ℝ) * (2 * (10 : ℝ)⁻¹ ^ 40) ≤ (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 := by norm_num
        linarith only [mul_le_mul_of_nonneg_left hkN_le (by norm_num : (0 : ℝ) ≤ 57664000), hc]
      exact h1.trans (by nlinarith only [h3, show 0 < Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) by positivity])
    have ht2 : 2 * Real.pi * (2 * D.Λ₀ ^ 2) ≤
        (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) := by
      have h1 : 2 * Real.pi * (2 * D.Λ₀ ^ 2) ≤
          400 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) * (((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) ^ 2) := by
        have hrew : 400 * Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) *
              (((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) ^ 2) =
            2 * Real.pi * (2 * (10 * (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ)))) ^ 2) := by
          field_simp [hN_pos.ne'] <;> ring
        rw [hrew]; nlinarith only [hΛ2, Real.pi_pos]
      have h2 : 400 * (((D.S.k : ℝ) / (D.S.N : ℝ)) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) ^ 2) ≤
          (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 := by
        have hc : (400 : ℝ) * (10 : ℝ)⁻¹ ^ 28 ≤ (1 / 8 : ℝ) * (10 : ℝ)⁻¹ ^ 22 := by norm_num
        linarith only [mul_le_mul_of_nonneg_left hkN_log2_sharp (by norm_num : (0 : ℝ) ≤ 400), hc]
      exact h1.trans (by nlinarith only [h2, show 0 < Real.pi * (D.S.k : ℝ) * (D.S.N : ℝ) by positivity])
    linarith only [hmono, ht1, ht2, hRHS_lo]
  have hΨ : -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ_θ θ) ≤
      Real.pi * R ^ 2 * (0 * (10 : ℝ)⁻¹ ^ 9 + (1 / 100 : ℝ)) * (((k_in + k_out : ℕ) : ℝ) / (D.S.N : ℝ)) := by
    rw [hk_sum, zero_mul, zero_add]
    exact r3_Lpsi_cos_bound D hR_lo hR_hi hF_ne_R hE_ne_R h1_R h2_R h3_R
  have hz_all : ∀ j : Fin (k_in + k_out),
      IntervalIntegrable (fun θ => Real.cos θ * z_log j θ) volume 0 (2 * Real.pi) ∧
      (j.1 < k_in → -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log j θ) ≤
        Real.pi * R ^ 2 / (D.S.N : ℝ) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9 + (10 : ℝ)⁻¹ ^ 4)) ∧
      (k_in ≤ j.1 → -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log j θ) ≤
        Real.pi * R ^ 2 / (D.S.N : ℝ) * (3 / 2 + (10 : ℝ)⁻¹ ^ 4)) := by
    intro j
    by_cases hj : j.1 < k_in
    · obtain ⟨s_i, hsi_lt, hsi_eq⟩ := he_in_prop j hj
      have hb := r3_zlog_inside_bound D hR_lo hR_hi (e_sum j) hsi_lt hsi_eq
      exact ⟨hb.1, fun _ => hb.2, fun hge => absurd hj (not_lt.mpr hge)⟩
    · have hge : k_in ≤ j.1 := not_lt.mp hj
      have hnotIn : ¬ In (e_sum j) := he_out_prop j hge
      have hout_s : ∀ s : ℂ, ‖s‖ ≤ R → D.zMap s ≠ D.S.x (e_sum j) := by
        intro s hs heq
        rcases lt_or_eq_of_le hs with hlt | hnorm_eq
        · exact hnotIn ⟨s, hlt, heq⟩
        · have hs_cm : s = circleMap 0 R (Complex.arg s) := by
            simp only [circleMap, zero_add, ← hnorm_eq, Complex.norm_mul_exp_arg_mul_I]
          rw [hs_cm] at heq
          exact hE_ne_R (Complex.arg s) (e_sum j) heq
      have hb := r3_zlog_outside_bound D hR_lo hR_hi (e_sum j) hout_s
      exact ⟨hb.1, fun hlt => absurd hlt (not_lt.mpr hge), fun _ => hb.2⟩
  -- Step 7: Apply `thm_1_1_fourier_upper_bound_assembly` and contradict `hacf_lower`!
  have hupper := thm_1_1_fourier_upper_bound_assembly R hR_pos D.S.N k_in k_out (by omega)
    u₁_θ u₂_θ L_θ L_Ψ_θ z_log (Real.log (‖D.Z‖ / (D.S.N : ℝ)))
    0 2000 ((10 : ℝ)⁻¹ ^ 9) ((10 : ℝ)⁻¹ ^ 4) (1 / 100) ((10 : ℝ)⁻¹ ^ 4) ((10 : ℝ)⁻¹ ^ 4)
    hdom hdecomp
    (((hu₁_cont_θ.pow 2).add (hu₂_cont_θ.pow 2)).intervalIntegrable 0 (2 * Real.pi))
    (hL_cont.intervalIntegrable 0 (2 * Real.pi)) ((hL_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
    ((Real.continuous_cos.mul hLΨ_cont).intervalIntegrable 0 (2 * Real.pi))
    (fun j => (hz_all j).1) hsq hΨ (fun j hj => (hz_all j).2.1 hj) (fun j hj => (hz_all j).2.2 hj)
    (by positivity) (by positivity)
  have hsum_eq_acf : (∫ θ in (0 : ℝ)..(2 * Real.pi), (u₁_θ θ ^ 2 + u₂_θ θ ^ 2)) =
      circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R := by
    have hi1 : IntervalIntegrable (fun θ : ℝ => u₁_θ θ ^ 2) volume 0 (2 * Real.pi) :=
      (hu₁_cont_θ.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun θ : ℝ => u₂_θ θ ^ 2) volume 0 (2 * Real.pi) :=
      (hu₂_cont_θ.pow 2).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hi1 hi2]
    simp only [circleMeanSq, u₁_θ, u₂_θ, circleMap]
  rw [hsum_eq_acf, hk_sum] at hupper
  have hchain := hacf_lower.trans hupper
  have hcoef : (3 / 2 + (0 + 2000) * (10 : ℝ)⁻¹ ^ 9 + ((10 : ℝ)⁻¹ ^ 4 + 1 / 100 + (10 : ℝ)⁻¹ ^ 4 + (10 : ℝ)⁻¹ ^ 4)) <
      (198 / 100 : ℝ) := by norm_num
  have hpos_fac : 0 < Real.pi * R ^ 2 * ((D.S.k : ℝ) / (D.S.N : ℝ)) := by positivity
  nlinarith only [hchain, hcoef, hpos_fac]

end DualSmale.Sec6
end section

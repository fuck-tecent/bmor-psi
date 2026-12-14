import Conjectures.Tfc.Tf079Part02.PohozaevDilation

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

section PohozaevIdentity

variable {a : Parameters}

theorem wave_localEnergy_unit (ha : a.IsAdmissible) (hp : 2 < a.p) (z : Z) :
    let hE : E := (1 / sb a) • expo a.p z.2
    localEnergy a (wave a.N z) =
      (Real.exp z.1) ^ (a.N : ℝ) *
        ∫ y in ball (0 : Space a.N) 1, fpot a (sb a * hE (coord y)) ∂volume := by
  intro hE
  have hR : 0 < Real.exp z.1 := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hq0 : 0 < a.q := ha.q_pos
  have hint_m : massL2 (wave a.N z) =
      (Real.exp z.1) ^ (a.N : ℝ) * ∫ y in ball (0 : Space a.N) 1, (Real.exp (z.2 (coord y))) ^ 2 ∂volume := by
    unfold massL2 lebesgue
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball (0 : Space a.N) (Real.exp z.1))
      (Eventually.of_forall fun x hx => by simp [wave_out z hx])]
    have hc : (∫ x in ball (0 : Space a.N) (Real.exp z.1), |wave a.N z x| ^ 2 ∂volume) =
        ∫ x, (Real.exp (z.2 (coord ((Real.exp z.1)⁻¹ • x)))) ^ 2 ∂Spectral079.coreMeasure a.N (Real.exp z.1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [wave_in z hx, abs_of_pos (Real.exp_pos _)]
      rfl
    rw [hc]
    exact set_scale hR (fun y => (Real.exp (z.2 (coord y))) ^ 2)
  have hint_q : localLq a.q (wave a.N z) =
      (Real.exp z.1) ^ (a.N : ℝ) * ∫ y in ball (0 : Space a.N) 1, (Real.exp (z.2 (coord y))) ^ a.q ∂volume := by
    unfold localLq lebesgue
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball (0 : Space a.N) (Real.exp z.1))
      (Eventually.of_forall fun x hx => by simp [absPow, wave_out z hx, Real.zero_rpow hq0.ne'])]
    have hc : (∫ x in ball (0 : Space a.N) (Real.exp z.1), absPow a.q (wave a.N z) x ∂volume) =
        ∫ x, (Real.exp (z.2 (coord ((Real.exp z.1)⁻¹ • x)))) ^ a.q ∂Spectral079.coreMeasure a.N (Real.exp z.1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [absPow, wave_in z hx, abs_of_pos (Real.exp_pos _)]
      rfl
    rw [hc]
    exact set_scale hR (fun y => (Real.exp (z.2 (coord y))) ^ a.q)
  unfold localEnergy
  rw [hint_m, hint_q]
  have hi2 : IntegrableOn (fun y => (Real.exp (z.2 (coord y))) ^ 2 / 2) (ball (0 : Space a.N) 1) volume := by
    have hc : Continuous (fun y : Space a.N => (Real.exp (z.2 (coord y))) ^ 2 / 2) :=
      ((Real.continuous_exp.comp (z.2.continuous.comp coord_cont)).pow 2).div_const 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hiq : IntegrableOn (fun y => (Real.exp (z.2 (coord y))) ^ a.q / a.q) (ball (0 : Space a.N) 1) volume := by
    have hc : Continuous (fun y : Space a.N => (Real.exp (z.2 (coord y))) ^ a.q / a.q) :=
      ((Real.continuous_exp.comp (z.2.continuous.comp coord_cont)).rpow_const
        fun _ => Or.inl (Real.exp_pos _).ne').div_const a.q
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hsum : (∫ y in ball (0 : Space a.N) 1, fpot a (sb a * hE (coord y)) ∂volume) =
      (∫ y in ball (0 : Space a.N) 1, (Real.exp (z.2 (coord y))) ^ 2 ∂volume) / 2 +
      (∫ y in ball (0 : Space a.N) 1, (Real.exp (z.2 (coord y))) ^ a.q ∂volume) / a.q := by
    have hpt : (fun y : Space a.N => fpot a (sb a * hE (coord y))) =
        fun y => (Real.exp (z.2 (coord y))) ^ 2 / 2 + (Real.exp (z.2 (coord y))) ^ a.q / a.q := by
      funext y
      have h1 : sb a * hE (coord y) = (Real.exp (z.2 (coord y))) ^ a.p := by
        change sb a * ((1 / sb a) * expo a.p z.2 (coord y)) = _
        rw [expo_apply, ← mul_assoc, mul_one_div_cancel hsb.ne', one_mul, exp_rpow]
      rw [h1, fpot_of_pow hp (Real.exp_pos _).le]
    rw [hpt, integral_add hi2 hiq, integral_div, integral_div]
  rw [hsum]
  ring

theorem wave_interaction_unit (ha : a.IsAdmissible) (hp : 2 < a.p) (z : Z) :
    let hE : E := (1 / sb a) • expo a.p z.2
    interaction a (wave a.N z) =
      (Real.exp z.1) ^ ((a.N : ℝ) + a.alpha) *
        (sb a ^ 2 * ∫ y in ball (0 : Space a.N) 1, V a hE y * hE (coord y) ∂volume) := by
  intro hE
  have hR : 0 < Real.exp z.1 := Real.exp_pos _
  have hsb := sb_pos ha hp
  unfold interaction lebesgue
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball (0 : Space a.N) (Real.exp z.1))
    (Eventually.of_forall fun x hx => by
      simp [absPow, wave_out z hx, Real.zero_rpow ha.p_pos.ne'])]
  have hcongr : (∫ x in ball (0 : Space a.N) (Real.exp z.1),
        potential a (wave a.N z) x * absPow a.p (wave a.N z) x ∂volume) =
      ∫ x, ((Real.exp z.1) ^ a.alpha * sb a ^ 2 *
        (V a hE ((Real.exp z.1)⁻¹ • x) * hE (coord ((Real.exp z.1)⁻¹ • x))))
          ∂Spectral079.coreMeasure a.N (Real.exp z.1) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Spectral079.Compact.pot_eq ha (wave_env z).supp]
    have hpot1 : (∫ y, rieszKernel a.N a.alpha (x - y) * absPow a.p (wave a.N z) y
          ∂Spectral079.coreMeasure a.N (Real.exp z.1)) =
        ∫ y, rieszKernel a.N a.alpha (x - y) * expo a.p z.2 (index (Real.exp z.1) y)
          ∂Spectral079.coreMeasure a.N (Real.exp z.1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [absPow, abs_of_nonneg (wave_nonneg z y), wave_pow z a.p hy]
    rw [hpot1, conv_scale hR (expo a.p z.2) x]
    have hV_scale : V a (expo a.p z.2) ((Real.exp z.1)⁻¹ • x) = sb a * V a hE ((Real.exp z.1)⁻¹ • x) := by
      unfold V
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change rieszKernel a.N a.alpha ((Real.exp z.1)⁻¹ • x - y) * expo a.p z.2 (coord y) =
        sb a * (rieszKernel a.N a.alpha ((Real.exp z.1)⁻¹ • x - y) * ((1 / sb a) * expo a.p z.2 (coord y)))
      have hsb0 : sb a ≠ 0 := hsb.ne'
      field_simp
    have hhx : absPow a.p (wave a.N z) x = sb a * hE (coord ((Real.exp z.1)⁻¹ • x)) := by
      rw [absPow, abs_of_nonneg (wave_nonneg z x), wave_pow z a.p hx]
      change expo a.p z.2 (coord ((Real.exp z.1)⁻¹ • x)) =
        sb a * ((1 / sb a) * expo a.p z.2 (coord ((Real.exp z.1)⁻¹ • x)))
      rw [← mul_assoc, mul_one_div_cancel hsb.ne', one_mul]
    rw [hV_scale, hhx]
    ring
  rw [hcongr, integral_const_mul,
    set_scale hR (fun y => V a hE y * hE (coord y)),
    Real.rpow_add hR]
  unfold Spectral079.coreMeasure
  ring

theorem riesz_shift_integral_le (ha : a.IsAdmissible) {r : ℝ} {x : Space a.N}
    (hx : x ∈ ball (0 : Space a.N) r) :
    (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) ∂volume) ≤
      ∫ u in ball (0 : Space a.N) (2 * r), rieszKernel a.N a.alpha u ∂volume := by
  let e : Space a.N → Space a.N := fun y => x - y
  have hsub : ball (0 : Space a.N) r ⊆ e ⁻¹' ball 0 (2 * r) := fun y hy => by
    rw [mem_preimage, mem_ball_zero_iff]
    exact (norm_sub_le x y).trans_lt (by linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy])
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' ball 0 (2 * r)))
      (volume.restrict (ball 0 (2 * r))) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hie : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y)) (e ⁻¹' ball 0 (2 * r)) volume :=
    hmp.integrable_comp_of_integrable
      (rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (2 * r))
  have h1 := setIntegral_mono_set hie
    (Eventually.of_forall fun _ => rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
    (Eventually.of_forall hsub)
  have he_meas : MeasurableSet (e ⁻¹' ball 0 (2 * r)) :=
    measurableSet_ball.preimage (measurable_const.sub measurable_id)
  have h2 : (∫ y in e ⁻¹' ball 0 (2 * r), rieszKernel a.N a.alpha (x - y) ∂volume) =
      ∫ u in ball (0 : Space a.N) (2 * r), rieszKernel a.N a.alpha u ∂volume := by
    rw [← integral_indicator he_meas, ← integral_indicator measurableSet_ball]
    have hcomp : (fun y => (e ⁻¹' ball 0 (2 * r)).indicator (fun y => rieszKernel a.N a.alpha (x - y)) y) =
        fun y => (ball (0 : Space a.N) (2 * r)).indicator (rieszKernel a.N a.alpha) (x - y) := by
      funext y
      by_cases hy : x - y ∈ ball (0 : Space a.N) (2 * r)
      · have hy' : y ∈ e ⁻¹' ball 0 (2 * r) := hy
        rw [indicator_of_mem hy', indicator_of_mem hy]
      · have hy' : y ∉ e ⁻¹' ball 0 (2 * r) := hy
        rw [indicator_of_notMem hy', indicator_of_notMem hy]
    rw [hcomp]
    exact integral_sub_left_eq_self _ volume x
  exact h1.trans_eq h2

theorem bilinear_riesz_symm (ha : a.IsAdmissible) {r : ℝ} (_hr : 0 < r)
    {f g : Space a.N → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (ball 0 r)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ball 0 r)))
    {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ ball (0 : Space a.N) r, |f x| ≤ M)
    (hg_bd : ∀ x ∈ ball (0 : Space a.N) r, |g x| ≤ M) :
    (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r,
      rieszKernel a.N a.alpha (x - y) * g y ∂volume) * f x ∂volume) =
    ∫ y in ball (0 : Space a.N) r, (∫ x in ball (0 : Space a.N) r,
      rieszKernel a.N a.alpha (y - x) * f x ∂volume) * g y ∂volume := by
  let μr := volume.restrict (ball (0 : Space a.N) r)
  have : IsFiniteMeasure μr := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  let Kbound := ∫ u in ball (0 : Space a.N) (2 * r), rieszKernel a.N a.alpha u ∂volume
  have hprod : Integrable (fun z : Space a.N × Space a.N =>
      rieszKernel a.N a.alpha (z.1 - z.2) * g z.2 * f z.1) (μr.prod μr) := by
    have hmeas : AEStronglyMeasurable (fun z : Space a.N × Space a.N =>
        rieszKernel a.N a.alpha (z.1 - z.2) * g z.2 * f z.1) (μr.prod μr) :=
      (((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        hg_meas.comp_snd).mul hf_meas.comp_fst
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
      refine (hrow.const_mul (M * M)).mono'
        (((rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hg_meas |>.mul aestronglyMeasurable_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hn _), Real.norm_eq_abs, Real.norm_eq_abs]
      calc rieszKernel a.N a.alpha (x - y) * |g y| * |f x|
          ≤ rieszKernel a.N a.alpha (x - y) * M * M := by
            have h1 := mul_le_mul_of_nonneg_left (hg_bd y hy) (hn (x - y))
            have h2 := mul_le_mul h1 (hf_bd x hx) (abs_nonneg _) (mul_nonneg (hn _) hM)
            exact h2
        _ = M * M * rieszKernel a.N a.alpha (x - y) := by ring
    · refine (integrable_const (M * M * Kbound)).mono' hmeas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
      have hle1 : (∫ y, ‖rieszKernel a.N a.alpha (x - y) * g y * f x‖ ∂μr) ≤
          M * M * ∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) ∂volume := by
        rw [← integral_const_mul]
        have hdom_y : Integrable (fun y => ‖rieszKernel a.N a.alpha (x - y) * g y * f x‖) μr := by
          refine (hrow.const_mul (M * M)).mono'
            ((((rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
              hg_meas |>.mul aestronglyMeasurable_const).norm) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_norm, norm_mul, norm_mul, Real.norm_of_nonneg (hn _), Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := mul_le_mul_of_nonneg_left (hg_bd y hy) (hn (x - y))
          have h2 := mul_le_mul h1 (hf_bd x hx) (abs_nonneg _) (mul_nonneg (hn _) hM)
          linarith [show rieszKernel a.N a.alpha (x - y) * M * M = M * M * rieszKernel a.N a.alpha (x - y) by ring]
        refine integral_mono_ae hdom_y (hrow.const_mul (M * M)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hn _), Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := mul_le_mul_of_nonneg_left (hg_bd y hy) (hn (x - y))
        have h2 := mul_le_mul h1 (hf_bd x hx) (abs_nonneg _) (mul_nonneg (hn _) hM)
        linarith [show rieszKernel a.N a.alpha (x - y) * M * M = M * M * rieszKernel a.N a.alpha (x - y) by ring]
      have hle2 : (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) ∂volume) ≤ Kbound :=
        riesz_shift_integral_le ha hx
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (mul_nonneg hM hM))
  have h1 : (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r,
        rieszKernel a.N a.alpha (x - y) * g y ∂volume) * f x ∂volume) =
      ∫ x, ∫ y, rieszKernel a.N a.alpha (x - y) * g y * f x ∂μr ∂μr := by
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_mul_const]
  have h2 : (∫ y in ball (0 : Space a.N) r, (∫ x in ball (0 : Space a.N) r,
        rieszKernel a.N a.alpha (y - x) * f x ∂volume) * g y ∂volume) =
      ∫ y, ∫ x, rieszKernel a.N a.alpha (x - y) * g y * f x ∂μr ∂μr := by
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    have hkn : rieszKernel a.N a.alpha (y - x) = rieszKernel a.N a.alpha (x - y) := by
      rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]; dsimp; rw [norm_sub_rev]
    rw [hkn]; ring
  rw [h1, h2, integral_integral_swap hprod]

theorem pohozaev_difference_split (ha : a.IsAdmissible) (hp : 2 < a.p) (z : Z)
    {r : ℝ} (hr1 : 1 < r) :
    let R := Real.exp z.1
    let hE : E := (1 / sb a) • expo a.p z.2
    let IC := ∫ y in ball (0 : Space a.N) 1, fpot a (sb a * hE (coord y)) ∂volume
    let ID := sb a ^ 2 * ∫ y in ball (0 : Space a.N) 1, V a hE y * hE (coord y) ∂volume
    let ρ1 : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator (fun y => sb a * hE (coord y))
    let ρr : Space a.N → ℝ := (ball (0 : Space a.N) r).indicator (fun y => sb a * hE (coord (r⁻¹ • y)))
    let V1 : Space a.N → ℝ := fun x => sb a * V a hE x
    let S_r := ball (0 : Space a.N) r \ ball (0 : Space a.N) 1
    (r ^ (a.N : ℝ) * IC - r ^ ((a.N : ℝ) + a.alpha) * (R ^ a.alpha * ID / (2 * a.p))) -
      (IC - R ^ a.alpha * ID / (2 * a.p)) =
      (∫ x in ball (0 : Space a.N) 1,
        (fpot a (ρr x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr x - ρ1 x)) ∂volume) +
      (∫ x in S_r, (fpot a (ρr x) - (R ^ a.alpha / a.p) * V1 x * ρr x) ∂volume) -
      (R ^ a.alpha / (2 * a.p)) *
        ∫ x in ball (0 : Space a.N) r,
          (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * (ρr y - ρ1 y) ∂volume) *
            (ρr x - ρ1 x) ∂volume := by
  intro R hE IC ID ρ1 ρr V1 S_r
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hsb := sb_pos ha hp
  have hsub : ball (0 : Space a.N) 1 ⊆ ball (0 : Space a.N) r := ball_subset_ball hr1.le
  have hunion : ball (0 : Space a.N) r = ball (0 : Space a.N) 1 ∪ S_r := (union_sdiff_cancel hsub).symm
  have hdisj : Disjoint (ball (0 : Space a.N) 1) S_r := disjoint_sdiff_self_right
  have hSm : MeasurableSet S_r := measurableSet_ball.diff measurableSet_ball
  -- Scaling for r^N * IC
  have hIC_scale : r ^ (a.N : ℝ) * IC = ∫ x in ball (0 : Space a.N) r, fpot a (ρr x) ∂volume := by
    have h1 := set_scale hr0 (fun y : Space a.N => fpot a (sb a * hE (coord y)))
    unfold Spectral079.coreMeasure at h1
    rw [← h1]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only [ρr]
    rw [indicator_of_mem hx]
  -- Scaling for r^(N+α) * ID
  have hID_scale : r ^ ((a.N : ℝ) + a.alpha) * ID =
      ∫ x in ball (0 : Space a.N) r,
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) * ρr x ∂volume := by
    have hinner : ∀ x ∈ ball (0 : Space a.N) r,
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) =
          r ^ a.alpha * sb a * V a hE (r⁻¹ • x) := by
      intro x _
      have heq1 : (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) =
          sb a * ∫ y, rieszKernel a.N a.alpha (x - y) * hE (index r y) ∂Spectral079.coreMeasure a.N r := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        dsimp only [ρr, index]
        rw [indicator_of_mem hy]
        ring
      rw [heq1, conv_scale hr0 hE x]
      ring
    have h2 : (∫ x in ball (0 : Space a.N) r,
          (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) * ρr x ∂volume) =
        r ^ a.alpha * sb a ^ 2 *
          ∫ x, V a hE (r⁻¹ • x) * hE (coord (r⁻¹ • x)) ∂Spectral079.coreMeasure a.N r := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [hinner x hx]
      dsimp only [ρr]
      rw [indicator_of_mem hx]
      ring
    rw [h2, set_scale hr0 (fun y : Space a.N => V a hE y * hE (coord y)), Real.rpow_add hr0]
    dsimp only [ID, Spectral079.coreMeasure]
    ring
  -- Express ID on ball 0 r via ρ1
  have hV1_eq : ∀ x : Space a.N,
      (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) = V1 x := by
    intro x
    dsimp only [V1, V, Spectral079.coreMeasure]
    rw [← integral_const_mul, hunion, setIntegral_union hdisj hSm]
    · have hzero : (∫ y in S_r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        dsimp only [ρ1]
        rw [indicator_of_notMem hy.2, mul_zero]
      rw [hzero, add_zero]
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      dsimp only [ρ1]
      rw [indicator_of_mem hy]
      ring
    · have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) 1 ⊆ ball 0 1)
      refine (hrow.mul_const (sb a * ‖hE‖)).mono'
        (hrow.aestronglyMeasurable.mul
          (((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
            measurableSet_ball).aestronglyMeasurable))
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)]
          refine mul_le_mul_of_nonneg_left ?_ (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
          dsimp only [ρ1]
          by_cases hy : y ∈ ball (0 : Space a.N) 1
          · rw [indicator_of_mem hy, norm_mul, Real.norm_of_nonneg hsb.le]
            exact mul_le_mul_of_nonneg_left (hE.norm_coe_le_norm _) hsb.le
          · rw [indicator_of_notMem hy, norm_zero]; positivity)
    · refine integrableOn_zero.congr_fun (fun y hy => ?_) hSm
      dsimp only [ρ1]; rw [indicator_of_notMem hy.2, mul_zero]
  have hID_eq : ID =
      ∫ x in ball (0 : Space a.N) r,
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) * ρ1 x ∂volume := by
    simp_rw [hV1_eq]
    rw [hunion, setIntegral_union hdisj hSm]
    · have hzero : (∫ x in S_r, V1 x * ρ1 x ∂volume) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx; dsimp only [ρ1]; rw [indicator_of_notMem hx.2, mul_zero]
      rw [hzero, add_zero]
      dsimp only [ID, V1]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only [ρ1]
      rw [indicator_of_mem hx]
      ring
    · have hvc : ContinuousOn (fun x => V1 x * (sb a * hE (coord x))) (closedBall 0 1) :=
        (continuousOn_const.mul (Vcont ha hE)).mul
          (continuous_const.mul (hE.continuous.comp coord_cont)).continuousOn
      refine ((hvc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).congr_fun
        (fun x hx => by dsimp only [ρ1]; rw [indicator_of_mem hx]) measurableSet_ball
    · refine integrableOn_zero.congr_fun (fun x hx => ?_) hSm
      dsimp only [ρ1]; rw [indicator_of_notMem hx.2, mul_zero]
  -- Bilinear expansion for B(ρr, ρr) - B(ρ1, ρ1) = 2 B(ρr - ρ1, ρ1) + B(ρr - ρ1, ρr - ρ1)
  let δ : Space a.N → ℝ := fun x => ρr x - ρ1 x
  have hM : 0 ≤ 2 * (sb a * ‖hE‖) := by positivity
  have hρ1_meas : AEStronglyMeasurable ρ1 (volume.restrict (ball 0 r)) :=
    ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
      measurableSet_ball).aestronglyMeasurable
  have hρr_meas : AEStronglyMeasurable ρr (volume.restrict (ball 0 r)) :=
    ((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
      measurableSet_ball).aestronglyMeasurable
  have hρ1_bd : ∀ x ∈ ball (0 : Space a.N) r, |ρ1 x| ≤ 2 * (sb a * ‖hE‖) := fun x _ => by
    dsimp only [ρ1]
    by_cases hx : x ∈ ball (0 : Space a.N) 1
    · rw [indicator_of_mem hx, abs_mul, abs_of_pos hsb]
      have h1 := mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm (coord x)) hsb.le
      linarith [mul_nonneg hsb.le (norm_nonneg hE)]
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  have hρr_bd : ∀ x ∈ ball (0 : Space a.N) r, |ρr x| ≤ 2 * (sb a * ‖hE‖) := fun x _ => by
    dsimp only [ρr]
    by_cases hx : x ∈ ball (0 : Space a.N) r
    · rw [indicator_of_mem hx, abs_mul, abs_of_pos hsb]
      have h1 := mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm (coord (r⁻¹ • x))) hsb.le
      linarith [mul_nonneg hsb.le (norm_nonneg hE)]
    · rw [indicator_of_notMem hx, abs_zero]; positivity
  have hδ_bd : ∀ x ∈ ball (0 : Space a.N) r, |δ x| ≤ 2 * (sb a * ‖hE‖) := fun x hx => by
    dsimp only [δ]
    have h1 : |ρr x| ≤ sb a * ‖hE‖ := by
      dsimp only [ρr]; rw [indicator_of_mem hx, abs_mul, abs_of_pos hsb]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) hsb.le
    have h2 : |ρ1 x| ≤ sb a * ‖hE‖ := by
      dsimp only [ρ1]
      by_cases hx1 : x ∈ ball (0 : Space a.N) 1
      · rw [indicator_of_mem hx1, abs_mul, abs_of_pos hsb]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) hsb.le
      · rw [indicator_of_notMem hx1, abs_zero]; positivity
    exact (abs_sub _ _).trans (by linarith)
  have hδ_meas : AEStronglyMeasurable δ (volume.restrict (ball 0 r)) := hρr_meas.sub hρ1_meas
  have hsym := bilinear_riesz_symm ha hr0 hρ1_meas hδ_meas hM hρ1_bd hδ_bd
  -- Helper: integrability of outer convolution integral on ball 0 r
  have hint_conv (f g : Space a.N → ℝ)
      (hf_m : AEStronglyMeasurable f (volume.restrict (ball 0 r)))
      (hg_m : AEStronglyMeasurable g (volume.restrict (ball 0 r)))
      (hf_b : ∀ x ∈ ball (0 : Space a.N) r, |f x| ≤ 2 * (sb a * ‖hE‖))
      (hg_b : ∀ x ∈ ball (0 : Space a.N) r, |g x| ≤ 2 * (sb a * ‖hE‖)) :
      IntegrableOn (fun x => (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * g y ∂volume) * f x)
        (ball (0 : Space a.N) r) volume := by
    let μr := volume.restrict (ball (0 : Space a.N) r)
    have : IsFiniteMeasure μr := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    let K2r := ∫ u in ball (0 : Space a.N) (2 * r), rieszKernel a.N a.alpha u ∂volume
    have hm1 : AEStronglyMeasurable (fun z : Space a.N × Space a.N =>
        rieszKernel a.N a.alpha (z.1 - z.2) * g z.2) (μr.prod μr) :=
      ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hg_m.comp_snd
    refine (integrable_const ((2 * (sb a * ‖hE‖)) * (2 * (sb a * ‖hE‖)) * K2r)).mono'
      (hm1.integral_prod_right'.mul hf_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
    have hint_g : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * g y) (ball 0 r) volume :=
      (hrow.mul_const (2 * (sb a * ‖hE‖))).mono' (hrow.aestronglyMeasurable.mul hg_m) (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
    have h1 : ‖∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * g y ∂volume‖ ≤
        (2 * (sb a * ‖hE‖)) * K2r := by
      calc _ ≤ ∫ y in ball (0 : Space a.N) r, ‖rieszKernel a.N a.alpha (x - y) * g y‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in ball (0 : Space a.N) r, (2 * (sb a * ‖hE‖)) * rieszKernel a.N a.alpha (x - y) ∂volume := by
            refine integral_mono_ae hint_g.norm (hrow.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _),
              Real.norm_eq_abs, mul_comm (2 * (sb a * ‖hE‖))]
            exact mul_le_mul_of_nonneg_left (hg_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
        _ = (2 * (sb a * ‖hE‖)) * ∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) ∂volume :=
            integral_const_mul _ _
        _ ≤ (2 * (sb a * ‖hE‖)) * K2r :=
            mul_le_mul_of_nonneg_left (riesz_shift_integral_le ha hx) hM
    have hK2r0 : 0 ≤ K2r := integral_nonneg fun _ => rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _
    calc _ ≤ ((2 * (sb a * ‖hE‖)) * K2r) * (2 * (sb a * ‖hE‖)) :=
          mul_le_mul h1 (hf_b x hx) (abs_nonneg _) (mul_nonneg hM hK2r0)
      _ = (2 * (sb a * ‖hE‖)) * (2 * (sb a * ‖hE‖)) * K2r := by ring
  have hD_diff : r ^ ((a.N : ℝ) + a.alpha) * ID - ID =
      2 * (∫ x in ball (0 : Space a.N) r, V1 x * δ x ∂volume) +
      ∫ x in ball (0 : Space a.N) r,
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x ∂volume := by
    rw [hID_scale, hID_eq]
    have hsplit_in (x : Space a.N) :
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) =
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) +
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) := by
      have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
      have hi1 : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * ρ1 y) (ball 0 r) volume :=
        (hrow.mul_const (2 * (sb a * ‖hE‖))).mono' (hrow.aestronglyMeasurable.mul hρ1_meas) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hρ1_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      have hi2 : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * δ y) (ball 0 r) volume :=
        (hrow.mul_const (2 * (sb a * ‖hE‖))).mono' (hrow.aestronglyMeasurable.mul (hρr_meas.sub hρ1_meas)) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hδ_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      rw [← integral_add hi1 hi2]
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [δ]; ring
    have hB1 := hint_conv ρ1 ρ1 hρ1_meas hρ1_meas hρ1_bd hρ1_bd
    have hB2 := hint_conv δ ρ1 (hρr_meas.sub hρ1_meas) hρ1_meas hδ_bd hρ1_bd
    have hB3 := hint_conv ρ1 δ hρ1_meas (hρr_meas.sub hρ1_meas) hρ1_bd hδ_bd
    have hB4 := hint_conv δ δ (hρr_meas.sub hρ1_meas) (hρr_meas.sub hρ1_meas) hδ_bd hδ_bd
    have hexpand : (∫ x in ball (0 : Space a.N) r,
          (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρr y ∂volume) * ρr x ∂volume) =
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) * ρ1 x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * ρ1 y ∂volume) * δ x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * ρ1 x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x ∂volume) := by
      have ha1 := integral_add ((hB1.add hB2).add hB3) hB4
      have ha2 := integral_add (hB1.add hB2) hB3
      have ha3 := integral_add hB1 hB2
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [← ha3, ← ha2, ← ha1]
      apply integral_congr_ae
      filter_upwards with x
      rw [hsplit_in x]
      have hρeq : ρr x = ρ1 x + δ x := by dsimp only [δ]; ring
      rw [hρeq]; ring
    rw [hexpand, hsym]
    simp_rw [hV1_eq]
    ring
  -- Split ∫_{ball 0 r} fpot(ρr) - ∫_{ball 0 1} fpot(ρ1) and ∫_{ball 0 r} V1 * δ across ball 0 1 ∪ S_r
  have hfpot_int_r : IntegrableOn (fun x => fpot a (ρr x)) (ball (0 : Space a.N) r) volume := by
    have hc : Continuous (fun x : Space a.N => fpot a (sb a * hE (coord (r⁻¹ • x)))) := by
      have hpos : ∀ x : Space a.N, 0 < sb a * hE (coord (r⁻¹ • x)) := fun x => by
        change 0 < sb a * ((1 / sb a) * expo a.p z.2 (coord (r⁻¹ • x)))
        rw [expo_apply]; positivity
      have hcont : Continuous (fun x : Space a.N => sb a * hE (coord (r⁻¹ • x))) :=
        continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))
      unfold fpot
      exact ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const 2).add
        ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const a.q)
    exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).congr_fun
      (fun x hx => by dsimp only [ρr]; rw [indicator_of_mem hx]) measurableSet_ball
  have hfpot_int_1 : IntegrableOn (fun x => fpot a (ρ1 x)) (ball (0 : Space a.N) 1) volume := by
    have hc : Continuous (fun x : Space a.N => fpot a (sb a * hE (coord x))) := by
      have hpos : ∀ x : Space a.N, 0 < sb a * hE (coord x) := fun x => by
        change 0 < sb a * ((1 / sb a) * expo a.p z.2 (coord x))
        rw [expo_apply]; positivity
      have hcont : Continuous (fun x : Space a.N => sb a * hE (coord x)) :=
        continuous_const.mul (hE.continuous.comp coord_cont)
      unfold fpot
      exact ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const 2).add
        ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const a.q)
    exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).congr_fun
      (fun x hx => by dsimp only [ρ1]; rw [indicator_of_mem hx]) measurableSet_ball
  have hV1δ_int : IntegrableOn (fun x => V1 x * δ x) (ball (0 : Space a.N) r) volume := by
    have hB := hint_conv δ ρ1 hδ_meas hρ1_meas hδ_bd hρ1_bd
    exact hB.congr (Eventually.of_forall fun x => by dsimp only; rw [hV1_eq])
  have hIC_diff : r ^ (a.N : ℝ) * IC - IC =
      (∫ x in ball (0 : Space a.N) 1, (fpot a (ρr x) - fpot a (ρ1 x)) ∂volume) +
      (∫ x in S_r, fpot a (ρr x) ∂volume) := by
    have hIC1 : IC = ∫ x in ball (0 : Space a.N) 1, fpot a (ρ1 x) ∂volume := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx; dsimp only [ρ1]; rw [indicator_of_mem hx]
    rw [hIC_scale, hIC1, hunion,
      setIntegral_union hdisj hSm (hfpot_int_r.mono_set hsub) (hfpot_int_r.mono_set sdiff_subset), add_sub_right_comm,
      ← integral_sub (hfpot_int_r.mono_set hsub) hfpot_int_1]
  have hV1_split : (∫ x in ball (0 : Space a.N) r, V1 x * δ x ∂volume) =
      (∫ x in ball (0 : Space a.N) 1, V1 x * (ρr x - ρ1 x) ∂volume) +
      (∫ x in S_r, V1 x * ρr x ∂volume) := by
    rw [hunion, setIntegral_union hdisj hSm (hV1δ_int.mono_set hsub) (hV1δ_int.mono_set sdiff_subset)]
    congr 1
    apply setIntegral_congr_fun hSm
    intro x hx
    dsimp only [δ, ρ1]
    rw [indicator_of_notMem hx.2, sub_zero]
  have hcombine1 : (∫ x in ball (0 : Space a.N) 1,
        (fpot a (ρr x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr x - ρ1 x)) ∂volume) =
      (∫ x in ball (0 : Space a.N) 1, (fpot a (ρr x) - fpot a (ρ1 x)) ∂volume) -
      (R ^ a.alpha / a.p) * (∫ x in ball (0 : Space a.N) 1, V1 x * (ρr x - ρ1 x) ∂volume) := by
    have h1 := (hfpot_int_r.mono_set hsub).sub hfpot_int_1
    have h2 : IntegrableOn (fun x => (R ^ a.alpha / a.p) * (V1 x * (ρr x - ρ1 x))) (ball 0 1) volume :=
      (hV1δ_int.mono_set hsub).const_mul (R ^ a.alpha / a.p)
    have hsub' := integral_sub h1 h2
    simp only [Pi.sub_apply] at hsub'
    rw [integral_const_mul] at hsub'
    rw [← hsub']
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hcombine2 : (∫ x in S_r, (fpot a (ρr x) - (R ^ a.alpha / a.p) * V1 x * ρr x) ∂volume) =
      (∫ x in S_r, fpot a (ρr x) ∂volume) -
      (R ^ a.alpha / a.p) * (∫ x in S_r, V1 x * ρr x ∂volume) := by
    have h1 : IntegrableOn (fun x => fpot a (ρr x)) S_r volume := hfpot_int_r.mono_set sdiff_subset
    have h2 : IntegrableOn (fun x => (R ^ a.alpha / a.p) * (V1 x * ρr x)) S_r volume := by
      have h2' : IntegrableOn (fun x => (R ^ a.alpha / a.p) * (V1 x * δ x)) S_r volume :=
        (hV1δ_int.mono_set sdiff_subset).const_mul (R ^ a.alpha / a.p)
      exact h2'.congr_fun (fun x hx => by
        dsimp only [δ, ρ1]; rw [indicator_of_notMem hx.2, sub_zero]) hSm
    have hsub' := integral_sub h1 h2
    rw [integral_const_mul] at hsub'
    rw [← hsub']
    apply integral_congr_ae
    filter_upwards with x
    ring
  have halg : (r ^ (a.N : ℝ) * IC - r ^ ((a.N : ℝ) + a.alpha) * (R ^ a.alpha * ID / (2 * a.p))) -
      (IC - R ^ a.alpha * ID / (2 * a.p)) =
      (r ^ (a.N : ℝ) * IC - IC) - (R ^ a.alpha / (2 * a.p)) * (r ^ ((a.N : ℝ) + a.alpha) * ID - ID) := by ring
  rw [halg, hIC_diff, hD_diff, hV1_split, hcombine1, hcombine2]
  have hp0 : a.p ≠ 0 := by linarith
  field_simp
  ring

theorem pohozaev_I1_tendsto (ha : a.IsAdmissible) (hp : 2 < a.p) (z : Z)
    (heq_ball : ∀ x ∈ closedBall (0 : Space a.N) 1,
      Ffun a (((1 / sb a) • expo a.p z.2) (coord x)) =
        ((Real.exp z.1) ^ a.alpha * sb a / bval a) * V a ((1 / sb a) • expo a.p z.2) x)
    (hdil : Tendsto (fun r : ℝ =>
      if hr : 1 ≤ r then
        (∫ y, ((dilateE ((1 / sb a) • expo a.p z.2) hr - (1 / sb a) • expo a.p z.2) (coord y)) ^ 2
          ∂Spectral079.coreMeasure a.N 1) / (r - 1)
      else 0) (𝓝[>] 1) (𝓝 0)) :
    let R := Real.exp z.1
    let hE : E := (1 / sb a) • expo a.p z.2
    let ρ1 : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator (fun y => sb a * hE (coord y))
    let ρr : ℝ → Space a.N → ℝ := fun r => (ball (0 : Space a.N) r).indicator (fun y => sb a * hE (coord (r⁻¹ • y)))
    let V1 : Space a.N → ℝ := fun x => sb a * V a hE x
    Tendsto (fun r : ℝ => (∫ x in ball (0 : Space a.N) 1,
      (fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x)) ∂volume) / (r - 1))
      (𝓝[>] 1) (𝓝 0) := by
  intro R hE ρ1 ρr V1
  let Λ := R ^ a.alpha * sb a / bval a
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  have hhE_pos : ∀ s : Segment, 0 < hE s := fun s => by
    change 0 < (1 / sb a) * expo a.p z.2 s; rw [expo_apply]; positivity
  obtain ⟨u0, hu0, hu0_le⟩ : ∃ u0 : ℝ, 0 < u0 ∧ ∀ s : Segment, u0 ≤ hE s := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMinOn ⟨⟨0, le_rfl, zero_le_one⟩, mem_univ _⟩
      hE.continuous.continuousOn
    exact ⟨hE s₀, hhE_pos s₀, fun s => hs₀ (mem_univ s)⟩
  obtain ⟨v0, hv0_le⟩ : ∃ v0 : ℝ, ∀ s : Segment, hE s ≤ v0 :=
    ⟨‖hE‖, fun s => (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm s)⟩
  obtain ⟨Kf, hKf, htay_f⟩ := fpot_taylor_bound ha hp (u := sb a * u0) (v := sb a * v0) (mul_pos hsb hu0)
  have hbound_tend : Tendsto (fun r : ℝ =>
      (Kf * sb a ^ 2) * (if hr : 1 ≤ r then
        (∫ y, ((dilateE hE hr - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) / (r - 1) else 0))
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [mul_zero] using hdil.const_mul (Kf * sb a ^ 2)
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [self_mem_nhdsWithin] with r (hr1 : 1 < r)
  simp only [hr1.le, ↓reduceDIte, Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr hr1)]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hr1.le)
  have hpt : ∀ x ∈ ball (0 : Space a.N) 1,
      ‖fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x)‖ ≤
        (Kf * sb a ^ 2) * ((dilateE hE hr1.le - hE) (coord x)) ^ 2 := by
    intro x hx
    have hxr : x ∈ ball (0 : Space a.N) r := ball_subset_ball hr1.le hx
    dsimp only [ρr, ρ1, V1]
    rw [indicator_of_mem hxr, indicator_of_mem hx, coord_inv_smul hr1.le hx]
    have hVeq : (R ^ a.alpha / a.p) * (sb a * V a hE x) =
        (bval a / a.p) * Ffun a (sb a * hE (coord x) / sb a) := by
      rw [mul_div_cancel_left₀ _ hsb.ne', heq_ball x (ball_subset_closedBall hx)]
      dsimp only [R, hE]
      have hb0 : bval a ≠ 0 := hb.ne'
      field_simp
    rw [hVeq, Real.norm_eq_abs]
    have h1 := htay_f (sb a * hE (coord x))
      ⟨mul_le_mul_of_nonneg_left (hu0_le _) hsb.le, mul_le_mul_of_nonneg_left (hv0_le _) hsb.le⟩
      (sb a * hE (scaledSeg hr1.le (coord x)))
      ⟨mul_le_mul_of_nonneg_left (hu0_le _) hsb.le, mul_le_mul_of_nonneg_left (hv0_le _) hsb.le⟩
    refine h1.trans_eq ?_
    change Kf * (sb a * (dilateE hE hr1.le (coord x)) - sb a * hE (coord x)) ^ 2 =
      Kf * sb a ^ 2 * (dilateE hE hr1.le (coord x) - hE (coord x)) ^ 2
    ring
  have hΔ_int : Integrable (fun y => ((dilateE hE hr1.le - hE) (coord y)) ^ 2)
      (Spectral079.coreMeasure a.N 1) := by
    have : IsFiniteMeasure (Spectral079.coreMeasure a.N 1) := ⟨by
      simpa only [Spectral079.coreMeasure, Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := 1))⟩
    exact (integrable_const (‖dilateE hE hr1.le - hE‖ ^ 2)).mono'
      ((((dilateE hE hr1.le - hE).continuous.comp coord_cont).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ (dilateE hE hr1.le - hE).norm_coe_le_norm _) 2)
  have hI1_int : IntegrableOn (fun x =>
      fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x))
      (ball (0 : Space a.N) 1) volume := by
    refine (hΔ_int.const_mul (Kf * sb a ^ 2)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun x => fpot a (ρr r x)) (volume.restrict (ball 0 1)) := by
        have hc : Continuous (fun x : Space a.N => fpot a (sb a * hE (coord (r⁻¹ • x)))) := by
          have hpos : ∀ x : Space a.N, 0 < sb a * hE (coord (r⁻¹ • x)) := fun x =>
            mul_pos hsb (hhE_pos _)
          have hcont : Continuous (fun x : Space a.N => sb a * hE (coord (r⁻¹ • x))) :=
            continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))
          unfold fpot
          exact ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const 2).add
            ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const a.q)
        exact hc.aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          dsimp only [ρr]; rw [indicator_of_mem (ball_subset_ball hr1.le hx)])
      have hm2 : AEStronglyMeasurable (fun x => fpot a (ρ1 x)) (volume.restrict (ball 0 1)) := by
        have hc : Continuous (fun x : Space a.N => fpot a (sb a * hE (coord x))) := by
          have hpos : ∀ x : Space a.N, 0 < sb a * hE (coord x) := fun x => mul_pos hsb (hhE_pos _)
          have hcont : Continuous (fun x : Space a.N => sb a * hE (coord x)) :=
            continuous_const.mul (hE.continuous.comp coord_cont)
          unfold fpot
          exact ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const 2).add
            ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const a.q)
        exact hc.aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          dsimp only [ρ1]; rw [indicator_of_mem hx])
      have hm3 : AEStronglyMeasurable (fun x => (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x))
          (volume.restrict (ball 0 1)) := by
        have hVmeas : AEStronglyMeasurable V1 (volume.restrict (ball 0 1)) :=
          (continuousOn_const.mul (Vcont ha hE)).aestronglyMeasurable measurableSet_closedBall
            |>.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
        have hρr_m : AEStronglyMeasurable (ρr r) (volume.restrict (ball 0 1)) :=
          ((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
            measurableSet_ball).aestronglyMeasurable
        have hρ1_m : AEStronglyMeasurable ρ1 (volume.restrict (ball 0 1)) :=
          ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
            measurableSet_ball).aestronglyMeasurable
        exact (aestronglyMeasurable_const.mul hVmeas).mul (hρr_m.sub hρ1_m)
      exact (hm1.sub hm2).sub hm3
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hpt x hx
  calc |∫ x in ball (0 : Space a.N) 1,
          (fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x)) ∂volume|
      = ‖∫ x in ball (0 : Space a.N) 1,
          (fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x)) ∂volume‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in ball (0 : Space a.N) 1,
          ‖fpot a (ρr r x) - fpot a (ρ1 x) - (R ^ a.alpha / a.p) * V1 x * (ρr r x - ρ1 x)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in ball (0 : Space a.N) 1,
          (Kf * sb a ^ 2) * ((dilateE hE hr1.le - hE) (coord x)) ^ 2 ∂volume := by
        refine integral_mono_ae hI1_int.norm (hΔ_int.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hpt x hx
    _ = (Kf * sb a ^ 2) * ∫ y, ((dilateE hE hr1.le - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 :=
        integral_const_mul _ _

theorem pohozaev_I2_tendsto (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) (z : Z)
    (hhE1 : ((1 / sb a) • expo a.p z.2) ⟨1, zero_le_one, le_rfl⟩ = 1)
    (hVe : (Real.exp z.1) ^ a.alpha * (sb a * V a ((1 / sb a) • expo a.p z.2) e) = bval a) :
    let R := Real.exp z.1
    let hE : E := (1 / sb a) • expo a.p z.2
    let ρr : ℝ → Space a.N → ℝ := fun r => (ball (0 : Space a.N) r).indicator (fun y => sb a * hE (coord (r⁻¹ • y)))
    let V1 : Space a.N → ℝ := fun x => sb a * V a hE x
    Tendsto (fun r : ℝ => (∫ x in ball (0 : Space a.N) r \ ball (0 : Space a.N) 1,
      (fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x) ∂volume) / (r - 1))
      (𝓝[>] 1) (𝓝 0) := by
  intro R hE ρr V1
  have hsb := sb_pos ha hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V1ball := volume.real (ball (0 : Space a.N) 1)
  let Mvol := ((a.N : ℝ) * V1ball + 1)
  have hMvol : 0 < Mvol := by
    have : 0 ≤ V1ball := ENNReal.toReal_nonneg
    have : (0 : ℝ) ≤ (a.N : ℝ) := Nat.cast_nonneg _
    positivity
  let η := ε / (2 * Mvol)
  have hη : 0 < η := div_pos hε (by positivity)
  let ψ : Segment × ℝ → ℝ := fun p =>
    fpot a (sb a * hE p.1) - (R ^ a.alpha / a.p) * V1 (p.2 • e) * (sb a * hE p.1)
  have hψ_val : ψ (⟨1, zero_le_one, le_rfl⟩, 1) = 0 := by
    dsimp only [ψ, V1]
    rw [hhE1, one_smul, mul_one]
    have h1 : fpot a (sb a) - (R ^ a.alpha / a.p) * (sb a * V a hE e) * sb a =
        fpot a (sb a) - (1 / a.p) * (R ^ a.alpha * (sb a * V a hE e)) * sb a := by ring
    rw [h1, hVe]
    exact maxwell_zero ha hp
  have hψ_cont : ContinuousWithinAt ψ (univ ×ˢ Icc (1 : ℝ) 2) (⟨1, zero_le_one, le_rfl⟩, 1) := by
    have hpos : ∀ s : Segment, 0 < sb a * hE s := fun s => by
      change 0 < sb a * ((1 / sb a) * expo a.p z.2 s); rw [expo_apply]; positivity
    have hρ_c : Continuous (fun p : Segment × ℝ => sb a * hE p.1) :=
      continuous_const.mul (hE.continuous.comp continuous_fst)
    have hf_c : Continuous (fun p : Segment × ℝ => fpot a (sb a * hE p.1)) := by
      unfold fpot
      exact ((hρ_c.rpow_const fun p => Or.inl (hpos p.1).ne').div_const 2).add
        ((hρ_c.rpow_const fun p => Or.inl (hpos p.1).ne').div_const a.q)
    have hV_c : ContinuousWithinAt (fun p : Segment × ℝ => V1 (p.2 • e))
        (univ ×ˢ Icc (1 : ℝ) 2) (⟨1, zero_le_one, le_rfl⟩, 1) := by
      have hmap : MapsTo (fun p : Segment × ℝ => p.2 • e) (univ ×ˢ Icc (1 : ℝ) 2) (closedBall (0 : Space a.N) 2) := by
        intro p hp
        rw [mem_closedBall_zero_iff, norm_smul, he, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans hp.2.1)]
        exact hp.2.2
      have hV2 : ContinuousOn V1 (closedBall (0 : Space a.N) 2) :=
        continuousOn_const.mul (Vcont_ball2 ha hE)
      have hlin : Continuous (fun p : Segment × ℝ => p.2 • e) :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e).continuous.comp continuous_snd
      let p0 : Segment × ℝ := (⟨1, zero_le_one, le_rfl⟩, 1)
      have hp0 : p0 ∈ univ ×ˢ Icc (1 : ℝ) 2 := ⟨mem_univ _, left_mem_Icc.mpr one_le_two⟩
      exact (hV2 (p0.2 • e) (hmap hp0)).comp
        (f := fun p : Segment × ℝ => p.2 • e) hlin.continuousWithinAt hmap
    exact hf_c.continuousAt.continuousWithinAt.sub
      ((continuousWithinAt_const.mul hV_c).mul hρ_c.continuousAt.continuousWithinAt)
  obtain ⟨δ, hδ, hψ_small⟩ := Metric.continuousWithinAt_iff.mp hψ_cont η hη
  have hvol_slope : Tendsto (fun r : ℝ => ((r ^ a.N - 1) * V1ball) / (r - 1)) (𝓝[>] 1)
      (𝓝 ((a.N : ℝ) * V1ball)) := by
    have hd : HasDerivAt (fun r : ℝ => r ^ a.N) ((a.N : ℝ) * (1 : ℝ) ^ (a.N - 1)) 1 :=
      hasDerivAt_pow a.N 1
    have hsub : Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
    have h' : Tendsto (fun r : ℝ => (r ^ a.N - 1) / (r - 1)) (𝓝[>] 1) (𝓝 (a.N : ℝ)) := by
      have h1 : Tendsto (fun r : ℝ => (r ^ a.N - 1) / (r - 1)) (𝓝[>] 1)
          (𝓝 ((a.N : ℝ) * (1 : ℝ) ^ (a.N - 1))) :=
        h.congr fun r => by simp [slope_def_field, one_pow]
      simpa only [one_pow, mul_one] using h1
    refine (h'.mul_const V1ball).congr fun r => ?_
    ring
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, r < min 2 (1 + δ) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (lt_min one_lt_two (by linarith)))
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 1, ((r ^ a.N - 1) * V1ball) / (r - 1) < Mvol :=
    hvol_slope.eventually (Iio_mem_nhds (by dsimp [Mvol]; linarith))
  filter_upwards [h1, h2, h3] with r hr1 hr2 hvol_r
  have hr2' : r < 2 := hr2.trans_le (min_le_left _ _)
  have hrδ : r - 1 < δ := by linarith [hr2.trans_le (min_le_right _ _)]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hr1)]
  let S_r := ball (0 : Space a.N) r \ ball (0 : Space a.N) 1
  have hSm : MeasurableSet S_r := measurableSet_ball.diff measurableSet_ball
  have hpt2 : ∀ x ∈ S_r, ‖fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x‖ ≤ η := by
    intro x hx
    have hx_in : x ∈ ball (0 : Space a.N) r := hx.1
    have hx_out : 1 ≤ ‖x‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hx.2)
    have hx_lt : ‖x‖ < r := mem_ball_zero_iff.mp hx.1
    have hV_rad : V1 x = V1 (‖x‖ • e) := by
      dsimp only [V1]
      congr 1
      apply V_round ha hE
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    have hρ_eq : ρr r x = sb a * hE (coord (r⁻¹ • x)) := by
      dsimp only [ρr]; rw [indicator_of_mem hx_in]
    rw [hρ_eq, hV_rad, Real.norm_eq_abs]
    have hmem : (coord (r⁻¹ • x), ‖x‖) ∈ univ ×ˢ Icc (1 : ℝ) 2 :=
      ⟨mem_univ _, hx_out, hx_lt.le.trans hr2'.le⟩
    have hdist : dist (coord (r⁻¹ • x), ‖x‖) (⟨1, zero_le_one, le_rfl⟩, 1) < δ := by
      rw [Prod.dist_eq]
      apply max_lt
      · change |min ‖r⁻¹ • x‖ 1 - 1| < δ
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hnorm : ‖r⁻¹ • x‖ = ‖x‖ / r := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le, inv_mul_eq_div]
        rw [hnorm, min_eq_left ((div_le_one hr0).mpr hx_lt.le)]
        rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hr0).mpr hx_lt.le))]
        have h1' : 1 - ‖x‖ / r ≤ 1 - 1 / r := by
          have := div_le_div_of_nonneg_right hx_out hr0.le
          linarith
        have h2' : 1 - 1 / r = (r - 1) / r := by field_simp
        have h3' : (r - 1) / r ≤ r - 1 := by
          rw [div_le_iff₀ hr0]; nlinarith
        linarith
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_out)]
        linarith
    have hsmall := hψ_small hmem hdist
    rw [hψ_val, Real.dist_eq, sub_zero] at hsmall
    exact hsmall.le
  have hI2_int : IntegrableOn (fun x => fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x) S_r volume := by
    have : IsFiniteMeasure (volume.restrict S_r) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (sdiff_subset.trans (ball_subset_ball hr2'.le))).trans_lt measure_ball_lt_top⟩
    refine (integrable_const η).mono' ?_ ?_
    · have hc1 : Continuous (fun x : Space a.N => fpot a (sb a * hE (coord (r⁻¹ • x)))) := by
        have hpos : ∀ x : Space a.N, 0 < sb a * hE (coord (r⁻¹ • x)) := fun x => by
          change 0 < sb a * ((1 / sb a) * expo a.p z.2 (coord (r⁻¹ • x))); rw [expo_apply]; positivity
        have hcont : Continuous (fun x : Space a.N => sb a * hE (coord (r⁻¹ • x))) :=
          continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))
        unfold fpot
        exact ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const 2).add
          ((hcont.rpow_const fun x => Or.inl (hpos x).ne').div_const a.q)
      have hm1 : AEStronglyMeasurable (fun x => fpot a (ρr r x)) (volume.restrict S_r) :=
        hc1.aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem hSm] with x hx
          dsimp only [ρr]; rw [indicator_of_mem hx.1])
      have hVmeas : AEStronglyMeasurable V1 (volume.restrict S_r) :=
        (continuousOn_const.mul (Vcont_ball2 ha hE)).aestronglyMeasurable measurableSet_closedBall
          |>.mono_measure (Measure.restrict_mono (sdiff_subset.trans ((ball_subset_ball hr2'.le).trans ball_subset_closedBall)) le_rfl)
      have hρr_m : AEStronglyMeasurable (ρr r) (volume.restrict S_r) :=
        ((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
          measurableSet_ball).aestronglyMeasurable
      exact hm1.sub ((aestronglyMeasurable_const.mul hVmeas).mul hρr_m)
    · filter_upwards [ae_restrict_mem hSm] with x hx
      exact hpt2 x hx
  have hI2_le : |∫ x in S_r, (fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x) ∂volume| ≤ η * volume.real S_r := by
    have : IsFiniteMeasure (volume.restrict S_r) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (sdiff_subset.trans (ball_subset_ball hr2'.le))).trans_lt measure_ball_lt_top⟩
    calc _ = ‖∫ x in S_r, (fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x) ∂volume‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in S_r, ‖fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S_r, η ∂volume := integral_mono_ae hI2_int.norm (integrable_const η)
          (by filter_upwards [ae_restrict_mem hSm] with x hx; exact hpt2 x hx)
      _ = η * volume.real S_r := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [annulus_volume_real ha.1 hr1.le] at hI2_le
  calc |∫ x in S_r, (fpot a (ρr r x) - (R ^ a.alpha / a.p) * V1 x * ρr r x) ∂volume| / (r - 1)
      ≤ (η * ((r ^ a.N - 1) * V1ball)) / (r - 1) := div_le_div_of_nonneg_right hI2_le (sub_nonneg.mpr hr1.le)
    _ = η * (((r ^ a.N - 1) * V1ball) / (r - 1)) := by ring
    _ < η * Mvol := mul_lt_mul_of_pos_left hvol_r hη
    _ = ε / 2 := by dsimp [η]; field_simp
    _ < ε := half_lt_self hε

theorem pohozaev_I3_tendsto (ha : a.IsAdmissible) (hp : 2 < a.p) (z : Z)
    (hdil : Tendsto (fun r : ℝ =>
      if hr : 1 ≤ r then
        (∫ y, ((dilateE ((1 / sb a) • expo a.p z.2) hr - (1 / sb a) • expo a.p z.2) (coord y)) ^ 2
          ∂Spectral079.coreMeasure a.N 1) / (r - 1)
      else 0) (𝓝[>] 1) (𝓝 0)) :
    let hE : E := (1 / sb a) • expo a.p z.2
    let ρ1 : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator (fun y => sb a * hE (coord y))
    let ρr : ℝ → Space a.N → ℝ := fun r => (ball (0 : Space a.N) r).indicator (fun y => sb a * hE (coord (r⁻¹ • y)))
    Tendsto (fun r : ℝ => (∫ x in ball (0 : Space a.N) r,
      (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * (ρr r y - ρ1 y) ∂volume) *
        (ρr r x - ρ1 x) ∂volume) / (r - 1))
      (𝓝[>] 1) (𝓝 0) := by
  intro hE ρ1 ρr
  have hsb := sb_pos ha hp
  let I3 : ℝ → ℝ := fun r => ∫ x in ball (0 : Space a.N) r,
    (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * (ρr r y - ρ1 y) ∂volume) *
      (ρr r x - ρ1 x) ∂volume
  change Tendsto (fun r : ℝ => I3 r / (r - 1)) (𝓝[>] 1) (𝓝 0)
  obtain ⟨t, ht1, ht2, htN⟩ := exists_riesz_exp ha
  obtain ⟨K1, hK1, hriesz⟩ := l2_riesz_bound ha
  let Ct := ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume
  have hCt0 : 0 ≤ Ct := integral_nonneg fun u => Real.rpow_nonneg
    (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N u) _
  let Mρ := sb a * ‖hE‖
  have hMρ : 0 ≤ Mρ := by positivity
  let V1ball := volume.real (ball (0 : Space a.N) 1)
  have hV1ball : 0 ≤ V1ball := ENNReal.toReal_nonneg
  let rhs3 : ℝ → ℝ := fun r =>
    ((K1 ^ 2 / 2 + 3 / 2) * sb a ^ 2) *
      (if hr : 1 ≤ r then (∫ y, ((dilateE hE hr - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) / (r - 1) else 0) +
    (Mρ ^ 2 * Ct ^ (2 / t)) * (((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t) / (r - 1)) +
    (Mρ ^ 2 * Ct ^ (1 / t)) * (((r ^ a.N - 1) * V1ball) ^ (2 - 1 / t) / (r - 1))
  have hrhs3_tend : Tendsto rhs3 (𝓝[>] 1) (𝓝 0) := by
    have ht_dil : Tendsto (fun r : ℝ => ((K1 ^ 2 / 2 + 3 / 2) * sb a ^ 2) *
        (if hr : 1 ≤ r then (∫ y, ((dilateE hE hr - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) / (r - 1) else 0))
        (𝓝[>] 1) (𝓝 0) := by simpa only [mul_zero] using hdil.const_mul _
    have ht_ann2 : Tendsto (fun r : ℝ =>
        (Mρ ^ 2 * Ct ^ (2 / t)) * (((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t) / (r - 1))) (𝓝[>] 1) (𝓝 0) := by
      have h := dilation_rhs_tendsto (α := a.alpha) (N := a.N) ht1 0 (Mρ ^ 2 * Ct ^ (2 / t)) V1ball hV1ball
      refine h.congr fun r => ?_; ring
    have ht_ann1 : Tendsto (fun r : ℝ =>
        (Mρ ^ 2 * Ct ^ (1 / t)) * (((r ^ a.N - 1) * V1ball) ^ (2 - 1 / t) / (r - 1))) (𝓝[>] 1) (𝓝 0) := by
      have hexp : 0 < 1 - 1 / t := by
        have ht0 : 0 < t := zero_lt_one.trans ht1
        rw [sub_pos, div_lt_one ht0]; exact ht1
      have hpow_slope : Tendsto (fun r : ℝ => (r ^ a.N - 1) / (r - 1)) (𝓝[>] 1) (𝓝 (a.N : ℝ)) := by
        have hd : HasDerivAt (fun r : ℝ => r ^ a.N) ((a.N : ℝ) * (1 : ℝ) ^ (a.N - 1)) 1 :=
          hasDerivAt_pow a.N 1
        have hsub : Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
        have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
        have h' : Tendsto (fun r : ℝ => (r ^ a.N - 1) / (r - 1)) (𝓝[>] 1)
            (𝓝 ((a.N : ℝ) * (1 : ℝ) ^ (a.N - 1))) :=
          h.congr fun r => by simp [slope_def_field, one_pow]
        simpa only [one_pow, mul_one] using h'
      have hpow_zero : Tendsto (fun r : ℝ => ((r ^ a.N - 1) * V1ball) ^ (1 - 1 / t)) (𝓝[>] 1) (𝓝 0) := by
        have hbase : Tendsto (fun r : ℝ => (r ^ a.N - 1) * V1ball) (𝓝[>] 1) (𝓝 0) := by
          have hc : ContinuousAt (fun r : ℝ => (r ^ a.N - 1) * V1ball) 1 :=
            (((continuousAt_id.pow a.N).sub continuousAt_const).mul continuousAt_const)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        rw [← Real.zero_rpow hexp.ne']
        exact hbase.rpow_const (Or.inr hexp.le)
      have hprod := ((hpow_slope.mul_const V1ball).mul hpow_zero).const_mul (Mρ ^ 2 * Ct ^ (1 / t))
      simp only [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      have hnonneg : 0 ≤ (r ^ a.N - 1) * V1ball :=
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.le)) hV1ball
      have hsplit : ((r ^ a.N - 1) * V1ball) ^ (2 - 1 / t) =
          ((r ^ a.N - 1) * V1ball) * ((r ^ a.N - 1) * V1ball) ^ (1 - 1 / t) := by
        conv_rhs => lhs; rw [← Real.rpow_one ((r ^ a.N - 1) * V1ball)]
        rw [← Real.rpow_add_of_nonneg hnonneg zero_le_one hexp.le]
        congr 1; ring
      rw [hsplit]; ring
    simpa only [add_zero] using (ht_dil.add ht_ann2).add ht_ann1
  refine squeeze_zero_norm' ?_ hrhs3_tend
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, r < 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_lt_two)
  filter_upwards [h1, h2] with r hr1 hr2
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr hr1), rhs3, hr1.le, ↓reduceDIte]
  have hsub : ball (0 : Space a.N) 1 ⊆ ball (0 : Space a.N) r := ball_subset_ball hr1.le
  let S_r := ball (0 : Space a.N) r \ ball (0 : Space a.N) 1
  have hSm : MeasurableSet S_r := measurableSet_ball.diff measurableSet_ball
  have hS2 : S_r ⊆ ball (0 : Space a.N) 2 := sdiff_subset.trans (ball_subset_ball hr2.le)
  have hunion : ball (0 : Space a.N) r = ball (0 : Space a.N) 1 ∪ S_r := (union_sdiff_cancel hsub).symm
  have hdisj : Disjoint (ball (0 : Space a.N) 1) S_r := disjoint_sdiff_self_right
  let Δ := dilateE hE hr1.le - hE
  let δ : Space a.N → ℝ := fun x => ρr r x - ρ1 x
  let δ_in : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator δ
  let δ_ann : Space a.N → ℝ := S_r.indicator δ
  have hδ_eq : ∀ x ∈ ball (0 : Space a.N) r, δ x = δ_in x + δ_ann x := fun x hx => by
    dsimp only [δ_in, δ_ann]
    by_cases hx1 : x ∈ ball (0 : Space a.N) 1
    · have hnot : x ∉ S_r := fun h => h.2 hx1
      rw [indicator_of_mem hx1, indicator_of_notMem hnot, add_zero]
    · have hmem : x ∈ S_r := ⟨hx, hx1⟩
      rw [indicator_of_notMem hx1, indicator_of_mem hmem, zero_add]
  have hδ_in_eq : ∀ x ∈ ball (0 : Space a.N) 1, δ x = sb a * Δ (coord x) := fun x hx => by
    dsimp only [δ, ρr, ρ1]
    rw [indicator_of_mem (hsub hx), indicator_of_mem hx, coord_inv_smul hr1.le hx]
    change sb a * dilateE hE hr1.le (coord x) - sb a * hE (coord x) =
      sb a * (dilateE hE hr1.le (coord x) - hE (coord x))
    ring
  have hδ_ann_bd : ∀ x ∈ S_r, |δ x| ≤ Mρ := fun x hx => by
    dsimp only [δ, ρr, ρ1, Mρ]
    rw [indicator_of_mem hx.1, indicator_of_notMem hx.2, sub_zero, abs_mul, abs_of_pos hsb]
    exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) hsb.le
  let J11 := ∫ x in ball (0 : Space a.N) 1, (sb a * V a Δ x) * (sb a * Δ (coord x)) ∂volume
  let J12 := ∫ x in ball (0 : Space a.N) 1,
    (∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * (sb a * Δ (coord x)) ∂volume
  let J22 := ∫ x in S_r,
    (∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x ∂volume
  have hI3_eq : I3 r = J11 + 2 * J12 + J22 := by
    have hM2 : 0 ≤ 2 * Mρ := by positivity
    have hρ1_m : AEStronglyMeasurable ρ1 (volume.restrict (ball 0 r)) :=
      ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator measurableSet_ball).aestronglyMeasurable
    have hρr_m : AEStronglyMeasurable (ρr r) (volume.restrict (ball 0 r)) :=
      ((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
        measurableSet_ball).aestronglyMeasurable
    have hδ_m : AEStronglyMeasurable δ (volume.restrict (ball 0 r)) := hρr_m.sub hρ1_m
    have hδ_in_m : AEStronglyMeasurable δ_in (volume.restrict (ball 0 r)) := hδ_m.indicator measurableSet_ball
    have hδ_ann_m : AEStronglyMeasurable δ_ann (volume.restrict (ball 0 r)) := hδ_m.indicator hSm
    have hδ_b : ∀ x ∈ ball (0 : Space a.N) r, |δ x| ≤ 2 * Mρ := fun x hx => by
      dsimp only [δ, ρr, ρ1, Mρ]
      have h1 : |((ball (0 : Space a.N) r).indicator (fun y => sb a * hE (coord (r⁻¹ • y))) x)| ≤ sb a * ‖hE‖ := by
        rw [indicator_of_mem hx, abs_mul, abs_of_pos hsb]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) hsb.le
      have h2 : |((ball (0 : Space a.N) 1).indicator (fun y => sb a * hE (coord y)) x)| ≤ sb a * ‖hE‖ := by
        by_cases hx1 : x ∈ ball (0 : Space a.N) 1
        · rw [indicator_of_mem hx1, abs_mul, abs_of_pos hsb]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) hsb.le
        · rw [indicator_of_notMem hx1, abs_zero]; positivity
      exact (abs_sub _ _).trans (by linarith)
    have hδ_in_b : ∀ x ∈ ball (0 : Space a.N) r, |δ_in x| ≤ 2 * Mρ := fun x hx => by
      dsimp only [δ_in]
      by_cases hx1 : x ∈ ball (0 : Space a.N) 1
      · rw [indicator_of_mem hx1]; exact hδ_b x hx
      · rw [indicator_of_notMem hx1, abs_zero]; positivity
    have hδ_ann_b : ∀ x ∈ ball (0 : Space a.N) r, |δ_ann x| ≤ 2 * Mρ := fun x hx => by
      dsimp only [δ_ann]
      by_cases hxs : x ∈ S_r
      · rw [indicator_of_mem hxs]; exact hδ_b x hx
      · rw [indicator_of_notMem hxs, abs_zero]; positivity
    have hsym_δ := bilinear_riesz_symm ha (zero_lt_one.trans hr1) hδ_ann_m hδ_in_m hM2 hδ_ann_b hδ_in_b
    have hK_in (x : Space a.N) :
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) =
          sb a * V a Δ x := by
      rw [hunion, setIntegral_union hdisj hSm]
      · have hz : (∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
            dsimp only [δ_in]; rw [indicator_of_notMem hy.2, mul_zero]
        rw [hz, add_zero]
        unfold V Spectral079.coreMeasure
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        dsimp only [δ_in]
        rw [indicator_of_mem hy, hδ_in_eq y hy]
        ring
      · have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) 1 ⊆ ball 0 1)
        refine (hrow.mul_const (2 * Mρ)).mono'
          (hrow.aestronglyMeasurable.mul (hδ_in_m.mono_measure (Measure.restrict_mono hsub le_rfl)))
          (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
              rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hδ_in_b y (hsub hy)) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      · exact integrableOn_zero.congr_fun (fun y hy => by dsimp only [δ_in]; rw [indicator_of_notMem hy.2, mul_zero]) hSm
    have hK_ann (x : Space a.N) :
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) =
          ∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume := by
      rw [hunion, setIntegral_union hdisj hSm]
      · have hz : (∫ y in ball (0 : Space a.N) 1, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
            have hnot : y ∉ S_r := fun h => h.2 hy
            dsimp only [δ_ann]; rw [indicator_of_notMem hnot, mul_zero]
        rw [hz, zero_add]
        apply setIntegral_congr_fun hSm
        intro y hy; dsimp only [δ_ann]; rw [indicator_of_mem hy]
      · exact integrableOn_zero.congr_fun (fun y hy => by
          have hnot : y ∉ S_r := fun h => h.2 hy
          dsimp only [δ_ann]; rw [indicator_of_notMem hnot, mul_zero]) measurableSet_ball
      · have hrow := riesz_shift_integrableOn ha x hS2
        refine (hrow.mul_const (2 * Mρ)).mono'
          (hrow.aestronglyMeasurable.mul (hδ_ann_m.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)))
          (by filter_upwards [ae_restrict_mem hSm] with y hy
              rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hδ_ann_b y hy.1) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
    have hint_term (f g : Space a.N → ℝ)
        (hf_m : AEStronglyMeasurable f (volume.restrict (ball 0 r)))
        (hg_m : AEStronglyMeasurable g (volume.restrict (ball 0 r)))
        (hf_b : ∀ x ∈ ball (0 : Space a.N) r, |f x| ≤ 2 * Mρ)
        (hg_b : ∀ x ∈ ball (0 : Space a.N) r, |g x| ≤ 2 * Mρ) :
        IntegrableOn (fun x => (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * g y ∂volume) * f x)
          (ball (0 : Space a.N) r) volume := by
      let μr := volume.restrict (ball (0 : Space a.N) r)
      have : IsFiniteMeasure μr := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      let K2r := ∫ u in ball (0 : Space a.N) (2 * r), rieszKernel a.N a.alpha u ∂volume
      have hm1 : AEStronglyMeasurable (fun z : Space a.N × Space a.N =>
          rieszKernel a.N a.alpha (z.1 - z.2) * g z.2) (μr.prod μr) :=
        ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hg_m.comp_snd
      refine (integrable_const ((2 * Mρ) * (2 * Mρ) * K2r)).mono' (hm1.integral_prod_right'.mul hf_m) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
      have hint_g : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * g y) (ball 0 r) volume :=
        (hrow.mul_const (2 * Mρ)).mono' (hrow.aestronglyMeasurable.mul hg_m) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      have h1 : ‖∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * g y ∂volume‖ ≤ (2 * Mρ) * K2r := by
        calc _ ≤ ∫ y in ball (0 : Space a.N) r, ‖rieszKernel a.N a.alpha (x - y) * g y‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y in ball (0 : Space a.N) r, (2 * Mρ) * rieszKernel a.N a.alpha (x - y) ∂volume := by
              refine integral_mono_ae hint_g.norm (hrow.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
              rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _),
                Real.norm_eq_abs, mul_comm (2 * Mρ)]
              exact mul_le_mul_of_nonneg_left (hg_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
          _ = (2 * Mρ) * ∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) ∂volume :=
              integral_const_mul _ _
          _ ≤ (2 * Mρ) * K2r := mul_le_mul_of_nonneg_left (riesz_shift_integral_le ha hx) hM2
      have hK2r0 : 0 ≤ K2r := integral_nonneg fun _ => rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _
      calc _ ≤ ((2 * Mρ) * K2r) * (2 * Mρ) := mul_le_mul h1 (hf_b x hx) (abs_nonneg _) (mul_nonneg hM2 hK2r0)
        _ = (2 * Mρ) * (2 * Mρ) * K2r := by ring
    have hT1 := hint_term δ_in δ_in hδ_in_m hδ_in_m hδ_in_b hδ_in_b
    have hT2 := hint_term δ_in δ_ann hδ_in_m hδ_ann_m hδ_in_b hδ_ann_b
    have hT3 := hint_term δ_ann δ_in hδ_ann_m hδ_in_m hδ_ann_b hδ_in_b
    have hT4 := hint_term δ_ann δ_ann hδ_ann_m hδ_ann_m hδ_ann_b hδ_ann_b
    have hsplit_inner (x : Space a.N) :
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) =
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) +
        (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) := by
      have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
      have hi1 : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * δ_in y) (ball 0 r) volume :=
        (hrow.mul_const (2 * Mρ)).mono' (hrow.aestronglyMeasurable.mul hδ_in_m) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hδ_in_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      have hi2 : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * δ_ann y) (ball 0 r) volume :=
        (hrow.mul_const (2 * Mρ)).mono' (hrow.aestronglyMeasurable.mul hδ_ann_m) (by
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hδ_ann_b y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      rw [← integral_add hi1 hi2]
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy; dsimp only; rw [hδ_eq y hy]; ring
    have hexp : I3 r =
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) * δ_in x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_in x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) * δ_ann x ∂volume) +
        (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_ann x ∂volume) := by
      have ha1 := integral_add ((hT1.add hT2).add hT3) hT4
      have ha2 := integral_add (hT1.add hT2) hT3
      have ha3 := integral_add hT1 hT2
      simp only [Pi.add_apply] at ha1 ha2 ha3
      rw [← ha3, ← ha2, ← ha1]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x = _
      rw [hsplit_inner x, hδ_eq x hx]; ring
    rw [hexp, hsym_δ]
    have hJ11 : (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) * δ_in x ∂volume) = J11 := by
      have hsu := setIntegral_union hdisj hSm (hT1.mono_set hsub) (hT1.mono_set sdiff_subset)
      rw [← hunion] at hsu
      rw [hsu]
      have hz : (∫ x in S_r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_in y ∂volume) * δ_in x ∂volume) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by dsimp only [δ_in]; rw [indicator_of_notMem hx.2, mul_zero]
      rw [hz, add_zero]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [hK_in x]
      dsimp only [δ_in]; rw [indicator_of_mem hx, hδ_in_eq x hx]
    have hJ12 : (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_in x ∂volume) = J12 := by
      have hsu := setIntegral_union hdisj hSm (hT2.mono_set hsub) (hT2.mono_set sdiff_subset)
      rw [← hunion] at hsu
      rw [hsu]
      have hz : (∫ x in S_r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_in x ∂volume) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by dsimp only [δ_in]; rw [indicator_of_notMem hx.2, mul_zero]
      rw [hz, add_zero]
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only
      rw [hK_ann x]
      dsimp only [δ_in]; rw [indicator_of_mem hx, hδ_in_eq x hx]
    have hJ22 : (∫ x in ball (0 : Space a.N) r, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_ann x ∂volume) = J22 := by
      have hsu := setIntegral_union hdisj hSm (hT4.mono_set hsub) (hT4.mono_set sdiff_subset)
      rw [← hunion] at hsu
      rw [hsu]
      have hz : (∫ x in ball (0 : Space a.N) 1, (∫ y in ball (0 : Space a.N) r, rieszKernel a.N a.alpha (x - y) * δ_ann y ∂volume) * δ_ann x ∂volume) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
          have hnot : x ∉ S_r := fun h => h.2 hx
          dsimp only [δ_ann]; rw [indicator_of_notMem hnot, mul_zero]
      rw [hz, zero_add]
      apply setIntegral_congr_fun hSm
      intro x hx
      dsimp only
      rw [hK_ann x]
      dsimp only [δ_ann]; rw [indicator_of_mem hx]
    rw [hJ11, hJ12, hJ22]; ring
  have hΔ_int : Integrable (fun y => (Δ (coord y)) ^ 2) (Spectral079.coreMeasure a.N 1) := by
    have : IsFiniteMeasure (Spectral079.coreMeasure a.N 1) := ⟨by
      simpa only [Spectral079.coreMeasure, Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := 1))⟩
    exact (integrable_const (‖Δ‖ ^ 2)).mono' (((Δ.continuous.comp coord_cont).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ Δ.norm_coe_le_norm _) 2)
  have hVΔ_int : Integrable (fun y => (V a Δ y) ^ 2) (Spectral079.coreMeasure a.N 1) :=
    ((Vcont ha Δ).pow 2).integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hJ11_bd : |J11| ≤ ((K1 ^ 2 / 2 + 1 / 2) * sb a ^ 2) * ∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
    have hint11 : Integrable (fun x => (sb a * V a Δ x) * (sb a * Δ (coord x))) (Spectral079.coreMeasure a.N 1) :=
      (((Vcont ha Δ).const_mul (sb a)).mul (continuous_const.mul (Δ.continuous.comp coord_cont)).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
    have hdom : Integrable (fun x => (sb a ^ 2 / 2) * (V a Δ x) ^ 2 + (sb a ^ 2 / 2) * (Δ (coord x)) ^ 2)
        (Spectral079.coreMeasure a.N 1) :=
      (hVΔ_int.const_mul _).add (hΔ_int.const_mul _)
    have hle : |J11| ≤ ∫ x, ((sb a ^ 2 / 2) * (V a Δ x) ^ 2 + (sb a ^ 2 / 2) * (Δ (coord x)) ^ 2)
        ∂Spectral079.coreMeasure a.N 1 := by
      calc |J11| = ‖J11‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖(sb a * V a Δ x) * (sb a * Δ (coord x))‖ ∂Spectral079.coreMeasure a.N 1 :=
            norm_integral_le_integral_norm _
        _ ≤ _ := integral_mono hint11.norm hdom fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hsb]
            have h1 : |V a Δ x| * |Δ (coord x)| ≤ ((V a Δ x) ^ 2 + (Δ (coord x)) ^ 2) / 2 := by
              nlinarith only [sq_nonneg (|V a Δ x| - |Δ (coord x)|), sq_abs (V a Δ x), sq_abs (Δ (coord x))]
            have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (sb a))
            linarith only [h2, show sb a * |V a Δ x| * (sb a * |Δ (coord x)|) = sb a ^ 2 * (|V a Δ x| * |Δ (coord x)|) by ring,
              show sb a ^ 2 * (((V a Δ x) ^ 2 + (Δ (coord x)) ^ 2) / 2) =
                sb a ^ 2 / 2 * (V a Δ x) ^ 2 + sb a ^ 2 / 2 * (Δ (coord x)) ^ 2 by ring]
    rw [integral_add (hVΔ_int.const_mul _) (hΔ_int.const_mul _), integral_const_mul, integral_const_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left (hriesz Δ) (show 0 ≤ sb a ^ 2 / 2 by positivity)
    linarith only [hle, h1, show (K1 ^ 2 / 2 + 1 / 2) * sb a ^ 2 * ∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 =
      sb a ^ 2 / 2 * (K1 ^ 2 * ∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) +
      sb a ^ 2 / 2 * ∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 by ring]
  have hJ12_bd : |2 * J12| ≤ sb a ^ 2 * (∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) +
      Mρ ^ 2 * Ct ^ (2 / t) * ((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t) := by
    have hK_ann_bd (x : Space a.N) :
        ‖∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume‖ ≤
          Mρ * ∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume := by
      have hrow := riesz_shift_integrableOn ha x hS2
      have hδ_m' : AEStronglyMeasurable δ (volume.restrict S_r) :=
        (((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
          measurableSet_ball).sub
          ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
            measurableSet_ball)).aestronglyMeasurable
      have hint_y : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * δ y) S_r volume :=
        (hrow.mul_const Mρ).mono' (hrow.aestronglyMeasurable.mul hδ_m') (by
          filter_upwards [ae_restrict_mem hSm] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hδ_ann_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      calc _ ≤ ∫ y in S_r, ‖rieszKernel a.N a.alpha (x - y) * δ y‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ y in S_r, Mρ * rieszKernel a.N a.alpha (x - y) ∂volume := by
            refine integral_mono_ae hint_y.norm (hrow.const_mul Mρ) ?_
            filter_upwards [ae_restrict_mem hSm] with y hy
            rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _),
              Real.norm_eq_abs, mul_comm Mρ]
            exact mul_le_mul_of_nonneg_left (hδ_ann_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
        _ = Mρ * ∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume := integral_const_mul _ _
    have hint_K2 : IntegrableOn (fun x => (∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume) ^ 2)
        (ball (0 : Space a.N) 1) volume := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : Space a.N) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      let BS := Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t)
      have hmeasK : AEStronglyMeasurable (fun x => (∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume) ^ 2)
          (volume.restrict (ball 0 1)) := by
        have hmP : AEStronglyMeasurable (fun p : Space a.N × Space a.N =>
            rieszKernel a.N a.alpha (p.1 - p.2)) ((volume.restrict (ball 0 1)).prod (volume.restrict S_r)) :=
          ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        exact (hmP.integral_prod_right').pow 2
      refine (integrable_const (BS ^ 2)).mono' hmeasK ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (integral_nonneg fun _ => rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
        (annulus_riesz_linf ha ht1 htN hSm hS2 (ball_subset_ball (by norm_num) hx)) 2
    have hdom12 : IntegrableOn (fun x =>
        sb a ^ 2 * (Δ (coord x)) ^ 2 + Mρ ^ 2 * (∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume) ^ 2)
        (ball (0 : Space a.N) 1) volume :=
      (hΔ_int.const_mul (sb a ^ 2)).add (hint_K2.const_mul (Mρ ^ 2))
    have hint12 : IntegrableOn (fun x =>
        2 * ((∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * (sb a * Δ (coord x))))
        (ball (0 : Space a.N) 1) volume := by
      refine hdom12.mono' ?_ ?_
      · have hmP : AEStronglyMeasurable (fun p : Space a.N × Space a.N =>
            rieszKernel a.N a.alpha (p.1 - p.2) * δ p.2)
            ((volume.restrict (ball 0 1)).prod (volume.restrict S_r)) := by
          have hδ_m' : AEStronglyMeasurable δ (volume.restrict S_r) :=
            (((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
              measurableSet_ball).sub
              ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
                measurableSet_ball)).aestronglyMeasurable
          exact ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
            hδ_m'.comp_snd
        exact aestronglyMeasurable_const.mul (hmP.integral_prod_right'.mul
          (continuous_const.mul (Δ.continuous.comp coord_cont)).aestronglyMeasurable)
      · filter_upwards with x
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_eq_abs (sb a * Δ (coord x)), abs_mul, abs_of_pos hsb]
        have h1 := hK_ann_bd x
        set A := ∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume
        have h2 : 2 * (‖∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume‖ * (sb a * |Δ (coord x)|)) ≤
            2 * ((Mρ * A) * (sb a * |Δ (coord x)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
        have h3 : 2 * ((Mρ * A) * (sb a * |Δ (coord x)|)) ≤ sb a ^ 2 * (Δ (coord x)) ^ 2 + Mρ ^ 2 * A ^ 2 := by
          nlinarith only [sq_nonneg (sb a * |Δ (coord x)| - Mρ * A), sq_abs (Δ (coord x))]
        exact h2.trans h3
    have h2eq : 2 * J12 = ∫ x in ball (0 : Space a.N) 1,
        2 * ((∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * (sb a * Δ (coord x))) ∂volume :=
      (integral_const_mul 2 _).symm
    have hle12 : |2 * J12| ≤ ∫ x in ball (0 : Space a.N) 1,
        (sb a ^ 2 * (Δ (coord x)) ^ 2 + Mρ ^ 2 * (∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume) ^ 2) ∂volume := by
      rw [h2eq]
      calc _ = ‖∫ x in ball (0 : Space a.N) 1,
            2 * ((∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * (sb a * Δ (coord x))) ∂volume‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in ball (0 : Space a.N) 1,
            ‖2 * ((∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * (sb a * Δ (coord x)))‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ _ := integral_mono hint12.norm hdom12 fun x => by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              Real.norm_eq_abs (sb a * Δ (coord x)), abs_mul, abs_of_pos hsb]
            have h1 := hK_ann_bd x
            set A := ∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume
            have h2 : 2 * (‖∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume‖ * (sb a * |Δ (coord x)|)) ≤
                2 * ((Mρ * A) * (sb a * |Δ (coord x)|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
            have h3 : 2 * ((Mρ * A) * (sb a * |Δ (coord x)|)) ≤ sb a ^ 2 * (Δ (coord x)) ^ 2 + Mρ ^ 2 * A ^ 2 := by
              nlinarith only [sq_nonneg (sb a * |Δ (coord x)| - Mρ * A), sq_abs (Δ (coord x))]
            exact h2.trans h3
    have hΔ_int' : IntegrableOn (fun y => (Δ (coord y)) ^ 2) (ball (0 : Space a.N) 1) volume := hΔ_int
    rw [integral_add (hΔ_int'.const_mul _) (hint_K2.const_mul _), integral_const_mul, integral_const_mul] at hle12
    have hK_l2 := annulus_riesz_l2 ha ht1 ht2 htN hSm hS2
    rw [annulus_volume_real ha.1 hr1.le] at hK_l2
    have hK_mul := mul_le_mul_of_nonneg_left hK_l2 (sq_nonneg Mρ)
    unfold Spectral079.coreMeasure
    linarith only [hle12, hK_mul, show Mρ ^ 2 * (Ct ^ (2 / t) * ((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t)) =
      Mρ ^ 2 * Ct ^ (2 / t) * ((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t) by ring]
  have hJ22_bd : |J22| ≤ Mρ ^ 2 * Ct ^ (1 / t) * ((r ^ a.N - 1) * V1ball) ^ (2 - 1 / t) := by
    have : IsFiniteMeasure (volume.restrict S_r) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hS2).trans_lt measure_ball_lt_top⟩
    let B22 := Mρ ^ 2 * (Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t))
    have hpt22 : ∀ x ∈ S_r, ‖(∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x‖ ≤ B22 := by
      intro x hx
      rw [norm_mul, Real.norm_eq_abs (δ x)]
      have hrow := riesz_shift_integrableOn ha x hS2
      have hδ_m' : AEStronglyMeasurable δ (volume.restrict S_r) :=
        (((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
          measurableSet_ball).sub
          ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
            measurableSet_ball)).aestronglyMeasurable
      have hint_y : IntegrableOn (fun y => rieszKernel a.N a.alpha (x - y) * δ y) S_r volume :=
        (hrow.mul_const Mρ).mono' (hrow.aestronglyMeasurable.mul hδ_m') (by
          filter_upwards [ae_restrict_mem hSm] with y hy
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hδ_ann_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
      have h1 : ‖∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume‖ ≤
          Mρ * (Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t)) := by
        calc _ ≤ ∫ y in S_r, ‖rieszKernel a.N a.alpha (x - y) * δ y‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ y in S_r, Mρ * rieszKernel a.N a.alpha (x - y) ∂volume := by
              refine integral_mono_ae hint_y.norm (hrow.const_mul Mρ) ?_
              filter_upwards [ae_restrict_mem hSm] with y hy
              rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _),
                Real.norm_eq_abs, mul_comm Mρ]
              exact mul_le_mul_of_nonneg_left (hδ_ann_bd y hy) (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
          _ = Mρ * ∫ y in S_r, rieszKernel a.N a.alpha (x - y) ∂volume := integral_const_mul _ _
          _ ≤ Mρ * (Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t)) :=
              mul_le_mul_of_nonneg_left (annulus_riesz_linf ha ht1 htN hSm hS2 (hS2 hx)) hMρ
      have h2 := mul_le_mul h1 (hδ_ann_bd x hx) (abs_nonneg _) (by positivity)
      linarith only [h2, show Mρ * (Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t)) * Mρ = B22 by dsimp [B22]; ring]
    have hint22 : IntegrableOn (fun x => (∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x) S_r volume := by
      have hδ_m' : AEStronglyMeasurable δ (volume.restrict S_r) :=
        (((continuous_const.mul (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹)))).measurable.indicator
          measurableSet_ball).sub
          ((continuous_const.mul (hE.continuous.comp coord_cont)).measurable.indicator
            measurableSet_ball)).aestronglyMeasurable
      have hmP : AEStronglyMeasurable (fun p : Space a.N × Space a.N =>
          rieszKernel a.N a.alpha (p.1 - p.2) * δ p.2) ((volume.restrict S_r).prod (volume.restrict S_r)) :=
        ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hδ_m'.comp_snd
      refine (integrable_const B22).mono' (hmP.integral_prod_right'.mul hδ_m') ?_
      filter_upwards [ae_restrict_mem hSm] with x hx
      exact hpt22 x hx
    have hle22 : |J22| ≤ B22 * volume.real S_r := by
      calc |J22| = ‖J22‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in S_r, ‖(∫ y in S_r, rieszKernel a.N a.alpha (x - y) * δ y ∂volume) * δ x‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in S_r, B22 ∂volume := integral_mono_ae hint22.norm (integrable_const B22)
            (by filter_upwards [ae_restrict_mem hSm] with x hx; exact hpt22 x hx)
        _ = B22 * volume.real S_r := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    refine hle22.trans_eq ?_
    have hv0 : 0 ≤ volume.real S_r := ENNReal.toReal_nonneg
    have h1t : 0 ≤ 1 - 1 / t := by
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [sub_nonneg, div_le_one ht0]; exact ht1.le
    have hvpow : (volume.real S_r) ^ (1 - 1 / t) * volume.real S_r = (volume.real S_r) ^ (2 - 1 / t) := by
      conv_lhs => rhs; rw [← Real.rpow_one (volume.real S_r)]
      rw [← Real.rpow_add_of_nonneg hv0 h1t zero_le_one]
      congr 1; ring
    dsimp only [B22]
    rw [show Mρ ^ 2 * (Ct ^ (1 / t) * volume.real S_r ^ (1 - 1 / t)) * volume.real S_r =
      Mρ ^ 2 * Ct ^ (1 / t) * (volume.real S_r ^ (1 - 1 / t) * volume.real S_r) by ring,
      hvpow, annulus_volume_real ha.1 hr1.le]
  have hI3_abs : |I3 r| ≤ ((K1 ^ 2 / 2 + 3 / 2) * sb a ^ 2) * (∫ y, (Δ (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) +
      Mρ ^ 2 * Ct ^ (2 / t) * ((r ^ a.N - 1) * V1ball) ^ (3 - 2 / t) +
      Mρ ^ 2 * Ct ^ (1 / t) * ((r ^ a.N - 1) * V1ball) ^ (2 - 1 / t) := by
    have htri : |I3 r| ≤ |J11| + |2 * J12| + |J22| := by
      rw [hI3_eq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith only [htri, hJ11_bd, hJ12_bd, hJ22_bd]
  have hdiv := div_le_div_of_nonneg_right hI3_abs (sub_nonneg.mpr hr1.le)
  refine hdiv.trans_eq ?_
  ring

theorem pohozaev_eq_zero_of_contact (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z : Z} (hsys : system a Top z = (z.1, 0))
    (hw1 : z.2 ⟨1, zero_le_one, le_rfl⟩ = Real.log (Lb a))
    {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ f : E,
      (∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
        C * ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * f (coord y) -
          ((Real.exp z.1) ^ a.alpha * sb a / bval a) * Top f (coord y)) ^ 2
            ∂Spectral079.coreMeasure a.N 1) :
    pohozaev a (wave a.N z) = 0 := by
  let R := Real.exp z.1
  let Λ := R ^ a.alpha * sb a / bval a
  let hE : E := (1 / sb a) • expo a.p z.2
  have hR : 0 < R := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  let IC := ∫ y in ball (0 : Space a.N) 1, fpot a (sb a * hE (coord y)) ∂volume
  let ID := sb a ^ 2 * ∫ y in ball (0 : Space a.N) 1, V a hE y * hE (coord y) ∂volume
  let Q : ℝ → ℝ := fun r => r ^ (a.N : ℝ) * IC - r ^ ((a.N : ℝ) + a.alpha) * (R ^ a.alpha * ID / (2 * a.p))
  let P_unit : ℝ := (a.N : ℝ) * IC - ((a.N : ℝ) + a.alpha) * (R ^ a.alpha * ID / (2 * a.p))
  have hQ_deriv : Tendsto (fun r : ℝ => (Q r - Q 1) / (r - 1)) (𝓝[>] 1) (𝓝 P_unit) := by
    have hd1 : HasDerivAt (fun r : ℝ => r ^ (a.N : ℝ) * IC) ((a.N : ℝ) * (1 : ℝ) ^ ((a.N : ℝ) - 1) * IC) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const IC
    have hd2 : HasDerivAt (fun r : ℝ => r ^ ((a.N : ℝ) + a.alpha) * (R ^ a.alpha * ID / (2 * a.p)))
        (((a.N : ℝ) + a.alpha) * (1 : ℝ) ^ (((a.N : ℝ) + a.alpha) - 1) * (R ^ a.alpha * ID / (2 * a.p))) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const _
    have hd : HasDerivAt Q P_unit 1 := by
      refine (hd1.sub hd2).congr_deriv ?_
      simp [P_unit, Real.one_rpow]
    have hsub : Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
    refine h.congr fun r => ?_
    simp [slope_def_field]
  have heq_ball : ∀ x ∈ closedBall (0 : Space a.N) 1, Ffun a (hE (coord x)) = Λ * V a hE x := by
    intro x hx
    have hV : V a hE x = Top hE (coord x) := by
      rw [hTop hE (coord x)]
      apply V_round ha hE
      rw [ray_norm he]
      exact (min_eq_left (mem_closedBall_zero_iff.mp hx)).symm
    rw [hV]
    have h0 := DFunLike.congr_fun (sub_eq_zero.mp (congrArg Prod.snd hsys)) (coord x)
    change scalar a z.2 (coord x) = Real.exp (a.alpha * z.1) * Top (expo a.p z.2) (coord x) at h0
    have hhx : hE (coord x) = (Real.exp (z.2 (coord x))) ^ a.p / sb a := by
      change (1 / sb a) * expo a.p z.2 (coord x) = _
      rw [expo_apply, exp_rpow, one_div_mul_eq_div]
    rw [hhx, Ffun_of_pow ha hp (Real.exp_pos _)]
    have hbn : BoundaryScalar.boundaryNonlinearity a.p a.q (Real.exp (z.2 (coord x))) =
        scalar a z.2 (coord x) := by
      change (Real.exp (z.2 (coord x))) ^ (2 - a.p) + (Real.exp (z.2 (coord x))) ^ (a.q - a.p) =
        expo (2 - a.p) z.2 (coord x) + expo (a.q - a.p) z.2 (coord x)
      rw [expo_apply, expo_apply, exp_rpow, exp_rpow]
    rw [hbn, h0]
    have hTop_hE : Top hE = (1 / sb a) • Top (expo a.p z.2) := map_smul Top (1 / sb a) (expo a.p z.2)
    rw [hTop_hE, ContinuousMap.smul_apply, smul_eq_mul]
    dsimp only [Λ, R]
    rw [exp_rpow]
    have hsb0 : sb a ≠ 0 := hsb.ne'
    field_simp
  have hhE1 : hE ⟨1, zero_le_one, le_rfl⟩ = 1 := by
    change (1 / sb a) * expo a.p z.2 ⟨1, zero_le_one, le_rfl⟩ = 1
    rw [expo_apply, hw1, ← exp_rpow, Real.exp_log (Lb_pos ha hp)]
    change (1 / sb a) * sb a = 1
    exact one_div_mul_cancel hsb.ne'
  have hVe : R ^ a.alpha * (sb a * V a hE e) = bval a := by
    have he1 : e ∈ closedBall (0 : Space a.N) 1 := by rw [mem_closedBall_zero_iff, he]
    have hce : coord e = ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext; change min ‖e‖ 1 = 1; rw [he, min_self]
    have h1 := heq_ball e he1
    rw [hce, hhE1, Ffun_one ha hp] at h1
    dsimp only [Λ] at h1
    have hb0 : bval a ≠ 0 := hb.ne'
    field_simp at h1
    linarith
  have hdil := dilation_l2_tendsto ha hp he hTop hsys hC hcoer
  have hI1_tend := pohozaev_I1_tendsto ha hp z heq_ball hdil
  have hI2_tend := pohozaev_I2_tendsto ha hp he z hhE1 hVe
  have hI3_tend := pohozaev_I3_tendsto ha hp z hdil
  have hQ_zero : Tendsto (fun r : ℝ => (Q r - Q 1) / (r - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hcomb := (hI1_tend.add hI2_tend).sub (hI3_tend.const_mul (R ^ a.alpha / (2 * a.p)))
    simp only [add_zero, mul_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr1 : 1 < r)
    have hsplit := pohozaev_difference_split ha hp z hr1
    have hQ1 : Q 1 = IC - R ^ a.alpha * ID / (2 * a.p) := by simp [Q, Real.one_rpow]
    rw [hQ1]
    dsimp only [Q, R, hE, IC, ID] at hsplit ⊢
    rw [hsplit]
    ring
  have hP0 : P_unit = 0 := tendsto_nhds_unique hQ_deriv hQ_zero
  rw [pohozaev_eq_localEnergy, wave_localEnergy_unit ha hp z, wave_interaction_unit ha hp z,
    Real.rpow_add hR]
  have heq_p : (a.N : ℝ) * (R ^ (a.N : ℝ) * IC) -
      ((a.N : ℝ) + a.alpha) * (R ^ (a.N : ℝ) * R ^ a.alpha * ID) / (2 * a.p) =
      R ^ (a.N : ℝ) * P_unit := by
    dsimp only [P_unit]; ring
  rw [heq_p, hP0, mul_zero]

end PohozaevIdentity

end Tf079Part02

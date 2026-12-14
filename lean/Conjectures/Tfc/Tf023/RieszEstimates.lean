import Mathlib
import Conjectures.Tfc.Tf023.BubbleNondegeneracy
import Conjectures.Tfc.Tf023.PeakAndAligned

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

/-! ### Part 1: Riesz Convolution Regularity, Radiality, Far Field, and Equicontinuity -/

lemma integrable_one_add_norm_neg {N : ℕ} {β : ℝ} (hβ : (N : ℝ) < β) :
    Integrable (fun y : Euc N => (1 + ‖y‖) ^ (-β)) (volume : Measure (Euc N)) := by
  have hdim : Module.finrank ℝ (Euc N) = N := by simp [Euc]
  have hfin : (Module.finrank ℝ (Euc N) : ℝ) < β := by rw [hdim]; exact hβ
  have hsq : Integrable (fun y : Euc N => (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β / 2))) (volume : Measure (Euc N)) := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := Euc N) (μ := volume) (r := β) hfin
    simpa [neg_div] using h1
  have hmeas : AEStronglyMeasurable (fun y : Euc N => (1 + ‖y‖) ^ (-β)) volume :=
    ((continuous_const.add continuous_norm).rpow_const fun y =>
      Or.inl (by dsimp; linarith [norm_nonneg y])).aestronglyMeasurable
  refine hsq.mono' hmeas (Eventually.of_forall fun y => ?_)
  have h1 : 0 < 1 + ‖y‖ := by positivity
  have h2 : 0 < 1 + ‖y‖ ^ (2 : ℕ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1.le _)]
  have hle : 1 + ‖y‖ ^ (2 : ℕ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg y]
  have hpow : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(β / 2)) ≤ (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β / 2)) :=
    Real.rpow_le_rpow_of_nonpos h2 hle (by linarith)
  have hsimp : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(β / 2)) = (1 + ‖y‖) ^ (-β) := by
    rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul h1.le]; congr 1; ring
  rwa [hsimp] at hpow

lemma integrable_riesz_mul_signed {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C)
    (f : Euc N → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : ∀ y : Euc N, |f y| ≤ C * (1 + ‖y‖) ^ (-β)) (x : Euc N) :
    Integrable (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y) volume := by
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr hαn
  have hβ_pos : 0 < β := lt_trans (by exact_mod_cast (show 0 < N by omega)) hβ
  have hc_pos : 0 < TfcTf000.rieszConstant N α := by
    unfold TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  have hker_meas : Measurable (fun y : Euc N => TfcTf000.rieszKernel N α (x - y)) := by
    have h1 : Measurable (fun z : Euc N => TfcTf000.rieszKernel N α z) := by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      exact Measurable.ite isClosed_singleton.measurableSet measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const (α - (N : ℝ))))
    exact h1.comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y) volume :=
    hker_meas.aestronglyMeasurable.mul hf_meas
  let B := Metric.ball x 1
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hkn : ∀ z : Euc N, 0 ≤ TfcTf000.rieszKernel N α z := fun z => by
    unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_in : IntegrableOn (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y) B volume := by
    have hnorm_int : IntegrableOn (fun z : Euc N => ‖z‖ ^ (α - (N : ℝ))) (Metric.ball (0 : Euc N) 1) volume := by
      have h1 : IntegrableOn (fun z : Euc N => ‖z‖ ^ (-((N : ℝ) - α))) (Metric.ball (0 : Euc N) 1) volume := by
        apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := (N : ℝ) - α)
        · simpa [Euc] using sub_lt_self (N : ℝ) hα0
        · filter_upwards with z
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
        · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
        · simpa [Euc] using hN
      simpa [neg_sub] using h1
    have hshift : IntegrableOn (fun y : Euc N => ‖x - y‖ ^ (α - (N : ℝ))) B volume := by
      have hsub : MeasurePreserving (fun y : Euc N => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have himg : (fun y : Euc N => x - y) ⁻¹' Metric.ball (0 : Euc N) 1 = B := by
        ext y; simp [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [← himg]
      exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hnorm_int
    refine (hshift.const_mul (TfcTf000.rieszConstant N α * C)).mono' hmeas.restrict
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkn _)]
    have hfC : |f y| ≤ C := (hf_bd y).trans (by
      calc C * (1 + ‖y‖) ^ (-β) ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)) hC
        _ = C := mul_one C)
    have hk_le : TfcTf000.rieszKernel N α (x - y) ≤ TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) := by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      · exact le_rfl
    calc TfcTf000.rieszKernel N α (x - y) * |f y|
        ≤ (TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ))) * C :=
          mul_le_mul hk_le hfC (abs_nonneg _) (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = TfcTf000.rieszConstant N α * C * ‖x - y‖ ^ (α - (N : ℝ)) := by ring
  have hint_out : IntegrableOn (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y) Bᶜ volume := by
    have hdec : Integrable (fun y : Euc N => (TfcTf000.rieszConstant N α * C) * (1 + ‖y‖) ^ (-β)) volume :=
      (integrable_one_add_norm_neg hβ).const_mul _
    refine hdec.integrableOn.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hB_meas.compl]
    refine Eventually.of_forall fun y hy => ?_
    have hgt : 1 ≤ ‖x - y‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      exact hy
    have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    rw [TfcTf000.rieszKernel_eq_of_ne_zero N α hne, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
    have hrpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt (by linarith)
    calc TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * |f y|
        ≤ TfcTf000.rieszConstant N α * 1 * (C * (1 + ‖y‖) ^ (-β)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc_pos.le) (hf_bd y) (abs_nonneg _) (by positivity)
      _ = TfcTf000.rieszConstant N α * C * (1 + ‖y‖) ^ (-β) := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hint_in.union hint_out

lemma riesz_conv_far_weighted_uniform {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ f : Euc N → ℝ, AEStronglyMeasurable f volume →
        (∀ y, |f y| ≤ C * (1 + ‖y‖) ^ (-β)) →
        ∀ x : Euc N, R₀ ≤ ‖x‖ →
          |(1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
            (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) -
            TfcTf000.rieszConstant N α * (∫ y : Euc N, f y)| < ε := by
  intro ε hε
  let m := (N : ℝ) - α
  let c := TfcTf000.rieszConstant N α
  have hm : 0 < m := sub_pos.mpr hαn
  have hmN : m < (N : ℝ) := sub_lt_self _ hα0
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  have hI_int := integrable_one_add_norm_neg (N := N) hβ
  let M_int : ℝ := c * (C * ∫ y : Euc N, (1 + ‖y‖) ^ (-β)) + ε / 2
  have hM_pos : 0 < M_int := by
    have : 0 ≤ ∫ y : Euc N, (1 + ‖y‖) ^ (-β) := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
    dsimp only [M_int]; positivity
  obtain ⟨T₁, hT₁, hfar⟩ := TF022B.far_uniform hN hm hmN hβ hC c (ε / 4) (by positivity)
  have hbr_lim : Tendsto (fun t : ℝ => ((1 + t ^ (2 : ℕ)) / t ^ (2 : ℕ)) ^ (m / 2) - 1) atTop (𝓝 0) := by
    have hfrac : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) / t ^ (2 : ℕ)) atTop (𝓝 1) := by
      have hz : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have ha := hz.add_const (1 : ℝ)
      rw [zero_add] at ha
      refine ha.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    have hpow : Tendsto (fun t : ℝ => ((1 + t ^ (2 : ℕ)) / t ^ (2 : ℕ)) ^ (m / 2)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (m / 2) (Or.inl one_ne_zero)).tendsto.comp hfrac
    simpa using hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hbr_lim) (ε / (2 * M_int)) (by positivity)
  refine ⟨max (max T₁ T₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f hf_meas hf_bd x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hxT₁ : T₁ ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxT₂ : T₂ ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  -- Split f = f⁺ - f⁻ to apply TF022B.far_uniform
  let fp : Euc N → ℝ := fun y => max (f y) 0
  let fm : Euc N → ℝ := fun y => max (-f y) 0
  have hfp_meas : AEStronglyMeasurable fp volume := hf_meas.sup aestronglyMeasurable_const
  have hfm_meas : AEStronglyMeasurable fm volume := hf_meas.neg.sup aestronglyMeasurable_const
  have hfp_nn : ∀ y, 0 ≤ fp y := fun y => le_max_right _ _
  have hfm_nn : ∀ y, 0 ≤ fm y := fun y => le_max_right _ _
  have hfp_bd : ∀ y, fp y ≤ C * (1 + ‖y‖) ^ (-β) := fun y =>
    max_le ((le_abs_self (f y)).trans (hf_bd y)) (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
  have hfm_bd : ∀ y, fm y ≤ C * (1 + ‖y‖) ^ (-β) := fun y =>
    max_le ((neg_le_abs (f y)).trans (hf_bd y)) (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
  have hsplit : ∀ y, f y = fp y - fm y := fun y => by
    dsimp only [fp, fm]
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hfp_int : Integrable fp volume :=
    (hI_int.const_mul C).mono' hfp_meas
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfp_nn y)]; exact hfp_bd y)
  have hfm_int : Integrable fm volume :=
    (hI_int.const_mul C).mono' hfm_meas
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfm_nn y)]; exact hfm_bd y)
  have hp_int_x := integrable_riesz_mul_signed hN hα0 hαn hβ hC fp hfp_meas
    (fun y => by rw [abs_of_nonneg (hfp_nn y)]; exact hfp_bd y) x
  have hm_int_x := integrable_riesz_mul_signed hN hα0 hαn hβ hC fm hfm_meas
    (fun y => by rw [abs_of_nonneg (hfm_nn y)]; exact hfm_bd y) x
  have hker_eq : ∀ z : Euc N, TfcTf000.rieszKernel N α z = if z = 0 then 0 else c * ‖z‖ ^ (-m) := fun z => by
    unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin; simp only [c, m, neg_sub]
  have hp_est := hfar fp hfp_meas hfp_nn hfp_bd x hxT₁
  have hm_est := hfar fm hfm_meas hfm_nn hfm_bd x hxT₁
  simp_rw [← hker_eq] at hp_est hm_est
  have hconv_split : (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) =
      (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) -
      (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) := by
    have hcongr : (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y) =
        fun y => TfcTf000.rieszKernel N α (x - y) * fp y - TfcTf000.rieszKernel N α (x - y) * fm y := by
      funext y; rw [hsplit y, mul_sub]
    rw [hcongr, integral_sub hp_int_x hm_int_x]
  have hf_int_split : (∫ y : Euc N, f y) = (∫ y : Euc N, fp y) - (∫ y : Euc N, fm y) := by
    have hcongr : f = fun y => fp y - fm y := funext hsplit
    rw [hcongr, integral_sub hfp_int hfm_int]
  have hnorm_est : |‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) - c * ∫ y : Euc N, f y| < ε / 2 := by
    rw [hconv_split, hf_int_split]
    have hrew : ‖x‖ ^ m * ((∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) -
        (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y)) -
        c * ((∫ y : Euc N, fp y) - (∫ y : Euc N, fm y)) =
        (‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) - c * ∫ y : Euc N, fp y) -
        (‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) - c * ∫ y : Euc N, fm y) := by ring
    rw [hrew]
    calc _ ≤ |‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) - c * ∫ y : Euc N, fp y| +
            |‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) - c * ∫ y : Euc N, fm y| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add hp_est hm_est
      _ = ε / 2 := by ring
  have hTf_bd : |‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y| ≤ M_int := by
    have hf_abs_int : |∫ y : Euc N, f y| ≤ C * ∫ y : Euc N, (1 + ‖y‖) ^ (-β) := by
      calc |∫ y : Euc N, f y| ≤ ∫ y : Euc N, |f y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : Euc N, C * (1 + ‖y‖) ^ (-β) := by
            refine integral_mono ?_ (hI_int.const_mul C) hf_bd
            exact (hI_int.const_mul C).mono' hf_meas.norm (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs]; exact hf_bd y)
        _ = C * ∫ y : Euc N, (1 + ‖y‖) ^ (-β) := integral_const_mul _ _
    have htri := abs_sub_abs_le_abs_sub
      (‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) (c * ∫ y : Euc N, f y)
    rw [abs_mul c, abs_of_pos hc_pos] at htri
    dsimp only [M_int]
    nlinarith
  have hbr_ratio : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) =
      ((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * ‖x‖ ^ m := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    have hpow2 : (‖x‖ ^ (2 : ℕ)) ^ (m / 2) = ‖x‖ ^ m := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le]; congr 1; ring
    rw [hpow2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx0 m).ne']
  have hT₂_est : |((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1| < ε / (2 * M_int) := by
    simpa [Real.dist_eq] using hT₂ ‖x‖ hxT₂
  have hrew2 : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) -
      c * ∫ y : Euc N, f y =
      (((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1) *
        (‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) +
      ((‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) - c * ∫ y : Euc N, f y) := by
    rw [hbr_ratio]; ring
  rw [hrew2]
  calc _ ≤ |(((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1) *
          (‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y)| +
          |(‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) - c * ∫ y : Euc N, f y| := abs_add_le _ _
    _ = |((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1| *
          |‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y| +
          |(‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) - c * ∫ y : Euc N, f y| := by rw [abs_mul]
    _ < (ε / (2 * M_int)) * M_int + ε / 2 := by
        have h1 : |((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1| *
            |‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y| < (ε / (2 * M_int)) * M_int := by
          calc |((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1| *
                |‖x‖ ^ m * ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y|
              ≤ |((1 + ‖x‖ ^ (2 : ℕ)) / ‖x‖ ^ (2 : ℕ)) ^ (m / 2) - 1| * M_int :=
                mul_le_mul_of_nonneg_left hTf_bd (abs_nonneg _)
            _ < (ε / (2 * M_int)) * M_int := mul_lt_mul_of_pos_right hT₂_est hM_pos
        linarith
    _ = ε := by field_simp [hM_pos.ne']; ring

lemma riesz_conv_equicontinuous {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : Euc N → ℝ, AEStronglyMeasurable f volume →
        (∀ y, |f y| ≤ C * (1 + ‖y‖) ^ (-β)) →
        ∀ x₁ x₂ : Euc N, ‖x₁ - x₂‖ < δ →
          |(∫ y : Euc N, TfcTf000.rieszKernel N α (x₁ - y) * f y) -
            (∫ y : Euc N, TfcTf000.rieszKernel N α (x₂ - y) * f y)| < ε := by
  intro ε hε
  let m := (N : ℝ) - α
  let c := TfcTf000.rieszConstant N α
  have hm : 0 < m := sub_pos.mpr hαn
  have hβ_pos : 0 < β := lt_trans (by exact_mod_cast (show 0 < N by omega)) hβ
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  have hI_ball_int : IntegrableOn (fun z : Euc N => ‖z‖ ^ (-m)) (Metric.ball (0 : Euc N) 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := m)
    · have hmN : m < (N : ℝ) := sub_lt_self (N : ℝ) hα0
      simpa [Euc] using hmN
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    · simpa [Euc] using hN
  let I₁ : ℝ := ∫ z in Metric.ball (0 : Euc N) 1, ‖z‖ ^ (-m)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hball_scale : ∀ R : ℝ, 0 < R →
      IntegrableOn (fun z : Euc N => ‖z‖ ^ (-m)) (Metric.ball (0 : Euc N) R) volume ∧
      (∫ z in Metric.ball (0 : Euc N) R, ‖z‖ ^ (-m)) = R ^ α * I₁ := by
    intro R hR
    have hmap : Measure.map (fun w : Euc N => R • w) (volume : Measure (Euc N)) =
        ENNReal.ofReal |(R ^ N)⁻¹| • (volume : Measure (Euc N)) := by
      simpa [Euc, inv_pow] using Measure.map_addHaar_smul (volume : Measure (Euc N)) hR.ne'
    have hpre : (fun w : Euc N => R • w) ⁻¹' Metric.ball (0 : Euc N) R = Metric.ball (0 : Euc N) 1 := by
      ext w; simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR.le]
      exact ⟨fun h => lt_of_mul_lt_mul_left (by simpa [mul_one] using h) hR.le,
        fun h => by simpa [mul_one] using mul_lt_mul_of_pos_left h hR⟩
    have hmeas_z : AEStronglyMeasurable (fun z : Euc N => ‖z‖ ^ (-m)) (volume.restrict (Metric.ball (0 : Euc N) R)) :=
      (continuous_norm.measurable.pow_const (-m)).aestronglyMeasurable
    have hR_pow : R ^ N * R ^ (-m) = R ^ α := by
      rw [← Real.rpow_natCast R N, ← Real.rpow_add hR]; congr 1; dsimp only [m]; ring
    let eR : Euc N ≃ₜ Euc N :=
      { toFun := fun w => R • w
        invFun := fun w => R⁻¹ • w
        left_inv := fun w => inv_smul_smul₀ hR.ne' w
        right_inv := fun w => smul_inv_smul₀ hR.ne' w
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hemb : MeasurableEmbedding (fun w : Euc N => R • w) := eR.measurableEmbedding
    have hint_R : IntegrableOn (fun z : Euc N => ‖z‖ ^ (-m)) (Metric.ball (0 : Euc N) R) volume := by
      have h1 : IntegrableOn (fun w : Euc N => ‖R • w‖ ^ (-m)) (Metric.ball (0 : Euc N) 1) volume := by
        have hcongr : (fun w : Euc N => ‖R • w‖ ^ (-m)) = fun w => R ^ (-m) * ‖w‖ ^ (-m) := by
          funext w; rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]
        rw [hcongr]
        exact hI_ball_int.const_mul (R ^ (-m))
      have h2 : Integrable ((Metric.ball (0 : Euc N) R).indicator (fun z : Euc N => ‖z‖ ^ (-m)) ∘
          (fun w : Euc N => R • w)) volume := by
        have hcomp : ((Metric.ball (0 : Euc N) R).indicator (fun z : Euc N => ‖z‖ ^ (-m)) ∘
            (fun w : Euc N => R • w)) =
            (Metric.ball (0 : Euc N) 1).indicator (fun w : Euc N => ‖R • w‖ ^ (-m)) := by
          funext w; by_cases hw : w ∈ Metric.ball (0 : Euc N) 1
          · have : R • w ∈ Metric.ball (0 : Euc N) R := by rwa [← hpre] at hw
            simp [hw, this]
          · have : R • w ∉ Metric.ball (0 : Euc N) R := by rwa [← hpre] at hw
            simp [hw, this]
        rw [hcomp, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact h1
      have h3 := (hemb.integrable_map_iff (μ := volume)).mpr h2
      rw [hmap, integrable_smul_measure] at h3
      · rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet] at h3
        exact h3
      · simp [hR.ne']
      · exact ENNReal.ofReal_ne_top
    refine ⟨hint_R, ?_⟩
    have h1 := integral_map (μ := (volume : Measure (Euc N))) (φ := fun w : Euc N => R • w)
      (f := (Metric.ball (0 : Euc N) R).indicator (fun z : Euc N => ‖z‖ ^ (-m)))
      hemb.measurable.aemeasurable
      (by rw [hmap]; exact ((continuous_norm.measurable.pow_const (-m)).indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable.smul_measure _)
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr (pow_pos hR N)), smul_eq_mul,
      integral_indicator Metric.isOpen_ball.measurableSet] at h1
    have hcomp : ∫ w : Euc N, (Metric.ball (0 : Euc N) R).indicator (fun z : Euc N => ‖z‖ ^ (-m)) (R • w) =
        R ^ (-m) * I₁ := by
      have heq : (fun w : Euc N => (Metric.ball (0 : Euc N) R).indicator (fun z : Euc N => ‖z‖ ^ (-m)) (R • w)) =
          (Metric.ball (0 : Euc N) 1).indicator (fun w : Euc N => R ^ (-m) * ‖w‖ ^ (-m)) := by
        funext w
        by_cases hw : w ∈ Metric.ball (0 : Euc N) 1
        · have hRw : R • w ∈ Metric.ball (0 : Euc N) R := by rwa [← hpre] at hw
          simp [hw, hRw, norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]
        · have hRw : R • w ∉ Metric.ball (0 : Euc N) R := by rwa [← hpre] at hw
          simp [hw, hRw]
      rw [heq, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
    rw [hcomp] at h1
    calc ∫ z in Metric.ball (0 : Euc N) R, ‖z‖ ^ (-m)
        = R ^ N * ((R ^ N)⁻¹ * ∫ z in Metric.ball (0 : Euc N) R, ‖z‖ ^ (-m)) := by
          rw [mul_inv_cancel_left₀ (pow_ne_zero N hR.ne')]
      _ = R ^ N * (R ^ (-m) * I₁) := by rw [h1]
      _ = R ^ α * I₁ := by rw [← mul_assoc, hR_pow]
  -- Choose r > 0 small enough for the near part
  let K_near : ℝ := c * C * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) * (I₁ + 1) + 1
  have hK_near : 0 < K_near := by positivity
  let r : ℝ := (ε / (2 * K_near)) ^ (1 / α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_pow : r ^ α = ε / (2 * K_near) := by
    dsimp only [r]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
  -- Far Lipschitz constant
  have hI_dec := integrable_one_add_norm_neg (N := N) hβ
  let I_dec : ℝ := ∫ y : Euc N, (1 + ‖y‖) ^ (-β)
  have hI_dec_nn : 0 ≤ I_dec := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  let K_far : ℝ := c * m * r ^ (-m - 1) * (C * I_dec) + 1
  have hK_far : 0 < K_far := by positivity
  let δ : ℝ := min r (ε / (2 * K_far))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  refine ⟨δ, hδ_pos, fun f hf_meas hf_bd x₁ x₂ hdist => ?_⟩
  have hdist_r : ‖x₁ - x₂‖ < r := hdist.trans_le (min_le_left _ _)
  have hdist_far : ‖x₁ - x₂‖ < ε / (2 * K_far) := hdist.trans_le (min_le_right _ _)
  have hint1 := integrable_riesz_mul_signed hN hα0 hαn hβ hC f hf_meas hf_bd x₁
  have hint2 := integrable_riesz_mul_signed hN hα0 hαn hβ hC f hf_meas hf_bd x₂
  have hdiff_eq : (∫ y : Euc N, TfcTf000.rieszKernel N α (x₁ - y) * f y) -
      (∫ y : Euc N, TfcTf000.rieszKernel N α (x₂ - y) * f y) =
      ∫ y : Euc N, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hsub_int : Integrable (fun y : Euc N =>
      (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y) volume := by
    refine (hint1.sub hint2).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  let B := Metric.ball x₁ (2 * r)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [hdiff_eq, ← integral_add_compl hB_meas hsub_int]
  -- Near bound
  have hnear : |∫ y in B, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| < ε / 2 := by
    have hshift1 : IntegrableOn (fun y : Euc N => ‖x₁ - y‖ ^ (-m)) (Metric.ball x₁ (2 * r)) volume ∧
        (∫ y in Metric.ball x₁ (2 * r), ‖x₁ - y‖ ^ (-m)) = (2 * r) ^ α * I₁ := by
      have hsub : MeasurePreserving (fun y : Euc N => x₁ - y) volume volume :=
        Measure.measurePreserving_sub_left volume x₁
      have himg : (fun y : Euc N => x₁ - y) ⁻¹' Metric.ball (0 : Euc N) (2 * r) = Metric.ball x₁ (2 * r) := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      obtain ⟨hi, heq⟩ := hball_scale (2 * r) (by positivity)
      refine ⟨?_, ?_⟩
      · rw [← himg]; exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x₁).measurableEmbedding).mpr hi
      · rw [← himg]
        exact (hsub.setIntegral_preimage_emb (Homeomorph.subLeft x₁).measurableEmbedding
          (fun z : Euc N => ‖z‖ ^ (-m)) (Metric.ball (0 : Euc N) (2 * r))).trans heq
    have hshift2 : IntegrableOn (fun y : Euc N => ‖x₂ - y‖ ^ (-m)) (Metric.ball x₂ (3 * r)) volume ∧
        (∫ y in Metric.ball x₂ (3 * r), ‖x₂ - y‖ ^ (-m)) = (3 * r) ^ α * I₁ := by
      have hsub : MeasurePreserving (fun y : Euc N => x₂ - y) volume volume :=
        Measure.measurePreserving_sub_left volume x₂
      have himg : (fun y : Euc N => x₂ - y) ⁻¹' Metric.ball (0 : Euc N) (3 * r) = Metric.ball x₂ (3 * r) := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      obtain ⟨hi, heq⟩ := hball_scale (3 * r) (by positivity)
      refine ⟨?_, ?_⟩
      · rw [← himg]; exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x₂).measurableEmbedding).mpr hi
      · rw [← himg]
        exact (hsub.setIntegral_preimage_emb (Homeomorph.subLeft x₂).measurableEmbedding
          (fun z : Euc N => ‖z‖ ^ (-m)) (Metric.ball (0 : Euc N) (3 * r))).trans heq
    have hB_sub : B ⊆ Metric.ball x₂ (3 * r) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have htri : ‖y - x₂‖ ≤ ‖y - x₁‖ + ‖x₁ - x₂‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x₁) (x₁ - x₂)
      linarith
    have hkn_le : ∀ z : Euc N, |TfcTf000.rieszKernel N α z| ≤ c * ‖z‖ ^ (-m) := fun z => by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · rw [abs_zero]; exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
        simp only [c, m, neg_sub]; exact le_rfl
    have hfC : ∀ y : Euc N, |f y| ≤ C := fun y => (hf_bd y).trans (by
      calc C * (1 + ‖y‖) ^ (-β) ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)) hC
        _ = C := mul_one C)
    calc |∫ y in B, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y|
        ≤ ∫ y in B, |(TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in B, (c * C * ‖x₁ - y‖ ^ (-m) + c * C * ‖x₂ - y‖ ^ (-m)) := by
          refine setIntegral_mono_on hsub_int.norm.integrableOn
            ((hshift1.1.const_mul (c * C)).add ((hshift2.1.mono_set hB_sub).const_mul (c * C))) hB_meas fun y _ => ?_
          rw [abs_mul]
          calc |TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)| * |f y|
              ≤ (|TfcTf000.rieszKernel N α (x₁ - y)| + |TfcTf000.rieszKernel N α (x₂ - y)|) * C :=
                mul_le_mul (abs_sub _ _) (hfC y) (abs_nonneg _) (by positivity)
            _ ≤ (c * ‖x₁ - y‖ ^ (-m) + c * ‖x₂ - y‖ ^ (-m)) * C :=
                mul_le_mul_of_nonneg_right (add_le_add (hkn_le _) (hkn_le _)) hC
            _ = c * C * ‖x₁ - y‖ ^ (-m) + c * C * ‖x₂ - y‖ ^ (-m) := by ring
      _ = c * C * (∫ y in B, ‖x₁ - y‖ ^ (-m)) + c * C * (∫ y in B, ‖x₂ - y‖ ^ (-m)) := by
          rw [integral_add (hshift1.1.const_mul _) ((hshift2.1.mono_set hB_sub).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ c * C * (∫ y in Metric.ball x₁ (2 * r), ‖x₁ - y‖ ^ (-m)) +
          c * C * (∫ y in Metric.ball x₂ (3 * r), ‖x₂ - y‖ ^ (-m)) := by
          have hB_ae : B ≤ᵐ[volume] Metric.ball x₂ (3 * r) :=
            ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hB_sub, measure_empty])
          have hmono := setIntegral_mono_set hshift2.1
            (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _) hB_ae
          gcongr
      _ = c * C * ((2 * r) ^ α * I₁) + c * C * ((3 * r) ^ α * I₁) := by rw [hshift1.2, hshift2.2]
      _ = c * C * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) * I₁ * r ^ α := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, Real.mul_rpow (by norm_num) hr_pos.le]; ring
      _ < K_near * r ^ α := by
          refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hr_pos α)
          dsimp only [K_near]
          nlinarith [mul_nonneg (mul_nonneg hc_pos.le hC)
            (add_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) α)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) α))]
      _ = ε / 2 := by rw [hr_pow]; field_simp [hK_near.ne']
  -- Far bound via 1D MVT on t ↦ t^(-m) on [r, ∞)
  have hfar_b : |∫ y in Bᶜ, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| < ε / 2 := by
    have hlip : ∀ t₁ t₂ : ℝ, r ≤ t₁ → r ≤ t₂ → |t₁ ^ (-m) - t₂ ^ (-m)| ≤ m * r ^ (-m - 1) * |t₁ - t₂| := by
      intro t₁ t₂ ht₁ ht₂
      by_cases heq : t₁ = t₂
      · subst heq; simp
      · have hlt : min t₁ t₂ < max t₁ t₂ := by
          rcases lt_or_gt_of_ne heq with h | h
          · rwa [min_eq_left h.le, max_eq_right h.le]
          · rwa [min_eq_right h.le, max_eq_left h.le]
        have hmin_r : r ≤ min t₁ t₂ := le_min ht₁ ht₂
        have hc : ContinuousOn (fun t : ℝ => t ^ (-m)) (Set.Icc (min t₁ t₂) (max t₁ t₂)) := fun t ht =>
          (Real.continuousAt_rpow_const t (-m) (Or.inl (hr_pos.trans_le (hmin_r.trans ht.1)).ne')).continuousWithinAt
        have hd : ∀ t ∈ Set.Ioo (min t₁ t₂) (max t₁ t₂), HasDerivAt (fun s : ℝ => s ^ (-m)) ((-m) * t ^ (-m - 1)) t :=
          fun t ht => Real.hasDerivAt_rpow_const (p := -m) (Or.inl (hr_pos.trans_le (hmin_r.trans ht.1.le)).ne')
        obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ (-m))
          (fun s : ℝ => (-m) * s ^ (-m - 1)) hlt hc hd
        have hξ_r : r ≤ ξ := hmin_r.trans hξ_mem.1.le
        have hdiff_mm : (max t₁ t₂) ^ (-m) - (min t₁ t₂) ^ (-m) = ((-m) * ξ ^ (-m - 1)) * (max t₁ t₂ - min t₁ t₂) := by
          rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
        have habs_eq : |t₁ ^ (-m) - t₂ ^ (-m)| = |(max t₁ t₂) ^ (-m) - (min t₁ t₂) ^ (-m)| := by
          rcases le_total t₁ t₂ with h | h
          · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
          · rw [max_eq_left h, min_eq_right h]
        have habs_t : max t₁ t₂ - min t₁ t₂ = |t₁ - t₂| := by
          rcases le_total t₁ t₂ with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
          · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        rw [habs_eq, hdiff_mm, habs_t, abs_mul, abs_mul, abs_neg, abs_of_pos hm,
          abs_of_pos (Real.rpow_pos_of_pos (hr_pos.trans_le hξ_r) _), abs_abs]
        have hξ_le : ξ ^ (-m - 1) ≤ r ^ (-m - 1) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hξ_r (by linarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hm.le) (abs_nonneg _)
    calc |∫ y in Bᶜ, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y|
        ≤ ∫ y in Bᶜ, |(TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Bᶜ, (c * m * r ^ (-m - 1) * ‖x₁ - x₂‖ * C) * (1 + ‖y‖) ^ (-β) := by
          refine setIntegral_mono_on hsub_int.norm.integrableOn
            (hI_dec.const_mul _).integrableOn hB_meas.compl fun y hy => ?_
          have h1_ge : 2 * r ≤ ‖x₁ - y‖ := by
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
          have h2_ge : r ≤ ‖x₂ - y‖ := by
            have htri : ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x₁ - x₂) (x₂ - y)
            linarith
          have h1_ne : x₁ - y ≠ 0 := by intro h0; rw [h0, norm_zero] at h1_ge; linarith
          have h2_ne : x₂ - y ≠ 0 := by intro h0; rw [h0, norm_zero] at h2_ge; linarith
          rw [TfcTf000.rieszKernel_eq_of_ne_zero N α h1_ne, TfcTf000.rieszKernel_eq_of_ne_zero N α h2_ne]
          have hsub_exp : α - (N : ℝ) = -m := by dsimp only [m]; ring
          rw [hsub_exp, ← mul_sub, abs_mul, abs_mul, abs_of_pos hc_pos]
          have hlip_y := hlip ‖x₁ - y‖ ‖x₂ - y‖ (by linarith) h2_ge
          have hnorm_diff : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
            have := abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
            simpa [sub_sub_sub_cancel_right] using this
          calc c * |‖x₁ - y‖ ^ (-m) - ‖x₂ - y‖ ^ (-m)| * |f y|
              ≤ c * (m * r ^ (-m - 1) * ‖x₁ - x₂‖) * (C * (1 + ‖y‖) ^ (-β)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (hlip_y.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))) hc_pos.le)
                  (hf_bd y) (abs_nonneg _) (by positivity)
            _ = (c * m * r ^ (-m - 1) * ‖x₁ - x₂‖ * C) * (1 + ‖y‖) ^ (-β) := by ring
      _ ≤ ∫ y : Euc N, (c * m * r ^ (-m - 1) * ‖x₁ - x₂‖ * C) * (1 + ‖y‖) ^ (-β) := by
          refine setIntegral_le_integral (hI_dec.const_mul _) (Eventually.of_forall fun y => by positivity)
      _ = (c * m * r ^ (-m - 1) * (C * I_dec)) * ‖x₁ - x₂‖ := by
          rw [integral_const_mul]; dsimp only [I_dec]; ring
      _ < K_far * (ε / (2 * K_far)) := by
          calc (c * m * r ^ (-m - 1) * (C * I_dec)) * ‖x₁ - x₂‖
              ≤ K_far * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by dsimp only [K_far]; linarith) (norm_nonneg _)
            _ < K_far * (ε / (2 * K_far)) := mul_lt_mul_of_pos_left hdist_far hK_far
      _ = ε / 2 := by field_simp [hK_far.ne']
  calc _ ≤ |∫ y in B, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| +
          |∫ y in Bᶜ, (TfcTf000.rieszKernel N α (x₁ - y) - TfcTf000.rieszKernel N α (x₂ - y)) * f y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnear hfar_b
    _ = ε := add_halves ε

lemma riesz_conv_continuous {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C)
    (f : Euc N → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : ∀ y : Euc N, |f y| ≤ C * (1 + ‖y‖) ^ (-β)) :
    Continuous (fun x : Euc N => ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, heq⟩ := riesz_conv_equicontinuous hN hα0 hαn hβ hC ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Real.dist_eq]
  exact heq f hf_meas hf_bd x x₀ (by simpa [dist_eq_norm] using hx)

lemma riesz_conv_radial {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (f : Euc N → ℝ)
    (hf_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, f x = g ‖x‖) :
    ∃ g : ℝ → ℝ, ∀ x : Euc N, (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) = g ‖x‖ := by
  obtain ⟨gf, hgf⟩ := hf_rad
  let e₀ : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun t => ∫ y : Euc N, TfcTf000.rieszKernel N α (t • e₀ - y) * f y, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Euc N := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    -- Householder reflection U : Euc N ≃ₗᵢ[ℝ] Euc N sending u ↦ e₀ (hence x ↦ ‖x‖ • e₀)
    have hex_iso : ∃ U : Euc N ≃ₗᵢ[ℝ] Euc N, U u = e₀ := by
      by_cases huv : u = e₀
      · exact ⟨LinearIsometryEquiv.refl ℝ (Euc N), huv⟩
      · let w : Euc N := u - e₀
        have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
        have hw_sq : 0 < ‖w‖ ^ (2 : ℕ) := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
        let refl_lin : Euc N →ₗ[ℝ] Euc N :=
          (ContinuousLinearMap.id ℝ (Euc N) - ((2 / ‖w‖ ^ (2 : ℕ)) • (innerSL ℝ w)).smulRight w).toLinearMap
        have hrefl_apply : ∀ z : Euc N, refl_lin z = z - (2 / ‖w‖ ^ (2 : ℕ) * @inner ℝ (Euc N) _ w z) • w :=
          fun z => by simp [refl_lin]
        have hrefl_norm : ∀ z : Euc N, ‖refl_lin z‖ = ‖z‖ := by
          intro z
          have hsq : ‖refl_lin z‖ ^ (2 : ℕ) = ‖z‖ ^ (2 : ℕ) := by
            rw [hrefl_apply z, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
              inner_smul_right, real_inner_comm z w]
            have hne : ‖w‖ ^ (2 : ℕ) ≠ 0 := hw_sq.ne'
            field_simp [hne]; ring
          nlinarith [norm_nonneg (refl_lin z), norm_nonneg z, sq_nonneg (‖refl_lin z‖ - ‖z‖)]
        have hrefl_inv : ∀ z : Euc N, refl_lin (refl_lin z) = z := by
          intro z
          rw [hrefl_apply, hrefl_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hne : ‖w‖ ^ (2 : ℕ) ≠ 0 := hw_sq.ne'
          have hcoeff : 2 / ‖w‖ ^ (2 : ℕ) * (@inner ℝ (Euc N) _ w z -
              2 / ‖w‖ ^ (2 : ℕ) * @inner ℝ (Euc N) _ w z * ‖w‖ ^ (2 : ℕ)) =
              -(2 / ‖w‖ ^ (2 : ℕ) * @inner ℝ (Euc N) _ w z) := by
            field_simp [hne]; ring
          rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
        let U : Euc N ≃ₗᵢ[ℝ] Euc N :=
          { toLinearEquiv := LinearEquiv.ofInvolutive refl_lin hrefl_inv
            norm_map' := hrefl_norm }
        refine ⟨U, ?_⟩
        change refl_lin u = e₀
        rw [hrefl_apply u]
        have hinner_wu : 2 * @inner ℝ (Euc N) _ w u = ‖w‖ ^ (2 : ℕ) := by
          have h1 : ‖w‖ ^ (2 : ℕ) = ‖u‖ ^ (2 : ℕ) - 2 * @inner ℝ (Euc N) _ u e₀ + ‖e₀‖ ^ (2 : ℕ) :=
            norm_sub_sq_real u e₀
          have h2 : @inner ℝ (Euc N) _ w u = ‖u‖ ^ (2 : ℕ) - @inner ℝ (Euc N) _ e₀ u := by
            dsimp only [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
          rw [real_inner_comm u e₀] at h2
          rw [hu_norm, he₀, one_pow] at h1
          rw [hu_norm, one_pow] at h2
          linarith
        have hcoeff_1 : 2 / ‖w‖ ^ (2 : ℕ) * @inner ℝ (Euc N) _ w u = 1 := by
          have hne : ‖w‖ ^ (2 : ℕ) ≠ 0 := hw_sq.ne'
          rw [div_mul_eq_mul_div, hinner_wu, div_self hne]
        rw [hcoeff_1, one_smul]
        dsimp only [w]; abel
    obtain ⟨U, hUu⟩ := hex_iso
    have hUx : U x = ‖x‖ • e₀ := by
      have hx_eq : x = ‖x‖ • u := by dsimp only [u]; rw [smul_inv_smul₀ hx_pos.ne']
      calc U x = U (‖x‖ • u) := congrArg U hx_eq
        _ = ‖x‖ • U u := map_smul U _ _
        _ = ‖x‖ • e₀ := by rw [hUu]
    have hmp : MeasurePreserving U.symm.toHomeomorph.toMeasurableEquiv (volume : Measure (Euc N)) volume :=
      U.symm.measurePreserving
    rw [← hmp.integral_comp' (g := fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * f y)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hnorm_y : ‖U.symm y‖ = ‖y‖ := U.symm.norm_map y
    have hdiff_norm : ‖x - U.symm y‖ = ‖‖x‖ • e₀ - y‖ := by
      calc ‖x - U.symm y‖ = ‖U (x - U.symm y)‖ := (U.norm_map _).symm
        _ = ‖U x - U (U.symm y)‖ := by rw [map_sub]
        _ = ‖‖x‖ • e₀ - y‖ := by rw [hUx, U.apply_symm_apply]
    have hzero_iff : (x - U.symm y = 0) ↔ (‖x‖ • e₀ - y = 0) :=
      calc (x - U.symm y = 0) ↔ ‖x - U.symm y‖ = 0 := norm_eq_zero.symm
        _ ↔ ‖‖x‖ • e₀ - y‖ = 0 := by rw [hdiff_norm]
        _ ↔ (‖x‖ • e₀ - y = 0) := norm_eq_zero
    have hker : TfcTf000.rieszKernel N α (x - U.symm y) = TfcTf000.rieszKernel N α (‖x‖ • e₀ - y) := by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      simp only [hzero_iff, hdiff_norm]
    change TfcTf000.rieszKernel N α (x - U.symm y) * f (U.symm y) =
      TfcTf000.rieszKernel N α (‖x‖ • e₀ - y) * f y
    rw [hker, hgf (U.symm y), hgf y, hnorm_y]

end TfcTf023

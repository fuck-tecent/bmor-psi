import Mathlib
import Conjectures.Tfc.Tf023.ZonalHarmonic
import Conjectures.Tfc.Tf022Part02

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

private lemma integrable_one_add_norm_rpow_neg {N : ℕ} {β : ℝ} (_hN : 1 ≤ N) (hβ : (N : ℝ) < β) :
    Integrable (fun y : Euc N => (1 + ‖y‖) ^ (-β)) (volume : Measure (Euc N)) := by
  have hdim : Module.finrank ℝ (Euc N) = N := by simp [Euc]
  have hfin : (Module.finrank ℝ (Euc N) : ℝ) < β := by rw [hdim]; exact hβ
  have hsq : Integrable (fun y : Euc N => (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β / 2))) (volume : Measure (Euc N)) := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := Euc N) (μ := volume) (r := β) hfin
    simpa [neg_div] using h1
  have hmeas : AEStronglyMeasurable (fun y : Euc N => (1 + ‖y‖) ^ (-β)) volume :=
    ((continuous_const.add continuous_norm).rpow_const fun y => Or.inl (by dsimp; linarith [norm_nonneg y])).aestronglyMeasurable
  refine hsq.mono' hmeas (Eventually.of_forall fun y => ?_)
  have h1 : 0 < 1 + ‖y‖ := by positivity
  have h2 : 0 < 1 + ‖y‖ ^ (2 : ℕ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1.le _)]
  have hle : 1 + ‖y‖ ^ (2 : ℕ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := by
    nlinarith [norm_nonneg y]
  have hpow : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(β / 2)) ≤ (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β / 2)) :=
    Real.rpow_le_rpow_of_nonpos h2 hle (by linarith)
  have hsimp : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(β / 2)) = (1 + ‖y‖) ^ (-β) := by
    rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul h1.le]
    congr 1; ring
  rwa [hsimp] at hpow

private lemma integrable_riesz_mul_decay {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C)
    (g : Euc N → ℝ) (hg_meas : AEStronglyMeasurable g volume)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_bd : ∀ y, g y ≤ C * (1 + ‖y‖) ^ (-β))
    (x : Euc N) :
    Integrable (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * g y) (volume : Measure (Euc N)) := by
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
      exact Measurable.ite (isClosed_singleton.measurableSet) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const (α - (N : ℝ))))
    exact h1.comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * g y) volume :=
    hker_meas.aestronglyMeasurable.mul hg_meas
  let B := Metric.ball x 1
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hint_in : IntegrableOn (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * g y) B volume := by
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
    rw [Real.norm_eq_abs]
    have hkn : 0 ≤ TfcTf000.rieszKernel N α (x - y) := by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    rw [abs_of_nonneg (mul_nonneg hkn (hg_nonneg y))]
    have hgC : g y ≤ C := by
      calc g y ≤ C * (1 + ‖y‖) ^ (-β) := hg_bd y
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)) hC
        _ = C := mul_one C
    have hk_le : TfcTf000.rieszKernel N α (x - y) ≤ TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) := by
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      · exact le_rfl
    calc TfcTf000.rieszKernel N α (x - y) * g y
        ≤ (TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ))) * C :=
          mul_le_mul hk_le hgC (hg_nonneg y) (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = TfcTf000.rieszConstant N α * C * ‖x - y‖ ^ (α - (N : ℝ)) := by ring
  have hint_out : IntegrableOn (fun y : Euc N => TfcTf000.rieszKernel N α (x - y) * g y) Bᶜ volume := by
    have hdec : Integrable (fun y : Euc N => (TfcTf000.rieszConstant N α * C) * (1 + ‖y‖) ^ (-β)) volume :=
      (integrable_one_add_norm_rpow_neg hN hβ).const_mul _
    refine hdec.integrableOn.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hB_meas.compl]
    refine Eventually.of_forall fun y hy => ?_
    have hgt : 1 ≤ ‖x - y‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      exact hy
    have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    rw [TfcTf000.rieszKernel_eq_of_ne_zero N α hne, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)) (hg_nonneg y))]
    have hrpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hgt (by linarith)
    calc TfcTf000.rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * g y
        ≤ TfcTf000.rieszConstant N α * 1 * (C * (1 + ‖y‖) ^ (-β)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc_pos.le) (hg_bd y) (hg_nonneg y) (by positivity)
      _ = TfcTf000.rieszConstant N α * C * (1 + ‖y‖) ^ (-β) := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hint_in.union hint_out

private lemma riesz_far_limit_signed {N : ℕ} {α β C : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hC : 0 ≤ C)
    (f : Euc N → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : ∀ y : Euc N, |f y| ≤ C * (1 + ‖y‖) ^ (-β)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : Euc N, T ≤ ‖x‖ →
      |‖x‖ ^ ((N : ℝ) - α) * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f y) -
        TfcTf000.rieszConstant N α * (∫ y : Euc N, f y)| < ε := by
  intro ε hε
  let m := (N : ℝ) - α
  let c := TfcTf000.rieszConstant N α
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
    ((integrable_one_add_norm_rpow_neg hN hβ).const_mul C).mono' hfp_meas
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfp_nn y)]; exact hfp_bd y)
  have hfm_int : Integrable fm volume :=
    ((integrable_one_add_norm_rpow_neg hN hβ).const_mul C).mono' hfm_meas
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfm_nn y)]; exact hfm_bd y)
  have hm : 0 < m := sub_pos.mpr hαn
  have hmN : m < (N : ℝ) := sub_lt_self _ hα0
  obtain ⟨T, hT, hfar⟩ := TF022B.far_uniform hN hm hmN hβ hC c (ε / 2) (half_pos hε)
  refine ⟨T, hT, fun x hx => ?_⟩
  have hker_eq : ∀ z : Euc N, TfcTf000.rieszKernel N α z = if z = 0 then 0 else c * ‖z‖ ^ (-m) := by
    intro z
    unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
    simp only [c, m, neg_sub]
  have hp_est := hfar fp hfp_meas hfp_nn hfp_bd x hx
  have hm_est := hfar fm hfm_meas hfm_nn hfm_bd x hx
  have hp_int_x := integrable_riesz_mul_decay hN hα0 hαn hβ hC fp hfp_meas hfp_nn hfp_bd x
  have hm_int_x := integrable_riesz_mul_decay hN hα0 hαn hβ hC fm hfm_meas hfm_nn hfm_bd x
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
  simp_rw [← hker_eq] at hp_est hm_est
  rw [hconv_split, hf_int_split]
  have hdiff : ‖x‖ ^ m * ((∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) -
      (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y)) -
      c * ((∫ y : Euc N, fp y) - (∫ y : Euc N, fm y)) =
      (‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) - c * (∫ y : Euc N, fp y)) -
      (‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) - c * (∫ y : Euc N, fm y)) := by
    ring
  rw [hdiff]
  calc |(‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) - c * (∫ y : Euc N, fp y)) -
        (‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) - c * (∫ y : Euc N, fm y))|
      ≤ |‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fp y) - c * (∫ y : Euc N, fp y)| +
        |‖x‖ ^ m * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fm y) - c * (∫ y : Euc N, fm y)| :=
        abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hp_est hm_est
    _ = ε := add_halves ε

set_option maxHeartbeats 600000 in
theorem critical_hls_radial_nondegeneracy {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < (N : ℝ))
    (ψ : Euc N → ℝ) (hψ_cont : Continuous ψ)
    (hψ_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, ψ x = g ‖x‖)
    (hψ_bd : ∃ B : ℝ, ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |ψ x| ≤ B)
    (hψ_eq : ∀ x : Euc N,
      ψ x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (((N : ℝ) + α) / ((N : ℝ) - α) *
          (1 + ‖y‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-α) * ψ y)) :
    ∃ γ : ℝ, ∀ x : Euc N,
      ψ x = γ * (1 - ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) /
        (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2 + 1) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let m := (N : ℝ) - α
  have hm : 0 < m := sub_pos.mpr hαn
  let a₀ := CriticalScale.bubbleScale N α
  let c := TfcTf000.rieszConstant N α
  have hCgam_pos : 0 < Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  obtain ⟨g_rad, hg_rad⟩ := hψ_rad
  obtain ⟨B, hB⟩ := hψ_bd
  have hB_nn : 0 ≤ |B| := abs_nonneg B
  let f : Euc N → ℝ := fun y => ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * ψ y
  have hf_cont : Continuous f := by
    refine ((continuous_const.mul ?_).mul hψ_cont)
    exact (continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
      fun y => Or.inl (by dsimp; positivity)
  let κ : ℝ := min 1 (a₀ ^ (2 : ℕ))⁻¹
  have hκ_pos : 0 < κ := lt_min zero_lt_one (inv_pos.mpr (sq_pos_of_pos ha₀_pos))
  let C_f : ℝ := ((N : ℝ) + α) / m * κ ^ (-α) * |B| * (2 : ℝ) ^ (((N : ℝ) + α) / 2)
  have hCf_nn : 0 ≤ C_f := by positivity
  have hf_bd : ∀ y : Euc N, |f y| ≤ C_f * (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
    intro y
    have h1 : κ * (1 + ‖y‖ ^ (2 : ℕ)) ≤ 1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by
      have hκ1 : κ ≤ 1 := min_le_left _ _
      have hκ2 : κ ≤ (a₀ ^ (2 : ℕ))⁻¹ := min_le_right _ _
      rw [mul_add, mul_one, div_eq_mul_inv]
      exact add_le_add hκ1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hκ2 (sq_nonneg _))
    have hpow1 : (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) ≤
        κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) := by
      calc (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α)
          ≤ (κ * (1 + ‖y‖ ^ (2 : ℕ))) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hκ_pos (by positivity)) h1 (by linarith)
        _ = κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) :=
            Real.mul_rpow hκ_pos.le (by positivity)
    have hψ_le : |ψ y| ≤ |B| * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(m / 2)) := by
      have hBy := (hB y).trans (le_abs_self B)
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hBy
    have hsq_le : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) ≤
        (2 : ℝ) ^ (((N : ℝ) + α) / 2) * (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
      have h2y : (1 + ‖y‖) ^ (2 : ℕ) ≤ 2 * (1 + ‖y‖ ^ (2 : ℕ)) := by
        nlinarith [sq_nonneg (1 - ‖y‖)]
      have hstep : (2 * (1 + ‖y‖ ^ (2 : ℕ))) ^ (-(((N : ℝ) + α) / 2)) ≤
          ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2y (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hstep
      have hsimp : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) = (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
        rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hsimp, Real.rpow_neg (by norm_num), ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hstep
      linarith
    have hcombine : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(m / 2)) =
        (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; dsimp only [m]; ring
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (by linarith) hm),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    calc ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * |ψ y|
        ≤ ((N : ℝ) + α) / m * (κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α)) *
          (|B| * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(m / 2))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hψ_le (abs_nonneg _) (by positivity)
      _ = ((N : ℝ) + α) / m * κ ^ (-α) * |B| *
          ((1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(m / 2))) := by ring
      _ = ((N : ℝ) + α) / m * κ ^ (-α) * |B| * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) := by
          rw [hcombine]
      _ ≤ ((N : ℝ) + α) / m * κ ^ (-α) * |B| *
          ((2 : ℝ) ^ (((N : ℝ) + α) / 2) * (1 + ‖y‖) ^ (-((N : ℝ) + α))) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = C_f * (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by dsimp only [C_f]; ring
  have hfar_ψ := riesz_far_limit_signed hN hα0 hαn (by linarith : (N : ℝ) < (N : ℝ) + α) hCf_nn
    f hf_cont.aestronglyMeasurable hf_bd
  have hfar_ψ' : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ x : Euc N, T ≤ ‖x‖ →
      |‖x‖ ^ m * ψ x - c * ∫ y : Euc N, f y| < ε := by
    intro ε hε
    obtain ⟨T, hT, hfar⟩ := hfar_ψ ε hε
    refine ⟨T, hT, fun x hx => ?_⟩
    have := hfar x hx
    rwa [← hψ_eq x] at this
  let L_inf : ℝ := a₀ ^ (-m) * (c * ∫ y : Euc N, f y)
  let e₀ : Euc N := EuclideanSpace.single ⟨0, hNpos⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hfar_u : Tendsto (fun r : ℝ => (1 + r ^ (2 : ℕ)) ^ (m / 2) * ψ (a₀ • (r • e₀))) atTop (𝓝 L_inf) := by
    have h1 : Tendsto (fun r : ℝ => ((1 + r ^ (2 : ℕ)) / r ^ (2 : ℕ)) ^ (m / 2)) atTop (𝓝 1) := by
      have hfrac : Tendsto (fun r : ℝ => (1 + r ^ (2 : ℕ)) / r ^ (2 : ℕ)) atTop (𝓝 1) := by
        have hzero : Tendsto (fun r : ℝ => (1 : ℝ) / r ^ (2 : ℕ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hadd := hzero.add_const (1 : ℝ)
        rw [zero_add] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        field_simp [hr.ne']
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (m / 2) (Or.inl one_ne_zero)).tendsto.comp hfrac
    have h2 : Tendsto (fun r : ℝ => ‖a₀ • (r • e₀)‖ ^ m * ψ (a₀ • (r • e₀))) atTop (𝓝 (c * ∫ y : Euc N, f y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT, hfar⟩ := hfar_ψ' ε hε
      refine ⟨T / a₀ + 1, fun r hr => ?_⟩
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
      have hnorm_eq : ‖a₀ • (r • e₀)‖ = a₀ * r := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₀_pos.le, Real.norm_of_nonneg hr0.le, he₀, mul_one]
      rw [Real.dist_eq]
      refine hfar (a₀ • (r • e₀)) ?_
      rw [hnorm_eq]
      have hTle : T / a₀ ≤ r := by linarith
      exact (div_le_iff₀ ha₀_pos).mp hTle |>.trans_eq (mul_comm _ _)
    have hprod := (h1.mul (h2.const_mul (a₀ ^ (-m))))
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hnorm_eq : ‖a₀ • (r • e₀)‖ = a₀ * r := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₀_pos.le, Real.norm_of_nonneg hr.le, he₀, mul_one]
    rw [hnorm_eq, Real.mul_rpow ha₀_pos.le hr.le, Real.div_rpow (by positivity) (by positivity)]
    have hr2 : (r ^ (2 : ℕ)) ^ (m / 2) = r ^ m := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; ring
    rw [hr2]
    have ha_cancel : a₀ ^ (-m) * a₀ ^ m = 1 := by
      rw [← Real.rpow_add ha₀_pos, neg_add_cancel, Real.rpow_zero]
    have hrm_ne : r ^ m ≠ 0 := (Real.rpow_pos_of_pos hr m).ne'
    calc (1 + r ^ (2 : ℕ)) ^ (m / 2) / r ^ m * (a₀ ^ (-m) * (a₀ ^ m * r ^ m * ψ (a₀ • (r • e₀))))
        = (1 + r ^ (2 : ℕ)) ^ (m / 2) * (a₀ ^ (-m) * a₀ ^ m) * (r ^ m / r ^ m) * ψ (a₀ • (r • e₀)) := by ring
      _ = (1 + r ^ (2 : ℕ)) ^ (m / 2) * ψ (a₀ • (r • e₀)) := by rw [ha_cancel, div_self hrm_ne]; ring
  have hψ_ray_cont : Continuous (fun r : ℝ => ψ (a₀ • (r • e₀))) := by
    have hray : Continuous (fun r : ℝ => a₀ • (r • e₀)) := by fun_prop
    exact hψ_cont.comp hray
  let φ : ℝ → ℝ := fun t =>
    if t ≤ -1 then L_inf
    else (2 / (1 + t)) ^ (m / 2) * ψ (a₀ • (Real.sqrt (max ((1 - t) / (1 + t)) 0) • e₀))
  have hφ_cont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1) := by
    intro t₀ ht₀
    rcases eq_or_lt_of_le ht₀.1 with rfl | hgt
    · rw [ContinuousWithinAt, show φ (-1) = L_inf by simp [φ]]
      have hsqrt_top : Tendsto (fun t : ℝ => Real.sqrt ((1 - t) / (1 + t))) (𝓝[>] (-1 : ℝ)) atTop := by
        have hpos : Tendsto (fun t : ℝ => (1 : ℝ) + t) (𝓝[>] (-1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          have hadd : Tendsto (fun t : ℝ => (1 : ℝ) + t) (𝓝 (-1 : ℝ)) (𝓝 0) := by
            have h0 : (1 : ℝ) + (-1) = 0 := by norm_num
            rw [← h0]
            exact tendsto_const_nhds.add tendsto_id
          refine ⟨hadd.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          change (0 : ℝ) < 1 + t; linarith [Set.mem_Ioi.mp ht]
        have hinv : Tendsto (fun t : ℝ => (1 + t)⁻¹) (𝓝[>] (-1 : ℝ)) atTop :=
          tendsto_inv_nhdsGT_zero.comp hpos
        have hnum : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[>] (-1 : ℝ)) (𝓝 2) := by
          have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
          rw [← h2]
          exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
        have hdiv : Tendsto (fun t : ℝ => (1 - t) / (1 + t)) (𝓝[>] (-1 : ℝ)) atTop := by
          simp_rw [div_eq_mul_inv]
          exact Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hnum hinv
        exact Real.tendsto_sqrt_atTop.comp hdiv
      have hcomp := hfar_u.comp hsqrt_top
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_nhdsWithin_iff]
      have hev := (Metric.tendsto_nhds.mp hcomp) ε hε
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with t ht htIcc
      rcases eq_or_lt_of_le htIcc.1 with rfl | ht_gt
      · simp [φ, hε]
      · have h1 := ht (Set.mem_Ioi.mpr ht_gt)
        have hφ_eq : φ t = (1 + (Real.sqrt ((1 - t) / (1 + t))) ^ (2 : ℕ)) ^ (m / 2) *
            ψ (a₀ • (Real.sqrt ((1 - t) / (1 + t)) • e₀)) := by
          have hnotle : ¬ (t ≤ -1) := not_le.mpr ht_gt
          have hnn : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith [htIcc.2]) (by linarith)
          simp only [φ, hnotle, ↓reduceIte, max_eq_left hnn]
          rw [Real.sq_sqrt hnn]
          have h12 : 1 + (1 - t) / (1 + t) = 2 / (1 + t) := by
            have hden : (1 : ℝ) + t ≠ 0 := by linarith
            field_simp [hden]; ring
          rw [h12]
        rwa [hφ_eq]
    · have hcont_at : ContinuousAt (fun t : ℝ =>
          (2 / (1 + t)) ^ (m / 2) * ψ (a₀ • (Real.sqrt (max ((1 - t) / (1 + t)) 0) • e₀))) t₀ := by
        have hden : (1 : ℝ) + t₀ ≠ 0 := by linarith
        have hpos_div : (2 : ℝ) / (1 + t₀) ≠ 0 := div_ne_zero two_ne_zero hden
        have h1 : ContinuousAt (fun t : ℝ => (2 / (1 + t)) ^ (m / 2)) t₀ :=
          ((continuousAt_const.div (continuousAt_const.add continuousAt_id) hden).rpow_const (Or.inl hpos_div))
        have h2 : ContinuousAt (fun t : ℝ => Real.sqrt (max ((1 - t) / (1 + t)) 0)) t₀ :=
          Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_const.sub continuousAt_id).div
              (continuousAt_const.add continuousAt_id) hden).max continuousAt_const)
        have h3 : ContinuousAt (fun t : ℝ => ψ (a₀ • (Real.sqrt (max ((1 - t) / (1 + t)) 0) • e₀))) t₀ :=
          hψ_ray_cont.continuousAt.comp h2
        exact h1.mul h3
      have hev_eq : φ =ᶠ[𝓝 t₀] fun t : ℝ =>
          (2 / (1 + t)) ^ (m / 2) * ψ (a₀ • (Real.sqrt (max ((1 - t) / (1 + t)) 0) • e₀)) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        have hnotle : ¬ (t ≤ -1) := not_le.mpr (Set.mem_Ioi.mp ht)
        simp [φ, hnotle]
      exact (hcont_at.congr hev_eq.symm).continuousWithinAt
  let S := Metric.sphere (0 : Euc (N + 1)) 1
  let σ := (volume : Measure (Euc (N + 1))).toSphere
  let μ : Measure S := (σ Set.univ)⁻¹ • σ
  let β_s := m / 2
  let k1 : ℝ := β_s / ((N : ℝ) - β_s)
  let chord : S → S → ℝ := fun x y => if x = y then 0 else ‖(x : Euc (N + 1)) - (y : Euc (N + 1))‖ ^ (-m)
  let np : S := ⟨TfcRemark11SphereAux.northPole N, TfcRemark11SphereAux.northPole_mem_sphere⟩
  let sp : S := ⟨TfcRemark11SphereAux.southPole N, TfcRemark11SphereAux.southPole_mem_sphere⟩
  let L : ℝ := ∫ y : S, chord np y ∂μ
  let ωS : Euc N → S := fun u => ⟨TfcRemark11SphereAux.omegaFun N u, TfcRemark11SphereAux.omegaFun_mem_sphere u⟩
  have hωS_cont : Continuous ωS := TfcRemark11SphereAux.continuous_omegaFun.subtype_mk _
  let F : S → ℝ := fun y => φ ((y : Euc (N + 1)) (Fin.last N))
  have hlast_cont : Continuous (fun y : S => (y : Euc (N + 1)) (Fin.last N)) :=
    (EuclideanSpace.proj (Fin.last N)).continuous.comp continuous_subtype_val
  have hF_cont : Continuous F :=
    hφ_cont.comp_continuous hlast_cont fun y => by
      have h1 : |(y : Euc (N + 1)) (Fin.last N)| ≤ ‖(y : Euc (N + 1))‖ :=
        PiLp.norm_apply_le (y : Euc (N + 1)) (Fin.last N)
      have h2 : ‖(y : Euc (N + 1))‖ = 1 := by simp
      rw [h2] at h1; exact abs_le.mp h1
  have hF_omega : ∀ u : Euc N, F (ωS u) = (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) * ψ (a₀ • u) := by
    intro u
    have hlast : (ωS u : Euc (N + 1)) (Fin.last N) = (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ)) := by
      dsimp only [ωS]
      rw [TfcRemark11SphereAux.omegaFun_last, TfcRemark11SphereAux.OmegaFun]
      have hden : 1 + ‖u‖ ^ (2 : ℕ) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hgt : -1 < (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ)) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ (2 : ℕ))]
      linarith
    have h1plus : 1 + (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ)) = 2 / (1 + ‖u‖ ^ (2 : ℕ)) := by
      have hden : 1 + ‖u‖ ^ (2 : ℕ) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hratio : (1 - (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ))) /
        (1 + (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ))) = ‖u‖ ^ (2 : ℕ) := by
      have hden : 1 + ‖u‖ ^ (2 : ℕ) ≠ 0 := by positivity
      field_simp [hden]; ring
    have h2div : 2 / (1 + (1 - ‖u‖ ^ (2 : ℕ)) / (1 + ‖u‖ ^ (2 : ℕ))) = 1 + ‖u‖ ^ (2 : ℕ) := by
      rw [h1plus]; field_simp
    have hrad_eq : ψ (a₀ • (‖u‖ • e₀)) = ψ (a₀ • u) := by
      rw [hg_rad, hg_rad]
      congr 1
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u), he₀, mul_one]
    dsimp only [F, φ]
    simp only [hlast, not_le.mpr hgt, ↓reduceIte, h2div, hratio, max_eq_left (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg u), hrad_eq]
  have hR := Conjectures.Tfc.Remark11SphereTransport N α hNpos hα0 hαn
  dsimp only at hR
  obtain ⟨_, _, _, _, hspec, _⟩ := hR
  obtain ⟨hL_pos, _⟩ := hspec np
  have hσ_ne_zero : σ Set.univ ≠ 0 := by
    intro h0
    have hL0 : L = 0 := by simp [L, μ, h0]
    linarith
  have hσ_pos : 0 < (σ Set.univ).toReal := ENNReal.toReal_pos hσ_ne_zero (measure_ne_top σ Set.univ)
  have hmap := TfcRemark11SphereAux.map_omegaFun_withDensity_eq_toSphere hNpos
    (fun u => TfcRemark11SphereAux.omegaFun_mem_sphere u)
  have hpullback : ∀ (G : S → ℝ), Continuous G → ∀ u : Euc N,
      ∫ y : S, chord (ωS u) y * G y ∂σ =
        (2 : ℝ) ^ α * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
          ∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * G (ωS v) ∂volume := by
    intro G hG_cont u
    have hchord_u_meas : Measurable (fun y : S => chord (ωS u) y * G y) := by
      have hs_meas : MeasurableSet {y : S | ωS u = y} := by
        rw [show {y : S | ωS u = y} = {ωS u} by ext y; simp [eq_comm]]
        exact isClosed_singleton.measurableSet
      have h1 : Measurable (fun y : S => chord (ωS u) y) :=
        Measurable.ite hs_meas measurable_const
          ((continuous_const.sub continuous_subtype_val).norm.measurable.pow_const (-m))
      exact h1.mul hG_cont.measurable
    dsimp only [σ]
    rw [← hmap, integral_map hωS_cont.measurable.aemeasurable hchord_u_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        ((TfcRemark11SphereAux.continuous_OmegaFun.measurable.pow_const N).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pow_nonneg (TfcRemark11SphereAux.OmegaFun_pos v).le N), smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp [chord]
    · have hne_S : ωS u ≠ ωS v := fun h => huv (TfcRemark11SphereAux.omegaFun_injective (congrArg Subtype.val h))
      have hdist_sq := TfcRemark11SphereAux.dist_sq_omegaFun u v
      have hΩu := TfcRemark11SphereAux.OmegaFun_pos u
      have hΩv := TfcRemark11SphereAux.OmegaFun_pos v
      have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      have hdist : ‖(ωS u : Euc (N + 1)) - (ωS v : Euc (N + 1))‖ =
          (TfcRemark11SphereAux.OmegaFun N u) ^ ((1 : ℝ) / 2) *
          (TfcRemark11SphereAux.OmegaFun N v) ^ ((1 : ℝ) / 2) * ‖u - v‖ := by
        have hsq : ‖(ωS u : Euc (N + 1)) - (ωS v : Euc (N + 1))‖ ^ (2 : ℕ) =
            ((TfcRemark11SphereAux.OmegaFun N u) ^ ((1 : ℝ) / 2) *
            (TfcRemark11SphereAux.OmegaFun N v) ^ ((1 : ℝ) / 2) * ‖u - v‖) ^ (2 : ℕ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hΩu.le,
            ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hΩv.le]
          norm_num
          simpa only [ωS] using hdist_sq
        have hnn1 : 0 ≤ ‖(ωS u : Euc (N + 1)) - (ωS v : Euc (N + 1))‖ := norm_nonneg _
        have hnn2 : 0 ≤ (TfcRemark11SphereAux.OmegaFun N u) ^ ((1 : ℝ) / 2) *
            (TfcRemark11SphereAux.OmegaFun N v) ^ ((1 : ℝ) / 2) * ‖u - v‖ := by positivity
        nlinarith [sq_nonneg (‖(ωS u : Euc (N + 1)) - (ωS v : Euc (N + 1))‖ -
          ((TfcRemark11SphereAux.OmegaFun N u) ^ ((1 : ℝ) / 2) *
            (TfcRemark11SphereAux.OmegaFun N v) ^ ((1 : ℝ) / 2) * ‖u - v‖))]
      simp only [chord, hne_S, huv, ↓reduceIte]
      rw [hdist, Real.mul_rpow (by positivity) huv_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hΩu.le, ← Real.rpow_mul hΩv.le]
      have h12 : (1 : ℝ) / 2 * (-m) = -(m / 2) := by ring
      rw [h12]
      have hΩu_pow : (TfcRemark11SphereAux.OmegaFun N u) ^ (-(m / 2)) =
          (2 : ℝ) ^ (-(m / 2)) * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) := by
        dsimp only [TfcRemark11SphereAux.OmegaFun]
        rw [Real.div_rpow (by norm_num) (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖u‖ ^ (2 : ℕ)), div_inv_eq_mul]
      have hΩv_pow : (TfcRemark11SphereAux.OmegaFun N v) ^ N *
          (TfcRemark11SphereAux.OmegaFun N v) ^ (-(m / 2)) =
          (2 : ℝ) ^ (((N : ℝ) + α) / 2) * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) := by
        rw [← Real.rpow_natCast _ N, ← Real.rpow_add hΩv]
        have hexp : (N : ℝ) + -(m / 2) = ((N : ℝ) + α) / 2 := by dsimp only [m]; ring
        rw [hexp]
        dsimp only [TfcRemark11SphereAux.OmegaFun]
        rw [Real.div_rpow (by norm_num) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
      have h2_pow : (2 : ℝ) ^ (-(m / 2)) * (2 : ℝ) ^ (((N : ℝ) + α) / 2) = (2 : ℝ) ^ α := by
        rw [← Real.rpow_add two_pos]
        congr 1; dsimp only [m]; ring
      calc (TfcRemark11SphereAux.OmegaFun N v) ^ N *
            ((TfcRemark11SphereAux.OmegaFun N u) ^ (-(m / 2)) *
              (TfcRemark11SphereAux.OmegaFun N v) ^ (-(m / 2)) * ‖u - v‖ ^ (-m) * G (ωS v))
          = (TfcRemark11SphereAux.OmegaFun N u) ^ (-(m / 2)) *
            ((TfcRemark11SphereAux.OmegaFun N v) ^ N * (TfcRemark11SphereAux.OmegaFun N v) ^ (-(m / 2))) *
            ‖u - v‖ ^ (-m) * G (ωS v) := by ring
        _ = ((2 : ℝ) ^ (-(m / 2)) * (2 : ℝ) ^ (((N : ℝ) + α) / 2)) * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
            (‖u - v‖ ^ (-m) * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * G (ωS v)) := by
            rw [hΩu_pow, hΩv_pow]; ring
        _ = (2 : ℝ) ^ α * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
            (‖u - v‖ ^ (-m) * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * G (ωS v)) := by
            rw [h2_pow]
  have hcal : c * ((σ Set.univ).toReal * L) = (2 : ℝ) ^ α * a₀ ^ (-α) := by
    have h1 := hpullback (fun _ => (1 : ℝ)) continuous_const 0
    have hω0 : ωS 0 = np := Subtype.ext TfcRemark11SphereAux.omegaFun_zero
    rw [hω0] at h1
    simp only [mul_one, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.one_rpow] at h1
    have hL_σ : ∫ y : S, chord np y ∂σ = (σ Set.univ).toReal * L := by
      dsimp only [L, μ]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, mul_inv_cancel_left₀ hσ_pos.ne']
    rw [hL_σ] at h1
    have hbub := CriticalScale.bubble_origin hN hα0 hαn zero_lt_one
    have hbub_lhs : TfcTf000.SmallSetInteraction.densityPotential N α (fun x => (1 + ‖x‖ ^ (2 : ℕ) / (1 : ℝ) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2)) 0 =
        c * ∫ v : Euc N, (if (0 : Euc N) = v then (0 : ℝ) else ‖(0 : Euc N) - v‖ ^ (-m)) *
          (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) ∂volume := by
      unfold TfcTf000.SmallSetInteraction.densityPotential TfcTf000.lebesgue
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have heq_exp : -((N : ℝ) + α) / 2 = -(((N : ℝ) + α) / 2) := by ring
      have heq_sub : α - (N : ℝ) = -m := by dsimp only [m]; ring
      by_cases hv : (0 : Euc N) = v
      · subst hv; simp [TfcTf000.rieszKernel, TfcTf000.rieszKernelWithOrigin]
      · have hne : (0 : Euc N) - v ≠ 0 := sub_ne_zero.mpr hv
        simp only [hv, ↓reduceIte, one_pow, div_one, heq_exp]
        rw [TfcTf000.rieszKernel_eq_of_ne_zero N α hne, heq_sub]
        dsimp only [c]; ring
    have ha_inv : a₀ ^ (-α) = Real.Gamma (((N : ℝ) - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) := by
      dsimp only [a₀, CriticalScale.bubbleScale]
      rw [← Real.rpow_mul hCgam_pos.le]
      have hmul : -1 / α * -α = 1 := by field_simp [hα0.ne']
      rw [hmul, Real.rpow_one]
    rw [hbub_lhs, Real.one_rpow, one_mul, ← ha_inv] at hbub
    calc c * ((σ Set.univ).toReal * L)
        = c * ((2 : ℝ) ^ α * ∫ v : Euc N, (if (0 : Euc N) = v then (0 : ℝ) else ‖(0 : Euc N) - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) ∂volume) := by rw [h1]
      _ = (2 : ℝ) ^ α * (c * ∫ v : Euc N, (if (0 : Euc N) = v then (0 : ℝ) else ‖(0 : Euc N) - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) ∂volume) := by ring
      _ = (2 : ℝ) ^ α * a₀ ^ (-α) := by rw [hbub]
  have heig_omega : ∀ u : Euc N, (∫ y : S, chord (ωS u) y * F y ∂μ) / L = k1 * F (ωS u) := by
    intro u
    have hpF := hpullback F hF_cont u
    have hcov : ψ (a₀ • u) = a₀ ^ α * (((N : ℝ) + α) / m) * c *
        ∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
          (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * F (ωS v) ∂volume := by
      rw [hψ_eq (a₀ • u)]
      have hmap_a : Measure.map (fun v : Euc N => a₀ • v) (volume : Measure (Euc N)) =
          ENNReal.ofReal |(a₀ ^ N)⁻¹| • (volume : Measure (Euc N)) := by
        simpa [Euc, inv_pow] using Measure.map_addHaar_smul (volume : Measure (Euc N)) ha₀_pos.ne'
      have hmeas_g : AEStronglyMeasurable (fun y : Euc N => TfcTf000.rieszKernel N α (a₀ • u - y) * f y) volume := by
        have hk : Measurable (fun z : Euc N => TfcTf000.rieszKernel N α z) := by
          unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
          exact Measurable.ite isClosed_singleton.measurableSet measurable_const
            (measurable_const.mul (continuous_norm.measurable.pow_const (α - (N : ℝ))))
        exact (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf_cont.aestronglyMeasurable
      have hinv : ∫ y : Euc N, TfcTf000.rieszKernel N α (a₀ • u - y) * f y =
          a₀ ^ N * ∫ v : Euc N, TfcTf000.rieszKernel N α (a₀ • u - a₀ • v) * f (a₀ • v) := by
        have h1 := integral_map (μ := (volume : Measure (Euc N))) (φ := fun v : Euc N => a₀ • v)
          (by fun_prop : Measurable (fun v : Euc N => a₀ • v)).aemeasurable
          (by rw [hmap_a]; exact hmeas_g.smul_measure _)
        rw [hmap_a, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
          abs_of_pos (inv_pos.mpr (pow_pos ha₀_pos N)), smul_eq_mul] at h1
        calc ∫ y : Euc N, TfcTf000.rieszKernel N α (a₀ • u - y) * f y
            = a₀ ^ N * ((a₀ ^ N)⁻¹ * ∫ y : Euc N, TfcTf000.rieszKernel N α (a₀ • u - y) * f y) := by
              rw [mul_inv_cancel_left₀ (pow_ne_zero N ha₀_pos.ne')]
          _ = a₀ ^ N * ∫ v : Euc N, TfcTf000.rieszKernel N α (a₀ • u - a₀ • v) * f (a₀ • v) := by rw [h1]
      rw [hinv, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      by_cases huv : u = v
      · subst huv; simp [TfcTf000.rieszKernel, TfcTf000.rieszKernelWithOrigin]
      · have hne : a₀ • u - a₀ • v ≠ 0 := by
          rw [← smul_sub]; exact smul_ne_zero ha₀_pos.ne' (sub_ne_zero.mpr huv)
        rw [TfcTf000.rieszKernel_eq_of_ne_zero N α hne, ← smul_sub, norm_smul,
          Real.norm_of_nonneg ha₀_pos.le, Real.mul_rpow ha₀_pos.le (norm_nonneg _)]
        simp only [huv, ↓reduceIte, f]
        rw [hF_omega v, norm_smul, Real.norm_of_nonneg ha₀_pos.le, mul_pow,
          mul_div_cancel_left₀ _ (sq_pos_of_pos ha₀_pos).ne']
        have hpow_a : a₀ ^ N * a₀ ^ (α - (N : ℝ)) = a₀ ^ α := by
          rw [← Real.rpow_natCast a₀ N, ← Real.rpow_add ha₀_pos]; congr 1; ring
        have hpow_v : (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (m / 2) = (1 + ‖v‖ ^ (2 : ℕ)) ^ (-α) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [m]; ring
        have heq_sub : α - (N : ℝ) = -m := by dsimp only [m]; ring
        rw [heq_sub] at hpow_a ⊢
        calc a₀ ^ N * (c * (a₀ ^ (-m) * ‖u - v‖ ^ (-m)) *
              (((N : ℝ) + α) / m * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-α) * ψ (a₀ • v)))
            = (a₀ ^ N * a₀ ^ (-m)) * (((N : ℝ) + α) / m) * c *
              (‖u - v‖ ^ (-m) * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-α) * ψ (a₀ • v)) := by ring
          _ = a₀ ^ α * (((N : ℝ) + α) / m) * c *
              (‖u - v‖ ^ (-m) * ((1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) *
                (1 + ‖v‖ ^ (2 : ℕ)) ^ (m / 2)) * ψ (a₀ • v)) := by rw [hpow_a, hpow_v]
          _ = a₀ ^ α * (((N : ℝ) + α) / m) * c *
              (‖u - v‖ ^ (-m) * (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) *
                ((1 + ‖v‖ ^ (2 : ℕ)) ^ (m / 2) * ψ (a₀ • v))) := by ring
    have hμ_eq : (∫ y : S, chord (ωS u) y * F y ∂μ) / L =
        (∫ y : S, chord (ωS u) y * F y ∂σ) / ((σ Set.univ).toReal * L) := by
      dsimp only [μ]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, div_div]
    rw [hμ_eq, hpF, hF_omega u, hcov]
    have hk1_val : k1 = m / ((N : ℝ) + α) := by
      dsimp only [k1, β_s, m]
      have hden : (N : ℝ) - ((N : ℝ) - α) / 2 = ((N : ℝ) + α) / 2 := by ring
      rw [hden]; field_simp
    rw [hk1_val]
    have ha_prod : a₀ ^ α * a₀ ^ (-α) = 1 := by
      rw [← Real.rpow_add ha₀_pos, add_neg_cancel, Real.rpow_zero]
    have hden_ne : (σ Set.univ).toReal * L ≠ 0 := mul_ne_zero hσ_pos.ne' hL_pos.ne'
    have h2_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
    have hNa_ne : (N : ℝ) + α ≠ 0 := by linarith
    have hcal_div : (2 : ℝ) ^ α / ((σ Set.univ).toReal * L) = c * a₀ ^ α := by
      rw [div_eq_iff hden_ne]
      calc (2 : ℝ) ^ α = (2 : ℝ) ^ α * (a₀ ^ (-α) * a₀ ^ α) := by rw [mul_comm (a₀ ^ (-α)), ha_prod, mul_one]
        _ = ((2 : ℝ) ^ α * a₀ ^ (-α)) * a₀ ^ α := by ring
        _ = (c * ((σ Set.univ).toReal * L)) * a₀ ^ α := by rw [hcal]
        _ = c * a₀ ^ α * ((σ Set.univ).toReal * L) := by ring
    calc (2 : ℝ) ^ α * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
          (∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * F (ωS v) ∂volume) /
          ((σ Set.univ).toReal * L)
        = ((2 : ℝ) ^ α / ((σ Set.univ).toReal * L)) * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
          (∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * F (ωS v) ∂volume) := by ring
      _ = (c * a₀ ^ α) * (1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
          (∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
            (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * F (ωS v) ∂volume) := by rw [hcal_div]
      _ = m / ((N : ℝ) + α) * ((1 + ‖u‖ ^ (2 : ℕ)) ^ (m / 2) *
          (a₀ ^ α * (((N : ℝ) + α) / m) * c *
            ∫ v : Euc N, (if u = v then (0 : ℝ) else ‖u - v‖ ^ (-m)) *
              (1 + ‖v‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) * F (ωS v) ∂volume)) := by
          field_simp [hm.ne', hNa_ne]
  have heig_ae : ∀ᵐ x : S ∂μ, (∫ y : S, chord x y * F y ∂μ) / L = k1 * F x := by
    have hsp_zero : μ {sp} = 0 := by
      dsimp only [μ, σ]
      rw [smul_apply, TfcRemark11SphereAux.toSphere_singleton_zero hNpos sp, smul_zero]
    have hae_ne : ∀ᵐ x : S ∂μ, x ≠ sp := by
      rw [ae_iff, show {x : S | ¬ x ≠ sp} = {sp} by ext x; simp]
      exact hsp_zero
    filter_upwards [hae_ne] with x hx
    have hmem : (x : Euc (N + 1)) ∈ Set.range (TfcRemark11SphereAux.omegaFun N) := by
      rw [TfcRemark11SphereAux.range_omegaFun]
      exact ⟨x.2, fun h => hx (Subtype.ext h)⟩
    rcases hmem with ⟨u, hu⟩
    have hx_eq : ωS u = x := Subtype.ext hu
    rw [← hx_eq]
    exact heig_omega u
  obtain ⟨γ, hγ⟩ := sphere_zonal_eigenspace_one hNpos hα0 hαn F hF_cont φ hφ_cont (fun _ => rfl) heig_ae
  refine ⟨γ, fun x => ?_⟩
  let u : Euc N := a₀⁻¹ • x
  have hu_norm : ‖u‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀_pos.le), mul_pow, inv_pow, inv_mul_eq_div]
  have hau : a₀ • u = x := smul_inv_smul₀ ha₀_pos.ne' x
  have h1 := hγ (ωS u)
  rw [hF_omega u, hau] at h1
  have hlast_u : (ωS u : Euc (N + 1)) (Fin.last N) =
      (1 - ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    dsimp only [ωS]
    rw [TfcRemark11SphereAux.omegaFun_last, TfcRemark11SphereAux.OmegaFun, hu_norm]
    have hden : 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [hlast_u, hu_norm] at h1
  have hpos_br : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
  have hpow_add : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) =
      (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
    rw [Real.rpow_add hpos_br, Real.rpow_one]
  rw [hpow_add]
  have hpos1 : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos_br _).ne'
  rw [eq_div_iff (mul_ne_zero hpos1 hpos_br.ne')]
  have hmul := congrArg (fun z => z * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) h1
  dsimp only at hmul
  rw [mul_div_assoc', div_mul_cancel₀ _ hpos_br.ne'] at hmul
  linarith

end TfcTf023

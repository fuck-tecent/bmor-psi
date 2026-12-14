import Conjectures.Tfc.Tf034.Case2Defs
import Conjectures.Tfc.Tf023.RieszEstimates
import Conjectures.Tfc.Tf023.WeightedAscoli
import Conjectures.Tfc.Tf023.IdentifyMode
import Conjectures.Tfc.Tf023.LimitData

open MeasureTheory Set Filter TF022Prior
open scoped Topology

noncomputable section

namespace Tf034Case2

set_option maxHeartbeats 800000 in
theorem extract_joint_weighted_limit
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (D : JointAlignedData N α p q u₁ u₂) :
    Nonempty (JointWeightedLimit N α p q u₁ u₂ D) := by
  let r₀ : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let m : ℝ := (N : ℝ) - α
  let a₀ : ℝ := bubbleScale N α
  let c : ℝ := TfcTf000.rieszConstant N α
  let v₀ : Euc N → ℝ := bubbleV N α
  let w₀ : Euc N → ℝ := bubbleW N α
  let e₁ : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hr₀_gt2 : 2 < r₀ := by
    dsimp only [r₀]
    rw [lt_div_iff₀ hNa_pos]
    linarith
  have hr₀_lt4 : r₀ < 4 := by
    dsimp only [r₀]
    rw [div_lt_iff₀ hNa_pos]
    linarith
  have hr₀_sub_2 : 0 < r₀ - 2 := sub_pos.mpr hr₀_gt2
  have h4_sub_r₀ : 0 < 4 - r₀ := sub_pos.mpr hr₀_lt4
  have hpr : ∀ j, p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := fun j => by
    rw [lt_div_iff₀ hNa_pos]
    nlinarith [hp j]
  have hpq : ∀ j, p j < q j := fun j => (hpr j).trans (hq j)
  have hq_gt_r₀ : ∀ j, r₀ < q j := fun j => by
    have h1 : r₀ < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
      dsimp only [r₀]
      exact div_lt_div_of_pos_right (by nlinarith [hp j]) hNa_pos
    exact h1.trans (hq j)
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  -- Shorthands for the aligned sequences
  let M₁ : ℕ → ℝ := fun j => essSup (u₁ j) volume
  let ℓ₁ : ℕ → ℝ := fun j => (M₁ j) ^ ((q j - 2 * p j) / α)
  let lam : ℕ → ℝ := fun j => D.R₂ j / D.R₁ j
  let ρ : ℕ → ℝ := fun j => D.R₁ j / ℓ₁ j
  let μ : ℕ → ℝ := fun j => (M₁ j) ^ (2 - q j)
  let w₁ : ℕ → Euc N → ℝ := fun j y => D.v₁ j (ℓ₁ j • y) / M₁ j
  let w₂ : ℕ → Euc N → ℝ := fun j y => D.v₂ j ((lam j * ℓ₁ j) • y) / M₁ j
  let V₁ : ℕ → Euc N → ℝ := fun j y => TfcTf000.potential ⟨N, α, p j, q j⟩ (w₁ j) y
  let V₂ : ℕ → Euc N → ℝ := fun j y => TfcTf000.potential ⟨N, α, p j, q j⟩ (w₂ j) y
  let Φ₁ : ℕ → Euc N → ℝ := V₁
  let Φ₂ : ℕ → Euc N → ℝ := fun j y => (lam j) ^ α * V₂ j y
  let ΔΦ : ℕ → Euc N → ℝ := fun j y => Φ₁ j y - Φ₂ j y
  have hlam_pos : ∀ j, 0 < lam j := fun j => div_pos (D.hW₂ j).2.2.2.1 (D.hW₁ j).2.2.2.1
  have hℓ₁_pos : ∀ j, 0 < ℓ₁ j := fun j => Real.rpow_pos_of_pos (D.hM₁_pos j) _
  have hρ_pos : ∀ j, 0 < ρ j := fun j => div_pos (D.hW₁ j).2.2.2.1 (hℓ₁_pos j)
  have hμ_pos : ∀ j, 0 < μ j := fun j => Real.rpow_pos_of_pos (D.hM₁_pos j) _
  have hμ_lim : Tendsto μ atTop (𝓝 0) := by
    have h1 : ∀ᶠ j in atTop, μ j ≤ (M₁ j) ^ (2 - r₀) := by
      filter_upwards [D.hM₁_top.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
      exact Real.rpow_le_rpow_of_exponent_le hj (by linarith [hq_gt_r₀ j])
    have h2 : Tendsto (fun j => (M₁ j) ^ (2 - r₀)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hr₀_sub_2).comp D.hM₁_top |>.congr fun j => by
        dsimp only [Function.comp_def]; congr 1; ring
    exact squeeze_zero' (Eventually.of_forall fun j => (hμ_pos j).le) h1 h2
  have hw₁_nn : ∀ j x, 0 ≤ w₁ j x := fun j x => by
    refine div_nonneg ?_ (D.hM₁_pos j).le
    rcases lt_or_ge ‖ℓ₁ j • x‖ (D.R₁ j) with h | h
    · exact ((D.hW₁ j).2.2.2.2.1 _ h).le
    · rw [(D.hW₁ j).2.2.2.2.2.1 _ h]
  have hw₂_nn : ∀ j x, 0 ≤ w₂ j x := fun j x => by
    refine div_nonneg ?_ (D.hM₁_pos j).le
    rcases lt_or_ge ‖(lam j * ℓ₁ j) • x‖ (D.R₂ j) with h | h
    · exact ((D.hW₂ j).2.2.2.2.1 _ h).le
    · rw [(D.hW₂ j).2.2.2.2.2.1 _ h]
  have hw₁_meas : ∀ j, AEStronglyMeasurable (w₁ j) volume := fun j =>
    ((((D.hW₁ j).2.2.2.2.2.2.1.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (hℓ₁_pos j).ne')).aemeasurable.div_const (M₁ j)).aestronglyMeasurable)
  have hw₂_meas : ∀ j, AEStronglyMeasurable (w₂ j) volume := fun j =>
    ((((D.hW₂ j).2.2.2.2.2.2.1.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (mul_pos (hlam_pos j) (hℓ₁_pos j)).ne')).aemeasurable.div_const (M₁ j)).aestronglyMeasurable)
  -- Unpack uniform decay envelope from D.hdecay
  obtain ⟨β, C_dec, hβ_gtN, hC_dec, hdec_ev⟩ := D.hdecay
  have hβ_pos : 0 < β := hNpos.trans hβ_gtN
  -- Choose fixed decay exponent γ₀ > N for W_j * h_j
  let γ₀ : ℝ := (N : ℝ) + α * m / (2 * ((N : ℝ) + α))
  have hγ₀_gtN : (N : ℝ) < γ₀ := by
    dsimp only [γ₀]
    linarith [div_pos (mul_pos hα0 hm_pos) (mul_pos two_pos hNa_pos)]
  have hγ_lim_gt : γ₀ < β * (4 - r₀) / 2 + m := by
    have h1 : (4 - r₀) / 2 = 2 * α / ((N : ℝ) + α) := by
      dsimp only [r₀]; field_simp [hNa_pos.ne']; ring
    have h2 : (N : ℝ) * (2 * α / ((N : ℝ) + α)) + m = (N : ℝ) + α * m / ((N : ℝ) + α) := by
      dsimp only [m]; field_simp [hNa_pos.ne']; ring
    have h3 : (N : ℝ) * (2 * α / ((N : ℝ) + α)) < β * (2 * α / ((N : ℝ) + α)) :=
      mul_lt_mul_of_pos_right hβ_gtN (by positivity)
    rw [mul_div_assoc, h1]
    dsimp only [γ₀]
    have h4 : 0 < α * m / ((N : ℝ) + α) := div_pos (mul_pos hα0 hm_pos) hNa_pos
    have hhalf : α * m / (2 * ((N : ℝ) + α)) = (α * m / ((N : ℝ) + α)) / 2 := by field_simp [hNa_pos.ne']
    linarith
  have h2pq_lim : Tendsto (fun j => 2 * p j - q j) atTop (𝓝 (4 - r₀)) := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using (hp_lim.const_mul 2).sub hq_lim
  have hγ_seq_lim : Tendsto (fun j => β * (2 * p j - q j) / p j + m) atTop (𝓝 (β * (4 - r₀) / 2 + m)) :=
    ((h2pq_lim.const_mul β).div hp_lim two_ne_zero).add tendsto_const_nhds
  -- Uniform upper bound on the Cauchy-MVT coefficient as p_j -> 2 and q_j -> r₀
  let C_W : ℝ := 2 * r₀ / ((r₀ - 2) * (r₀ - 2)) + 1
  have hC_W : 0 < C_W := by
    dsimp only [C_W]
    have hr₀_pos : 0 < r₀ := lt_trans zero_lt_two hr₀_gt2
    positivity
  have hcoeff_lim : Tendsto (fun j => p j * q j / ((q j - 2) * (q j - p j))) atTop
      (𝓝 (2 * r₀ / ((r₀ - 2) * (r₀ - 2)))) := by
    have hnum : Tendsto (fun j => p j * q j) atTop (𝓝 (2 * r₀)) := hp_lim.mul hq_lim
    have hden : Tendsto (fun j => (q j - 2) * (q j - p j)) atTop (𝓝 ((r₀ - 2) * (r₀ - 2))) :=
      (hq_lim.sub tendsto_const_nhds).mul (hq_lim.sub hp_lim)
    exact hnum.div hden (mul_ne_zero hr₀_sub_2.ne' hr₀_sub_2.ne')
  -- Define explicit measurable Cauchy-MVT weight W_j y
  let W : ℕ → Euc N → ℝ := fun j y =>
    if 0 < ‖y‖ ∧ ‖y‖ < ρ j then
      if ΔΦ j y = 0 then
        p j * (w₁ j y) ^ (2 * p j - 2) / ((q j - p j) * (w₁ j y) ^ (q j - 2) - (p j - 2) * μ j)
      else
        ((w₁ j y) ^ (p j) - (w₂ j y) ^ (p j)) / ΔΦ j y
    else 0
  -- Choose threshold index j₀ so all uniform estimates hold for all j ≥ j₀
  have hEv_all : ∀ᶠ j in atTop,
      (∀ x : Euc N, (w₁ j x) ^ (p j) ≤ C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
        (w₂ j x) ^ (p j) ≤ C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β / 2) ∧
        Φ₁ j x ≤ C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ∧
        Φ₂ j x ≤ C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) ∧
      0 < 2 * p j - q j ∧
      p j * q j / ((q j - 2) * (q j - p j)) ≤ C_W ∧
      γ₀ ≤ β * (2 * p j - q j) / p j + m := by
    exact hdec_ev.and ((h2pq_lim.eventually (Ioi_mem_nhds h4_sub_r₀)).and
      ((hcoeff_lim.eventually (Iio_mem_nhds (by dsimp only [C_W]; linarith)) |>.mono fun _ h => h.le).and
      (hγ_seq_lim.eventually (Ioi_mem_nhds hγ_lim_gt) |>.mono fun _ h => h.le)))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hEv_all
  -- Define normalization s_raw and normalized (h_seq, β_seq) for j ≥ j₀
  let s_raw : ℕ → ℝ := fun j => (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x|) + |1 - (lam j) ^ α|
  have hΦ_bdd : ∀ j ≥ j₀, BddAbove (Set.range fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x|) := by
    intro j hj
    refine ⟨2 * C_dec, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := (hj₀ j hj).1 x
    have hΦ₁_nn : 0 ≤ Φ₁ j x := by
      unfold Φ₁ V₁ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      refine integral_nonneg fun y => mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    have hΦ₂_nn : 0 ≤ Φ₂ j x := by
      refine mul_nonneg (Real.rpow_nonneg (hlam_pos j).le α) ?_
      unfold V₂ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      refine integral_nonneg fun y => mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    have hdiff_le : |ΔΦ j x| ≤ 2 * C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
      dsimp only [ΔΦ]
      have h1_le := h1.2.2.1
      have h2_le := h1.2.2.2
      rw [abs_le]
      constructor <;> linarith
    calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x|
        ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (2 * C_dec * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = 2 * C_dec * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) := by ring
      _ = 2 * C_dec := by
          rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hs_raw_pos : ∀ j ≥ j₀, 0 < s_raw j := by
    intro j hj
    have hsup_nn : 0 ≤ ⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x| :=
      le_ciSup_of_le (hΦ_bdd j hj) 0 (by positivity)
    have hnn : 0 ≤ s_raw j := add_nonneg hsup_nn (abs_nonneg _)
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    have hsup0 : (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x|) = 0 := by
      linarith [abs_nonneg (1 - (lam j) ^ α)]
    have habs0 : |1 - (lam j) ^ α| = 0 := by linarith
    have hlam1 : lam j = 1 := by
      have h1 : (lam j) ^ α = 1 := by linarith [abs_eq_zero.mp habs0]
      have h2 := congrArg (fun t : ℝ => t ^ α⁻¹) h1
      rw [← Real.rpow_mul (hlam_pos j).le, mul_inv_cancel₀ hα0.ne', Real.rpow_one, Real.one_rpow] at h2
      exact h2
    have hΦ_eq : ∀ x : Euc N, Φ₁ j x = Φ₂ j x := fun x => by
      have hle : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x| ≤ 0 := by
        rw [← hsup0]; exact le_ciSup (hΦ_bdd j hj) x
      have h0' : |ΔΦ j x| = 0 := by
        have hpos : 0 < (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) := by positivity
        nlinarith [abs_nonneg (ΔΦ j x)]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0')
    exact D.h_nontriv j ⟨hlam1, hΦ_eq⟩
  let h_seq : ℕ → Euc N → ℝ := fun j x => ΔΦ j x / s_raw j
  let β_seq : ℕ → ℝ := fun j => (1 - (lam j) ^ α) / s_raw j
  have hnorm_sum_one : ∀ j ≥ j₀,
      (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x|) + |β_seq j| = 1 := by
    intro j hj
    have hs := hs_raw_pos j hj
    have hsup_eq : (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x|) =
        (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ΔΦ j x|) / s_raw j := by
      have hbdd_h : BddAbove (Set.range fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x|) := by
        obtain ⟨M, hM⟩ := hΦ_bdd j hj
        refine ⟨M / s_raw j, ?_⟩
        rintro _ ⟨y, rfl⟩
        dsimp only [h_seq]
        rw [abs_div, abs_of_pos hs, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hM ⟨y, rfl⟩) hs.le
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun x => ?_
        dsimp only [h_seq]
        rw [abs_div, abs_of_pos hs, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_ciSup (hΦ_bdd j hj) x) hs.le
      · rw [div_le_iff₀ hs]
        refine ciSup_le fun x => ?_
        have hle := le_ciSup hbdd_h x
        have hmul := mul_le_mul_of_nonneg_right hle hs.le
        dsimp only [h_seq] at hmul
        rw [abs_div, abs_of_pos hs, ← mul_div_assoc, div_mul_cancel₀ _ hs.ne'] at hmul
        exact hmul
    rw [hsup_eq]
    dsimp only [β_seq]
    rw [abs_div, abs_of_pos hs, ← add_div]
    exact div_self hs.ne'
  have hh_bd : ∀ j ≥ j₀, ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x| ≤ 1 := by
    intro j hj x
    have h1 := hnorm_sum_one j hj
    have hle : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x| ≤
        ⨆ y : Euc N, (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j y| := by
      refine le_ciSup (f := fun y : Euc N => (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j y|) ?_ x
      obtain ⟨M, hM⟩ := hΦ_bdd j hj
      refine ⟨M / s_raw j, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [h_seq]
      rw [abs_div, abs_of_pos (hs_raw_pos j hj), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hM ⟨y, rfl⟩) (hs_raw_pos j hj).le
    linarith [abs_nonneg (β_seq j)]
  have hβ_bd : ∀ j ≥ j₀, |β_seq j| ≤ 1 := by
    intro j hj
    have h1 := hnorm_sum_one j hj
    have hsup_nn : 0 ≤ ⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j x| := by
      have hs := hs_raw_pos j hj
      refine le_ciSup_of_le (f := fun y : Euc N => (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq j y|) ?_ 0 (by positivity)
      obtain ⟨M, hM⟩ := hΦ_bdd j hj
      refine ⟨M / s_raw j, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [h_seq]
      rw [abs_div, abs_of_pos hs, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hM ⟨y, rfl⟩) hs.le
    linarith
  -- Uniform envelopes for W_j * h_seq_j and (w_i j)^(p j)
  let C_w : ℝ := max C_dec 1
  have hC_w : 1 ≤ C_w := le_max_right _ _
  let C_f : ℝ := C_W * C_w ^ (2 : ℕ) * (2 : ℝ) ^ (γ₀ / 2)
  have hC_f : 0 ≤ C_f := by positivity
  let C_w2 : ℝ := C_dec * (2 : ℝ) ^ (β / 2)
  have hC_w2 : 0 ≤ C_w2 := by positivity
  have hW_props : ∀ j ≥ j₀, ∀ y : Euc N,
      0 ≤ W j y ∧
      (y ≠ 0 → (w₁ j y) ^ (p j) - (w₂ j y) ^ (p j) = W j y * ΔΦ j y) ∧
      |W j y * h_seq j y| ≤ C_f * (1 + ‖y‖) ^ (-γ₀) := by
    intro j hj y
    have h2pq : 0 < 2 * p j - q j := (hj₀ j hj).2.1
    have hcoeff_le : p j * q j / ((q j - 2) * (q j - p j)) ≤ C_W := (hj₀ j hj).2.2.1
    have hγ_ge : γ₀ ≤ β * (2 * p j - q j) / p j + m := (hj₀ j hj).2.2.2
    have hpj_pos : 0 < p j := lt_trans zero_lt_two (hp j)
    have h2pq_le : (2 * p j - q j) / p j ≤ 2 := by
      rw [div_le_iff₀ hpj_pos]
      linarith [hq_gt_r₀ j, hr₀_gt2]
    by_cases hy_in : 0 < ‖y‖ ∧ ‖y‖ < ρ j
    · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (D.h_eq j).1 y hy_in.1 hy_in.2
      change TfcTf023.scaledJump (p j) (q j) (μ j) ≤ w₁ j y at hge₁
      change TfcTf023.scaledJump (p j) (q j) (μ j) ≤ w₂ j y at hge₂
      change TfcTf023.scaledBoundary (p j) (q j) (μ j) (w₁ j y) = Φ₁ j y at hb₁
      change TfcTf023.scaledBoundary (p j) (q j) (μ j) (w₂ j y) = Φ₂ j y at hb₂
      obtain ⟨ξ, hξ_mem, hW_pos, hmvt, hW_le⟩ :=
        TfcTf023.upper_branch_cauchy_mvt (hp j) (hpq j) (hμ_pos j) hpj_pos hge₁ hge₂
      have hξ_pos : 0 < ξ :=
        (TfcTf023.scaledJump_pos (hp j) (hpq j) (hμ_pos j)).trans_le ((le_min hge₁ hge₂).trans hξ_mem.1)
      have hW_eq : W j y =
          p j * ξ ^ (p j + p j - 2) / ((q j - p j) * ξ ^ (q j - 2) - (p j - 2) * μ j) := by
        dsimp only [W]
        rw [ite_eq_left hy_in]
        split_ifs with h0
        · have heq_w : w₁ j y = w₂ j y :=
            (TfcTf023.scaledBoundary_strictMono (hp j) (hpq j) (hμ_pos j)).injOn hge₁ hge₂
              (hb₁.trans ((sub_eq_zero.mp h0).trans hb₂.symm))
          have hξ_eq : ξ = w₁ j y := by
            have h1 := hξ_mem.1; have h2 := hξ_mem.2
            rw [heq_w, min_self] at h1
            rw [heq_w, max_self] at h2
            linarith
          rw [hξ_eq, two_mul]
        · rw [hb₁, hb₂] at hmvt
          change (w₁ j y) ^ (p j) - (w₂ j y) ^ (p j) = _ * ΔΦ j y at hmvt
          exact ((eq_div_iff h0).mpr hmvt.symm).symm
      have hW_nn : 0 ≤ W j y := hW_eq ▸ hW_pos.le
      have hdiff_y : (w₁ j y) ^ (p j) - (w₂ j y) ^ (p j) = W j y * ΔΦ j y := by
        rw [hW_eq]; dsimp only [ΔΦ]; rw [← hb₁, ← hb₂]; exact hmvt
      have hξ_le : ξ ^ (p j) ≤ C_w * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) := by
        have hmax_le : (max (w₁ j y) (w₂ j y)) ^ (p j) ≤ C_dec * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) := by
          rcases le_total (w₁ j y) (w₂ j y) with h | h
          · rw [max_eq_right h]; exact ((hj₀ j hj).1 y).2.1
          · rw [max_eq_left h]; exact ((hj₀ j hj).1 y).1
        calc ξ ^ (p j) ≤ (max (w₁ j y) (w₂ j y)) ^ (p j) := Real.rpow_le_rpow hξ_pos.le hξ_mem.2 hpj_pos.le
          _ ≤ C_dec * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) := hmax_le
          _ ≤ C_w * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hξ_pow : ξ ^ (2 * p j - q j) ≤
          C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j) / 2) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le (p j)) hξ_le
          (z := (2 * p j - q j) / p j) (div_nonneg h2pq.le hpj_pos.le)
        rw [← Real.rpow_mul hξ_pos.le, mul_div_cancel₀ _ hpj_pos.ne',
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
        have hCw : C_w ^ ((2 * p j - q j) / p j) ≤ C_w ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast C_w 2]
          exact Real.rpow_le_rpow_of_exponent_le hC_w h2pq_le
        have hexp : -β / 2 * ((2 * p j - q j) / p j) = -(β * (2 * p j - q j) / p j) / 2 := by ring
        rw [hexp] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCw (by positivity))
      have hW_bd : W j y ≤
          C_W * C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j) / 2) := by
        rw [hW_eq]
        have h1 : p j * ξ ^ (p j + p j - 2) / ((q j - p j) * ξ ^ (q j - 2) - (p j - 2) * μ j) ≤
            (p j * q j / ((q j - 2) * (q j - p j))) * ξ ^ (2 * p j - q j) := by
          simpa [two_mul] using hW_le
        calc _ ≤ C_W * ξ ^ (2 * p j - q j) :=
              h1.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hξ_pos.le _))
          _ ≤ C_W * (C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j) / 2)) :=
              mul_le_mul_of_nonneg_left hξ_pow hC_W.le
          _ = C_W * C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j) / 2) := by ring
      have hh_y : |h_seq j y| ≤ (1 + ‖y‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        have h1 := hh_bd j hj y
        rw [neg_div, Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ (by positivity), mul_comm]
        exact h1
      have h2y : ((1 : ℝ) / 2) * (1 + ‖y‖) ^ (2 : ℕ) ≤ 1 + ‖y‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (1 - ‖y‖)]
      have hbr_γ : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₀ / 2) ≤ (2 : ℝ) ^ (γ₀ / 2) * (1 + ‖y‖) ^ (-γ₀) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) h2y (by linarith : -γ₀ / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h2p : ((1 : ℝ) / 2) ^ (-γ₀ / 2) = (2 : ℝ) ^ (γ₀ / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        have h1y : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-γ₀ / 2) = (1 + ‖y‖) ^ (-γ₀) := by
          rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rwa [h2p, h1y] at hs
      refine ⟨hW_nn, fun _ => hdiff_y, ?_⟩
      rw [abs_mul, abs_of_nonneg hW_nn]
      calc W j y * |h_seq j y|
          ≤ (C_W * C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j) / 2)) *
            (1 + ‖y‖ ^ (2 : ℕ)) ^ (-m / 2) := mul_le_mul hW_bd hh_y (abs_nonneg _) (by positivity)
        _ = C_W * C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β * (2 * p j - q j) / p j + m) / 2) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
        _ ≤ C_W * C_w ^ (2 : ℕ) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₀ / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖y‖])
              (by linarith)) (by positivity)
        _ ≤ C_W * C_w ^ (2 : ℕ) * ((2 : ℝ) ^ (γ₀ / 2) * (1 + ‖y‖) ^ (-γ₀)) :=
            mul_le_mul_of_nonneg_left hbr_γ (by positivity)
        _ = C_f * (1 + ‖y‖) ^ (-γ₀) := by dsimp only [C_f]; ring
    · have hW0 : W j y = 0 := by dsimp only [W]; simp only [hy_in, ↓reduceIte]
      refine ⟨by rw [hW0], fun hy0 => ?_,
        by rw [hW0, zero_mul, abs_zero]; exact mul_nonneg hC_f (Real.rpow_nonneg (by positivity) _)⟩
      have hge : ρ j ≤ ‖y‖ := by
        by_contra hlt; exact hy_in ⟨norm_pos_iff.mpr hy0, lt_of_not_ge hlt⟩
      obtain ⟨hz1, hz2⟩ := (D.h_eq j).2.1 y hge
      change w₁ j y = 0 at hz1
      change w₂ j y = 0 at hz2
      rw [hW0, hz1, hz2, Real.zero_rpow hpj_pos.ne', sub_self, zero_mul]
  -- Uniform power-decay bounds on (w₁ j)^(p j) and (w₂ j)^(p j)
  have hbr_β : ∀ y : Euc N, (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖y‖) ^ (-β) := fun y => by
    have h2y : ((1 : ℝ) / 2) * (1 + ‖y‖) ^ (2 : ℕ) ≤ 1 + ‖y‖ ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (1 - ‖y‖)]
    have hs := Real.rpow_le_rpow_of_nonpos (by positivity) h2y (by linarith : -β / 2 ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
    have h2p : ((1 : ℝ) / 2) ^ (-β / 2) = (2 : ℝ) ^ (β / 2) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    have h1y : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-β / 2) = (1 + ‖y‖) ^ (-β) := by
      rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rwa [h2p, h1y] at hs
  have hw₁_bd_all : ∀ j ≥ j₀, ∀ y : Euc N, |(w₁ j y) ^ (p j)| ≤ C_w2 * (1 + ‖y‖) ^ (-β) := fun j hj y => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hw₁_nn j y) (p j))]
    exact ((hj₀ j hj).1 y).1.trans
      ((mul_le_mul_of_nonneg_left (hbr_β y) hC_dec.le).trans_eq (by dsimp only [C_w2]; ring))
  have hw₂_bd_all : ∀ j ≥ j₀, ∀ y : Euc N, |(w₂ j y) ^ (p j)| ≤ C_w2 * (1 + ‖y‖) ^ (-β) := fun j hj y => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hw₂_nn j y) (p j))]
    exact ((hj₀ j hj).1 y).2.1.trans
      ((mul_le_mul_of_nonneg_left (hbr_β y) hC_dec.le).trans_eq (by dsimp only [C_w2]; ring))
  -- Continuity, measurability, and integral equation for h_seq j (for j ≥ j₀)
  have hΦ_cont : ∀ j ≥ j₀, Continuous (V₁ j) ∧ Continuous (V₂ j) ∧ Continuous (h_seq j) := by
    intro j hj
    have hV₁_eq : V₁ j = fun x => ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₁ j y) ^ (p j) := by
      funext x; unfold V₁ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₁_nn j y)])
    have hV₂_eq : V₂ j = fun x => ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₂ j y) ^ (p j) := by
      funext x; unfold V₂ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₂_nn j y)])
    have hc1 : Continuous (V₁ j) := by
      rw [hV₁_eq]
      exact TfcTf023.riesz_conv_continuous hN hα0 hαN hβ_gtN hC_w2 _
        ((hw₁_meas j).aemeasurable.pow_const (p j)).aestronglyMeasurable (hw₁_bd_all j hj)
    have hc2 : Continuous (V₂ j) := by
      rw [hV₂_eq]
      exact TfcTf023.riesz_conv_continuous hN hα0 hαN hβ_gtN hC_w2 _
        ((hw₂_meas j).aemeasurable.pow_const (p j)).aestronglyMeasurable (hw₂_bd_all j hj)
    refine ⟨hc1, hc2, (hc1.sub (continuous_const.mul hc2)).div_const (s_raw j)⟩
  have hWh_meas : ∀ j ≥ j₀, AEStronglyMeasurable (fun y : Euc N => W j y * h_seq j y) volume := by
    intro j hj
    have hΔ_am : AEMeasurable (ΔΦ j) volume :=
      ((hΦ_cont j hj).1.sub (continuous_const.mul (hΦ_cont j hj).2.1)).measurable.aemeasurable
    have hW_meas : AEStronglyMeasurable (W j) volume := by
      let S_in : Set (Euc N) := {y : Euc N | 0 < ‖y‖ ∧ ‖y‖ < ρ j}
      have hS_in : MeasurableSet S_in := by
        change MeasurableSet ({y : Euc N | 0 < ‖y‖} ∩ {y : Euc N | ‖y‖ < ρ j})
        exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet
      let g_eq : Euc N → ℝ := fun y =>
        p j * (w₁ j y) ^ (2 * p j - 2) / ((q j - p j) * (w₁ j y) ^ (q j - 2) - (p j - 2) * μ j)
      let g_ne : Euc N → ℝ := fun y => ((w₁ j y) ^ (p j) - (w₂ j y) ^ (p j)) / ΔΦ j y
      have hg_eq : AEStronglyMeasurable g_eq volume :=
        (((aemeasurable_const.mul ((hw₁_meas j).aemeasurable.pow_const (2 * p j - 2))).div
          ((aemeasurable_const.mul ((hw₁_meas j).aemeasurable.pow_const (q j - 2))).sub
            aemeasurable_const)).aestronglyMeasurable)
      have hg_ne : AEStronglyMeasurable g_ne volume :=
        ((((hw₁_meas j).aemeasurable.pow_const (p j)).sub
          ((hw₂_meas j).aemeasurable.pow_const (p j))).div hΔ_am).aestronglyMeasurable
      have hzero_set : MeasurableSet {y : Euc N | ΔΦ j y = 0} :=
        isClosed_eq ((hΦ_cont j hj).1.sub (continuous_const.mul (hΦ_cont j hj).2.1))
          continuous_const |>.measurableSet
      have hinner : AEStronglyMeasurable (fun y : Euc N => if ΔΦ j y = 0 then g_eq y else g_ne y) volume :=
        hg_eq.restrict.piecewise hzero_set.nullMeasurableSet hg_ne.restrict
      exact hinner.restrict.piecewise hS_in.nullMeasurableSet aestronglyMeasurable_const
    exact hW_meas.mul (hΦ_cont j hj).2.2.aestronglyMeasurable
  have hh_eq : ∀ j ≥ j₀, ∀ x : Euc N,
      h_seq j x = (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (W j y * h_seq j y)) +
        β_seq j * V₂ j x := by
    intro j hj x
    have hint1 := TfcTf023.integrable_riesz_mul_signed hN hα0 hαN hβ_gtN hC_w2 _
      ((hw₁_meas j).aemeasurable.pow_const (p j)).aestronglyMeasurable (hw₁_bd_all j hj) x
    have hint2 := TfcTf023.integrable_riesz_mul_signed hN hα0 hαN hβ_gtN hC_w2 _
      ((hw₂_meas j).aemeasurable.pow_const (p j)).aestronglyMeasurable (hw₂_bd_all j hj) x
    have hVdiff : V₁ j x - V₂ j x =
        ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (W j y * ΔΦ j y) := by
      have h1 : V₁ j x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₁ j y) ^ (p j) := by
        unfold V₁ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
        exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₁_nn j y)])
      have h2 : V₂ j x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₂ j y) ^ (p j) := by
        unfold V₂ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
        exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₂_nn j y)])
      rw [h1, h2, ← integral_sub hint1 hint2]
      let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      refine integral_congr_ae ?_
      filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with y hy
      rw [← mul_sub, (hW_props j hj y).2.1 hy]
    have hΔ_eq : ΔΦ j x = (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (W j y * ΔΦ j y)) +
        (1 - (lam j) ^ α) * V₂ j x := by
      dsimp only [ΔΦ, Φ₁, Φ₂]; linarith [hVdiff]
    dsimp only [h_seq, β_seq]
    rw [hΔ_eq, add_div, mul_div_right_comm, ← integral_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  -- Radiality of h_seq j
  have hh_rad : ∀ j, ∃ g : ℝ → ℝ, ∀ x : Euc N, h_seq j x = g ‖x‖ := by
    intro j
    obtain ⟨g₁, _, hg₁⟩ := (D.hW₁ j).2.1
    obtain ⟨g₂, _, hg₂⟩ := (D.hW₂ j).2.1
    have hw₁_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, (w₁ j x) ^ (p j) = g ‖x‖ :=
      ⟨fun t => (g₁ (ℓ₁ j * t) / M₁ j) ^ (p j), fun x => by
        dsimp only [w₁]; rw [hg₁, norm_smul, Real.norm_of_nonneg (hℓ₁_pos j).le]⟩
    have hw₂_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, (w₂ j x) ^ (p j) = g ‖x‖ :=
      ⟨fun t => (g₂ (lam j * ℓ₁ j * t) / M₁ j) ^ (p j), fun x => by
        dsimp only [w₂]; rw [hg₂, norm_smul, Real.norm_of_nonneg (mul_pos (hlam_pos j) (hℓ₁_pos j)).le]⟩
    obtain ⟨gv₁, hgv₁⟩ := TfcTf023.riesz_conv_radial (α := α) hN (fun y => (w₁ j y) ^ (p j)) hw₁_rad
    obtain ⟨gv₂, hgv₂⟩ := TfcTf023.riesz_conv_radial (α := α) hN (fun y => (w₂ j y) ^ (p j)) hw₂_rad
    refine ⟨fun t => (gv₁ t - (lam j) ^ α * gv₂ t) / s_raw j, fun x => ?_⟩
    have h1 : V₁ j x = gv₁ ‖x‖ := by
      rw [← hgv₁ x]; unfold V₁ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₁_nn j y)])
    have h2 : V₂ j x = gv₂ ‖x‖ := by
      rw [← hgv₂ x]; unfold V₂ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₂_nn j y)])
    dsimp only [h_seq, ΔΦ, Φ₁, Φ₂]; rw [h1, h2]
  have hV₂_rew_all : ∀ j ≥ j₀, ∀ x : Euc N,
      V₂ j x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₂ j y) ^ (p j) :=
    fun j _ x => by
      unfold V₂ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₂_nn j y)])
  have hh_zero_rho : ∀ j ≥ j₀, h_seq j (ρ j • e₁) = 0 := fun j _ => by
    have hnorm : ‖ρ j • e₁‖ = ρ j := by
      rw [norm_smul, Real.norm_of_nonneg (hρ_pos j).le, he₁, mul_one]
    have hmatch := (D.h_eq j).2.2 (ρ j • e₁) hnorm
    change Φ₁ j (ρ j • e₁) = Φ₂ j (ρ j • e₁) at hmatch
    dsimp only [h_seq, ΔΦ]; rw [hmatch, sub_self, zero_div]
  obtain ⟨φ, β_lim, h_lim, hφ_mono, hφ_ge, hh_lim_cont, hh_lim_rad, hh_unif, hh_lim_bd, hβ_sub,
      hnonzero, hh_ray0⟩ :=
    TfcTf023.arzela_ascoli_weighted_compact hN hα0 hαN hγ₀_gtN hβ_gtN hC_f hC_w2 j₀
      h_seq (fun j y => W j y * h_seq j y) (fun j y => (w₂ j y) ^ (p j)) V₂ β_seq ρ
      hnorm_sum_one hh_bd hβ_bd hWh_meas (fun j hj y => (hW_props j hj y).2.2)
      (fun j _ => ((hw₂_meas j).aemeasurable.pow_const (p j)).aestronglyMeasurable)
      hw₂_bd_all hV₂_rew_all hh_eq hh_rad hρ_pos D.hrho_top hh_zero_rho
  -- Limit integral equation for h_lim
  have hh_lim_eq : ∀ x : Euc N,
      h_lim x = (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * h_lim y)) +
        β_lim * v₀ x := by
    intro x
    have hLhs : Tendsto (fun n => h_seq (φ n) x) atTop (𝓝 (h_lim x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hh_unif ε hε)
      refine ⟨N₀, fun n hn => ?_⟩
      have h := hN₀ n hn x
      have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) :=
        Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
      rw [Real.dist_eq]; nlinarith [abs_nonneg (h_seq (φ n) x - h_lim x)]
    have hV₂_x : Tendsto (fun n => V₂ (φ n) x) atTop (𝓝 (v₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually (D.hV₂_lim ε hε))
      refine ⟨N₀, fun n hn => ?_⟩
      have h := hN₀ n hn x
      have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) :=
        Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
      rw [Real.dist_eq]; nlinarith [abs_nonneg (V₂ (φ n) x - v₀ x)]
    have hInt_lim : Tendsto (fun n => ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (W (φ n) y * h_seq (φ n) y))
        atTop (𝓝 (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * h_lim y))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun y => TfcTf000.rieszKernel N α (x - y) * (C_f * (1 + ‖y‖) ^ (-γ₀))) ?_ ?_ ?_ ?_
      · intro n
        have hk : Measurable (fun z : Euc N => TfcTf000.rieszKernel N α z) := by
          unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
          exact Measurable.ite isClosed_singleton.measurableSet measurable_const
            (measurable_const.mul (continuous_norm.measurable.pow_const (α - (N : ℝ))))
        exact (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hWh_meas (φ n) (hφ_ge _))
      · exact TfcTf023.integrable_riesz_mul_signed hN hα0 hαN hγ₀_gtN hC_f
          (fun y => C_f * (1 + ‖y‖) ^ (-γ₀))
          ((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
            fun y => Or.inl (by dsimp; linarith [norm_nonneg y]))).aestronglyMeasurable)
          (fun y => by rw [abs_of_nonneg (by positivity)]) x
      · intro n
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hkn : 0 ≤ TfcTf000.rieszKernel N α (x - y) := by
          unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
        rw [abs_of_nonneg hkn]
        exact mul_le_mul_of_nonneg_left (hW_props (φ n) (hφ_ge _) y).2.2 hkn
      · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with y hy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hw₀y : 0 < w₀ y := Real.rpow_pos_of_pos (by positivity) _
        have hw₁_y : Tendsto (fun n => w₁ (φ n) y) atTop (𝓝 (w₀ y)) :=
          (D.h_w_lim y hy).1.comp hφ_mono.tendsto_atTop
        have hw₂_y : Tendsto (fun n => w₂ (φ n) y) atTop (𝓝 (w₀ y)) :=
          (D.h_w_lim y hy).2.comp hφ_mono.tendsto_atTop
        have hh_y : Tendsto (fun n => h_seq (φ n) y) atTop (𝓝 (h_lim y)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hh_unif ε hε)
          refine ⟨N₀, fun n hn => ?_⟩
          have h := hN₀ n hn y
          have hge1 : 1 ≤ (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) :=
            Real.one_le_rpow (by linarith [sq_nonneg ‖y‖]) (by positivity)
          rw [Real.dist_eq]; nlinarith [abs_nonneg (h_seq (φ n) y - h_lim y)]
        -- Pointwise limit of W (φ n) y -> ((N + α) / m) * (1 + ‖y‖^2 / a₀^2)^(-α)
        have hW_y : Tendsto (fun n => W (φ n) y) atTop
            (𝓝 (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α))) := by
          have hex_ξ : ∀ᶠ n in atTop,
              ∃ ξ ∈ Set.Icc (min (w₁ (φ n) y) (w₂ (φ n) y)) (max (w₁ (φ n) y) (w₂ (φ n) y)),
                W (φ n) y = p (φ n) * ξ ^ (2 * p (φ n) - 2) /
                  ((q (φ n) - p (φ n)) * ξ ^ (q (φ n) - 2) - (p (φ n) - 2) * μ (φ n)) := by
            filter_upwards [(D.hrho_top.comp hφ_mono.tendsto_atTop).eventually (eventually_gt_atTop ‖y‖)] with n hn
            obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (D.h_eq (φ n)).1 y hy_pos hn
            change TfcTf023.scaledJump (p (φ n)) (q (φ n)) (μ (φ n)) ≤ w₁ (φ n) y at hge₁
            change TfcTf023.scaledJump (p (φ n)) (q (φ n)) (μ (φ n)) ≤ w₂ (φ n) y at hge₂
            change TfcTf023.scaledBoundary (p (φ n)) (q (φ n)) (μ (φ n)) (w₁ (φ n) y) = Φ₁ (φ n) y at hb₁
            change TfcTf023.scaledBoundary (p (φ n)) (q (φ n)) (μ (φ n)) (w₂ (φ n) y) = Φ₂ (φ n) y at hb₂
            obtain ⟨ξ, hξ_mem, _, hmvt, _⟩ :=
              TfcTf023.upper_branch_cauchy_mvt (hp (φ n)) (hpq (φ n)) (hμ_pos (φ n))
                (lt_trans zero_lt_two (hp (φ n))) hge₁ hge₂
            refine ⟨ξ, hξ_mem, ?_⟩
            dsimp only [W]
            split_ifs with h_in h0
            · have heq_w : w₁ (φ n) y = w₂ (φ n) y :=
                (TfcTf023.scaledBoundary_strictMono (hp (φ n)) (hpq (φ n)) (hμ_pos (φ n))).injOn hge₁ hge₂
                  (hb₁.trans ((sub_eq_zero.mp h0).trans hb₂.symm))
              have hξ_eq : ξ = w₁ (φ n) y := by
                have h1 := hξ_mem.1; have h2 := hξ_mem.2
                rw [heq_w, min_self] at h1
                rw [heq_w, max_self] at h2
                linarith
              rw [hξ_eq]
            · rw [hb₁, hb₂] at hmvt
              have h2p : p (φ n) + p (φ n) - 2 = 2 * p (φ n) - 2 := by ring
              rw [h2p] at hmvt
              change (w₁ (φ n) y) ^ (p (φ n)) - (w₂ (φ n) y) ^ (p (φ n)) = _ * ΔΦ (φ n) y at hmvt
              exact ((eq_div_iff h0).mpr hmvt.symm).symm
            · exact absurd ⟨hy_pos, hn⟩ h_in
          classical
          let ξ_seq : ℕ → ℝ := fun n =>
            if h : ∃ ξ ∈ Set.Icc (min (w₁ (φ n) y) (w₂ (φ n) y)) (max (w₁ (φ n) y) (w₂ (φ n) y)),
                W (φ n) y = p (φ n) * ξ ^ (2 * p (φ n) - 2) /
                  ((q (φ n) - p (φ n)) * ξ ^ (q (φ n) - 2) - (p (φ n) - 2) * μ (φ n))
            then Classical.choose h else w₀ y
          have hξ_lim : Tendsto ξ_seq atTop (𝓝 (w₀ y)) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
              (by simpa only [min_self] using hw₁_y.min hw₂_y)
              (by simpa only [max_self] using hw₁_y.max hw₂_y) ?_ ?_
            · filter_upwards [hex_ξ] with n hn
              dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.1
            · filter_upwards [hex_ξ] with n hn
              dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.2
          have hp_sub : Tendsto (fun n => p (φ n)) atTop (𝓝 2) := hp_lim.comp hφ_mono.tendsto_atTop
          have hq_sub : Tendsto (fun n => q (φ n)) atTop (𝓝 r₀) := hq_lim.comp hφ_mono.tendsto_atTop
          have hμ_sub : Tendsto (fun n => μ (φ n)) atTop (𝓝 0) := hμ_lim.comp hφ_mono.tendsto_atTop
          have hnum : Tendsto (fun n => p (φ n) * (ξ_seq n) ^ (2 * p (φ n) - 2)) atTop
              (𝓝 (2 * (w₀ y) ^ (2 : ℝ))) := by
            have hexp : Tendsto (fun n => 2 * p (φ n) - 2) atTop (𝓝 (2 : ℝ)) := by
              simpa [show (2 : ℝ) * 2 - 2 = 2 by norm_num] using
                (hp_sub.const_mul 2).sub (tendsto_const_nhds (x := (2 : ℝ)))
            exact hp_sub.mul (Filter.Tendsto.rpow hξ_lim hexp (Or.inl hw₀y.ne'))
          have hden : Tendsto (fun n => (q (φ n) - p (φ n)) * (ξ_seq n) ^ (q (φ n) - 2) -
              (p (φ n) - 2) * μ (φ n)) atTop (𝓝 ((r₀ - 2) * (w₀ y) ^ (r₀ - 2))) := by
            have h1 := (hq_sub.sub hp_sub).mul
              (Filter.Tendsto.rpow hξ_lim (hq_sub.sub (tendsto_const_nhds (x := (2 : ℝ)))) (Or.inl hw₀y.ne'))
            have h2 : Tendsto (fun n => (p (φ n) - 2) * μ (φ n)) atTop (𝓝 0) := by
              simpa using (hp_sub.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul hμ_sub
            simpa using h1.sub h2
          have hden_pos : (r₀ - 2) * (w₀ y) ^ (r₀ - 2) ≠ 0 :=
            mul_ne_zero hr₀_sub_2.ne' (Real.rpow_pos_of_pos hw₀y _).ne'
          have hquot := hnum.div hden hden_pos
          have hlim_eq : 2 * (w₀ y) ^ (2 : ℝ) / ((r₀ - 2) * (w₀ y) ^ (r₀ - 2)) =
              ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) := by
            have hpow_ratio : (w₀ y) ^ (2 : ℝ) / (w₀ y) ^ (r₀ - 2) =
                (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) := by
              rw [← Real.rpow_sub hw₀y]
              dsimp only [w₀, bubbleW, a₀]
              rw [← Real.rpow_mul (by positivity)]
              congr 1
              have : (2 : ℝ) - (r₀ - 2) = 4 * α / ((N : ℝ) + α) := by
                dsimp only [r₀]; field_simp [hNa_pos.ne']; ring
              rw [this]; field_simp [hNa_pos.ne']
            have hcoeff_eq : (2 : ℝ) / (r₀ - 2) = ((N : ℝ) + α) / m := by
              have hr2 : r₀ - 2 = 2 * m / ((N : ℝ) + α) := by
                dsimp only [r₀, m]; field_simp [hNa_pos.ne']; ring
              rw [hr2]; field_simp [hNa_pos.ne', hm_pos.ne']
            rw [← div_mul_div_comm, hcoeff_eq, hpow_ratio]
          rw [hlim_eq] at hquot
          refine hquot.congr' ?_
          filter_upwards [hex_ξ] with n hn
          change p (φ n) * (ξ_seq n) ^ (2 * p (φ n) - 2) /
            ((q (φ n) - p (φ n)) * (ξ_seq n) ^ (q (φ n) - 2) - (p (φ n) - 2) * μ (φ n)) = W (φ n) y
          dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.symm
        exact (hW_y.mul hh_y).const_mul _
    have hRhs := hInt_lim.add (hβ_sub.mul hV₂_x)
    have hEq_n : ∀ n, h_seq (φ n) x =
        (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (W (φ n) y * h_seq (φ n) y)) +
        β_seq (φ n) * V₂ (φ n) x := fun n => hh_eq (φ n) (hφ_ge _) x
    exact tendsto_nhds_unique hLhs (hRhs.congr (fun n => (hEq_n n).symm))
  obtain ⟨γ, hγ_ne, hβ_eq_γ, hh_lim_exact⟩ :=
    TfcTf023.shift_and_identify_mode hN hα0 hαN h_lim β_lim D.h_bubble_pde
      hh_lim_cont hh_lim_rad hh_lim_bd hnonzero hh_ray0 hh_lim_eq
  have h_lamN : Tendsto (fun n => ((lam (φ n)) ^ N - 1) / s_raw (φ n)) atTop
      (𝓝 (2 * (N : ℝ) / m * γ)) := by
    have h1 := TfcTf023.rpow_sub_one_div_scale (N := N) hα0 (fun n => hlam_pos (φ n))
      (fun n => hs_raw_pos (φ n) (hφ_ge n))
      (D.hlam_lim.comp hφ_mono.tendsto_atTop) hβ_sub
    have hlim_eq : -((N : ℝ) / α) * β_lim = 2 * (N : ℝ) / m * γ := by
      rw [hβ_eq_γ]; dsimp only [m]; field_simp [hα0.ne', (show (N : ℝ) - α ≠ 0 from hm_pos.ne')]
    rwa [hlim_eq] at h1
  refine ⟨⟨φ, hφ_mono, fun n => s_raw (φ n), fun n => hs_raw_pos (φ n) (hφ_ge n),
    γ, hγ_ne, ?_, h_lamN⟩⟩
  intro e he
  filter_upwards [hh_unif e he] with n hn x
  simpa only [h_seq, ΔΦ, Φ₁, Φ₂, V₁, V₂, w₁, w₂, lam, ℓ₁, M₁, hh_lim_exact x, m, a₀, bubbleScale] using hn x

end Tf034Case2

import Mathlib
import Conjectures.Tfc.Tf023.RieszEstimates

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

set_option maxHeartbeats 600000 in
lemma shift_and_identify_mode {N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (h_lim : Euc N → ℝ) (β_lim : ℝ)
    (hbubble_pde : ∀ x : Euc N,
      (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) =
      ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (1 + ‖y‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2))
    (hh_lim_cont : Continuous h_lim)
    (hh_lim_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, h_lim x = g ‖x‖)
    (hh_lim_bd : ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |h_lim x| ≤ 1)
    (hnonzero : (∃ x : Euc N, h_lim x ≠ 0) ∨ β_lim ≠ 0)
    (hh_ray0 : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
      h_lim (t • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : Euc N))) atTop (𝓝 0))
    (hh_lim_eq : ∀ x : Euc N,
      h_lim x = (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (((N : ℝ) + α) / ((N : ℝ) - α) * (1 + ‖y‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-α) * h_lim y)) +
        β_lim * (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2)) :
    ∃ γ : ℝ, γ ≠ 0 ∧ β_lim = -(2 * α / ((N : ℝ) - α)) * γ ∧
      ∀ x : Euc N, h_lim x = 2 * γ / (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^
        (((N : ℝ) - α) / 2 + 1) := by
  let m := (N : ℝ) - α
  let a₀ := CriticalScale.bubbleScale N α
  let v₀ : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
  let e₁ : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  -- Shift ψ = h_lim + (m / (2 * α)) * β_lim * v₀ and apply critical_hls_radial_nondegeneracy!
  let ψ : Euc N → ℝ := fun x => h_lim x + (m / (2 * α)) * β_lim * v₀ x
  have hψ_cont : Continuous ψ := hh_lim_cont.add
    (continuous_const.mul ((continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
      fun x => Or.inl (by dsimp; positivity)))
  have hψ_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, ψ x = g ‖x‖ := by
    obtain ⟨gh, hgh⟩ := hh_lim_rad
    exact ⟨fun t => gh t + (m / (2 * α)) * β_lim * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2),
      fun x => by dsimp only [ψ, v₀]; rw [hgh x]⟩
  have hψ_bd : ∃ B : ℝ, ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ψ x| ≤ B := by
    let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨1 + |(m / (2 * α)) * β_lim| * C₀ ^ (m / 2), fun x => ?_⟩
    have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
      have h1 : 1 ≤ C₀ := le_max_left _ _
      have h2 : a₀ ^ (2 : ℕ) ≤ C₀ := le_max_right _ _
      rw [mul_add, mul_one]
      have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      linarith
    have hv₀_wt : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v₀ x ≤ C₀ ^ (m / 2) := by
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v₀ x
          ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) * v₀ x := by gcongr
        _ = C₀ ^ (m / 2) * ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
              (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
            dsimp only [v₀]; rw [Real.mul_rpow hC₀.le (by positivity)]; ring
        _ = C₀ ^ (m / 2) := by
            rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
    calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |ψ x|
        ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (|h_lim x| + |(m / (2 * α)) * β_lim| * v₀ x) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [ψ]
          calc _ ≤ |h_lim x| + |(m / (2 * α)) * β_lim * v₀ x| := abs_add_le _ _
            _ = |h_lim x| + |(m / (2 * α)) * β_lim| * v₀ x := by
                rw [abs_mul, abs_of_pos (show 0 < v₀ x by dsimp only [v₀]; positivity)]
      _ = (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_lim x| +
          |(m / (2 * α)) * β_lim| * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * v₀ x) := by ring
      _ ≤ 1 + |(m / (2 * α)) * β_lim| * C₀ ^ (m / 2) := by
          exact add_le_add (hh_lim_bd x) (mul_le_mul_of_nonneg_left hv₀_wt (abs_nonneg _))
  have hψ_eq : ∀ x : Euc N,
      ψ x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * ψ y) := by
    intro x
    let κ : ℝ := min 1 (a₀ ^ (2 : ℕ))⁻¹
    have hκ_pos : 0 < κ := lt_min zero_lt_one (inv_pos.mpr (sq_pos_of_pos ha₀_pos))
    have hdec_core : ∀ (g : Euc N → ℝ) (B : ℝ), 0 ≤ B → (∀ y, (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * |g y| ≤ B) →
        ∀ y : Euc N, |((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * g y| ≤
          (((N : ℝ) + α) / m * κ ^ (-α) * B * (2 : ℝ) ^ (((N : ℝ) + α) / 2)) * (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
      intro g B hB hg y
      have h1 : κ * (1 + ‖y‖ ^ (2 : ℕ)) ≤ 1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by
        rw [mul_add, mul_one, div_eq_mul_inv]
        exact add_le_add (min_le_left _ _) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
      have hp1 : (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) ≤ κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) := by
        calc _ ≤ (κ * (1 + ‖y‖ ^ (2 : ℕ))) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
          _ = κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) := Real.mul_rpow hκ_pos.le (by positivity)
      have hgy : |g y| ≤ B * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact hg y
      have h2y : ((1 : ℝ) / 2) * (1 + ‖y‖) ^ (2 : ℕ) ≤ 1 + ‖y‖ ^ (2 : ℕ) := by nlinarith [sq_nonneg (1 - ‖y‖)]
      have hsq : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) ≤ (2 : ℝ) ^ (((N : ℝ) + α) / 2) * (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) h2y (by linarith : -((N : ℝ) + α) / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h2p : ((1 : ℝ) / 2) ^ (-((N : ℝ) + α) / 2) = (2 : ℝ) ^ (((N : ℝ) + α) / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        have h1y : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) = (1 + ‖y‖) ^ (-((N : ℝ) + α)) := by
          rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rwa [h2p, h1y] at hs
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hNa_pos hm_pos),
        abs_of_pos (show (0 : ℝ) < (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) by positivity)]
      calc ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * |g y|
          ≤ ((N : ℝ) + α) / m * (κ ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α)) * (B * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hgy (abs_nonneg _) (by positivity)
        _ = ((N : ℝ) + α) / m * κ ^ (-α) * B * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := by
            have hcomb : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-α) * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-m / 2) =
                (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [m]; ring
            rw [← hcomb]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity) |>.trans_eq (by ring)
    have hint_h := integrable_riesz_mul_signed
      (C := ((N : ℝ) + α) / m * κ ^ (-α) * 1 * (2 : ℝ) ^ (((N : ℝ) + α) / 2))
      hN hα0 hαN (by linarith : (N : ℝ) < (N : ℝ) + α) (by positivity)
      (fun y => ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * h_lim y)
      (((continuous_const.mul ((continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
        fun y => Or.inl (by dsimp; positivity))).mul hh_lim_cont).aestronglyMeasurable)
      (hdec_core h_lim 1 zero_le_one hh_lim_bd) x
    have hv₀_cont : Continuous v₀ :=
      (continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const fun y => Or.inl (by dsimp; positivity)
    let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hv₀_bd : ∀ y : Euc N, (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * |v₀ y| ≤ C₀ ^ (m / 2) := fun y => by
      rw [abs_of_pos (by dsimp only [v₀]; positivity)]
      have hbr_le : 1 + ‖y‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        rw [mul_add, mul_one]
        have h3 : ‖y‖ ^ (2 : ℕ) ≤ C₀ * (‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
        linarith [le_max_left (1 : ℝ) (a₀ ^ (2 : ℕ))]
      calc (1 + ‖y‖ ^ (2 : ℕ)) ^ (m / 2) * v₀ y
          ≤ (C₀ * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) * v₀ y := by gcongr
        _ = C₀ ^ (m / 2) * ((1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) *
              (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)) := by
            dsimp only [v₀]; rw [Real.mul_rpow hC₀.le (by positivity)]; ring
        _ = C₀ ^ (m / 2) := by
            rw [← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, mul_one]
    have hint_v := integrable_riesz_mul_signed
      (C := ((N : ℝ) + α) / m * κ ^ (-α) * C₀ ^ (m / 2) * (2 : ℝ) ^ (((N : ℝ) + α) / 2))
      hN hα0 hαN (by linarith : (N : ℝ) < (N : ℝ) + α) (by positivity)
      (fun y => ((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * v₀ y)
      (((continuous_const.mul ((continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
        fun y => Or.inl (by dsimp; positivity))).mul hv₀_cont).aestronglyMeasurable)
      (hdec_core v₀ (C₀ ^ (m / 2)) (by positivity) hv₀_bd) x
    have hsplit_int : (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * ψ y)) =
        (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * h_lim y)) +
        ((m / (2 * α)) * β_lim) * (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * v₀ y)) := by
      rw [← integral_const_mul, ← integral_add hint_h (hint_v.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only [ψ]; ring)
    have hv_eig : (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (((N : ℝ) + α) / m * (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * v₀ y)) =
        (((N : ℝ) + α) / m) * v₀ x := by
      have hpde_x : v₀ x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := hbubble_pde x
      rw [hpde_x, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hcomb : (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-α) * v₀ y =
          (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := by
        dsimp only [v₀]; rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [m]; ring
      dsimp only
      rw [mul_assoc (((N : ℝ) + α) / m), hcomb]; ring
    rw [hsplit_int, hv_eig]
    have h1 := hh_lim_eq x
    dsimp only [ψ]
    have hcancel : m / (2 * α) * β_lim * (((N : ℝ) + α) / m * v₀ x) =
        β_lim * v₀ x + m / (2 * α) * β_lim * v₀ x := by
      have : ((N : ℝ) + α) / (2 * α) = 1 + m / (2 * α) := by dsimp only [m]; field_simp [hα0.ne']; ring
      calc m / (2 * α) * β_lim * (((N : ℝ) + α) / m * v₀ x)
          = (((N : ℝ) + α) / (2 * α)) * (β_lim * v₀ x) := by field_simp [hm_pos.ne', hα0.ne']
        _ = (1 + m / (2 * α)) * (β_lim * v₀ x) := by rw [this]
        _ = β_lim * v₀ x + m / (2 * α) * β_lim * v₀ x := by ring
    linarith
  obtain ⟨γ, hγ⟩ := critical_hls_radial_nondegeneracy hN hα0 hαN ψ hψ_cont hψ_rad hψ_bd hψ_eq
  change ∀ x : Euc N, ψ x = γ * (1 - ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) /
    (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) at hγ
  -- Use G_lim 1 = 0 to prove β_lim = -(2 * α / m) * γ and h_lim = 2 * γ / (1 + ‖x‖^2 / a₀^2)^(m/2 + 1)
  have hβ_eq_γ : β_lim = -(2 * α / m) * γ := by
    have hrat_lim : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) / (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)))
        atTop (𝓝 (a₀ ^ (2 : ℕ))) := by
      have hz : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hnum : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ) + 1) atTop (𝓝 1) := by simpa using hz.add_const (1 : ℝ)
      have hden : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ) + (a₀ ^ (2 : ℕ))⁻¹) atTop (𝓝 ((a₀ ^ (2 : ℕ))⁻¹)) := by
        simpa using hz.add_const (a₀ ^ (2 : ℕ))⁻¹
      have hq := hnum.div hden (inv_ne_zero (sq_pos_of_pos ha₀_pos).ne')
      rw [div_inv_eq_mul, one_mul] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [Pi.div_apply]
      have hne1 : t ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos ht).ne'
      have hne2 : a₀ ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos ha₀_pos).ne'
      field_simp [hne1, hne2]
    have hv₀_far : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (m / 2) * v₀ (t • e₁)) atTop (𝓝 (a₀ ^ m)) := by
      have hpow : Tendsto (fun t : ℝ => ((1 + t ^ (2 : ℕ)) / (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2))
          atTop (𝓝 ((a₀ ^ (2 : ℕ)) ^ (m / 2))) :=
        (Real.continuousAt_rpow_const (a₀ ^ (2 : ℕ)) (m / 2) (Or.inl (sq_pos_of_pos ha₀_pos).ne')).tendsto.comp hrat_lim
      have ha_pow : (a₀ ^ (2 : ℕ)) ^ (m / 2) = a₀ ^ m := by
        rw [← Real.rpow_natCast a₀ 2, ← Real.rpow_mul ha₀_pos.le]; congr 1; ring
      rw [ha_pow] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [v₀]
      rw [norm_smul, Real.norm_of_nonneg ht.le, he₁, mul_one,
        Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_div]
    have hψ_far : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (m / 2) * ψ (t • e₁)) atTop (𝓝 (-γ * a₀ ^ m)) := by
      have hfrac_lim : Tendsto (fun t : ℝ => (1 - t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) / (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)))
          atTop (𝓝 (-1 : ℝ)) := by
        have hz : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hnum : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ) - (a₀ ^ (2 : ℕ))⁻¹) atTop (𝓝 (-(a₀ ^ (2 : ℕ))⁻¹)) := by
          simpa using hz.sub_const (a₀ ^ (2 : ℕ))⁻¹
        have hden : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ (2 : ℕ) + (a₀ ^ (2 : ℕ))⁻¹) atTop (𝓝 ((a₀ ^ (2 : ℕ))⁻¹)) := by
          simpa using hz.add_const (a₀ ^ (2 : ℕ))⁻¹
        have hq := hnum.div hden (inv_ne_zero (sq_pos_of_pos ha₀_pos).ne')
        rw [neg_div, div_self (inv_ne_zero (sq_pos_of_pos ha₀_pos).ne')] at hq
        refine hq.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [Pi.div_apply]
        have hne1 : t ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos ht).ne'
        have hne2 : a₀ ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos ha₀_pos).ne'
        field_simp [hne1, hne2]
      have hprod := (hfrac_lim.const_mul γ).mul hv₀_far
      rw [mul_neg_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hγ (t • e₁)]
      dsimp only [v₀]
      rw [norm_smul, Real.norm_of_nonneg ht.le, he₁, mul_one]
      have hbr_pos : 0 < 1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
      have hpow_add : (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) =
          (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        rw [Real.rpow_add hbr_pos, Real.rpow_one]
      rw [hpow_add, neg_div, Real.rpow_neg hbr_pos.le]
      field_simp [hbr_pos.ne', (Real.rpow_pos_of_pos hbr_pos (m / 2)).ne']
    have h2 : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (m / 2) * h_lim (t • e₁)) atTop
        (𝓝 ((-γ - (m / (2 * α)) * β_lim) * a₀ ^ m)) := by
      have hsub := hψ_far.sub (hv₀_far.const_mul ((m / (2 * α)) * β_lim))
      have heq_lim : -γ * a₀ ^ m - m / (2 * α) * β_lim * a₀ ^ m = (-γ - (m / (2 * α)) * β_lim) * a₀ ^ m := by ring
      rw [heq_lim] at hsub
      refine hsub.congr fun t => ?_
      dsimp only [ψ]; ring
    have heq0 := tendsto_nhds_unique hh_ray0 h2
    have hfactor : -γ - (m / (2 * α)) * β_lim = 0 :=
      (mul_eq_zero.mp heq0.symm).resolve_right (Real.rpow_pos_of_pos ha₀_pos m).ne'
    have h1' : (m / (2 * α)) * β_lim = -γ := by linarith
    calc β_lim = (2 * α / m) * ((m / (2 * α)) * β_lim) := by field_simp [hm_pos.ne', hα0.ne']
      _ = (2 * α / m) * (-γ) := by rw [h1']
      _ = -(2 * α / m) * γ := by ring
  have hh_lim_exact : ∀ x : Euc N,
      h_lim x = 2 * γ / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) := by
    intro x
    have hbr_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
    have hpow_add : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) =
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
      rw [Real.rpow_add hbr_pos, Real.rpow_one]
    have h1 : h_lim x = ψ x + γ * v₀ x := by
      dsimp only [ψ]; rw [hβ_eq_γ]
      have : m / (2 * α) * (-(2 * α / m) * γ) = -γ := by field_simp [hm_pos.ne', hα0.ne']
      rw [this]; ring
    rw [h1, hγ x]
    dsimp only [v₀]
    rw [hpow_add, neg_div, Real.rpow_neg hbr_pos.le]
    field_simp [hbr_pos.ne', (Real.rpow_pos_of_pos hbr_pos (m / 2)).ne']
    ring
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rcases hnonzero with ⟨x, hx⟩ | hβ_ne
    · exact hx (by rw [hh_lim_exact x, h0]; simp)
    · exact hβ_ne (by rw [hβ_eq_γ, h0, mul_zero])
  exact ⟨γ, hγ_ne, hβ_eq_γ, hh_lim_exact⟩

end TfcTf023

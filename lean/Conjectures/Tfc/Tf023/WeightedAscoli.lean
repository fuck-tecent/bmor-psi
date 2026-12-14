import Mathlib
import Conjectures.Tfc.Tf023.RieszEstimates

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

set_option maxHeartbeats 800000 in
lemma arzela_ascoli_weighted_compact {N : ℕ} {α γ₀ β C_f C_w2 : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hγ₀_gtN : (N : ℝ) < γ₀) (hβ_gtN : (N : ℝ) < β) (hC_f : 0 ≤ C_f) (hC_w2 : 0 ≤ C_w2)
    (j₀ : ℕ)
    (h_seq fWh f2 V₂ : ℕ → Euc N → ℝ) (β_seq ρ : ℕ → ℝ)
    (hnorm_sum_one : ∀ j ≥ j₀,
      (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |h_seq j x|) + |β_seq j| = 1)
    (hh_bd : ∀ j ≥ j₀, ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |h_seq j x| ≤ 1)
    (hβ_bd : ∀ j ≥ j₀, |β_seq j| ≤ 1)
    (hWh_meas : ∀ j ≥ j₀, AEStronglyMeasurable (fWh j) volume)
    (hfWh_bd : ∀ j ≥ j₀, ∀ y : Euc N, |fWh j y| ≤ C_f * (1 + ‖y‖) ^ (-γ₀))
    (hf2_meas : ∀ j ≥ j₀, AEStronglyMeasurable (f2 j) volume)
    (hf2_bd : ∀ j ≥ j₀, ∀ y : Euc N, |f2 j y| ≤ C_w2 * (1 + ‖y‖) ^ (-β))
    (hV₂_eq : ∀ j ≥ j₀, ∀ x : Euc N, V₂ j x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * f2 j y)
    (hh_eq : ∀ j ≥ j₀, ∀ x : Euc N,
      h_seq j x = (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * fWh j y) + β_seq j * V₂ j x)
    (hh_rad : ∀ j, ∃ g : ℝ → ℝ, ∀ x : Euc N, h_seq j x = g ‖x‖)
    (hρ_pos : ∀ j, 0 < ρ j)
    (hρ_top : Tendsto ρ atTop atTop)
    (hh_zero_rho : ∀ j ≥ j₀, h_seq j (ρ j • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : Euc N)) = 0) :
    ∃ (φ : ℕ → ℕ) (β_lim : ℝ) (h_lim : Euc N → ℝ),
      StrictMono φ ∧ (∀ n, j₀ ≤ φ n) ∧
      Continuous h_lim ∧
      (∃ g : ℝ → ℝ, ∀ x : Euc N, h_lim x = g ‖x‖) ∧
      (∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x : Euc N,
        (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |h_seq (φ n) x - h_lim x| < e) ∧
      (∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) * |h_lim x| ≤ 1) ∧
      Tendsto (fun n => β_seq (φ n)) atTop (𝓝 β_lim) ∧
      ((∃ x : Euc N, h_lim x ≠ 0) ∨ β_lim ≠ 0) ∧
      Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (((N : ℝ) - α) / 2) *
        h_lim (t • (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : Euc N))) atTop (𝓝 0) := by
  let m := (N : ℝ) - α
  let c := TfcTf000.rieszConstant N α
  let e₁ : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  -- Compactified radial functions G_n on I := [0, 1] for Arzelà-Ascoli
  let I := Set.Icc (0 : ℝ) 1
  let G_val : ℕ → I → ℝ := fun n u =>
    if u.1 < 1 then
      (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) ((u.1 / (1 - u.1)) • e₁)
    else
      c * (∫ y : Euc N, fWh (n + j₀) y) +
        β_seq (n + j₀) * (c * ∫ y : Euc N, f2 (n + j₀) y)
  -- Uniform equicontinuity of {G_val n} on [0, 1] (which also proves continuity of each G_val n!)
  have hG_equi : ∀ u₀ : I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : I, dist u u₀ < δ → ∀ n : ℕ, |G_val n u - G_val n u₀| < ε := by
    intro u₀ ε hε
    rcases lt_or_eq_of_le u₀.2.2 with hu₀_lt | hu₀_eq
    · -- Interior/left point u₀ < 1
      let r₀ : ℝ := (1 - u₀.1) / 2
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
      let T_max : ℝ := 1 / r₀
      have hT_max_pos : 0 < T_max := by positivity
      let M_wt : ℝ := (1 + T_max ^ (2 : ℕ)) ^ (m / 2)
      have hM_wt_pos : 0 < M_wt := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁_f⟩ := riesz_conv_equicontinuous hN hα0 hαN hγ₀_gtN hC_f
        (ε / (4 * M_wt)) (by positivity)
      obtain ⟨δ₂, hδ₂_pos, hδ₂_w⟩ := riesz_conv_equicontinuous hN hα0 hαN hβ_gtN hC_w2
        (ε / (4 * M_wt)) (by positivity)
      have ht_cont : ContinuousAt (fun t : ℝ => t / (1 - t)) u₀.1 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hu₀_lt.ne')
      have hwt_cont : ContinuousAt (fun t : ℝ => (1 + (t / (1 - t)) ^ (2 : ℕ)) ^ (m / 2)) u₀.1 :=
        ((continuousAt_const.add (ht_cont.pow 2)).rpow_const (Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'))
      obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.continuousAt_iff.mp ht_cont (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
      obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.continuousAt_iff.mp hwt_cont (ε / 2) (half_pos hε)
      refine ⟨min r₀ (min δ_t δ_w), lt_min hr₀_pos (lt_min hδ_t_pos hδ_w_pos), fun u hu n => ?_⟩
      have hu_r₀ : |u.1 - u₀.1| < r₀ := by
        have := hu.trans_le (min_le_left _ _); simpa [Subtype.dist_eq, Real.dist_eq] using this
      have hu_lt : u.1 < 1 := by dsimp only [r₀] at hu_r₀; linarith [(abs_lt.mp hu_r₀).2]
      have hu_t : |u.1 / (1 - u.1) - u₀.1 / (1 - u₀.1)| < min δ₁ δ₂ := by
        have h := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simpa [Real.dist_eq] using hδ_t (by simpa [Subtype.dist_eq] using h)
      have hu_w : |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) - (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2)| < ε / 2 := by
        have h := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [Real.dist_eq] using hδ_w (by simpa [Subtype.dist_eq] using h)
      have hu_T : u.1 / (1 - u.1) ≤ T_max := by
        dsimp only [T_max]
        have h1 : r₀ < 1 - u.1 := by dsimp only [r₀] at hu_r₀ ⊢; linarith [(abs_lt.mp hu_r₀).2]
        exact div_le_div₀ zero_le_one u.2.2 hr₀_pos h1.le
      have hwt_le : (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) ≤ M_wt := by
        have hu_nn : 0 ≤ u.1 / (1 - u.1) := div_nonneg u.2.1 (by linarith)
        dsimp only [M_wt]
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        nlinarith
      let x := (u.1 / (1 - u.1)) • e₁
      let x₀ := (u₀.1 / (1 - u₀.1)) • e₁
      have hxx₀ : ‖x - x₀‖ < min δ₁ δ₂ := by
        dsimp only [x, x₀]; rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₁, mul_one]; exact hu_t
      have hj : j₀ ≤ n + j₀ := Nat.le_add_left j₀ n
      have hh_diff : |h_seq (n + j₀) x - h_seq (n + j₀) x₀| < ε / (2 * M_wt) := by
        rw [hh_eq (n + j₀) hj x, hh_eq (n + j₀) hj x₀]
        have hrew : ((∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) +
              β_seq (n + j₀) * V₂ (n + j₀) x) -
            ((∫ y : Euc N, TfcTf000.rieszKernel N α (x₀ - y) * (fWh (n + j₀) y)) +
              β_seq (n + j₀) * V₂ (n + j₀) x₀) =
            ((∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
              (∫ y : Euc N, TfcTf000.rieszKernel N α (x₀ - y) * (fWh (n + j₀) y))) +
            β_seq (n + j₀) * (V₂ (n + j₀) x - V₂ (n + j₀) x₀) := by ring
        rw [hrew]
        have h1 := hδ₁_f (fun y => fWh (n + j₀) y) (hWh_meas _ hj)
          (fun y => hfWh_bd _ hj y) x x₀ (hxx₀.trans_le (min_le_left _ _))
        have h2 := hδ₂_w (f2 (n + j₀)) (hf2_meas _ hj) (hf2_bd _ hj)
          x x₀ (hxx₀.trans_le (min_le_right _ _))
        rw [← hV₂_eq _ hj x, ← hV₂_eq _ hj x₀] at h2
        calc _ ≤ |(∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
                (∫ y : Euc N, TfcTf000.rieszKernel N α (x₀ - y) * (fWh (n + j₀) y))| +
                |β_seq (n + j₀) * (V₂ (n + j₀) x - V₂ (n + j₀) x₀)| := abs_add_le _ _
          _ = |(∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
                (∫ y : Euc N, TfcTf000.rieszKernel N α (x₀ - y) * (fWh (n + j₀) y))| +
                |β_seq (n + j₀)| * |V₂ (n + j₀) x - V₂ (n + j₀) x₀| := by rw [abs_mul]
          _ ≤ |(∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
                (∫ y : Euc N, TfcTf000.rieszKernel N α (x₀ - y) * (fWh (n + j₀) y))| +
                1 * |V₂ (n + j₀) x - V₂ (n + j₀) x₀| := by gcongr; exact hβ_bd _ hj
          _ < ε / (4 * M_wt) + 1 * (ε / (4 * M_wt)) := add_lt_add h1 (by linarith)
          _ = ε / (2 * M_wt) := by ring
      have hh₀_le1 : |h_seq (n + j₀) x₀| ≤ 1 := by
        have h1 := hh_bd (n + j₀) hj x₀
        have hge1 : 1 ≤ (1 + ‖x₀‖ ^ (2 : ℕ)) ^ (m / 2) := Real.one_le_rpow (by linarith [sq_nonneg ‖x₀‖]) (by positivity)
        nlinarith [abs_nonneg (h_seq (n + j₀) x₀)]
      dsimp only [G_val]
      simp only [hu_lt, hu₀_lt, ↓reduceIte]
      have hsplit : (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) x -
          (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) x₀ =
          (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * (h_seq (n + j₀) x - h_seq (n + j₀) x₀) +
          ((1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) - (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2)) *
            h_seq (n + j₀) x₀ := by ring
      change |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) x -
          (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) x₀| < ε
      rw [hsplit]
      calc _ ≤ |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * (h_seq (n + j₀) x - h_seq (n + j₀) x₀)| +
              |((1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) - (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2)) *
                h_seq (n + j₀) x₀| := abs_add_le _ _
        _ = (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * |h_seq (n + j₀) x - h_seq (n + j₀) x₀| +
              |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) - (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2)| *
                |h_seq (n + j₀) x₀| := by
            rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) by positivity)]
        _ < M_wt * (ε / (2 * M_wt)) + (ε / 2) * 1 := by
              have h1 : (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * |h_seq (n + j₀) x - h_seq (n + j₀) x₀| <
                  M_wt * (ε / (2 * M_wt)) :=
                (mul_le_mul_of_nonneg_right hwt_le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hh_diff hM_wt_pos)
              have h2 : |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) - (1 + (u₀.1 / (1 - u₀.1)) ^ (2 : ℕ)) ^ (m / 2)| *
                  |h_seq (n + j₀) x₀| < (ε / 2) * 1 :=
                (mul_le_mul_of_nonneg_left hh₀_le1 (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hu_w zero_lt_one)
              linarith
        _ = ε := by field_simp [hM_wt_pos.ne']; ring
    · -- Right endpoint u₀ = 1: uniform far-field control!
      obtain ⟨R₁, hR₁_pos, hfar₁⟩ := riesz_conv_far_weighted_uniform hN hα0 hαN hγ₀_gtN hC_f (ε / 2) (half_pos hε)
      obtain ⟨R₂, hR₂_pos, hfar₂⟩ := riesz_conv_far_weighted_uniform hN hα0 hαN hβ_gtN hC_w2 (ε / 2) (half_pos hε)
      let R₀ : ℝ := max R₁ R₂
      have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hR₁_pos (le_max_left _ _)
      let δ : ℝ := 1 / (R₀ + 1)
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun u hu n => ?_⟩
      rcases lt_or_eq_of_le u.2.2 with hu_lt | hu_eq
      · have hj : j₀ ≤ n + j₀ := Nat.le_add_left j₀ n
        have hu_dist : 1 - u.1 < δ := by
          have : |u.1 - 1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq, hu₀_eq] using hu
          rw [abs_of_neg (by linarith)] at this; linarith
        have ht_ge : R₀ ≤ u.1 / (1 - u.1) := by
          rw [le_div_iff₀ (by linarith : 0 < 1 - u.1)]
          have h1 : 1 - u.1 < 1 / (R₀ + 1) := hu_dist
          have h2 : (1 - u.1) * (R₀ + 1) < 1 := (lt_div_iff₀ (by positivity)).mp h1
          linarith
        let x := (u.1 / (1 - u.1)) • e₁
        have hx_norm : ‖x‖ = u.1 / (1 - u.1) := by
          dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg u.2.1 (by linarith)), he₁, mul_one]
        have h1 := hfar₁ (fun y => fWh (n + j₀) y) (hWh_meas _ hj)
          (fun y => hfWh_bd _ hj y) x (by rw [hx_norm]; exact (le_max_left _ _).trans ht_ge)
        have h2 := hfar₂ (f2 (n + j₀)) (hf2_meas _ hj) (hf2_bd _ hj)
          x (by rw [hx_norm]; exact (le_max_right _ _).trans ht_ge)
        rw [← hV₂_eq _ hj x] at h2
        dsimp only [G_val]
        have hu₀_nlt : ¬ u₀.1 < 1 := by rw [hu₀_eq]; exact lt_irrefl 1
        simp only [hu_lt, hu₀_nlt, ↓reduceIte]
        change |(1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) * h_seq (n + j₀) x -
          (c * (∫ y : Euc N, fWh (n + j₀) y) +
            β_seq (n + j₀) * (c * ∫ y : Euc N, f2 (n + j₀) y))| < ε
        rw [← hx_norm, hh_eq (n + j₀) hj x, mul_add]
        have hrew : ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
              (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) +
              (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (β_seq (n + j₀) * V₂ (n + j₀) x)) -
            (c * (∫ y : Euc N, fWh (n + j₀) y) +
              β_seq (n + j₀) * (c * ∫ y : Euc N, f2 (n + j₀) y)) =
            ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
              (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
              c * (∫ y : Euc N, fWh (n + j₀) y)) +
            β_seq (n + j₀) * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * V₂ (n + j₀) x -
              c * ∫ y : Euc N, f2 (n + j₀) y) := by ring
        rw [hrew]
        calc _ ≤ |(1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
                (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
                c * (∫ y : Euc N, fWh (n + j₀) y)| +
                |β_seq (n + j₀)| * |(1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * V₂ (n + j₀) x -
                  c * ∫ y : Euc N, f2 (n + j₀) y| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |(1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
                (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (fWh (n + j₀) y)) -
                c * (∫ y : Euc N, fWh (n + j₀) y)| +
                1 * |(1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * V₂ (n + j₀) x -
                  c * ∫ y : Euc N, f2 (n + j₀) y| := by gcongr; exact hβ_bd _ hj
          _ < ε / 2 + 1 * (ε / 2) := add_lt_add h1 (by linarith)
          _ = ε := by ring
      · have heq_u : u = u₀ := Subtype.ext (hu_eq.trans hu₀_eq.symm)
        rw [heq_u, sub_self, abs_zero]; exact hε
  -- Package G_n as BoundedContinuousFunction I ℝ and apply Arzelà-Ascoli!
  have hG_cont : ∀ n : ℕ, Continuous (G_val n) := fun n => by
    rw [Metric.continuous_iff]
    intro u₀ ε hε
    obtain ⟨δ, hδ, h⟩ := hG_equi u₀ ε hε
    exact ⟨δ, hδ, fun u hu => by rw [Real.dist_eq]; exact h u hu n⟩
  have hG_bd : ∀ n : ℕ, ∀ u : I, G_val n u ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n u
    rcases lt_or_eq_of_le u.2.2 with hu_lt | hu_eq
    · have hj : j₀ ≤ n + j₀ := Nat.le_add_left j₀ n
      have h1 := hh_bd (n + j₀) hj ((u.1 / (1 - u.1)) • e₁)
      have hx_norm : ‖(u.1 / (1 - u.1)) • e₁‖ = u.1 / (1 - u.1) := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg u.2.1 (by linarith)), he₁, mul_one]
      rw [hx_norm] at h1
      dsimp only [G_val]
      simp only [hu_lt, ↓reduceIte]
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (show (0 : ℝ) < (1 + (u.1 / (1 - u.1)) ^ (2 : ℕ)) ^ (m / 2) by positivity)]
      exact h1
    · -- At u = 1, G_val n 1 is limit of G_val n u as u → 1⁻, so also in [-1, 1]!
      have hu_tend : Tendsto (fun k : ℕ => (⟨1 - 1 / ((k : ℝ) + 2), by
          constructor
          · have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) this.le
            linarith
          · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            linarith⟩ : I)) atTop (𝓝 u) := by
        rw [tendsto_subtype_rng, hu_eq]
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      have hG_lim := (hG_cont n).continuousAt.tendsto.comp hu_tend
      refine isClosed_Icc.mem_of_tendsto hG_lim (Eventually.of_forall fun k => ?_)
      simp only [Function.comp_def]
      have hk_lt : (1 - 1 / ((k : ℝ) + 2)) < 1 := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hj : j₀ ≤ n + j₀ := Nat.le_add_left j₀ n
      have h1 := hh_bd (n + j₀) hj (((1 - 1 / ((k : ℝ) + 2)) / (1 - (1 - 1 / ((k : ℝ) + 2)))) • e₁)
      have hnn : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) / (1 - (1 - 1 / ((k : ℝ) + 2))) := by
        refine div_nonneg ?_ (by linarith)
        have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hx_norm : ‖((1 - 1 / ((k : ℝ) + 2)) / (1 - (1 - 1 / ((k : ℝ) + 2)))) • e₁‖ =
          (1 - 1 / ((k : ℝ) + 2)) / (1 - (1 - 1 / ((k : ℝ) + 2))) := by
        rw [norm_smul, Real.norm_of_nonneg hnn, he₁, mul_one]
      rw [hx_norm] at h1
      dsimp only [G_val]
      simp only [hk_lt, ↓reduceIte]
      rw [Set.mem_Icc, ← abs_le, abs_mul,
        abs_of_pos (show (0 : ℝ) < (1 + ((1 - 1 / ((k : ℝ) + 2)) / (1 - (1 - 1 / ((k : ℝ) + 2)))) ^ (2 : ℕ)) ^ (m / 2) by positivity)]
      exact h1
  let G_bcf : ℕ → BoundedContinuousFunction I ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨G_val n, hG_cont n⟩
  have hA_compact : IsCompact (closure (Set.range G_bcf)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc (Set.range G_bcf) ?_ ?_
    · rintro _ u ⟨n, rfl⟩
      exact hG_bd n u
    · intro u₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, heq⟩ := hG_equi u₀ ε hε
      refine ⟨δ, hδ, fun u hu f => ?_⟩
      rcases f.2 with ⟨n, hn⟩
      have hfn : f.1 = G_bcf n := hn.symm
      rw [hfn, Real.dist_eq, abs_sub_comm]
      exact heq u hu n
  obtain ⟨G_lim, _, ψ₁, hψ₁_mono, hG_tend⟩ := hA_compact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  -- Extract further subsequence so β_seq ((ψ₁ n) + j₀) → β_lim
  obtain ⟨β_lim, _, ψ₂, hψ₂_mono, hβ_tend⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => β_seq (ψ₁ n + j₀))
    (fun n => abs_le.mp (hβ_bd (ψ₁ n + j₀) (Nat.le_add_left j₀ _)))
  let φ : ℕ → ℕ := fun n => ψ₁ (ψ₂ n) + j₀
  have hφ_mono : StrictMono φ := (hψ₁_mono.comp hψ₂_mono).add_const j₀
  have hG_sub : Tendsto (fun n => G_bcf (ψ₁ (ψ₂ n))) atTop (𝓝 G_lim) := hG_tend.comp hψ₂_mono.tendsto_atTop
  have hβ_sub : Tendsto (fun n => β_seq (φ n)) atTop (𝓝 β_lim) := hβ_tend
  -- Define limit function h on Euc N from G_lim
  let toI : Euc N → I := fun x => ⟨‖x‖ / (1 + ‖x‖),
    div_nonneg (norm_nonneg x) (by positivity),
    div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have htoI_lt : ∀ x : Euc N, (toI x).1 < 1 := fun x => by
    dsimp only [toI]; rw [div_lt_one (by positivity)]; linarith
  have htoI_inv : ∀ x : Euc N, (toI x).1 / (1 - (toI x).1) = ‖x‖ := fun x => by
    dsimp only [toI]
    have hden : (1 : ℝ) + ‖x‖ ≠ 0 := by positivity
    field_simp [hden]; ring
  let h_lim : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) * G_lim (toI x)
  have hh_lim_cont : Continuous h_lim := by
    have htoI_cont : Continuous toI :=
      (continuous_norm.div (continuous_const.add continuous_norm)
        fun x => (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne').subtype_mk _
    exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (by dsimp; positivity)).mul
      (G_lim.continuous.comp htoI_cont)
  have hh_lim_rad : ∃ g : ℝ → ℝ, ∀ x : Euc N, h_lim x = g ‖x‖ := by
    refine ⟨fun t => (1 + t ^ (2 : ℕ)) ^ (-m / 2) * G_lim ⟨max t 0 / (1 + max t 0),
        div_nonneg (le_max_right _ _) (by positivity),
        div_le_one_of_le₀ (by linarith [le_max_right t 0]) (by positivity)⟩, fun x => ?_⟩
    dsimp only [h_lim, toI]
    congr 2; ext; simp
  -- Weighted uniform convergence of h_seq (φ n) to h_lim!
  have hh_unif : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x : Euc N,
      (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq (φ n) x - h_lim x| < e := by
    intro e he
    filter_upwards [(Metric.tendsto_nhds.mp hG_sub) e he] with n hn x
    have hpt := BoundedContinuousFunction.dist_coe_le_dist (toI x) (f := G_bcf (ψ₁ (ψ₂ n))) (g := G_lim)
    have hdist_lt : |G_val (ψ₁ (ψ₂ n)) (toI x) - G_lim (toI x)| < e := by
      rw [← Real.dist_eq]; exact hpt.trans_lt hn
    have hrad_eq : h_seq (φ n) x = h_seq (φ n) (‖x‖ • e₁) := by
      obtain ⟨g, hg⟩ := hh_rad (φ n)
      rw [hg x, hg (‖x‖ • e₁), norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₁, mul_one]
    have hG_eq : G_val (ψ₁ (ψ₂ n)) (toI x) = (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * h_seq (φ n) x := by
      dsimp only [G_val]
      simp only [htoI_lt x, ↓reduceIte]
      rw [htoI_inv x, ← hrad_eq]
    have hG_lim_eq : G_lim (toI x) = (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * h_lim x := by
      dsimp only [h_lim]
      rw [← mul_assoc, ← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [hG_eq, hG_lim_eq, ← mul_sub, abs_mul,
      abs_of_pos (show (0 : ℝ) < (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) by positivity)] at hdist_lt
    exact hdist_lt
  have hh_lim_bd : ∀ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_lim x| ≤ 1 := by
    intro x
    have hG_le : |G_lim (toI x)| ≤ 1 := by
      have h1 : G_lim (toI x) ∈ Set.Icc (-1 : ℝ) 1 := by
        have hpt_tend : Tendsto (fun n => G_bcf (ψ₁ (ψ₂ n)) (toI x)) atTop (𝓝 (G_lim (toI x))) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hG_sub) ε hε)
          exact ⟨N₀, fun n hn => (BoundedContinuousFunction.dist_coe_le_dist (toI x)).trans_lt (hN₀ n hn)⟩
        exact isClosed_Icc.mem_of_tendsto hpt_tend (Eventually.of_forall fun n => hG_bd _ _)
      exact abs_le.mpr h1
    dsimp only [h_lim]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) by positivity),
      ← mul_assoc, ← Real.rpow_add (by positivity),
      show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, one_mul]
    exact hG_le
  -- Non-vanishing: (h_lim, β_lim) ≠ (0, 0)
  have hnonzero : (∃ x : Euc N, h_lim x ≠ 0) ∨ β_lim ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hh0, hβ0⟩ := hboth
    obtain ⟨n, hn1, hn2⟩ := ((hh_unif (1 / 4) (by norm_num)).and
      ((Metric.tendsto_nhds.mp hβ_sub) (1 / 4) (by norm_num))).exists
    have hsup_le : (⨆ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_seq (φ n) x|) ≤ 1 / 4 := by
      refine ciSup_le fun x => ?_
      have h := hn1 x
      rw [hh0 x, sub_zero] at h
      exact h.le
    have hβ_lt : |β_seq (φ n)| < 1 / 4 := by simpa [Real.dist_eq, hβ0] using hn2
    have hsum1 := hnorm_sum_one (φ n) (Nat.le_add_left j₀ _)
    linarith
  -- Boundary condition at infinity: G_lim ⟨1, _⟩ = 0
  have hG1_zero : G_lim ⟨1, by norm_num, le_rfl⟩ = 0 := by
    let u1 : I := ⟨1, by norm_num, le_rfl⟩
    have hu_seq_tend : Tendsto (fun n => toI (ρ (φ n) • e₁)) atTop (𝓝 u1) := by
      rw [tendsto_subtype_rng]
      have hρ_sub : Tendsto (fun n => ρ (φ n)) atTop atTop := hρ_top.comp hφ_mono.tendsto_atTop
      have h1 : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝 1) := by
        have hz : Tendsto (fun t : ℝ => (1 : ℝ) / (1 + t)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 tendsto_id)
        have hsub : Tendsto (fun t : ℝ => (1 : ℝ) - 1 / (1 + t)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hz
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hden : (1 : ℝ) + t ≠ 0 := by linarith
        field_simp [hden]; ring
      have hcomp := h1.comp hρ_sub
      refine hcomp.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_def, toI, norm_smul, Real.norm_of_nonneg (hρ_pos (φ n)).le, he₁, mul_one]
    have hlim1 : Tendsto (fun n => G_lim (toI (ρ (φ n) • e₁))) atTop (𝓝 (G_lim u1)) :=
      G_lim.continuous.continuousAt.tendsto.comp hu_seq_tend
    have hzero_seq : ∀ n, G_val (ψ₁ (ψ₂ n)) (toI (ρ (φ n) • e₁)) = 0 := fun n => by
      dsimp only [G_val]
      simp only [htoI_lt _, ↓reduceIte]
      rw [htoI_inv _]
      have hnorm : ‖ρ (φ n) • e₁‖ = ρ (φ n) := by
        rw [norm_smul, Real.norm_of_nonneg (hρ_pos (φ n)).le, he₁, mul_one]
      rw [hnorm]
      rw [hh_zero_rho (φ n) (Nat.le_add_left j₀ _), mul_zero]
    have hlim0 : Tendsto (fun n => G_lim (toI (ρ (φ n) • e₁))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hG_sub) ε hε)
      refine ⟨N₀, fun n hn => ?_⟩
      have hpt := BoundedContinuousFunction.dist_coe_le_dist (toI (ρ (φ n) • e₁))
        (f := G_bcf (ψ₁ (ψ₂ n))) (g := G_lim)
      have hlt : |G_val (ψ₁ (ψ₂ n)) (toI (ρ (φ n) • e₁)) - G_lim (toI (ρ (φ n) • e₁))| < ε := by
        rw [← Real.dist_eq]; exact hpt.trans_lt (hN₀ n hn)
      rw [hzero_seq n, zero_sub, abs_neg] at hlt
      simpa [Real.dist_eq] using hlt
    exact tendsto_nhds_unique hlim1 hlim0
  have hh_ray0 : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (m / 2) * h_lim (t • e₁)) atTop (𝓝 0) := by
    rw [← hG1_zero]
    have hu_t : Tendsto (fun t : ℝ => toI (t • e₁)) atTop (𝓝 ⟨1, by norm_num, le_rfl⟩) := by
      rw [tendsto_subtype_rng]
      have hz : Tendsto (fun t : ℝ => (1 : ℝ) / (1 + t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 tendsto_id)
      have hsub : Tendsto (fun t : ℝ => (1 : ℝ) - 1 / (1 + t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hz
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [toI]; rw [norm_smul, Real.norm_of_nonneg ht.le, he₁, mul_one]
      have hden : (1 : ℝ) + t ≠ 0 := by linarith
      field_simp [hden]; ring
    have hcomp := G_lim.continuous.continuousAt.tendsto.comp hu_t
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_def, h_lim]
    rw [norm_smul, Real.norm_of_nonneg ht.le, he₁, mul_one, ← mul_assoc,
      ← Real.rpow_add (by positivity), show m / 2 + -m / 2 = 0 by ring, Real.rpow_zero, one_mul]
  exact ⟨φ, β_lim, h_lim, hφ_mono, fun n => Nat.le_add_left j₀ _, hh_lim_cont, hh_lim_rad, hh_unif, hh_lim_bd, hβ_sub, hnonzero, hh_ray0⟩

end TfcTf023

import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortIntervalPrimeSum

/-!
# Short-Interval Constancy of Rough Main-Term Weight `roughMainH`

Proves `primeProdSet_roughMainH_constancy`: the rough main-term weight
`roughMainH A0 (primeProdSet r U_lo P_hi) D v` is constant across
`v ∈ [X / (log X)^4, X]` up to `O((∑ α₀ ∈ A0, 1 / N(α₀)) * (log(log X) + 1)^2 / (log X)^3)`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 3: Rough Main-Term Weight `roughMainH` & Short-Interval Constancy -/

/-- The `m`-sum weight appearing in the tiled rough main term:
    `H(A0, M_set, D, v) = ∑_{m ∈ M_set, v/(2D) < m ≤ v/D} idealTypeIDensityMul m * convDensitySum A0 (v / m)`. -/
def roughMainH (A0 : Finset CubicInt) (M_set : Finset ℕ) (D v : ℝ) : ℝ :=
  ∑ m ∈ M_set.filter (fun m : ℕ => v / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ v / D),
    idealTypeIDensityMul m * convDensitySum A0 (v / (m : ℝ))

lemma convDensitySum_lipschitz {τ D d₁ d₂ : ℝ} {A0 : Finset CubicInt}
    (hτ0 : 0 < τ) (hD16 : 16 ≤ D) (hd1 : D ≤ d₁) (hd12 : d₁ ≤ d₂) (_hd2 : d₂ ≤ 2 * D)
    (hA0 : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ)) :
    |convDensitySum A0 d₂ - convDensitySum A0 d₁| ≤
      (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) * ((d₂ - d₁) / (D * (2 * τ * Real.log D) ^ 2)) := by
  have hDpos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
  unfold convDensitySum
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ α₀ ∈ A0, |1 / ((α₀.norm.natAbs : ℝ) * Real.log (d₂ / (α₀.norm.natAbs : ℝ))) -
        1 / ((α₀.norm.natAbs : ℝ) * Real.log (d₁ / (α₀.norm.natAbs : ℝ)))|
      ≤ ∑ α₀ ∈ A0, ((1 : ℝ) / (α₀.norm.natAbs : ℝ)) * ((d₂ - d₁) / (D * (2 * τ * Real.log D) ^ 2)) := by
        refine Finset.sum_le_sum fun α₀ hα₀ => ?_
        have ⟨hdom, hna_le⟩ := hA0 α₀ hα₀
        have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
          exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
        have h1_ge : D ^ (2 * τ) ≤ d₁ / (α₀.norm.natAbs : ℝ) := by
          rw [le_div_iff₀ hd0_pos]
          have h := mul_le_mul_of_nonneg_left hna_le (Real.rpow_pos_of_pos hDpos (2 * τ)).le
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h; linarith
        have hlog1_ge : 2 * τ * Real.log D ≤ Real.log (d₁ / (α₀.norm.natAbs : ℝ)) := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hDpos (2 * τ)) h1_ge
          rwa [Real.log_rpow hDpos] at this
        have hlog1_pos : 0 < Real.log (d₁ / (α₀.norm.natAbs : ℝ)) := lt_of_lt_of_le (by positivity) hlog1_ge
        have hlog2_ge : Real.log (d₁ / (α₀.norm.natAbs : ℝ)) ≤ Real.log (d₂ / (α₀.norm.natAbs : ℝ)) :=
          Real.log_le_log (div_pos (by linarith) hd0_pos) (div_le_div_of_nonneg_right hd12 hd0_pos.le)
        have hlog2_pos : 0 < Real.log (d₂ / (α₀.norm.natAbs : ℝ)) := lt_of_lt_of_le hlog1_pos hlog2_ge
        have hlog_diff : Real.log (d₂ / (α₀.norm.natAbs : ℝ)) - Real.log (d₁ / (α₀.norm.natAbs : ℝ)) ≤
            (d₂ - d₁) / D := by
          rw [← Real.log_div (div_pos (by linarith) hd0_pos).ne' (div_pos (by linarith) hd0_pos).ne']
          have hdiv_eq : (d₂ / (α₀.norm.natAbs : ℝ)) / (d₁ / (α₀.norm.natAbs : ℝ)) = d₂ / d₁ := by
            field_simp [hd0_pos.ne', (show d₁ ≠ 0 by linarith)]
          rw [hdiv_eq]
          have hle1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < d₂) (by linarith : 0 < d₁))
          have hsub : d₂ / d₁ - 1 = (d₂ - d₁) / d₁ := by field_simp [(show d₁ ≠ 0 by linarith)]
          rw [hsub] at hle1
          exact le_trans hle1 (div_le_div_of_nonneg_left (by linarith) hDpos hd1)
        have hrew : 1 / ((α₀.norm.natAbs : ℝ) * Real.log (d₂ / (α₀.norm.natAbs : ℝ))) -
              1 / ((α₀.norm.natAbs : ℝ) * Real.log (d₁ / (α₀.norm.natAbs : ℝ))) =
            -((1 : ℝ) / (α₀.norm.natAbs : ℝ)) *
              ((Real.log (d₂ / (α₀.norm.natAbs : ℝ)) - Real.log (d₁ / (α₀.norm.natAbs : ℝ))) /
                (Real.log (d₁ / (α₀.norm.natAbs : ℝ)) * Real.log (d₂ / (α₀.norm.natAbs : ℝ)))) := by
          field_simp [hd0_pos.ne', hlog1_pos.ne', hlog2_pos.ne']; ring
        rw [hrew, neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity),
          abs_of_nonneg (div_nonneg (by linarith) (mul_pos hlog1_pos hlog2_pos).le)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hden_ge : (2 * τ * Real.log D) ^ 2 ≤
            Real.log (d₁ / (α₀.norm.natAbs : ℝ)) * Real.log (d₂ / (α₀.norm.natAbs : ℝ)) := by
          rw [sq]; exact mul_le_mul hlog1_ge (le_trans hlog1_ge hlog2_ge) (by positivity) hlog1_pos.le
        calc (Real.log (d₂ / (α₀.norm.natAbs : ℝ)) - Real.log (d₁ / (α₀.norm.natAbs : ℝ))) /
              (Real.log (d₁ / (α₀.norm.natAbs : ℝ)) * Real.log (d₂ / (α₀.norm.natAbs : ℝ)))
            ≤ ((d₂ - d₁) / D) / (2 * τ * Real.log D) ^ 2 :=
              div_le_div₀ (by positivity) hlog_diff (by positivity) hden_ge
          _ = (d₂ - d₁) / (D * (2 * τ * Real.log D) ^ 2) := by ring
    _ = (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) * ((d₂ - d₁) / (D * (2 * τ * Real.log D) ^ 2)) :=
        (Finset.sum_mul _ _ _).symm

lemma convDensitySum_le_of_ge {τ D d : ℝ} {A0 : Finset CubicInt}
    (hτ0 : 0 < τ) (hD16 : 16 ≤ D) (hd : D ≤ d)
    (hA0 : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ)) :
    0 ≤ convDensitySum A0 d ∧
    convDensitySum A0 d ≤ (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) := by
  have hDpos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
  have hpt : ∀ α₀ ∈ A0,
      0 ≤ 1 / ((α₀.norm.natAbs : ℝ) * Real.log (d / (α₀.norm.natAbs : ℝ))) ∧
      1 / ((α₀.norm.natAbs : ℝ) * Real.log (d / (α₀.norm.natAbs : ℝ))) ≤
        ((1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) := by
    intro α₀ hα₀
    have ⟨hdom, hna_le⟩ := hA0 α₀ hα₀
    have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
    have h1_ge : D ^ (2 * τ) ≤ d / (α₀.norm.natAbs : ℝ) := by
      rw [le_div_iff₀ hd0_pos]
      have h := mul_le_mul_of_nonneg_left hna_le (Real.rpow_pos_of_pos hDpos (2 * τ)).le
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h; linarith
    have hlog_ge : 2 * τ * Real.log D ≤ Real.log (d / (α₀.norm.natAbs : ℝ)) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hDpos (2 * τ)) h1_ge
      rwa [Real.log_rpow hDpos] at this
    have hlog_pos : 0 < Real.log (d / (α₀.norm.natAbs : ℝ)) := lt_of_lt_of_le (by positivity) hlog_ge
    refine ⟨by positivity, ?_⟩
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge hd0_pos.le)
  exact ⟨Finset.sum_nonneg fun α₀ hα₀ => (hpt α₀ hα₀).1, by
    calc convDensitySum A0 d
        ≤ ∑ α₀ ∈ A0, ((1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) :=
          Finset.sum_le_sum fun α₀ hα₀ => (hpt α₀ hα₀).2
      _ = (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) :=
          (Finset.sum_div _ _ _).symm⟩

set_option maxHeartbeats 3000000 in
/-- **Rough Main-Term Short-Interval Constancy**:
    For `r ≥ 1`, `τ ∈ (0, 1/12)`, `X ≥ X₀(r, τ)`, `D ∈ [X^(1/3 + τ), X^(1/2 - τ)]`,
    `X^(2*τ) ≤ U_lo`, `P_hi ≤ X` (and when `r = 1`, `U_lo ≤ v / (2*D)` and `X / D ≤ P_hi`),
    `roughMainH A0 (primeProdSet r U_lo P_hi) D v` is constant across `v ∈ [X / (log X)^4, X]`
    up to `C(r, τ) * (∑ α₀ ∈ A0, 1 / N(α₀)) * (log(log X) + 1)^2 / (log X)^3`. -/
theorem primeProdSet_roughMainH_constancy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X D v : ℝ} {U_lo P_hi : ℕ},
        X₀ ≤ X → X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
        X / (Real.log X) ^ 4 ≤ v → v ≤ X →
        X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
        (r = 1 → (U_lo : ℝ) ≤ v / (2 * D) ∧ X / D ≤ (P_hi : ℝ)) →
        ∀ (A0 : Finset CubicInt),
          (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ)) →
          |roughMainH A0 (primeProdSet r U_lo P_hi) D v -
            roughMainH A0 (primeProdSet r U_lo P_hi) D X| ≤
            C * (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) *
              ((Real.log (Real.log X) + 1) ^ 2 / (Real.log X) ^ 3) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h2τ0 : 0 < 2 * τ := by positivity
  have h2τ1 : 2 * τ ≤ 1 := by linarith
  obtain ⟨X_tot, hXtot16, hsum_r'⟩ := sum_idealTypeIDensityMul_primeProdSet_le h2τ0 h2τ1 r'
  obtain ⟨X_band, hXband16, hband_succ⟩ := primeProdSet_harmonic_band_bound h2τ0 h2τ1 (Nat.succ_pos r')
  obtain ⟨X_band_p, hXbandp16, hband_pred⟩ :=
    primeProdSet_harmonic_band_bound h2τ0 h2τ1 (r := max r' 1) (le_max_right _ _)
  obtain ⟨X_tot_pp, hXtotpp16, hsum_pp⟩ := sum_idealTypeIDensityMul_primeProdSet_le h2τ0 h2τ1 (r' - 1)
  obtain ⟨C_si, X_si, hCsi_pos, hXsi_16, hsi⟩ := sum_idealTypeIDensity_short_interval
  have hlim_inv : Tendsto (fun X : ℝ => (Real.log X) ^ 20 / X ^ (2 * τ)) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp
      (Filter.Tendsto.const_mul_atTop h2τ0 Real.tendsto_log_atTop)
    have h2 := h1.const_mul ((1 / (2 * τ)) ^ 20)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    dsimp only [Function.comp]
    rw [← mul_assoc, ← mul_pow, show (1 / (2 * τ)) * (2 * τ * Real.log X) = Real.log X by field_simp [h2τ0.ne'],
      Real.rpow_def_of_pos hXpos, Real.exp_neg, ← div_eq_mul_inv]
    congr 2; ring
  obtain ⟨X_inv, hXinv⟩ := (Metric.tendsto_atTop.mp hlim_inv) 1 zero_lt_one
  set X₀ : ℝ := max (max (max X_tot X_band) (max X_band_p X_tot_pp))
    (max (max X_inv ((2 * X_si) ^ (1 / (2 * τ)))) (max (Real.exp (20 / τ)) ((16 : ℝ) ^ (3 : ℝ))))
  set C_m' : ℝ := (64 / (2 * τ)) ^ r'
  set C_all : ℝ := (6 / τ) * (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
    10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2 + 100 * C_m' / τ)
  refine ⟨C_all, X₀, by positivity, le_trans (by
    have h1 : (16 : ℝ) ≤ (16 : ℝ) ^ (3 : ℝ) := by
      calc (16 : ℝ) = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (16 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans h1 (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro X D v U_lo P_hi hX hDlo hDhi hvlo hvhi hUlo hPhi hr1 A0 hA0
  have hXtot : X_tot ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hXband : X_band ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hXbandp : X_band_p ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hXtotpp : X_tot_pp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hXinv_le : X_inv ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hXsi_pow : (2 * X_si) ^ (1 / (2 * τ)) ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hXexp : Real.exp (20 / τ) ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX163 : (16 : ℝ) ^ (3 : ℝ) ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  set L : ℝ := Real.log X
  have hL_ge : 20 / τ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hL_ge240 : 240 ≤ L := by
    have : (240 : ℝ) ≤ 20 / τ := by rw [le_div_iff₀ hτ0]; linarith
    linarith
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  have hD16 : 16 ≤ D := by
    have h1 : (16 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) hX163 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
    have h2 : X ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (20 / τ)]) (by linarith)
    linarith
  have hDpos : 0 < D := by linarith
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hvlo
  have hlogD_ge : (1 / 3) * L ≤ Real.log D := by
    have h1 : X ^ ((1 : ℝ) / 3) ≤ D := le_trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (20 / τ)]) (by linarith)) hDlo
    have := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) h1
    rwa [Real.log_rpow hXpos] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  have hX2τ_ge : 2 * X_si ≤ X ^ (2 * τ) := by
    have := Real.rpow_le_rpow (by positivity) hXsi_pow h2τ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h2τ0.ne', Real.rpow_one] at this
  have hinv_X2τ : 1 / X ^ (2 * τ) ≤ 1 / L ^ 20 := by
    have h1 := hXinv X hXinv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : L ^ 20 ≤ X ^ (2 * τ) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hXpos (2 * τ))).mp h1
      dsimp only [L]; linarith
    exact one_div_le_one_div_of_le (by positivity) h2
  have hX_band_cond : max (Real.exp (2 / (2 * τ))) ((5 : ℝ) ^ (1 / (2 * τ))) ≤ X := by
    refine max_le (le_trans (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ h2τ0 hτ0]; linarith)) hXexp) ?_
    have hlog5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
    calc (5 : ℝ) ^ (1 / (2 * τ)) = Real.exp (Real.log 5 * (1 / (2 * τ))) := Real.rpow_def_of_pos (by norm_num) _
      _ ≤ Real.exp (20 / τ) := Real.exp_le_exp.mpr (by
          have : Real.log 5 * (1 / (2 * τ)) ≤ 4 / (2 * τ) := by
            have := mul_le_mul_of_nonneg_right hlog5 (show 0 ≤ 1 / (2 * τ) by positivity); linarith [show 4 * (1 / (2 * τ)) = 4 / (2 * τ) by ring]
          have : 4 / (2 * τ) ≤ 20 / τ := by rw [div_le_div_iff₀ h2τ0 hτ0]; linarith
          linarith)
      _ ≤ X := hXexp
  set S_A0 : ℝ := ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)
  have hSA0_nn : 0 ≤ S_A0 := Finset.sum_nonneg fun _ _ => by positivity
  set M_set := primeProdSet (r' + 1) U_lo P_hi
  set M' := primeProdSet r' U_lo P_hi
  -- Subdivide `(D, 2*D]` into `J = ⌈L^4⌉₊` equal steps `D_s = D * (1 + s / J)`.
  set J : ℕ := ⌈L ^ 4⌉₊
  have hJ_ge : L ^ 4 ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_le : (J : ℝ) ≤ 2 * L ^ 4 := by
    have h1 : (J : ℝ) < L ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL_ge1
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := lt_of_lt_of_le (by positivity) hJ_ge
  have hJ_ge4 : 4 ≤ J := by
    have hL2 : (2 : ℝ) ≤ L := by linarith
    have h4 : (4 : ℝ) ≤ L ^ 4 := by
      have hsq : (4 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg L]
    exact_mod_cast (le_trans h4 hJ_ge)
  let Ds : ℕ → ℝ := fun s => D * (1 + (s : ℝ) / (J : ℝ))
  have hDs_pos : ∀ s, 0 < Ds s := fun s => mul_pos hDpos (by positivity)
  have hDs_geD : ∀ s, D ≤ Ds s := fun s => by
    dsimp only [Ds]
    have hnn : 0 ≤ (s : ℝ) / (J : ℝ) := div_nonneg (Nat.cast_nonneg s) hJ_pos.le
    nlinarith
  have hDs_le2D : ∀ s ≤ J, Ds s ≤ 2 * D := fun s hs => by
    dsimp only [Ds]
    have h1 : (s : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr (by exact_mod_cast hs)
    nlinarith
  have hDs_step : ∀ s, Ds (s + 1) - Ds s = D / (J : ℝ) := fun s => by
    dsimp only [Ds]; push_cast; field_simp [hJ_pos.ne']; ring
  -- Step 1: Partition `roughMainH ... w` over `s ∈ range J` and freeze `convDensitySum A0 (w / m)` to `convDensitySum A0 (Ds s)`.
  have hfreeze : ∀ w : ℝ, 0 < w →
      |roughMainH A0 M_set D w -
        ∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m ∈ M_set.filter (fun m : ℕ => w / Ds (s + 1) < (m : ℝ) ∧ (m : ℝ) ≤ w / Ds s),
            idealTypeIDensityMul m| ≤
      (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
        ((64 / (2 * τ)) ^ r' * (32 * (Real.log 2 + 1) / (2 * τ * L))) := by
    intro w hwpos
    -- Partition `M_set.filter (w / (2*D) < m ≤ w / D)` into `s ∈ range J`.
    let sl : ℕ → Finset ℕ := fun s => M_set.filter (fun m : ℕ => w / Ds (s + 1) < (m : ℝ) ∧ (m : ℝ) ≤ w / Ds s)
    have hdisj_sl : (Finset.range J : Set ℕ).PairwiseDisjoint sl := by
      intro s1 _ s2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m h1 h2
      have ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp h1
      have ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp h2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : Ds (s1 + 1) ≤ Ds s2 := by
          dsimp only [Ds]
          have : ((s1 + 1 : ℕ) : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast hlt
          exact mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right this hJ_pos.le]) hDpos.le
        have := div_le_div_of_nonneg_left hwpos.le (hDs_pos (s1 + 1)) hle
        linarith
      · have hle : Ds (s2 + 1) ≤ Ds s1 := by
          dsimp only [Ds]
          have : ((s2 + 1 : ℕ) : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast hgt
          exact mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right this hJ_pos.le]) hDpos.le
        have := div_le_div_of_nonneg_left hwpos.le (hDs_pos (s2 + 1)) hle
        linarith
    have hcov_sl : M_set.filter (fun m : ℕ => w / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ w / D) =
        (Finset.range J).biUnion sl := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, sl]
      constructor
      · rintro ⟨hm, hlo, hhi⟩
        have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hlo
        have hwm_ge : D ≤ w / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith [(le_div_iff₀ hDpos).mp hhi])
        have hwm_lt : w / (m : ℝ) < 2 * D := (div_lt_iff₀ hmpos).mpr (by linarith [(div_lt_iff₀ (show 0 < 2 * D by linarith)).mp hlo])
        set t : ℝ := (w / (m : ℝ) / D - 1) * (J : ℝ)
        have ht0 : 0 ≤ t := mul_nonneg (by rw [sub_nonneg, one_le_div hDpos]; exact hwm_ge) hJ_pos.le
        have ht_lt : t < (J : ℝ) := by
          have h1 : w / (m : ℝ) / D - 1 < 1 := by
            have : w / (m : ℝ) / D < 2 := (div_lt_iff₀ hDpos).mpr (by linarith)
            linarith
          nlinarith
        set s : ℕ := ⌊t⌋₊
        have hs_lt : s < J := (Nat.floor_lt ht0).mpr ht_lt
        refine ⟨s, hs_lt, hm, ?_, ?_⟩
        · have hs1 : t < ((s + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
          have hltD : w / (m : ℝ) < Ds (s + 1) := by
            dsimp only [Ds, t] at hs1 ⊢
            have h1 : w / (m : ℝ) / D - 1 < ((s + 1 : ℕ) : ℝ) / (J : ℝ) := (lt_div_iff₀ hJ_pos).mpr hs1
            have h2 : w / (m : ℝ) / D < 1 + ((s + 1 : ℕ) : ℝ) / (J : ℝ) := by linarith
            have := (div_lt_iff₀ hDpos).mp h2; linarith
          exact (div_lt_iff₀ (hDs_pos (s + 1))).mpr (by linarith [(div_lt_iff₀ hmpos).mp hltD])
        · have hs0 : (s : ℝ) ≤ t := Nat.floor_le ht0
          have hgeD : Ds s ≤ w / (m : ℝ) := by
            dsimp only [Ds, t] at hs0 ⊢
            have h1 : (s : ℝ) / (J : ℝ) ≤ w / (m : ℝ) / D - 1 := (div_le_iff₀ hJ_pos).mpr hs0
            have h2 : 1 + (s : ℝ) / (J : ℝ) ≤ w / (m : ℝ) / D := by linarith
            have := (le_div_iff₀ hDpos).mp h2; linarith
          exact (le_div_iff₀ (hDs_pos s)).mpr (by linarith [(le_div_iff₀ hmpos).mp hgeD])
      · rintro ⟨s, hs, hm, hlo, hhi⟩
        refine ⟨hm, ?_, ?_⟩
        · have hle : Ds (s + 1) ≤ 2 * D := hDs_le2D (s + 1) (by omega)
          exact lt_of_le_of_lt (div_le_div_of_nonneg_left hwpos.le (hDs_pos (s + 1)) hle) hlo
        · exact le_trans hhi (div_le_div_of_nonneg_left hwpos.le hDpos (hDs_geD s))
    unfold roughMainH
    rw [hcov_sl, Finset.sum_biUnion hdisj_sl]
    have hrew_rhs : (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) * ∑ m ∈ sl s, idealTypeIDensityMul m) =
        ∑ s ∈ Finset.range J, ∑ m ∈ sl s, idealTypeIDensityMul m * convDensitySum A0 (Ds s) := by
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hrew_rhs, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt_s : ∀ s ∈ Finset.range J,
        |(∑ m ∈ sl s, idealTypeIDensityMul m * convDensitySum A0 (w / (m : ℝ))) -
          (∑ m ∈ sl s, idealTypeIDensityMul m * convDensitySum A0 (Ds s))| ≤
        (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) * ∑ m ∈ sl s, idealTypeIDensityMul m := by
      intro s hs
      have hsJ : s < J := Finset.mem_range.mp hs
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
      have ⟨hmM, hlo, hhi⟩ := Finset.mem_filter.mp hm
      have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hlo
      have hid_nn : 0 ≤ idealTypeIDensityMul m :=
        Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
      have hwm_ge : Ds s ≤ w / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith [(le_div_iff₀ (hDs_pos s)).mp hhi])
      have hwm_le : w / (m : ℝ) ≤ Ds (s + 1) := (div_le_iff₀ hmpos).mpr (by linarith [(div_lt_iff₀ (hDs_pos (s + 1))).mp hlo])
      have hlip := convDensitySum_lipschitz hτ0 hD16 (hDs_geD s) hwm_ge (le_trans hwm_le (hDs_le2D (s + 1) (by omega))) hA0
      have hdiff_le : (w / (m : ℝ) - Ds s) / (D * (2 * τ * Real.log D) ^ 2) ≤ 1 / ((2 * τ / 3) ^ 2 * L ^ 6) := by
        have hnum : w / (m : ℝ) - Ds s ≤ D / (J : ℝ) := by linarith [hDs_step s]
        have hden : (2 * τ / 3 * L) ^ 2 ≤ (2 * τ * Real.log D) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hlogD_ge h2τ0.le]) 2
        calc (w / (m : ℝ) - Ds s) / (D * (2 * τ * Real.log D) ^ 2)
            ≤ (D / (J : ℝ)) / (D * (2 * τ / 3 * L) ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hden hDpos.le)
          _ = 1 / ((J : ℝ) * (2 * τ / 3 * L) ^ 2) := by field_simp [hDpos.ne', hJ_pos.ne']
          _ ≤ 1 / (L ^ 4 * (2 * τ / 3 * L) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hJ_ge (sq_nonneg _))
          _ = 1 / ((2 * τ / 3) ^ 2 * L ^ 6) := by ring
      rw [← mul_sub, abs_mul, abs_of_nonneg hid_nn]
      calc idealTypeIDensityMul m * |convDensitySum A0 (w / (m : ℝ)) - convDensitySum A0 (Ds s)|
          ≤ idealTypeIDensityMul m * (S_A0 * (1 / ((2 * τ / 3) ^ 2 * L ^ 6))) :=
            mul_le_mul_of_nonneg_left (le_trans hlip (mul_le_mul_of_nonneg_left hdiff_le hSA0_nn)) hid_nn
        _ = (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) * idealTypeIDensityMul m := by ring
    calc ∑ s ∈ Finset.range J, |(∑ m ∈ sl s, idealTypeIDensityMul m * convDensitySum A0 (w / (m : ℝ))) -
            (∑ m ∈ sl s, idealTypeIDensityMul m * convDensitySum A0 (Ds s))|
        ≤ ∑ s ∈ Finset.range J, (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) * ∑ m ∈ sl s, idealTypeIDensityMul m :=
          Finset.sum_le_sum hpt_s
      _ = (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) * ∑ s ∈ Finset.range J, ∑ m ∈ sl s, idealTypeIDensityMul m :=
          (Finset.mul_sum _ _ _).symm
      _ = (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
            ∑ m ∈ M_set.filter (fun m : ℕ => w / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ w / D), idealTypeIDensityMul m := by
          rw [hcov_sl, Finset.sum_biUnion hdisj_sl]
      _ ≤ (S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
            ((64 / (2 * τ)) ^ r' * (32 * (Real.log 2 + 1) / (2 * τ * L))) := by
          have hb := hband_succ hXband hUlo hPhi (A := w / (2 * D)) (B := w / D) (K := 2)
            (by positivity) (by norm_num) (by field_simp [hDpos.ne']; linarith)
          simp only [Nat.succ_sub_one] at hb
          exact mul_le_mul_of_nonneg_left hb (by positivity)
  -- Step 2: Compare the frozen sums `∑ s, convDensitySum A0 (Ds s) * (T_s(v) - T_s(X))`.
  -- For each `s ∈ range J`, decompose `T_s(w)` via `sum_primeProdSet_succ` over `m' ∈ M'`,
  -- splitting `M'` into `isGood m'` (both `v` and `X` intervals strictly inside `(max(U_lo-1, maxPrimeFac m'), P_hi]`)
  -- and `¬ isGood m'`.
  let isGood : ℕ → Prop := fun m' =>
    ((max U_lo (maxPrimeFac m' + 1) : ℕ) : ℝ) ≤ v / (2 * D * (m' : ℝ)) ∧
    X / (D * (m' : ℝ)) ≤ (P_hi : ℝ)
  let Qv : ℕ → ℕ → Finset ℕ := fun s m' =>
    (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
      (fun q => v / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ v / Ds s)
  let QX : ℕ → ℕ → Finset ℕ := fun s m' =>
    (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
      (fun q => X / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ X / Ds s)
  have hTs_eq : ∀ s (w : ℝ),
      (∑ m ∈ M_set.filter (fun m : ℕ => w / Ds (s + 1) < (m : ℝ) ∧ (m : ℝ) ≤ w / Ds s), idealTypeIDensityMul m) =
      ∑ m' ∈ M', idealTypeIDensityMul m' *
        ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
          (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
          idealTypeIDensity q := by
    intro s w
    rw [Finset.sum_filter, sum_primeProdSet_succ]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq =>
      idealTypeIDensityMul_mul_prime_of_lt (mem_primeProdSet_iff.mp hm').1
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  have hconv_bound : ∀ s, 0 ≤ convDensitySum A0 (Ds s) ∧
      convDensitySum A0 (Ds s) ≤ (3 / (2 * τ)) * (S_A0 / L) := fun s => by
    have ⟨h0, h1⟩ := convDensitySum_le_of_ge hτ0 hD16 (hDs_geD s) hA0
    refine ⟨h0, le_trans h1 ?_⟩
    calc S_A0 / (2 * τ * Real.log D) ≤ S_A0 / (2 * τ * ((1 / 3) * L)) :=
          div_le_div_of_nonneg_left hSA0_nn (by positivity) (mul_le_mul_of_nonneg_left hlogD_ge (by positivity))
      _ = (3 / (2 * τ)) * (S_A0 / L) := by field_simp [hτ0.ne', hL_pos.ne']
  -- Part 2A: Good `m'` contribution (uses `sum_idealTypeIDensity_short_interval`).
  have hgood_diff : ∀ s ∈ Finset.range J, ∀ m' ∈ M'.filter isGood,
      |(∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q)| ≤
        ((100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2)) +
        (2 * C_si * ((1 / τ) ^ 20 / L ^ 20 + (1 / τ) / ((J : ℝ) ^ 2 * L) + 2 / L ^ 20)) := by
    intro s hs m' hm'
    have hsJ : s < J := Finset.mem_range.mp hs
    have ⟨hm'M, hlo_g, hhi_g⟩ := Finset.mem_filter.mp hm'
    have hm'1 := (mem_primeProdSet_iff.mp hm'M).1
    have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
    have hDs_le : Ds (s + 1) ≤ 2 * D := hDs_le2D (s + 1) (by omega)
    set Av : ℝ := v / (Ds (s + 1) * (m' : ℝ))
    set AX : ℝ := X / (Ds (s + 1) * (m' : ℝ))
    set ηs : ℝ := (D / (J : ℝ)) / Ds s
    have hηs_pos : 0 < ηs := div_pos (div_pos hDpos hJ_pos) (hDs_pos s)
    have hηs_le : ηs ≤ 1 / (J : ℝ) := by
      dsimp only [ηs]; rw [div_le_iff₀ (hDs_pos s)]
      calc D / (J : ℝ) = (1 / (J : ℝ)) * D := by ring
        _ ≤ (1 / (J : ℝ)) * Ds s := mul_le_mul_of_nonneg_left (hDs_geD s) (by positivity)
    have hηs_half : ηs ≤ 1 / 2 := le_trans hηs_le (by
      have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show 2 ≤ J by omega)
      exact one_div_le_one_div_of_le (by norm_num) this)
    have hstep_w : ∀ w : ℝ, w / (Ds s * (m' : ℝ)) = w / (Ds (s + 1) * (m' : ℝ)) + ηs * (w / (Ds (s + 1) * (m' : ℝ))) := by
      intro w
      dsimp only [ηs]
      have hst : Ds (s + 1) = Ds s + D / (J : ℝ) := by linarith [hDs_step s]
      have h1 : 1 + (D / (J : ℝ)) / Ds s = Ds (s + 1) / Ds s := by
        rw [hst]; field_simp [(hDs_pos s).ne', hJ_pos.ne']
      calc w / (Ds s * (m' : ℝ))
          = (Ds (s + 1) / Ds s) * (w / (Ds (s + 1) * (m' : ℝ))) := by
            field_simp [(hDs_pos s).ne', (hDs_pos (s + 1)).ne', hm'pos.ne']
        _ = (1 + (D / (J : ℝ)) / Ds s) * (w / (Ds (s + 1) * (m' : ℝ))) := by rw [h1]
        _ = w / (Ds (s + 1) * (m' : ℝ)) + (D / (J : ℝ)) / Ds s * (w / (Ds (s + 1) * (m' : ℝ))) := by ring
    have hAv_ge_Ulo : (U_lo : ℝ) ≤ Av := by
      have h1 : (U_lo : ℝ) ≤ ((max U_lo (maxPrimeFac m' + 1) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have h2 : v / (2 * D * (m' : ℝ)) ≤ Av :=
        div_le_div_of_nonneg_left hvpos.le (mul_pos (hDs_pos (s + 1)) hm'pos)
          (mul_le_mul_of_nonneg_right hDs_le hm'pos.le)
      linarith
    have hAv_ge_mp : ((maxPrimeFac m' + 1 : ℕ) : ℝ) ≤ Av := by
      have h1 : ((maxPrimeFac m' + 1 : ℕ) : ℝ) ≤ ((max U_lo (maxPrimeFac m' + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      have h2 : v / (2 * D * (m' : ℝ)) ≤ Av :=
        div_le_div_of_nonneg_left hvpos.le (mul_pos (hDs_pos (s + 1)) hm'pos)
          (mul_le_mul_of_nonneg_right hDs_le hm'pos.le)
      linarith
    have hAX_ge_Av : Av ≤ AX := div_le_div_of_nonneg_right hvhi (mul_pos (hDs_pos (s + 1)) hm'pos).le
    have hAX_hi_Phi : AX + ηs * AX ≤ (P_hi : ℝ) := by
      rw [← hstep_w X]
      exact le_trans (div_le_div_of_nonneg_left hXpos.le (mul_pos hDpos hm'pos)
        (mul_le_mul_of_nonneg_right (hDs_geD s) hm'pos.le)) hhi_g
    have hAv_hi_Phi : Av + ηs * Av ≤ (P_hi : ℝ) := by nlinarith
    -- Show `Qv s m'` and `QX s m'` are exact `Ioc` prime intervals!
    have hQ_eq : ∀ w A_w : ℝ, A_w = w / (Ds (s + 1) * (m' : ℝ)) →
        (U_lo : ℝ) ≤ A_w → ((maxPrimeFac m' + 1 : ℕ) : ℝ) ≤ A_w → A_w + ηs * A_w ≤ (P_hi : ℝ) →
        (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
          (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s) =
        (Finset.Ioc ⌊A_w⌋₊ ⌊A_w + ηs * A_w⌋₊).filter Nat.Prime := by
      intro w A_w hAw hAw_u hAw_m hAw_p
      have hAw_pos : 0 < A_w := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos (maxPrimeFac m')) hAw_m
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hpr⟩, _⟩, hlo, hhi⟩
        push_cast at hlo hhi
        have hq_lo : A_w < (q : ℝ) := by
          rw [hAw, div_lt_iff₀ (mul_pos (hDs_pos (s + 1)) hm'pos)]
          have := (div_lt_iff₀ (hDs_pos (s + 1))).mp hlo; linarith
        have hq_hi : (q : ℝ) ≤ A_w + ηs * A_w := by
          rw [hAw, ← hstep_w w, le_div_iff₀ (mul_pos (hDs_pos s) hm'pos)]
          have := (le_div_iff₀ (hDs_pos s)).mp hhi; linarith
        exact ⟨⟨(Nat.floor_lt hAw_pos.le).mpr hq_lo, (Nat.le_floor_iff (by positivity)).mpr hq_hi⟩, hpr⟩
      · rintro ⟨⟨hlo, hhi⟩, hpr⟩
        have hq_lo : A_w < (q : ℝ) := (Nat.floor_lt hAw_pos.le).mp hlo
        have hq_hi : (q : ℝ) ≤ A_w + ηs * A_w := (Nat.le_floor_iff (by positivity)).mp hhi
        have hq_u : U_lo ≤ q := by exact_mod_cast (lt_of_le_of_lt hAw_u hq_lo).le
        have hq_p : q ≤ P_hi := by exact_mod_cast (le_trans hq_hi hAw_p)
        have hq_m : maxPrimeFac m' < q := by
          have : ((maxPrimeFac m' + 1 : ℕ) : ℝ) < (q : ℝ) := lt_of_le_of_lt hAw_m hq_lo
          have : maxPrimeFac m' + 1 < q := by exact_mod_cast this
          omega
        refine ⟨⟨⟨⟨hq_u, hq_p⟩, hpr⟩, hq_m⟩, ?_, ?_⟩
        · push_cast; rw [div_lt_iff₀ (hDs_pos (s + 1))]
          rw [hAw, div_lt_iff₀ (mul_pos (hDs_pos (s + 1)) hm'pos)] at hq_lo; linarith
        · push_cast; rw [le_div_iff₀ (hDs_pos s)]
          rw [hAw, ← hstep_w w, le_div_iff₀ (mul_pos (hDs_pos s) hm'pos)] at hq_hi; linarith
    have hQv_eq : Qv s m' = (Finset.Ioc ⌊Av⌋₊ ⌊Av + ηs * Av⌋₊).filter Nat.Prime :=
      hQ_eq v Av rfl hAv_ge_Ulo hAv_ge_mp hAv_hi_Phi
    have hQX_eq : QX s m' = (Finset.Ioc ⌊AX⌋₊ ⌊AX + ηs * AX⌋₊).filter Nat.Prime :=
      hQ_eq X AX rfl (le_trans hAv_ge_Ulo hAX_ge_Av) (le_trans hAv_ge_mp hAX_ge_Av) hAX_hi_Phi
    have hAv_ge_X2τ : X ^ (2 * τ) ≤ Av := le_trans hUlo hAv_ge_Ulo
    have hAv_Xsi : X_si ≤ Av := by linarith
    have hAX_Xsi : X_si ≤ AX := by linarith
    have hAv_pos : 0 < Av := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos (2 * τ)) hAv_ge_X2τ
    have hAX_pos : 0 < AX := lt_of_lt_of_le hAv_pos hAX_ge_Av
    have hlogAv_ge : 2 * τ * L ≤ Real.log Av := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hXpos (2 * τ)) hAv_ge_X2τ
      rwa [Real.log_rpow hXpos] at this
    have hlogAX_ge : 2 * τ * L ≤ Real.log AX := le_trans hlogAv_ge (Real.log_le_log hAv_pos hAX_ge_Av)
    have hlogAv_pos : 0 < Real.log Av := lt_of_lt_of_le (by positivity) hlogAv_ge
    have hlogAX_pos : 0 < Real.log AX := lt_of_lt_of_le (by positivity) hlogAX_ge
    have hsi_v := hsi hAv_Xsi (mul_nonneg hηs_pos.le hAv_pos.le) (by nlinarith)
    have hsi_X := hsi hAX_Xsi (mul_nonneg hηs_pos.le hAX_pos.le) (by nlinarith)
    rw [hQv_eq, hQX_eq]
    -- Compare main terms `ηs / log Av` vs `ηs / log AX`.
    have hmain_v : (ηs * Av) / (Av * Real.log Av) = ηs / Real.log Av := by field_simp [hAv_pos.ne', hlogAv_pos.ne']
    have hmain_X : (ηs * AX) / (AX * Real.log AX) = ηs / Real.log AX := by field_simp [hAX_pos.ne', hlogAX_pos.ne']
    rw [hmain_v] at hsi_v; rw [hmain_X] at hsi_X
    have hmain_diff : |ηs / Real.log Av - ηs / Real.log AX| ≤ (100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2) := by
      have hlog_sub : Real.log AX - Real.log Av ≤ 4 * Real.log L := by
        rw [← Real.log_div hAX_pos.ne' hAv_pos.ne']
        have hrat : AX / Av = X / v := by dsimp only [AX, Av]; field_simp [(hDs_pos (s + 1)).ne', hm'pos.ne', hvpos.ne']
        rw [hrat]
        have hXv_le : X / v ≤ L ^ 4 := by
          rw [div_le_iff₀ hvpos]
          have hmul := mul_le_mul_of_nonneg_left hvlo (pow_nonneg hL_pos.le 4)
          rw [mul_div_cancel₀ _ (pow_pos hL_pos 4).ne'] at hmul; linarith
        have := Real.log_le_log (div_pos hXpos hvpos) hXv_le
        rwa [Real.log_pow] at this
      have hrew : ηs / Real.log Av - ηs / Real.log AX =
          ηs * ((Real.log AX - Real.log Av) / (Real.log Av * Real.log AX)) := by
        field_simp [hlogAv_pos.ne', hlogAX_pos.ne']
      have hsub_nn : 0 ≤ Real.log AX - Real.log Av := sub_nonneg.mpr (Real.log_le_log hAv_pos hAX_ge_Av)
      rw [hrew, abs_mul, abs_of_pos hηs_pos,
        abs_of_nonneg (div_nonneg hsub_nn (mul_pos hlogAv_pos hlogAX_pos).le)]
      have hden : (2 * τ * L) ^ 2 ≤ Real.log Av * Real.log AX := by
        rw [sq]; exact mul_le_mul hlogAv_ge hlogAX_ge (by positivity) hlogAv_pos.le
      calc ηs * ((Real.log AX - Real.log Av) / (Real.log Av * Real.log AX))
          ≤ (1 / (J : ℝ)) * ((4 * Real.log L) / (2 * τ * L) ^ 2) :=
            mul_le_mul hηs_le (div_le_div₀ (by positivity) hlog_sub (by positivity) hden)
              (div_nonneg hsub_nn (mul_pos hlogAv_pos hlogAX_pos).le) (by positivity)
        _ = (1 / τ ^ 2) * (Real.log L / ((J : ℝ) * L ^ 2)) := by field_simp [hJ_pos.ne', hτ0.ne', hL_pos.ne']; ring
        _ ≤ (100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2) := by
            have h1 : Real.log L / ((J : ℝ) * L ^ 2) ≤ (Real.log L + 1) / ((J : ℝ) * L ^ 2) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / τ ^ 2 by positivity)
            have h3 : (1 / τ ^ 2) * ((Real.log L + 1) / ((J : ℝ) * L ^ 2)) ≤
                (100 / τ ^ 2) * ((Real.log L + 1) / ((J : ℝ) * L ^ 2)) :=
              mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (sq_pos_of_pos hτ0) (sq_pos_of_pos hτ0)]; nlinarith [sq_pos_of_pos hτ0]) (by positivity)
            linarith [show (100 / τ ^ 2) * ((Real.log L + 1) / ((J : ℝ) * L ^ 2)) = (100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2) by ring]
    have herr_bd : ∀ A_w : ℝ, X ^ (2 * τ) ≤ A_w → 2 * τ * L ≤ Real.log A_w →
        C_si * (1 / (Real.log A_w) ^ 20 + (ηs * A_w) ^ 2 / (A_w ^ 2 * Real.log A_w) + 1 / A_w) ≤
        C_si * ((1 / τ) ^ 20 / L ^ 20 + (1 / τ) / ((J : ℝ) ^ 2 * L) + 2 / L ^ 20) := by
      intro A_w hAw_ge hlogAw_ge
      have hAw_pos : 0 < A_w := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos (2 * τ)) hAw_ge
      have hlogAw_pos : 0 < Real.log A_w := lt_of_lt_of_le (by positivity) hlogAw_ge
      have he1 : 1 / (Real.log A_w) ^ 20 ≤ (1 / τ) ^ 20 / L ^ 20 := by
        have h1 : (τ * L) ^ 20 ≤ (Real.log A_w) ^ 20 := pow_le_pow_left₀ (by positivity) (by linarith) 20
        calc 1 / (Real.log A_w) ^ 20 ≤ 1 / (τ * L) ^ 20 := one_div_le_one_div_of_le (by positivity) h1
          _ = (1 / τ) ^ 20 / L ^ 20 := by rw [mul_pow]; field_simp [hτ0.ne', hL_pos.ne']
      have he2 : (ηs * A_w) ^ 2 / (A_w ^ 2 * Real.log A_w) ≤ (1 / τ) / ((J : ℝ) ^ 2 * L) := by
        have hrew : (ηs * A_w) ^ 2 / (A_w ^ 2 * Real.log A_w) = ηs ^ 2 / Real.log A_w := by
          field_simp [hAw_pos.ne', hlogAw_pos.ne']
        rw [hrew]
        calc ηs ^ 2 / Real.log A_w ≤ (1 / (J : ℝ)) ^ 2 / (τ * L) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ hηs_pos.le hηs_le 2) (by positivity) (by linarith)
          _ = (1 / τ) / ((J : ℝ) ^ 2 * L) := by field_simp [hJ_pos.ne', hτ0.ne', hL_pos.ne']
      have he3 : 1 / A_w ≤ 2 / L ^ 20 := by
        calc 1 / A_w ≤ 1 / X ^ (2 * τ) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hXpos _) hAw_ge
          _ ≤ 1 / L ^ 20 := hinv_X2τ
          _ ≤ 2 / L ^ 20 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hCsi_pos.le
    have hsplit : (∑ q ∈ (Finset.Ioc ⌊Av⌋₊ ⌊Av + ηs * Av⌋₊).filter Nat.Prime, idealTypeIDensity q) -
          (∑ q ∈ (Finset.Ioc ⌊AX⌋₊ ⌊AX + ηs * AX⌋₊).filter Nat.Prime, idealTypeIDensity q) =
        ((∑ q ∈ (Finset.Ioc ⌊Av⌋₊ ⌊Av + ηs * Av⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log Av) -
        ((∑ q ∈ (Finset.Ioc ⌊AX⌋₊ ⌊AX + ηs * AX⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log AX) +
        (ηs / Real.log Av - ηs / Real.log AX) := by ring
    rw [hsplit]
    have ht1 := abs_add_le
      (((∑ q ∈ (Finset.Ioc ⌊Av⌋₊ ⌊Av + ηs * Av⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log Av) -
        ((∑ q ∈ (Finset.Ioc ⌊AX⌋₊ ⌊AX + ηs * AX⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log AX))
      (ηs / Real.log Av - ηs / Real.log AX)
    have ht2 := abs_sub
      ((∑ q ∈ (Finset.Ioc ⌊Av⌋₊ ⌊Av + ηs * Av⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log Av)
      ((∑ q ∈ (Finset.Ioc ⌊AX⌋₊ ⌊AX + ηs * AX⌋₊).filter Nat.Prime, idealTypeIDensity q) - ηs / Real.log AX)
    have hev := le_trans hsi_v (herr_bd Av hAv_ge_X2τ hlogAv_ge)
    have heX := le_trans hsi_X (herr_bd AX (le_trans hAv_ge_X2τ hAX_ge_Av) hlogAX_ge)
    linarith
  -- Part 2B: Bad `m'` total contribution across ALL `s ∈ range J` simultaneously!
  have hbad_total : ∀ w : ℝ, v ≤ w → w ≤ X →
      ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
        ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
          (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
          idealTypeIDensity q ≤
      (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
    intro w hvw hwX
    have hwpos : 0 < w := lt_of_lt_of_le hvpos hvw
    rcases r' with _ | r''
    · -- `r = 1` (`r' = 0`): `M' = {1}`, and `hr1 rfl` guarantees `isGood 1`!
      have hemp : M'.filter (fun m' => ¬ isGood m') = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro m' hm'
        have ⟨hm'M, hng⟩ := Finset.mem_filter.mp hm'
        have hm'1 : m' = 1 := Finset.mem_singleton.mp (by simpa [M', primeProdSet_zero] using hm'M)
        subst hm'1
        apply hng; dsimp only [isGood]
        rw [maxPrimeFac_eq_zero_of_eq_one, Nat.cast_one, mul_one, mul_one]
        have ⟨hu1, hp1⟩ := hr1 rfl
        have hmax_eq : max U_lo (0 + 1) = U_lo := by
          have : 1 ≤ U_lo := by
            have : (1 : ℝ) ≤ X ^ (2 * τ) := Real.one_le_rpow (by linarith [Real.add_one_le_exp (20 / τ)]) (by positivity)
            exact_mod_cast (le_trans this hUlo)
          omega
        rw [hmax_eq]; exact ⟨hu1, hp1⟩
      rw [hemp, Finset.sum_empty]; positivity
    · -- `r ≥ 2` (`r' = r'' + 1 ≥ 1`): every bad `m'` with nonempty `q`-set lies in one of 3 narrow bands!
      -- For every `m'`, the inner `q`-sum is bounded by `32 * (log 2 + 1) / (2 * τ * L)`!
      have hq_band : ∀ m' ∈ M',
          ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
            (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
            idealTypeIDensity q ≤ 32 * (Real.log 2 + 1) / (2 * τ * L) := by
        intro m' hm'
        have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (mem_primeProdSet_iff.mp hm').1
        have hsub : (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D) ⊆
            ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter
              (fun q : ℕ => (w / (2 * D)) / (m' : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (w / D) / (m' : ℝ)) := by
          intro q hq
          have ⟨hq_a, hlo, hhi⟩ := Finset.mem_filter.mp hq
          have hq1 := (Finset.mem_filter.mp hq_a).1
          push_cast at hlo hhi
          exact Finset.mem_filter.mpr ⟨hq1, (div_lt_iff₀ hm'pos).mpr (by linarith),
            (le_div_iff₀ hm'pos).mpr (by linarith)⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
          idealTypeIDensity_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2) ?_
        exact sum_idealTypeIDensity_band_le h2τ0 hX_band_cond hUlo (K := 2) (by norm_num) (by positivity)
          (by field_simp [hDpos.ne', hm'pos.ne']; linarith)
      -- Split active bad `m'` into 3 sets:
      -- `B1`: `v / (2*D*U_lo) < m' ≤ X / (D*U_lo)` (near `U_lo`)
      -- `B2`: `v / (2*D*P_hi) < m' ≤ X / (D*P_hi)` (near `P_hi`)
      -- `B3`: `m' * maxPrimeFac m' ∈ (v / (4*D), X / D]` (near `maxPrimeFac m'`)
      set B1 := M'.filter (fun m' : ℕ => v / (2 * D * (U_lo : ℝ)) < (m' : ℝ) ∧ (m' : ℝ) ≤ X / (D * (U_lo : ℝ)))
      set B2 := M'.filter (fun m' : ℕ => v / (2 * D * (P_hi : ℝ)) < (m' : ℝ) ∧ (m' : ℝ) ≤ X / (D * (P_hi : ℝ)))
      set B3 := M'.filter (fun m' : ℕ => v / (4 * D) < ((m' * maxPrimeFac m' : ℕ) : ℝ) ∧
        ((m' * maxPrimeFac m' : ℕ) : ℝ) ≤ X / D)
      have hbad_sub : ∀ m' ∈ M'.filter (fun m' => ¬ isGood m'),
          (∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
            (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
            idealTypeIDensity q) ≠ 0 →
          m' ∈ B1 ∪ (B2 ∪ B3) := by
        intro m' hm' hne
        have ⟨hm'M, hng⟩ := Finset.mem_filter.mp hm'
        have hm'1 := (mem_primeProdSet_iff.mp hm'M).1
        have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        have hq_nonempty : ((((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
            (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D)).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; rw [hem, Finset.sum_empty] at hne; exact hne rfl
        obtain ⟨q, hq⟩ := hq_nonempty
        have ⟨hq_a, hq_lo, hq_hi⟩ := Finset.mem_filter.mp hq
        have ⟨hq1, hq_mp⟩ := Finset.mem_filter.mp hq_a
        have ⟨hq_Icc, hq_pr⟩ := Finset.mem_filter.mp hq1
        have ⟨hq_Icc1, hq_Icc2⟩ := Finset.mem_Icc.mp hq_Icc
        have hUlo_pos : (0 : ℝ) < (U_lo : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hUlo
        have hPhi_pos : (0 : ℝ) < (P_hi : ℝ) := lt_of_lt_of_le hUlo_pos (by exact_mod_cast le_trans hq_Icc1 hq_Icc2)
        push_cast at hq_lo hq_hi
        have hq_uR : (U_lo : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_Icc1
        have hq_pR : (q : ℝ) ≤ (P_hi : ℝ) := by exact_mod_cast hq_Icc2
        have hq_mpR : ((maxPrimeFac m' + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_mp
        have hng' : v / (2 * D * (m' : ℝ)) < ((max U_lo (maxPrimeFac m' + 1) : ℕ) : ℝ) ∨
            (P_hi : ℝ) < X / (D * (m' : ℝ)) := by
          dsimp only [isGood] at hng; rw [not_and_or] at hng
          exact hng.imp lt_of_not_ge lt_of_not_ge
        rcases hng' with hfail_lo | hfail_hi
        · -- Either `max = U_lo` (`m' ∈ B1`) or `max = maxPrimeFac m' + 1` (`m' ∈ B3`).
          by_cases hcmp : maxPrimeFac m' + 1 ≤ U_lo
          · rw [max_eq_left hcmp] at hfail_lo
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm'M, ?_, ?_⟩)
            · rw [div_lt_iff₀ (by positivity)]
              have h1 := (div_lt_iff₀ (by positivity)).mp hfail_lo; linarith
            · rw [le_div_iff₀ (by positivity)]
              have h1 : (m' : ℝ) * (U_lo : ℝ) ≤ (m' : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hq_uR hm'pos.le
              have h2 : w / D ≤ X / D := div_le_div_of_nonneg_right hwX hDpos.le
              have h3 := (le_div_iff₀ hDpos).mp (le_trans h1 (le_trans hq_hi h2)); linarith
          · push Not at hcmp
            rw [max_eq_right hcmp.le] at hfail_lo
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm'M, ?_, ?_⟩))
            · push_cast
              have hmp1 : 1 ≤ maxPrimeFac m' := by
                have hcard := (mem_primeProdSet_iff.mp hm'M).2.2.2.1
                have hne' : m'.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
                unfold maxPrimeFac; rw [dif_pos hne']
                exact (Nat.prime_of_mem_primeFactors (Finset.max'_mem _ hne')).pos
              have hmp_le2 : ((maxPrimeFac m' + 1 : ℕ) : ℝ) ≤ 2 * (maxPrimeFac m' : ℝ) := by
                push_cast; have : (1 : ℝ) ≤ (maxPrimeFac m' : ℝ) := by exact_mod_cast hmp1
                linarith
              have h1 := (div_lt_iff₀ (by positivity)).mp hfail_lo
              have h2 : ((maxPrimeFac m' + 1 : ℕ) : ℝ) * (2 * D * (m' : ℝ)) ≤
                  (2 * (maxPrimeFac m' : ℝ)) * (2 * D * (m' : ℝ)) :=
                mul_le_mul_of_nonneg_right hmp_le2 (by positivity)
              rw [div_lt_iff₀ (by positivity)]
              linarith [show (2 * (maxPrimeFac m' : ℝ)) * (2 * D * (m' : ℝ)) =
                (m' : ℝ) * (maxPrimeFac m' : ℝ) * (4 * D) by ring]
            · push_cast
              have hmp_le_q : (maxPrimeFac m' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_mp.le
              have h1 : (m' : ℝ) * (maxPrimeFac m' : ℝ) ≤ (m' : ℝ) * (q : ℝ) :=
                mul_le_mul_of_nonneg_left hmp_le_q hm'pos.le
              exact le_trans h1 (le_trans hq_hi (div_le_div_of_nonneg_right hwX hDpos.le))
        · -- `P_hi < X / (D * m')` ⇒ `m' ∈ B2`!
          refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm'M, ?_, ?_⟩))
          · rw [div_lt_iff₀ (by positivity)]
            have h1 : (m' : ℝ) * (q : ℝ) ≤ (m' : ℝ) * (P_hi : ℝ) := mul_le_mul_of_nonneg_left hq_pR hm'pos.le
            have h2 : v / (2 * D) ≤ w / (2 * D) := div_le_div_of_nonneg_right hvw (by positivity)
            have h3 := (div_lt_iff₀ (show 0 < 2 * D by positivity)).mp (lt_of_le_of_lt h2 (lt_of_lt_of_le hq_lo h1))
            linarith
          · rw [le_div_iff₀ (by positivity)]
            have h1 := (lt_div_iff₀ (by positivity)).mp hfail_hi; linarith
      -- Bound `∑_{m' ∈ B1}`, `∑_{m' ∈ B2}`, `∑_{m' ∈ B3}` by `O((log L + 1) / L)` each!
      have hK_le : X / v ≤ L ^ 4 := by
        rw [div_le_iff₀ hvpos]
        have hmul := mul_le_mul_of_nonneg_left hvlo (pow_nonneg hL_pos.le 4)
        rw [mul_div_cancel₀ _ (pow_pos hL_pos 4).ne'] at hmul; linarith
      have hlog_2L4 : Real.log (2 * L ^ 4) + 1 ≤ 6 * (Real.log L + 1) := by
        rw [Real.log_mul (by norm_num) (pow_pos hL_pos 4).ne', Real.log_pow]
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        push_cast; linarith
      have h2L4_ge1 : 1 ≤ 2 * L ^ 4 := by
        have : 1 ≤ L ^ 4 := one_le_pow₀ hL_ge1
        linarith
      have hB1_bd : ∑ m' ∈ B1, idealTypeIDensityMul m' ≤
          (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) := by
        have hUlo_pos : (0 : ℝ) < (U_lo : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hUlo
        have h := hband_pred hXbandp hUlo hPhi (A := v / (2 * D * (U_lo : ℝ))) (B := X / (D * (U_lo : ℝ)))
          (K := 2 * L ^ 4) (by positivity) h2L4_ge1 (by
            have hrew : X / (D * (U_lo : ℝ)) = (X / v) * 2 * (v / (2 * D * (U_lo : ℝ))) := by
              field_simp [hDpos.ne', hUlo_pos.ne', hvpos.ne']
            rw [hrew]; nlinarith [show 0 < v / (2 * D * (U_lo : ℝ)) by positivity])
        have hmax : max (r'' + 1) 1 = r'' + 1 := Nat.max_eq_left (Nat.succ_pos r'')
        rw [hmax, Nat.succ_sub_one] at h
        refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc 32 * (Real.log (2 * L ^ 4) + 1) / (2 * τ * L)
            ≤ 32 * (6 * (Real.log L + 1)) / (2 * τ * L) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 192 * (Real.log L + 1) / (2 * τ * L) := by ring
      have hB2_bd : ∑ m' ∈ B2, idealTypeIDensityMul m' ≤
          (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) := by
        by_cases hP0 : P_hi = 0
        · have hemp : B2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro m' hm'
            have h1 := (Finset.mem_filter.mp hm').2.2
            rw [hP0, Nat.cast_zero, mul_zero, div_zero] at h1
            have : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm').1).1
            linarith
          rw [hemp, Finset.sum_empty]; positivity
        have hPhi_pos : (0 : ℝ) < (P_hi : ℝ) := by exact_mod_cast (show 0 < P_hi by omega)
        have h := hband_pred hXbandp hUlo hPhi (A := v / (2 * D * (P_hi : ℝ))) (B := X / (D * (P_hi : ℝ)))
          (K := 2 * L ^ 4) (by positivity) h2L4_ge1 (by
            have hrew : X / (D * (P_hi : ℝ)) = (X / v) * 2 * (v / (2 * D * (P_hi : ℝ))) := by
              field_simp [hDpos.ne', hPhi_pos.ne', hvpos.ne']
            rw [hrew]; nlinarith [show 0 < v / (2 * D * (P_hi : ℝ)) by positivity])
        have hmax : max (r'' + 1) 1 = r'' + 1 := Nat.max_eq_left (Nat.succ_pos r'')
        rw [hmax, Nat.succ_sub_one] at h
        refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc 32 * (Real.log (2 * L ^ 4) + 1) / (2 * τ * L)
            ≤ 32 * (6 * (Real.log L + 1)) / (2 * τ * L) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 192 * (Real.log L + 1) / (2 * τ * L) := by ring
      have hB3_bd : ∑ m' ∈ B3, idealTypeIDensityMul m' ≤
          (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) := by
        -- Decompose `m' ∈ M' = primeProdSet (r'' + 1) U_lo P_hi` as `m'' * p` with `p = maxPrimeFac m'`.
        rw [Finset.sum_filter, sum_primeProdSet_succ]
        calc ∑ m'' ∈ primeProdSet r'' U_lo P_hi,
              ∑ p ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun p => maxPrimeFac m'' < p),
                (if v / (4 * D) < (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ∧
                    (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ≤ X / D
                  then idealTypeIDensityMul (m'' * p) else 0)
            ≤ ∑ m'' ∈ primeProdSet r'' U_lo P_hi,
                idealTypeIDensityMul m'' * (192 * (Real.log L + 1) / (2 * τ * L)) := by
              refine Finset.sum_le_sum fun m'' hm'' => ?_
              have hm''1 := (mem_primeProdSet_iff.mp hm'').1
              have hm''pos : (0 : ℝ) < (m'' : ℝ) := by exact_mod_cast hm''1
              have hid_nn : 0 ≤ idealTypeIDensityMul m'' :=
                Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
              rw [← Finset.sum_filter]
              have hrew : ∑ p ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun p => maxPrimeFac m'' < p)).filter
                    (fun p => v / (4 * D) < (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ∧
                      (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ≤ X / D),
                    idealTypeIDensityMul (m'' * p) =
                  idealTypeIDensityMul m'' *
                    ∑ p ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun p => maxPrimeFac m'' < p)).filter
                      (fun p => v / (4 * D) < (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ∧
                        (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ≤ X / D),
                      idealTypeIDensity p := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p hp =>
                  idealTypeIDensityMul_mul_prime_of_lt hm''1
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ hid_nn
              have hsub : (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun p => maxPrimeFac m'' < p)).filter
                    (fun p => v / (4 * D) < (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ∧
                      (((m'' * p) * maxPrimeFac (m'' * p) : ℕ) : ℝ) ≤ X / D) ⊆
                  ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter
                    (fun p => Real.sqrt (v / (4 * D * (m'' : ℝ))) < (p : ℝ) ∧
                      (p : ℝ) ≤ Real.sqrt (X / (D * (m'' : ℝ)))) := by
                intro p hp
                have ⟨hp_a, hlo, hhi⟩ := Finset.mem_filter.mp hp
                have ⟨hp1, hlt⟩ := Finset.mem_filter.mp hp_a
                have hp_pr := (Finset.mem_filter.mp hp1).2
                have hmp_eq : maxPrimeFac (m'' * p) = p := by
                  have hall := (lt_maxPrimeFac_iff.mp hlt).1
                  have hpf : (m'' * p).primeFactors = insert p m''.primeFactors := by
                    rw [Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]
                    ext q; simp [Finset.mem_union, or_comm]
                  have hne' : (m'' * p).primeFactors.Nonempty := ⟨p, hpf ▸ Finset.mem_insert_self _ _⟩
                  unfold maxPrimeFac; rw [dif_pos hne']
                  refine le_antisymm (Finset.max'_le _ _ _ fun q hq => ?_)
                    (Finset.le_max' _ _ (hpf ▸ Finset.mem_insert_self _ _))
                  rw [hpf, Finset.mem_insert] at hq
                  rcases hq with rfl | hq'
                  · exact le_rfl
                  · exact (hall q hq').le
                rw [hmp_eq] at hlo hhi; push_cast at hlo hhi
                refine Finset.mem_filter.mpr ⟨hp1, ?_, ?_⟩
                · rw [Real.sqrt_lt' (by exact_mod_cast hp_pr.pos)]
                  rw [div_lt_iff₀ (by positivity)]
                  have := (div_lt_iff₀ (show 0 < 4 * D by positivity)).mp hlo; nlinarith
                · rw [Real.le_sqrt (by exact_mod_cast hp_pr.pos.le) (by positivity)]
                  rw [le_div_iff₀ (by positivity)]
                  have := (le_div_iff₀ hDpos).mp hhi; nlinarith
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                idealTypeIDensity_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) ?_
              have hratio_sqrt : Real.sqrt (X / (D * (m'' : ℝ))) ≤ (2 * L ^ 4) * Real.sqrt (v / (4 * D * (m'' : ℝ))) := by
                have h1 : X / (D * (m'' : ℝ)) ≤ (2 * L ^ 2) ^ 2 * (v / (4 * D * (m'' : ℝ))) := by
                  have hrew : (2 * L ^ 2) ^ 2 * (v / (4 * D * (m'' : ℝ))) = (L ^ 4 * v) / (D * (m'' : ℝ)) := by
                    field_simp [hDpos.ne', hm''pos.ne']; ring
                  rw [hrew]
                  have hXv : X ≤ L ^ 4 * v := by
                    have := mul_le_mul_of_nonneg_left hvlo (pow_nonneg hL_pos.le 4)
                    rwa [mul_div_cancel₀ _ (pow_pos hL_pos 4).ne'] at this
                  exact div_le_div_of_nonneg_right hXv (by positivity)
                have h2 := Real.sqrt_le_sqrt h1
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h2
                have h2L : 2 * L ^ 2 ≤ 2 * L ^ 4 := by
                  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL_ge1 (by norm_num)
                  linarith
                exact le_trans h2 (mul_le_mul_of_nonneg_right h2L (Real.sqrt_nonneg _))
              have hbd := sum_idealTypeIDensity_band_le (P_hi := P_hi) h2τ0 hX_band_cond hUlo (K := 2 * L ^ 4)
                h2L4_ge1 (Real.sqrt_pos.mpr (by positivity)) hratio_sqrt
              exact le_trans hbd (by
                calc 32 * (Real.log (2 * L ^ 4) + 1) / (2 * τ * L)
                    ≤ 32 * (6 * (Real.log L + 1)) / (2 * τ * L) :=
                      div_le_div_of_nonneg_right (by linarith) (by positivity)
                  _ = 192 * (Real.log L + 1) / (2 * τ * L) := by ring)
          _ = (∑ m'' ∈ primeProdSet r'' U_lo P_hi, idealTypeIDensityMul m'') *
                (192 * (Real.log L + 1) / (2 * τ * L)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) := by
              have h := hsum_pp hXtotpp hUlo hPhi
              simp only [Nat.succ_sub_one] at h
              exact mul_le_mul_of_nonneg_right h (by positivity)
      -- Combine `B1 ∪ B2 ∪ B3` and `hq_band`!
      have hsum_bad_M' : ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
              idealTypeIDensity q ≤
          (∑ m' ∈ B1 ∪ (B2 ∪ B3), idealTypeIDensityMul m') * (32 * (Real.log 2 + 1) / (2 * τ * L)) := by
        rw [Finset.sum_mul]
        have hstep1 : ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
              ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
                idealTypeIDensity q ≤
            ∑ m' ∈ (M'.filter (fun m' => ¬ isGood m')).filter (fun m' => m' ∈ B1 ∪ (B2 ∪ B3)),
              idealTypeIDensityMul m' * (32 * (Real.log 2 + 1) / (2 * τ * L)) := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun m' hm' => ?_
          have hm'M := (Finset.mem_filter.mp hm').1
          have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
            Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
          by_cases hmem : m' ∈ B1 ∪ (B2 ∪ B3)
          · simp only [hmem, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hq_band m' hm'M) hid_nn
          · simp only [hmem, ↓reduceIte]
            have hq0 : (∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
                idealTypeIDensity q) = 0 := by
              by_contra hne; exact hmem (hbad_sub m' hm' hne)
            rw [hq0, mul_zero]
        refine le_trans hstep1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m' _ _ => ?_)
        · intro m' hm'; exact (Finset.mem_filter.mp hm').2
        · have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
            Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
      have hunion_le : ∑ m' ∈ B1 ∪ (B2 ∪ B3), idealTypeIDensityMul m' ≤
          (∑ m' ∈ B1, idealTypeIDensityMul m') + (∑ m' ∈ B2, idealTypeIDensityMul m') +
          (∑ m' ∈ B3, idealTypeIDensityMul m') := by
        have hnn : ∀ m', 0 ≤ idealTypeIDensityMul m' := fun m' =>
          Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
        have h1 : ∑ m' ∈ B1 ∪ (B2 ∪ B3), idealTypeIDensityMul m' ≤
            (∑ m' ∈ B1, idealTypeIDensityMul m') + (∑ m' ∈ B2 ∪ B3, idealTypeIDensityMul m') := by
          have hu := Finset.sum_union_inter (s₁ := B1) (s₂ := B2 ∪ B3) (f := idealTypeIDensityMul)
          have hi : 0 ≤ ∑ m' ∈ B1 ∩ (B2 ∪ B3), idealTypeIDensityMul m' := Finset.sum_nonneg fun _ _ => hnn _
          linarith
        have h2 : ∑ m' ∈ B2 ∪ B3, idealTypeIDensityMul m' ≤
            (∑ m' ∈ B2, idealTypeIDensityMul m') + (∑ m' ∈ B3, idealTypeIDensityMul m') := by
          have hu := Finset.sum_union_inter (s₁ := B2) (s₂ := B3) (f := idealTypeIDensityMul)
          have hi : 0 ≤ ∑ m' ∈ B2 ∩ B3, idealTypeIDensityMul m' := Finset.sum_nonneg fun _ _ => hnn _
          linarith
        linarith
      have hlog2_le : Real.log 2 + 1 ≤ 2 * (Real.log L + 1) := by
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith
      have hpow_le : (64 / (2 * τ)) ^ r'' ≤ (64 / (2 * τ)) ^ (r'' + 1) := by
        have hge1 : 1 ≤ 64 / (2 * τ) := by rw [le_div_iff₀ h2τ0]; linarith
        rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 64 / (2 * τ)) r'']
      calc ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
              idealTypeIDensity q
          ≤ ((64 / (2 * τ)) ^ r'' * (576 * (Real.log L + 1) / (2 * τ * L))) *
              (32 * (2 * (Real.log L + 1)) / (2 * τ * L)) := by
            refine le_trans hsum_bad_M' (mul_le_mul ?_ ?_ (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity) (by positivity))
            · linarith [show (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) +
                (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) +
                (64 / (2 * τ)) ^ r'' * (192 * (Real.log L + 1) / (2 * τ * L)) =
                (64 / (2 * τ)) ^ r'' * (576 * (Real.log L + 1) / (2 * τ * L)) by ring]
            · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (9216 * (64 / (2 * τ)) ^ r'' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
            field_simp [hτ0.ne', hL_pos.ne']; ring
        _ ≤ (10 ^ 4 * (64 / (2 * τ)) ^ (r'' + 1) / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 64 / (2 * τ)) r'']) (sq_nonneg τ)
  -- Step 3: Assemble good + bad + freezing errors!
  have hdisj_Q : ∀ (w : ℝ) (m' : ℕ), 0 < w →
      (∑ s ∈ Finset.range J, ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
          (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s), idealTypeIDensity q) =
      ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
        (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D), idealTypeIDensity q := by
    intro w m' hwpos
    let Qbase := ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)
    let slQ : ℕ → Finset ℕ := fun s => Qbase.filter (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s)
    have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint slQ := by
      intro s1 _ s2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
      have ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp h1
      have ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp h2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : Ds (s1 + 1) ≤ Ds s2 := by
          dsimp only [Ds]
          have : ((s1 + 1 : ℕ) : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast hlt
          exact mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right this hJ_pos.le]) hDpos.le
        linarith [div_le_div_of_nonneg_left hwpos.le (hDs_pos (s1 + 1)) hle]
      · have hle : Ds (s2 + 1) ≤ Ds s1 := by
          dsimp only [Ds]
          have : ((s2 + 1 : ℕ) : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast hgt
          exact mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right this hJ_pos.le]) hDpos.le
        linarith [div_le_div_of_nonneg_left hwpos.le (hDs_pos (s2 + 1)) hle]
    have hcov : Qbase.filter (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D) =
        (Finset.range J).biUnion slQ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, slQ]
      constructor
      · rintro ⟨hq, hlo, hhi⟩
        have hmq_pos : (0 : ℝ) < ((m' * q : ℕ) : ℝ) := lt_trans (by positivity) hlo
        have hwm_ge : D ≤ w / ((m' * q : ℕ) : ℝ) := (le_div_iff₀ hmq_pos).mpr (by linarith [(le_div_iff₀ hDpos).mp hhi])
        have hwm_lt : w / ((m' * q : ℕ) : ℝ) < 2 * D := (div_lt_iff₀ hmq_pos).mpr (by linarith [(div_lt_iff₀ (show 0 < 2 * D by linarith)).mp hlo])
        set t : ℝ := (w / ((m' * q : ℕ) : ℝ) / D - 1) * (J : ℝ)
        have ht0 : 0 ≤ t := mul_nonneg (by rw [sub_nonneg, one_le_div hDpos]; exact hwm_ge) hJ_pos.le
        have ht_lt : t < (J : ℝ) := by
          have : w / ((m' * q : ℕ) : ℝ) / D < 2 := (div_lt_iff₀ hDpos).mpr (by linarith)
          nlinarith
        refine ⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr ht_lt, hq, ?_, ?_⟩
        · have hs1 : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
          have hltD : w / ((m' * q : ℕ) : ℝ) < Ds (⌊t⌋₊ + 1) := by
            dsimp only [Ds, t] at hs1 ⊢
            have h1 := (lt_div_iff₀ hJ_pos).mpr hs1
            have := (div_lt_iff₀ hDpos).mp (show w / ((m' * q : ℕ) : ℝ) / D < 1 + ((⌊t⌋₊ + 1 : ℕ) : ℝ) / (J : ℝ) by linarith)
            linarith
          exact (div_lt_iff₀ (hDs_pos (⌊t⌋₊ + 1))).mpr (by linarith [(div_lt_iff₀ hmq_pos).mp hltD])
        · have hs0 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
          have hgeD : Ds ⌊t⌋₊ ≤ w / ((m' * q : ℕ) : ℝ) := by
            dsimp only [Ds, t] at hs0 ⊢
            have h1 := (div_le_iff₀ hJ_pos).mpr hs0
            have := (le_div_iff₀ hDpos).mp (show 1 + (⌊t⌋₊ : ℝ) / (J : ℝ) ≤ w / ((m' * q : ℕ) : ℝ) / D by linarith)
            linarith
          exact (le_div_iff₀ (hDs_pos ⌊t⌋₊)).mpr (by linarith [(le_div_iff₀ hmq_pos).mp hgeD])
      · rintro ⟨s, hs, hq, hlo, hhi⟩
        exact ⟨hq, lt_of_le_of_lt (div_le_div_of_nonneg_left hwpos.le (hDs_pos (s + 1)) (hDs_le2D (s + 1) (by omega))) hlo,
          le_trans hhi (div_le_div_of_nonneg_left hwpos.le hDpos (hDs_geD s))⟩
    rw [hcov, Finset.sum_biUnion hdisj]
  -- Bound `|∑ s, convDensitySum A0 (Ds s) * (T_s(v) - T_s(X))|`.
  set Fv := ∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
    ∑ m ∈ M_set.filter (fun m : ℕ => v / Ds (s + 1) < (m : ℝ) ∧ (m : ℝ) ≤ v / Ds s), idealTypeIDensityMul m
  set FX := ∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
    ∑ m ∈ M_set.filter (fun m : ℕ => X / Ds (s + 1) < (m : ℝ) ∧ (m : ℝ) ≤ X / Ds s), idealTypeIDensityMul m
  have hF_diff : |Fv - FX| ≤
      (3 / (2 * τ)) * (S_A0 / L) *
        (C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
          2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16)) +
        2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2)) := by
    have hsplit_s : Fv - FX =
        (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
            ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q))) +
        (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            (∑ q ∈ Qv s m', idealTypeIDensity q)) -
        (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            (∑ q ∈ QX s m', idealTypeIDensity q)) := by
      dsimp only [Fv, FX]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hTs_eq s v, hTs_eq s X, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not M' isGood]
      have h1 : ∑ m' ∈ M'.filter isGood, (idealTypeIDensityMul m' * (∑ q ∈ Qv s m', idealTypeIDensity q) -
            idealTypeIDensityMul m' * (∑ q ∈ QX s m', idealTypeIDensity q)) =
          ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
            ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q)) :=
        Finset.sum_congr rfl fun m' _ => (mul_sub _ _ _).symm
      rw [h1, Finset.sum_sub_distrib]; ring
    rw [hsplit_s]
    have hgood_sum : |∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
            ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q))| ≤
        (3 / (2 * τ)) * (S_A0 / L) *
          (C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
            2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16))) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      set Eg : ℝ := ((100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2)) +
        (2 * C_si * ((1 / τ) ^ 20 / L ^ 20 + (1 / τ) / ((J : ℝ) ^ 2 * L) + 2 / L ^ 20))
      have hEg_nn : 0 ≤ Eg := by positivity
      have hpt : ∀ s ∈ Finset.range J,
          |convDensitySum A0 (Ds s) *
            ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
              ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q))| ≤
          ((3 / (2 * τ)) * (S_A0 / L)) * (C_m' * Eg) := by
        intro s hs
        rw [abs_mul, abs_of_nonneg (hconv_bound s).1]
        refine mul_le_mul (hconv_bound s).2 ?_ (abs_nonneg _) (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ m' ∈ M'.filter isGood, |idealTypeIDensityMul m' *
                ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q))|
            ≤ ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' * Eg := by
              refine Finset.sum_le_sum fun m' hm' => ?_
              have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
                Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
              rw [abs_mul, abs_of_nonneg hid_nn]
              exact mul_le_mul_of_nonneg_left (hgood_diff s hs m' hm') hid_nn
          _ = (∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m') * Eg := (Finset.sum_mul _ _ _).symm
          _ ≤ C_m' * Eg := mul_le_mul_of_nonneg_right
              (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
                (hsum_r' hXtot hUlo hPhi)) hEg_nn
      calc ∑ s ∈ Finset.range J, _ ≤ ∑ _s ∈ Finset.range J, ((3 / (2 * τ)) * (S_A0 / L)) * (C_m' * Eg) :=
            Finset.sum_le_sum hpt
        _ = ((3 / (2 * τ)) * (S_A0 / L)) * (C_m' * ((J : ℝ) * Eg)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ((3 / (2 * τ)) * (S_A0 / L)) *
              (C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
                2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            have ht1 : (J : ℝ) * ((100 / τ ^ 2) * (Real.log L + 1) / ((J : ℝ) * L ^ 2)) =
                (100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 := by field_simp [hJ_pos.ne']
            have ht2 : (J : ℝ) * ((1 / τ) ^ 20 / L ^ 20) ≤ 2 * (1 / τ) ^ 20 / L ^ 16 := by
              calc (J : ℝ) * ((1 / τ) ^ 20 / L ^ 20) ≤ (2 * L ^ 4) * ((1 / τ) ^ 20 / L ^ 20) :=
                    mul_le_mul_of_nonneg_right hJ_le (by positivity)
                _ = 2 * (1 / τ) ^ 20 / L ^ 16 := by field_simp [hL_pos.ne']
            have ht3 : (J : ℝ) * ((1 / τ) / ((J : ℝ) ^ 2 * L)) ≤ (1 / τ) / L ^ 5 := by
              have hrew : (J : ℝ) * ((1 / τ) / ((J : ℝ) ^ 2 * L)) = (1 / τ) / ((J : ℝ) * L) := by
                field_simp [hJ_pos.ne', hL_pos.ne']
              rw [hrew]
              calc (1 / τ) / ((J : ℝ) * L) ≤ (1 / τ) / (L ^ 4 * L) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hJ_ge hL_pos.le)
                _ = (1 / τ) / L ^ 5 := by ring
            have ht4 : (J : ℝ) * (2 / L ^ 20) ≤ 4 / L ^ 16 := by
              calc (J : ℝ) * (2 / L ^ 20) ≤ (2 * L ^ 4) * (2 / L ^ 20) := mul_le_mul_of_nonneg_right hJ_le (by positivity)
                _ = 4 / L ^ 16 := by field_simp [hL_pos.ne']; ring
            dsimp only [Eg]; nlinarith
    have hbad_sum : ∀ w : ℝ, v ≤ w → w ≤ X →
        |∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
              idealTypeIDensity q| ≤
        (3 / (2 * τ)) * (S_A0 / L) *
          ((10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2)) := by
      intro w hvw hwX
      have hwpos : 0 < w := lt_of_lt_of_le hvpos hvw
      have hnn : 0 ≤ ∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
              idealTypeIDensity q :=
        Finset.sum_nonneg fun s _ => mul_nonneg (hconv_bound s).1 (Finset.sum_nonneg fun m' _ =>
          mul_nonneg (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
            (Finset.sum_nonneg fun q hq => idealTypeIDensity_nonneg
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2))
      rw [abs_of_nonneg hnn]
      calc ∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
            ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
              ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
                idealTypeIDensity q
          ≤ ∑ s ∈ Finset.range J, ((3 / (2 * τ)) * (S_A0 / L)) *
              ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
                ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                  (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
                  idealTypeIDensity q :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hconv_bound s).2 (Finset.sum_nonneg fun m' _ =>
              mul_nonneg (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
                (Finset.sum_nonneg fun q hq => idealTypeIDensity_nonneg
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2))
        _ = ((3 / (2 * τ)) * (S_A0 / L)) *
              ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
                ∑ s ∈ Finset.range J,
                  ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                    (fun q => w / Ds (s + 1) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / Ds s),
                    idealTypeIDensity q := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun m' _ => (Finset.mul_sum _ _ _).symm
        _ = ((3 / (2 * τ)) * (S_A0 / L)) *
              ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
                ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                  (fun q => w / (2 * D) < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ w / D),
                  idealTypeIDensity q := by
            congr 1; refine Finset.sum_congr rfl fun m' _ => by rw [hdisj_Q w m' hwpos]
        _ ≤ ((3 / (2 * τ)) * (S_A0 / L)) *
              ((10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbad_total w hvw hwX) (by positivity)
    have ht1 := abs_sub
      ((∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
            ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q))) +
        (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
          ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
            (∑ q ∈ Qv s m', idealTypeIDensity q)))
      (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
        ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
          (∑ q ∈ QX s m', idealTypeIDensity q))
    have ht2 := abs_add_le
      (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
        ∑ m' ∈ M'.filter isGood, idealTypeIDensityMul m' *
          ((∑ q ∈ Qv s m', idealTypeIDensity q) - (∑ q ∈ QX s m', idealTypeIDensity q)))
      (∑ s ∈ Finset.range J, convDensitySum A0 (Ds s) *
        ∑ m' ∈ M'.filter (fun m' => ¬ isGood m'), idealTypeIDensityMul m' *
          (∑ q ∈ Qv s m', idealTypeIDensity q))
    have hbv := hbad_sum v le_rfl hvhi
    have hbX := hbad_sum X hvhi le_rfl
    linarith
  -- Final triangle inequality combining `hfreeze v`, `hfreeze X`, and `hF_diff`.
  have hsplit_all : roughMainH A0 M_set D v - roughMainH A0 M_set D X =
      (roughMainH A0 M_set D v - Fv) - (roughMainH A0 M_set D X - FX) + (Fv - FX) := by ring
  rw [hsplit_all]
  have ht1 := abs_add_le ((roughMainH A0 M_set D v - Fv) - (roughMainH A0 M_set D X - FX)) (Fv - FX)
  have ht2 := abs_sub (roughMainH A0 M_set D v - Fv) (roughMainH A0 M_set D X - FX)
  have hfv := hfreeze v hvpos
  have hfX := hfreeze X hXpos
  -- Cleanly dominate all terms by `C_all * S_A0 * ((log L + 1)^2 / L^3)`.
  have hL1_ge : 1 ≤ (Real.log L + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hLlog_le : Real.log L + 1 ≤ (Real.log L + 1) ^ 2 := by nlinarith
  have hL2_le_L5 : 1 / L ^ 5 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL_ge1 (by norm_num))
  have hL2_le_L16 : 1 / L ^ 16 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL_ge1 (by norm_num))
  have hL3_le_L7 : 1 / L ^ 7 ≤ 1 / L ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL_ge1 (by norm_num))
  have hlog2_le2 : Real.log 2 + 1 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hCm'_nn : 0 ≤ C_m' := by dsimp only [C_m']; positivity
  have hfrz_clean : 2 * ((S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
        ((64 / (2 * τ)) ^ r' * (32 * (Real.log 2 + 1) / (2 * τ * L)))) ≤
      ((6 / τ) * (100 * C_m' / τ)) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
    have hrew : 2 * ((S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
          ((64 / (2 * τ)) ^ r' * (32 * (Real.log 2 + 1) / (2 * τ * L)))) =
        (72 * (Real.log 2 + 1) * C_m' / τ ^ 3) * (S_A0 * (1 / L ^ 7)) := by
      change 2 * ((S_A0 / ((2 * τ / 3) ^ 2 * L ^ 6)) *
        (C_m' * (32 * (Real.log 2 + 1) / (2 * τ * L)))) = _
      field_simp [hτ0.ne', hL_pos.ne']; ring
    rw [hrew]
    have h1 : 72 * (Real.log 2 + 1) ≤ 144 := by linarith
    have hτL : 1 / τ ≤ L / 20 := by
      rw [div_le_div_iff₀ hτ0 (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hL_ge hτ0.le
      rw [show τ * (20 / τ) = 20 by field_simp [hτ0.ne']] at hmul
      linarith
    calc (72 * (Real.log 2 + 1) * C_m' / τ ^ 3) * (S_A0 * (1 / L ^ 7))
        ≤ (144 * C_m' / τ ^ 2) * (L / 20) * (S_A0 * (1 / L ^ 7)) := by
          have h3 : 72 * (Real.log 2 + 1) * C_m' / τ ^ 3 = (72 * (Real.log 2 + 1) * C_m' / τ ^ 2) * (1 / τ) := by ring
          rw [h3]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hSA0_nn (by positivity))
          have hnum : 72 * (Real.log 2 + 1) * C_m' ≤ 144 * C_m' := mul_le_mul_of_nonneg_right h1 hCm'_nn
          exact mul_le_mul (div_le_div_of_nonneg_right hnum (sq_nonneg τ)) hτL
            (by positivity) (div_nonneg (mul_nonneg (by norm_num) hCm'_nn) (sq_nonneg τ))
      _ = (144 / 20 * C_m' / τ ^ 2) * S_A0 * (1 / L ^ 6) := by
          have hL7 : L * (1 / L ^ 7) = 1 / L ^ 6 := by field_simp [hL_pos.ne']
          calc (144 * C_m' / τ ^ 2) * (L / 20) * (S_A0 * (1 / L ^ 7))
              = (144 / 20 * C_m' / τ ^ 2) * S_A0 * (L * (1 / L ^ 7)) := by ring
            _ = (144 / 20 * C_m' / τ ^ 2) * S_A0 * (1 / L ^ 6) := by rw [hL7]
      _ ≤ ((6 / τ) * (100 * C_m' / τ)) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
          have hL36 : 1 / L ^ 6 ≤ (Real.log L + 1) ^ 2 / L ^ 3 := by
            calc 1 / L ^ 6 ≤ 1 / L ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL_ge1 (by norm_num))
              _ ≤ (Real.log L + 1) ^ 2 / L ^ 3 := div_le_div_of_nonneg_right hL1_ge (by positivity)
          have hcoeff : 144 / 20 * C_m' / τ ^ 2 ≤ (6 / τ) * (100 * C_m' / τ) := by
            rw [show (6 / τ) * (100 * C_m' / τ) = 600 * C_m' / τ ^ 2 by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hCm'_nn) (sq_nonneg τ)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hcoeff hSA0_nn) hL36 (by positivity)
            (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hCm'_nn) hτ0.le)) hSA0_nn)
  have hF_clean : (3 / (2 * τ)) * (S_A0 / L) *
        (C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
          2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16)) +
        2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2)) ≤
      (6 / τ) * (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
        10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
    have hinner : C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
          2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16)) +
        2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) ≤
        (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
          10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
      have h1τ_le20 : 1 / τ ≤ 1 / τ ^ 20 := by
        have h1 : τ ^ 20 ≤ τ := by
          have : τ ^ 20 = τ * τ ^ 19 := by ring
          rw [this]; nlinarith [pow_le_one₀ hτ0.le (show τ ≤ 1 by linarith) (n := 19)]
        exact one_div_le_one_div_of_le (by positivity) h1
      have h1τ_eq : (1 / τ) ^ 20 = 1 / τ ^ 20 := by rw [one_div_pow]
      have ha : (100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 ≤ (100 / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
        have hrew : (100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 = (100 / τ ^ 2) * ((Real.log L + 1) / L ^ 2) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLlog_le (by positivity)) (by positivity)
      have hb : 2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16) ≤
          (10 * C_si / τ ^ 20 + 20 * C_si) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
        rw [h1τ_eq]
        have h1 : 2 * (1 / τ ^ 20) / L ^ 16 ≤ 2 / τ ^ 20 * ((Real.log L + 1) ^ 2 / L ^ 2) := by
          calc 2 * (1 / τ ^ 20) / L ^ 16 = (2 / τ ^ 20) * (1 / L ^ 16) := by ring
            _ ≤ (2 / τ ^ 20) * ((Real.log L + 1) ^ 2 / L ^ 2) :=
                mul_le_mul_of_nonneg_left (le_trans hL2_le_L16 (div_le_div_of_nonneg_right hL1_ge (by positivity))) (by positivity)
        have h2 : (1 / τ) / L ^ 5 ≤ (1 / τ ^ 20) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
          calc (1 / τ) / L ^ 5 = (1 / τ) * (1 / L ^ 5) := by ring
            _ ≤ (1 / τ ^ 20) * ((Real.log L + 1) ^ 2 / L ^ 2) :=
                mul_le_mul h1τ_le20 (le_trans hL2_le_L5 (div_le_div_of_nonneg_right hL1_ge (by positivity))) (by positivity) (by positivity)
        have h3 : 4 / L ^ 16 ≤ 4 * ((Real.log L + 1) ^ 2 / L ^ 2) := by
          calc 4 / L ^ 16 = 4 * (1 / L ^ 16) := by ring
            _ ≤ 4 * ((Real.log L + 1) ^ 2 / L ^ 2) :=
                mul_le_mul_of_nonneg_left (le_trans hL2_le_L16 (div_le_div_of_nonneg_right hL1_ge (by positivity))) (by positivity)
        have hsum : 2 * C_si * (2 / τ ^ 20 + 1 / τ ^ 20 + 4) ≤ 10 * C_si / τ ^ 20 + 20 * C_si := by
          have : 0 ≤ C_si / τ ^ 20 := by positivity
          linarith [show 2 * C_si * (2 / τ ^ 20 + 1 / τ ^ 20 + 4) = 6 * (C_si / τ ^ 20) + 8 * C_si by ring,
            show 10 * C_si / τ ^ 20 + 20 * C_si = 10 * (C_si / τ ^ 20) + 20 * C_si by ring]
        calc 2 * C_si * (2 * (1 / τ ^ 20) / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16)
            ≤ 2 * C_si * (2 / τ ^ 20 * ((Real.log L + 1) ^ 2 / L ^ 2) +
                (1 / τ ^ 20) * ((Real.log L + 1) ^ 2 / L ^ 2) +
                4 * ((Real.log L + 1) ^ 2 / L ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * C_si * (2 / τ ^ 20 + 1 / τ ^ 20 + 4)) * ((Real.log L + 1) ^ 2 / L ^ 2) := by ring
          _ ≤ (10 * C_si / τ ^ 20 + 20 * C_si) * ((Real.log L + 1) ^ 2 / L ^ 2) :=
              mul_le_mul_of_nonneg_right hsum (by positivity)
      have hc : 2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) ≤ 10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2 := by
        have : 0 ≤ (64 / (2 * τ)) ^ r' / τ ^ 2 := by positivity
        linarith [show 2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) = 2 * 10 ^ 4 * ((64 / (2 * τ)) ^ r' / τ ^ 2) by ring,
          show 10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2 = 10 ^ 5 * ((64 / (2 * τ)) ^ r' / τ ^ 2) by ring]
      have hCm_nn : 0 ≤ C_m' := hCm'_nn
      have hq_nn : 0 ≤ (Real.log L + 1) ^ 2 / L ^ 2 := by positivity
      have hsum_ab : (100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
          2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16) ≤
          2 * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) * ((Real.log L + 1) ^ 2 / L ^ 2) := by
        have hpos_rhs : 0 ≤ (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) * ((Real.log L + 1) ^ 2 / L ^ 2) := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_left hsum_ab hCm_nn
      have h2 := mul_le_mul_of_nonneg_right hc hq_nn
      linarith
    calc (3 / (2 * τ)) * (S_A0 / L) *
          (C_m' * ((100 / τ ^ 2) * (Real.log L + 1) / L ^ 2 +
            2 * C_si * (2 * (1 / τ) ^ 20 / L ^ 16 + (1 / τ) / L ^ 5 + 4 / L ^ 16)) +
          2 * (10 ^ 4 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2))
        ≤ (3 / (2 * τ)) * (S_A0 / L) *
            ((2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
              10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * ((Real.log L + 1) ^ 2 / L ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg (by positivity) (div_nonneg hSA0_nn hL_pos.le))
      _ = (3 / (2 * τ)) * (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
            10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by ring
      _ ≤ (6 / τ) * (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
            10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
          have hbig_nn : 0 ≤ 2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
              10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2 := by
            have h1 : 0 ≤ 2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) :=
              mul_nonneg (mul_nonneg (by norm_num) hCm'_nn) (by positivity)
            have h2 : 0 ≤ 10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2 := by positivity
            linarith
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hbig_nn) hSA0_nn) (by positivity)
          rw [div_le_div_iff₀ (by positivity) hτ0]; linarith
  have hCall_eq : C_all * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) =
      (6 / τ) * (2 * C_m' * (100 / τ ^ 2 + 10 * C_si / τ ^ 20 + 20 * C_si) +
        10 ^ 5 * (64 / (2 * τ)) ^ r' / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
      ((6 / τ) * (100 * C_m' / τ)) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
    dsimp only [C_all]; ring
  linarith

end

end HeathBrown2001

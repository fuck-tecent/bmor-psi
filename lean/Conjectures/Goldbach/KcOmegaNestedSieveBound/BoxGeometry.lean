import Conjectures.Goldbach.PandingEndpointBound

namespace KcNestedSieve

open Filter
open scoped Topology

/-- The geometric partition of the Pan–Ding argument works down to the
    lower endpoint used in its convolution estimate. -/
lemma box_geometry {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 1 / 8 ≤ τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      (pan_z N : ℝ) < (1 - ε) * (N : ℝ) ∧
      pan_Rlo N τ ≤ pan_Rhi N ε ∧
      0 < pan_delta N ∧
      pan_delta N ≤ 1 ∧
      ∀ j < pan_J N ε τ,
        (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_M N ε τ j : ℝ) ∧
        (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_U N ε τ j : ℝ) ∧
        (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) ∧
        (pan_U N ε τ j : ℝ) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) ∧
        (pan_U N ε τ j : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
  have hlogt : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    hlogt.eventually (eventually_ge_atTop 2)
  have hE2 : ∀ᶠ N : ℕ in atTop, 4 ≤ N := eventually_ge_atTop 4
  have hE3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 : ℝ) + 2 < (1 - ε) * (N : ℝ) := by
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) ^ (1 / 4 : ℝ) + 2) / (N : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine (by simpa using h1.add h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 4 : ℝ)) + 2 / (N : ℝ))
          atTop (nhds 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      rw [add_div, add_left_inj]
      have hsub : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
      rw [← hsub, Real.rpow_sub hNp, Real.rpow_one]
    filter_upwards [hr.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - ε)),
      eventually_ge_atTop 1] with N hlt hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    exact (div_lt_iff₀ hNp).mp hlt
  have hE4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ τ ≤ Real.sqrt (ε * (N : ℝ)) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - τ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - τ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow.eventually (eventually_ge_atTop (1 / Real.sqrt ε)),
      eventually_ge_atTop 1] with N hN hN1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsq : Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (ε * (N : ℝ)) := by
      rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
    rw [← hsq, ← div_le_iff₀' (Real.sqrt_pos.mpr hε0)]
    have hsub : (N : ℝ) ^ τ / Real.sqrt ε ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (1 / 2 - τ) := by
      rw [div_eq_mul_inv, mul_comm _ (Real.sqrt ε)⁻¹]
      rw [mul_comm ((N : ℝ) ^ τ)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNp.le _)
      simpa [one_div] using hN
    have hadd : (N : ℝ) ^ τ * (N : ℝ) ^ (1 / 2 - τ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNp]; congr 1; ring
    linarith
  have hE5 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ τ - 1 ∧
      (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 ∧
      (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (N : ℝ) ^ τ := by
    have hlogtau := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 16 : ℝ) 40 (by norm_num)
    have h1 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 16 : ℝ) + 2 ≤ (N : ℝ) ^ τ - 1 := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (τ - 1 / 16)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < τ - 1 / 16)).comp tendsto_natCast_atTop_atTop
      have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hpow.eventually (eventually_ge_atTop 2),
        hpow1.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with N hN hN1 hNpos
      have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hmul : 2 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ τ := by
        calc 2 * (N : ℝ) ^ (1 / 16 : ℝ)
            ≤ (N : ℝ) ^ (τ - 1 / 16) * (N : ℝ) ^ (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNp.le _)
          _ = (N : ℝ) ^ τ := by rw [← Real.rpow_add hNp]; congr 1; ring
      linarith
    have h2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 16 : ℝ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / 16 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 16)).comp tendsto_natCast_atTop_atTop
      have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hpow.eventually (eventually_ge_atTop (4 / Real.sqrt ε)),
        hpow1.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hN hN1 hNpos
      have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hsq : Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (ε * (N : ℝ)) := by
        rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
      have hmul : 4 / Real.sqrt ε * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc 4 / Real.sqrt ε * (N : ℝ) ^ (1 / 16 : ℝ)
            ≤ (N : ℝ) ^ (1 / 2 - 1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNp.le _)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNp]; congr 1; ring
      have hmul2 : 4 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ Real.sqrt (ε * (N : ℝ)) := by
        rw [← hsq]
        have := mul_le_mul_of_nonneg_left hmul (Real.sqrt_pos.mpr hε0).le
        have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
        calc 4 * (N : ℝ) ^ (1 / 16 : ℝ)
            = Real.sqrt ε * (4 / Real.sqrt ε * (N : ℝ) ^ (1 / 16 : ℝ)) := by field_simp [hne]
          _ ≤ Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) := this
      linarith
    have h3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (N : ℝ) ^ τ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hrp := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 / 8 : ℝ) ≤ τ)
      have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith
    filter_upwards [hlogtau, h1, h2, h3] with N hlt h1' h2' h3'
    have hlt' : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
      simpa [Real.rpow_natCast] using hlt
    have ha : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ τ - 1 := by
      calc (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ (1 / 16 : ℝ) + 1 := add_le_add hlt' le_rfl
        _ ≤ (N : ℝ) ^ τ - 1 := by linarith [h1']
    have hb : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 := by
      calc (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ (1 / 16 : ℝ) + 1 := add_le_add hlt' le_rfl
        _ ≤ Real.sqrt (ε * (N : ℝ)) / 2 := h2'
    exact ⟨ha, hb, h3'⟩
  filter_upwards [hE1, hE2, hE3, hE4, hE5] with N hℓ hN4 hN14 hRlh hbounds
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hℓ1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hℓpos : 0 < Real.log (N : ℝ) := by linarith
  have hδpos : 0 < pan_delta N := by
    unfold pan_delta
    have : 0 < (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_pos_of_pos hℓpos _
    linarith
  have hδ1 : pan_delta N ≤ 1 := by
    unfold pan_delta
    have hpow : (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)
    linarith
  have hzlt : (pan_z N : ℝ) < (1 - ε) * (N : ℝ) := by
    have hDle : (pan_D N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      unfold pan_D Taske724d7d203de1af512de02c5_level
      have hfl : ((⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ)⌋₊ : ℕ) : ℝ) ≤
          (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) :=
        Nat.floor_le (by positivity)
      have hpow1 : 1 ≤ (Real.log (N : ℝ)) ^ (100 : ℕ) := one_le_pow₀ hℓ1
      exact le_trans hfl (div_le_self (Real.rpow_nonneg hNpos.le _) hpow1)
    have hDr : (pan_D N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (pan_D N : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hDle (by norm_num)
      have h2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hNpos.le]; norm_num
      linarith
    have hzc : (pan_z N : ℝ) < (pan_D N : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      unfold pan_z
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  refine ⟨hzlt, hRlh, hδpos, hδ1, ?_⟩
  intro j hj
  have hlog1δ : 0 < Real.log (1 + pan_delta N) := Real.log_pos (by linarith)
  have hjle : (j : ℝ) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) := by
    have hjlt : j < ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ + 1 := hj
    have hjle' : j ≤ ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ := by omega
    have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
    have hrat : 1 ≤ pan_Rhi N ε / pan_Rlo N τ := (one_le_div hRlo_pos).mpr hRlh
    have hnum : 0 ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) := Real.log_nonneg hrat
    exact le_trans (by exact_mod_cast hjle') (Nat.floor_le (div_nonneg hnum hlog1δ.le))
  have hpow_le : pan_Rlo N τ * (1 + pan_delta N) ^ j ≤ pan_Rhi N ε := by
    have hjmul : (j : ℝ) * Real.log (1 + pan_delta N) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) :=
      (le_div_iff₀ hlog1δ).mp hjle
    have hexp : (1 + pan_delta N) ^ j ≤ pan_Rhi N ε / pan_Rlo N τ := by
      have h1 : Real.log ((1 + pan_delta N) ^ j) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) := by
        rw [Real.log_pow]; exact hjmul
      have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
      have hRhi_pos : 0 < pan_Rhi N ε := lt_of_lt_of_le hRlo_pos hRlh
      exact (Real.log_le_log_iff (pow_pos (by linarith) _) (div_pos hRhi_pos hRlo_pos)).mp h1
    have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
    exact (le_div_iff₀' hRlo_pos).mp hexp
  have hL1_ge : pan_Rlo N τ ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
    rw [pan_L_add_one_eq_ceil hN1 hδpos.le j]
    have h1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ j := one_le_pow₀ (by linarith)
    have h2 : pan_Rlo N τ ≤ pan_Rlo N τ * (1 + pan_delta N) ^ j :=
      le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) h1
    exact le_trans h2 (Nat.le_ceil _)
  have hL1_le : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ pan_Rhi N ε + 1 := by
    rw [pan_L_add_one_eq_ceil hN1 hδpos.le j]
    have hlt := Nat.ceil_lt_add_one
      (mul_nonneg (Real.rpow_nonneg hNpos.le τ) (pow_nonneg (by linarith : 0 ≤ 1 + pan_delta N) j))
    unfold pan_Rlo at hpow_le ⊢
    linarith
  have hRhi_ge1 : 1 ≤ pan_Rhi N ε := by
    have h40 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (40 : ℕ) := one_le_pow₀ hℓ1
    have h2 : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ pan_Rhi N ε / 2 := hbounds.2.1
    linarith
  have hL1_le2 : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ 2 * pan_Rhi N ε := by linarith
  have hM_ge : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_M N ε τ j : ℝ) := by
    have hL1_pos : (0 : ℝ) < ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
      linarith
    have hdiv : pan_Rhi N ε / 2 ≤ ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      have hsq : pan_Rhi N ε * pan_Rhi N ε = ε * (N : ℝ) := by
        unfold pan_Rhi
        exact Real.mul_self_sqrt (by positivity)
      rw [div_le_div_iff₀ (by norm_num) hL1_pos]
      calc pan_Rhi N ε * ((pan_L N ε τ j + 1 : ℕ) : ℝ)
          ≤ pan_Rhi N ε * (2 * pan_Rhi N ε) :=
            mul_le_mul_of_nonneg_left hL1_le2 (by positivity)
        _ = (ε * (N : ℝ)) * 2 := by rw [← hsq]; ring
    have hfl : ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1) - 1 < (pan_M N ε τ j : ℝ) := by
      unfold pan_M
      exact Nat.sub_one_lt_floor _
    have hcast : ((pan_L N ε τ j + 1 : ℕ) : ℝ) = (pan_L N ε τ j : ℝ) + 1 := by push_cast; ring
    rw [← hcast] at hfl
    change Real.sqrt (ε * (N : ℝ)) / 2 ≤ _ at hdiv
    linarith [hbounds.2.1]
  have hU_ge : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_U N ε τ j : ℝ) := by
    have hL1_ge' : (N : ℝ) ^ τ ≤ ((pan_L N ε τ (j + 1) + 1 : ℕ) : ℝ) := by
      rw [pan_L_add_one_eq_ceil hN1 hδpos.le (j + 1)]
      have h1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ (j + 1) := one_le_pow₀ (by linarith)
      have h2 : pan_Rlo N τ ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) h1
      exact le_trans h2 (Nat.le_ceil _)
    have hUcast : (pan_U N ε τ j : ℝ) + 1 = ((pan_L N ε τ (j + 1) + 1 : ℕ) : ℝ) := by
      unfold pan_U; push_cast; ring
    linarith [hbounds.1]
  have hU_leL : (pan_U N ε τ j : ℝ) ≤
      ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
    have hU1 := pan_U_le_L_mul (ε := ε) (τ := τ) hN1 hδpos.le j
    have hδle : pan_delta N ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by
      unfold pan_delta
      have hpos : 0 ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_nonneg hℓpos.le _
      linarith
    have h1 : 1 + pan_delta N ≤ 1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by linarith
    exact le_trans hU1 (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  have hU_leN : (pan_U N ε τ j : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
    unfold pan_U pan_L
    have hnn : 0 ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
      mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg (by linarith) _)
    have h1 := pan_ceil_sub_one_le hnn
    have h2 : pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) =
        (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := by
      rw [pow_succ]; ring
    have hRhiN : pan_Rhi N ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      unfold pan_Rhi
      rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
      have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      exact mul_le_of_le_one_left (Real.sqrt_nonneg (N : ℝ)) hs1
    have hδle : pan_delta N ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by
      unfold pan_delta
      have hpos : 0 ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_nonneg hℓpos.le _
      linarith
    calc ((⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ - 1 : ℕ) : ℝ)
        ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) := h1
      _ = (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := h2
      _ ≤ pan_Rhi N ε * (1 + pan_delta N) :=
          mul_le_mul_of_nonneg_right hpow_le (by linarith)
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) :=
          mul_le_mul hRhiN (by linarith) (by linarith) (Real.rpow_nonneg hNpos.le _)
  exact ⟨hM_ge, hU_ge, le_trans hbounds.2.2 hL1_ge, hU_leL, hU_leN⟩

theorem box_cover {N r : ℕ} {ε τ : ℝ}
    (hN1 : 1 ≤ N) (hrP : r.Prime) (hδpos : 0 < pan_delta N)
    (hrτ : pan_Rlo N τ ≤ (r : ℝ)) (hr_lt_Rhi : (r : ℝ) < pan_Rhi N ε) :
    ∃ j ∈ Finset.range (pan_J N ε τ),
      pan_L N ε τ j + 1 ≤ r ∧ r ≤ pan_U N ε τ j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
  have hr_ge_Rlo : pan_Rlo N τ ≤ (r : ℝ) := hrτ
  have hlog1δ : 0 < Real.log (1 + pan_delta N) := Real.log_pos (by linarith)
  let j := ⌊Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊
  have hj_mem : j ∈ Finset.range (pan_J N ε τ) := by
    rw [Finset.mem_range]
    unfold pan_J
    have hdiv_lt : Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) <
        Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) := by
      refine div_lt_div_of_pos_right ?_ hlog1δ
      refine Real.log_lt_log (div_pos (by exact_mod_cast hrP.pos) hRlo_pos) ?_
      exact div_lt_div_of_pos_right hr_lt_Rhi hRlo_pos
    have hj_le : (j : ℝ) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hRlo_pos).mpr hr_ge_Rlo)) hlog1δ.le)
    have hlt_floor : (j : ℝ) < (⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) /
        Real.log (1 + pan_delta N)⌋₊ + 1 : ℕ) := by
      have := Nat.lt_floor_add_one (Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N))
      push_cast at this ⊢
      linarith
    exact_mod_cast hlt_floor
  have hr_ge_L1 : pan_L N ε τ j + 1 ≤ r := by
    rw [pan_L_add_one_eq_ceil hN1 hδpos.le j, Nat.ceil_le]
    have hjle : (j : ℝ) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hRlo_pos).mpr hr_ge_Rlo)) hlog1δ.le)
    have hjmul : (j : ℝ) * Real.log (1 + pan_delta N) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) :=
      (le_div_iff₀ hlog1δ).mp hjle
    have hexp : (1 + pan_delta N) ^ j ≤ (r : ℝ) / pan_Rlo N τ := by
      have h1 : Real.log ((1 + pan_delta N) ^ j) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) := by
        rw [Real.log_pow]; exact hjmul
      exact (Real.log_le_log_iff (pow_pos (by linarith) _)
        (div_pos (by exact_mod_cast hrP.pos) hRlo_pos)).mp h1
    exact (le_div_iff₀' hRlo_pos).mp hexp
  have hr_le_U : r ≤ pan_U N ε τ j := by
    unfold pan_U pan_L
    have hlt : Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) < ((j + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N))
    have hmul : Real.log ((r : ℝ) / pan_Rlo N τ) < ((j + 1 : ℕ) : ℝ) * Real.log (1 + pan_delta N) :=
      (div_lt_iff₀ hlog1δ).mp hlt
    have hexp : (r : ℝ) / pan_Rlo N τ < (1 + pan_delta N) ^ (j + 1) := by
      have h1 : Real.log ((r : ℝ) / pan_Rlo N τ) < Real.log ((1 + pan_delta N) ^ (j + 1)) := by
        rw [Real.log_pow]; exact hmul
      exact (Real.log_lt_log_iff (div_pos (by exact_mod_cast hrP.pos) hRlo_pos)
        (pow_pos (by linarith) _)).mp h1
    have hr_lt : (r : ℝ) < pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
      (div_lt_iff₀' hRlo_pos).mp hexp
    have hceil : r < ⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ := Nat.lt_ceil.mpr hr_lt
    omega
  exact ⟨j, hj_mem, hr_ge_L1, hr_le_U⟩

theorem box_count {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 1 / 8 ≤ τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, (pan_J N ε τ : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2 := by
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [box_geometry hε0 hε1 hτ0 hτ1, hlogt.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 4] with N hgeom hℓ hN4
  rcases hgeom with ⟨_, hRlh, hδpos, hδ1, _⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_num : Real.log (pan_Rhi N ε / pan_Rlo N τ) ≤ Real.log (N : ℝ) := by
    have hRlo_ge1 : (1 : ℝ) ≤ pan_Rlo N τ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hRhi_leN : pan_Rhi N ε ≤ (N : ℝ) := by
      unfold pan_Rhi
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
    exact Real.log_le_log (div_pos (Real.sqrt_pos.mpr (mul_pos hε0 hNpos))
      (Real.rpow_pos_of_pos hNpos τ))
      (le_trans (div_le_self (by unfold pan_Rhi; positivity) hRlo_ge1) hRhi_leN)
  have hlog_den : pan_delta N / 2 ≤ Real.log (1 + pan_delta N) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + pan_delta N))
    rw [Real.log_inv] at h1
    have h2 : pan_delta N / (1 + pan_delta N) ≤ Real.log (1 + pan_delta N) := by
      have heq : 1 - (1 + pan_delta N)⁻¹ = pan_delta N / (1 + pan_delta N) := by
        field_simp [(by linarith : 1 + pan_delta N ≠ 0)]; ring
      linarith
    have h3 : pan_delta N / 2 ≤ pan_delta N / (1 + pan_delta N) :=
      div_le_div_of_nonneg_left hδpos.le (by linarith) (by linarith)
    linarith
  have hden_eq : pan_delta N / 2 = (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4 := by
    unfold pan_delta; ring
  have hdiv : Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) ≤
      4 * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
    have hpos_den : 0 < (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4 := by positivity
    calc Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)
        ≤ Real.log (N : ℝ) / ((Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4) :=
          div_le_div₀ hℓpos.le hlog_num hpos_den (by linarith [hlog_den, hden_eq])
      _ = 4 * ((Real.log (N : ℝ)) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (20 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_neg hℓpos.le]; field_simp
      _ = 4 * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
          rw [← Real.rpow_add hℓpos, show (1 : ℝ) + 20 = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold pan_J
  have hfl : ((⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ : ℕ) : ℝ) ≤
      Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (Real.rpow_pos_of_pos hNpos _)).mpr hRlh))
      (Real.log_pos (by linarith)).le)
  push_cast
  linarith

theorem box_disjoint {N i j p : ℕ} {ε τ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 ≤ pan_delta N)
    (hi : pan_L N ε τ i + 1 ≤ p ∧ p ≤ pan_U N ε τ i)
    (hj : pan_L N ε τ j + 1 ≤ p ∧ p ≤ pan_U N ε τ j) : i = j := by
  have hmono : Monotone (pan_L N ε τ) := by
    intro a b hab
    have hpow : (1 + pan_delta N) ^ a ≤ (1 + pan_delta N) ^ b :=
      pow_le_pow_right₀ (by linarith) hab
    apply Nat.le_of_succ_le_succ
    change pan_L N ε τ a + 1 ≤ pan_L N ε τ b + 1
    rw [pan_L_add_one_eq_ceil hN hδ a, pan_L_add_one_eq_ceil hN hδ b]
    exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have horder : ∀ ⦃a b : ℕ⦄, a < b → p ≤ pan_U N ε τ a →
      pan_L N ε τ b + 1 ≤ p → False := by
    intro a b hab hu hl
    have hm := hmono (show a + 1 ≤ b by omega)
    change p ≤ pan_L N ε τ (a + 1) at hu
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact (horder h hi.2 hj.1).elim
  · exact h
  · exact (horder h hj.2 hi.1).elim

end KcNestedSieve

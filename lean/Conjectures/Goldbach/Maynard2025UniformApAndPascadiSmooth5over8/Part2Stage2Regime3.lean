import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth

/-!
`Part2Stage2Regime3`: Pure real-algebraic closures for the three regimes of `stage2_off2Main_power_bound`:
- `kuz_Y_identities`: Deshouillers–Iwaniec `Y_rem^(1/4) * √Y₂ = √Y₀` and `Y_rem^(1/4) ≤ max 1 (√(Y₀ / Q_min))`
- `stage2_regime1_algebra`: Regime 1 (`M_dy > Q_min`, trivial bound + `(1 + y_val)^4` decay)
- `stage2_regime2_algebra`: Regime 2 (`N_dy < scale`, small-`N` Weil bound)
- `stage2_regime3_algebra`: Regime 3 (`M_dy ≤ Q_min ∧ scale ≤ N_dy`, grouped Kuznetsov bound)
-/

noncomputable section

namespace MaynardPascadi.Part2Stage2Regime3

open Real

theorem kuz_Y_identities {Q_min Y₀ : ℝ} (hQ : 1 ≤ Q_min) (hY : 1 ≤ Y₀) :
    let Y₁ : ℝ := min Q_min Y₀
    let Y₂ : ℝ := min Q_min (Y₀ ^ 2 / Y₁)
    let Y_rem : ℝ := max 1 (Y₀ ^ 2 / (Y₁ * Y₂))
    Y_rem ^ (1 / 4 : ℝ) * Real.sqrt Y₂ = Real.sqrt Y₀ ∧
    Y_rem ^ (1 / 4 : ℝ) ≤ max 1 (Real.sqrt (Y₀ / Q_min)) := by
  intro Y₁ Y₂ Y_rem
  have hQpos : 0 < Q_min := by linarith only [hQ]
  have hYpos : 0 < Y₀ := by linarith only [hY]
  by_cases hYQ : Y₀ ≤ Q_min
  · have hY1 : Y₁ = Y₀ := min_eq_right hYQ
    have hdiv : Y₀ ^ 2 / Y₁ = Y₀ := by rw [hY1, sq, mul_div_cancel_right₀ _ hYpos.ne']
    have hY2 : Y₂ = Y₀ := by dsimp only [Y₂]; rw [hdiv, min_eq_right hYQ]
    have hrem_div : Y₀ ^ 2 / (Y₁ * Y₂) = 1 := by
      rw [hY1, hY2, sq, div_self (mul_pos hYpos hYpos).ne']
    have hYr : Y_rem = 1 := by dsimp only [Y_rem]; rw [hrem_div, max_self]
    rw [hYr, Real.one_rpow, one_mul, hY2]
    exact ⟨rfl, le_max_left 1 _⟩
  · push Not at hYQ
    have hY1 : Y₁ = Q_min := min_eq_left hYQ.le
    have hY0Q_ge : Q_min ≤ Y₀ ^ 2 / Q_min := by
      rw [le_div_iff₀ hQpos]; nlinarith only [hYQ, hQ]
    have hY2 : Y₂ = Q_min := by dsimp only [Y₂]; rw [hY1, min_eq_left hY0Q_ge]
    have hrem_div : Y₀ ^ 2 / (Y₁ * Y₂) = (Y₀ / Q_min) ^ 2 := by rw [hY1, hY2, div_pow, sq, sq]
    have h1_le : 1 ≤ (Y₀ / Q_min) ^ 2 := one_le_pow₀ ((one_le_div hQpos).mpr hYQ.le)
    have hYr : Y_rem = (Y₀ / Q_min) ^ 2 := by dsimp only [Y_rem]; rw [hrem_div, max_eq_right h1_le]
    have hYrem_4 : Y_rem ^ (1 / 4 : ℝ) = Real.sqrt (Y₀ / Q_min) := by
      rw [hYr, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Y₀ / Q_min) 2, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [hYrem_4, hY2]
    refine ⟨?_, le_max_right 1 _⟩
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hQpos.ne']

theorem stage2_regime1_algebra
    {ε κ w δ x U V B U_eff V_eff G_hi S_ref Q_min M_dy U_ref Gcard y_val C_a E_g η ζ ξ C_kuz_eff C_sm_eff C_triv_eff : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hκ : κ = ε / 1000) (hw : w = ε / 1000) (hδ : δ = ε / 20000)
    (hx1 : 1 ≤ x) (hU_pos : 0 < U) (hV_pos : 0 < V) (hB1 : 1 ≤ B)
    (hUeff_hi : U_eff ≤ U) (hUeff_ge1 : 1 ≤ U_eff)
    (hGhi_pos : 0 < G_hi) (hSref_pos : 0 < S_ref) (hMpos : 0 < M_dy) (hUref1 : 1 ≤ U_ref)
    (hUref_le_Veff : U_ref ≤ V_eff) (hVG_ge_third : U_ref / 3 ≤ V_eff / G_hi)
    (hSref_lo_VU : V_eff * U_ref / 3 ≤ S_ref)
    (hQmin_eq : Q_min = S_ref / 4) (hM_big : Q_min < M_dy)
    (hGcard_nn : 0 ≤ Gcard) (hGcard_le : Gcard ≤ 2 * G_hi)
    (hCa1 : 1 ≤ C_a) (hEg_eq : E_g = x ^ (3 * κ + 2 * w)) (hEg_pos : 0 < E_g)
    (hB_le_V : B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w))
    (hy_nn : 0 ≤ y_val) (hM_dec : M_dy / (1 + y_val) ≤ C_a * E_g * U_ref)
    (hCkuz_nn : 0 ≤ C_kuz_eff) (hCsm_nn : 0 ≤ C_sm_eff)
    (hCtriv_eq : C_triv_eff = 2000000 * 162 * 64 * 32 * C_a ^ 5) :
    let K : ℝ := U * V
    let E_unif : ℝ := (1 + |ξ|) ^ 8 * (C_kuz_eff + C_sm_eff + C_triv_eff) *
      (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ)
    2000000 * Gcard * U_ref ^ 2 * M_dy * B ^ 2 * U_eff ≤
      (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
  intro K E_unif
  have hxpos : 0 < x := by linarith only [hx1]
  have hη1 : 1 ≤ (1 + |η|) ^ 8 := one_le_pow₀ (by linarith only [abs_nonneg η])
  have hζ1 : 1 ≤ (1 + |ζ|) ^ 10 := one_le_pow₀ (by linarith only [abs_nonneg ζ])
  have hξ1 : 1 ≤ (1 + |ξ|) ^ 8 := one_le_pow₀ (by linarith only [abs_nonneg ξ])
  have hVeff_pos : 0 < V_eff := by linarith only [hUref1, hUref_le_Veff]
  have hM3 : (S_ref / 4) ^ 3 ≤ M_dy ^ 3 := pow_le_pow_left₀ (by positivity) (hQmin_eq ▸ hM_big.le) 3
  have hMy4 : M_dy ≤ (1 + y_val) ^ 4 * (64 * C_a ^ 4 * E_g ^ 4 * U_ref ^ 4 / S_ref ^ 3) := by
    have h1 : M_dy ^ 4 ≤ (1 + y_val) ^ 4 * (C_a * E_g * U_ref) ^ 4 := by
      have h0 : M_dy ≤ (1 + y_val) * (C_a * E_g * U_ref) := by
        have := (div_le_iff₀ (by linarith only [hy_nn])).mp hM_dec; linarith only [this]
      have h := pow_le_pow_left₀ hMpos.le h0 4
      rwa [mul_pow] at h
    have h2 : M_dy * (S_ref / 4) ^ 3 ≤ M_dy ^ 4 := by
      calc M_dy * (S_ref / 4) ^ 3 ≤ M_dy * M_dy ^ 3 := mul_le_mul_of_nonneg_left hM3 hMpos.le
        _ = M_dy ^ 4 := by ring
    have h3 : M_dy * (S_ref / 4) ^ 3 ≤ (1 + y_val) ^ 4 * (C_a * E_g * U_ref) ^ 4 := h2.trans h1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc M_dy * S_ref ^ 3 = 64 * (M_dy * (S_ref / 4) ^ 3) := by ring
      _ ≤ 64 * ((1 + y_val) ^ 4 * (C_a * E_g * U_ref) ^ 4) := by gcongr
      _ = (1 + y_val) ^ 4 * (64 * C_a ^ 4 * E_g ^ 4 * U_ref ^ 4) := by ring
  have hGU_S : Gcard * U_ref ^ 2 * (U_ref ^ 4 / S_ref ^ 3) ≤ 162 := by
    have h1 : Gcard * U_ref ^ 2 ≤ 18 * S_ref := by
      calc Gcard * U_ref ^ 2 = (Gcard * U_ref) * U_ref := by ring
        _ ≤ (2 * G_hi * (3 * (V_eff / G_hi))) * U_ref := by
            have hU3 : U_ref ≤ 3 * (V_eff / G_hi) := by linarith only [hVG_ge_third]
            gcongr
        _ = 6 * V_eff * U_ref := by field_simp [hGhi_pos.ne']; ring
        _ ≤ 18 * S_ref := by linarith only [hSref_lo_VU]
    have h2 : U_ref ^ 4 / S_ref ^ 2 ≤ 9 := by
      have h3 : U_ref ^ 2 / 3 ≤ S_ref := by
        calc U_ref ^ 2 / 3 ≤ V_eff * U_ref / 3 := by
              gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hUref_le_Veff (by linarith only [hUref1])
          _ ≤ S_ref := hSref_lo_VU
      have h4 : U_ref ^ 4 ≤ 9 * S_ref ^ 2 := by nlinarith only [h3, sq_nonneg U_ref, hSref_pos]
      exact (div_le_iff₀ (sq_pos_of_pos hSref_pos)).mpr h4
    calc Gcard * U_ref ^ 2 * (U_ref ^ 4 / S_ref ^ 3)
        ≤ (18 * S_ref) * (U_ref ^ 4 / S_ref ^ 3) := by gcongr
      _ = 18 * (U_ref ^ 4 / S_ref ^ 2) := by field_simp [hSref_pos.ne']
      _ ≤ 18 * 9 := by gcongr
      _ = 162 := by norm_num
  have hB2U : B ^ 2 * U_eff ≤ 16 * (K ^ 2 / U) * x ^ (-2 * ε + 10 * κ + 4 * w) := by
    have hB2 : B ^ 2 ≤ 16 * V ^ 2 * x ^ (-2 * ε + 10 * κ + 4 * w) := by
      have h := pow_le_pow_left₀ (by linarith only [hB1]) hB_le_V 2
      refine h.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (-ε + 5 * κ + 2 * w)) 2, ← Real.rpow_mul hxpos.le]
      have hexp : (-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ) = -2 * ε + 10 * κ + 4 * w := by push_cast; ring
      rw [hexp]; ring
    calc B ^ 2 * U_eff ≤ (16 * V ^ 2 * x ^ (-2 * ε + 10 * κ + 4 * w)) * U := by gcongr
      _ = 16 * ((U * V) ^ 2 / U) * x ^ (-2 * ε + 10 * κ + 4 * w) := by field_simp [hU_pos.ne']
  have hexp_triv : E_g ^ 4 * x ^ (-2 * ε + 10 * κ + 4 * w) ≤ x ^ (-ε + 20 * κ + 12 * w + 4 * δ) := by
    rw [hEg_eq, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hε1, hκ, hw, hδ])
  have hC_le : 2000000 * 162 * 64 * 16 * C_a ^ 4 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
    have hC45 : C_a ^ 4 ≤ C_a ^ 5 := pow_le_pow_right₀ hCa1 (by decide)
    have h1 : 2000000 * 162 * 64 * 16 * C_a ^ 4 ≤ C_triv_eff := by
      rw [hCtriv_eq]; linarith only [hC45, pow_nonneg (by linarith only [hCa1] : 0 ≤ C_a) 4]
    linarith only [h1, hCkuz_nn, hCsm_nn]
  calc 2000000 * Gcard * U_ref ^ 2 * M_dy * B ^ 2 * U_eff
      = (2000000 * Gcard * U_ref ^ 2 * M_dy) * (B ^ 2 * U_eff) := by ring
    _ ≤ (2000000 * Gcard * U_ref ^ 2 *
          ((1 + y_val) ^ 4 * (64 * C_a ^ 4 * E_g ^ 4 * U_ref ^ 4 / S_ref ^ 3))) *
          (16 * (K ^ 2 / U) * x ^ (-2 * ε + 10 * κ + 4 * w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMy4 (by positivity)) hB2U (by positivity) (by positivity)
    _ = (1 + y_val) ^ 4 * (2000000 * 64 * 16 * C_a ^ 4) *
          (Gcard * U_ref ^ 2 * (U_ref ^ 4 / S_ref ^ 3)) *
          (K ^ 2 / U) * (E_g ^ 4 * x ^ (-2 * ε + 10 * κ + 4 * w)) := by ring
    _ ≤ (1 + y_val) ^ 4 * (2000000 * 64 * 16 * C_a ^ 4) * 162 *
          (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ) := by gcongr
    _ = 1 * 1 * ((1 + y_val) ^ 4 * (1 * (2000000 * 162 * 64 * 16 * C_a ^ 4) *
          (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ))) := by ring
    _ ≤ (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
        have hE_nn : 0 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
          have : 0 ≤ C_triv_eff := by rw [hCtriv_eq]; positivity
          linarith only [hCkuz_nn, hCsm_nn, this]
        dsimp only [E_unif]; gcongr

theorem stage2_regime2_algebra
    {ε κ w δ x U V U_eff V_eff G_hi S_ref M_dy U_ref K_B Gcard y_val C_a E_g a_abs a'_abs C_sm η ζ ξ C_kuz_eff C_sm_eff C_triv_eff : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hκ : κ = ε / 1000) (hw : w = ε / 1000) (hδ : δ = ε / 20000)
    (hx1 : 1 ≤ x) (hU_lo : x ^ ((3 : ℝ) / 8 + κ) ≤ U) (hU_hi : U ≤ x ^ ((3 : ℝ) / 8 + 2 * κ))
    (hV_lo_x : x ^ ((1 : ℝ) / 10) ≤ V) (hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ))
    (hUeff_hi : U_eff ≤ U) (hUeff_ge1 : 1 ≤ U_eff)
    (hGhi_pos : 0 < G_hi) (hSref_pos : 0 < S_ref) (hMpos : 0 < M_dy) (hUref1 : 1 ≤ U_ref)
    (hUref_le_Veff : U_ref ≤ V_eff) (hUref_le_V : U_ref ≤ V)
    (hVG_ge_third : U_ref / 3 ≤ V_eff / G_hi) (hSref_lo_VU : V_eff * U_ref / 3 ≤ S_ref)
    (hSref_le_x : S_ref ≤ C_a * E_g * V ^ 2)
    (hSU_hi : S_ref * U_eff ≤ (U * V) * U_ref)
    (hGcard_nn : 0 ≤ Gcard) (hGcard_le : Gcard ≤ 2 * G_hi)
    (hKB1 : 1 ≤ K_B) (hKB_Uref : K_B * U_ref ≤ 8 * V)
    (hCa1 : 1 ≤ C_a) (hEg_eq : E_g = x ^ (3 * κ + 2 * w)) (hEg1 : 1 ≤ E_g)
    (ha_ge1 : 1 ≤ a_abs) (ha'_nn : 0 ≤ a'_abs) (ha'_le : a'_abs ≤ a_abs)
    (hCsm : 0 < C_sm) (hy_nn : 0 ≤ y_val) (hM_dec : M_dy / (1 + y_val) ≤ C_a * E_g * U_ref)
    (hCkuz_nn : 0 ≤ C_kuz_eff) (hCtriv_nn : 0 ≤ C_triv_eff)
    (hCsm_eq : C_sm_eff = 10000 * C_sm * a_abs ^ 2 * C_a ^ 6) :
    let K : ℝ := U * V
    let E_unif : ℝ := (1 + |ξ|) ^ 8 * (C_kuz_eff + C_sm_eff + C_triv_eff) *
      (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ)
    C_sm * a'_abs * (max 1 S_ref * U_eff) ^ δ * Gcard * U_ref ^ 2 * M_dy * K_B * Real.sqrt (U_eff / S_ref) ≤
      (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
  intro K E_unif
  have hxpos : 0 < x := by linarith only [hx1]
  have hδ_pos : 0 < δ := by linarith only [hε, hδ]
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hU_lo
  have hV_ge1 : 1 ≤ V := (Real.one_le_rpow hx1 (by norm_num)).trans hV_lo_x
  have hV_pos : 0 < V := by linarith only [hV_ge1]
  have hK_pos : 0 < K := mul_pos hU_pos hV_pos
  have hη1 : 1 ≤ (1 + |η|) ^ 8 := one_le_pow₀ (by linarith only [abs_nonneg η])
  have hζ1 : 1 ≤ (1 + |ζ|) ^ 10 := one_le_pow₀ (by linarith only [abs_nonneg ζ])
  have hξ1 : 1 ≤ (1 + |ξ|) ^ 8 := one_le_pow₀ (by linarith only [abs_nonneg ξ])
  have h1y_ge1 : 1 ≤ 1 + y_val := by linarith only [hy_nn]
  have hSU_δ : (max 1 S_ref * U_eff) ^ δ ≤ C_a * E_g * x ^ (2 * δ) := by
    have h1 : max 1 S_ref * U_eff ≤ C_a * E_g * x ^ (2 : ℝ) := by
      have hS1 : max 1 S_ref ≤ C_a * E_g * V ^ 2 :=
        max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCa1 hEg1) (one_le_pow₀ hV_ge1)) hSref_le_x
      have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, hκ])).trans_eq (Real.rpow_one x))
      have hK_le_x : U * V ≤ x := by
        calc U * V ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) * x ^ ((1 : ℝ) / 4 - ε + κ) := mul_le_mul hU_hi hV_hi_x hV_pos.le (by positivity)
          _ = x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
          _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, hκ])
          _ = x := Real.rpow_one x
      calc max 1 S_ref * U_eff ≤ (C_a * E_g * V ^ 2) * U := by gcongr
        _ = C_a * E_g * (V * (U * V)) := by ring
        _ ≤ C_a * E_g * (x * x) := by gcongr
        _ = C_a * E_g * x ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    have hδ1 : δ ≤ 1 := by linarith only [hε1, hδ]
    calc (max 1 S_ref * U_eff) ^ δ ≤ (C_a * E_g * x ^ (2 : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      _ = (C_a * E_g) ^ δ * (x ^ (2 : ℝ)) ^ δ := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (C_a * E_g) ^ (1 : ℝ) * x ^ (2 * δ) := by
          rw [← Real.rpow_mul hxpos.le]
          gcongr
          exact one_le_mul_of_one_le_of_one_le hCa1 hEg1
      _ = C_a * E_g * x ^ (2 * δ) := by rw [Real.rpow_one]
  have hM_y : M_dy ≤ (1 + y_val) ^ 4 * (C_a * E_g * U_ref) := by
    have h1 : M_dy ≤ (1 + y_val) * (C_a * E_g * U_ref) := by
      have := (div_le_iff₀ (by linarith only [hy_nn])).mp hM_dec; linarith only [this]
    have h2 : 1 + y_val ≤ (1 + y_val) ^ 4 := le_self_pow₀ h1y_ge1 (by decide)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hcore : Gcard * U_ref ^ 2 * (C_a * E_g * U_ref) * K_B * Real.sqrt (U_eff / S_ref) ≤
      500 * C_a ^ 2 * E_g ^ 2 * (K ^ 2 / U) * x ^ (-ε) := by
    have hGU2_le : Gcard * U_ref ^ 2 ≤ 18 * S_ref := by
      calc Gcard * U_ref ^ 2 = (Gcard * U_ref) * U_ref := by ring
        _ ≤ (2 * G_hi * (3 * (V_eff / G_hi))) * U_ref := by
            have hU3 : U_ref ≤ 3 * (V_eff / G_hi) := by linarith only [hVG_ge_third]
            gcongr
        _ = 6 * V_eff * U_ref := by field_simp [hGhi_pos.ne']; ring
        _ ≤ 18 * S_ref := by linarith only [hSref_lo_VU]
    have hGrt : Gcard * U_ref ^ 2 * Real.sqrt (U_eff / S_ref) ≤ 18 * Real.sqrt (K * V) := by
      have h1 : Gcard * U_ref ^ 2 * Real.sqrt (U_eff / S_ref) ≤
          18 * S_ref * (Real.sqrt U_eff / Real.sqrt S_ref) := by
        rw [Real.sqrt_div (by positivity)]; gcongr
      have h2 : S_ref * (Real.sqrt U_eff / Real.sqrt S_ref) = Real.sqrt (S_ref * U_eff) := by
        rw [Real.sqrt_mul hSref_pos.le]
        have hs : Real.sqrt S_ref * Real.sqrt S_ref = S_ref := Real.mul_self_sqrt hSref_pos.le
        field_simp [(Real.sqrt_pos.mpr hSref_pos).ne']
        nlinarith only [hs]
      conv_rhs at h1 => rw [mul_assoc, h2]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hSU_hi.trans (by gcongr))) (by norm_num))
    have hKV_rt : V * Real.sqrt (K * V) ≤ (K ^ 2 / U) * x ^ (-ε) := by
      have hratio : V * Real.sqrt (K * V) = (K ^ 2 / U) * (1 / Real.sqrt U) := by
        dsimp only [K]
        rw [show U * V * V = U * V ^ 2 by ring, Real.sqrt_mul hU_pos.le, Real.sqrt_sq hV_pos.le]
        have hu2 : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU_pos.le
        field_simp [hU_pos.ne', (Real.sqrt_pos.mpr hU_pos).ne']
        nlinarith only [hu2]
      rw [hratio]
      have hinvU : 1 / Real.sqrt U ≤ x ^ (-ε) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hU_pos.le]
        calc U ^ (-((1 : ℝ) / 2))
            ≤ (x ^ ((3 : ℝ) / 8 + κ)) ^ (-((1 : ℝ) / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hU_lo (by norm_num)
          _ = x ^ (((3 : ℝ) / 8 + κ) * (-((1 : ℝ) / 2))) := (Real.rpow_mul hxpos.le _ _).symm
          _ ≤ x ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, hκ])
      exact mul_le_mul_of_nonneg_left hinvU (by positivity)
    have hUref_KB : U_ref * K_B ≤ 8 * V := by rw [mul_comm]; exact hKB_Uref
    have hC2 : C_a ≤ C_a ^ 2 := le_self_pow₀ hCa1 (by decide)
    have hE2 : E_g ≤ E_g ^ 2 := le_self_pow₀ hEg1 (by decide)
    have h144 : 144 * C_a * E_g ≤ 500 * C_a ^ 2 * E_g ^ 2 := by
      have hCE := mul_le_mul hC2 hE2 (by linarith only [hEg1]) (by positivity)
      linarith only [hCE, mul_nonneg (sq_nonneg C_a) (sq_nonneg E_g)]
    calc Gcard * U_ref ^ 2 * (C_a * E_g * U_ref) * K_B * Real.sqrt (U_eff / S_ref)
        = C_a * E_g * (U_ref * K_B) * (Gcard * U_ref ^ 2 * Real.sqrt (U_eff / S_ref)) := by ring
      _ ≤ C_a * E_g * (8 * V) * (18 * Real.sqrt (K * V)) := by gcongr
      _ = 144 * C_a * E_g * (V * Real.sqrt (K * V)) := by ring
      _ ≤ 144 * C_a * E_g * ((K ^ 2 / U) * x ^ (-ε)) := by gcongr
      _ ≤ (500 * C_a ^ 2 * E_g ^ 2) * ((K ^ 2 / U) * x ^ (-ε)) := by gcongr
      _ = 500 * C_a ^ 2 * E_g ^ 2 * (K ^ 2 / U) * x ^ (-ε) := by ring
  have hexp_sm : E_g * E_g ^ 2 * x ^ (2 * δ) * x ^ (-ε) ≤ x ^ (-ε + 20 * κ + 12 * w + 4 * δ) := by
    rw [hEg_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos,
      ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hκ, hw, hδ])
  have hC_le : 500 * C_sm * a_abs * C_a ^ 3 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
    have ha2 : a_abs ≤ a_abs ^ 2 := le_self_pow₀ ha_ge1 (by decide)
    have hc6 : C_a ^ 3 ≤ C_a ^ 6 := pow_le_pow_right₀ hCa1 (by decide)
    have hprod : a_abs * C_a ^ 3 ≤ a_abs ^ 2 * C_a ^ 6 := mul_le_mul ha2 hc6 (by positivity) (by positivity)
    have h1 : 500 * C_sm * a_abs * C_a ^ 3 ≤ C_sm_eff := by
      rw [hCsm_eq]
      have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 500 * C_sm by positivity)
      nlinarith only [this, hCsm, mul_nonneg (sq_nonneg a_abs) (pow_nonneg (by linarith only [hCa1] : 0 ≤ C_a) 6)]
    linarith only [h1, hCkuz_nn, hCtriv_nn]
  calc C_sm * a'_abs * (max 1 S_ref * U_eff) ^ δ * Gcard * U_ref ^ 2 * M_dy * K_B * Real.sqrt (U_eff / S_ref)
      ≤ C_sm * a_abs * (C_a * E_g * x ^ (2 * δ)) * Gcard * U_ref ^ 2 * ((1 + y_val) ^ 4 * (C_a * E_g * U_ref)) * K_B * Real.sqrt (U_eff / S_ref) := by
        gcongr
    _ = (1 + y_val) ^ 4 * (C_sm * a_abs * C_a * E_g * x ^ (2 * δ)) *
        (Gcard * U_ref ^ 2 * (C_a * E_g * U_ref) * K_B * Real.sqrt (U_eff / S_ref)) := by ring
    _ ≤ (1 + y_val) ^ 4 * (C_sm * a_abs * C_a * E_g * x ^ (2 * δ)) *
        (500 * C_a ^ 2 * E_g ^ 2 * (K ^ 2 / U) * x ^ (-ε)) := by gcongr
    _ = 1 * 1 * ((1 + y_val) ^ 4 * (1 * (500 * C_sm * a_abs * C_a ^ 3) * (K ^ 2 / U) *
        (E_g * E_g ^ 2 * x ^ (2 * δ) * x ^ (-ε)))) := by ring
    _ ≤ (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
        have hE_nn : 0 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
          have : 0 ≤ C_sm_eff := by rw [hCsm_eq]; positivity
          linarith only [hCkuz_nn, this, hCtriv_nn]
        dsimp only [E_unif]; gcongr

private theorem reg3_termA
    {ε κ w x U V B S_ref Q_min M_dy N_dy U_ref K_B Gcard y_val C_a E_g a_abs a'_abs K Y₀ Y_rem T₁_ref : ℝ}
    (hε : 0 < ε) (hκ : κ = ε / 1000) (hw : w = ε / 1000)
    (hx1 : 1 ≤ x) (hxpos : 0 < x)
    (hU_lo : x ^ ((3 : ℝ) / 8 + κ) ≤ U) (hU_pos : 0 < U)
    (hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ)) (hV_pos : 0 < V)
    (hK_eq : K = U * V) (hK_pos : 0 < K) (hK2U : K ^ 2 / U = U * V ^ 2)
    (hB1 : 1 ≤ B) (hB_le_V : B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w))
    (hrtB : Real.sqrt B ≤ 2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w))
    (hSref_pos : 0 < S_ref) (hQmin_eq : Q_min = S_ref / 4)
    (hMpos : 0 < M_dy) (hNpos : 0 < N_dy)
    (hUref1 : 1 ≤ U_ref) (hUref_le_V : U_ref ≤ V)
    (hKB1 : 1 ≤ K_B) (hKB_Uref : K_B * U_ref ≤ 8 * V)
    (hGcard_nn : 0 ≤ Gcard) (hGcard_Sref : S_ref * Gcard ≤ 2 * C_a * E_g * V ^ 2)
    (hGcard_Uref : Gcard * U_ref ≤ 6 * V)
    (hCa1 : 1 ≤ C_a) (hEg1 : 1 ≤ E_g) (hCE1 : 1 ≤ C_a * E_g)
    (ha_ge1 : 1 ≤ a_abs) (ha'_ge1 : 1 ≤ a'_abs) (haCE_ge1 : 1 ≤ a_abs * C_a * E_g)
    (hy_nn : 0 ≤ y_val) (h1y_rt4 : Real.sqrt (1 + y_val) ≤ (1 + y_val) ^ 4)
    (hM_y1 : M_dy ≤ (1 + y_val) * C_a * E_g * U_ref)
    (hMN_rt : Real.sqrt (M_dy * N_dy) ≤ 6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) * Real.sqrt B * U_ref)
    (hsq_rt : Real.sqrt (a_abs * C_a * E_g) ≤ a_abs * C_a * E_g)
    (h1y_rt : Real.sqrt (1 + y_val) ≤ 1 + y_val)
    (hY0_ge1 : 1 ≤ Y₀) (hYM : Y₀ * (M_dy * N_dy) ≤ K * U_ref * Real.sqrt (M_dy * N_dy))
    (hY_le : Y_rem ^ (1 / 4 : ℝ) ≤ max 1 (Real.sqrt (Y₀ / Q_min)))
    (hT1_eq : T₁_ref = U_ref ^ 2 * B ^ 2 * min 1 (N_dy / (a'_abs * B * U_ref))) :
    Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) ≤
      300 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
        (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
  have hT1_nn : 0 ≤ T₁_ref := by rw [hT1_eq]; exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  by_cases hYr : Real.sqrt (Y₀ / Q_min) ≤ 1
  · have hYr1 : Y_rem ^ (1 / 4 : ℝ) ≤ 1 := hY_le.trans (max_le le_rfl hYr)
    have hT1_le : T₁_ref ≤ U_ref ^ 2 * B ^ 2 := by rw [hT1_eq]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    have hV52B : Real.sqrt V * V ^ 2 * B ≤ 4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
      have hV32_U : Real.sqrt V * V / U ≤ 1 := by
        rw [div_le_one hU_pos, Real.sqrt_eq_rpow, ← Real.rpow_add_one hV_pos.ne']
        calc V ^ ((1 : ℝ) / 2 + 1)
            ≤ (x ^ ((1 : ℝ) / 4 - ε + κ)) ^ ((3 : ℝ) / 2) := by
              rw [show (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 by norm_num]
              exact Real.rpow_le_rpow hV_pos.le hV_hi_x (by norm_num)
          _ = x ^ (((1 : ℝ) / 4 - ε + κ) * ((3 : ℝ) / 2)) := (Real.rpow_mul hxpos.le _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 8 + κ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hκ])
          _ ≤ U := hU_lo
      rw [hK2U]
      calc Real.sqrt V * V ^ 2 * B
          ≤ Real.sqrt V * V ^ 2 * (4 * V * x ^ (-ε + 5 * κ + 2 * w)) := by gcongr
        _ = 4 * ((Real.sqrt V * V / U) * (U * V ^ 2)) * x ^ (-ε + 5 * κ + 2 * w) := by
            field_simp [hU_pos.ne']
        _ ≤ 4 * (1 * (U * V ^ 2)) * x ^ (-ε + 5 * κ + 2 * w) := by gcongr
        _ = 4 * (U * V ^ 2) * x ^ (-ε + 5 * κ + 2 * w) := by ring
    have hsq_A1 : S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)) ≤
        (16 * C_a * E_g * Real.sqrt (1 + y_val) * (Real.sqrt V * V ^ 2 * B)) ^ 2 := by
      have hrhs : (16 * C_a * E_g * Real.sqrt (1 + y_val) * (Real.sqrt V * V ^ 2 * B)) ^ 2 =
          256 * C_a ^ 2 * E_g ^ 2 * (1 + y_val) * V ^ 5 * B ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by linarith only [hy_nn]), Real.sq_sqrt hV_pos.le]; ring
      rw [hrhs]
      calc S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))
          ≤ (S_ref * Gcard) * M_dy * (K_B * U_ref) ^ 2 * B ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hT1_le (show 0 ≤ S_ref * M_dy * Gcard * K_B ^ 2 by positivity)
            linarith only [h1,
              show S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)) = (S_ref * M_dy * Gcard * K_B ^ 2) * T₁_ref by ring,
              show (S_ref * Gcard) * M_dy * (K_B * U_ref) ^ 2 * B ^ 2 = (S_ref * M_dy * Gcard * K_B ^ 2) * (U_ref ^ 2 * B ^ 2) by ring]
        _ ≤ (2 * C_a * E_g * V ^ 2) * ((1 + y_val) * C_a * E_g * V) * (8 * V) ^ 2 * B ^ 2 := by
            have hMyV : M_dy ≤ (1 + y_val) * C_a * E_g * V := hM_y1.trans (by gcongr)
            gcongr
        _ = 128 * C_a ^ 2 * E_g ^ 2 * (1 + y_val) * V ^ 5 * B ^ 2 := by ring
        _ ≤ 256 * C_a ^ 2 * E_g ^ 2 * (1 + y_val) * V ^ 5 * B ^ 2 := by gcongr; norm_num
    have hrt_ge1 : 1 ≤ Real.sqrt (a_abs * C_a * E_g) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt haCE_ge1
    calc Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)))
        ≤ 1 * (16 * C_a * E_g * Real.sqrt (1 + y_val) * (Real.sqrt V * V ^ 2 * B)) :=
          mul_le_mul hYr1 ((Real.sqrt_le_sqrt hsq_A1).trans_eq (Real.sqrt_sq (by positivity)))
            (Real.sqrt_nonneg _) zero_le_one
      _ ≤ 16 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
            (4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) := by
          have h1 : 1 * (16 * C_a * E_g * Real.sqrt (1 + y_val) * (Real.sqrt V * V ^ 2 * B)) =
              16 * 1 * C_a * E_g * Real.sqrt (1 + y_val) * (Real.sqrt V * V ^ 2 * B) := by ring
          rw [h1]; gcongr
      _ ≤ 300 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
            (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
          have hnn : 0 ≤ Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
              (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by positivity
          linarith only [hnn, show 16 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
              (4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) =
              64 * (Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
              (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) by ring]
  · push Not at hYr
    have hYr2 : Y_rem ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (Y₀ / S_ref) := by
      refine (hY_le.trans (max_le hYr.le le_rfl)).trans_eq ?_
      rw [hQmin_eq, show Y₀ / (S_ref / 4) = 4 * (Y₀ / S_ref) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hT1_le : T₁_ref ≤ U_ref * B * N_dy := by
      rw [hT1_eq]
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (N_dy / (a'_abs * B * U_ref)))
        (show (0 : ℝ) ≤ U_ref ^ 2 * B ^ 2 by positivity)
      refine h1.trans ?_
      have heq : U_ref ^ 2 * B ^ 2 * (N_dy / (a'_abs * B * U_ref)) = (U_ref * B * N_dy) / a'_abs := by
        field_simp [(by linarith only [hUref1] : (0 : ℝ) < U_ref).ne', (by linarith only [hB1] : (0 : ℝ) < B).ne',
          (by linarith only [ha'_ge1] : (0 : ℝ) < a'_abs).ne']
      rw [heq]; exact div_le_self (by positivity) ha'_ge1
    have hprod_rt : 2 * Real.sqrt (Y₀ / S_ref) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) ≤
        96 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
          (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3)) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      have hcan : Y₀ / S_ref * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) =
          Y₀ * M_dy * Gcard * K_B ^ 2 * T₁_ref := by field_simp [hSref_pos.ne']
      rw [hcan]
      have hinner : Y₀ * M_dy * Gcard * K_B ^ 2 * T₁_ref ≤
          (48 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3))) ^ 2 := by
        have hrhs : (48 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3))) ^ 2 =
            2304 * (a_abs * C_a * E_g) * (1 + y_val) * K * V ^ 3 * (Real.sqrt B) ^ 3 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by linarith only [hy_nn]), Real.sq_sqrt hK_pos.le, Real.sq_sqrt (by positivity)]; ring
        rw [hrhs]
        have hB_rt3 : Real.sqrt B * B = (Real.sqrt B) ^ 3 := by
          rw [show (Real.sqrt B) ^ 3 = Real.sqrt B * (Real.sqrt B ^ 2) by ring, Real.sq_sqrt (by linarith only [hB1])]
        calc Y₀ * M_dy * Gcard * K_B ^ 2 * T₁_ref
            ≤ Y₀ * M_dy * Gcard * K_B ^ 2 * (U_ref * B * N_dy) := by gcongr
          _ = (Y₀ * (M_dy * N_dy)) * Gcard * K_B ^ 2 * U_ref * B := by ring
          _ ≤ (K * U_ref * Real.sqrt (M_dy * N_dy)) * Gcard * K_B ^ 2 * U_ref * B := by gcongr
          _ ≤ (K * U_ref * (6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
                Real.sqrt B * U_ref)) * Gcard * K_B ^ 2 * U_ref * B := by gcongr
          _ = 6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
                K * (Gcard * U_ref) * (K_B * U_ref) ^ 2 * (Real.sqrt B * B) := by ring
          _ ≤ 6 * (a_abs * C_a * E_g) * (1 + y_val) *
                K * (6 * V) * (8 * V) ^ 2 * (Real.sqrt B) ^ 3 := by rw [hB_rt3]; gcongr
          _ = 2304 * (a_abs * C_a * E_g) * (1 + y_val) * K * V ^ 3 * (Real.sqrt B) ^ 3 := by ring
      have hstep := (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
      linarith only [hstep]
    have hKV_B : Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3) ≤
        3 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
      rw [hK2U]
      have hB_rt3 : (Real.sqrt B) ^ 3 ≤ 8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w) := by
        calc (Real.sqrt B) ^ 3 ≤ (2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w)) ^ 3 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hrtB 3
          _ = 8 * (x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w)) ^ (3 : ℕ) := by ring
          _ = 8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
      have hsq : (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3)) ^ 2 ≤
          (3 * (U * V ^ 2) * x ^ (-ε + 5 * κ + 2 * w)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt (by positivity),
          mul_pow, mul_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hxpos.le]
        rw [hK_eq]
        have hdiv : 8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w) ≤
            9 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by
          calc 8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w)
              ≤ 9 * x ^ ((3 : ℝ) / 8 + κ + (-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) :=
                mul_le_mul (by norm_num)
                  (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hκ, hw]))
                  (by positivity) (by norm_num)
            _ = 9 * (x ^ ((3 : ℝ) / 8 + κ) * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by
                rw [Real.rpow_add hxpos]
            _ ≤ 9 * (U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by gcongr
            _ = 9 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by ring
        calc U * V * (V ^ 3 * (Real.sqrt B) ^ 3)
            ≤ U * V * (V ^ 3 * (8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w))) := by gcongr
          _ = U * V ^ 4 * (8 * x ^ ((3 : ℝ) / 8 - 3 * ε + 9 * κ + 3 * w)) := by ring
          _ ≤ U * V ^ 4 * (9 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by gcongr
          _ = 3 ^ 2 * (U * V ^ 2) ^ 2 * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by ring
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    calc Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)))
        ≤ 2 * Real.sqrt (Y₀ / S_ref) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) :=
          mul_le_mul_of_nonneg_right hYr2 (Real.sqrt_nonneg _)
      _ ≤ 96 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3)) := hprod_rt
      _ ≤ 96 * Real.sqrt (a_abs * C_a * E_g) * (C_a * E_g) * (1 + y_val) ^ 4 *
            (3 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) := by
          have h1 : 96 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
              (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3)) =
              96 * Real.sqrt (a_abs * C_a * E_g) * 1 * Real.sqrt (1 + y_val) *
              (Real.sqrt K * Real.sqrt (V ^ 3 * (Real.sqrt B) ^ 3)) := by ring
          rw [h1]; gcongr
      _ ≤ 300 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
            (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
          have hnn : 0 ≤ Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
              (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by positivity
          linarith only [hnn, show 96 * Real.sqrt (a_abs * C_a * E_g) * (C_a * E_g) * (1 + y_val) ^ 4 *
              (3 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) =
              288 * (Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
              (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) by ring]

private theorem reg3_termB
    {ε κ w x U V B S_ref M_dy N_dy U_ref K_B Gcard y_val C_a E_g a_abs K Y₀ Y₂ Y_rem T₂_ref : ℝ}
    (hε : 0 < ε) (hκ : κ = ε / 1000) (hw : w = ε / 1000)
    (hx1 : 1 ≤ x) (hxpos : 0 < x)
    (hU_lo : x ^ ((3 : ℝ) / 8 + κ) ≤ U) (hU_pos : 0 < U)
    (hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ)) (hV_pos : 0 < V)
    (hK_eq : K = U * V) (hK_pos : 0 < K) (hK2U : K ^ 2 / U = U * V ^ 2)
    (hB1 : 1 ≤ B) (hB_le_4V : B ≤ 4 * V)
    (hrtB : Real.sqrt B ≤ 2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w))
    (hSref_pos : 0 < S_ref) (hMpos : 0 < M_dy) (hNpos : 0 < N_dy)
    (hUref1 : 1 ≤ U_ref) (hUref_le_V : U_ref ≤ V)
    (hKB1 : 1 ≤ K_B) (hKB_Uref : K_B * U_ref ≤ 8 * V)
    (hGcard_nn : 0 ≤ Gcard) (hGcard_Uref : Gcard * U_ref ≤ 6 * V)
    (hCa1 : 1 ≤ C_a) (hEg1 : 1 ≤ E_g) (hCE1 : 1 ≤ C_a * E_g)
    (ha_ge1 : 1 ≤ a_abs)
    (hy_nn : 0 ≤ y_val) (h1y_rt4 : Real.sqrt (1 + y_val) ≤ (1 + y_val) ^ 4)
    (hMN_rt : Real.sqrt (M_dy * N_dy) ≤ 6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) * Real.sqrt B * U_ref)
    (hsq_rt : Real.sqrt (a_abs * C_a * E_g) ≤ a_abs * C_a * E_g)
    (h1y_rt : Real.sqrt (1 + y_val) ≤ 1 + y_val)
    (hY0_ge1 : 1 ≤ Y₀) (hYM : Y₀ * (M_dy * N_dy) ≤ K * U_ref * Real.sqrt (M_dy * N_dy))
    (hY_eq : Y_rem ^ (1 / 4 : ℝ) * Real.sqrt Y₂ = Real.sqrt Y₀)
    (hT2_eq : T₂_ref = B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref) :
    Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B * T₂_ref))) ≤
      200 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
        (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
  have hS_T2 : S_ref * T₂_ref = (B * max 1 (U_ref / B)) ^ 2 * N_dy * Y₂ := by
    rw [hT2_eq]; field_simp [hSref_pos.ne']
  have hBmax_le : B * max 1 (U_ref / B) ≤ 4 * V := by
    rw [mul_max_of_nonneg _ _ (by linarith only [hB1]), mul_one, mul_div_cancel₀ _ (by linarith only [hB1] : B ≠ 0)]
    exact max_le hB_le_4V (by linarith only [hUref_le_V, hV_pos])
  have hpull_Y2 :
      Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B * T₂_ref))) =
      Real.sqrt (Y₀ * M_dy * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 * N_dy) := by
    have hrew : S_ref * M_dy * (Gcard * (K_B * T₂_ref)) =
        (M_dy * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 * N_dy) * Y₂ := by
      calc S_ref * M_dy * (Gcard * (K_B * T₂_ref))
          = M_dy * Gcard * K_B * (S_ref * T₂_ref) := by ring
        _ = M_dy * Gcard * K_B * ((B * max 1 (U_ref / B)) ^ 2 * N_dy * Y₂) := by rw [hS_T2]
        _ = _ := by ring
    rw [hrew, Real.sqrt_mul (by positivity), ← mul_assoc, mul_comm (Y_rem ^ (1 / 4 : ℝ)), mul_assoc,
      hY_eq, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [hpull_Y2]
  have hinner : Y₀ * M_dy * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 * N_dy ≤
      (100 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
        (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B))) ^ 2 := by
    have hrhs : (100 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
        (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B))) ^ 2 =
        10000 * (a_abs * C_a * E_g) * (1 + y_val) * K * V ^ 4 * Real.sqrt B := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by linarith only [hy_nn]), Real.sq_sqrt hK_pos.le, Real.sq_sqrt (Real.sqrt_nonneg B)]; ring
    rw [hrhs]
    calc Y₀ * M_dy * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 * N_dy
        = (Y₀ * (M_dy * N_dy)) * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 := by ring
      _ ≤ (K * U_ref * Real.sqrt (M_dy * N_dy)) * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 := by gcongr
      _ ≤ (K * U_ref * (6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            Real.sqrt B * U_ref)) * Gcard * K_B * (4 * V) ^ 2 := by gcongr
      _ = 96 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            K * (Gcard * U_ref) * (K_B * U_ref) * V ^ 2 * Real.sqrt B := by ring
      _ ≤ 96 * (a_abs * C_a * E_g) * (1 + y_val) *
            K * (6 * V) * (8 * V) * V ^ 2 * Real.sqrt B := by gcongr
      _ = 4608 * (a_abs * C_a * E_g) * (1 + y_val) * K * V ^ 4 * Real.sqrt B := by ring
      _ ≤ 10000 * (a_abs * C_a * E_g) * (1 + y_val) * K * V ^ 4 * Real.sqrt B := by gcongr; norm_num
  have hKV_B2 : Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B) ≤
      2 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
    rw [hK2U]
    have hsq : (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B)) ^ 2 ≤
        (2 * (U * V ^ 2) * x ^ (-ε + 5 * κ + 2 * w)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt (Real.sqrt_nonneg B),
        mul_pow, mul_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hxpos.le]
      rw [hK_eq]
      have hVB : V * Real.sqrt B ≤ 4 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by
        calc V * Real.sqrt B
            ≤ x ^ ((1 : ℝ) / 4 - ε + κ) * (2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w)) := by gcongr
          _ = 2 * x ^ ((3 : ℝ) / 8 - 2 * ε + 4 * κ + w) := by
              rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ 4 * x ^ ((3 : ℝ) / 8 + κ + (-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) :=
              mul_le_mul (by norm_num)
                (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hκ, hw]))
                (by positivity) (by norm_num)
          _ = 4 * (x ^ ((3 : ℝ) / 8 + κ) * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by
              rw [Real.rpow_add hxpos]
          _ ≤ 4 * (U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by gcongr
          _ = 4 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by ring
      calc U * V * (V ^ 2) ^ 2 * Real.sqrt B
          = U * V ^ 4 * (V * Real.sqrt B) := by ring
        _ ≤ U * V ^ 4 * (4 * U * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ))) := by gcongr
        _ = 2 ^ 2 * (U * V ^ 2) ^ 2 * x ^ ((-ε + 5 * κ + 2 * w) * ((2 : ℕ) : ℝ)) := by ring
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
  calc Real.sqrt (Y₀ * M_dy * Gcard * K_B * (B * max 1 (U_ref / B)) ^ 2 * N_dy)
      ≤ 100 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
          (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B)) :=
        (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
    _ ≤ 100 * Real.sqrt (a_abs * C_a * E_g) * (C_a * E_g) * (1 + y_val) ^ 4 *
          (2 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) := by
        have h1 : 100 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) *
            (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B)) =
            100 * Real.sqrt (a_abs * C_a * E_g) * 1 * Real.sqrt (1 + y_val) *
            (Real.sqrt K * V ^ 2 * Real.sqrt (Real.sqrt B)) := by ring
        rw [h1]; gcongr
    _ = 200 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
          (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by ring

set_option maxHeartbeats 800000 in
theorem stage2_regime3_algebra
    {ε κ w δ x U V B U_eff V_eff S_ref Q_min M_dy N_dy X_geom U_ref K_B Gcard Gcard_filt r_eff_R y_val
      C_a E_g a_abs a'_abs C_kuz η ζ ξ C_kuz_eff C_sm_eff C_triv_eff : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hκ : κ = ε / 1000) (hw : w = ε / 1000) (hδ : δ = ε / 20000)
    (hx16 : 16 ≤ x) (hU_lo : x ^ ((3 : ℝ) / 8 + κ) ≤ U)
    (hV_lo_x : x ^ ((1 : ℝ) / 10) ≤ V) (hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ))
    (hK_le_x : U * V ≤ x) (hB1 : 1 ≤ B) (hB_le_V : B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w)) (hB_le_4V : B ≤ 4 * V)
    (hUeff_lo : U / (C_a * E_g) ≤ U_eff) (hUeff_ge1 : 1 ≤ U_eff)
    (hVeff_lo : V / (C_a ^ 2 * E_g ^ 2) ≤ V_eff)
    (hSref_pos : 0 < S_ref) (hSref_lo_VU : V_eff * U_ref / 3 ≤ S_ref) (hSref_le_x : S_ref ≤ C_a * E_g * V ^ 2)
    (hQmin_eq : Q_min = S_ref / 4) (hQmin_ge1 : 1 ≤ Q_min)
    (hM1 : 1 ≤ M_dy) (hM_le : M_dy ≤ Q_min) (hN1 : 1 ≤ N_dy)
    (hXgeom_eq : X_geom = 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff))
    (hUref1 : 1 ≤ U_ref) (hUref_le_V : U_ref ≤ V)
    (hSU_lo : (U * V) * U_ref / 3 ≤ S_ref * U_eff) (hSU_hi : S_ref * U_eff ≤ (U * V) * U_ref)
    (hKB1 : 1 ≤ K_B) (hKB_Uref : K_B * U_ref ≤ 8 * V)
    (hGcard_nn : 0 ≤ Gcard) (hGfilt_nn : 0 ≤ Gcard_filt) (hGfilt_le : Gcard_filt ≤ Gcard)
    (hGcard_Sref : S_ref * Gcard ≤ 2 * C_a * E_g * V ^ 2) (hGcard_Uref : Gcard * U_ref ≤ 6 * V)
    (hreff_nn : 0 ≤ r_eff_R) (hreff_le : r_eff_R ≤ C_a * E_g)
    (hNdy_le : N_dy ≤ 32 * a_abs * B * U_ref)
    (hCa_eq : C_a = 8 * a_abs) (hEg_eq : E_g = x ^ (3 * κ + 2 * w)) (hEg1 : 1 ≤ E_g)
    (ha_ge1 : 1 ≤ a_abs) (ha'_ge1 : 1 ≤ a'_abs) (ha'_le : a'_abs ≤ a_abs)
    (hX_geom_big : 10000 * Real.pi ^ 2 * a_abs * C_a * E_g ≤ x ^ ((1 : ℝ) / 2))
    (hX_log5 : (1 + Real.log (1000 * a_abs * x ^ (2 : ℝ))) ^ 5 ≤ x ^ κ)
    (hCkuz : 0 < C_kuz) (hy_nn : 0 ≤ y_val) (hM_dec : M_dy / (1 + y_val) ≤ C_a * E_g * U_ref)
    (hCsm_nn : 0 ≤ C_sm_eff) (hCtriv_nn : 0 ≤ C_triv_eff)
    (hCkuz_eq : C_kuz_eff = 100000 * C_kuz * a_abs ^ 3 * C_a ^ 8)
    {K Y₀ Y₁ Y₂ Y_rem T₁_ref T₂_ref E_unif : ℝ}
    (hK_eq : K = U * V)
    (hY0_eq : Y₀ = max 1 (4 * Real.pi / X_geom))
    (hY1_eq : Y₁ = min Q_min Y₀)
    (hY2_eq : Y₂ = min Q_min (Y₀ ^ 2 / Y₁))
    (hYrem_eq : Y_rem = max 1 (Y₀ ^ 2 / (Y₁ * Y₂)))
    (hT1_eq : T₁_ref = U_ref ^ 2 * B ^ 2 * min 1 (N_dy / (a'_abs * B * U_ref)))
    (hT2_eq : T₂_ref = B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref)
    (hEunif_eq : E_unif = (1 + |ξ|) ^ 8 * (C_kuz_eff + C_sm_eff + C_triv_eff) *
      (K ^ 2 / U) * x ^ (-ε + 20 * κ + 12 * w + 4 * δ)) :
    C_kuz * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
      (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * (Y_rem ^ (1 / 4 : ℝ)) *
      ((max 1 S_ref) * B * a'_abs) ^ δ * a'_abs *
      (Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
        (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) +
       Real.sqrt ((S_ref + M_dy) * M_dy *
        (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref))) ≤
      (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hxpos : 0 < x := by linarith only [hx16]
  have hδ_pos : 0 < δ := by linarith only [hε, hδ]
  have hCa_ge8 : 8 ≤ C_a := by linarith only [hCa_eq, ha_ge1]
  have hCa1 : 1 ≤ C_a := by linarith only [hCa_ge8]
  have hCa_pos : 0 < C_a := by linarith only [hCa1]
  have hEg_pos : 0 < E_g := by linarith only [hEg1]
  have hCE1 : 1 ≤ C_a * E_g := one_le_mul_of_one_le_of_one_le hCa1 hEg1
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hU_lo
  have hV_ge1 : 1 ≤ V := (Real.one_le_rpow hx1 (by norm_num)).trans hV_lo_x
  have hV_pos : 0 < V := by linarith only [hV_ge1]
  have hK_pos : 0 < K := by rw [hK_eq]; exact mul_pos hU_pos hV_pos
  have hMpos : 0 < M_dy := by linarith only [hM1]
  have hNpos : 0 < N_dy := by linarith only [hN1]
  have hXpos : 0 < X_geom := by rw [hXgeom_eq]; positivity
  have h1y_ge1 : 1 ≤ 1 + y_val := by linarith only [hy_nn]
  have hVx : V ≤ x := hV_hi_x.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε1, hκ])).trans_eq (Real.rpow_one x))
  have hX_le1 : X_geom ≤ 1 := by
    have hXsq : X_geom ^ 2 ≤ 1 := by
      rw [hXgeom_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
      have hMN : M_dy * N_dy ≤ S_ref * (32 * a_abs * B * U_ref) :=
        mul_le_mul (hM_le.trans (by linarith only [hQmin_eq, hSref_pos])) hNdy_le hNpos.le (by positivity)
      have hden : S_ref * U_eff * (K * U_ref / 3) ≤ (S_ref * U_eff) ^ 2 := by
        rw [sq, hK_eq]; exact mul_le_mul_of_nonneg_left hSU_lo (by positivity)
      have hU2 : 6144 * Real.pi ^ 2 * a_abs * C_a * E_g ≤ U ^ 2 := by
        have h1 : 6144 * Real.pi ^ 2 * a_abs * C_a * E_g ≤ x ^ ((1 : ℝ) / 2) := by
          have hnn : 0 ≤ Real.pi ^ 2 * a_abs * C_a * E_g := by positivity
          linarith only [hX_geom_big, hnn]
        have h2 : x ^ ((1 : ℝ) / 2) ≤ U ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hU_lo 2
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le] at this
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hκ])).trans this
        exact h1.trans h2
      have h3 : 2048 * Real.pi ^ 2 * a_abs ≤ U ^ 2 / (3 * C_a * E_g) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hU2]
      calc (4 : ℝ) ^ 2 * Real.pi ^ 2 * (M_dy * N_dy)
          ≤ 16 * Real.pi ^ 2 * (S_ref * (32 * a_abs * B * U_ref)) := by
            rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; gcongr
        _ ≤ 16 * Real.pi ^ 2 * (S_ref * (32 * a_abs * (4 * V) * U_ref)) := by gcongr
        _ = (2048 * Real.pi ^ 2 * a_abs) * S_ref * V * U_ref := by ring
        _ ≤ (U ^ 2 / (3 * C_a * E_g)) * S_ref * V * U_ref := by gcongr
        _ = (U / (C_a * E_g)) * (U * V) / 3 * S_ref * U_ref := by field_simp [hCa_pos.ne', hEg_pos.ne']
        _ ≤ U_eff * K / 3 * S_ref * U_ref := by rw [hK_eq]; gcongr
        _ = S_ref * U_eff * (K * U_ref / 3) := by ring
        _ ≤ (S_ref * U_eff) ^ 2 := hden
    nlinarith only [hXsq, sq_nonneg (X_geom - 1)]
  have h1X4 : (1 + X_geom) ^ 4 ≤ 16 := by
    calc (1 + X_geom) ^ 4 ≤ (1 + 1) ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hlogX : 1 + |Real.log X_geom| ≤ x ^ κ := by
    have hlog_nonpos : Real.log X_geom ≤ 0 := Real.log_nonpos hXpos.le hX_le1
    rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
    have hx2ge : (1 : ℝ) ≤ x ^ (2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hinv_le : X_geom⁻¹ ≤ 1000 * a_abs * x ^ (2 : ℝ) := by
      rw [hXgeom_eq, inv_div]
      have h1 : (1 : ℝ) ≤ 4 * Real.pi * Real.sqrt (M_dy * N_dy) := by
        have hrt : 1 ≤ Real.sqrt (M_dy * N_dy) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hM1 hN1)
        nlinarith only [hrt, Real.pi_gt_three]
      calc S_ref * U_eff / (4 * Real.pi * Real.sqrt (M_dy * N_dy))
          ≤ S_ref * U_eff / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
        _ = S_ref * U_eff := div_one _
        _ ≤ K * U_ref := by rw [hK_eq]; exact hSU_hi
        _ ≤ x * x := mul_le_mul (by rw [hK_eq]; exact hK_le_x) (hUref_le_V.trans hVx) (by linarith only [hUref1]) hxpos.le
        _ = x ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        _ ≤ 1000 * a_abs * x ^ (2 : ℝ) := le_mul_of_one_le_left (by positivity) (by linarith only [ha_ge1])
    have hge1 : 1 ≤ 1 + Real.log (1000 * a_abs * x ^ (2 : ℝ)) := by
      have h1000 : 1 ≤ 1000 * a_abs * x ^ (2 : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith only [ha_ge1]) hx2ge
      linarith only [Real.log_nonneg h1000]
    calc 1 + Real.log X_geom⁻¹ ≤ 1 + Real.log (1000 * a_abs * x ^ (2 : ℝ)) := by gcongr
      _ ≤ (1 + Real.log (1000 * a_abs * x ^ (2 : ℝ))) ^ 5 := le_self_pow₀ hge1 (by decide)
      _ ≤ x ^ κ := hX_log5
  have hM_δ : ((max 1 S_ref) * B * a'_abs) ^ δ ≤ a_abs * C_a * E_g * x ^ (4 * δ) := by
    have h1 : max 1 S_ref * B * a'_abs ≤ a_abs * C_a * E_g * x ^ (4 : ℝ) := by
      have hS1 : max 1 S_ref ≤ C_a * E_g * V ^ 2 :=
        max_le (one_le_mul_of_one_le_of_one_le hCE1 (one_le_pow₀ hV_ge1)) hSref_le_x
      calc max 1 S_ref * B * a'_abs
          ≤ (C_a * E_g * V ^ 2) * (4 * V) * a_abs := by gcongr
        _ = a_abs * C_a * E_g * (4 * V ^ 3) := by ring
        _ ≤ a_abs * C_a * E_g * x ^ (4 : ℝ) := by
            gcongr
            calc 4 * V ^ 3 ≤ x * x ^ 3 := by gcongr; linarith only [hx16]
              _ = x ^ (4 : ℝ) := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hδ1 : δ ≤ 1 := by linarith only [hε1, hδ]
    calc (max 1 S_ref * B * a'_abs) ^ δ
        ≤ (a_abs * C_a * E_g * x ^ (4 : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      _ = (a_abs * C_a * E_g) ^ δ * (x ^ (4 : ℝ)) ^ δ := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (a_abs * C_a * E_g) ^ (1 : ℝ) * x ^ (4 * δ) := by
          rw [← Real.rpow_mul hxpos.le]; gcongr
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha_ge1 hCa1) hEg1
      _ = a_abs * C_a * E_g * x ^ (4 * δ) := by rw [Real.rpow_one]
  have hY0_ge1 : 1 ≤ Y₀ := by rw [hY0_eq]; exact le_max_left 1 _
  have hYrem_nn : 0 ≤ Y_rem := by rw [hYrem_eq]; exact le_trans zero_le_one (le_max_left 1 _)
  have hYid := kuz_Y_identities hQmin_ge1 hY0_ge1
  dsimp only at hYid
  rw [← hY1_eq, ← hY2_eq, ← hYrem_eq] at hYid
  obtain ⟨hY_eq, hY_le⟩ := hYid
  have hY0_le : Y₀ ≤ K * U_ref / Real.sqrt (M_dy * N_dy) := by
    have h4X : 4 * Real.pi / X_geom = S_ref * U_eff / Real.sqrt (M_dy * N_dy) := by
      rw [hXgeom_eq]
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < M_dy * N_dy)).ne',
        (by positivity : 0 < S_ref * U_eff).ne']
    have hge1 : 1 ≤ 4 * Real.pi / X_geom := (one_le_div hXpos).mpr (by linarith only [hX_le1, Real.pi_gt_three])
    rw [hY0_eq, max_eq_right hge1, h4X, hK_eq]
    exact div_le_div_of_nonneg_right hSU_hi (Real.sqrt_nonneg _)
  have hM_S : M_dy ≤ S_ref := hM_le.trans (by linarith only [hQmin_eq, hSref_pos])
  have hL0_le : S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁ ≤ 3 * C_a ^ 2 * E_g ^ 2 * S_ref := by
    have hY1_S : Y₁ ≤ S_ref := by rw [hY1_eq]; exact (min_le_left _ _).trans (by linarith only [hQmin_eq, hSref_pos])
    have hCEsq : 1 ≤ C_a ^ 2 * E_g ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCa1) (one_le_pow₀ hEg1)
    have hr2 : r_eff_R ≤ C_a ^ 2 * E_g ^ 2 := hreff_le.trans (by nlinarith only [hCE1])
    have hr2' : r_eff_R ^ 2 ≤ C_a ^ 2 * E_g ^ 2 := by
      have := pow_le_pow_left₀ hreff_nn hreff_le 2; rwa [mul_pow] at this
    have h1 : S_ref ≤ C_a ^ 2 * E_g ^ 2 * S_ref := le_mul_of_one_le_left hSref_pos.le hCEsq
    have h2 : r_eff_R * M_dy ≤ C_a ^ 2 * E_g ^ 2 * S_ref := mul_le_mul hr2 hM_S hMpos.le (by positivity)
    have h3 : r_eff_R ^ 2 * Y₁ ≤ C_a ^ 2 * E_g ^ 2 * S_ref :=
      mul_le_mul hr2' hY1_S (by rw [hY1_eq]; exact le_min (by linarith only [hQmin_ge1]) (by linarith only [hY0_ge1])) (by positivity)
    linarith only [h1, h2, h3]
  have h1NS_le : 1 + N_dy / S_ref ≤ 400 * a_abs * C_a ^ 2 * E_g ^ 2 := by
    have hN_S : N_dy / S_ref ≤ 384 * a_abs * C_a ^ 2 * E_g ^ 2 := by
      rw [div_le_iff₀ hSref_pos]
      have hV_Veff : V ≤ C_a ^ 2 * E_g ^ 2 * V_eff := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < C_a ^ 2 * E_g ^ 2)).mp hVeff_lo
        linarith only [this]
      calc N_dy ≤ 32 * a_abs * B * U_ref := hNdy_le
        _ ≤ 32 * a_abs * (4 * V) * U_ref := by gcongr
        _ ≤ 32 * a_abs * (4 * (C_a ^ 2 * E_g ^ 2 * V_eff)) * U_ref := by gcongr
        _ = 128 * a_abs * C_a ^ 2 * E_g ^ 2 * (V_eff * U_ref) := by ring
        _ ≤ 128 * a_abs * C_a ^ 2 * E_g ^ 2 * (3 * S_ref) := mul_le_mul_of_nonneg_left (by linarith only [hSref_lo_VU]) (by positivity)
        _ = 384 * a_abs * C_a ^ 2 * E_g ^ 2 * S_ref := by ring
    have h1_le : (1 : ℝ) ≤ a_abs * C_a ^ 2 * E_g ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha_ge1 (one_le_pow₀ hCa1)) (one_le_pow₀ hEg1)
    linarith only [hN_S, h1_le]
  have hM_y1 : M_dy ≤ (1 + y_val) * C_a * E_g * U_ref := by
    have := (div_le_iff₀ (by linarith only [hy_nn] : (0 : ℝ) < 1 + y_val)).mp hM_dec
    linarith only [this]
  have hMN_rt : Real.sqrt (M_dy * N_dy) ≤
      6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) * Real.sqrt B * U_ref := by
    have h1 : M_dy * N_dy ≤ (6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) * Real.sqrt B * U_ref) ^ 2 := by
      have hsq : (6 * Real.sqrt (a_abs * C_a * E_g) * Real.sqrt (1 + y_val) * Real.sqrt B * U_ref) ^ 2 =
          36 * (a_abs * C_a * E_g) * (1 + y_val) * B * U_ref ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by linarith only [hy_nn]), Real.sq_sqrt (by linarith only [hB1])]; ring
      rw [hsq]
      calc M_dy * N_dy ≤ ((1 + y_val) * C_a * E_g * U_ref) * (32 * a_abs * B * U_ref) :=
            mul_le_mul hM_y1 hNdy_le hNpos.le (by positivity)
        _ = 32 * (a_abs * C_a * E_g) * (1 + y_val) * B * U_ref ^ 2 := by ring
        _ ≤ 36 * (a_abs * C_a * E_g) * (1 + y_val) * B * U_ref ^ 2 := by gcongr; norm_num
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have h1y_rt : Real.sqrt (1 + y_val) ≤ 1 + y_val := by
    have := Real.sqrt_le_sqrt (le_self_pow₀ h1y_ge1 (by decide : 2 ≠ 0))
    rwa [Real.sqrt_sq (by linarith only [hy_nn])] at this
  have h1y_rt4 : Real.sqrt (1 + y_val) ≤ (1 + y_val) ^ 4 :=
    h1y_rt.trans (le_self_pow₀ h1y_ge1 (by decide))
  have haCE_ge1 : 1 ≤ a_abs * C_a * E_g := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha_ge1 hCa1) hEg1
  have hsq_rt : Real.sqrt (a_abs * C_a * E_g) ≤ a_abs * C_a * E_g := by
    have := Real.sqrt_le_sqrt (le_self_pow₀ haCE_ge1 (by decide : 2 ≠ 0))
    rwa [Real.sqrt_sq (by positivity)] at this
  have hYM : Y₀ * (M_dy * N_dy) ≤ K * U_ref * Real.sqrt (M_dy * N_dy) := by
    have hrt_pos : 0 < Real.sqrt (M_dy * N_dy) := Real.sqrt_pos.mpr (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hY0_le (show 0 ≤ M_dy * N_dy by positivity)
    refine h1.trans_eq ?_
    have hsq : Real.sqrt (M_dy * N_dy) * Real.sqrt (M_dy * N_dy) = M_dy * N_dy := Real.mul_self_sqrt (by positivity)
    calc K * U_ref / Real.sqrt (M_dy * N_dy) * (M_dy * N_dy)
        = K * U_ref / Real.sqrt (M_dy * N_dy) * (Real.sqrt (M_dy * N_dy) * Real.sqrt (M_dy * N_dy)) := by rw [hsq]
      _ = K * U_ref * Real.sqrt (M_dy * N_dy) := by field_simp [hrt_pos.ne']
  have hK2U : K ^ 2 / U = U * V ^ 2 := by rw [hK_eq]; field_simp [hU_pos.ne']
  have hBx : B ≤ 4 * x ^ ((1 : ℝ) / 4 - 2 * ε + 6 * κ + 2 * w) := by
    calc B ≤ 4 * V * x ^ (-ε + 5 * κ + 2 * w) := hB_le_V
      _ ≤ 4 * x ^ ((1 : ℝ) / 4 - ε + κ) * x ^ (-ε + 5 * κ + 2 * w) := by gcongr
      _ = 4 * (x ^ ((1 : ℝ) / 4 - ε + κ) * x ^ (-ε + 5 * κ + 2 * w)) := by ring
      _ = 4 * x ^ ((1 : ℝ) / 4 - 2 * ε + 6 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hrtB : Real.sqrt B ≤ 2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w) := by
    calc Real.sqrt B ≤ Real.sqrt (4 * x ^ ((1 : ℝ) / 4 - 2 * ε + 6 * κ + 2 * w)) := Real.sqrt_le_sqrt hBx
      _ = 2 * Real.sqrt (x ^ ((1 : ℝ) / 4 - 2 * ε + 6 * κ + 2 * w)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 2 * x ^ ((1 : ℝ) / 8 - ε + 3 * κ + w) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 2; ring
  have hTermA := reg3_termA hε hκ hw hx1 hxpos hU_lo hU_pos hV_hi_x hV_pos hK_eq hK_pos hK2U
    hB1 hB_le_V hrtB hSref_pos hQmin_eq hMpos hNpos hUref1 hUref_le_V hKB1 hKB_Uref
    hGcard_nn hGcard_Sref hGcard_Uref hCa1 hEg1 hCE1 ha_ge1 ha'_ge1 haCE_ge1 hy_nn h1y_rt4
    hM_y1 hMN_rt hsq_rt h1y_rt hY0_ge1 hYM hY_le hT1_eq
  have hTermB := reg3_termB hε hκ hw hx1 hxpos hU_lo hU_pos hV_hi_x hV_pos hK_eq hK_pos hK2U
    hB1 hB_le_4V hrtB hSref_pos hMpos hNpos hUref1 hUref_le_V hKB1 hKB_Uref
    hGcard_nn hGcard_Uref hCa1 hEg1 hCE1 ha_ge1 hy_nn h1y_rt4
    hMN_rt hsq_rt h1y_rt hY0_ge1 hYM hY_eq hT2_eq
  have hS01_le :
      Y_rem ^ (1 / 4 : ℝ) *
        (Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
          (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) +
         Real.sqrt ((S_ref + M_dy) * M_dy *
          (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref))) ≤
      10000 * a_abs * C_a ^ 3 * E_g ^ 3 * (1 + y_val) ^ 4 *
        (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by
    have hT1_nn : 0 ≤ T₁_ref := by rw [hT1_eq]; exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
    have hY2_nn : 0 ≤ Y₂ := by rw [hY2_eq]; exact le_min (by linarith only [hQmin_ge1]) (div_nonneg (sq_nonneg _) (by rw [hY1_eq]; exact le_min (by linarith only [hQmin_ge1]) (by linarith only [hY0_ge1])))
    have hT2_nn : 0 ≤ T₂_ref := by rw [hT2_eq]; positivity
    have hS0 :
        Y_rem ^ (1 / 4 : ℝ) *
          Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
            (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) ≤
        (2 * C_a * E_g) *
          (Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) +
           Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B * T₂_ref)))) := by
      have h1 : (S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
          (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref)) ≤
          (2 * C_a * E_g) ^ 2 * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)) +
            S_ref * M_dy * (Gcard * (K_B * T₂_ref))) := by
        have h34 : 3 * C_a ^ 2 * E_g ^ 2 ≤ (2 * C_a * E_g) ^ 2 := by
          have : 0 ≤ C_a ^ 2 * E_g ^ 2 := by positivity
          linarith only [this, show (2 * C_a * E_g) ^ 2 = 4 * (C_a ^ 2 * E_g ^ 2) by ring]
        calc _ ≤ (3 * C_a ^ 2 * E_g ^ 2 * S_ref) * M_dy * (Gcard * (K_B ^ 2 * T₁_ref + K_B * T₂_ref)) := by
              have hnn1 : 0 ≤ K_B ^ 2 * T₁_ref + K_B * T₂_ref := by positivity
              gcongr
          _ ≤ ((2 * C_a * E_g) ^ 2 * S_ref) * M_dy * (Gcard * (K_B ^ 2 * T₁_ref + K_B * T₂_ref)) := by
              have hnn1 : 0 ≤ K_B ^ 2 * T₁_ref + K_B * T₂_ref := by positivity
              gcongr
          _ = (2 * C_a * E_g) ^ 2 * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)) +
                S_ref * M_dy * (Gcard * (K_B * T₂_ref))) := by ring
      have h2 : Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
          (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) ≤
          (2 * C_a * E_g) *
            (Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) +
             Real.sqrt (S_ref * M_dy * (Gcard * (K_B * T₂_ref)))) := by
        refine (Real.sqrt_le_sqrt h1).trans ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
          fun a b ha hb => Real.sqrt_le_iff.mpr ⟨by positivity, by
            have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
            nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
        exact mul_le_mul_of_nonneg_left (hrt_add _ _ (by positivity) (by positivity)) (by positivity)
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    have hS1 :
        Y_rem ^ (1 / 4 : ℝ) *
          Real.sqrt ((S_ref + M_dy) * M_dy *
            (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)) ≤
        (30 * a_abs * C_a * E_g) *
          (Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref)))) := by
      have h1 : (S_ref + M_dy) * M_dy * (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref) ≤
          (30 * a_abs * C_a * E_g) ^ 2 * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) := by
        have ha2 : a_abs ≤ a_abs ^ 2 := le_self_pow₀ ha_ge1 (by decide)
        have h900 : 2 * (400 * a_abs * C_a ^ 2 * E_g ^ 2) ≤ (30 * a_abs * C_a * E_g) ^ 2 := by
          have := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ C_a ^ 2 * E_g ^ 2 by positivity)
          nlinarith only [this, show 0 ≤ a_abs ^ 2 * (C_a ^ 2 * E_g ^ 2) by positivity]
        calc (S_ref + M_dy) * M_dy * (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)
            ≤ (2 * S_ref) * M_dy * (Gcard * (400 * a_abs * C_a ^ 2 * E_g ^ 2) * K_B ^ 2 * T₁_ref) := by
              gcongr; linarith only [hM_S]
          _ = (2 * (400 * a_abs * C_a ^ 2 * E_g ^ 2)) * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) := by ring
          _ ≤ (30 * a_abs * C_a * E_g) ^ 2 * (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) := by gcongr
      have h2 := (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    rw [mul_add]
    refine (add_le_add hS0 hS1).trans ?_
    have hAB : Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B ^ 2 * T₁_ref))) +
        Y_rem ^ (1 / 4 : ℝ) * Real.sqrt (S_ref * M_dy * (Gcard * (K_B * T₂_ref))) ≤
        500 * Real.sqrt (a_abs * C_a * E_g) * C_a * E_g * (1 + y_val) ^ 4 *
          (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by linarith only [hTermA, hTermB]
    have hstep1 := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 2 * C_a * E_g)
    have hstep2 := mul_le_mul_of_nonneg_left hTermA (by positivity : 0 ≤ 30 * a_abs * C_a * E_g)
    refine (add_le_add hstep1 hstep2).trans ?_
    have h10000 : (2 * C_a * E_g * 500 + 30 * a_abs * C_a * E_g * 300) *
        Real.sqrt (a_abs * C_a * E_g) * C_a * E_g ≤ 10000 * a_abs * C_a ^ 3 * E_g ^ 3 := by
      have h1 : 2 * C_a * E_g * 500 + 30 * a_abs * C_a * E_g * 300 ≤ 10000 * a_abs * C_a * E_g := by
        nlinarith only [ha_ge1, show 0 ≤ C_a * E_g by positivity]
      have h2 : Real.sqrt (a_abs * C_a * E_g) ≤ C_a * E_g := by
        have hle : a_abs * C_a * E_g ≤ (C_a * E_g) ^ 2 := by
          have h8 : a_abs ≤ C_a := by linarith only [hCa_eq, ha_ge1]
          have hE2 : E_g ≤ E_g * E_g := by rw [← sq]; exact le_self_pow₀ hEg1 (by decide)
          calc a_abs * C_a * E_g ≤ C_a * C_a * (E_g * E_g) := by gcongr
            _ = (C_a * E_g) ^ 2 := by ring
        exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
      calc (2 * C_a * E_g * 500 + 30 * a_abs * C_a * E_g * 300) *
            Real.sqrt (a_abs * C_a * E_g) * C_a * E_g
          ≤ (10000 * a_abs * C_a * E_g) * (C_a * E_g) * C_a * E_g := by gcongr
        _ = 10000 * a_abs * C_a ^ 3 * E_g ^ 3 := by ring
    have hnn_tail : 0 ≤ (1 + y_val) ^ 4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by positivity
    calc _ = ((2 * C_a * E_g * 500 + 30 * a_abs * C_a * E_g * 300) *
            Real.sqrt (a_abs * C_a * E_g) * C_a * E_g) *
            ((1 + y_val) ^ 4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) := by ring
      _ ≤ (10000 * a_abs * C_a ^ 3 * E_g ^ 3) *
            ((1 + y_val) ^ 4 * (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) :=
          mul_le_mul_of_nonneg_right h10000 hnn_tail
      _ = 10000 * a_abs * C_a ^ 3 * E_g ^ 3 * (1 + y_val) ^ 4 *
            (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w) := by ring
  have hexp_kuz : x ^ κ * E_g * x ^ (4 * δ) * E_g ^ 3 * x ^ (-ε + 5 * κ + 2 * w) ≤
      x ^ (-ε + 20 * κ + 12 * w + 4 * δ) := by
    rw [hEg_eq, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hxpos.le,
      ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε, hκ, hw, hδ])
  have hC_le : 160000 * C_kuz * a_abs ^ 3 * C_a ^ 4 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
    have h4 : (16 : ℝ) ≤ C_a ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ C_a ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hCa_ge8]) 4
      linarith only [this]
    have hCa8 : 16 * C_a ^ 4 ≤ C_a ^ 8 := by
      calc 16 * C_a ^ 4 ≤ C_a ^ 4 * C_a ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = C_a ^ 8 := by ring
    have h1 : 160000 * C_kuz * a_abs ^ 3 * C_a ^ 4 ≤ C_kuz_eff := by
      rw [hCkuz_eq]
      have hnn : 0 ≤ 10000 * C_kuz * a_abs ^ 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hCa8 hnn
      have hnn2 : 0 ≤ 10000 * C_kuz * a_abs ^ 3 * C_a ^ 8 := by positivity
      linarith only [h2, hnn2,
        show 160000 * C_kuz * a_abs ^ 3 * C_a ^ 4 = (10000 * C_kuz * a_abs ^ 3) * (16 * C_a ^ 4) by ring,
        show 100000 * C_kuz * a_abs ^ 3 * C_a ^ 8 = 10 * (10000 * C_kuz * a_abs ^ 3 * C_a ^ 8) by ring]
    linarith only [h1, hCsm_nn, hCtriv_nn]
  have hmove : ∀ A y B C S : ℝ, A * y * B * C * S = A * B * C * (y * S) := fun A y B C S => by ring
  have hrearr : ∀ Ck e8 z10 x8 xk a1 Ca Eg x4d y4 K2U x5 : ℝ,
      Ck * e8 * z10 * x8 * xk * 16 * (a1 * Ca * Eg * x4d) * a1 *
        (10000 * a1 * Ca ^ 3 * Eg ^ 3 * y4 * K2U * x5) =
      e8 * z10 * (y4 * (x8 * (160000 * Ck * a1 ^ 3 * Ca ^ 4) * K2U * (xk * Eg * x4d * Eg ^ 3 * x5))) :=
    fun Ck e8 z10 x8 xk a1 Ca Eg x4d y4 K2U x5 => by ring
  calc C_kuz * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
        (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * (Y_rem ^ (1 / 4 : ℝ)) *
        ((max 1 S_ref) * B * a'_abs) ^ δ * a'_abs *
        (Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
          (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) +
         Real.sqrt ((S_ref + M_dy) * M_dy *
          (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)))
      = C_kuz * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
        (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
        ((max 1 S_ref) * B * a'_abs) ^ δ * a'_abs *
        (Y_rem ^ (1 / 4 : ℝ) *
          (Real.sqrt ((S_ref + r_eff_R * M_dy + r_eff_R ^ 2 * Y₁) * M_dy *
            (Gcard_filt * (K_B ^ 2 * T₁_ref + K_B * T₂_ref))) +
           Real.sqrt ((S_ref + M_dy) * M_dy *
            (Gcard_filt * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)))) := hmove _ _ _ _ _
    _ ≤ C_kuz * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
        (x ^ κ) * 16 * (a_abs * C_a * E_g * x ^ (4 * δ)) * a_abs *
        (10000 * a_abs * C_a ^ 3 * E_g ^ 3 * (1 + y_val) ^ 4 *
          (K ^ 2 / U) * x ^ (-ε + 5 * κ + 2 * w)) := by gcongr
    _ = (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 *
        ((1 + |ξ|) ^ 8 * (160000 * C_kuz * a_abs ^ 3 * C_a ^ 4) *
          (K ^ 2 / U) * (x ^ κ * E_g * x ^ (4 * δ) * E_g ^ 3 * x ^ (-ε + 5 * κ + 2 * w)))) :=
          hrearr C_kuz ((1 + |η|) ^ 8) ((1 + |ζ|) ^ 10) ((1 + |ξ|) ^ 8) (x ^ κ) a_abs C_a E_g (x ^ (4 * δ))
            ((1 + y_val) ^ 4) (K ^ 2 / U) (x ^ (-ε + 5 * κ + 2 * w))
    _ ≤ (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((1 + y_val) ^ 4 * E_unif) := by
        rw [hEunif_eq]
        have hE_nn : 0 ≤ C_kuz_eff + C_sm_eff + C_triv_eff := by
          have : 0 ≤ C_kuz_eff := by rw [hCkuz_eq]; positivity
          linarith only [this, hCsm_nn, hCtriv_nn]
        gcongr

end MaynardPascadi.Part2Stage2Regime3
end

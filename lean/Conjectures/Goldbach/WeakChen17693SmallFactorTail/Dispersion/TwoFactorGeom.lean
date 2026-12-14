import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorBridge

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

/-! ### 1. Elementary Asymptotic & `Real.rpow` Threshold Helpers -/

lemma eventually_log_pow_le_rpow (E : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log (N : ℝ)) ^ E ≤ c * (N : ℝ) ^ δ := by
  let η : ℝ := δ / ((E + 1 : ℕ) : ℝ)
  have hη : 0 < η := div_pos hδ (by positivity)
  let M_const : ℝ := (1 / η) ^ E / c + 1
  have hM_pos : 1 ≤ M_const := by dsimp [M_const]; linarith [show 0 ≤ (1 / η) ^ E / c by positivity]
  let X₀ : ℝ := max 2 (M_const ^ (1 / η))
  refine ⟨Nat.ceil X₀ + 1, fun N hN => ?_⟩
  have hX₀_le : X₀ ≤ (N : ℝ) := by
    have h1 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
    have h2 : (Nat.ceil X₀ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hX₀_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have hexp : η * Real.log (N : ℝ) ≤ (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) η]
      linarith [Real.add_one_le_exp (η * Real.log (N : ℝ))]
    calc Real.log (N : ℝ) = (1 / η) * (η * Real.log (N : ℝ)) := by field_simp [hη.ne']
      _ ≤ (1 / η) * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpowE : (Real.log (N : ℝ)) ^ E ≤ (1 / η) ^ E * (N : ℝ) ^ ((E : ℝ) * η) := by
    calc (Real.log (N : ℝ)) ^ E ≤ ((1 / η) * (N : ℝ) ^ η) ^ E :=
          pow_le_pow_left₀ hlog_nn hlog_le E
      _ = (1 / η) ^ E * ((N : ℝ) ^ η) ^ E := mul_pow _ _ _
      _ = (1 / η) ^ E * (N : ℝ) ^ ((E : ℝ) * η) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ η) E, ← Real.rpow_mul hN_pos.le, mul_comm η]
  have hM_eta : M_const ≤ (N : ℝ) ^ η := by
    have h1 : M_const ^ (1 / η) ≤ (N : ℝ) := (le_max_right _ _).trans hX₀_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hη.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ M_const), one_div_mul_cancel hη.ne', Real.rpow_one] at h2
    exact h2
  have hc_eta : (1 / η) ^ E ≤ c * (N : ℝ) ^ η := by
    have h1 : (1 / η) ^ E / c ≤ (N : ℝ) ^ η := by dsimp [M_const] at hM_eta; linarith
    linarith [(div_le_iff₀ hc).mp h1]
  have hsum_δ : (E : ℝ) * η + η = δ := by
    dsimp [η]
    have hne : ((E + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  calc (Real.log (N : ℝ)) ^ E
      ≤ (1 / η) ^ E * (N : ℝ) ^ ((E : ℝ) * η) := hpowE
    _ ≤ (c * (N : ℝ) ^ η) * (N : ℝ) ^ ((E : ℝ) * η) :=
        mul_le_mul_of_nonneg_right hc_eta (by positivity)
    _ = c * ((N : ℝ) ^ ((E : ℝ) * η) * (N : ℝ) ^ η) := by ring
    _ = c * (N : ℝ) ^ δ := by rw [← Real.rpow_add hN_pos, hsum_δ]

lemma nat_log2_add_one_le_three_log {M : ℕ} {L : ℝ}
    (hM1 : 1 ≤ M) (hML : Real.log (M : ℝ) ≤ L) (hL1 : 1 ≤ L) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * L := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 M)) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (Nat.log 2 M : ℝ) ≤ 2 * L := by nlinarith
  push_cast
  linarith

lemma one_add_le_two_mul_pow {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    (1 + L) ^ k ≤ (2 : ℝ) ^ k * L ^ k := by
  calc (1 + L) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    _ = (2 : ℝ) ^ k * L ^ k := mul_pow 2 L k

lemma two_log_add_one_le {X L : ℝ} (hX : 1 ≤ X) (hXL : Real.log X ≤ 6 * L) (hL : 1 ≤ L) :
    2 * Real.log X + 1 ≤ 13 * L ∧ Real.log X + 1 ≤ 7 * L ∧ 1 + Real.log X ≤ 7 * L ∧
    2 * Real.log X + 6 ≤ 18 * L := by
  have h0 : 0 ≤ Real.log X := Real.log_nonneg hX
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma sq_le_imp_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y)]

/-! ### 2. Sub-Dyadic Rectangle Geometry & Side-Condition Verification -/


private lemma rect_box_part1
    {N K_cut K A B D₀ R₁ R₂ Q₁ Q₂ : ℕ} {u v L : ℝ} {E_K : ℕ}
    (hu_lo : 1087 / 2500 ≤ u) (hv_hi : v ≤ 1 / 2)
    (hσ₁_hi : (A : ℝ) ≤ (N : ℝ) ^ (u - 4 / 1000))
    (hσ₂_hi : (B : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hNR1 : (1 : ℝ) ≤ (N : ℝ))
    (hL10 : (10 : ℝ) ≤ L)
    (h2000_tiny : (2000 : ℝ) ≤ (N : ℝ) ^ (1 / 2500 : ℝ))
    (hNk2 : L ^ (E_K + 3) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ))
    (hKcut_hi : (K_cut : ℝ) ≤ L ^ 3)
    (hKcut1 : 1 ≤ K_cut)
    (h8K_Rmin : 8 * K + 1 ≤ bandRMin N u)
    (hK8 : 8 ≤ K)
    (hM0_rpow : ((D₀ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ (13 / 30 : ℝ))
    (hR1_lo : bandRMin N u - 1 ≤ R₁) (hR : R₁ < R₂) (hR2_hi : R₂ ≤ bandRMax N v)
    (hLR_2 : 2 * (R₂ - R₁) ≤ R₁)
    (hQ1_lo : max R₂ ((N / K_cut) / R₁ + 1) ≤ Q₁) (hQ : Q₁ < Q₂) (hQ2_hi : Q₂ ≤ (N - 1) / R₂)
    (hLQ_2 : 2 * (Q₂ - Q₁) ≤ Q₁) :
    1 ≤ R₁ ∧ R₂ ≤ 2 * R₁ ∧ Q₂ ≤ 2 * Q₁ ∧
    (1 / 2 : ℝ) * (N : ℝ) ^ u ≤ (R₁ : ℝ) ∧
    (N : ℝ) ^ u ≤ (R₂ : ℝ) ∧ (R₂ : ℝ) ≤ (N : ℝ) ^ v ∧
    (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u) ∧
    (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ) ∧
    ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ∧
    (N : ℝ) / (K_cut : ℝ) ≤ (Q₁ : ℝ) * (R₁ : ℝ) ∧
    (N : ℝ) ^ (9 / 20 : ℝ) ≤ (Q₁ : ℝ) ∧
    D₀ * B < Q₁ ∧ D₀ * B < R₁ ^ 2 ∧ N < R₁ ^ 3 ∧ 6 * A < R₁ ∧ B < R₁ := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNR1
  have hNu_ge : (N : ℝ) ^ (1087 / 2500 : ℝ) ≤ (N : ℝ) ^ u :=
    Real.rpow_le_rpow_of_exponent_le hNR1 hu_lo
  have hNu_big : (2000 : ℝ) ≤ (N : ℝ) ^ u :=
    h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith))
  have hR1_pos : 1 ≤ R₁ := by omega
  have hR2_2R1 : R₂ ≤ 2 * R₁ := by omega
  have hQ2_2Q1 : Q₂ ≤ 2 * Q₁ := by omega
  have hR1_Nu_half : (1 / 2 : ℝ) * (N : ℝ) ^ u ≤ (R₁ : ℝ) := by
    have h1 : (N : ℝ) ^ u ≤ (bandRMin N u : ℝ) := Nat.le_ceil _
    have h2 : (bandRMin N u : ℝ) - 1 ≤ (R₁ : ℝ) := by
      have hb1 : 1 ≤ bandRMin N u := by omega
      have : ((bandRMin N u - 1 : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR1_lo
      rw [Nat.cast_sub hb1] at this
      simpa using this
    linarith
  have hR2_Nu : (N : ℝ) ^ u ≤ (R₂ : ℝ) := by
    have h1 : bandRMin N u ≤ R₂ := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ v :=
    (by exact_mod_cast hR2_hi : (R₂ : ℝ) ≤ (bandRMax N v : ℝ)).trans (Nat.floor_le (by positivity))
  have hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ) := by
    have h1 : Q₂ * R₂ ≤ N - 1 := (Nat.mul_le_mul_right R₂ hQ2_hi).trans (Nat.div_mul_le_self _ _)
    have h2 : Q₂ * R₂ ≤ N := h1.trans (Nat.sub_le N 1)
    have h3 : ((Q₂ * R₂ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have hQ2_1u : (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u) := by
    have hR2_pos : (0 : ℝ) < (R₂ : ℝ) := by exact_mod_cast (show 0 < R₂ by omega)
    have h1 : (Q₂ : ℝ) ≤ (N : ℝ) / (R₂ : ℝ) := (le_div_iff₀ hR2_pos).mpr (by linarith)
    have h2 : (N : ℝ) / (R₂ : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ u :=
      div_le_div_of_nonneg_left hNR_pos.le (by positivity) hR2_Nu
    have h3 : (N : ℝ) / (N : ℝ) ^ u = (N : ℝ) ^ (1 - u) := by
      rw [Real.rpow_sub hNR_pos, Real.rpow_one]
    linarith
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h1 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
    have h2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hQ1R1_ge : (N : ℝ) / (K_cut : ℝ) ≤ (Q₁ : ℝ) * (R₁ : ℝ) := by
    have hq_ge : (N / K_cut) / R₁ + 1 ≤ Q₁ := (le_max_right _ _).trans hQ1_lo
    have hmul1 : N / K_cut + 1 ≤ Q₁ * R₁ := by
      have hdiv := Nat.div_add_mod (N / K_cut) R₁
      have hmod := Nat.mod_lt (N / K_cut) (show 0 < R₁ by omega)
      have hm := Nat.mul_le_mul_right R₁ hq_ge
      have hring : (N / K_cut / R₁ + 1) * R₁ = R₁ * (N / K_cut / R₁) + R₁ := by ring
      omega
    have hmul2 : N < K_cut * (Q₁ * R₁) := by
      have hdiv := Nat.div_add_mod N K_cut
      have hmod := Nat.mod_lt N (show 0 < K_cut by omega)
      have hm := Nat.mul_le_mul_left K_cut hmul1
      have hring : K_cut * (N / K_cut + 1) = K_cut * (N / K_cut) + K_cut := by ring
      omega
    have hKc_pos : (0 : ℝ) < (K_cut : ℝ) := by exact_mod_cast hKcut1
    rw [div_le_iff₀ hKc_pos]
    have hcast : (N : ℝ) ≤ ((K_cut * (Q₁ * R₁) : ℕ) : ℝ) := by exact_mod_cast hmul2.le
    push_cast at hcast; linarith
  have hQ1_rpow : (N : ℝ) ^ (9 / 20 : ℝ) ≤ (Q₁ : ℝ) := by
    have h2 : L ^ 3 ≤ L ^ (E_K + 3) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 3 E_K)
    have h3 : (K_cut : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
      (hKcut_hi.trans h2).trans hNk2
    have hR1_hi : (R₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast hR.le : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans
        (hR2_Nv.trans (Real.rpow_le_rpow_of_exponent_le hNR1 hv_hi))
    have hKc_pos : (0 : ℝ) < (K_cut : ℝ) := by exact_mod_cast hKcut1
    have h4 : (N : ℝ) ≤ (K_cut : ℝ) * ((Q₁ : ℝ) * (R₁ : ℝ)) := by
      linarith [(div_le_iff₀ hKc_pos).mp hQ1R1_ge]
    have h5 : (K_cut : ℝ) * ((Q₁ : ℝ) * (R₁ : ℝ)) ≤
        ((1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) * ((Q₁ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul h3 _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hR1_hi (Nat.cast_nonneg _)
    have h6 : (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (11 / 20 : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; norm_num
    have h7 : (N : ℝ) = (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (11 / 20 : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; norm_num
    have hpos11 : 0 < (N : ℝ) ^ (11 / 20 : ℝ) := by positivity
    have h8 : (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (11 / 20 : ℝ) ≤
        ((1 / 100 : ℝ) * (Q₁ : ℝ)) * (N : ℝ) ^ (11 / 20 : ℝ) := by
      calc (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (11 / 20 : ℝ)
          = (N : ℝ) := h7.symm
        _ ≤ ((1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) * ((Q₁ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            h4.trans h5
        _ = (1 / 100 : ℝ) * (Q₁ : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ((1 / 100 : ℝ) * (Q₁ : ℝ)) * (N : ℝ) ^ (11 / 20 : ℝ) := by rw [h6]
    have h9 : (N : ℝ) ^ (9 / 20 : ℝ) ≤ (1 / 100 : ℝ) * (Q₁ : ℝ) :=
      le_of_mul_le_mul_right h8 hpos11
    have hnn9 : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := by positivity
    linarith
  have hM0_lt_Q1 : D₀ * B < Q₁ := by
    have h1 : (N : ℝ) ^ (13 / 30 : ℝ) < (N : ℝ) ^ (9 / 20 : ℝ) := by
      have hdiff : (N : ℝ) ^ (9 / 20 : ℝ) = (N : ℝ) ^ (13 / 30 : ℝ) * (N : ℝ) ^ (1 / 60 : ℝ) := by
        rw [← Real.rpow_add hNR_pos]; norm_num
      have hgt1 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 60 : ℝ) := by
        have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (1 / 2500 : ℝ) ≤ 1 / 60))
        linarith
      have hpos13 : (0 : ℝ) < (N : ℝ) ^ (13 / 30 : ℝ) := by positivity
      nlinarith only [hdiff, hgt1, hpos13]
    exact_mod_cast (hM0_rpow.trans_lt h1).trans_le hQ1_rpow
  have hM0_lt_R1sq : D₀ * B < R₁ ^ 2 := by
    have h1 : (1 / 4 : ℝ) * (N : ℝ) ^ (2174 / 2500 : ℝ) ≤ ((R₁ ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hr : (1 / 2 : ℝ) * (N : ℝ) ^ (1087 / 2500 : ℝ) ≤ (R₁ : ℝ) :=
        (mul_le_mul_of_nonneg_left hNu_ge (by norm_num)).trans hR1_Nu_half
      have hsq := pow_le_pow_left₀ (by positivity) hr 2
      have hexp : ((N : ℝ) ^ (1087 / 2500 : ℝ)) ^ 2 = (N : ℝ) ^ (2174 / 2500 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
      nlinarith only [hsq, hexp]
    have h2 : (N : ℝ) ^ (13 / 30 : ℝ) * 8 ≤ (N : ℝ) ^ (2174 / 2500 : ℝ) := by
      have heq : (2174 / 2500 : ℝ) = 13 / 30 + 3272 / 7500 := by norm_num
      rw [heq, Real.rpow_add hNR_pos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (1 / 2500 : ℝ) ≤ 3272 / 7500))
      linarith
    have hpos13 : (0 : ℝ) < (N : ℝ) ^ (13 / 30 : ℝ) := by positivity
    have h3 : ((D₀ * B : ℕ) : ℝ) < ((R₁ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  have hN_lt_R1cube : N < R₁ ^ 3 := by
    have hr : (1 / 2 : ℝ) * (N : ℝ) ^ (1087 / 2500 : ℝ) ≤ (R₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left hNu_ge (by norm_num)).trans hR1_Nu_half
    have h3 := pow_le_pow_left₀ (by positivity) hr 3
    have hexp : ((N : ℝ) ^ (1087 / 2500 : ℝ)) ^ 3 = (N : ℝ) * (N : ℝ) ^ (761 / 2500 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]
      have hsum : (1087 / 2500 : ℝ) * ((3 : ℕ) : ℝ) = 1 + 761 / 2500 := by norm_num
      rw [hsum, Real.rpow_add hNR_pos, Real.rpow_one]
    have hgt16 : (16 : ℝ) ≤ (N : ℝ) ^ (761 / 2500 : ℝ) := by
      have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (1 / 2500 : ℝ) ≤ 761 / 2500))
      linarith
    have h4 : (N : ℝ) < ((R₁ ^ 3 : ℕ) : ℝ) := by
      push_cast
      nlinarith only [h3, hexp, hgt16, hNR_pos]
    exact_mod_cast h4
  have h6A_lt_R1 : 6 * A < R₁ := by
    have hsplit : (N : ℝ) ^ u = (N : ℝ) ^ (u - 4 / 1000) * (N : ℝ) ^ (4 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; ring_nf
    have h20 : (20 : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := by
      have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (1 / 2500 : ℝ) ≤ 4 / 1000))
      linarith
    have hpos_u : (0 : ℝ) < (N : ℝ) ^ (u - 4 / 1000) := by positivity
    have hlt : ((6 * A : ℕ) : ℝ) < (R₁ : ℝ) := by
      push_cast
      nlinarith only [hσ₁_hi, hsplit, h20, hR1_Nu_half, hpos_u]
    exact_mod_cast hlt
  have hB_lt_R1 : B < R₁ := by
    have hsplit : (N : ℝ) ^ (1087 / 2500 : ℝ) =
        (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (837 / 2500 : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; norm_num
    have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (837 / 2500 : ℝ) := by
      have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (1 / 2500 : ℝ) ≤ 837 / 2500))
      linarith
    have hr : (1 / 2 : ℝ) * (N : ℝ) ^ (1087 / 2500 : ℝ) ≤ (R₁ : ℝ) :=
      (mul_le_mul_of_nonneg_left hNu_ge (by norm_num)).trans hR1_Nu_half
    have hpos10 : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := by positivity
    have hlt : (B : ℝ) < (R₁ : ℝ) := by nlinarith only [hσ₂_hi, hsplit, h10, hr, hpos10]
    exact_mod_cast hlt
  exact ⟨hR1_pos, hR2_2R1, hQ2_2Q1, hR1_Nu_half, hR2_Nu, hR2_Nv, hQ2_1u, hR2Q2_N, hLRLQ_N,
    hQ1R1_ge, hQ1_rpow, hM0_lt_Q1, hM0_lt_R1sq, hN_lt_R1cube, h6A_lt_R1, hB_lt_R1⟩

private lemma rect_box_part2
    {N K_cut K A B R₁ R₂ Q₁ Q₂ : ℕ} {u L : ℝ} {E_K : ℕ}
    (hu_lo : 1087 / 2500 ≤ u)
    (hLN : L = Real.log (N : ℝ))
    (hA_half : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hB_tenth : (B : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hNR1 : (1 : ℝ) ≤ (N : ℝ))
    (hL10 : (10 : ℝ) ≤ L)
    (h2000_tiny : (2000 : ℝ) ≤ (N : ℝ) ^ (1 / 2500 : ℝ))
    (hNk2 : L ^ (E_K + 3) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ))
    (hKcut_hi : (K_cut : ℝ) ≤ L ^ 3)
    (hK_hi : (K : ℝ) ≤ L ^ E_K)
    (hKcut1 : 1 ≤ K_cut) (hK8 : 8 ≤ K)
    (hR1_pos : 1 ≤ R₁) (hR : R₁ < R₂)
    (hQ1_lo : max R₂ ((N / K_cut) / R₁ + 1) ≤ Q₁) (hQ : Q₁ < Q₂)
    (hLQ_lo : Q₁ / (12 * K) ≤ Q₂ - Q₁) (hLQ_2 : 2 * (Q₂ - Q₁) ≤ Q₁)
    (hR2_Nu : (N : ℝ) ^ u ≤ (R₂ : ℝ))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ))
    (hQ1R1_ge : (N : ℝ) / (K_cut : ℝ) ≤ (Q₁ : ℝ) * (R₁ : ℝ))
    (hQ1_rpow : (N : ℝ) ^ (9 / 20 : ℝ) ≤ (Q₁ : ℝ)) :
    (1 / 3 : ℝ) * L ≤ Real.log (R₂ : ℝ) ∧
    (1 / 3 : ℝ) * L ≤ Real.log (Q₂ : ℝ) ∧
    (∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
      |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)| ≤
        ((Q₂ - Q₁ : ℕ) : ℝ) * (24 * (K_cut : ℝ) * (K : ℝ))) ∧
    (∀ D₁ : ℕ, D₁ ≤ A → ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      2 * Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / 20000 : ℝ)) * B ^ 2 < R₁) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNR1
  have hlogR2 : (1 / 3 : ℝ) * L ≤ Real.log (R₂ : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (R₂ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : (1 / 3 : ℝ) ≤ u)).trans hR2_Nu
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_rpow hNR_pos, ← hLN] at h2
    exact h2
  have hlogQ2 : (1 / 3 : ℝ) * L ≤ Real.log (Q₂ : ℝ) := by
    have h1 : (R₂ : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast ((le_max_left _ _).trans hQ1_lo).trans hQ.le
    exact hlogR2.trans (Real.log_le_log (by exact_mod_cast (show 0 < R₂ by omega)) h1)
  have h12K_le_Q1 : 12 * K ≤ Q₁ := by
    have h2 : L ^ E_K ≤ L ^ (E_K + 3) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right E_K 3)
    have h3 : (K : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
      (hK_hi.trans h2).trans hNk2
    have h4 : (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
    have h5 : ((12 * K : ℕ) : ℝ) ≤ (Q₁ : ℝ) := by
      push_cast; linarith [h3, h4, hQ1_rpow, show (0 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) by positivity]
    exact_mod_cast h5
  have hQ1_le_24KLQ : (Q₁ : ℝ) ≤ 24 * (K : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
    have hq_div_pos : 1 ≤ Q₁ / (12 * K) := Nat.div_pos h12K_le_Q1 (by omega)
    have h1 : Q₁ < (12 * K) * (Q₁ / (12 * K)) + 12 * K := by
      have hdiv := Nat.div_add_mod Q₁ (12 * K)
      have hmod := Nat.mod_lt Q₁ (show 0 < 12 * K by omega)
      omega
    have h2 : Q₁ ≤ 24 * K * (Q₂ - Q₁) := by
      have hm := Nat.mul_le_mul_left (12 * K) hLQ_lo
      have hm2 := Nat.mul_le_mul_left (12 * K) (hq_div_pos.trans hLQ_lo)
      have hr : 24 * K * (Q₂ - Q₁) = 12 * K * (Q₂ - Q₁) + 12 * K * (Q₂ - Q₁) := by ring
      omega
    have h3 : (Q₁ : ℝ) ≤ ((24 * K * (Q₂ - Q₁) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have hWosc_bd : ∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
      |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)| ≤
        ((Q₂ - Q₁ : ℕ) : ℝ) * (24 * (K_cut : ℝ) * (K : ℝ)) := by
    intro r₁ hr₁
    have hr1_gt : R₁ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
    have hR1R_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast hR1_pos
    have hQ0_nn : 0 ≤ (Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ) := by
      have : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (show Q₂ - Q₁ ≤ Q₁ by omega)
      linarith
    have hQ0_hi : (Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) / (R₁ : ℝ) := by
      have h1 : (Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by
        have : (Q₁ : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hQ.le
        linarith [show (0 : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) by positivity]
      have h2 : (Q₂ : ℝ) ≤ (N : ℝ) / (R₁ : ℝ) := by
        rw [le_div_iff₀ hR1R_pos]
        have : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR.le
        exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans (by linarith [hR2Q2_N])
      exact h1.trans h2
    have hNr_nn : 0 ≤ (N : ℝ) / (r₁ : ℝ) := by positivity
    have hNr_hi : (N : ℝ) / (r₁ : ℝ) ≤ (N : ℝ) / (R₁ : ℝ) :=
      div_le_div_of_nonneg_left hNR_pos.le hR1R_pos (by exact_mod_cast hr1_gt.le)
    have habs_le : |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)| ≤ (N : ℝ) / (R₁ : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hNR1_le : (N : ℝ) / (R₁ : ℝ) ≤ (K_cut : ℝ) * (Q₁ : ℝ) := by
      rw [div_le_iff₀ hR1R_pos]
      have hm := mul_le_mul_of_nonneg_left hQ1R1_ge (Nat.cast_nonneg K_cut)
      have hKc_ne : (K_cut : ℝ) ≠ 0 := by exact_mod_cast (show K_cut ≠ 0 by omega)
      have hcancel : (K_cut : ℝ) * ((N : ℝ) / (K_cut : ℝ)) = (N : ℝ) := mul_div_cancel₀ _ hKc_ne
      linarith
    calc |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)|
        ≤ (K_cut : ℝ) * (Q₁ : ℝ) := habs_le.trans hNR1_le
      _ ≤ (K_cut : ℝ) * (24 * (K : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ1_le_24KLQ (Nat.cast_nonneg _)
      _ = ((Q₂ - Q₁ : ℕ) : ℝ) * (24 * (K_cut : ℝ) * (K : ℝ)) := by ring
  have hH_lt : ∀ D₁ : ℕ, D₁ ≤ A → ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      2 * Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / 20000 : ℝ)) * B ^ 2 < R₁ := by
    intro D₁ hD1A m_L hmL
    have hLQ_pos : (0 : ℝ) < ((Q₂ - Q₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
    have hR1R_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast hR1_pos
    have hLQR1_lb : (N : ℝ) / (24 * (K_cut : ℝ) * (K : ℝ)) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (R₁ : ℝ) := by
      have hKc_pos : (0 : ℝ) < (K_cut : ℝ) := by exact_mod_cast hKcut1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      rw [div_le_iff₀ (by positivity)]
      have h1 : (N : ℝ) ≤ (K_cut : ℝ) * ((Q₁ : ℝ) * (R₁ : ℝ)) := by
        linarith [(div_le_iff₀ hKc_pos).mp hQ1R1_ge]
      have h2 := mul_le_mul_of_nonneg_right hQ1_le_24KLQ hR1R_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 hKc_pos.le
      linarith
    have hKcK_le : 24 * (K_cut : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
      have h3 : (K_cut : ℝ) * (K : ℝ) ≤ L ^ (E_K + 3) := by
        calc (K_cut : ℝ) * (K : ℝ) ≤ L ^ 3 * L ^ E_K :=
              mul_le_mul hKcut_hi hK_hi (Nat.cast_nonneg _) (by positivity)
          _ = L ^ (E_K + 3) := by rw [← pow_add, add_comm]
      linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) by positivity]
    have hLQR1_rpow : (N : ℝ) ^ (19 / 20 : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (R₁ : ℝ) := by
      have h1 : (N : ℝ) / (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) / (24 * (K_cut : ℝ) * (K : ℝ)) :=
        div_le_div_of_nonneg_left hNR_pos.le
          (by have : (0 : ℝ) < (K_cut : ℝ) := by exact_mod_cast hKcut1
              have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
              positivity)
          hKcK_le
      have h2 : (N : ℝ) / (N : ℝ) ^ (1 / 20 : ℝ) = (N : ℝ) ^ (19 / 20 : ℝ) := by
        have hsub : (19 / 20 : ℝ) = 1 - 1 / 20 := by norm_num
        rw [hsub, Real.rpow_sub hNR_pos, Real.rpow_one]
      linarith
    have hnum_le : 6 * (D₁ : ℝ) * (m_L : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) * (B : ℝ) ^ 2 <
        (N : ℝ) ^ (19 / 20 : ℝ) := by
      have hD1_le : (D₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast hD1A : (D₁ : ℝ) ≤ (A : ℝ)).trans hA_half
      have hmL_le : (m_L : ℝ) ≤ (B : ℝ) ^ 2 := by
        exact_mod_cast (Finset.mem_Icc.mp hmL).2
      have hB4 : (m_L : ℝ) * (B : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 / 10 : ℝ) := by
        calc (m_L : ℝ) * (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 4 := by nlinarith only [hmL_le, sq_nonneg (B : ℝ)]
          _ ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_tenth 4
          _ = (N : ℝ) ^ (4 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
      have hprod : (D₁ : ℝ) * ((m_L : ℝ) * (B : ℝ) ^ 2) * (N : ℝ) ^ (1 / 20000 : ℝ) ≤
          (N : ℝ) ^ (18001 / 20000 : ℝ) := by
        calc (D₁ : ℝ) * ((m_L : ℝ) * (B : ℝ) ^ 2) * (N : ℝ) ^ (1 / 20000 : ℝ)
            ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (4 / 10 : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul hD1_le hB4 (by positivity) (by positivity)
              · positivity
          _ = (N : ℝ) ^ (18001 / 20000 : ℝ) := by
              rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]; norm_num
      have hgap_19 : 6 * (N : ℝ) ^ (18001 / 20000 : ℝ) < (N : ℝ) ^ (19 / 20 : ℝ) := by
        have heq : (19 / 20 : ℝ) = 18001 / 20000 + 999 / 20000 := by norm_num
        rw [heq, Real.rpow_add hNR_pos]
        have h10 : (10 : ℝ) ≤ (N : ℝ) ^ (999 / 20000 : ℝ) := by
          have := h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1
            (by norm_num : (1 / 2500 : ℝ) ≤ 999 / 20000))
          linarith
        have hpos18 : (0 : ℝ) < (N : ℝ) ^ (18001 / 20000 : ℝ) := by positivity
        nlinarith only [h10, hpos18]
      linarith [show 6 * (D₁ : ℝ) * (m_L : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) * (B : ℝ) ^ 2 =
        6 * ((D₁ : ℝ) * ((m_L : ℝ) * (B : ℝ) ^ 2) * (N : ℝ) ^ (1 / 20000 : ℝ)) by ring,
        mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 6)]
    have hfl_le : (Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / 20000 : ℝ)) : ℝ) ≤
        (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * (N : ℝ) ^ (1 / 20000 : ℝ) :=
      Nat.floor_le (by positivity)
    have hlt_R : ((2 * Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / 20000 : ℝ)) * B ^ 2 : ℕ) : ℝ) < (R₁ : ℝ) := by
      push_cast
      have h1 : 2 * (Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
          (N : ℝ) ^ (1 / 20000 : ℝ)) : ℝ) * (B : ℝ) ^ 2 ≤
          (6 * (D₁ : ℝ) * (m_L : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) * (B : ℝ) ^ 2) /
            ((Q₂ - Q₁ : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfl_le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (B : ℝ))
        refine hm.trans (le_of_eq ?_)
        field_simp [hLQ_pos.ne']
        ring
      have h2 : (6 * (D₁ : ℝ) * (m_L : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) * (B : ℝ) ^ 2) /
          ((Q₂ - Q₁ : ℕ) : ℝ) < (R₁ : ℝ) := by
        rw [div_lt_iff₀ hLQ_pos]
        linarith [hnum_le, hLQR1_rpow]
      exact h1.trans_lt h2
    exact_mod_cast hlt_R
  exact ⟨hlogR2, hlogQ2, hWosc_bd, hH_lt⟩

lemma rect_side_conditions
    {u v σ₁ σ₂ : ℝ} {E_K E_F0 : ℕ}
    (hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (_hσ₁_lo : 1 / 10 ≤ σ₁) (hσ₁_hi : σ₁ ≤ u - 4 / 1000)
    (hσ₂_lo : 1 / 50 ≤ σ₂) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hEK_ge : 3 ≤ E_K) (hEF0_ge : 2 ≤ E_F0) :
    ∃ N_geom : ℕ, 64 ≤ N_geom ∧
      ∀ N : ℕ, N_geom ≤ N →
        let L := Real.log (N : ℝ)
        let A := Nat.floor ((N : ℝ) ^ σ₁)
        let B := Nat.floor ((N : ℝ) ^ σ₂)
        let D₀ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))
        let K_cut := Nat.floor (L ^ 3)
        let K := Nat.floor (L ^ E_K)
        let F₀ := Nat.floor (L ^ E_F0)
        8 ≤ K ∧ 1 ≤ K_cut ∧ K_cut ≤ K ∧
        8 * K + 1 ≤ bandRMin N u ∧
        bandRMin N u + bandRMin N u / K ≤ bandRMax N v ∧
        (bandRMax N v) ^ 2 ≤ N ∧
        1 ≤ D₀ ∧ 1 ≤ B ∧ A * B ≤ N ∧
        2 ≤ F₀ ∧ F₀ ≤ D₀ * B ∧ 2 * F₀ ≤ D₀ + 1 ∧
        (1 / 2 : ℝ) * L ^ E_K ≤ (K : ℝ) ∧
        (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ) ∧
        ∀ R₁ R₂ Q₁ Q₂ : ℕ,
          bandRMin N u - 1 ≤ R₁ → R₁ < R₂ → R₂ ≤ bandRMax N v →
          R₁ / (12 * K) ≤ R₂ - R₁ → R₂ - R₁ ≤ 2 * R₁ / K → 2 * (R₂ - R₁) ≤ R₁ →
          max R₂ ((N / K_cut) / R₁ + 1) ≤ Q₁ → Q₁ < Q₂ → Q₂ ≤ (N - 1) / R₂ →
          Q₁ / (12 * K) ≤ Q₂ - Q₁ → Q₂ - Q₁ ≤ 2 * Q₁ / K → 2 * (Q₂ - Q₁) ≤ Q₁ →
          1 ≤ R₁ ∧ R₂ ≤ 2 * R₁ ∧ Q₂ ≤ 2 * Q₁ ∧
          (1 / 2 : ℝ) * (N : ℝ) ^ u ≤ (R₁ : ℝ) ∧
          (N : ℝ) ^ u ≤ (R₂ : ℝ) ∧ (R₂ : ℝ) ≤ (N : ℝ) ^ v ∧
          (Q₂ : ℝ) ≤ (N : ℝ) ^ (1 - u) ∧
          (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ) ∧
          ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ∧
          D₀ * B < Q₁ ∧ D₀ * B < R₁ ^ 2 ∧ N < R₁ ^ 3 ∧ 6 * A < R₁ ∧ B < R₁ ∧
          (1 / 3 : ℝ) * L ≤ Real.log (R₂ : ℝ) ∧
          (1 / 3 : ℝ) * L ≤ Real.log (Q₂ : ℝ) ∧
          (∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
            |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)| ≤
              ((Q₂ - Q₁ : ℕ) : ℝ) * (24 * (K_cut : ℝ) * (K : ℝ))) ∧
          (∀ D₁ : ℕ, D₁ ≤ A → ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
            2 * Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) *
              (N : ℝ) ^ (1 / 20000 : ℝ)) * B ^ 2 < R₁) := by
  obtain ⟨N_k1, hNk1⟩ := eventually_log_pow_le_rpow E_K (c := 1 / 16) (δ := 1087 / 2500)
    (by norm_num) (by norm_num)
  obtain ⟨N_k2, hNk2⟩ := eventually_log_pow_le_rpow (E_K + 3) (c := 1 / 100) (δ := 1 / 20)
    (by norm_num) (by norm_num)
  obtain ⟨N_f1, hNf1⟩ := eventually_log_pow_le_rpow E_F0 (c := 1 / 4) (δ := 1 / 3)
    (by norm_num) (by norm_num)
  let N_gap : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / (v - u))) + 1
  let N_exp : ℕ := Nat.ceil (Real.exp 10) + 1
  obtain ⟨N_pow, hNpow⟩ := eventually_log_pow_le_rpow 0 (c := 1 / 2000) (δ := 1 / 2500)
    (by norm_num) (by norm_num)
  refine ⟨max 64 (max N_k1 (max N_k2 (max N_f1 (max N_gap (max N_exp N_pow))))),
    le_max_left _ _, ?_⟩
  intro N hN L A B D₀ K_cut K F₀
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN
  have hN_r1 : N_k1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_r2 : N_k2 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_rf : N_f1 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_rg : N_gap ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hN_re : N_exp ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hN_rp : N_pow ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL10 : (10 : ℝ) ≤ L := by
    dsimp [L]
    have h1 : Real.exp 10 ≤ (N : ℝ) := by
      have : (Nat.ceil (Real.exp 10) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_re
      linarith [Nat.le_ceil (Real.exp 10)]
    rw [← Real.log_exp 10]
    exact Real.log_le_log (Real.exp_pos 10) h1
  have h2000_tiny : (2000 : ℝ) ≤ (N : ℝ) ^ (1 / 2500 : ℝ) := by
    have hp := hNpow N hN_rp
    simp only [pow_zero] at hp
    linarith
  have hgap2 : (2 : ℝ) ≤ (N : ℝ) ^ (v - u) := by
    have hvu : 0 < v - u := by linarith
    have h1 : (2 : ℝ) ^ (1 / (v - u)) ≤ (N : ℝ) := by
      have : (Nat.ceil ((2 : ℝ) ^ (1 / (v - u))) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_rg
      linarith [Nat.le_ceil ((2 : ℝ) ^ (1 / (v - u)))]
    have h2 := Real.rpow_le_rpow (by positivity) h1 hvu.le
    rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hvu.ne', Real.rpow_one] at h2
    exact h2
  have hLK_ge : (10 : ℝ) ^ E_K ≤ L ^ E_K := pow_le_pow_left₀ (by norm_num) hL10 E_K
  have h10_3 : (1000 : ℝ) ≤ (10 : ℝ) ^ E_K := by
    calc (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
      _ ≤ (10 : ℝ) ^ E_K := pow_le_pow_right₀ (by norm_num) hEK_ge
  have hK8 : 8 ≤ K := Nat.le_floor (by push_cast; linarith)
  have hKcut1 : 1 ≤ K_cut := Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith))
  have hKcut_K : K_cut ≤ K := Nat.floor_mono (pow_le_pow_right₀ (by linarith) hEK_ge)
  have hNu_ge : (N : ℝ) ^ (1087 / 2500 : ℝ) ≤ (N : ℝ) ^ u :=
    Real.rpow_le_rpow_of_exponent_le hNR1 hu_lo
  have hNu_big : (2000 : ℝ) ≤ (N : ℝ) ^ u :=
    h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith))
  have h8K_Rmin : 8 * K + 1 ≤ bandRMin N u := by
    have h1 : (K : ℝ) ≤ L ^ E_K := Nat.floor_le (by positivity)
    have h2 := (hNk1 N hN_r1).trans (mul_le_mul_of_nonneg_left hNu_ge (by norm_num))
    have h3 : (8 * (K : ℝ) + 1) ≤ (N : ℝ) ^ u := by linarith
    have h4 : ((8 * K + 1 : ℕ) : ℝ) ≤ (bandRMin N u : ℝ) := by
      unfold bandRMin
      push_cast
      exact h3.trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hRgap : bandRMin N u + bandRMin N u / K ≤ bandRMax N v := by
    have h1 : (bandRMin N u : ℝ) < (N : ℝ) ^ u + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : ((bandRMin N u / K : ℕ) : ℝ) ≤ (bandRMin N u : ℝ) / (8 : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hd : ((bandRMin N u / K : ℕ) : ℝ) ≤ (bandRMin N u : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        exact_mod_cast Nat.div_mul_le_self _ _
      exact hd.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
        (by exact_mod_cast hK8))
    have h3 : (N : ℝ) ^ u * 2 ≤ (N : ℝ) ^ v := by
      have heq : v = u + (v - u) := by ring
      rw [heq, Real.rpow_add hNR_pos]
      exact mul_le_mul_of_nonneg_left hgap2 (by positivity)
    have h4 : (bandRMin N u : ℝ) + ((bandRMin N u / K : ℕ) : ℝ) + 1 < (N : ℝ) ^ v := by linarith
    have h5 : (N : ℝ) ^ v - 1 < (bandRMax N v : ℝ) := by
      unfold bandRMax
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ v)]
    have h6 : ((bandRMin N u + bandRMin N u / K : ℕ) : ℝ) < (bandRMax N v : ℝ) + 1 := by
      push_cast; linarith
    have h7 : bandRMin N u + bandRMin N u / K < bandRMax N v + 1 := by exact_mod_cast h6
    omega
  have hRmax_sq : (bandRMax N v) ^ 2 ≤ N := by
    have h1 : (bandRMax N v : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hNR1 hv_hi)
    have h2 : ((bandRMax N v : ℝ)) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hNR_pos.le] at h2
    norm_num at h2
    exact_mod_cast h2
  have hD0_ge : 1000 ≤ D₀ := by
    dsimp [D₀]
    refine Nat.le_floor ?_
    push_cast
    have : (2000 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num))
    linarith
  have hB_ge : 1000 ≤ B := by
    dsimp [B]
    refine Nat.le_floor ?_
    push_cast
    have : (2000 : ℝ) ≤ (N : ℝ) ^ σ₂ :=
      h2000_tiny.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith))
    linarith
  have hAB_le_N : A * B ≤ N := by
    have h1 : (A : ℝ) * (B : ℝ) ≤ (N : ℝ) ^ σ₁ * (N : ℝ) ^ σ₂ :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hNR_pos] at h1
    have h2 : (N : ℝ) ^ (σ₁ + σ₂) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans h2
  have hLF0_ge : (100 : ℝ) ≤ L ^ E_F0 := by
    calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      _ ≤ (10 : ℝ) ^ E_F0 := pow_le_pow_right₀ (by norm_num) hEF0_ge
      _ ≤ L ^ E_F0 := pow_le_pow_left₀ (by norm_num) hL10 E_F0
  have hF0_ge2 : 2 ≤ F₀ := Nat.le_floor (by push_cast; linarith)
  have h2F0_D0 : 2 * F₀ ≤ D₀ + 1 := by
    have h1 : (F₀ : ℝ) ≤ L ^ E_F0 := Nat.floor_le (by positivity)
    have h2 := hNf1 N hN_rf
    have h3 : (N : ℝ) ^ (1 / 3 : ℝ) < (D₀ + 1 : ℝ) := by
      dsimp [D₀]; exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    have h4 : ((2 * F₀ : ℕ) : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hF0_D0B : F₀ ≤ D₀ * B := by
    have : D₀ + 1 ≤ D₀ * B := by nlinarith only [hD0_ge, hB_ge]
    omega
  have hK_half : (1 / 2 : ℝ) * L ^ E_K ≤ (K : ℝ) := by
    have hlt : L ^ E_K - 1 < (K : ℝ) := by
      dsimp [K]; linarith [Nat.lt_floor_add_one (L ^ E_K)]
    linarith
  have hF0_half : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ) := by
    have hlt : L ^ E_F0 - 1 < (F₀ : ℝ) := by
      dsimp [F₀]; linarith [Nat.lt_floor_add_one (L ^ E_F0)]
    linarith
  refine ⟨hK8, hKcut1, hKcut_K, h8K_Rmin, hRgap, hRmax_sq,
    by omega, by omega, hAB_le_N, hF0_ge2, hF0_D0B, h2F0_D0, hK_half, hF0_half, ?_⟩
  intro R₁ R₂ Q₁ Q₂ hR1_lo hR hR2_hi _hLR_lo _hLR_hi hLR_2
    hQ1_lo hQ hQ2_hi hLQ_lo _hLQ_hi hLQ_2
  have hM0_rpow : ((D₀ * B : ℕ) : ℝ) ≤ (N : ℝ) ^ (13 / 30 : ℝ) := by
    push_cast
    calc (D₀ : ℝ) * (B : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ σ₂ :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (1 / 3 + σ₂) := (Real.rpow_add hNR_pos _ _).symm
      _ ≤ (N : ℝ) ^ (13 / 30 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hA_hi : (A : ℝ) ≤ (N : ℝ) ^ (u - 4 / 1000) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hNR1 hσ₁_hi)
  have hA_half : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hA_hi.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith))
  have hB_tenth : (B : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hNR1 hσ₂_hi)
  obtain ⟨hR1_pos, hR2_2R1, hQ2_2Q1, hR1_Nu_half, hR2_Nu, hR2_Nv, hQ2_1u, hR2Q2_N, hLRLQ_N,
    hQ1R1_ge, hQ1_rpow, hM0_lt_Q1, hM0_lt_R1sq, hN_lt_R1cube, h6A_lt_R1, hB_lt_R1⟩ :=
    rect_box_part1 (E_K := E_K) hu_lo hv_hi hA_hi hB_tenth hNR1 hL10 h2000_tiny
      (hNk2 N hN_r2) (Nat.floor_le (by positivity)) hKcut1 h8K_Rmin hK8 hM0_rpow
      hR1_lo hR hR2_hi hLR_2 hQ1_lo hQ hQ2_hi hLQ_2
  obtain ⟨hlogR2, hlogQ2, hWosc_bd, hH_lt⟩ :=
    rect_box_part2 (E_K := E_K) hu_lo rfl hA_half hB_tenth hNR1 hL10 h2000_tiny
      (hNk2 N hN_r2) (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      hKcut1 hK8 hR1_pos hR hQ1_lo hQ hLQ_lo hLQ_2 hR2_Nu hR2Q2_N hQ1R1_ge hQ1_rpow
  exact ⟨hR1_pos, hR2_2R1, hQ2_2Q1, hR1_Nu_half, hR2_Nu, hR2_Nv, hQ2_1u, hR2Q2_N, hLRLQ_N,
    hM0_lt_Q1, hM0_lt_R1sq, hN_lt_R1cube, h6A_lt_R1, hB_lt_R1, hlogR2, hlogQ2, hWosc_bd, hH_lt⟩

/-! ### 3. Per-Rectangle Range-1 & Per-Dyadic-Block Range-2 Power/Log Estimates -/

lemma range1_rect_term_simplified
    {N M₀ F₀ R₁ R₂ Q₁ Q₂ : ℕ} {L C_τ M_sw : ℝ} {E_F0 A_sw : ℕ}
    (hN : 64 ≤ N) (hL : 10 ≤ L) (hLN : L = Real.log (N : ℝ))
    (hCτ : 0 < C_τ) (hMsw_pos : 0 < M_sw)
    (hM0_pos : 1 ≤ M₀) (hM0_N : M₀ ≤ N)
    (hM0_rpow : (M₀ : ℝ) ≤ (N : ℝ) ^ (13 / 30 : ℝ))
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hF0_sqrt_lo : L ^ (E_F0 / 2 - 1) ≤ (F₀ : ℝ) ^ (999 / 1000 : ℝ))
    (hR : R₁ < R₂) (_hQ : Q₁ < Q₂)
    (hR2_Nv : (R₂ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hQ2_35 : (Q₂ : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ))
    (hR2Q2_N : (R₂ : ℝ) * (Q₂ : ℝ) ≤ (N : ℝ)) :
    C_τ * (1 + Real.log (M₀ : ℝ)) ^ (2 ^ 1 + 2) *
      ((F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) *
          ((3 : ℝ) ^ A_sw * M_sw * (Q₂ : ℝ) / L ^ A_sw) +
        ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) *
          (8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) /
              (F₀ : ℝ) ^ (999 / 1000 : ℝ) +
            8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
              ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
                ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
                ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
                (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
                ((Q₂ - Q₁ : ℕ) : ℝ)))) ≤
    C_τ * 16 * L ^ 4 *
      (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) * (N : ℝ) / L ^ A_sw +
       24 * L * (N : ℝ) / L ^ (E_F0 / 2 - 1) +
       120 * L * (N : ℝ) ^ (95 / 100 : ℝ)) := by
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogM : Real.log (M₀ : ℝ) ≤ L := by
    rw [hLN]; exact Real.log_le_log (by exact_mod_cast hM0_pos) (by exact_mod_cast hM0_N)
  have h1add4 : (1 + Real.log (M₀ : ℝ)) ^ (2 ^ 1 + 2) ≤ 16 * L ^ 4 := by
    have hp : 2 ^ 1 + 2 = 4 := rfl
    rw [hp]
    calc (1 + Real.log (M₀ : ℝ)) ^ 4 ≤ (2 * L) ^ 4 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hM0_pos : (1 : ℝ) ≤ M₀)])
            (by linarith) 4
      _ = 16 * L ^ 4 := by ring
  have hlog2M : ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) ≤ 3 * L :=
    nat_log2_add_one_le_three_log hM0_pos hlogM (by linarith)
  have hLR_R2 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast Nat.sub_le R₂ R₁
  have hLQ_Q2 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast Nat.sub_le Q₂ Q₁
  have hLRLQ_N : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul hLR_R2 hLQ_Q2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR2Q2_N
  have hLR1 : ((R₂ - R₁ : ℕ) : ℝ) + 1 ≤ 2 * (R₂ : ℝ) := by
    have : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast (show 1 ≤ R₂ by omega)
    linarith
  have hSW_part : (F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) *
      ((3 : ℝ) ^ A_sw * M_sw * (Q₂ : ℝ) / L ^ A_sw) ≤
      2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) * (N : ℝ) / L ^ A_sw := by
    have hF2 : (F₀ : ℝ) ^ 2 ≤ L ^ (2 * E_F0) := by
      calc (F₀ : ℝ) ^ 2 ≤ (L ^ E_F0) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hF0_hi 2
        _ = L ^ (2 * E_F0) := by rw [← pow_mul, mul_comm]
    calc (F₀ : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) + 1) * ((3 : ℝ) ^ A_sw * M_sw * (Q₂ : ℝ) / L ^ A_sw)
        ≤ L ^ (2 * E_F0) * (2 * (R₂ : ℝ)) * ((3 : ℝ) ^ A_sw * M_sw * (Q₂ : ℝ) / L ^ A_sw) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul hF2 hLR1 (by positivity) (by positivity)
          · positivity
      _ = (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) / L ^ A_sw) * ((R₂ : ℝ) * (Q₂ : ℝ)) := by ring
      _ ≤ (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) / L ^ A_sw) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hR2Q2_N (by positivity)
      _ = _ := by ring
  have hBDH_part : 8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ^ (999 / 1000 : ℝ) ≤
      8 * (N : ℝ) / L ^ (E_F0 / 2 - 1) := by
    calc 8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ^ (999 / 1000 : ℝ)
        = (8 * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))) / (F₀ : ℝ) ^ (999 / 1000 : ℝ) := by ring
      _ ≤ (8 * (N : ℝ)) / L ^ (E_F0 / 2 - 1) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hF0_sqrt_lo
      _ = 8 * (N : ℝ) / L ^ (E_F0 / 2 - 1) := by ring
  have hsqrt_N : Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hLRLQ_N
  have hsqrt_Q2 : Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 10 : ℝ) := by
    calc Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) ^ (3 / 5 : ℝ)) :=
          Real.sqrt_le_sqrt (hLQ_Q2.trans hQ2_35)
      _ = (N : ℝ) ^ (3 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; norm_num
  have hsqrt_R2 : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.sqrt_le_sqrt (hLR_R2.trans hR2_Nv)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR_pos.le]; norm_num
  have ht1 : (M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤
      (N : ℝ) ^ (14 / 15 : ℝ) := by
    calc (M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))
        ≤ (N : ℝ) ^ (13 / 30 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hM0_rpow hsqrt_N (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (14 / 15 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
  have ht2 : ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (14 / 15 : ℝ) := by
    calc ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 10 : ℝ) :=
          mul_le_mul (hLR_R2.trans hR2_Nv) hsqrt_Q2 (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
      _ ≤ (N : ℝ) ^ (14 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
  have ht3 : ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (14 / 15 : ℝ) := by
    calc ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ)
        ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul (hLQ_Q2.trans hQ2_35) hsqrt_R2 (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (17 / 20 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
      _ ≤ (N : ℝ) ^ (14 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
  have ht4 : (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (14 / 15 : ℝ) := by
    calc (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)
        ≤ (N : ℝ) ^ (13 / 30 : ℝ) * (N : ℝ) ^ (3 / 10 : ℝ) :=
          mul_le_mul hM0_rpow hsqrt_Q2 (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (11 / 15 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
      _ ≤ (N : ℝ) ^ (14 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
  have ht5 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ (14 / 15 : ℝ) :=
    (hLQ_Q2.trans hQ2_35).trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num))
  have hM0_1000 : (M₀ : ℝ) ^ (1 / 1000 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM0_N) (by norm_num)
  have hpow95 : (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
      ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
        ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
        ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
        (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
        ((Q₂ - Q₁ : ℕ) : ℝ)) ≤ 5 * (N : ℝ) ^ (95 / 100 : ℝ) := by
    calc _ ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (5 * (N : ℝ) ^ (14 / 15 : ℝ)) :=
          mul_le_mul hM0_1000 (by linarith) (by positivity) (by positivity)
      _ = 5 * ((N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (14 / 15 : ℝ)) := by ring
      _ = 5 * (N : ℝ) ^ (2803 / 3000 : ℝ) := by rw [← Real.rpow_add hNR_pos]; norm_num
      _ ≤ 5 * (N : ℝ) ^ (95 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)) (by norm_num)
  have hmid : ((Nat.log 2 M₀ + 1 : ℕ) : ℝ) *
      (8 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ^ (999 / 1000 : ℝ) +
        8 * (M₀ : ℝ) ^ (1 / 1000 : ℝ) *
          ((M₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
            ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
            ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
            (M₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
            ((Q₂ - Q₁ : ℕ) : ℝ))) ≤
      (3 * L) * (8 * (N : ℝ) / L ^ (E_F0 / 2 - 1) + 40 * (N : ℝ) ^ (95 / 100 : ℝ)) :=
    mul_le_mul hlog2M (by linarith) (by positivity) (by positivity)
  calc _ ≤ (C_τ * (16 * L ^ 4)) *
        (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) * (N : ℝ) / L ^ A_sw +
         (3 * L) * (8 * (N : ℝ) / L ^ (E_F0 / 2 - 1) + 40 * (N : ℝ) ^ (95 / 100 : ℝ))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left h1add4 hCτ.le
        · exact add_le_add hSW_part hmid
        · positivity
        · positivity
    _ = _ := by ring

end WeakChen17693

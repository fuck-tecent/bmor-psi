import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorBounds

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

/-! ### 4. Modular Sub-Bounds for Top-Level Two-Factor Band Dispersion -/

private lemma quarter1_prune_le
    {N K_cost e_div E_τ : ℕ} {C_cost L : ℝ} {PruneSum : ℝ}
    (hL20 : 20 ≤ L) (hC_cost : 0 < C_cost)
    (hE_τ : E_τ = K_cost + e_div + 7)
    (hL_c1 : 48 * C_cost * (2 : ℝ) ^ e_div ≤ L)
    (hprune : PruneSum ≤ (12 * (C_cost * L ^ K_cost) * (N : ℝ) / L ^ E_τ) * (1 + L) ^ e_div) :
    PruneSum ≤ (1 / 4 : ℝ) * (N : ℝ) / L ^ 4 := by
  have hL_pos : 0 < L := by linarith
  refine hprune.trans ?_
  have h1 : (1 + L) ^ e_div ≤ (2 : ℝ) ^ e_div * L ^ e_div :=
    one_add_le_two_mul_pow (by linarith) e_div
  have hpow_E : L ^ E_τ = L ^ (K_cost + e_div) * L ^ 3 * L ^ 4 := by
    rw [hE_τ, ← pow_add, ← pow_add]
  calc (12 * (C_cost * L ^ K_cost) * (N : ℝ) / L ^ E_τ) * (1 + L) ^ e_div
      ≤ (12 * (C_cost * L ^ K_cost) * (N : ℝ) / L ^ E_τ) * ((2 : ℝ) ^ e_div * L ^ e_div) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((12 * C_cost * (2 : ℝ) ^ e_div / L ^ 3) * (L ^ (K_cost + e_div) / L ^ (K_cost + e_div))) *
          ((N : ℝ) / L ^ 4) := by
        rw [hpow_E, pow_add L K_cost e_div]; field_simp [hL_pos.ne']
    _ = (12 * C_cost * (2 : ℝ) ^ e_div / L ^ 3) * ((N : ℝ) / L ^ 4) := by
        rw [div_self (pow_ne_zero _ hL_pos.ne'), mul_one]
    _ ≤ (1 / 4 : ℝ) * ((N : ℝ) / L ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have hL_L3 : L ≤ L ^ 3 := by
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        linarith [hL_c1, hL_L3]
    _ = _ := by ring

private lemma w_tr_pointwise_le
    {M_idx : ℕ} {v_wt : Fin M_idx → ℝ} {α_tr β_tr : Fin M_idx → ℕ → ℝ}
    {cost M_box : ℝ}
    (hMbox_nn : 0 ≤ M_box)
    (hv_cost : ∑ i, |v_wt i| ≤ cost)
    (hαβ_bd : ∀ (i : Fin M_idx) (n : ℕ), |α_tr i n| ≤ M_box ∧ |β_tr i n| ≤ M_box)
    (d : ℕ) :
    |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)| ≤
      (cost * M_box ^ 2) * ((d.divisors.card : ℝ) ^ 1) := by
  rw [pow_one]
  calc |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)|
      ≤ ∑ i, |v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v_wt i| * (M_box ^ 2 * (d.divisors.card : ℝ)) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)|
            ≤ ∑ d₁ ∈ d.divisors, |α_tr i d₁ * β_tr i (d / d₁)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d₁ ∈ d.divisors, M_box ^ 2 := by
              apply Finset.sum_le_sum; intro d₁ _
              rw [abs_mul, sq]
              exact mul_le_mul (hαβ_bd i d₁).1 (hαβ_bd i (d / d₁)).2
                (abs_nonneg _) hMbox_nn
          _ = M_box ^ 2 * (d.divisors.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ((∑ i, |v_wt i|) * M_box ^ 2) * (d.divisors.card : ℝ) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (cost * M_box ^ 2) * (d.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hv_cost (sq_nonneg M_box))
          (Nat.cast_nonneg _)

private lemma quarter2_erem_le
    {N K K_cost J E_τ E_K : ℕ} {C_cost L M_box : ℝ}
    {S_mod : Finset ℕ} {E_rem : Finset (ℕ × ℕ)} {w_tr : ℕ → ℝ}
    (hN1 : 1 ≤ N) (hL20 : 20 ≤ L) (hLN : L = Real.log (N : ℝ))
    (hC_cost : 0 < C_cost)
    (hE_K : E_K = 2 * (K_cost + 2 * J * E_τ + 26))
    (hMbox_eq : M_box = L ^ (J * E_τ))
    (hK8 : 8 ≤ K)
    (hK_half : (1 / 2 : ℝ) * L ^ E_K ≤ (K : ℝ))
    (hL_c2 : 4000000 * C_cost ≤ L)
    (hS_sub_N : S_mod ⊆ Finset.Icc 1 N)
    (hw_tr_bd : ∀ d ∈ S_mod,
      |w_tr d| ≤ ((C_cost * L ^ K_cost) * M_box ^ 2) * ((d.divisors.card : ℝ) ^ 1))
    (hErem_ord : ∀ vp ∈ E_rem, vp.1.Prime ∧ vp.2.Prime ∧ vp.1 < vp.2 ∧ vp.1 * vp.2 < N)
    (hErem_card : E_rem.card ≤ (30 * N * (Nat.log 2 N + 1)) / K) :
    ∑ d ∈ S_mod, |w_tr d| * |discN E_rem N d| ≤ (1 / 4 : ℝ) * (N : ℝ) / L ^ 4 := by
  have hL_pos : 0 < L := by linarith
  have hsm := weighted_discN_small_pairset_le hN1 (by positivity) hS_sub_N hw_tr_bd hErem_ord
  rw [← hLN] at hsm
  refine hsm.trans ?_
  have hlog2N : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L :=
    nat_log2_add_one_le_three_log hN1 (by rw [hLN]) (by linarith)
  have hErem_R : (E_rem.card : ℝ) ≤ 180 * (N : ℝ) * L / L ^ E_K := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h1 : (E_rem.card : ℝ) ≤ ((30 * N * (Nat.log 2 N + 1) : ℕ) : ℝ) / (K : ℝ) := by
      have hc : (E_rem.card : ℝ) ≤ (((30 * N * (Nat.log 2 N + 1)) / K : ℕ) : ℝ) := by
        exact_mod_cast hErem_card
      refine hc.trans ?_
      rw [le_div_iff₀ hK_pos]
      exact_mod_cast Nat.div_mul_le_self _ _
    calc (E_rem.card : ℝ)
        ≤ (30 * (N : ℝ) * (3 * L)) / ((1 / 2 : ℝ) * L ^ E_K) := by
          refine h1.trans (div_le_div₀ (by positivity) ?_ (by positivity) hK_half)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hlog2N (by positivity)
      _ = 180 * (N : ℝ) * L / L ^ E_K := by ring
  let E_halfK : ℕ := K_cost + 2 * J * E_τ + 26
  have hEK_2 : E_K = 2 * E_halfK := hE_K
  have hsqrt_Erem : Real.sqrt ((E_rem.card : ℝ) * (N : ℝ)) ≤
      14 * (N : ℝ) * L / L ^ E_halfK := by
    apply sq_le_imp_le (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    calc (E_rem.card : ℝ) * (N : ℝ)
        ≤ (180 * (N : ℝ) * L / L ^ E_K) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hErem_R (Nat.cast_nonneg _)
      _ ≤ (196 * (N : ℝ) ^ 2 * L ^ 2) / (L ^ E_halfK) ^ 2 := by
          rw [hEK_2, mul_comm 2 E_halfK, pow_mul]
          have hLL2 : L ≤ L ^ 2 := by nlinarith only [hL20]
          have hnum : 180 * (N : ℝ) * L * (N : ℝ) ≤ 196 * (N : ℝ) ^ 2 * L ^ 2 := by
            nlinarith only [hLL2, sq_nonneg (N : ℝ)]
          calc (180 * (N : ℝ) * L / (L ^ E_halfK) ^ 2) * (N : ℝ)
              = (180 * (N : ℝ) * L * (N : ℝ)) / (L ^ E_halfK) ^ 2 := by ring
            _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (14 * (N : ℝ) * L / L ^ E_halfK) ^ 2 := by ring
  have hErem_half : (E_rem.card : ℝ) ≤ 180 * (N : ℝ) * L / L ^ E_halfK := by
    refine hErem_R.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by dsimp [E_halfK]; omega)
  have hp16 : (1 + L) ^ (2 ^ (2 * 1 + 2)) ≤ (2 : ℝ) ^ 16 * L ^ 16 := by
    have hp16_eq : 2 ^ (2 * 1 + 2) = 16 := rfl
    rw [hp16_eq]
    exact one_add_le_two_mul_pow (by linarith : 1 ≤ L) 16
  have hp3 : (1 + L) ^ (2 ^ 1 + 1) ≤ 8 * L ^ 3 := by
    have hp3_eq : 2 ^ 1 + 1 = 3 := rfl
    rw [hp3_eq]
    calc (1 + L) ^ 3 ≤ (2 : ℝ) ^ 3 * L ^ 3 := one_add_le_two_mul_pow (by linarith : 1 ≤ L) 3
      _ = 8 * L ^ 3 := by ring
  have hcostM : (C_cost * L ^ K_cost) * M_box ^ 2 = C_cost * L ^ (K_cost + 2 * J * E_τ) := by
    rw [hMbox_eq, ← pow_mul]
    have hex : K_cost + J * E_τ * 2 = K_cost + 2 * J * E_τ := by ring
    rw [mul_assoc C_cost, ← pow_add, hex]
  have hpow_split : L ^ E_halfK = L ^ (K_cost + 2 * J * E_τ) * L ^ 22 * L ^ 4 := by
    dsimp [E_halfK]; rw [← pow_add, ← pow_add]
  calc ((C_cost * L ^ K_cost) * M_box ^ 2) *
        (Real.sqrt ((E_rem.card : ℝ) * (N : ℝ)) * (1 + L) ^ (2 ^ (2 * 1 + 2)) +
          2 * (E_rem.card : ℝ) * (1 + L) ^ (2 ^ 1 + 1))
      ≤ (C_cost * L ^ (K_cost + 2 * J * E_τ)) *
          ((14 * (N : ℝ) * L / L ^ E_halfK) * ((2 : ℝ) ^ 16 * L ^ 16) +
           2 * (180 * (N : ℝ) * L / L ^ E_halfK) * (8 * L ^ 3)) := by
        rw [hcostM]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul hsqrt_Erem hp16 (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hErem_half zero_le_two) hp3 (by positivity) (by positivity))
    _ ≤ (1000000 * C_cost * L ^ 17 / L ^ 22) * ((N : ℝ) / L ^ 4) := by
        have hL4_17 : L ^ 4 ≤ L ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
        have hnum : (14 * (2 : ℝ) ^ 16 * L ^ 17 + 2880 * L ^ 4) ≤ 1000000 * L ^ 17 := by
          have h14 : (14 : ℝ) * (2 : ℝ) ^ 16 = 917504 := by norm_num
          rw [h14]; linarith only [hL4_17, pow_nonneg hL_pos.le 17]
        have hid : (C_cost * L ^ (K_cost + 2 * J * E_τ)) *
            ((14 * (N : ℝ) * L / L ^ E_halfK) * ((2 : ℝ) ^ 16 * L ^ 16) +
             2 * (180 * (N : ℝ) * L / L ^ E_halfK) * (8 * L ^ 3)) =
            (C_cost * (14 * (2 : ℝ) ^ 16 * L ^ 17 + 2880 * L ^ 4) / L ^ 22) *
              (L ^ (K_cost + 2 * J * E_τ) / L ^ (K_cost + 2 * J * E_τ)) *
              ((N : ℝ) / L ^ 4) := by
          rw [hpow_split]; field_simp [hL_pos.ne']; ring
        rw [hid, div_self (pow_ne_zero _ hL_pos.ne'), mul_one]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [mul_le_mul_of_nonneg_left hnum hC_cost.le]
    _ ≤ (1 / 4 : ℝ) * (N : ℝ) / L ^ 4 := by
        have hdiv : 1000000 * C_cost * L ^ 17 / L ^ 22 ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          have h22 : L ^ 22 = L ^ 5 * L ^ 17 := by rw [← pow_add]
          rw [h22]
          have hL_L5 : L ≤ L ^ 5 := by
            calc L = L ^ 1 := (pow_one L).symm
              _ ≤ L ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
          have h4c : 1000000 * C_cost ≤ (1 / 4 : ℝ) * L ^ 5 := by linarith [hL_c2, hL_L5]
          nlinarith only [h4c, pow_pos hL_pos 17]
        calc _ ≤ (1 / 4 : ℝ) * ((N : ℝ) / L ^ 4) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = _ := by ring

private lemma sw_scaled_bound
    {Y₀_sw Y₁ Y₂ F₀ E_F0 A_sw : ℕ} {N_13 L M_sw : ℝ}
    (hL20 : 20 ≤ L) (hMsw_pos : 0 < M_sw)
    (hL_3pow : (3 : ℝ) ^ (E_F0 + 1) ≤ L)
    (hY0_N13 : (2 * (Y₀_sw : ℝ) + 4) ≤ N_13)
    (hF0_hi : (F₀ : ℝ) ≤ L ^ E_F0)
    (hSW_bd : ∀ (Y₁ Y₂ q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Y₀_sw ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ → 2 ≤ q →
      (q : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ ((E_F0 + 1 : ℕ) : ℝ) → χ.IsPrimitive →
      ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        M_sw * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ (A_sw : ℝ))
    (hY2_N13 : N_13 ≤ (Y₂ : ℝ)) (hY12 : Y₁ ≤ Y₂) (hY21 : Y₂ ≤ 2 * Y₁)
    (hlogY2 : (1 / 3 : ℝ) * L ≤ Real.log (Y₂ : ℝ)) :
    ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod f)‖ ≤
        (3 : ℝ) ^ A_sw * M_sw * (Y₂ : ℝ) / L ^ A_sw := by
  have hL_pos : 0 < L := by linarith
  intro f _ χ hf2 hfF0 hprim
  have hY0_Y1 : Y₀_sw ≤ Y₁ := by
    have h1 : (2 * (Y₀_sw : ℝ) + 4) ≤ (Y₂ : ℝ) := hY0_N13.trans hY2_N13
    have h2 : (Y₂ : ℝ) ≤ 2 * (Y₁ : ℝ) := by exact_mod_cast hY21
    have h3 : (Y₀_sw : ℝ) ≤ (Y₁ : ℝ) := by linarith
    exact_mod_cast h3
  have hf_logY2 : (f : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ ((E_F0 + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hf_L : (f : ℝ) ≤ L ^ E_F0 :=
      (by exact_mod_cast hfF0 : (f : ℝ) ≤ (F₀ : ℝ)).trans hF0_hi
    have h3E_log : (3 : ℝ) ^ E_F0 ≤ Real.log (Y₂ : ℝ) := by
      have h1 : (3 : ℝ) ^ E_F0 * 3 ≤ L := by rwa [pow_succ] at hL_3pow
      linarith
    calc (f : ℝ) ≤ L ^ E_F0 := hf_L
      _ ≤ (3 * Real.log (Y₂ : ℝ)) ^ E_F0 :=
          pow_le_pow_left₀ hL_pos.le (by linarith) E_F0
      _ = (3 : ℝ) ^ E_F0 * (Real.log (Y₂ : ℝ)) ^ E_F0 := mul_pow _ _ _
      _ ≤ Real.log (Y₂ : ℝ) * (Real.log (Y₂ : ℝ)) ^ E_F0 :=
          mul_le_mul_of_nonneg_right h3E_log (pow_nonneg (by linarith) _)
      _ = (Real.log (Y₂ : ℝ)) ^ (E_F0 + 1) := (pow_succ' _ _).symm
  have hsw_raw := hSW_bd Y₁ Y₂ f χ hY0_Y1 hY12 hY21 hf2 hf_logY2 hprim
  rw [Real.rpow_natCast] at hsw_raw
  refine hsw_raw.trans ?_
  have hpow_log : (L / 3) ^ A_sw ≤ (Real.log (Y₂ : ℝ)) ^ A_sw :=
    pow_le_pow_left₀ (by positivity) (by linarith) A_sw
  calc M_sw * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A_sw
      ≤ M_sw * (Y₂ : ℝ) / (L / 3) ^ A_sw :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
    _ = (3 : ℝ) ^ A_sw * M_sw * (Y₂ : ℝ) / L ^ A_sw := by
        rw [div_pow]; field_simp [hL_pos.ne']

private lemma per_rect_range1_closing
    {N K_cost J E_τ E_K E_F0 A_sw E_ov1 : ℕ}
    {C_cost C_τ_R1 M_sw L M_box R1Sum : ℝ}
    (hN1 : 1 ≤ N) (hL20 : 20 ≤ L)
    (hC_cost : 0 < C_cost) (hCτR1 : 0 < C_τ_R1) (hMsw_pos : 0 < M_sw)
    (hdeg1 : K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0 + 5 ≤ A_sw)
    (hdeg2 : K_cost + 2 * E_K + 2 * J * E_τ + 7 + 5 ≤ E_F0 / 2 - 1)
    (hdeg3 : K_cost + 2 * E_K + 2 * J * E_τ + 7 ≤ E_ov1)
    (hMbox_eq : M_box = L ^ (J * E_τ))
    (hL_c3 : 12 * C_cost * 900 * C_τ_R1 * 16 * (2 * (3 : ℝ) ^ A_sw * M_sw + 24) ≤ L)
    (hp1 : L ^ (E_ov1 + 4) ≤
      ((1 / 12 : ℝ) / (C_cost * 900 * C_τ_R1 * 16 * 120)) * (N : ℝ) ^ (5 / 100 : ℝ))
    (hr1_simp : R1Sum ≤ C_τ_R1 * 16 * L ^ 4 *
      (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) * (N : ℝ) / L ^ A_sw +
       24 * L * (N : ℝ) / L ^ (E_F0 / 2 - 1) +
       120 * L * (N : ℝ) ^ (95 / 100 : ℝ))) :
    M_box ^ 2 * R1Sum ≤
      (1 / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) := by
  have hL_pos : 0 < L := by linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let C_pow_R1 : ℝ := C_cost * 900 * C_τ_R1 * 16 * 120
  have hgoal_eq : (1 / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) =
      ((N : ℝ) / L ^ 4) / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2))) := by ring
  rw [hgoal_eq, le_div_iff₀' (by positivity), ← mul_assoc]
  have hfac_eq : 4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)) * M_box ^ 2 =
      4 * C_cost * 900 * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 2) := by
    rw [hMbox_eq, ← pow_mul]
    have hsum : K_cost + (2 * E_K + 2) + J * E_τ * 2 = K_cost + 2 * E_K + 2 * J * E_τ + 2 := by ring
    calc 4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)) * L ^ (J * E_τ * 2)
        = 4 * C_cost * 900 * (L ^ K_cost * L ^ (2 * E_K + 2) * L ^ (J * E_τ * 2)) := by ring
      _ = 4 * C_cost * 900 * L ^ (K_cost + (2 * E_K + 2) + J * E_τ * 2) := by
          rw [← pow_add, ← pow_add]
      _ = _ := by rw [hsum]
  refine (mul_le_mul_of_nonneg_left hr1_simp (by positivity)).trans ?_
  rw [hfac_eq]
  have h3sum : (N : ℝ) / L ^ 4 =
      (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) +
      (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) +
      (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) := by ring
  rw [h3sum]
  have hexp1 : (4 * C_cost * 900 * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 2)) *
      (C_τ_R1 * 16 * L ^ 4 *
        (2 * (3 : ℝ) ^ A_sw * M_sw * L ^ (2 * E_F0) * (N : ℝ) / L ^ A_sw +
         24 * L * (N : ℝ) / L ^ (E_F0 / 2 - 1) +
         120 * L * (N : ℝ) ^ (95 / 100 : ℝ))) =
      (C_cost * 900 * C_τ_R1 * 16 * 8 * (3 : ℝ) ^ A_sw * M_sw) *
        (L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) / L ^ A_sw) * (N : ℝ) +
      (C_cost * 900 * C_τ_R1 * 16 * 96) *
        (L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) / L ^ (E_F0 / 2 - 1)) * (N : ℝ) +
      (4 * C_pow_R1) * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) *
        (N : ℝ) ^ (95 / 100 : ℝ) := by
    dsimp [C_pow_R1]; simp only [pow_add]; ring
  rw [hexp1]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hpow_le : L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) * L ^ 5 ≤ L ^ A_sw := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hdeg1
    have hrat : L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) / L ^ A_sw ≤
        1 / (L * L ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) * (L * L ^ 4)
          = L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) * L ^ 5 := by rw [← pow_succ']
        _ ≤ 1 * L ^ A_sw := by rw [one_mul]; exact hpow_le
    have hc : C_cost * 900 * C_τ_R1 * 16 * 8 * (3 : ℝ) ^ A_sw * M_sw / L ≤ 1 / 3 := by
      rw [div_le_iff₀ hL_pos]
      have : 0 ≤ C_cost * 900 * C_τ_R1 * 16 := by positivity
      linarith [hL_c3]
    calc (C_cost * 900 * C_τ_R1 * 16 * 8 * (3 : ℝ) ^ A_sw * M_sw) *
          (L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 6 + 2 * E_F0) / L ^ A_sw) * (N : ℝ)
        ≤ (C_cost * 900 * C_τ_R1 * 16 * 8 * (3 : ℝ) ^ A_sw * M_sw) *
          (1 / (L * L ^ 4)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (Nat.cast_nonneg _)
      _ = (C_cost * 900 * C_τ_R1 * 16 * 8 * (3 : ℝ) ^ A_sw * M_sw / L) * ((N : ℝ) / L ^ 4) := by ring
      _ ≤ (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) := mul_le_mul_of_nonneg_right hc (by positivity)
  · have hpow_le : L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) * L ^ 5 ≤ L ^ (E_F0 / 2 - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hdeg2
    have hrat : L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) / L ^ (E_F0 / 2 - 1) ≤
        1 / (L * L ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) * (L * L ^ 4)
          = L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) * L ^ 5 := by rw [← pow_succ']
        _ ≤ 1 * L ^ (E_F0 / 2 - 1) := by rw [one_mul]; exact hpow_le
    have hc : C_cost * 900 * C_τ_R1 * 16 * 96 / L ≤ 1 / 3 := by
      rw [div_le_iff₀ hL_pos]
      have : 0 ≤ C_cost * 900 * C_τ_R1 * 16 * (3 : ℝ) ^ A_sw * M_sw := by positivity
      linarith [hL_c3]
    calc (C_cost * 900 * C_τ_R1 * 16 * 96) *
          (L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) / L ^ (E_F0 / 2 - 1)) * (N : ℝ)
        ≤ (C_cost * 900 * C_τ_R1 * 16 * 96) * (1 / (L * L ^ 4)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (Nat.cast_nonneg _)
      _ = (C_cost * 900 * C_τ_R1 * 16 * 96 / L) * ((N : ℝ) / L ^ 4) := by ring
      _ ≤ (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) := mul_le_mul_of_nonneg_right hc (by positivity)
  · have hL_le : L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7 + 4) ≤ L ^ (E_ov1 + 4) :=
      pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right hdeg3 4)
    have hm1 : 4 * C_pow_R1 * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7 + 4) ≤
        (1 / 3 : ℝ) * (N : ℝ) ^ (5 / 100 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (hL_le.trans hp1)
        (by dsimp [C_pow_R1]; positivity : 0 ≤ 4 * C_pow_R1)
      have hne : C_pow_R1 ≠ 0 := by dsimp [C_pow_R1]; positivity
      have hcancel : 4 * C_pow_R1 * ((1 / 12 : ℝ) / C_pow_R1 * (N : ℝ) ^ (5 / 100 : ℝ)) =
          (1 / 3 : ℝ) * (N : ℝ) ^ (5 / 100 : ℝ) := by field_simp [hne]; ring
      linarith
    have hN_split : (N : ℝ) ^ (5 / 100 : ℝ) * (N : ℝ) ^ (95 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; norm_num
    have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (N : ℝ) ^ (95 / 100 : ℝ))
    calc (4 * C_pow_R1) * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7) * (N : ℝ) ^ (95 / 100 : ℝ)
        = (4 * C_pow_R1 * L ^ (K_cost + 2 * E_K + 2 * J * E_τ + 7 + 4) *
            (N : ℝ) ^ (95 / 100 : ℝ)) / L ^ 4 := by
          rw [pow_add L (K_cost + 2 * E_K + 2 * J * E_τ + 7) 4]; field_simp [hL_pos.ne']
      _ ≤ ((1 / 3 : ℝ) * (N : ℝ) ^ (5 / 100 : ℝ) * (N : ℝ) ^ (95 / 100 : ℝ)) / L ^ 4 :=
          div_le_div_of_nonneg_right hm2 (by positivity)
      _ = (1 / 3 : ℝ) * ((N : ℝ) / L ^ 4) := by rw [mul_assoc, hN_split]; ring

private lemma per_dyadic_range2_closing
    {N J E_τ E_K E_target E_τ' E_F0 A_sw E_pow_R2 : ℕ}
    {C_dyad M_sw C_sum L M_box c_t DyadSum : ℝ}
    (hN1 : 1 ≤ N) (hL20 : 20 ≤ L) (hDyad_nn : 0 ≤ DyadSum)
    (hCdyad : 0 < C_dyad) (hMsw_pos : 0 < M_sw) (hCsum_pos : 0 < C_sum) (hct_pos : 0 < c_t)
    (hMbox_eq : M_box = L ^ (J * E_τ))
    (hEpow_eq : E_pow_R2 = 4 * J * E_τ + E_τ' + 2 * E_K + 15 + 2 * E_target)
    (hdeg1 : 4 * J * E_τ + E_τ' + E_F0 + 6 + (2 * E_target + 1) ≤ 2 * A_sw)
    (hdeg2 : 4 * J * E_τ + E_τ' + 7 + (2 * E_target + 1) ≤ E_F0)
    (hdeg3 : 4 * J * E_τ + 7 + (2 * E_target + 1) ≤ E_τ')
    (hL_c4 : (4 * C_dyad * (10 ^ 10 : ℝ) * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 + 1)) / c_t ^ 2 ≤ L)
    (hp2 : L ^ E_pow_R2 ≤ ((c_t ^ 2 / 4) / (C_dyad * (10 ^ 10 : ℝ) * C_sum)) * (N : ℝ) ^ (1 / 1000 : ℝ))
    (hsq_bd : DyadSum ^ 2 ≤ C_dyad * M_box ^ 4 * (10 ^ 10 : ℝ) *
      ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L ^ E_τ' * L ^ (E_F0 + 6) *
          (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
       L ^ E_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
       L ^ 7 * (N : ℝ) ^ 2 / L ^ E_τ' +
       C_sum * L ^ E_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ))) :
    DyadSum ≤ c_t * (N : ℝ) / L ^ E_target := by
  have hL_pos : 0 < L := by linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  apply sq_le_imp_le hDyad_nn (by positivity)
  refine hsq_bd.trans ?_
  have htarget_sq : (c_t * (N : ℝ) / L ^ E_target) ^ 2 =
      (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) +
      (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) +
      (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) +
      (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm E_target 2]; ring
  rw [htarget_sq]
  have hM4_eq : M_box ^ 4 = L ^ (4 * J * E_τ) := by
    rw [hMbox_eq, ← pow_mul]; congr 1; ring
  let C_pow_R2 : ℝ := C_dyad * (10 ^ 10 : ℝ) * C_sum
  have hexpand4 :
      C_dyad * M_box ^ 4 * (10 ^ 10 : ℝ) *
        ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 * L ^ E_τ' * L ^ (E_F0 + 6) *
            (N : ℝ) ^ 2 / L ^ (2 * A_sw) +
         L ^ E_τ' * L ^ 7 * (N : ℝ) ^ 2 / L ^ E_F0 +
         L ^ 7 * (N : ℝ) ^ 2 / L ^ E_τ' +
         C_sum * L ^ E_τ' * L ^ (2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)) =
      (C_dyad * (10 ^ 10 : ℝ) * (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) *
        (L ^ (4 * J * E_τ + E_τ' + E_F0 + 6) / L ^ (2 * A_sw)) * (N : ℝ) ^ 2 +
      (C_dyad * (10 ^ 10 : ℝ)) *
        (L ^ (4 * J * E_τ + E_τ' + 7) / L ^ E_F0) * (N : ℝ) ^ 2 +
      (C_dyad * (10 ^ 10 : ℝ)) *
        (L ^ (4 * J * E_τ + 7) / L ^ E_τ') * (N : ℝ) ^ 2 +
      C_pow_R2 * L ^ (4 * J * E_τ + E_τ' + 2 * E_K + 15) *
        (N : ℝ) ^ (1999 / 1000 : ℝ) := by
    dsimp [C_pow_R2]; rw [hM4_eq]; simp only [pow_add]; ring
  rw [hexpand4]
  have hct2_pos : 0 < c_t ^ 2 := by positivity
  have hcoeff_L : C_dyad * (10 ^ 10 : ℝ) * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 + 1) ≤
      (c_t ^ 2 / 4) * L := by
    have := (div_le_iff₀ hct2_pos).mp hL_c4
    linarith
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · have hrat : L ^ (4 * J * E_τ + E_τ' + E_F0 + 6) / L ^ (2 * A_sw) ≤
        1 / (L * L ^ (2 * E_target)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ (4 * J * E_τ + E_τ' + E_F0 + 6) * (L * L ^ (2 * E_target))
          = L ^ (4 * J * E_τ + E_τ' + E_F0 + 6 + (2 * E_target + 1)) := by
            rw [← pow_succ', ← pow_add]
        _ ≤ 1 * L ^ (2 * A_sw) := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) hdeg1
    have hc : (C_dyad * (10 ^ 10 : ℝ) * (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) / L ≤ c_t ^ 2 / 4 := by
      rw [div_le_iff₀ hL_pos]
      have : 0 ≤ C_dyad * (10 ^ 10 : ℝ) := by positivity
      linarith [hcoeff_L]
    calc (C_dyad * (10 ^ 10 : ℝ) * (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) *
          (L ^ (4 * J * E_τ + E_τ' + E_F0 + 6) / L ^ (2 * A_sw)) * (N : ℝ) ^ 2
        ≤ (C_dyad * (10 ^ 10 : ℝ) * (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) *
          (1 / (L * L ^ (2 * E_target))) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (sq_nonneg _)
      _ = ((C_dyad * (10 ^ 10 : ℝ) * (3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) / L) *
          ((N : ℝ) ^ 2 / L ^ (2 * E_target)) := by ring
      _ ≤ (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  · have hrat : L ^ (4 * J * E_τ + E_τ' + 7) / L ^ E_F0 ≤ 1 / (L * L ^ (2 * E_target)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ (4 * J * E_τ + E_τ' + 7) * (L * L ^ (2 * E_target))
          = L ^ (4 * J * E_τ + E_τ' + 7 + (2 * E_target + 1)) := by
            rw [← pow_succ', ← pow_add]
        _ ≤ 1 * L ^ E_F0 := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) hdeg2
    have hc : (C_dyad * (10 ^ 10 : ℝ)) / L ≤ c_t ^ 2 / 4 := by
      rw [div_le_iff₀ hL_pos]
      have : 0 ≤ C_dyad * (10 ^ 10 : ℝ) * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) := by positivity
      linarith [hcoeff_L]
    calc (C_dyad * (10 ^ 10 : ℝ)) * (L ^ (4 * J * E_τ + E_τ' + 7) / L ^ E_F0) * (N : ℝ) ^ 2
        ≤ (C_dyad * (10 ^ 10 : ℝ)) * (1 / (L * L ^ (2 * E_target))) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (sq_nonneg _)
      _ = ((C_dyad * (10 ^ 10 : ℝ)) / L) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) := by ring
      _ ≤ (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  · have hrat : L ^ (4 * J * E_τ + 7) / L ^ E_τ' ≤ 1 / (L * L ^ (2 * E_target)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L ^ (4 * J * E_τ + 7) * (L * L ^ (2 * E_target))
          = L ^ (4 * J * E_τ + 7 + (2 * E_target + 1)) := by
            rw [← pow_succ', ← pow_add]
        _ ≤ 1 * L ^ E_τ' := by rw [one_mul]; exact pow_le_pow_right₀ (by linarith) hdeg3
    have hc : (C_dyad * (10 ^ 10 : ℝ)) / L ≤ c_t ^ 2 / 4 := by
      rw [div_le_iff₀ hL_pos]
      have : 0 ≤ C_dyad * (10 ^ 10 : ℝ) * ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2) := by positivity
      linarith [hcoeff_L]
    calc (C_dyad * (10 ^ 10 : ℝ)) * (L ^ (4 * J * E_τ + 7) / L ^ E_τ') * (N : ℝ) ^ 2
        ≤ (C_dyad * (10 ^ 10 : ℝ)) * (1 / (L * L ^ (2 * E_target))) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (sq_nonneg _)
      _ = ((C_dyad * (10 ^ 10 : ℝ)) / L) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) := by ring
      _ ≤ (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  · have hCR2_pos : 0 < C_pow_R2 := by dsimp [C_pow_R2]; positivity
    have hm1 : C_pow_R2 * L ^ E_pow_R2 ≤ (c_t ^ 2 / 4) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hp2 hCR2_pos.le
      have hcancel : C_pow_R2 * ((c_t ^ 2 / 4) / (C_dyad * (10 ^ 10 : ℝ) * C_sum) * (N : ℝ) ^ (1 / 1000 : ℝ)) =
          (c_t ^ 2 / 4) * (N : ℝ) ^ (1 / 1000 : ℝ) := by dsimp [C_pow_R2] at hCR2_pos ⊢; field_simp [hCR2_pos.ne']
      linarith
    have hN_split : (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1999 / 1000 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNR_pos]
      have : (1 / 1000 : ℝ) + 1999 / 1000 = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (N : ℝ) ^ (1999 / 1000 : ℝ))
    have hm3 : C_pow_R2 * L ^ (4 * J * E_τ + E_τ' + 2 * E_K + 15) *
        (N : ℝ) ^ (1999 / 1000 : ℝ) * L ^ (2 * E_target) ≤ (c_t ^ 2 / 4) * (N : ℝ) ^ 2 := by
      calc C_pow_R2 * L ^ (4 * J * E_τ + E_τ' + 2 * E_K + 15) *
            (N : ℝ) ^ (1999 / 1000 : ℝ) * L ^ (2 * E_target)
          = C_pow_R2 * L ^ E_pow_R2 * (N : ℝ) ^ (1999 / 1000 : ℝ) := by
            rw [hEpow_eq, pow_add]; ring
        _ ≤ (c_t ^ 2 / 4) * (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1999 / 1000 : ℝ) := hm2
        _ = (c_t ^ 2 / 4) * (N : ℝ) ^ 2 := by rw [mul_assoc, hN_split]
    calc C_pow_R2 * L ^ (4 * J * E_τ + E_τ' + 2 * E_K + 15) * (N : ℝ) ^ (1999 / 1000 : ℝ)
        = (C_pow_R2 * L ^ (4 * J * E_τ + E_τ' + 2 * E_K + 15) *
            (N : ℝ) ^ (1999 / 1000 : ℝ) * L ^ (2 * E_target)) / L ^ (2 * E_target) := by
          field_simp [hL_pos.ne']
      _ ≤ ((c_t ^ 2 / 4) * (N : ℝ) ^ 2) / L ^ (2 * E_target) :=
          div_le_div_of_nonneg_right hm3 (by positivity)
      _ = (c_t ^ 2 / 4) * ((N : ℝ) ^ 2 / L ^ (2 * E_target)) := by ring

private lemma rects_final_assembly
    {N K_cost E_K M_idx : ℕ} {C_cost L : ℝ}
    {S_mod : Finset ℕ} {T_band E_rem : Finset (ℕ × ℕ)}
    {Rects : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    {w : ℕ → ℝ} {v_wt : Fin M_idx → ℝ} {α_tr β_tr : Fin M_idx → ℕ → ℝ}
    (hL_pos : 0 < L) (hC_cost : 0 < C_cost)
    (hv_cost : ∑ i, |v_wt i| ≤ C_cost * L ^ K_cost)
    (hRects_R : (Rects.card : ℝ) ≤ 900 * L ^ (2 * E_K + 2))
    (hdisc_split : ∀ d, discN T_band N d =
      (∑ rect ∈ Rects,
        discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d) +
      discN E_rem N d)
    (hQ1_quarter : ∑ d ∈ S_mod,
      |w d - (∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁))| *
        |discN T_band N d| ≤ (1 / 4 : ℝ) * (N : ℝ) / L ^ 4)
    (hQ2_quarter : ∑ d ∈ S_mod,
      |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)| *
        |discN E_rem N d| ≤ (1 / 4 : ℝ) * (N : ℝ) / L ^ 4)
    (hper_rect_box : ∀ rect ∈ Rects, ∀ i : Fin M_idx,
      |∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
        discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d| ≤
      (1 / (2 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4)) :
    |∑ d ∈ S_mod, w d * discN T_band N d| ≤ (N : ℝ) / L ^ 4 := by
  let cost : ℝ := C_cost * L ^ K_cost
  let w_tr : ℕ → ℝ := fun d =>
    ∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)
  have hRects_tot :
      |∑ d ∈ S_mod, w_tr d *
        ∑ rect ∈ Rects,
          discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d| ≤
      (1 / 2 : ℝ) * (N : ℝ) / L ^ 4 := by
    have hswap :
        (∑ d ∈ S_mod, w_tr d *
          ∑ rect ∈ Rects,
            discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d) =
        ∑ rect ∈ Rects, ∑ i : Fin M_idx, v_wt i *
          ∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
            discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d := by
      calc _ = ∑ rect ∈ Rects, ∑ d ∈ S_mod,
              ∑ i : Fin M_idx, v_wt i * ((∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
                discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro rect _
            apply Finset.sum_congr rfl; intro d _
            dsimp [w_tr]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; ring
        _ = _ := by
            apply Finset.sum_congr rfl; intro rect _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.mul_sum]
    rw [hswap]
    let U_unit : ℝ := (1 / (2 * cost * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4)
    have hU_nn : 0 ≤ U_unit := by dsimp [U_unit, cost]; positivity
    calc |∑ rect ∈ Rects, ∑ i : Fin M_idx, v_wt i *
            ∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
              discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d|
        ≤ ∑ rect ∈ Rects, ∑ i : Fin M_idx, |v_wt i| *
            |∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
              discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rect _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ _rect ∈ Rects, (cost * U_unit) := by
          apply Finset.sum_le_sum; intro rect hrect
          calc ∑ i : Fin M_idx, |v_wt i| *
                |∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)) *
                  discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d|
              ≤ ∑ i : Fin M_idx, |v_wt i| * U_unit :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hper_rect_box rect hrect i) (abs_nonneg _)
            _ = (∑ i : Fin M_idx, |v_wt i|) * U_unit := (Finset.sum_mul _ _ _).symm
            _ ≤ cost * U_unit := mul_le_mul_of_nonneg_right hv_cost hU_nn
      _ ≤ (900 * L ^ (2 * E_K + 2)) * (cost * U_unit) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hRects_R (by dsimp [cost]; positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) / L ^ 4 := by
          dsimp [U_unit, cost]
          field_simp [hL_pos.ne', hC_cost.ne']
  have htri1 : |∑ d ∈ S_mod, w d * discN T_band N d| ≤
      (∑ d ∈ S_mod, |w d - w_tr d| * |discN T_band N d|) +
      |∑ d ∈ S_mod, w_tr d * discN T_band N d| := by
    have heq : (∑ d ∈ S_mod, w d * discN T_band N d) =
        (∑ d ∈ S_mod, (w d - w_tr d) * discN T_band N d) +
        (∑ d ∈ S_mod, w_tr d * discN T_band N d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul]
  have htri2 : |∑ d ∈ S_mod, w_tr d * discN T_band N d| ≤
      |∑ d ∈ S_mod, w_tr d *
        ∑ rect ∈ Rects,
          discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d| +
      ∑ d ∈ S_mod, |w_tr d| * |discN E_rem N d| := by
    have heq : (∑ d ∈ S_mod, w_tr d * discN T_band N d) =
        (∑ d ∈ S_mod, w_tr d *
          ∑ rect ∈ Rects,
            discN (SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d) +
        (∑ d ∈ S_mod, w_tr d * discN E_rem N d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _
      rw [hdisc_split d, mul_add]
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul]
  dsimp [w_tr] at htri1 htri2 hRects_tot
  have hsum_q : (1 / 4 : ℝ) * (N : ℝ) / L ^ 4 + (1 / 2 : ℝ) * (N : ℝ) / L ^ 4 +
      (1 / 4 : ℝ) * (N : ℝ) / L ^ 4 = (N : ℝ) / L ^ 4 := by ring
  linarith [htri1, htri2, hQ1_quarter, hQ2_quarter, hRects_tot, hsum_q]


private lemma divisor_and_rect_prep
    {N A B K F₀ E_K E_F0 : ℕ} {σ₁ σ₂ L C_1 C_2 C_4 C_4m : ℝ}
    {Rects_card : ℕ}
    (hN64 : 64 ≤ N) (hL20 : 20 ≤ L) (hLN : L = Real.log (N : ℝ))
    (hσ₁_half : σ₁ ≤ 1 / 2) (hσ₂_1 : σ₂ ≤ 1)
    (hA_fl : (A : ℝ) ≤ (N : ℝ) ^ σ₁) (hB_fl : (B : ℝ) ≤ (N : ℝ) ^ σ₂)
    (hC1 : 0 < C_1) (hC2 : 0 < C_2) (hC4m_ge1 : 1 ≤ C_4m) (hC4_le : C_4 ≤ C_4m)
    (hdiv1 : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ 1) ≤ C_1 * (n : ℝ) ^ (1 / 150000 : ℝ))
    (hdiv2 : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ 2) ≤ C_2 * (n : ℝ) ^ (1 / 150000 : ℝ))
    (hdiv4 : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ 1) ≤ C_4 * (n : ℝ) ^ (1 / 250000 : ℝ))
    (hEF0_2 : 2 ≤ E_F0) (hF0_2 : 2 ≤ F₀) (hF0_half : (1 / 2 : ℝ) * L ^ E_F0 ≤ (F₀ : ℝ))
    (hK_hi : (K : ℝ) ≤ L ^ E_K)
    (hRects_card : Rects_card ≤ 100 * K ^ 2 * (Nat.log 2 N + 1) ^ 2) :
    let M_τ1 : ℝ := C_1 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ2 : ℝ := C_2 * (N : ℝ) ^ (1 / 50000 : ℝ)
    let M_τ4 : ℝ := C_4m * (N : ℝ) ^ (1 / 50000 : ℝ)
    (∀ n ∈ Finset.Icc 1 (N * B ^ 2), (n.divisors.card : ℝ) ≤ M_τ1) ∧
    (∀ D₁ : ℕ, D₁ ≤ A → ∀ n ∈ Finset.Icc 1 (3 * D₁ * B ^ 2),
      ((n.divisors.card : ℝ) ^ 2) ≤ M_τ2) ∧
    1 ≤ M_τ4 ∧
    (∀ R₂ : ℕ, R₂ ≤ N → ∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)),
      (n.divisors.card : ℝ) ≤ M_τ4) ∧
    (Rects_card : ℝ) ≤ 900 * L ^ (2 * E_K + 2) ∧
    L ^ (E_F0 / 2 - 1) ≤ (F₀ : ℝ) ^ (999 / 1000 : ℝ) := by
  intro M_τ1 M_τ2 M_τ4
  have hN1_nat : 1 ≤ N := by omega
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith
  have hBN : B ≤ N := by
    have h1 : (B : ℝ) ≤ (N : ℝ) :=
      hB_fl.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 hσ₂_1).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hMτ1_bd : ∀ n ∈ Finset.Icc 1 (N * B ^ 2), (n.divisors.card : ℝ) ≤ M_τ1 := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    have hn_N3 : (n : ℝ) ≤ (N : ℝ) ^ 3 := by
      have : n ≤ N * N ^ 2 := hnI.2.trans (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hBN 2))
      have hcast : (n : ℝ) ≤ ((N * N ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith [show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 by ring]
    calc (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ C_1 * (n : ℝ) ^ (1 / 150000 : ℝ) := hdiv1 n hnI.1
      _ ≤ C_1 * ((N : ℝ) ^ 3) ^ (1 / 150000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_N3 (by norm_num)) hC1.le
      _ = M_τ1 := by
          dsimp [M_τ1]; rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNR_pos.le]; norm_num
  have hMτ2_bd : ∀ D₁ : ℕ, D₁ ≤ A → ∀ n ∈ Finset.Icc 1 (3 * D₁ * B ^ 2),
      ((n.divisors.card : ℝ) ^ 2) ≤ M_τ2 := by
    intro D₁ hD1A n hn
    have hnI := Finset.mem_Icc.mp hn
    have h3A_N : 3 * D₁ ≤ N := by
      have h1 : (D₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast hD1A : (D₁ : ℝ) ≤ (A : ℝ)).trans
          (hA_fl.trans (Real.rpow_le_rpow_of_exponent_le hNR1 hσ₁_half))
      have h64 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
        have hr := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h8 : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNR_pos]; norm_num
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) * 3 ≤ (N : ℝ) := by nlinarith only [h64, hsq]
      have h3 : ((3 * D₁ : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hn_N3 : (n : ℝ) ≤ (N : ℝ) ^ 3 := by
      have : n ≤ N * N ^ 2 := hnI.2.trans (Nat.mul_le_mul h3A_N (Nat.pow_le_pow_left hBN 2))
      have hcast : (n : ℝ) ≤ ((N * N ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith [show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 by ring]
    calc ((n.divisors.card : ℝ) ^ 2) ≤ C_2 * (n : ℝ) ^ (1 / 150000 : ℝ) := hdiv2 n hnI.1
      _ ≤ C_2 * ((N : ℝ) ^ 3) ^ (1 / 150000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_N3 (by norm_num)) hC2.le
      _ = M_τ2 := by
          dsimp [M_τ2]; rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNR_pos.le]; norm_num
  have hMτ4_ge1 : 1 ≤ M_τ4 := by
    dsimp [M_τ4]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ C_4m * (N : ℝ) ^ (1 / 50000 : ℝ) :=
          mul_le_mul hC4m_ge1 (Real.one_le_rpow hNR1 (by norm_num)) zero_le_one (by linarith)
  have hMτ4_bd : ∀ R₂ : ℕ, R₂ ≤ N → ∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)),
      (n.divisors.card : ℝ) ≤ M_τ4 := by
    intro R₂ hR2N n hn
    have hnI := Finset.mem_Icc.mp hn
    have hn_N5 : (n : ℝ) ≤ (N : ℝ) ^ 5 := by
      have hmax : max R₂ (N * B ^ 4) ≤ N ^ 5 := by
        refine max_le (hR2N.trans (Nat.le_self_pow (by omega) N)) ?_
        calc N * B ^ 4 ≤ N * N ^ 4 := Nat.mul_le_mul_left N (Nat.pow_le_pow_left hBN 4)
          _ = N ^ 5 := by ring
      exact_mod_cast hnI.2.trans hmax
    calc (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ C_4 * (n : ℝ) ^ (1 / 250000 : ℝ) := hdiv4 n hnI.1
      _ ≤ C_4m * ((N : ℝ) ^ 5) ^ (1 / 250000 : ℝ) :=
          mul_le_mul hC4_le (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_N5 (by norm_num))
            (by positivity) (by linarith)
      _ = M_τ4 := by
          dsimp [M_τ4]; rw [← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_mul hNR_pos.le]; norm_num
  have hRects_R : (Rects_card : ℝ) ≤ 900 * L ^ (2 * E_K + 2) := by
    have hlog2N : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L :=
      nat_log2_add_one_le_three_log hN1_nat (by rw [hLN]) (by linarith)
    have hc : (Rects_card : ℝ) ≤ ((100 * K ^ 2 * (Nat.log 2 N + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hRects_card
    refine hc.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc (100 : ℝ) * (K : ℝ) ^ 2 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2
        ≤ 100 * (L ^ E_K) ^ 2 * (3 * L) ^ 2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_hi 2) (by norm_num)
          · exact pow_le_pow_left₀ (by positivity) hlog2N 2
          · positivity
          · positivity
      _ = 900 * (L ^ (2 * E_K) * L ^ 2) := by rw [← pow_mul, mul_comm E_K 2]; ring
      _ = 900 * L ^ (2 * E_K + 2) := by rw [← pow_add]
  have hF0_sqrt_lo : L ^ (E_F0 / 2 - 1) ≤ (F₀ : ℝ) ^ (999 / 1000 : ℝ) := by
    have hF0_1 : (1 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast (show 1 ≤ F₀ by omega)
    have h1 : (F₀ : ℝ) ^ (1 / 2 : ℝ) ≤ (F₀ : ℝ) ^ (999 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hF0_1 (by norm_num)
    refine le_trans ?_ h1
    rw [← Real.sqrt_eq_rpow]
    apply sq_le_imp_le (by positivity) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    have h2 : 2 * (E_F0 / 2 - 1) + 1 ≤ E_F0 := by omega
    calc L ^ ((E_F0 / 2 - 1) * 2) = L ^ (2 * (E_F0 / 2 - 1)) := by rw [mul_comm]
      _ ≤ (1 / 2 : ℝ) * L ^ E_F0 := by
          have hp_pos : 0 < L ^ (2 * (E_F0 / 2 - 1)) := pow_pos hL_pos _
          have : L ^ (2 * (E_F0 / 2 - 1)) * 2 ≤ L ^ (2 * (E_F0 / 2 - 1)) * L := by
            nlinarith only [hL20, hp_pos]
          have hle_pow : L ^ (2 * (E_F0 / 2 - 1) + 1) ≤ L ^ E_F0 :=
            pow_le_pow_right₀ (by linarith) h2
          rw [pow_succ] at hle_pow
          linarith
      _ ≤ (F₀ : ℝ) := hF0_half
  exact ⟨hMτ1_bd, hMτ2_bd, hMτ4_ge1, hMτ4_bd, hRects_R, hF0_sqrt_lo⟩

/-! ### 5. Top-Level Two-Factor Band Dispersion Theorem -/

theorem two_factor_band_dispersion_bound
    (u v σ₁ σ₂ C_cost : ℝ) (J K_cost : ℕ)
    (hu_lo : 1087 / 2500 ≤ u) (huv : u < v) (hv_hi : v ≤ 1 / 2)
    (hσ₁_lo : 1 / 10 ≤ σ₁) (hσ₁_hi : σ₁ ≤ u - 4 / 1000)
    (hσ₂_lo : 1 / 50 ≤ σ₂) (hσ₂_hi : σ₂ ≤ 1 / 10)
    (hbudget : (5 / 2) * σ₂ + (1 / 2) * σ₁ + (5 / 4) * v ≤ 996 / 1000)
    (_hJ : 0 < J) (hC_cost : 0 < C_cost) :
    ∃ N₁ : ℕ, 64 ≤ N₁ ∧
      ∀ N : ℕ, N₁ ≤ N →
        let A := Nat.floor ((N : ℝ) ^ σ₁)
        let B := Nat.floor ((N : ℝ) ^ σ₂)
        let K_cut := Nat.floor ((Real.log (N : ℝ)) ^ 3)
        let S_mod := (Finset.Icc 1 (A * B)).filter
          (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
        ∀ w : ℕ → ℝ,
          Dyadic2k.RI.RealBilinearExpansion S_mod w A B J
            (C_cost * (Real.log (N : ℝ)) ^ K_cost) →
          |∑ d ∈ S_mod, w d * discN (bandPairs N K_cut u v) N d| ≤
            (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨e_div, he_div⟩ : ∃ n : ℕ, n = 2 ^ (2 * J + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨E_τ, hE_τ⟩ : ∃ n : ℕ, n = K_cost + e_div + 7 := ⟨_, rfl⟩
  obtain ⟨E_K, hE_K⟩ : ∃ n : ℕ, n = 2 * (K_cost + 2 * J * E_τ + 26) := ⟨_, rfl⟩
  obtain ⟨E_target, hE_target⟩ : ∃ n : ℕ, n = K_cost + 2 * E_K + 7 := ⟨_, rfl⟩
  obtain ⟨E_τ', hE_τ'⟩ : ∃ n : ℕ, n = 2 * E_target + 4 * J * E_τ + 36 := ⟨_, rfl⟩
  obtain ⟨E_F0, hE_F0⟩ : ∃ n : ℕ, n = 2 * E_τ' + 20 := ⟨_, rfl⟩
  obtain ⟨A_sw, hA_sw⟩ : ∃ n : ℕ, n = 3 * E_F0 + 20 := ⟨_, rfl⟩
  obtain ⟨E_ov1, hE_ov1⟩ : ∃ n : ℕ, n = K_cost + 2 * E_K + 2 * J * E_τ + 11 := ⟨_, rfl⟩
  obtain ⟨E_pow_R2, hE_pow_R2⟩ :
    ∃ n : ℕ, n = 4 * J * E_τ + E_τ' + 2 * E_K + 15 + 2 * E_target := ⟨_, rfl⟩
  have h4JE : 4 * J * E_τ = 2 * (2 * J * E_τ) := by ring
  have hAsw_pos : 0 < A_sw := by omega
  obtain ⟨C_τ_R1, hCτR1, hRange1_bd⟩ := range1_weighted_discN_rect_bound 1
  obtain ⟨C_dyad, hCdyad, hDyad_bd⟩ := two_factor_dyadic_block_sq_bound 400000
  obtain ⟨M_sw, Y₀_sw, hMsw_pos, _hY0_16, hSW_bd⟩ :=
    SwitchSqrt.prime_char_sum_sw (A_sw : ℝ) ((E_F0 + 1 : ℕ) : ℝ)
      (by exact_mod_cast hAsw_pos) (by positivity)
  obtain ⟨C_1, hC1, hdiv1⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow 1 (ε := (1 / 150000 : ℝ)) (by norm_num)
  obtain ⟨C_2, hC2, hdiv2⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow 2 (ε := (1 / 150000 : ℝ)) (by norm_num)
  obtain ⟨C_4, _hC4, hdiv4⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow 1 (ε := (1 / 250000 : ℝ)) (by norm_num)
  obtain ⟨C_4m, hC4m_def⟩ : ∃ x : ℝ, x = max 1 C_4 := ⟨_, rfl⟩
  have hC4m_ge1 : 1 ≤ C_4m := by rw [hC4m_def]; exact le_max_left _ _
  have hC4_le : C_4 ≤ C_4m := by rw [hC4m_def]; exact le_max_right _ _
  obtain ⟨N_geom, hNgeom64, hGeom⟩ := rect_side_conditions hu_lo huv hv_hi
    hσ₁_lo hσ₁_hi hσ₂_lo hσ₂_hi (E_K := E_K) (E_F0 := E_F0) (by omega) (by omega)
  obtain ⟨N_p1, hNp1⟩ := eventually_log_pow_le_rpow (E_ov1 + 4)
    (c := (1 / 12 : ℝ) / (C_cost * 900 * C_τ_R1 * 16 * 120)) (δ := 5 / 100)
    (by positivity) (by norm_num)
  obtain ⟨c_t, hct_def⟩ : ∃ x : ℝ, x = 1 / (10800 * C_cost) := ⟨_, rfl⟩
  have hct_pos : 0 < c_t := by rw [hct_def]; positivity
  obtain ⟨C_sum, hCsum_def⟩ : ∃ x : ℝ, x = 1 + C_1 + C_1 ^ 3 + C_2 + C_4m ^ 4 := ⟨_, rfl⟩
  have hCsum_pos : 0 < C_sum := by
    rw [hCsum_def]
    have : 0 ≤ C_4m ^ 4 := by positivity
    positivity
  obtain ⟨N_p2, hNp2⟩ := eventually_log_pow_le_rpow E_pow_R2
    (c := (c_t ^ 2 / 4) / (C_dyad * (10 ^ 10 : ℝ) * C_sum)) (δ := 1 / 1000)
    (by positivity) (by norm_num)
  obtain ⟨L_big, hLbig_def⟩ : ∃ x : ℝ, x = max 20
    (max ((3 : ℝ) ^ (E_F0 + 1))
      (max (48 * C_cost * (2 : ℝ) ^ e_div)
        (max (4000000 * C_cost)
          (max (12 * C_cost * 900 * C_τ_R1 * 16 *
                  (2 * (3 : ℝ) ^ A_sw * M_sw + 24))
            ((4 * C_dyad * (10 ^ 10 : ℝ) *
                ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 + 1)) / c_t ^ 2))))) := ⟨_, rfl⟩
  obtain ⟨N_Lbig, hNLbig_def⟩ : ∃ n : ℕ, n = Nat.ceil (Real.exp L_big) + 1 := ⟨_, rfl⟩
  obtain ⟨N_Ysw, hNYsw⟩ := eventually_log_pow_le_rpow 0
    (c := 1 / (2 * (Y₀_sw : ℝ) + 4)) (δ := 1 / 3) (by positivity) (by norm_num)
  refine ⟨max N_geom (max N_p1 (max N_p2 (max N_Lbig N_Ysw))),
    hNgeom64.trans (le_max_left _ _), ?_⟩
  intro N hN A B K_cut S_mod w hexp
  have hN_g : N_geom ≤ N := (le_max_left _ _).trans hN
  have hN_1 : N_p1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_2 : N_p2 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_L : N_Lbig ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_Y : N_Ysw ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN64 : 64 ≤ N := hNgeom64.trans hN_g
  have hN1_nat : 1 ≤ N := by omega
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨L, hLN⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hLN] at hexp ⊢
  have hL_ge_big : L_big ≤ L := by
    rw [hLN]
    have h1 : Real.exp L_big ≤ (N : ℝ) := by
      rw [hNLbig_def] at hN_L
      have : (Nat.ceil (Real.exp L_big) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_L
      linarith [Nat.le_ceil (Real.exp L_big)]
    rw [← Real.log_exp L_big]
    exact Real.log_le_log (Real.exp_pos L_big) h1
  rw [hLbig_def] at hL_ge_big
  have hL20 : 20 ≤ L := (le_max_left _ _).trans hL_ge_big
  have hL10 : 10 ≤ L := by linarith only [hL20]
  have hL1 : 1 ≤ L := by linarith only [hL20]
  have hL_pos : 0 < L := by linarith only [hL20]
  have hL_3pow : (3 : ℝ) ^ (E_F0 + 1) ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_big
  have hL_c1 : 48 * C_cost * (2 : ℝ) ^ e_div ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge_big
  have hL_c2 : 4000000 * C_cost ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hL_ge_big
  have hL_c3 : 12 * C_cost * 900 * C_τ_R1 * 16 *
      (2 * (3 : ℝ) ^ A_sw * M_sw + 24) ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL_ge_big
  have hL_c4 : (4 * C_dyad * (10 ^ 10 : ℝ) *
      ((3 : ℝ) ^ (2 * A_sw) * M_sw ^ 2 + 1)) / c_t ^ 2 ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL_ge_big
  have hY0_N13 : (2 * (Y₀_sw : ℝ) + 4) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hp := hNYsw N hN_Y
    simp only [pow_zero] at hp
    have hpos : (0 : ℝ) < 2 * (Y₀_sw : ℝ) + 4 := by positivity
    have hm := mul_le_mul_of_nonneg_left hp hpos.le
    have hcancel : (2 * (Y₀_sw : ℝ) + 4) * (1 / (2 * (Y₀_sw : ℝ) + 4) * (N : ℝ) ^ (1 / 3 : ℝ)) =
        (N : ℝ) ^ (1 / 3 : ℝ) := by field_simp [hpos.ne']
    linarith only [hm, hcancel]
  have hGeomN := hGeom N hN_g
  dsimp only at hGeomN
  rw [← hLN] at hGeomN
  let D₀ : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))
  let K : ℕ := Nat.floor (L ^ E_K)
  let F₀ : ℕ := Nat.floor (L ^ E_F0)
  obtain ⟨hK8, hKcut1, hKcut_K, h8K_Rmin, hRgap, hRmax_sq,
    hD0_1, hB_1, hAB_N, hF0_2, hF0_D0B, h2F0_D01, hK_half, hF0_half, hRectProps⟩ := hGeomN
  have hKcut_eq : K_cut = Nat.floor (L ^ 3) := by dsimp [K_cut]; rw [← hLN]
  rw [← hKcut_eq] at hKcut1 hKcut_K hRectProps
  have hS_sub_N : S_mod ⊆ Finset.Icc 1 N :=
    (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right hAB_N)
  let T_band := bandPairs N K_cut u v
  have hT_ord : ∀ vp ∈ T_band, vp.1.Prime ∧ vp.2.Prime ∧ vp.1 < vp.2 ∧ vp.1 * vp.2 < N := by
    intro vp hvp
    obtain ⟨_, hp1, hp2, hlt, _, hprod⟩ := Finset.mem_filter.mp hvp
    exact ⟨hp1, hp2, hlt, hprod⟩
  have hLτ_ge1 : 1 ≤ L ^ E_τ := one_le_pow₀ hL1
  have hA_fl : (A : ℝ) ≤ (N : ℝ) ^ σ₁ := Nat.floor_le (Real.rpow_nonneg hNR_pos.le _)
  have hB_fl : (B : ℝ) ≤ (N : ℝ) ^ σ₂ := Nat.floor_le (Real.rpow_nonneg hNR_pos.le _)
  have hD0_fl : (D₀ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hNR_pos.le _)
  have hK_fl : (K : ℝ) ≤ L ^ E_K := Nat.floor_le (pow_nonneg hL_pos.le _)
  have hF0_fl : (F₀ : ℝ) ≤ L ^ E_F0 := Nat.floor_le (pow_nonneg hL_pos.le _)
  obtain ⟨M_idx, v_wt, α_tr, β_tr, hv_cost, hαβ_tr_bd, hαβ_tr_supp, hprune_bd⟩ :=
    high_divisor_pruning_expansion hN1_nat (by positivity) hLτ_ge1 hS_sub_N hexp hT_ord
  rw [← hLN, ← he_div] at hprune_bd
  have hQ1_quarter := quarter1_prune_le hL20 hC_cost hE_τ hL_c1 hprune_bd
  obtain ⟨Rects, E_rem, hRects_card, hErem_sub, hErem_card, hRects_spec, hdisc_split⟩ :=
    bandPairs_rect_dissection N K_cut K u v hN64 hK8 hKcut1 hKcut_K h8K_Rmin hRgap hRmax_sq
  obtain ⟨M_box, hMbox_def⟩ : ∃ x : ℝ, x = (L ^ E_τ) ^ J := ⟨_, rfl⟩
  have hMbox_eq : M_box = L ^ (J * E_τ) := by rw [hMbox_def, ← pow_mul, mul_comm]
  have hMbox_ge1 : 1 ≤ M_box := by rw [hMbox_eq]; exact one_le_pow₀ hL1
  have hMbox_nn : 0 ≤ M_box := by linarith only [hMbox_ge1]
  have hαβ_Mbox : ∀ (i : Fin M_idx) (n : ℕ), |α_tr i n| ≤ M_box ∧ |β_tr i n| ≤ M_box := by
    intro i n; rw [hMbox_def]; exact hαβ_tr_bd i n
  have hw_tr_bd : ∀ d ∈ S_mod,
      |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)| ≤
        ((C_cost * L ^ K_cost) * M_box ^ 2) * ((d.divisors.card : ℝ) ^ 1) :=
    fun d _ => w_tr_pointwise_le hMbox_nn hv_cost hαβ_Mbox d
  have hQ2_quarter := quarter2_erem_le hN1_nat hL20 hLN hC_cost hE_K hMbox_eq hK8 hK_half hL_c2
    hS_sub_N hw_tr_bd (fun vp hvp => hT_ord vp (hErem_sub hvp)) hErem_card
  let M_τ1 : ℝ := C_1 * (N : ℝ) ^ (1 / 50000 : ℝ)
  let M_τ2 : ℝ := C_2 * (N : ℝ) ^ (1 / 50000 : ℝ)
  let M_τ4 : ℝ := C_4m * (N : ℝ) ^ (1 / 50000 : ℝ)
  obtain ⟨hMτ1_bd, hMτ2_bd, hMτ4_ge1, hMτ4_bd, hRects_R, hF0_sqrt_lo⟩ :=
    divisor_and_rect_prep (A := A) (B := B) (K := K) (F₀ := F₀) (E_K := E_K) (E_F0 := E_F0)
      (σ₁ := σ₁) (σ₂ := σ₂) hN64 hL20 hLN
      (by linarith only [hσ₁_hi, huv, hv_hi]) (by linarith only [hσ₂_hi])
      hA_fl hB_fl
      hC1 hC2 hC4m_ge1 hC4_le hdiv1 hdiv2 hdiv4
      (by omega) hF0_2 hF0_half hK_fl hRects_card
  have hp1_N : L ^ (E_ov1 + 4) ≤
      ((1 / 12 : ℝ) / (C_cost * 900 * C_τ_R1 * 16 * 120)) * (N : ℝ) ^ (5 / 100 : ℝ) := by
    rw [hLN]; exact hNp1 N hN_1
  have hp2_N : L ^ E_pow_R2 ≤
      ((c_t ^ 2 / 4) / (C_dyad * (10 ^ 10 : ℝ) * C_sum)) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
    rw [hLN]; exact hNp2 N hN_2
  refine rects_final_assembly hL_pos hC_cost hv_cost hRects_R hdisc_split hQ1_quarter hQ2_quarter ?_
  intro rect hrect i
  set R₁ := rect.1.1
  set R₂ := rect.1.2
  set Q₁ := rect.2.1
  set Q₂ := rect.2.2
  obtain ⟨hR1_lo, hR, hR2_hi, hLR_lo, hLR_hi, hLR_2,
    hQ1_lo, hQ, hQ2_hi, hLQ_lo, hLQ_hi, hLQ_2⟩ := hRects_spec rect hrect
  obtain ⟨_hR1_pos, hR2_2R1, hQ2_2Q1, _hR1_Nu_half, hR2_Nu, hR2_Nv, hQ2_1u, hR2Q2_N, _hLRLQ_N,
    hM0_lt_Q1, hM0_lt_R1sq, hN_lt_R1cube, h6A_lt_R1, hB_lt_R1, hlogR2, hlogQ2, hWosc_bd, hH_lt⟩ :=
    hRectProps R₁ R₂ Q₁ Q₂ hR1_lo hR hR2_hi hLR_lo hLR_hi hLR_2
      hQ1_lo hQ hQ2_hi hLQ_lo hLQ_hi hLQ_2
  let F_rect : ℕ → ℝ := fun d =>
    discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N d
  have hsplit_box := single_box_split_range1_dyadic N A B D₀ (α_tr i) (β_tr i) F_rect M_box
    hD0_1 hMbox_nn (fun n => (hαβ_Mbox i n).1) (fun n => (hαβ_Mbox i n).2)
    (fun n => (hαβ_tr_supp i n).1) (fun n => (hαβ_tr_supp i n).2)
  refine hsplit_box.trans ?_
  have hquarter_split :
      (1 / (2 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) =
      (1 / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) +
      (1 / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) := by ring
  rw [hquarter_split]
  refine add_le_add ?_ ?_
  · -- Range 1 on `(rect, i)`:
    let M₀ := D₀ * B
    have hM0_1 : 1 ≤ M₀ := Nat.mul_pos hD0_1 hB_1
    have hM0_rpow : (M₀ : ℝ) ≤ (N : ℝ) ^ (13 / 30 : ℝ) := by
      dsimp [M₀]; push_cast
      calc (D₀ : ℝ) * (B : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ σ₂ :=
            mul_le_mul hD0_fl hB_fl (Nat.cast_nonneg _) (Real.rpow_nonneg hNR_pos.le _)
        _ = (N : ℝ) ^ (1 / 3 + σ₂) := (Real.rpow_add hNR_pos _ _).symm
        _ ≤ (N : ℝ) ^ (13 / 30 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith only [hσ₂_hi])
    have hM0_N : M₀ ≤ N := by
      have : (M₀ : ℝ) ≤ (N : ℝ) :=
        hM0_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num : (13 / 30 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
      exact_mod_cast this
    have hQ2_N13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (Q₂ : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (R₂ : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith only [hu_lo] : (1 / 3 : ℝ) ≤ u)).trans hR2_Nu
      exact h1.trans (by exact_mod_cast ((le_max_left _ _).trans hQ1_lo).trans hQ.le)
    have hsw_Q := sw_scaled_bound hL20 hMsw_pos hL_3pow hY0_N13
      hF0_fl hSW_bd hQ2_N13 hQ.le hQ2_2Q1 hlogQ2
    have hr1_raw := hRange1_bd N M₀ F₀ R₁ R₂ Q₁ Q₂
      ((3 : ℝ) ^ A_sw * M_sw * (Q₂ : ℝ) / L ^ A_sw)
      hF0_2 hF0_D0B hR hQ hM0_lt_Q1 hM0_lt_R1sq (by positivity) hsw_Q
    have hr1_pow1 :
        ∑ m ∈ (Finset.Icc 1 M₀).filter (fun m => Odd m ∧ Nat.Coprime m N),
          (m.divisors.card : ℝ) * |F_rect m| =
        ∑ m ∈ (Finset.Icc 1 M₀).filter (fun m => Odd m ∧ Nat.Coprime m N),
          ((m.divisors.card : ℝ) ^ 1) * |F_rect m| := by
      apply Finset.sum_congr rfl; intro m _; rw [pow_one]
    rw [hr1_pow1]
    have hr1_simp := hr1_raw.trans (range1_rect_term_simplified
      (E_F0 := E_F0) (A_sw := A_sw) (F₀ := F₀) (R₁ := R₁) (R₂ := R₂) (Q₁ := Q₁) (Q₂ := Q₂)
      hN64 hL10 hLN
      hCτR1 hMsw_pos hM0_1 hM0_N hM0_rpow hF0_fl hF0_sqrt_lo
      hR hQ
      (hR2_Nv.trans (Real.rpow_le_rpow_of_exponent_le hNR1 hv_hi))
      (hQ2_1u.trans (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith only [hu_lo])))
      hR2Q2_N)
    exact per_rect_range1_closing hN1_nat hL20 hC_cost hCτR1 hMsw_pos
      (by omega) (by omega) (by omega) hMbox_eq hL_c3 hp1_N hr1_simp
  · -- Range 2 on `(rect, i)`:
    let J_dyad := (Finset.range (Nat.log 2 A + 1)).filter (fun j => 2 ^ j * (D₀ + 1) ≤ A)
    let S_B := (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
    have hper_j_dyad : ∀ j ∈ J_dyad,
        let D₁ := 2 ^ j * (D₀ + 1)
        let S₁_dyad := (Finset.Icc D₁ (2 * D₁)).filter
          (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
        (∑ d₁ ∈ S₁_dyad,
          |α_tr i d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β_tr i d₂ * F_rect (d₁ * d₂)|) ≤
        c_t * (N : ℝ) / L ^ E_target := by
      intro j hj D₁ S₁_dyad
      have hjA : D₁ ≤ A := (Finset.mem_filter.mp hj).2
      have hD1_ge : D₀ + 1 ≤ D₁ := Nat.le_mul_of_pos_left (D₀ + 1) Nat.one_le_two_pow
      have hD1_4 : 4 ≤ D₁ := by omega
      have h6D1_R1 : 6 * D₁ < R₁ := (Nat.mul_le_mul_left 6 hjA).trans_lt h6A_lt_R1
      have h2F0_D1 : 2 * F₀ ≤ D₁ := h2F0_D01.trans hD1_ge
      have hR2_Q1 : R₂ ≤ Q₁ := (le_max_left _ _).trans hQ1_lo
      let X_scale : ℝ := (N : ℝ) ^ (1 / 20000 : ℝ)
      let W_osc : ℝ := 24 * (K_cut : ℝ) * (K : ℝ)
      let Hfn : ℕ → ℕ := fun m_L =>
        Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale)
      have hX_ge1 : 1 ≤ X_scale := Real.one_le_rpow hNR1 (by norm_num)
      have hW_ge1 : 1 ≤ W_osc := by
        dsimp [W_osc]
        have h1 : (1 : ℝ) ≤ (K_cut : ℝ) := by exact_mod_cast hKcut1
        have h2 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
        nlinarith only [h1, h2]
      have hLτ'_ge1 : 1 ≤ L ^ E_τ' := one_le_pow₀ hL1
      have hR2_N13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (R₂ : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith only [hu_lo] : (1 / 3 : ℝ) ≤ u)).trans hR2_Nu
      have hsw_R := sw_scaled_bound hL20 hMsw_pos hL_3pow hY0_N13
        hF0_fl hSW_bd hR2_N13 hR.le hR2_2R1 hlogR2
      have hR2_leN : R₂ ≤ N := by
        have : (R₂ : ℝ) ≤ (N : ℝ) :=
          hR2_Nv.trans ((Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith only [hv_hi] : v ≤ 1)).trans (by rw [Real.rpow_one]))
        exact_mod_cast this
      have hdyad_sq := hDyad_bd N R₁ R₂ Q₁ Q₂ D₁ B F₀ S_B Hfn (α_tr i) (β_tr i)
        M_box (L ^ E_τ') M_τ1 M_τ2 M_τ4
        ((3 : ℝ) ^ A_sw * M_sw * (R₂ : ℝ) / L ^ A_sw)
        X_scale W_osc
        hN1_nat hN_lt_R1cube hD1_4 hB_1 h6D1_R1 hB_lt_R1
        hR hR2_2R1 hLR_2 hR2_Q1 hQ hLQ_2
        hF0_2 h2F0_D1 (by positivity) hX_ge1 hW_ge1 hLτ'_ge1
        hMbox_nn
        (fun d₁ _ => (hαβ_Mbox i d₁).1)
        (fun d₂ _ => (hαβ_Mbox i d₂).2)
        Finset.Subset.rfl
        (by dsimp [M_τ1]; positivity) hMτ1_bd
        (by dsimp [M_τ2]; positivity) (hMτ2_bd D₁ hjA)
        hMτ4_ge1 (hMτ4_bd R₂ hR2_leN)
        (fun m_L hmL => ⟨rfl, hH_lt D₁ hjA m_L hmL⟩)
        hWosc_bd hsw_R
      have hD1_rpow : (D₁ : ℝ) ≤ (N : ℝ) ^ σ₁ :=
        (by exact_mod_cast hjA : (D₁ : ℝ) ≤ (A : ℝ)).trans hA_fl
      have hKc_hi : (K_cut : ℝ) ≤ L ^ 3 := by
        rw [hKcut_eq]; exact Nat.floor_le (pow_nonneg hL_pos.le 3)
      have hsimp := range2_dyadic_sq_simplified
        (R₁ := R₁) (R₂ := R₂) (Q₁ := Q₁) (Q₂ := Q₂) (D₁ := D₁) (B := B)
        (F₀ := F₀) (K_cut := K_cut) (K := K) (E_K := E_K) (E_F0 := E_F0) (A_sw := A_sw)
        hN64 hL10 hLN
        hu_lo huv hv_hi hσ₁_hi hσ₂_hi hbudget
        hCdyad hMbox_ge1 hLτ'_ge1 hC1 hC2 hC4m_ge1 hMsw_pos
        hD1_4 hD1_rpow hB_1 hB_fl
        hR hQ hR2_Nv hQ2_1u hR2Q2_N
        hF0_half hF0_fl
        hKc_hi hK_fl
      rw [← hCsum_def] at hsimp
      exact per_dyadic_range2_closing hN1_nat hL20 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        hCdyad hMsw_pos hCsum_pos hct_pos hMbox_eq hE_pow_R2
        (by omega) (by omega) (by omega) hL_c4 hp2_N (hdyad_sq.trans hsimp)
    have hJcard : (J_dyad.card : ℝ) ≤ 3 * L := by
      have hAN : A ≤ N := (Nat.le_mul_of_pos_right A hB_1).trans hAB_N
      by_cases hA0 : A = 0
      · have : J_dyad = ∅ := by
          ext j; simp [J_dyad, hA0]
        rw [this, Finset.card_empty]; push_cast; linarith only [hL_pos]
      · have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA0
        have hlogA : Real.log (A : ℝ) ≤ L := by
          rw [hLN]; exact Real.log_le_log (by exact_mod_cast hA1) (by exact_mod_cast hAN)
        have h1 : (J_dyad.card : ℝ) ≤ ((Nat.log 2 A + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        exact h1.trans (nat_log2_add_one_le_three_log hA1 hlogA hL1)
    calc (∑ j ∈ J_dyad,
            let D₁ := 2 ^ j * (D₀ + 1)
            let S₁_dyad := (Finset.Icc D₁ (2 * D₁)).filter
              (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
            ∑ d₁ ∈ S₁_dyad,
              |α_tr i d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β_tr i d₂ * F_rect (d₁ * d₂)|)
        ≤ ∑ _j ∈ J_dyad, (c_t * (N : ℝ) / L ^ E_target) := Finset.sum_le_sum hper_j_dyad
      _ ≤ (3 * L) * (c_t * (N : ℝ) / L ^ E_target) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hJcard (by positivity)
      _ = (1 / (4 * (C_cost * L ^ K_cost) * (900 * L ^ (2 * E_K + 2)))) * ((N : ℝ) / L ^ 4) := by
          rw [hct_def, hE_target]
          have hp : L ^ (K_cost + 2 * E_K + 7) = L * L ^ K_cost * L ^ (2 * E_K + 2) * L ^ 4 := by
            simp only [← pow_succ', ← pow_add]; congr 1; omega
          rw [hp]
          field_simp [hL_pos.ne', hC_cost.ne']; ring

end WeakChen17693

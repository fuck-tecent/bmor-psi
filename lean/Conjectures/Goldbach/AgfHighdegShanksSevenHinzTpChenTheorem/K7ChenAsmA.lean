import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve3
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BoxSW
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenDefs
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenSieveCore
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7TargetReduction

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen (Zneg2ChenAssembly)
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Chen weighted sieve assembly on `boxW w` in `𝓞 K7`:
1. Term 1 Rosser-Iwaniec lower bound (`chen_term1_lower`).
2. Term 2 switched Rosser-Iwaniec + Mertens bucketing upper bound (`chen_term2_upper`).
3. Term 3 rescaled-box bilinear total upper bound (`chen_bilin_total_upper`) and sieve upper bound (`chen_term3_upper`).
4. Main balanced totally-positive Chen theorem (`balancedChen_of_bv`). -/

namespace Shanks7

open NumberField Filter Topology Finset BigOperators CMGold
open scoped Classical

noncomputable section

/-- Exact type of `shanks_bv_boxW_prime_count` from `K7BombieriVinogradov`. -/
def BVBoxWPrimeCountProp : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ w : 𝓞 K7, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.sqrt (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ B →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          C * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ A

/-- Exact type of `shanks_bv_chen_bilinear` from `K7BombieriVinogradov`. -/
def BVChenBilinearProp : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ w : 𝓞 K7, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.sqrt (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ B →
      ∀ z y : ℕ, (CMGold.nrm w : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) →
        (y : ℝ) ≤ (CMGold.nrm w : ℝ) ^ (9 / 10 : ℝ) →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((chenPairs w z y).filter (fun t => d ∣ w - t.2)).card : ℝ) -
            ((chenPairs w z y).card : ℝ) / (kPhi d : ℝ)| ≤
          C * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ A

/-! ### Part 1: Scale transfer between `X = boxWX w` and `N(w)` for Bombieri-Vinogradov -/

lemma bv_scale_transfer {X N_w : ℕ} {B_bv C_bv D : ℝ}
    (hBbv : 0 < B_bv) (hCbv : 0 ≤ C_bv)
    (hX9 : 9 ≤ X) (hX_le_Nw : X ≤ N_w) (hNw_le_9X : N_w ≤ 9 * X)
    (hDeq : D = Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (B_bv + 10))
    (h2B : (2 : ℝ) ^ B_bv ≤ (Real.log (X : ℝ)) ^ (10 : ℝ)) :
    (⌊D⌋₊ : ℝ) ≤ Real.sqrt (N_w : ℝ) / (Real.log (N_w : ℝ)) ^ B_bv ∧
    C_bv * (N_w : ℝ) / (Real.log (N_w : ℝ)) ^ (20 : ℝ) ≤
      (9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hNw_pos : (0 : ℝ) < (N_w : ℝ) := by exact_mod_cast (by omega : 0 < N_w)
  have hX_le_r : (X : ℝ) ≤ (N_w : ℝ) := by exact_mod_cast hX_le_Nw
  have hNw_le_r : (N_w : ℝ) ≤ 9 * (X : ℝ) := by exact_mod_cast hNw_le_9X
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have he : Real.exp 1 ≤ (X : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h9 : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX9
      linarith only [h1, h9]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlogX_ge1
  have hlogNw_ge : Real.log (X : ℝ) ≤ Real.log (N_w : ℝ) := Real.log_le_log hX_pos hX_le_r
  have hlogNw_pos : 0 < Real.log (N_w : ℝ) := lt_of_lt_of_le hlogX_pos hlogNw_ge
  have hlogNw_le : Real.log (N_w : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hsq : (N_w : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have h9 : (9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX9
      nlinarith only [hNw_le_r, h9]
    have h := Real.log_le_log hNw_pos hsq
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hD_nn : 0 ≤ D := by
    rw [hDeq]; exact div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlogX_pos.le _)
  refine ⟨?_, ?_⟩
  · refine (Nat.floor_le hD_nn).trans ?_
    rw [hDeq]
    have hpow_le : (Real.log (N_w : ℝ)) ^ B_bv ≤ (Real.log (X : ℝ)) ^ (B_bv + 10) := by
      calc (Real.log (N_w : ℝ)) ^ B_bv
          ≤ (2 * Real.log (X : ℝ)) ^ B_bv :=
            Real.rpow_le_rpow hlogNw_pos.le hlogNw_le hBbv.le
        _ = (2 : ℝ) ^ B_bv * (Real.log (X : ℝ)) ^ B_bv :=
            Real.mul_rpow (by norm_num) hlogX_pos.le
        _ ≤ (Real.log (X : ℝ)) ^ (10 : ℝ) * (Real.log (X : ℝ)) ^ B_bv :=
            mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hlogX_pos.le _)
        _ = (Real.log (X : ℝ)) ^ (B_bv + 10) := by
            rw [← Real.rpow_add hlogX_pos, add_comm]
    exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hX_le_r)
      (Real.rpow_pos_of_pos hlogNw_pos _) hpow_le
  · have hnum : C_bv * (N_w : ℝ) ≤ (9 * C_bv) * (X : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hNw_le_r hCbv
      linarith only [h]
    have hden : (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ (Real.log (N_w : ℝ)) ^ (20 : ℝ) :=
      Real.rpow_le_rpow hlogX_pos.le hlogNw_ge (by norm_num)
    exact div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hlogX_pos _) hden

/-! ### Part 2: Term 1 Lower Bound and Term 2 Upper Bound -/

/-- Term 1 lower bound on `boxWPrimes w`. -/
lemma chen_term1_lower (hbv1 : BVBoxWPrimeCountProp) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N : ℕ, 1000000000 ≤ N ∧ ∀ w : 𝓞 K7,
      IsBalancedTP w → N ≤ CMGold.nrm w →
      let X : ℕ := boxWX w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let S1 := ((boxWPrimes w).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
      ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
          C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ (S1 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := shanks_linear_sieve_lower
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := hbv1 20 (by norm_num)
  let B₁ : ℝ := B_bv + 10
  have hB₁ : 1 ≤ B₁ := by dsimp only [B₁]; linarith only [hBbv]
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics B₁ hB₁
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ B_bv ≤ (Real.log x) ^ (10 : ℝ) ∧
      Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10000 := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds (Cs * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    rw [mul_zero] at h2
    filter_upwards [h1.eventually (eventually_ge_atTop ((2 : ℝ) ^ B_bv)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hx1 hx2
    exact ⟨hx1, hx2.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_req : ℕ := max 1000000000 (9 * max N₀ (⌈X1⌉₊ + 1))
  refine ⟨9 * C_bv, by positivity, N_req, le_max_left _ _, fun w hw_bal hw_ge => ?_⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w := le_trans (le_max_left _ _) hw_ge
  obtain ⟨hX_1e7, hX_le_Xt, hXt_mar, h7Xt, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₁
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_max_right 1000000000 _) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', _, _, _, _, _, _, _, _, _, _, hExp2, _, _, hD_ge1, _,
    _, hz'_le_D, _, _, hs1_ge, hs1_le, _, _, hlogz_ge, _, _, _, hlogDy, _⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hw0 : w ≠ 0 := (nrm_pos_iff w).1 (by omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨h2B_le, hCs_small⟩ := hX1 (X : ℝ) hX_ge_X1
  have hz_le_D : (z : ℝ) ≤ D := le_trans (by exact_mod_cast hz_lt_z'.le) hz'_le_D
  have hlow := hsieve (boxWPrimes w) (fun p => w - p) (chenSiftPrimes w z)
    ((boxWPrimes w).card : ℝ) D (z : ℝ)
    (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 ≤ z)) hz_le_D
    (fun p hp => by
      rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, _⟩
      exact ⟨hpp, nrm_prime_ge_three hpp.2, by exact_mod_cast hlt.le⟩)
  obtain ⟨hQ_le_bv, herr_tr⟩ := bv_scale_transfer hBbv hCbv.le (by omega) (by omega) hnw_le_9X rfl h2B_le
  have hrem_le : ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter
        (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z),
        |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
          ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
      (9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
    have hsub : (kPrimaryBall ⌊D⌋₊).filter
          (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z) ⊆
        (kPrimaryBall ⌊D⌋₊).filter (fun d => IsCoprime w d) := fun d hd => by
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hpf⟩
      exact Finset.mem_filter.2 ⟨hdb, isCoprime_of_sift_factors hw0 (mem_kPrimaryBall.1 hdb).1 hpf⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
      ((hbv w hw_bal (by omega) ⌊D⌋₊ hD_ge1 hQ_le_bv).trans herr_tr)
  set s₁ := Real.log D / Real.log (z : ℝ)
  have hf_eq : sievef s₁ = sieveConst * Real.log (s₁ - 1) / s₁ :=
    sievef_Icc_two_four (by linarith only [hs1_ge]) hs1_le
  have hlog_s1 : Real.log 3 - 1 / 10000 ≤ Real.log (s₁ - 1) := by
    have h1 : Real.log 3 - Real.log (s₁ - 1) ≤ 1 / 10000 := by
      rw [← Real.log_div (by norm_num) (by linarith only [hs1_ge])]
      have ha := Real.log_le_sub_one_of_pos
        (div_pos (by norm_num : (0 : ℝ) < 3) (by linarith only [hs1_ge] : 0 < s₁ - 1))
      have hb : 3 / (s₁ - 1) - 1 ≤ 1 / 10000 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hs1_ge])]
        linarith only [hs1_ge]
      linarith only [ha, hb]
    linarith only [h1]
  have hf_ge : (sieveConst / 8) * (Real.log 9 - 2 / 10000) ≤ sievef s₁ := by
    rw [hf_eq]
    have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hsC_pos : 0 < sieveConst := by linarith only [sieveConst_bounds.1]
    have hlog_nn : 0 ≤ Real.log (s₁ - 1) := Real.log_nonneg (by linarith only [hs1_ge])
    have hdiv_ge : sieveConst * Real.log (s₁ - 1) / 4 ≤ sieveConst * Real.log (s₁ - 1) / s₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hsC_pos.le hlog_nn) (by linarith only [hs1_ge]) hs1_le
    have h1 := mul_le_mul_of_nonneg_left hlog_s1 (div_nonneg hsC_pos.le (by norm_num : (0 : ℝ) ≤ 4))
    have hrew1 : sieveConst / 4 * Real.log (s₁ - 1) = sieveConst * Real.log (s₁ - 1) / 4 := by ring
    have hrew2 : sieveConst / 4 * (Real.log 3 - 1 / 10000) =
        (sieveConst / 8) * (2 * Real.log 3 - 2 / 10000) := by ring
    rw [hlog9]; linarith only [hdiv_ge, h1, hrew1, hrew2]
  have herr_le : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁ ≤
      (sieveConst / 8) * (8 / 10000) := by
    have hD_ge_Dy : Real.log (X : ℝ) / 8 ≤ Real.log D := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have h1 : D / (y : ℝ) ≤ D :=
        div_le_self (by linarith only [hz_le_D, (by exact_mod_cast (by omega : 0 ≤ z) : (0 : ℝ) ≤ z)]) hy1
      exact hlogDy.trans (Real.log_le_log
        (div_pos (by linarith only [hz_le_D, (by exact_mod_cast (by omega : 0 < z) : (0 : ℝ) < z)])
          (by linarith only [hy1])) h1)
    have hrpow_le : (Real.log D) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hD_ge_Dy, hlogX_pos]), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge_Dy (by norm_num))
    have hHm_le1 : sieveHMinus s₁ ≤ 1 := by
      unfold sieveHMinus; rw [Real.exp_le_one_iff]; linarith only [hs1_ge]
    have h1 : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁ ≤
        Cs * (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hrpow_le (by linarith only [hCs] : 0 ≤ Cs)
      have hb := mul_le_mul_of_nonneg_left hHm_le1
        (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
          (Real.rpow_nonneg (by linarith only [hD_ge_Dy, hlogX_pos] : 0 ≤ Real.log D) (-(1 / 10 : ℝ))))
      linarith only [ha, hb]
    have hsc3 := sieveConst_bounds.1
    linarith only [h1, hCs_small, hsc3]
  have hV_nn : 0 ≤ chenV w z := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, _⟩
    have h3 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_three hpp.2
    have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    linarith only [h1]
  have hmain_ge : ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) ≤
      ((boxWPrimes w).card : ℝ) * chenV w z *
        (sievef s₁ - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hV_nn)
    have hsc_pos : 0 ≤ sieveConst / 8 := by linarith only [sieveConst_bounds.1]
    nlinarith only [hf_ge, herr_le, hsc_pos]
  change ((boxWPrimes w).card : ℝ) * chenV w z * ((sieveConst / 8) * (Real.log 9 - 1 / 1000)) -
      (9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) ≤ _
  change ((boxWPrimes w).card : ℝ) * chenV w z *
        (sievef s₁ - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s₁) -
      ∑ d ∈ (kPrimaryBall ⌊D⌋₊).filter
          (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z),
        |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
          ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤ _ at hlow
  linarith only [hlow, hmain_ge, hrem_le]

/-- Term 2 upper bound on `boxWPrimes w`. -/
lemma chen_term2_upper (hbv1 : BVBoxWPrimeCountProp) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N : ℕ, 1000000000 ≤ N ∧ ∀ w : 𝓞 K7,
      IsBalancedTP w → N ≤ CMGold.nrm w →
      let X : ℕ := boxWX w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
      let Qw := (kPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
      let S2 := fun q => (((boxWPrimes w).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
      (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) ≤
        ((boxWPrimes w).card : ℝ) * chenV w z *
          ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by
  obtain ⟨Cs, hCs, hsieve⟩ := shanks_linear_sieve_upper
  obtain ⟨B_bv, C_bv, hBbv, hCbv, hbv⟩ := hbv1 20 (by norm_num)
  obtain ⟨C_b, _, hbuck⟩ := sum_kPrimeAnnulus_comp_le
  obtain ⟨C_m, hCm, hmert⟩ := kMertens_sum_inv_error
  let B₂ : ℝ := B_bv + 10
  have hB₂ : 1 ≤ B₂ := by dsimp only [B₂]; linarith only [hBbv]
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics B₂ hB₂
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ B_bv ≤ (Real.log x) ^ (10 : ℝ) ∧
      (20000 : ℝ) * (1 + 8 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)) ≤ 1 / 10000 ∧
      3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ)) ≤ 1 / 100000 ∧
      C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x) ≤ 1 / 10 ∧
      (4 * kBallConst) / (x ^ (1 / 8 : ℝ) / 2) ≤ 1 / 100000 := by
    have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop
    have h1 : Tendsto (fun x : ℝ =>
        (20000 : ℝ) * (1 + 8 * ((chenTHi - chenTLo) / 20000)) * (C_b / (chenTLo * Real.log x)))
        atTop (nhds 0) := by
      have hden : Tendsto (fun x : ℝ => chenTLo * Real.log x) atTop atTop :=
        Tendsto.const_mul_atTop (by unfold chenTLo; norm_num) Real.tendsto_log_atTop
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden)
    have h2 : Tendsto (fun x : ℝ => 3 * Cs * (Real.log x / 8) ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num)))
    have h3 : Tendsto (fun x : ℝ => C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
    have h4 : Tendsto (fun x : ℝ => (4 * kBallConst) / (x ^ (1 / 8 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).atTop_div_const (by norm_num))
    filter_upwards [h0.eventually (eventually_ge_atTop ((2 : ℝ) ^ B_bv)),
      h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
      h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))] with x hx0 hx1 hx2 hx3 hx4
    exact ⟨hx0, hx1.le, hx2.le, hx3.le, hx4.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_req : ℕ := max 1000000000 (9 * max N₀ (⌈X1⌉₊ + 1))
  refine ⟨18 * C_bv, by positivity, N_req, le_max_left _ _, fun w hw_bal hw_ge => ?_⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w := le_trans (le_max_left _ _) hw_ge
  obtain ⟨hX_1e7, hX_le_Xt, hXt_mar, h7Xt, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B₂
  set Qw := (kPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_max_right 1000000000 _) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, _, _, _, _, _, _, hXTLo_le_z, hy_le_XTHi, _, _, _,
    hExp2, h2_le_XTLo, _, hD_ge1, _, hzy_le_D, _, hD_lt_z5, _, hs1_ge, hs1_le, _, _,
    hlogz_ge, _, _, _, hlogDy, _⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hExp2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
  have hw0 : w ≠ 0 := (nrm_pos_iff w).1 (by omega)
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨h2B_le, hbuck_err, hCs_err, hCm_err, hsq_err⟩ := hX1 (X : ℝ) hX_ge_X1
  obtain ⟨hQ_le_bv, herr_tr⟩ := bv_scale_transfer hBbv hCbv.le (by omega) (by omega) hnw_le_9X rfl h2B_le
  have hper_q : ∀ q ∈ Qw,
      ((((boxWPrimes w).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card : ℝ) ≤
      (((boxWPrimes w).card : ℝ) / ((CMGold.nrm q : ℝ) - 1)) * chenV w z *
        (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) +
      ∑ d ∈ (kPrimaryBall ⌊D / (CMGold.nrm q : ℝ)⌋₊).filter
          (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z),
        |((((boxWPrimes w).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card : ℝ) -
          (((boxWPrimes w).card : ℝ) / ((CMGold.nrm q : ℝ) - 1)) / (kPhi d : ℝ)| := by
    intro q hq
    rcases mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hq).1 with ⟨_, hq_ge, hq_lt⟩
    have hq_pos : (0 : ℝ) < (CMGold.nrm q : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm q)
    have hz_le_Dq : (z : ℝ) ≤ D / (CMGold.nrm q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_lt.le) (Nat.cast_nonneg _)).trans hzy_le_D
    have hq10 : (10 : ℝ) ≤ (CMGold.nrm q : ℝ) := by exact_mod_cast (by omega : 10 ≤ CMGold.nrm q)
    exact hsieve ((boxWPrimes w).filter (fun p => q ∣ w - p)) (fun p => w - p) (chenSiftPrimes w z)
      (((boxWPrimes w).card : ℝ) / ((CMGold.nrm q : ℝ) - 1)) (D / (CMGold.nrm q : ℝ)) (z : ℝ)
      (div_nonneg (Nat.cast_nonneg _) (by linarith only [hq10]))
      (by exact_mod_cast (by omega : 2 ≤ z)) hz_le_Dq
      (fun p hp => by
        rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, _⟩
        exact ⟨hpp, nrm_prime_ge_three hpp.2, by exact_mod_cast hlt.le⟩)
  have hsum_q := Finset.sum_le_sum hper_q
  rw [Finset.sum_add_distrib] at hsum_q
  set Dq_set : 𝓞 K7 → Finset (𝓞 K7) := fun q =>
    (kPrimaryBall ⌊D / (CMGold.nrm q : ℝ)⌋₊).filter
      (fun d => kSquarefree d ∧ ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w z)
  have hrem_tot : ∑ q ∈ Qw, ∑ d ∈ Dq_set q,
        |((((boxWPrimes w).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card : ℝ) -
          (((boxWPrimes w).card : ℝ) / ((CMGold.nrm q : ℝ) - 1)) / (kPhi d : ℝ)| ≤
      4 * ((9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ)) := by
    rw [Finset.sum_sigma']
    set Pairs := Qw.sigma Dq_set
    set Target := (kPrimaryBall ⌊D⌋₊).filter (fun d' => IsCoprime w d')
    let φ : (Σ _ : 𝓞 K7, 𝓞 K7) → 𝓞 K7 := fun s => primary (s.1 * s.2)
    have hmaps : ∀ s ∈ Pairs, φ s ∈ Target ∧
        |((((boxWPrimes w).filter (fun p => s.1 ∣ w - p)).filter (fun p => s.2 ∣ w - p)).card : ℝ) -
          (((boxWPrimes w).card : ℝ) / ((CMGold.nrm s.1 : ℝ) - 1)) / (kPhi s.2 : ℝ)| =
        |(((boxWPrimes w).filter (fun p => φ s ∣ w - p)).card : ℝ) -
          ((boxWPrimes w).card : ℝ) / (kPhi (φ s) : ℝ)| := by
      rintro ⟨q, d⟩ hs
      dsimp only
      rcases Finset.mem_sigma.1 hs with ⟨hq, hd⟩
      have hq_nd : ¬ q ∣ w := (Finset.mem_filter.1 hq).2
      rcases mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hq).1 with ⟨hq_pp, hq_ge, _⟩
      have hq0 := isPrimary_ne_zero hq_pp.1
      rcases Finset.mem_filter.1 hd with ⟨hdb, _, hdpf⟩
      have hd_p : IsPrimary d := (mem_kPrimaryBall.1 hdb).1
      have hd_le : CMGold.nrm d ≤ ⌊D / (CMGold.nrm q : ℝ)⌋₊ := (mem_kPrimaryBall.1 hdb).2
      have hd0 := isPrimary_ne_zero hd_p
      have hq_pos_nat : 0 < CMGold.nrm q := (nrm_pos_iff q).2 hq0
      have hq_pos : (0 : ℝ) < (CMGold.nrm q : ℝ) := by exact_mod_cast hq_pos_nat
      have hD_pos : 0 < D := by
        have h1 : (0 : ℝ) < (z : ℝ) * (y : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < y)
        linarith only [h1, hzy_le_D]
      have hqd_nrm : CMGold.nrm (primary (q * d)) ≤ ⌊D⌋₊ := by
        rw [nrm_primary, CMGold.nrm_mul]
        refine Nat.le_floor ?_
        have hd_r : (CMGold.nrm d : ℝ) ≤ D / (CMGold.nrm q : ℝ) :=
          (by exact_mod_cast hd_le : (CMGold.nrm d : ℝ) ≤ (⌊D / (CMGold.nrm q : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (div_nonneg hD_pos.le hq_pos.le))
        rw [Nat.cast_mul]
        have hmul := mul_le_mul_of_nonneg_left hd_r hq_pos.le
        have heq : (CMGold.nrm q : ℝ) * (D / (CMGold.nrm q : ℝ)) = D := by field_simp [hq_pos.ne']
        linarith only [hmul, heq]
      have hcop_qd : kCoprime q d := ⟨hq0, hd0, Finset.disjoint_left.2 fun r hrq hrd => by
        rw [kPrimeFactors_prime hq_pp, Finset.mem_singleton] at hrq
        rcases hrq with rfl
        have hlt := ((mem_chenSiftPrimes (by omega)).1 (hdpf r hrd)).2.1
        exact absurd hlt (not_lt.2 hq_ge)⟩
      have hicop_qd : IsCoprime q d := (kCoprime_iff_isCoprime hq0 hd0).1 hcop_qd
      have hcop_w : IsCoprime w (primary (q * d)) := by
        have hqd0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hq0 hd0))
        refine (kCoprime_iff_isCoprime hw0 hqd0).1
          ⟨hw0, hqd0, Finset.disjoint_right.2 fun r hrd hrw => ?_⟩
        rw [kPrimeFactors_primary, kPrimeFactors_mul hq0 hd0, kPrimeFactors_prime hq_pp,
          Finset.mem_union, Finset.mem_singleton] at hrd
        rcases hrd with rfl | hrd'
        · exact hq_nd (mem_kPrimeFactors.1 hrw).2.2
        · exact (Finset.mem_filter.1 (hdpf r hrd')).2 (mem_kPrimeFactors.1 hrw).2.2
      refine ⟨Finset.mem_filter.2
        ⟨mem_kPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hq0 hd0), hqd_nrm⟩, hcop_w⟩, ?_⟩
      have hcard_eq : (((boxWPrimes w).filter (fun p => q ∣ w - p)).filter (fun p => d ∣ w - p)).card =
          ((boxWPrimes w).filter (fun p => primary (q * d) ∣ w - p)).card := by
        congr 1; ext p
        simp only [Finset.mem_filter, and_assoc]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hqd1, hqd2⟩
          exact (primary_associated (q * d)).dvd_iff_dvd_left.2 (hicop_qd.mul_dvd hqd1 hqd2)
        · intro hdvd
          have h1 : q * d ∣ w - p := (primary_associated (q * d)).dvd_iff_dvd_left.1 hdvd
          exact ⟨dvd_trans (dvd_mul_right q d) h1, dvd_trans (dvd_mul_left d q) h1⟩
      have hphi_eq : (kPhi (primary (q * d)) : ℝ) = ((CMGold.nrm q : ℝ) - 1) * (kPhi d : ℝ) := by
        have hq1 : 1 ≤ CMGold.nrm q := hq_pos_nat
        rw [kPhi_primary, kPhi_mul_of_kCoprime hcop_qd, kPhi_prime hq_pp.2, Nat.cast_mul,
          Nat.cast_sub hq1, Nat.cast_one]
      rw [hcard_eq, hphi_eq, div_div]
    have hcongr : ∑ s ∈ Pairs,
          |((((boxWPrimes w).filter (fun p => s.1 ∣ w - p)).filter (fun p => s.2 ∣ w - p)).card : ℝ) -
            (((boxWPrimes w).card : ℝ) / ((CMGold.nrm s.1 : ℝ) - 1)) / (kPhi s.2 : ℝ)| =
        ∑ s ∈ Pairs,
          |(((boxWPrimes w).filter (fun p => φ s ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi (φ s) : ℝ)| :=
      Finset.sum_congr rfl fun s hs => (hmaps s hs).2
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to (fun s hs => (hmaps s hs).1)]
    have hfib : ∀ m' ∈ Target,
        ∑ s ∈ Pairs.filter (fun s => φ s = m'),
          |(((boxWPrimes w).filter (fun p => φ s ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi (φ s) : ℝ)| ≤
        4 * |(((boxWPrimes w).filter (fun p => m' ∣ w - p)).card : ℝ) -
          ((boxWPrimes w).card : ℝ) / (kPhi m' : ℝ)| := by
      intro m' hm'
      have hsum_eq : ∑ s ∈ Pairs.filter (fun s => φ s = m'),
            |(((boxWPrimes w).filter (fun p => φ s ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi (φ s) : ℝ)| =
          ((Pairs.filter (fun s => φ s = m')).card : ℝ) *
            |(((boxWPrimes w).filter (fun p => m' ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi m' : ℝ)| := by
        have h1 : ∑ s ∈ Pairs.filter (fun s => φ s = m'),
              |(((boxWPrimes w).filter (fun p => φ s ∣ w - p)).card : ℝ) -
                ((boxWPrimes w).card : ℝ) / (kPhi (φ s) : ℝ)| =
            ∑ _s ∈ Pairs.filter (fun s => φ s = m'),
              |(((boxWPrimes w).filter (fun p => m' ∣ w - p)).card : ℝ) -
                ((boxWPrimes w).card : ℝ) / (kPhi m' : ℝ)| :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hm'_p : IsPrimary m' := (mem_kPrimaryBall.1 (Finset.mem_filter.1 hm').1).1
      have hm'_le : CMGold.nrm m' ≤ ⌊D⌋₊ := (mem_kPrimaryBall.1 (Finset.mem_filter.1 hm').1).2
      have hm'0 := isPrimary_ne_zero hm'_p
      have hfib_le_pf : (Pairs.filter (fun s => φ s = m')).card ≤
          ((kPrimeFactors m').filter (fun r => z ≤ CMGold.nrm r)).card := by
        refine Finset.card_le_card_of_injOn (fun s => s.1) ?_ ?_
        · rintro ⟨q, d⟩ hs
          simp only [Pairs, Qw, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hs ⊢
          rcases hs with ⟨⟨hq, _⟩, hφ⟩
          rcases mem_kPrimeAnnulus.1 hq.1 with ⟨hq_pp, hq_ge, _⟩
          have hqd : q ∣ m' := by
            rw [← hφ]; exact (primary_associated (q * d)).dvd_iff_dvd_right.2 (dvd_mul_right q d)
          exact ⟨mem_kPrimeFactors.2 ⟨hm'0, hq_pp, hqd⟩, hq_ge⟩
        · rintro ⟨q₁, d₁⟩ h1 ⟨q₂, d₂⟩ h2 hqeq
          simp only [Pairs, Qw, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at h1 h2
          dsimp only at hqeq
          subst hqeq
          have hq0 : q₁ ≠ 0 := isPrimary_ne_zero (mem_kPrimeAnnulus.1 h1.1.1.1).1.1
          have hd1_p : IsPrimary d₁ := (mem_kPrimaryBall.1 (Finset.mem_filter.1 h1.1.2).1).1
          have hd2_p : IsPrimary d₂ := (mem_kPrimaryBall.1 (Finset.mem_filter.1 h2.1.2).1).1
          have hass : Associated (q₁ * d₁) (q₁ * d₂) :=
            associated_iff_primary_eq.2 (h1.2.trans h2.2.symm)
          rcases hass with ⟨u, hu⟩
          have hd_ass : Associated d₁ d₂ :=
            ⟨u, mul_left_cancel₀ hq0 (by rw [← mul_assoc]; exact hu)⟩
          have hd_eq : d₁ = d₂ := primary_unique hd1_p hd2_p hd_ass
          subst hd_eq; rfl
      have hpf_le4 : ((kPrimeFactors m').filter (fun r => z ≤ CMGold.nrm r)).card ≤ 4 := by
        set S := (kPrimeFactors m').filter (fun r => z ≤ CMGold.nrm r)
        have hsub_pf : S ⊆ kPrimeFactors m' := Finset.filter_subset _ _
        have hpow : z ^ S.card ≤ CMGold.nrm m' := by
          calc z ^ S.card = ∏ _r ∈ S, z := by simp
            _ ≤ ∏ r ∈ S, CMGold.nrm r :=
                Finset.prod_le_prod fun r hr => (Finset.mem_filter.1 hr).2
            _ ≤ ∏ r ∈ S, CMGold.nrm r ^ kVal m' r := Finset.prod_le_prod fun r hr => by
                have hrm := mem_kPrimeFactors.1 (hsub_pf hr)
                have hv : 1 ≤ kVal m' r := (kVal_pos_iff hm'0 hrm.2.1.2).2 hrm.2.2
                calc CMGold.nrm r = CMGold.nrm r ^ 1 := (pow_one _).symm
                  _ ≤ CMGold.nrm r ^ kVal m' r :=
                      Nat.pow_le_pow_right (by have := nrm_prime_ge_two hrm.2.1.2; omega) hv
            _ ≤ ∏ r ∈ kPrimeFactors m', CMGold.nrm r ^ kVal m' r := by
                rw [← Finset.prod_sdiff hsub_pf]
                have h1 : 1 ≤ ∏ r ∈ kPrimeFactors m' \ S, CMGold.nrm r ^ kVal m' r :=
                  Finset.one_le_prod fun r hr =>
                    Nat.one_le_pow _ _
                      (by have := nrm_prime_ge_two (mem_kPrimeFactors.1 (Finset.mem_sdiff.1 hr).1).2.1.2; omega)
                exact Nat.le_mul_of_pos_left _ h1
            _ = CMGold.nrm m' := (nrm_eq_prod_kPrimeFactors hm'0).symm
        by_contra hgt; push Not at hgt
        have hge5 : z ^ 5 ≤ z ^ S.card := Nat.pow_le_pow_right (by omega) hgt
        omega
      exact_mod_cast (hfib_le_pf.trans hpf_le4)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hbv w hw_bal (by omega) ⌊D⌋₊ hD_ge1 hQ_le_bv).trans herr_tr)
      (by norm_num)
  have hmain_sum : ∑ q ∈ Qw, (1 / ((CMGold.nrm q : ℝ) - 1)) *
        (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) ≤
      (sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000) := by
    have hD_pos : 0 < D := by
      have hzy_pos : (0 : ℝ) < (z : ℝ) * (y : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < y)
      linarith only [hzy_pos, hzy_le_D]
    have hpt_q : ∀ q ∈ Qw,
        (1 / ((CMGold.nrm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) ≤
        (sieveConst * (1 + 1 / 5000)) *
          ((1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ))))) +
        (2 * sieveConst) * (1 / ((CMGold.nrm q : ℝ) ^ 2)) +
        (1 / 100000 : ℝ) * (1 / (CMGold.nrm q : ℝ) + 2 / ((CMGold.nrm q : ℝ) ^ 2)) := by
      intro q hq
      rcases mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hq).1 with ⟨_, hq_ge, hq_lt⟩
      have hq_pos : (0 : ℝ) < (CMGold.nrm q : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm q)
      have hq10 : (10 : ℝ) ≤ (CMGold.nrm q : ℝ) := by exact_mod_cast (by omega : 10 ≤ CMGold.nrm q)
      set sq := Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)
      set tq := Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)
      have htq_lo : chenTLo ≤ tq := by
        dsimp only [tq]; rw [le_div_iff₀ hlogX_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _)
          (hXTLo_le_z.trans (by exact_mod_cast hq_ge : (z : ℝ) ≤ (CMGold.nrm q : ℝ)))
        rwa [Real.log_rpow hX_pos] at h
      have htq_hi : tq ≤ chenTHi := by
        dsimp only [tq]; rw [div_le_iff₀ hlogX_pos]
        have h := Real.log_le_log hq_pos
          ((by exact_mod_cast hq_lt.le : (CMGold.nrm q : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi)
        rwa [Real.log_rpow hX_pos] at h
      have h4m8 : (5 / 4 : ℝ) ≤ 4 - 8 * tq := by unfold chenTHi at htq_hi; linarith only [htq_hi]
      have hsq_eq : sq = Real.log D / Real.log (z : ℝ) - Real.log (CMGold.nrm q : ℝ) / Real.log (z : ℝ) := by
        dsimp only [sq]; rw [Real.log_div hD_pos.ne' hq_pos.ne', sub_div]
      have hsq_le3 : sq ≤ 3 := by
        rw [hsq_eq]
        have h1 : 1 ≤ Real.log (CMGold.nrm q : ℝ) / Real.log (z : ℝ) :=
          (one_le_div hlogz_pos).2
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hq_ge))
        linarith only [hs1_le, h1]
      have hsq_ge : (4 - 8 * tq) * (1 - 1 / 10000) ≤ sq := by
        rw [hsq_eq]
        have hdiv_le : Real.log (CMGold.nrm q : ℝ) / Real.log (z : ℝ) ≤ tq / (1 / 8 - 1 / 1000000) := by
          have hrew : tq / (1 / 8 - 1 / 1000000) =
              Real.log (CMGold.nrm q : ℝ) / ((1 / 8 - 1 / 1000000) * Real.log (X : ℝ)) := by
            dsimp only [tq]; field_simp [hlogX_pos.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith only [hq10]))
            (by linarith only [hlogX_pos]) hlogz_ge
        have htq_le1 : tq ≤ 1 / 3 + 1 / 1000 := by unfold chenTHi at htq_hi; linarith only [htq_hi]
        have htq_nn : 0 ≤ tq := by unfold chenTLo at htq_lo; linarith only [htq_lo]
        have h8tq : tq / (1 / 8 - 1 / 1000000 : ℝ) ≤ 8 * tq + 4 / 100000 := by
          have hrew : tq / (1 / 8 - 1 / 1000000 : ℝ) = (1 / (1 / 8 - 1 / 1000000 : ℝ)) * tq := by ring
          have hnum : (1 / (1 / 8 - 1 / 1000000 : ℝ) : ℝ) ≤ 8 + 1 / 10000 := by norm_num
          nlinarith only [hrew, hnum, htq_le1, htq_nn]
        linarith only [hs1_ge, hdiv_le, h8tq, h4m8]
      have hsq_ge1 : 1 ≤ sq := by nlinarith only [hsq_ge, h4m8]
      have hF_eq : sieveF sq = sieveConst / sq := sieveF_Icc_one_three hsq_ge1 hsq_le3
      have hinv_sq : 1 / sq ≤ (1 + 1 / 5000) * (1 / (4 - 8 * tq)) := by
        have h1 : 1 / sq ≤ 1 / ((4 - 8 * tq) * (1 - 1 / 10000)) :=
          one_div_le_one_div_of_le (by linarith only [h4m8]) hsq_ge
        have h2 : 1 / ((4 - 8 * tq) * (1 - 1 / 10000)) =
            (1 / (1 - 1 / 10000)) * (1 / (4 - 8 * tq)) := by
          rw [mul_comm (4 - 8 * tq), one_div_mul_one_div]
        have h3 : (1 / (1 - 1 / 10000) : ℝ) ≤ 1 + 1 / 5000 := by norm_num
        have hnn : 0 ≤ 1 / (4 - 8 * tq) := by positivity
        nlinarith only [h1, h2, h3, hnn]
      have hF_le : sieveF sq ≤ sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq)) := by
        rw [hF_eq, div_eq_mul_inv, ← one_div]
        have hmul := mul_le_mul_of_nonneg_left hinv_sq (by linarith only [sieveConst_bounds.1])
        linarith only [hmul]
      have hF_le_sc : sieveF sq ≤ sieveConst := by
        rw [hF_eq]; exact div_le_self (by linarith only [sieveConst_bounds.1]) hsq_ge1
      have hDq_log_ge : Real.log (X : ℝ) / 8 ≤ Real.log (D / (CMGold.nrm q : ℝ)) := by
        have h1 : D / (y : ℝ) ≤ D / (CMGold.nrm q : ℝ) :=
          div_le_div_of_nonneg_left hD_pos.le hq_pos (by exact_mod_cast hq_lt.le)
        exact hlogDy.trans
          (Real.log_le_log (div_pos hD_pos (by exact_mod_cast (by omega : 0 < y))) h1)
      have herr_q : Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq ≤
          1 / 100000 := by
        have hH_le3 : sieveHPlus sq ≤ 3 := by
          unfold sieveHPlus
          rw [ite_eq_left hsq_le3]
          have hdiv3 : 3 / sq ≤ 3 := div_le_self (by norm_num) hsq_ge1
          have he3 : Real.exp (-3) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
          nlinarith only [hdiv3, he3, Real.exp_pos (-3 : ℝ)]
        have hrp : (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) ≤
            (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
          rw [Real.rpow_neg (by linarith only [hDq_log_ge, hlogX_pos]), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hDq_log_ge (by norm_num))
        have h1 : Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq ≤
            3 * Cs * (Real.log (X : ℝ) / 8) ^ (-(1 / 10 : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_left hH_le3
            (mul_nonneg (by linarith only [hCs] : 0 ≤ Cs)
              (Real.rpow_nonneg
                (by linarith only [hDq_log_ge, hlogX_pos] : 0 ≤ Real.log (D / (CMGold.nrm q : ℝ)))
                (-(1 / 10 : ℝ))))
          have hb := mul_le_mul_of_nonneg_left hrp (by linarith only [hCs] : 0 ≤ Cs)
          nlinarith only [ha, hb]
        exact h1.trans hCs_err
      have hinv_split : 1 / ((CMGold.nrm q : ℝ) - 1) ≤
          1 / (CMGold.nrm q : ℝ) + 2 / ((CMGold.nrm q : ℝ) ^ 2) := by
        have hdiff : 1 / ((CMGold.nrm q : ℝ) - 1) - 1 / (CMGold.nrm q : ℝ) =
            1 / ((CMGold.nrm q : ℝ) * ((CMGold.nrm q : ℝ) - 1)) := by
          field_simp [hq_pos.ne', (show (CMGold.nrm q : ℝ) - 1 ≠ 0 by linarith only [hq10])]; ring
        have h2 : 1 / ((CMGold.nrm q : ℝ) * ((CMGold.nrm q : ℝ) - 1)) ≤
            2 / ((CMGold.nrm q : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by nlinarith only [hq10]) (by positivity)]; nlinarith only [hq10]
        linarith only [hdiff, h2]
      have hF_nn : 0 ≤ sieveF sq := by
        rw [hF_eq]; exact div_nonneg (by linarith only [sieveConst_bounds.1]) (by linarith only [hsq_ge1])
      have h1 : (1 / ((CMGold.nrm q : ℝ) - 1)) * sieveF sq ≤
          (1 / (CMGold.nrm q : ℝ)) * (sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq))) +
          (2 / ((CMGold.nrm q : ℝ) ^ 2)) * sieveConst := by
        have ha := mul_le_mul_of_nonneg_right hinv_split hF_nn
        have hb := mul_le_mul_of_nonneg_left hF_le (by positivity : (0 : ℝ) ≤ 1 / (CMGold.nrm q : ℝ))
        have hc := mul_le_mul_of_nonneg_left hF_le_sc (by positivity : (0 : ℝ) ≤ 2 / ((CMGold.nrm q : ℝ) ^ 2))
        linarith only [ha, hb, hc]
      have h2 : (1 / ((CMGold.nrm q : ℝ) - 1)) *
            (Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) * sieveHPlus sq) ≤
          (1 / 100000 : ℝ) * (1 / (CMGold.nrm q : ℝ) + 2 / ((CMGold.nrm q : ℝ) ^ 2)) := by
        have ha := mul_le_mul_of_nonneg_left herr_q
          (div_nonneg zero_le_one (by linarith only [hq10] : 0 ≤ (CMGold.nrm q : ℝ) - 1))
        have hb := mul_le_mul_of_nonneg_left hinv_split (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        have hcomm : (1 / ((CMGold.nrm q : ℝ) - 1)) * (1 / 100000 : ℝ) =
            (1 / 100000 : ℝ) * (1 / ((CMGold.nrm q : ℝ) - 1)) := mul_comm _ _
        linarith only [ha, hb, hcomm]
      have hrew1 : (1 / (CMGold.nrm q : ℝ)) * (sieveConst * (1 + 1 / 5000) * (1 / (4 - 8 * tq))) =
          (sieveConst * (1 + 1 / 5000)) * ((1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * tq))) := by ring
      have hrew2 : (2 / ((CMGold.nrm q : ℝ) ^ 2)) * sieveConst =
          (2 * sieveConst) * (1 / ((CMGold.nrm q : ℝ) ^ 2)) := by ring
      linarith only [h1, h2, hrew1, hrew2]
    have hsum1 : ∑ q ∈ Qw, (1 / ((CMGold.nrm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) ≤
        (sieveConst * (1 + 1 / 5000)) *
          ∑ q ∈ kPrimeAnnulus z y,
            (1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)))) +
        (2 * sieveConst + 2 / 100000) * ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) +
        (1 / 100000 : ℝ) * ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q : ℝ) := by
      refine (Finset.sum_le_sum hpt_q).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have hsub_ann : Qw ⊆ kPrimeAnnulus z y := Finset.filter_subset _ _
      have hsA : ∑ q ∈ Qw,
            (1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)))) ≤
          ∑ q ∈ kPrimeAnnulus z y,
            (1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun q hq _ => by
          rcases mem_kPrimeAnnulus.1 hq with ⟨_, hq_ge, hq_lt⟩
          have hq_pos : (0 : ℝ) < (CMGold.nrm q : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm q)
          have ht_hi : Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ) ≤ chenTHi := by
            rw [div_le_iff₀ hlogX_pos]
            have h := Real.log_le_log hq_pos
              ((by exact_mod_cast hq_lt.le : (CMGold.nrm q : ℝ) ≤ (y : ℝ)).trans hy_le_XTHi)
            rwa [Real.log_rpow hX_pos] at h
          have hden : 0 < 4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)) := by
            unfold chenTHi at ht_hi; linarith only [ht_hi]
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one hden.le)
      have hsB : ∑ q ∈ Qw, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) ≤
          ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun _ _ _ => by positivity
      have hsC : ∑ q ∈ Qw, (1 : ℝ) / (CMGold.nrm q : ℝ) ≤
          ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ann fun _ _ _ => by positivity
      have hsB' : ∑ q ∈ Qw, (2 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) =
          2 * ∑ q ∈ Qw, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsB']
      have hsc_nn : 0 ≤ sieveConst := by linarith only [sieveConst_bounds.1]
      have hm1 := mul_le_mul_of_nonneg_left hsA (by linarith only [hsc_nn] : 0 ≤ sieveConst * (1 + 1 / 5000))
      have hm2 := mul_le_mul_of_nonneg_left hsB (by linarith only [hsc_nn] : 0 ≤ 2 * sieveConst + 2 / 100000)
      have hm3 := mul_le_mul_of_nonneg_left hsC (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      linarith only [hm1, hm2, hm3]
    have hbuck2 := hbuck (X : ℝ) chenTLo chenTHi 1 8 20000 z y hExp2
      (by unfold chenTLo; norm_num) (by unfold chenTLo chenTHi; norm_num) h2_le_XTLo hXTLo_le_z hy_le_XTHi
      (by norm_num) (by norm_num) (by norm_num) (fun t => 1 / (4 - 8 * t))
      (fun t ht => by
        have hden : (1 : ℝ) ≤ 4 - 8 * t := by unfold chenTHi at ht; linarith only [ht.2]
        exact ⟨div_nonneg zero_le_one (by linarith only [hden]),
          div_le_one_of_le₀ hden (by linarith only [hden])⟩)
      (fun x hx y' hy' => by
        have hx1 : (1 : ℝ) ≤ 4 - 8 * x := by unfold chenTHi at hx; linarith only [hx.2]
        have hy1 : (1 : ℝ) ≤ 4 - 8 * y' := by unfold chenTHi at hy'; linarith only [hy'.2]
        have hdiff : 1 / (4 - 8 * x) - 1 / (4 - 8 * y') =
            8 * (x - y') / ((4 - 8 * x) * (4 - 8 * y')) := by
          field_simp [(show 4 - 8 * x ≠ 0 by linarith only [hx1]),
            (show 4 - 8 * y' ≠ 0 by linarith only [hy1])]; ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (show 0 < (4 - 8 * x) * (4 - 8 * y') by nlinarith only [hx1, hy1])]
        exact div_le_self (by positivity) (by nlinarith only [hx1, hy1]))
    have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 1 := by
      have hexp : chenTHi / chenTLo ≤ Real.exp 1 := by
        unfold chenTHi chenTLo; have := Real.exp_one_gt_d9; linarith only [this]
      have h := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp
      rwa [Real.log_exp] at h
    have hbuck_num : 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) * Real.log (chenTHi / chenTLo) ≤
        2 / 10000 := by
      have h1 : 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) ≤ 2 / 10000 := by
        unfold chenTLo chenTHi; norm_num
      have hnn : 0 ≤ 2 * 8 * ((chenTHi - chenTLo) / (20000 : ℝ)) := by
        unfold chenTLo chenTHi; norm_num
      have h2 := mul_le_mul_of_nonneg_left hlog_ra hnn
      linarith only [h1, h2]
    have hbuck_tot : ∑ q ∈ kPrimeAnnulus z y,
          (1 / (CMGold.nrm q : ℝ)) * (1 / (4 - 8 * (Real.log (CMGold.nrm q : ℝ) / Real.log (X : ℝ)))) ≤
        (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 10000 := by
      simp only [Nat.cast_ofNat] at hbuck2
      linarith only [hbuck2, hbuck_num, hbuck_err]
    have hsq_tot : ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) ≤ 1 / 100000 := by
      have h1 := sum_kPrimeAnnulus_inv_sq_le z y (by omega) (by omega)
      have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by
        have hz_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by
          linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
        have hz_pos : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
        linarith only [hz_sub, hz_pos]
      have hkb := kBallConst_pos.le
      have h2 : (4 * kBallConst) / (z : ℝ) ≤ (4 * kBallConst) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge_half
      exact h1.trans (h2.trans hsq_err)
    have hinv_tot : ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / (CMGold.nrm q : ℝ) ≤ 2 := by
      have hm := (abs_le.1 (hmert z y (by omega) (by omega))).2
      have hlogy_le : Real.log (y : ℝ) ≤ chenTHi * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_XTHi
        rwa [Real.log_rpow hX_pos] at h
      have hratio : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hlogz_pos]; unfold chenTHi at hlogy_le
        nlinarith only [hlogy_le, hlogz_ge, hlogX_pos]
      have hlog3 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ 3 / 2 := by
        have h1 : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤ Real.log 3 :=
          Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < y))) hlogz_pos) hratio
        have h2 : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
          have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h; linarith only [h]
        have h3 := Real.log_le_log (by norm_num) h2
        rw [Real.log_exp] at h3; linarith only [h1, h3]
      have hCm_le : C_m / Real.log (z : ℝ) ≤ 1 / 10 :=
        (div_le_div_of_nonneg_left hCm.le (by linarith only [hlogX_pos]) hlogz_ge).trans hCm_err
      linarith only [hm, hlog3, hCm_le]
    have hI2_le : ∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t ≤ 1 := by
      have h4 := chen_term2_integral_eq
      have hlog_le : Real.log ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) ≤ 4 := by
        have h1 : (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) ≤ 7 := by
          unfold chenTLo chenTHi; norm_num
        have h2 : (7 : ℝ) ≤ Real.exp 4 := by
          have h := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h; linarith only [h]
        have h3 := Real.log_le_log (by unfold chenTLo chenTHi; norm_num) (h1.trans h2)
        rwa [Real.log_exp] at h3
      linarith only [h4, hlog_le]
    have hsc_lo := sieveConst_bounds.1
    have hsc_hi := sieveConst_bounds.2
    have h1 := mul_le_mul_of_nonneg_left hbuck_tot (by linarith only [hsc_lo] : 0 ≤ sieveConst * (1 + 1 / 5000))
    have h2 := mul_le_mul_of_nonneg_left hsq_tot (by linarith only [hsc_lo] : 0 ≤ 2 * sieveConst + 2 / 100000)
    have h3 := mul_le_mul_of_nonneg_left hinv_tot (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    nlinarith only [hsum1, h1, h2, h3, hI2_le, hsc_lo, hsc_hi]
  have hV_nn : 0 ≤ chenV w z := by
    unfold chenV
    refine Finset.prod_nonneg fun p hp => ?_
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, _, _⟩
    have h3 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_three hpp.2
    have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    linarith only [h1]
  have hfac_pull : ∑ q ∈ Qw, (((boxWPrimes w).card : ℝ) / ((CMGold.nrm q : ℝ) - 1)) * chenV w z *
        (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
          Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
            sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) =
      ((boxWPrimes w).card : ℝ) * chenV w z *
        ∑ q ∈ Qw, (1 / ((CMGold.nrm q : ℝ) - 1)) *
          (sieveF (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ)) +
            Cs * (Real.log (D / (CMGold.nrm q : ℝ))) ^ (-(1 / 10 : ℝ)) *
              sieveHPlus (Real.log (D / (CMGold.nrm q : ℝ)) / Real.log (z : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfac_pull] at hsum_q
  dsimp only [Dq_set] at hrem_tot
  have hmain_mul := mul_le_mul_of_nonneg_left hmain_sum
    (mul_nonneg (Nat.cast_nonneg (boxWPrimes w).card) hV_nn)
  have htot : ∑ q ∈ Qw, ((((boxWPrimes w).filter (fun p => q ∣ w - p)).filter
        (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card : ℝ) ≤
      ((boxWPrimes w).card : ℝ) * chenV w z *
        ((sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
      4 * ((9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ)) := by
    linarith only [hsum_q, hmain_mul, hrem_tot]
  have hhalf : (1 / 2 : ℝ) * (((boxWPrimes w).card : ℝ) * chenV w z *
      ((sieveConst / 4) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
      4 * ((9 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ))) =
    ((boxWPrimes w).card : ℝ) * chenV w z *
      ((sieveConst / 8) * (4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) + 3 / 1000)) +
    (18 * C_bv) * (X : ℝ) / (Real.log (X : ℝ)) ^ (20 : ℝ) := by ring
  have htot_half := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact htot_half.trans_eq hhalf

end
end Shanks7

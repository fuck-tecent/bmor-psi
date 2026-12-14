import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LFunctions
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Siegel
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2SiegelWalfisz
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov1
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov2
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov3
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BombieriVinogradov4

namespace Zneg2Chen

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

set_option maxHeartbeats 800000 in
/-- Gaussian Bombieri–Vinogradov theorem for unweighted prime counts `gPiCong X d a`. -/
theorem gaussian_bv_primeBall_count (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
        ∀ a : ZInt, gnorm a ≤ X →
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |(gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let A' : ℝ := A + 2
  let B0 : ℝ := 5 * A' + 700
  let B : ℝ := B0 + (A + 3) / 2 + 2
  obtain ⟨Cbv, hCbv, hbv⟩ := gaussian_bv_gLambda A' (by dsimp only [A']; linarith only [hA])
  obtain ⟨Cth, hCth, hth⟩ := gTheta_error (A + 4) (by linarith only [hA])
  obtain ⟨Cpp, hCpp, hpp⟩ := sum_gPsiCong_sub_gThetaCong_le
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 10) (by norm_num : (0 : ℝ) < 1 / 8)
  have hev2 : ∀ᶠ x : ℝ in atTop, Real.exp 4 ≤ x := eventually_ge_atTop _
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 64 ⌈X0⌉₊
  let Csmall : ℝ := 10000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := 10 ^ 6 * (Cbv + Cth + Cpp + 1) * (2 : ℝ) ^ (A + 6)
  refine ⟨B, max Csmall Cbig, by dsimp only [B, B0, A']; linarith only [hA],
    lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le a haX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤ 160 * (X : ℝ) := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hpi_le : (gPi X : ℝ) ≤ 20 * (X : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (gPi X : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans (card_gPrimaryBall_le_twenty (by omega))
      have hcong_le : (gPiCong X d a : ℝ) ≤ 80 * (X : ℝ) := by
        have h1 : gPiCong X d a ≤ (gPrimeBall X).card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : ((gPrimeBall X).card : ℝ) = 2 * (gPi X : ℝ) := by exact_mod_cast card_gPrimeBall X
        have h1' : (gPiCong X d a : ℝ) ≤ ((gPrimeBall X).card : ℝ) := by exact_mod_cast h1
        linarith only [h1', h2, hpi_le]
      have hmain_le : 2 * (gPi X : ℝ) / (gPhi d : ℝ) ≤ 80 * (X : ℝ) := by
        have := div_le_self (by positivity : 0 ≤ 2 * (gPi X : ℝ)) hphi1
        linarith only [this, hpi_le]
      rw [abs_le]
      constructor <;> linarith only [hcong_le, hmain_le,
        (Nat.cast_nonneg (gPiCong X d a) : (0 : ℝ) ≤ (gPiCong X d a : ℝ)),
        (by positivity : 0 ≤ 2 * (gPi X : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
        (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
        ((card_gPrimaryBall_le_twenty hQ).trans (by
          have : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
          linarith only [this]))
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 160 * (X : ℝ) := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (160 * (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (160 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
            have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 64) (le_max_left _ _)
            exact_mod_cast this
          have hNsq : (N0 : ℝ) ≤ (N0 : ℝ) ^ 2 := by nlinarith only [hN01]
          calc 20 * (N0 : ℝ) * (160 * (X : ℝ)) * (Real.log (X : ℝ)) ^ A
              ≤ 3200 * (N0 : ℝ) * (Real.log (N0 : ℝ)) ^ A * (X : ℝ) := by
                have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3200 * (N0 : ℝ) * (X : ℝ))
                linarith only [this]
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                have : 0 ≤ (Real.log (N0 : ℝ)) ^ A := Real.rpow_nonneg (Real.log_nonneg hN01) A
                nlinarith only [hNsq, this]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Large X > N0 ≥ 64
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X8, hX_exp4⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 4) hX_exp4
      rwa [Real.log_exp] at this
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
    have hlog_A3_le : (Real.log (X : ℝ)) ^ (A + 3) ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans hlog_X8
    have hX_div_ge : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (X : ℝ) ^ (7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (A + 3)
          ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_A3_le (by positivity)
        _ = (X : ℝ) := h1
    let N1 : ℕ := ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)⌋₊
    have hX78_ge8 : (8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
      have h1 : (8 : ℝ) ≤ (64 : ℝ) ^ (7 / 8 : ℝ) := by
        have h2 : (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
        rw [h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h1.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
    have hN1_ge8 : 8 ≤ N1 := by
      dsimp only [N1]; exact Nat.le_floor (hX78_ge8.trans hX_div_ge)
    have hN1_le_r : (N1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := Nat.floor_le (by positivity)
    have hN1_ge_half : (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) ≤ (N1 : ℝ) := by
      have hlt : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) - 1 < (N1 : ℝ) := by
        have := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))
        linarith only [this]
      linarith only [hlt, hX78_ge8, hX_div_ge]
    have hN1_ltX : N1 < X := by
      have hlog_gt2 : (2 : ℝ) < (Real.log (X : ℝ)) ^ (A + 3) := by
        have h1 : (4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
        have h2 : (Real.log (X : ℝ)) ^ (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith only [hA])
        linarith only [h1, h2]
      have hdiv_lt : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) < (X : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith only [hlog_gt2, hXpos]
      have : (N1 : ℝ) < (X : ℝ) := lt_of_le_of_lt hN1_le_r hdiv_lt
      exact_mod_cast this
    have hQ_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ B :=
        Real.one_le_rpow hlogX_ge1 (by dsimp only [B, B0, A']; linarith only [hA])
      exact hQ_le.trans (div_le_self (Real.sqrt_nonneg _) h1)
    have hQ_leN1 : Q ≤ N1 := by
      have h1 : Real.sqrt (X : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
          have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
          have h2 : (2 : ℝ) ≤ (64 : ℝ) ^ (3 / 8 : ℝ) := by
            have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
              have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
              rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            rw [h3]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          exact h2.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
        have hprod : Real.sqrt (X : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        nlinarith only [hX38, hprod, Real.sqrt_nonneg (X : ℝ)]
      have h2 : (Q : ℝ) ≤ (N1 : ℝ) :=
        hQ_sqrtX.trans (h1.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans hN1_ge_half))
      exact_mod_cast h2
    have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 := sum_inv_gPhi_le hQ
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
      have h2 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ, hlogX_ge4]) 2
      linarith only [h1, h2]
    -- Part 1: Small primes gnorm p ≤ N1
    have hpart_small : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ((gPiCong N1 d a : ℝ) + 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)) ≤
        2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hpiN1 : (gPi N1 : ℝ) ≤ 20 * (N1 : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (gPi N1 : ℝ) ≤ ((gPrimaryBall N1).card : ℝ)).trans (card_gPrimaryBall_le_twenty (by omega))
      have hcong_disk : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (gPiCong N1 d a : ℝ) ≤
            4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29 := by
        intro d hd
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hsub : (gPrimeBall N1).filter (fun p => d ∣ a - p) ⊆ (gBall N1).filter (fun z => d ∣ z - a) := by
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpb, hdvd⟩
          exact Finset.mem_filter.2 ⟨mem_gBall.2 (mem_gPrimeBall.1 hpb).2, dvd_sub_comm.1 hdvd⟩
        have h1 : (gPiCong N1 d a : ℝ) ≤ (((gBall N1).filter (fun z => d ∣ z - a)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hdisk := (abs_le.1 (congruence_disk_card N1 hd0 a)).2
        have hpi4 : (Real.pi / Real.sqrt 2) * (N1 : ℝ) / (gnorm d : ℝ) ≤ 4 * (N1 : ℝ) / (gnorm d : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hsq1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hp1 : Real.pi / Real.sqrt 2 ≤ Real.pi := div_le_self Real.pi_pos.le hsq1
          nlinarith only [hp1, Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) N1]
        rw [Real.sqrt_div (Nat.cast_nonneg N1), ← mul_div_assoc (10 : ℝ)] at hdisk
        linarith only [h1, hdisk, hpi4]
      have hsum_cong : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ) ≤
          5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have h1 : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gnorm d : ℝ) ≤ 40 * Real.log (X : ℝ) := by
          have hs := sum_inv_gnorm_le hQ
          have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
          linarith only [hs, hlogQ, hlogX_ge4]
        have h2 : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 80 * Real.sqrt (Q : ℝ) :=
          sum_inv_sqrt_gnorm_le hQ
        have h3 : ((gPrimaryBall Q).card : ℝ) ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
        have hbound : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ) ≤
            160 * (N1 : ℝ) * Real.log (X : ℝ) + 800 * Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) + 580 * (Q : ℝ) := by
          calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ)
              ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
                  (4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) :=
                Finset.sum_le_sum hcong_disk
            _ ≤ ∑ d ∈ gPrimaryBall Q,
                  (4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ = 4 * (N1 : ℝ) * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gnorm d : ℝ)) +
                10 * Real.sqrt (N1 : ℝ) * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) +
                29 * ((gPrimaryBall Q).card : ℝ) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
                congr 1; congr 1
                · refine Finset.sum_congr rfl fun d _ => by ring
                · refine Finset.sum_congr rfl fun d _ => by ring
                · ring
            _ ≤ 4 * (N1 : ℝ) * (40 * Real.log (X : ℝ)) +
                10 * Real.sqrt (N1 : ℝ) * (80 * Real.sqrt (Q : ℝ)) + 29 * (20 * (Q : ℝ)) := by
                have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (N1 : ℝ))
                have hb := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 10 * Real.sqrt (N1 : ℝ))
                linarith only [ha, hb, h3]
            _ = 160 * (N1 : ℝ) * Real.log (X : ℝ) + 800 * Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) + 580 * (Q : ℝ) := by ring
        have ht1 : (N1 : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          have hpow : (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 3) := by
            rw [← Real.rpow_add_one hlogX_pos.ne']
            exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
          rw [le_div_iff₀ (by positivity)]
          calc (N1 : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A
              = (N1 : ℝ) * ((Real.log (X : ℝ)) ^ A * Real.log (X : ℝ)) := by ring
            _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) * (Real.log (X : ℝ)) ^ (A + 3) :=
                mul_le_mul hN1_le_r hpow (by positivity) (by positivity)
            _ = (X : ℝ) := div_mul_cancel₀ _ (by positivity)
        have hX34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hlogA : (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans
              (hlog_X8.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
          have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          calc (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ A
              ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hlogA (by positivity)
            _ = (X : ℝ) := hmul
        have ht2 : Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
          have hsqN : Real.sqrt (N1 : ℝ) ≤ Real.sqrt (X : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hN1_ltX.le)
          have hsqQ : Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have h1' : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg Q) (by rwa [← Real.sqrt_eq_rpow]) (by norm_num)
            rwa [← Real.rpow_mul hXpos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1'
          have hmul : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
          exact (mul_le_mul hsqN hsqQ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hmul
        have ht3 : (Q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
          hQ_sqrtX.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        have h5000 : 5000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) = 5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
        linarith only [hbound, ht1, ht2, ht3, hX34, h5000, (by positivity : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A)]
      have hsum_main : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          2 * (gPi N1 : ℝ) / (gPhi d : ℝ) ≤ 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have hpow : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 3) ≤ 1 / (Real.log (X : ℝ)) ^ A := by
          have h1 : (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ (A + 3) := by
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]
            exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by push_cast; linarith)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith only [h1]
        calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)
            ≤ ∑ d ∈ gPrimaryBall Q, 2 * (gPi N1 : ℝ) / (gPhi d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = 2 * (gPi N1 : ℝ) * ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 2 * (20 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))) * (1600 * (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul (by linarith only [hpiN1, hN1_le_r]) hinv_phi
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 64000 * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 3)) := by ring
          _ ≤ 64000 * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 64000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
          _ ≤ 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
              div_le_div_of_nonneg_right (by linarith only [hXpos]) (by positivity)
      rw [Finset.sum_add_distrib]
      have h200 : 5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          45000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) = 2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [hsum_cong, hsum_main, h200, (by positivity : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A)]
    -- Part 2: Large primes N1 < gnorm p ≤ X via Abel summation on Δ(n, d) = gThetaCong n d a - (4/gPhi d) * gTheta n
    let Δ : ℕ → ZInt → ℝ := fun n d => gThetaCong n d a - (2 / (gPhi d : ℝ)) * gTheta n
    -- Uniform bound on ∑_{d ≤ Q, IsCoprime a d} |Δ n d| for all n ∈ [N1, X]
    have hDelta_sum : ∀ n : ℕ, N1 ≤ n → n ≤ X →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d| ≤
          (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
          20 * (Q : ℝ) * Real.log (X : ℝ) := by
      intro n hnN1 hnX
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hQn : Q ≤ n := le_trans hQ_leN1 hnN1
      have hlogn_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          have h2 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
            have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
            have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
              have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
                have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
                rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              exact (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 6 : ℝ) ≤ 3 / 8)).trans
                (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
            have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
              rw [← Real.rpow_add hXpos]; congr 1; norm_num
            nlinarith only [hX38, hmul, Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)]
          exact h2.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans
            (hN1_ge_half.trans (by exact_mod_cast hnN1)))
        have hlog := Real.log_le_log (by positivity) h1
        rwa [Real.log_rpow hXpos] at hlog
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge, hlogX_pos]
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hnX)
      have hQ_n : (Q : ℝ) ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ B0 := by
        have hsqrt_n : Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2)) ≤ Real.sqrt (n : ℝ) := by
          have hn_ge : (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) ≤ (n : ℝ) := by
            have h0 : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := by positivity
            have h1 := hN1_ge_half.trans (by exact_mod_cast hnN1 : (N1 : ℝ) ≤ (n : ℝ))
            linarith only [h0, h1]
          have hsq := Real.sqrt_le_sqrt hn_ge
          have hrew : Real.sqrt ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))) =
              Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hXpos.le]
            have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hsl : Real.sqrt ((Real.log (X : ℝ)) ^ (A + 3)) = (Real.log (X : ℝ)) ^ ((A + 3) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
            rw [hs4, hsl]; ring
          rwa [hrew] at hsq
        have hB_split : (Real.log (X : ℝ)) ^ B =
            (Real.log (X : ℝ)) ^ B0 * (Real.log (X : ℝ)) ^ ((A + 3) / 2) * (Real.log (X : ℝ)) ^ 2 := by
          dsimp only [B]
          rw [Real.rpow_add hlogX_pos, Real.rpow_add hlogX_pos, Real.rpow_two]
        have h2_le_l2 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
        calc (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B := hQ_le
          _ = (Real.sqrt (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2))) /
                (Real.log (X : ℝ)) ^ B0 := by
              rw [hB_split]; field_simp [hlogX_pos.ne']
          _ ≤ (Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2))) /
                (Real.log (X : ℝ)) ^ B0 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right h2_le_l2 (by positivity)
          _ ≤ Real.sqrt (n : ℝ) / (Real.log (X : ℝ)) ^ B0 :=
              div_le_div_of_nonneg_right hsqrt_n (by positivity)
          _ ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ B0 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
                (Real.rpow_le_rpow hlogn_pos.le hlogn_le (by dsimp only [B0, A']; linarith only [hA]))
      have hbv_n := hbv n hn2 Q hQ hQn hQ_n a
      have hpp_n := hpp n X Q hn2 hnX hQ hQX a haX
      have hth_n := hth n hn2
      have htri_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |Δ n d| ≤ |gPsiCong n d a - gThetaCong n d a| + |gPsiCong n d a - 2 * (n : ℝ) / (gPhi d : ℝ)| +
            (2 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| := by
        intro d _
        have heq : Δ n d = -(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 2 * (n : ℝ) / (gPhi d : ℝ)) -
            (2 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ)) := by dsimp only [Δ]; ring
        rw [heq]
        calc |-(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 2 * (n : ℝ) / (gPhi d : ℝ)) -
              (2 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ))|
            ≤ |-(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 2 * (n : ℝ) / (gPhi d : ℝ))| +
              |(2 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ))| := abs_sub _ _
          _ ≤ (|-(gPsiCong n d a - gThetaCong n d a)| + |gPsiCong n d a - 2 * (n : ℝ) / (gPhi d : ℝ)|) +
              (2 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (gPhi d : ℝ))]
              exact (add_le_add (abs_add_le _ _) le_rfl)
          _ = _ := by rw [abs_neg]
      have hbv_X : Cbv * (n : ℝ) / (Real.log (n : ℝ)) ^ A' ≤
          Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' ≤ (Real.log (n : ℝ)) ^ A' :=
          Real.rpow_le_rpow (by positivity) hlogn_ge (by dsimp only [A']; linarith only [hA])
        have h2 : (2 : ℝ) ^ A' ≤ (2 : ℝ) ^ (A + 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [A']; linarith)
        have hrew : Cbv * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' =
            Cbv * (2 : ℝ) ^ A' * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
          rw [Real.mul_rpow (by norm_num) hlogX_pos.le]
          have hinv : ((1 / 2 : ℝ) ^ A')⁻¹ = (2 : ℝ) ^ A' := by
            rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
          dsimp only [A']
          rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Cbv * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)), hinv]; ring
        calc Cbv * (n : ℝ) / (Real.log (n : ℝ)) ^ A'
            ≤ Cbv * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
          _ = Cbv * (2 : ℝ) ^ A' * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := hrew
          _ ≤ Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 hCbv.le) hn_pos.le) (by positivity)
      have hth_X : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (2 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| ≤
          6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A + 4) ≤ (Real.log (n : ℝ)) ^ (A + 4) :=
          Real.rpow_le_rpow (by positivity) hlogn_ge (by linarith only [hA])
        have hrew : Cth * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A + 4) =
            Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4) := by
          rw [Real.mul_rpow (by norm_num) hlogX_pos.le]
          have hinv : ((1 / 2 : ℝ) ^ (A + 4))⁻¹ = (2 : ℝ) ^ (A + 4) := by
            rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
          rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Cth * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4)), hinv]; ring
        have hpow : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 4) = 1 / (Real.log (X : ℝ)) ^ (A + 2) := by
          have ha : (Real.log (X : ℝ)) ^ (A + 4) = (Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
          rw [ha]; field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos (A + 2)).ne']
        calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (2 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)|
            ≤ ∑ d ∈ gPrimaryBall Q, (2 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = 2 * |gTheta n - (n : ℝ)| * ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 4 * (Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4)) *
                (1600 * (Real.log (X : ℝ)) ^ 2) := by
              refine mul_le_mul ?_ hinv_phi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              have := hth_n.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans_eq hrew)
              have habs : 0 ≤ |gTheta n - (n : ℝ)| := abs_nonneg _
              linarith only [this, habs]
          _ = 6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) *
                ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 4)) := by ring
          _ = 6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by rw [hpow]; ring
      have hpp_sub : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |gPsiCong n d a - gThetaCong n d a| ≤
          Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hpp_n
      have h1 := Finset.sum_le_sum htri_d
      simp only [Finset.sum_add_distrib] at h1
      have hcomb : Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) =
          (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
      linarith only [h1, hpp_sub, hbv_n, hbv_X, hth_X, hcomb]
    -- Lower bound on log(N1 + 1)
    have hlogN1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((N1 + 1 : ℕ) : ℝ) := by
        have h2 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
          have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
          have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
            have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
              have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
              rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            exact (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 6 : ℝ) ≤ 3 / 8)).trans
              (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
          have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          nlinarith only [hX38, hmul, Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)]
        exact h2.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans
          (hN1_ge_half.trans (by exact_mod_cast (by omega : N1 ≤ N1 + 1))))
      have hlog := Real.log_le_log (by positivity) h1
      rwa [Real.log_rpow hXpos] at hlog
    have hpp_crush : Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) ≤
        (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
      have hQ_le58 : (Q : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) :=
        hQ_sqrtX.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have hlog_sq : (Real.log (X : ℝ)) ^ (2 * A + 20) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by positivity) hlog_X8 2
        have hL : ((Real.log (X : ℝ)) ^ (A + 10)) ^ 2 = (Real.log (X : ℝ)) ^ (2 * A + 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
        have hR : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; norm_num
        rwa [hL, hR] at hsq
      have hlog_le : (Real.log (X : ℝ)) ^ (2 * A + 8) ≤ (X : ℝ) ^ (3 / 8 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans
          (hlog_sq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      have h1 : (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6) = (Real.log (X : ℝ)) ^ (2 * A + 8) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        have hb : (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6)
            = (X : ℝ) ^ (5 / 8 : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6)) := by ring
          _ = (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 8) := by rw [ha]
          _ ≤ (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (X : ℝ) := hb
      have h2 : (Q : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        have hl : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
        exact mul_le_mul hQ_le58 hl hlogX_pos.le (by positivity)
      have hcomb : Cpp * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) +
          20 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) =
          (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by ring
      nlinarith only [h1, h2, hCpp, hcomb]
    let MΔ : ℝ := (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) + 2 * (Cpp + 20)
    have hMΔ_pos : 0 < MΔ := by dsimp only [MΔ]; positivity
    have hDelta_clean : ∀ n : ℕ, N1 ≤ n → n ≤ X →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d| ≤
          MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
      intro n hnN1 hnX
      have h1 := hDelta_sum n hnN1 hnX
      have hX_le_n : (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) ≤ 2 * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have hstep1 : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) ≤ 2 * (n : ℝ) := by
          have : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
          linarith only [hN1_ge_half, this]
        have hpow : (Real.log (X : ℝ)) ^ (2 * A + 6) =
            (Real.log (X : ℝ)) ^ (A + 3) * (Real.log (X : ℝ)) ^ (A + 3) := by
          rw [← Real.rpow_add hlogX_pos]; congr 1; ring
        have hpow_le : (Real.log (X : ℝ)) ^ (A + 2) ≤ (Real.log (X : ℝ)) ^ (A + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        calc (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)
            = ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) / (Real.log (X : ℝ)) ^ (A + 3) := by
              rw [hpow, div_mul_eq_div_div]
          _ ≤ (2 * (n : ℝ)) / (Real.log (X : ℝ)) ^ (A + 3) :=
              div_le_div_of_nonneg_right hstep1 (by positivity)
          _ ≤ (2 * (n : ℝ)) / (Real.log (X : ℝ)) ^ (A + 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have hpp_n : Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) ≤
          2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have hmul := mul_le_mul_of_nonneg_left hX_le_n (by linarith only [hCpp] : 0 ≤ Cpp + 20)
        have hrew : (Cpp + 20) * (2 * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) =
            2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
        have hrew2 : (Cpp + 20) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) =
            (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by ring
        linarith only [hpp_crush, hmul, hrew, hrew2]
      have hcomb : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) =
          MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by dsimp only [MΔ]; ring
      linarith only [h1, hpp_n, hcomb]
    -- Bound tail sum over d via extracted helper
    have hpart_tail : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
         ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
        10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      bv_primeBall_tail_bound hA hMΔ_pos hN1_ge8 hN1_ltX hlogX_ge4 hlogN1_ge a hDelta_clean
    -- Combine small and tail parts
    have htri_tot : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ((gPiCong N1 d a : ℝ) + 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))) +
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
           ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ => ?_
      have h1 : |(gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)| ≤
          (gPiCong N1 d a : ℝ) + 2 * (gPi N1 : ℝ) / (gPhi d : ℝ) := by
        have ha : (0 : ℝ) ≤ (gPiCong N1 d a : ℝ) := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ 2 * (gPi N1 : ℝ) / (gPhi d : ℝ) := by positivity
        rw [abs_le]; constructor <;> linarith only [ha, hb]
      have h2 := abs_add_le ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))
        (((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
         ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)))
      have hrew : ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)) +
          (((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
           ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))) =
          (gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ) := by ring
      rw [hrew] at h2
      linarith only [h1, h2]
    have hC_ge : 2 * 10 ^ 5 + 10 * MΔ ≤ Cbig := by
      have h2pow : (2 : ℝ) ^ (A + 4) ≤ (2 : ℝ) ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (A + 6) :=
        Real.one_le_rpow (by norm_num) (by linarith only [hA])
      have hM_le : MΔ ≤ (6400 * (Cbv + Cth + Cpp + 1)) * (2 : ℝ) ^ (A + 6) := by
        dsimp only [MΔ]
        have h1 : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) ≤ 6400 * (Cbv + Cth) * (2 : ℝ) ^ (A + 6) := by
          have : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) ≤ (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 6) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
          nlinarith only [this, hCbv, hCth, h2ge1]
        have h2 : 2 * (Cpp + 20) ≤ 6400 * (Cpp + 1) * (2 : ℝ) ^ (A + 6) := by
          nlinarith only [hCpp, h2ge1]
        linarith only [h1, h2]
      dsimp only [Cbig]
      nlinarith only [hM_le, h2ge1, hCbv, hCth, hCpp]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hcomb : 2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (2 * 10 ^ 5 + 10 * MΔ) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)|
        ≤ (2 * 10 ^ 5 + 10 * MΔ) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          linarith only [htri_tot, hpart_small, hpart_tail, hcomb]
      _ ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hXpos.le) (Real.rpow_nonneg hlogX_pos.le A)
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (Real.rpow_nonneg hlogX_pos.le A)

/-! ### Section 5: Chen Bilinear Bombieri–Vinogradov Theorem -/

/-- A primary Gaussian integer `m = primary (q₂ * q₃)` is a Chen biprime of lower threshold `y`
if `q₂, q₃` are primary primes with `y ≤ gnorm q₂ ≤ gnorm q₃`. -/
def IsChenBimodule (y : ℕ) (m : ZInt) : Prop :=
  IsPrimary m ∧ ∃ q₂ q₃ : ZInt,
    IsPrimaryPrime q₂ ∧ IsPrimaryPrime q₃ ∧
    y ≤ gnorm q₂ ∧ gnorm q₂ ≤ gnorm q₃ ∧ m = primary (q₂ * q₃)

/-- Count of Chen triples `(u, m, k)` with `IsChenBimodule y m`, `IsPrimaryPrime k`,
`z ≤ gnorm k < y`, `gnorm m * gnorm k ≤ X`, and `d ∣ a - u * m * k`. -/
def gChenBilinCount (X z y : ℕ) (d a : ZInt) : ℕ :=
  (((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).filter (fun t =>
    IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
    gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2)).card

/-- Total count of Chen triples `(u, m, k)` without congruence restriction. -/
def gChenBilinTotal (X z y : ℕ) : ℕ :=
  2 * ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
    IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
    gnorm t.1 * gnorm t.2 ≤ X)).card

/-- Bilinear Bombieri–Vinogradov theorem for Chen's triple-prime set `B̃`. -/
theorem gaussian_bv_chen_bilinear (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
        ∀ z y : ℕ, (X : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) → (y : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) →
          ∀ a : ZInt,
            ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
              |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let B : ℝ := 5 * A + 700
  obtain ⟨Csw, hCsw1, hsw⟩ := gaussian_sw_primaryPrimes_uniform (10 * A + 1400) B (1 / 10)
    (by linarith only [hA]) (by dsimp only [B]; linarith only [hA]) (by norm_num) (by norm_num)
  obtain ⟨Cbil, hCbil, hbil⟩ := gaussian_bilinear_bv A (1 / 10) 1 1 (2 * Csw)
    hA (by norm_num) (by norm_num) le_rfl le_rfl (by linarith only [hCsw1])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 6) (by norm_num : (0 : ℝ) < 1 / 10)
  have hev2 : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ x := eventually_ge_atTop _
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 16 ⌈X0⌉₊
  let Csmall : ℝ := 10 ^ 6 * (N0 : ℝ) ^ 3 * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := Cbil + 10 ^ 9
  refine ⟨B, max Csmall Cbig, by dsimp only [B]; linarith only [hA],
    lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le z y hz_ge hy_le a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hzy : y ≤ z
  · -- Empty range: z ≤ gnorm k < y is impossible, so both counts are 0
    have h0 : ∀ d : ZInt, gChenBilinCount X z y d a = 0 ∧ gChenBilinTotal X z y = 0 := by
      intro d
      constructor
      · unfold gChenBilinCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ h; omega
      · unfold gChenBilinTotal
        have : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
            IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
            gnorm t.1 * gnorm t.2 ≤ X)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ h; omega
        rw [this, mul_zero]
    have hsum0 : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [(h0 d).1, (h0 d).2]; simp
    rw [hsum0]
    have hCpos : 0 < max Csmall Cbig :=
      lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _)
    positivity
  push_neg at hzy
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hz_ge
    exact_mod_cast h1
  have hy_leX : y ≤ X := by
    have h1 : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    exact_mod_cast (hy_le.trans h1)
  have hXz_le : ((X / z : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h1 : ((X / z : ℕ) : ℝ) ≤ (X : ℝ) / (z : ℝ) := by
      rw [le_div_iff₀ hz_pos]; exact_mod_cast Nat.div_mul_le_self X z
    have h2 : (X : ℝ) / (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      rw [Real.rpow_sub hXpos, Real.rpow_one]
    exact h1.trans ((div_le_div_of_nonneg_left hXpos.le (by positivity) hz_ge).trans_eq h2)
  -- Express gChenBilinCount as (gBilinearCongSum X (X / z) y α β d a).re
  let α : ZInt → ℂ := fun m => if IsChenBimodule y m then (1 : ℂ) else 0
  let β : ZInt → ℂ := fun k => if IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y then (1 : ℂ) else 0
  have hcong_eq : ∀ d : ZInt,
      (gChenBilinCount X z y d a : ℝ) = (gBilinearCongSum X (X / z) y α β d a).re := by
    intro d
    unfold gBilinearCongSum gChenBilinCount
    rw [Complex.re_sum]
    have hinner : ∀ u ∈ gUnits,
        (∑ m ∈ gPrimaryBall (X / z),
          ∑ k ∈ (gPrimaryBall y).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
            α m * β k).re =
        ∑ m ∈ gPrimaryBall (X / z), ∑ k ∈ gPrimaryBall y,
          if IsChenBimodule y m ∧ IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y ∧
            gnorm m * gnorm k ≤ X ∧ d ∣ a - u * m * k then (1 : ℝ) else 0 := by
      intro u _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmod : gModMk d (u * m * k) = gModMk d a ↔ d ∣ a - u * m * k := by
        rw [gModMk_eq_iff, dvd_sub_comm]
      dsimp only [α, β]
      simp only [hmod]
      by_cases h1 : IsChenBimodule y m <;> by_cases h2 : IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y <;>
        by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : d ∣ a - u * m * k <;>
        simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
    have hfilt : ((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).filter (fun t =>
        IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
        gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2) =
        ((gUnits ×ˢ gPrimaryBall (X / z)) ×ˢ gPrimaryBall y).filter (fun t =>
        IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
        gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_product, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hu, hmp, _⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
        have hm_le : gnorm t.1.2 ≤ X / z := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]
          exact (Nat.mul_le_mul_left _ hzk).trans hmkX
        exact ⟨⟨⟨hu, hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
      · rintro ⟨⟨⟨hu, hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
        exact ⟨⟨⟨hu, hmp, le_trans hm_le (Nat.div_le_self X z)⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
    rw [hfilt]; simp
  -- Apply gaussian_bilinear_bv to α, β
  have hbil_main : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖ ≤
      Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    refine hbil X hX Q hQ hQX hQ_le (X / z) y hXz_le
      (by rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] : (y : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)))
      α β ?_ ?_ ?_ ?_ a
    · intro m hm
      dsimp only [α]
      have hm0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
      have htau1 : (1 : ℝ) ≤ (gTau m : ℝ) := by
        exact_mod_cast (Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hm0, isPrimary_one, one_dvd m⟩⟩ : 1 ≤ gTau m)
      split_ifs
      · rw [norm_one, one_mul]; exact htau1
      · rw [norm_zero]; positivity
    · intro k _
      dsimp only [β]
      split_ifs
      · rw [norm_one, one_mul]; linarith only [hlogX_pos]
      · rw [norm_zero]; positivity
    · intro T hTy c hcp _ hc_le χ hprim he hχ
      let T' : ℕ := min T (y - 1)
      by_cases hTz : T' < z
      · have hzero : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkT := (mem_gPrimaryBall.1 hk).2
          have hnot : ¬ (IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y) := by
            rintro ⟨_, h1, h2⟩; dsimp only [T'] at hTz; omega
          simp [β, hnot]
        rw [hzero, norm_zero]; positivity
      · push_neg at hTz
        have hsub : gPrimaryPrimes (z - 1) ⊆ gPrimaryPrimes T' := fun k hk =>
          mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hk).1, by have := (mem_gPrimaryPrimes.1 hk).2; omega⟩
        have hrew : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k =
            (∑ k ∈ gPrimaryPrimes T', gCharEval χ k) - (∑ k ∈ gPrimaryPrimes (z - 1), gCharEval χ k) := by
          rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
          have hfilt : (gPrimaryBall T).filter (fun k => IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y) =
              gPrimaryPrimes T' \ gPrimaryPrimes (z - 1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryBall, mem_gPrimaryPrimes]
            constructor
            · rintro ⟨⟨_, hkT⟩, hkp, hzk, hky⟩
              exact ⟨⟨hkp, by dsimp only [T']; omega⟩, fun h => by omega⟩
            · rintro ⟨⟨hkp, hkT'⟩, hnot⟩
              refine ⟨⟨hkp.1, le_trans hkT' (min_le_left _ _)⟩, hkp, ?_, ?_⟩
              · by_contra hlt; exact hnot ⟨hkp, by omega⟩
              · have := le_trans hkT' (min_le_right T (y - 1)); omega
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [β]; split_ifs <;> simp
        rw [hrew]
        have hT'_leX : T' ≤ X := le_trans (min_le_left _ _) (le_trans hTy hy_leX)
        have hz1_leX : z - 1 ≤ X := le_trans (by omega) hT'_leX
        have hb1 := hsw X hX T' hT'_leX c hcp hc_le χ hprim he hχ
        have hb2 := hsw X hX (z - 1) hz1_leX c hcp hc_le χ hprim he hχ
        have hT'_leT : (T' : ℝ) ≤ (T : ℝ) := by exact_mod_cast min_le_left T (y - 1)
        have hz1_leT : ((z - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
          have : z - 1 ≤ T := le_trans (by omega : z - 1 ≤ T') (min_le_left _ _)
          exact_mod_cast this
        have h1 : Csw * (T' : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
            Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT'_leT (by positivity)) (by positivity)
        have h2 : Csw * ((z - 1 : ℕ) : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
            Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz1_leT (by positivity)) (by positivity)
        have htri := norm_sub_le (∑ k ∈ gPrimaryPrimes T', gCharEval χ k)
          (∑ k ∈ gPrimaryPrimes (z - 1), gCharEval χ k)
        have hcomb : (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) +
            (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) =
            2 * Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            2 * Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1) := by ring
        linarith only [htri, hb1, hb2, h1, h2, hcomb]
    · -- Multiplicative shift for primary primes: if primary (h * k') is prime and gnorm h ≥ 2, then k' = 1!
      intro h hhp hh2 T _ c hcp _ _ χ _ _ _
      have hsub : (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0) ⊆ {1} := by
        intro k' hk'
        rcases Finset.mem_filter.1 hk' with ⟨hk'b, hne⟩
        have hk'p := (mem_gPrimaryBall.1 hk'b).1
        have hpr : IsPrimaryPrime (primary (h * k')) := by
          dsimp only [β] at hne
          by_contra hnot
          apply hne
          have : ¬ (IsPrimaryPrime (primary (h * k')) ∧ z ≤ gnorm (primary (h * k')) ∧
              gnorm (primary (h * k')) < y) := fun hx => hnot hx.1
          simp [this]
        have hmul_pr : Prime (h * k') := prime_primary_iff.1 hpr.2
        have hirr : Irreducible (h * k') := hmul_pr.irreducible
        have hnotu : ¬ IsUnit h := by rw [isUnit_iff_gnorm_eq_one]; omega
        have hk'u : IsUnit k' := (hirr.isUnit_or_isUnit rfl).resolve_left hnotu
        have hk'1 : k' = 1 := primary_unique hk'p isPrimary_one (associated_one_iff_isUnit.2 hk'u)
        exact Finset.mem_singleton.2 hk'1
      have hcard_le1 : ((gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      calc ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖
          ≤ ∑ k' ∈ gPrimaryBall (T / gnorm h), ‖β (primary (h * k')) * gCharEval χ k'‖ := norm_sum_le _ _
        _ = ∑ k' ∈ (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0),
              ‖β (primary (h * k')) * gCharEval χ k'‖ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k' hk' hnot => ?_
            have h0 : β (primary (h * k')) = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hk', hne⟩)
            simp [h0]
        _ ≤ ∑ _k' ∈ (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            rw [norm_mul]
            have h1 : ‖β (primary (h * k'))‖ ≤ 1 := by dsimp only [β]; split_ifs <;> simp
            have h2 := norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k'
            calc ‖β (primary (h * k'))‖ * ‖gCharEval χ k'‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (((gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0)).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard_le1
        _ ≤ 1 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith only [hlogX_pos]
  -- Non-coprime defect between (gBilinearMainSum X (X / z) y α β d).re and (gChenBilinTotal X z y : ℝ) / gPhi d
  have hnc_per_d : ∀ d ∈ gPrimaryBall Q,
      |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        (2 / (gPhi d : ℝ)) * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := by
    intro d hd
    have hdp := (mem_gPrimaryBall.1 hd).1
    have hd0 := isPrimary_ne_zero hdp
    have hdX : gnorm d ≤ X := le_trans (mem_gPrimaryBall.1 hd).2 hQX
    -- Rewrite both terms as (4 / gPhi d) * cardinalities of subsets of P = (gPrimaryBall (X/z) ×ˢ gPrimaryBall y).filter ...
    let P := (gPrimaryBall (X / z) ×ˢ gPrimaryBall y).filter (fun t =>
      IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧ gnorm t.1 * gnorm t.2 ≤ X)
    have hP_tot : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) = (2 / (gPhi d : ℝ)) * (P.card : ℝ) := by
      have hP_eq : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧ gnorm t.1 * gnorm t.2 ≤ X)) = P := by
        ext t; simp only [P, Finset.mem_filter, Finset.mem_product, mem_gPrimaryBall]
        constructor
        · rintro ⟨⟨⟨hmp, _⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
          have hm_le : gnorm t.1 ≤ X / z := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]; exact (Nat.mul_le_mul_left _ hzk).trans hmkX
          exact ⟨⟨⟨hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
        · rintro ⟨⟨⟨hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
          exact ⟨⟨⟨hmp, le_trans hm_le (Nat.div_le_self X z)⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
      unfold gChenBilinTotal
      rw [hP_eq]; push_cast; ring
    have hP_main : (gBilinearMainSum X (X / z) y α β d).re =
        (2 / (gPhi d : ℝ)) * ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) := by
      unfold gBilinearMainSum
      have hcast : (2 / (gPhi d : ℂ)) = ((2 / (gPhi d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      have hinner : ∀ m ∈ gPrimaryBall (X / z),
          (∑ k ∈ (gPrimaryBall y).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d), α m * β k).re =
          ∑ k ∈ gPrimaryBall y,
            if IsChenBimodule y m ∧ IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y ∧
              gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d then (1 : ℝ) else 0 := by
        intro m _
        rw [Complex.re_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [α, β]
        by_cases h1 : IsChenBimodule y m <;> by_cases h2 : IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y <;>
          by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : IsCoprime (m * k) d <;>
          simp [h1, h2, h3, h4]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
      have hfilt : (gPrimaryBall (X / z) ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X ∧ IsCoprime (t.1 * t.2) d) =
          P.filter (fun t => IsCoprime (t.1 * t.2) d) := by
        ext t; simp only [P, Finset.mem_filter]; tauto
      rw [hfilt]; simp
    have hdiff_card : (P.card : ℝ) - ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) =
        ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun t => IsCoprime (t.1 * t.2) d)
      have hc : ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) +
          ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) = (P.card : ℝ) := by exact_mod_cast h
      linarith only [hc]
    rw [hP_main, hP_tot, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (gPhi d : ℝ)),
      abs_sub_comm, hdiff_card, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc (2 / (gPhi d : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Every t = (m, k) ∈ P with ¬ IsCoprime (m * k) d has some p ∈ gPrimeFactors d with z ≤ gnorm p and (p ∣ m ∨ p = k)
    let badP := (gPrimeFactors d).filter (fun p => z ≤ gnorm p)
    have hsub_union : P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d) ⊆
        badP.biUnion (fun p => P.filter (fun t => p ∣ t.1 ∨ p = t.2)) := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htP, hnc⟩
      rcases Finset.mem_filter.1 htP with ⟨hpr, hcb, hkp, hzk, _, _⟩
      have hm0 := isPrimary_ne_zero hcb.1
      have hk0 := isPrimary_ne_zero hkp.1
      -- Extract a common primary prime factor p of m * k and d
      have hex : ∃ p ∈ gPrimeFactors d, p ∣ t.1 * t.2 := by
        by_contra hnone
        push_neg at hnone
        apply hnc
        rw [← gCoprime_iff_isCoprime (mul_ne_zero hm0 hk0) hd0]
        refine ⟨mul_ne_zero hm0 hk0, hd0, Finset.disjoint_left.2 fun p hpmk hpd => ?_⟩
        exact hnone p hpd (mem_gPrimeFactors.1 hpmk).2.2
      obtain ⟨p, hpd, hpmk⟩ := hex
      have hpp := (mem_gPrimeFactors.1 hpd).2.1
      have hdiv_or : p ∣ t.1 ∨ p ∣ t.2 := hpp.2.dvd_or_dvd hpmk
      rcases hdiv_or with hpm | hpk
      · rcases hcb.2 with ⟨q2, q3, hq2, hq3, hq2y, hq23, hmeq⟩
        have hpm' : p ∣ q2 * q3 := by
          rw [hmeq, (primary_associated _).dvd_iff_dvd_right] at hpm; exact hpm
        have hzp : z ≤ gnorm p := by
          rcases hpp.2.dvd_or_dvd hpm' with hpq2 | hpq3
          · have hass : Associated p q2 := assoc_of_prime_dvd_prime hpp.2 hq2.2 hpq2
            have heq : p = q2 := primary_unique hpp.1 hq2.1 hass
            rw [heq]; omega
          · have hass : Associated p q3 := assoc_of_prime_dvd_prime hpp.2 hq3.2 hpq3
            have heq : p = q3 := primary_unique hpp.1 hq3.1 hass
            rw [heq]; omega
        exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpd, hzp⟩, Finset.mem_filter.2 ⟨htP, Or.inl hpm⟩⟩
      · have hass : Associated p t.2 := assoc_of_prime_dvd_prime hpp.2 hkp.2 hpk
        have heq : p = t.2 := primary_unique hpp.1 hkp.1 hass
        exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpd, by rw [heq]; exact hzk⟩,
          Finset.mem_filter.2 ⟨htP, Or.inr heq⟩⟩
    have hcard_badP : (badP.card : ℝ) ≤ 2 * Real.log ((X : ℝ) + 1) := by
      have h2pow : 2 ^ (gPrimeFactors d).card ≤ gnorm d := by
        have h1 : ∏ p ∈ gPrimeFactors d, 2 ≤ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          have hp2 := gnorm_prime_ge_two hpp.2
          have hv : 1 ≤ gVal d p := (gVal_pos_iff hd0 hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
          calc 2 ≤ gnorm p := hp2
            _ = gnorm p ^ 1 := (pow_one _).symm
            _ ≤ gnorm p ^ gVal d p := Nat.pow_le_pow_right (by omega) hv
        rw [Finset.prod_const, ← gnorm_eq_prod_gPrimeFactors hd0] at h1
        exact h1
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
        have hlog := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at hlog
      have h2leX : (2 : ℝ) ^ (gPrimeFactors d).card ≤ (X : ℝ) + 1 := by
        have h1 : (2 : ℕ) ^ (gPrimeFactors d).card ≤ X + 1 := le_trans h2pow (by omega)
        exact_mod_cast h1
      have hlog := Real.log_le_log (by positivity) h2leX
      rw [Real.log_pow] at hlog
      have hsub : (badP.card : ℝ) ≤ ((gPrimeFactors d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      nlinarith only [hlog2_ge, hlog, hsub]
    have hper_p : ∀ p ∈ badP,
        ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) ≤
          420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpd, hzp⟩
      have hpp := (mem_gPrimeFactors.1 hpd).2.1
      have hp0 := isPrimary_ne_zero hpp.1
      have hp_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (gnorm_pos_iff p).2 hp0
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have h1 : ((P.filter (fun t => p = t.2)).card : ℝ) ≤ 20 * ((X : ℝ) / (z : ℝ)) := by
        have hinj : (P.filter (fun t => p = t.2)).card ≤ (gPrimaryBall (X / gnorm p)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun t ht => ?_) (fun t1 ht1 t2 ht2 hfst => ?_)
          · rcases Finset.mem_filter.1 ht with ⟨htP, hpeq⟩
            rcases Finset.mem_filter.1 htP with ⟨hpr, _, _, _, _, hmkX⟩
            have hmp := (mem_gPrimaryBall.1 (Finset.mem_product.1 hpr).1).1
            refine mem_gPrimaryBall.2 ⟨hmp, ?_⟩
            rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff p).2 hp0), hpeq]
            exact hmkX
          · have hs1 := (Finset.mem_filter.1 ht1).2
            have hs2 := (Finset.mem_filter.1 ht2).2
            exact Prod.ext hfst (hs1.symm.trans hs2)
        have hle : ((gPrimaryBall (X / gnorm p)).card : ℝ) ≤ 20 * ((X : ℝ) / (z : ℝ)) := by
          by_cases h0 : X / gnorm p = 0
          · have hempty : gPrimaryBall 0 = ∅ := by
              ext m; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
              rintro ⟨hmp, hm0⟩; have := (gnorm_pos_iff m).2 (isPrimary_ne_zero hmp); omega
            rw [h0, hempty, Finset.card_empty, Nat.cast_zero]; positivity
          · have h20 := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 h0)
            have hdiv : ((X / gnorm p : ℕ) : ℝ) ≤ (X : ℝ) / (z : ℝ) := by
              have ha : ((X / gnorm p : ℕ) : ℝ) ≤ (X : ℝ) / (gnorm p : ℝ) := by
                rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self X (gnorm p)
              exact ha.trans (div_le_div_of_nonneg_left hXpos.le hz_pos (by exact_mod_cast hzp))
            linarith only [h20, hdiv]
        exact (by exact_mod_cast hinj : ((P.filter (fun t => p = t.2)).card : ℝ) ≤ _).trans hle
      have h2 : ((P.filter (fun t => p ∣ t.1)).card : ℝ) ≤
          400 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
        -- Fiber over k ∈ gPrimaryBall X: for each k, m = primary(p * r) with r ∈ gPrimaryBall (X / (gnorm p * gnorm k))
        have hfib : ((P.filter (fun t => p ∣ t.1)).card : ℝ) =
            ∑ k ∈ gPrimaryBall X, (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) := by
          have h1' : ((P.filter (fun t => p ∣ t.1)).card : ℝ) = ∑ _t ∈ P.filter (fun t => p ∣ t.1), (1 : ℝ) := by simp
          rw [h1']; symm
          have h2' : ∑ k ∈ gPrimaryBall X,
              ∑ _t ∈ (P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k), (1 : ℝ) =
              ∑ _t ∈ P.filter (fun t => p ∣ t.1), (1 : ℝ) := by
            refine Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _
            have hkb := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1).2
            exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hkb).1, le_trans (mem_gPrimaryBall.1 hkb).2 hy_leX⟩
          simpa using h2'
        rw [hfib]
        have hper_k : ∀ k ∈ gPrimaryBall X,
            (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) ≤
              20 * ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by
          intro k hk
          have hk0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hk).1
          have hk_pos : (0 : ℝ) < (gnorm k : ℝ) := by exact_mod_cast (gnorm_pos_iff k).2 hk0
          have hinj : ((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card ≤
              (gPrimaryBall (X / (gnorm p * gnorm k))).card := by
            refine Finset.card_le_card_of_injOn (fun t => primary (t.1 / p)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 hq => ?_)
            · rcases Finset.mem_filter.1 ht with ⟨ht1, hkeq⟩
              rcases Finset.mem_filter.1 ht1 with ⟨htP, hpm⟩
              rcases Finset.mem_filter.1 htP with ⟨hpr, hcb, _, _, _, hmkX⟩
              have hm0 := isPrimary_ne_zero hcb.1
              have hdiv : p ∈ gDivisors t.1 := mem_gDivisors.2 ⟨hm0, hpp.1, hpm⟩
              have hqp := (mem_gDivisors.1 (cofactor_mem_gDivisors hdiv)).2.1
              refine mem_gPrimaryBall.2 ⟨hqp, ?_⟩
              rw [Nat.le_div_iff_mul_le (Nat.mul_pos ((gnorm_pos_iff p).2 hp0) ((gnorm_pos_iff k).2 hk0))]
              have hgn := gnorm_eq_mul_cofactor hdiv
              rw [← hkeq]
              calc gnorm (primary (t.1 / p)) * (gnorm p * gnorm t.2)
                  = (gnorm p * gnorm (primary (t.1 / p))) * gnorm t.2 := by ring
                _ = gnorm t.1 * gnorm t.2 := by rw [← hgn]
                _ ≤ X := hmkX
            · rcases Finset.mem_filter.1 ht1 with ⟨ht1a, hk1⟩
              rcases Finset.mem_filter.1 ht2 with ⟨ht2a, hk2⟩
              rcases Finset.mem_filter.1 ht1a with ⟨htP1, hpm1⟩
              rcases Finset.mem_filter.1 ht2a with ⟨htP2, hpm2⟩
              have hm1p := (Finset.mem_filter.1 htP1).2.1.1
              have hm2p := (Finset.mem_filter.1 htP2).2.1.1
              have h1' := primary_mul_cofactor (mem_gDivisors.2 ⟨isPrimary_ne_zero hm1p, hpp.1, hpm1⟩)
              have h2' := primary_mul_cofactor (mem_gDivisors.2 ⟨isPrimary_ne_zero hm2p, hpp.1, hpm2⟩)
              rw [primary_eq_self hm1p] at h1'; rw [primary_eq_self hm2p] at h2'
              dsimp only at hq
              rw [hq] at h1'
              exact Prod.ext (h1'.symm.trans h2') (hk1.trans hk2.symm)
          by_cases h0 : X / (gnorm p * gnorm k) = 0
          · have hempty : gPrimaryBall 0 = ∅ := by
              ext r; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
              rintro ⟨hrp, hr0⟩; have := (gnorm_pos_iff r).2 (isPrimary_ne_zero hrp); omega
            have hc0 : ((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card = 0 := by
              rw [h0, hempty, Finset.card_empty] at hinj; omega
            rw [hc0, Nat.cast_zero]; positivity
          · have h20 := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 h0)
            have hdiv : ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by
              have ha : ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ (X : ℝ) / ((gnorm p : ℝ) * (gnorm k : ℝ)) := by
                rw [le_div_iff₀ (mul_pos hp_pos hk_pos)]
                exact_mod_cast Nat.div_mul_le_self X (gnorm p * gnorm k)
              have hb : (X : ℝ) / ((gnorm p : ℝ) * (gnorm k : ℝ)) ≤ (X : ℝ) / ((z : ℝ) * (gnorm k : ℝ)) :=
                div_le_div_of_nonneg_left hXpos.le (mul_pos hz_pos hk_pos)
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hzp) hk_pos.le)
              calc ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ (X : ℝ) / ((z : ℝ) * (gnorm k : ℝ)) := ha.trans hb
                _ = ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by ring
            have hcast : (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) ≤
                ((gPrimaryBall (X / (gnorm p * gnorm k))).card : ℝ) := by exact_mod_cast hinj
            linarith only [hcast, h20, hdiv]
        calc ∑ k ∈ gPrimaryBall X, (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ)
            ≤ ∑ k ∈ gPrimaryBall X, 20 * ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) :=
              Finset.sum_le_sum hper_k
          _ = 20 * ((X : ℝ) / (z : ℝ)) * ∑ k ∈ gPrimaryBall X, (1 : ℝ) / (gnorm k : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ 20 * ((X : ℝ) / (z : ℝ)) * (20 * (Real.log (X : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (sum_inv_gnorm_le (by omega)) (by positivity)
          _ = 400 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by ring
      have hunion : (P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card ≤
          (P.filter (fun t => p ∣ t.1)).card + (P.filter (fun t => p = t.2)).card := by
        have hsub' : P.filter (fun t => p ∣ t.1 ∨ p = t.2) ⊆
            P.filter (fun t => p ∣ t.1) ∪ P.filter (fun t => p = t.2) := by
          intro t ht
          rcases Finset.mem_filter.1 ht with ⟨htP, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htP, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨htP, h2⟩)
        exact (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      have hunion' : ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) ≤
          ((P.filter (fun t => p ∣ t.1)).card : ℝ) + ((P.filter (fun t => p = t.2)).card : ℝ) := by
        exact_mod_cast hunion
      have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
      have h1' : 20 * ((X : ℝ) / (z : ℝ)) ≤ 20 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
        nlinarith only [hlog1, (by positivity : 0 ≤ (X : ℝ) / (z : ℝ))]
      linarith only [hunion', h1, h1', h2]
    have hbiU : ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) ≤
        ∑ p ∈ badP, ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
      exact_mod_cast h1
    calc ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ)
        ≤ ∑ p ∈ badP, ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) := hbiU
      _ ≤ ∑ _p ∈ badP, (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := Finset.sum_le_sum hper_p
      _ = (badP.card : ℝ) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_badP (by positivity)
  -- Now finish small X ≤ N0 vs large X > N0
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have htot_le : (gChenBilinTotal X z y : ℝ) ≤ 4 * (20 * (X : ℝ)) * (20 * (X : ℝ)) := by
      unfold gChenBilinTotal
      have h1 : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X)).card ≤ (gPrimaryBall X ×ˢ gPrimaryBall y).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ((gPrimaryBall X ×ˢ gPrimaryBall y).card : ℝ) ≤ (20 * (X : ℝ)) * (20 * (X : ℝ)) := by
        rw [Finset.card_product, Nat.cast_mul]
        have ha := card_gPrimaryBall_le_twenty (by omega : 1 ≤ X)
        have hb : ((gPrimaryBall y).card : ℝ) ≤ 20 * (X : ℝ) :=
          (by exact_mod_cast Finset.card_le_card (fun k hk =>
            mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hy_leX⟩) :
            ((gPrimaryBall y).card : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans ha
        exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
      have h1' : (((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X)).card : ℝ) ≤ ((gPrimaryBall X ×ˢ gPrimaryBall y).card : ℝ) := by
        exact_mod_cast h1
      push_cast; linarith only [h1', h2]
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
          3200 * (X : ℝ) ^ 2 := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hcnt_le : (gChenBilinCount X z y d a : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
        have h1 : gChenBilinCount X z y d a ≤
            ((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).card : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
          rw [Finset.card_product, Finset.card_product, card_gUnits, Nat.cast_mul, Nat.cast_mul]
          have ha := card_gPrimaryBall_le_twenty (by omega : 1 ≤ X)
          have hb : ((gPrimaryBall y).card : ℝ) ≤ 20 * (X : ℝ) :=
            (by exact_mod_cast Finset.card_le_card (fun k hk =>
              mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hy_leX⟩) :
              ((gPrimaryBall y).card : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans ha
          have hmul := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
          push_cast; nlinarith only [hmul]
        exact (by exact_mod_cast h1 : (gChenBilinCount X z y d a : ℝ) ≤ _).trans h2
      have hmain_le : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
        have hdiv : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) ≤ (gChenBilinTotal X z y : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hphi1
        linarith only [hdiv, htot_le]
      rw [abs_le]
      constructor <;> linarith only [hcnt_le, hmain_le,
        (Nat.cast_nonneg (gChenBilinCount X z y d a) : (0 : ℝ) ≤ (gChenBilinCount X z y d a : ℝ)),
        (by positivity : 0 ≤ (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h2 := card_gPrimaryBall_le_twenty hQ
      have h3 : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
      linarith only [h1, h2, h3]
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    have hX_leN : (X : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hsmall
    have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
      have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 16) (le_max_left _ _)
      exact_mod_cast this
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 3200 * (X : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (3200 * (X : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (3200 * ((N0 : ℝ) * (X : ℝ))) := by
          have hxsq : (X : ℝ) ^ 2 ≤ (N0 : ℝ) * (X : ℝ) := by nlinarith only [hX_leN, hXpos]
          exact mul_le_mul hcardQ (by linarith only [hxsq]) (by positivity) (by positivity)
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN23 : (N0 : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 3 := by nlinarith only [hN01]
          have hpow_nn : 0 ≤ (Real.log (N0 : ℝ)) ^ A := Real.rpow_nonneg (Real.log_nonneg hN01) A
          calc (20 * (N0 : ℝ)) * (3200 * ((N0 : ℝ) * (X : ℝ))) * (Real.log (X : ℝ)) ^ A
              ≤ 64000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ)) ^ A * (X : ℝ) := by
                have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 64000 * (N0 : ℝ) ^ 2 * (X : ℝ))
                linarith only [this]
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                nlinarith only [hN23, hpow_nn]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Large X > N0 ≥ 16
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X10, hX_exp2⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 2) hX_exp2
      rwa [Real.log_exp] at this
    have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 := sum_inv_gPhi_le hQ
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
      have h2 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ, hlogX_ge2]) 2
      linarith only [h1, h2]
    have hnc_sum : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hlogX1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
        have h1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith only [hX1]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hXpos.ne'] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this]
        linarith only [h2, hlog2, hlogX_ge2]
      have hlog_p1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlogX_ge2]
      have hX_div_z : (X : ℝ) / (z : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
        calc (X : ℝ) / (z : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (1 / 10 : ℝ) :=
              div_le_div_of_nonneg_left hXpos.le (by positivity) hz_ge
          _ = (X : ℝ) ^ (9 / 10 : ℝ) := by
              rw [div_eq_iff (by positivity), ← Real.rpow_add hXpos]; norm_num
      have hlogX1_nn : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by linarith only [hX1])
      have hpow4 : (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 4) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 4, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        have hb : (Real.log (X : ℝ)) ^ (A + 4) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)).trans hlog_X10
        have hc : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A
            = (X : ℝ) ^ (9 / 10 : ℝ) * ((Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A) := by ring
          _ = (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ (A + 4) := by rw [ha]
          _ ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = (X : ℝ) := hc
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
          ≤ ∑ d ∈ gPrimaryBall Q,
              (2 / (gPhi d : ℝ)) * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) :=
            (Finset.sum_le_sum fun d hd => hnc_per_d d (Finset.mem_filter.1 hd).1).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        _ = 2 * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) *
              ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 2 * (2 * (2 * Real.log (X : ℝ))) * (420 * (X : ℝ) ^ (9 / 10 : ℝ) * (2 * Real.log (X : ℝ))) *
              (1600 * (Real.log (X : ℝ)) ^ 2) := by
            have h1 : 2 * Real.log ((X : ℝ) + 1) ≤ 2 * (2 * Real.log (X : ℝ)) := by linarith only [hlogX1]
            have h2 : 420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) ≤
                420 * (X : ℝ) ^ (9 / 10 : ℝ) * (2 * Real.log (X : ℝ)) :=
              mul_le_mul (by linarith only [hX_div_z]) hlog_p1 (by positivity) (by positivity)
            have h3 := mul_le_mul (by linarith only [h1] : 2 * (2 * Real.log ((X : ℝ) + 1)) ≤ 2 * (2 * (2 * Real.log (X : ℝ))))
              h2 (by positivity) (by positivity)
            exact mul_le_mul h3 hinv_phi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 10752000 * ((X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4) := by ring
        _ ≤ 10 ^ 9 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
            have hmul := mul_le_mul_of_nonneg_left hpow4 (by norm_num : (0 : ℝ) ≤ 10752000)
            linarith only [hmul, hnn]
        _ = 10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    have htri : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖) +
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [hcong_eq d]
      have hre : |(gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re| ≤
          ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 := abs_add_le
        ((gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re)
        ((gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ))
      have hrew : ((gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re) +
          ((gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)) =
          (gBilinearCongSum X (X / z) y α β d a).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) := by ring
      rw [hrew] at h2
      linarith only [hre, h2]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hcomb : Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp only [Cbig]; ring
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
        ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [htri, hbil_main, hnc_sum, hcomb]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (by positivity)

end

end Zneg2Chen

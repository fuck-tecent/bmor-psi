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

namespace Zneg2Chen

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Gaussian Bombieri–Vinogradov theorem for the von Mangoldt function `gLambda`. -/
theorem gaussian_bv_gLambda (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (5 * A + 700) →
        ∀ a : ZInt,
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Csw, hCsw1, hsw⟩ := gaussian_sw_gLambda_uniform (10 * A + 1400) (5 * A + 700) (1 / 10)
    (by linarith only [hA]) (by linarith only [hA]) (by norm_num)
  obtain ⟨Cbil, hCbil, hbil⟩ := gaussian_bilinear_bv A (1 / 10) 1 4 (2 * Csw)
    hA (by norm_num) (by norm_num) le_rfl (by norm_num) (by linarith only [hCsw1])
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := gPsi_error (A + 2) (by linarith only [hA])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 10) (by norm_num : (0 : ℝ) < 1 / 40)
  have hev2 : ∀ᶠ x : ℝ in atTop, (1024 : ℝ) ≤ x := eventually_ge_atTop 1024
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 1024 ⌈X0⌉₊
  let Csmall : ℝ := 10000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := Cbil + (10 : ℝ) ^ 12 * (Cpsi + 1)
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)| ≤ 84 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hpsi_le : gPsiCong X d a ≤ 80 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
        unfold gPsiCong
        calc ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), gLambda z
            ≤ ∑ _u ∈ gUnits, ∑ z ∈ gPrimaryBall X, gLambda z :=
              Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => gLambda_nonneg _
          _ = 2 * ∑ z ∈ gPrimaryBall X, gLambda z := by rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
          _ ≤ 4 * ∑ z ∈ gPrimaryBall X, gLambda z := by
              have hnn : 0 ≤ ∑ z ∈ gPrimaryBall X, gLambda z := Finset.sum_nonneg fun _ _ => gLambda_nonneg _
              linarith only [hnn]
          _ ≤ 4 * (20 * (X : ℝ) * (Real.log (X : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc ∑ z ∈ gPrimaryBall X, gLambda z
                  ≤ ∑ _z ∈ gPrimaryBall X, (Real.log (X : ℝ) + 1) :=
                    Finset.sum_le_sum fun z hz => by
                      rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzX⟩
                      have hz0 := isPrimary_ne_zero hzp
                      have h1 := gLambda_le_log_gnorm hz0
                      have h2 : Real.log (gnorm z : ℝ) ≤ Real.log (X : ℝ) :=
                        Real.log_le_log (by exact_mod_cast (gnorm_pos_iff z).2 hz0) (by exact_mod_cast hzX)
                      linarith only [h1, h2]
                _ = ((gPrimaryBall X).card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 20 * (X : ℝ) * (Real.log (X : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_twenty (by omega)) (by linarith only [hlogX_pos])
          _ = 80 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by ring
      have hpsi_nn : 0 ≤ gPsiCong X d a :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gLambda_nonneg _
      have hmain_le : 2 * (X : ℝ) / (gPhi d : ℝ) ≤ 4 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
        have h1 : 2 * (X : ℝ) / (gPhi d : ℝ) ≤ 2 * (X : ℝ) := div_le_self (by positivity) hphi1
        nlinarith only [h1, hXpos, hlogX_pos]
      rw [abs_le]
      constructor <;> linarith only [hpsi_nn, hpsi_le, hmain_le, (by positivity : 0 ≤ 2 * (X : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : ((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card ≤ (gPrimaryBall Q).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      calc (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ)
          ≤ ((gPrimaryBall Q).card : ℝ) := by exact_mod_cast h1
        _ ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
        _ ≤ 20 * (N0 : ℝ) := by
            have hQle : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
            linarith only [hQle]
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            84 * (X : ℝ) * (Real.log (X : ℝ) + 1) := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) *
            (84 * (X : ℝ) * (Real.log (X : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) := by
          refine mul_le_mul hcardQ ?_ (by positivity) (by positivity)
          nlinarith only [hlogX_leN, hXpos]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
            have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 1024) (le_max_left _ _)
            exact_mod_cast this
          have hlogN_nn : 0 ≤ Real.log (N0 : ℝ) := Real.log_nonneg hN01
          calc 20 * (N0 : ℝ) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) * (Real.log (X : ℝ)) ^ A
              ≤ 20 * (N0 : ℝ) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) * (Real.log (N0 : ℝ)) ^ A :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (1680 * (N0 : ℝ) * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A) * (X : ℝ) := by ring
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                have hNsq : (N0 : ℝ) ≤ (N0 : ℝ) ^ 2 := by nlinarith only [hN01]
                have hfac : 0 ≤ (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A := by positivity
                nlinarith only [hNsq, hfac]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Main large-X regime: X > N0 ≥ 1024
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX1024 : 1024 ≤ X := by have : 1024 ≤ N0 := le_max_left _ _; omega
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X40, _⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have hexp2 : Real.exp 2 ≤ (1024 : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, hsq, Real.exp_pos 1]
      have hX1024_r : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1024
      have h := Real.log_le_log (Real.exp_pos 2) (hexp2.trans hX1024_r)
      rwa [Real.log_exp] at h
    -- Set U = V = ⌊X^(1/5)⌋₊
    let U : ℕ := ⌊(X : ℝ) ^ (1 / 5 : ℝ)⌋₊
    have hX5_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      have h1024 : (4 : ℝ) = (1024 : ℝ) ^ (1 / 5 : ℝ) := by
        have h5 : (1024 : ℝ) = (4 : ℝ) ^ (5 : ℝ) := by norm_num
        rw [h5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      rw [h1024]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX1024) (by norm_num)
    have hU_ge4 : 4 ≤ U := by
      dsimp only [U]; exact Nat.le_floor hX5_ge4
    have hU_le_r : (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hU_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (U : ℝ) := by
      have hlt : (X : ℝ) ^ (1 / 5 : ℝ) - 1 < (U : ℝ) := by
        have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 5 : ℝ))
        linarith only [this]
      linarith only [hlt, hX5_ge4]
    have hUU_le_r : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
      push_cast
      have hsq : ((X : ℝ) ^ (1 / 5 : ℝ)) * ((X : ℝ) ^ (1 / 5 : ℝ)) = (X : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      calc (U : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul hU_le_r hU_le_r (Nat.cast_nonneg U) (by positivity)
        _ = (X : ℝ) ^ (2 / 5 : ℝ) := hsq
    have hUU_leX : U * U ≤ X := by
      have h1 : (X : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      exact_mod_cast (hUU_le_r.trans h1)
    have hU_leX : U ≤ X := le_trans (Nat.le_mul_self U) hUU_leX
    have hXU_le : ((X / U : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hdiv : ((X / U : ℕ) : ℝ) ≤ (X : ℝ) / (U : ℝ) := by
        rw [le_div_iff₀ hUpos]; exact_mod_cast Nat.div_mul_le_self X U
      have h2le : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
        have h1 : (2 : ℝ) = (1024 : ℝ) ^ (1 / 10 : ℝ) := by
          have h10 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
          rw [h10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX1024) (by norm_num)
      have hpow : (X : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) = 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
        have hm : (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        rw [div_eq_iff (by positivity)]
        linarith only [hm]
      have hprod : (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      calc ((X / U : ℕ) : ℝ) ≤ (X : ℝ) / (U : ℝ) := hdiv
        _ ≤ (X : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) hU_ge_half
        _ = 2 * (X : ℝ) ^ (4 / 5 : ℝ) := hpow
        _ ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := hprod
    -- Helper: power-saving crushing lemma: X^(19/20) * (log X + 1)^6 ≤ 64 * X / (log X)^A
    have hcrush : (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
        64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hlog1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlogX_ge2]
      have hpow6 : (Real.log (X : ℝ) + 1) ^ 6 ≤ 64 * (Real.log (X : ℝ)) ^ 6 := by
        calc (Real.log (X : ℝ) + 1) ^ 6 ≤ (2 * Real.log (X : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) hlog1 6
          _ = 64 * (Real.log (X : ℝ)) ^ 6 := by ring
      have hlog_A6 : (Real.log (X : ℝ)) ^ (A + 6) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
        have h1 : (Real.log (X : ℝ)) ^ (A + 6) ≤ (Real.log (X : ℝ)) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)
        have h2 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        exact h1.trans (hlog_X40.trans h2)
      rw [le_div_iff₀ (by positivity)]
      have hcomb1 : (Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 6) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 6, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
      have hcomb2 : (X : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 * (Real.log (X : ℝ)) ^ A
          ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (64 * (Real.log (X : ℝ)) ^ 6) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow6 (by positivity)) (by positivity)
        _ = 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ A)) := by ring
        _ = 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ)) ^ (A + 6)) := by rw [hcomb1]
        _ ≤ 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_A6 (by positivity)) (by norm_num)
        _ = 64 * (X : ℝ) := by rw [hcomb2]
    have hQ_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hlog_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) :=
        Real.one_le_rpow (by linarith only [hlogX_ge2]) (by linarith only [hA])
      exact hQ_le.trans (div_le_self (Real.sqrt_nonneg _) hlog_ge1)
    -- Bound 1: Main-term adjustment |(4 / gPhi d) * ∑_{z ≤ X, IsCoprime z d} gLambda z - 4 * X / gPhi d|
    have hmain_adj : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
          2 * (X : ℝ) / (gPhi d : ℝ)| ≤
        (16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
        have h1 := sum_inv_gPhi_le hQ
        have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
        have h2 : 20 * (Real.log (Q : ℝ) + 1) ≤ 40 * Real.log (X : ℝ) := by linarith only [hlogQ, hlogX_ge2]
        have h3 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        linarith only [h1, h3]
      have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            2 * (X : ℝ) / (gPhi d : ℝ)| ≤
          (2 / (gPhi d : ℝ)) * (Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
            8 * (Real.log (X : ℝ)) ^ 3) := by
        intro d hd
        have hdb := (Finset.mem_filter.1 hd).1
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hdb).1
        have hdX : gnorm d ≤ X := le_trans (mem_gPrimaryBall.1 hdb).2 hQX
        have hrew : (2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            2 * (X : ℝ) / (gPhi d : ℝ) =
            (2 / (gPhi d : ℝ)) * ((gPsi X - (X : ℝ)) -
              ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z) := by
          have hpart : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z +
              ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z = gPsi X := by
            rw [Finset.sum_filter_add_sum_filter_not]; rfl
          rw [← hpart]; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (gPhi d : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := hpsi X hX
        have h2 := sum_gPrimaryBall_gLambda_not_coprime_le hd0 hX
        have hnc_nn : 0 ≤ ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z :=
          Finset.sum_nonneg fun _ _ => gLambda_nonneg _
        have hlogd : Real.log ((gnorm d : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
          have hle : (gnorm d : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by
            have h1' : (gnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hdX
            have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            nlinarith only [h1', hX2]
          have := Real.log_le_log (by positivity) hle
          rw [Real.log_pow] at this; push_cast at this; linarith only [this]
        have hnc_le : ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z ≤
            8 * (Real.log (X : ℝ)) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_right hlogd (sq_nonneg (Real.log (X : ℝ)))
          nlinarith only [h2, hmul]
        calc |(gPsi X - (X : ℝ)) - ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z|
            ≤ |gPsi X - (X : ℝ)| + |∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z| :=
              abs_sub _ _
          _ = |gPsi X - (X : ℝ)| + ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
              rw [abs_of_nonneg hnc_nn]
          _ ≤ Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) + 8 * (Real.log (X : ℝ)) ^ 3 :=
              (add_le_add h1 hnc_le)
      have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ (A + 2) = (Real.log (X : ℝ)) ^ (A + 5) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 3, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        rw [h1]
        have h2 : (Real.log (X : ℝ)) ^ (A + 5) ≤ (Real.log (X : ℝ)) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)
        have h3 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 40 : ℝ) ≤ 1)
        exact h2.trans (hlog_X40.trans h3)
      have hpowA2 : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 2) = 1 / (Real.log (X : ℝ)) ^ A := by
        have h1 : (Real.log (X : ℝ)) ^ (A + 2) = (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 := by
          rw [Real.rpow_add hlogX_pos, Real.rpow_two]
        rw [h1]; field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos A).ne']
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
          ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
              (2 / (gPhi d : ℝ)) * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) := by
            refine Finset.sum_le_sum fun d hd => (hper d hd).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) + 8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) =
                (Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
            linarith only [hlog3, this]
        _ ≤ ∑ d ∈ gPrimaryBall Q,
              (2 / (gPhi d : ℝ)) * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = 2 * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) *
              ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 2 * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * (1600 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_phi (by positivity)
        _ = 3200 * (Cpsi + 8) * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 2)) := by ring
        _ = 3200 * (Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by rw [hpowA2]; ring
        _ ≤ (16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith only [hCpsi, hXpos]
    -- Bound 2: Type II via gaussian_bilinear_bv
    let α : ZInt → ℂ := fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0
    let β : ZInt → ℂ := fun k => if U < gnorm k then (gLambda k : ℂ) else 0
    have hbil_S3 : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X (X / U) (X / U) α β d a - gBilinearMainSum X (X / U) (X / U) α β d‖ ≤
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      refine hbil X hX Q hQ hQX hQ_le (X / U) (X / U) hXU_le hXU_le α β ?_ ?_ ?_ ?_ a
      · intro m _
        dsimp only [α]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; exact abs_vaughanA_le U m
        · rw [norm_zero]; positivity
      · intro k hk
        dsimp only [β]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg k)]
          rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkU⟩
          have hk0 := isPrimary_ne_zero hkp
          have h1 := gLambda_le_log_gnorm hk0
          have h2 : Real.log (gnorm k : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast (gnorm_pos_iff k).2 hk0)
              (by exact_mod_cast (le_trans hkU (Nat.div_le_self X U)) : (gnorm k : ℝ) ≤ (X : ℝ))
          linarith only [h1, h2, hlogX_pos]
        · rw [norm_zero]; positivity
      · intro T hT c hcp _ hc_le χ hprim he hχ
        have hTX : T ≤ X := le_trans hT (Nat.div_le_self X U)
        by_cases hTU : T ≤ U
        · have hzero : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkT := (mem_gPrimaryBall.1 hk).2
            have hnot : ¬ U < gnorm k := by omega
            simp [β, hnot]
          rw [hzero, norm_zero]; positivity
        · push_neg at hTU
          have hsub : gPrimaryBall U ⊆ gPrimaryBall T := fun k hk =>
            mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hTU.le⟩
          have hrew : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k =
              (∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k) -
              (∑ k ∈ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k) := by
            rw [← Finset.sum_sdiff hsub]
            have h1 : ∑ k ∈ gPrimaryBall T \ gPrimaryBall U, β k * gCharEval χ k =
                ∑ k ∈ gPrimaryBall T \ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rcases Finset.mem_sdiff.1 hk with ⟨hkt, hnotu⟩
              have hgt : U < gnorm k := by
                by_contra hle; exact hnotu (mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hkt).1, by omega⟩)
              simp [β, hgt]
            have h2 : ∑ k ∈ gPrimaryBall U, β k * gCharEval χ k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnot : ¬ U < gnorm k := by have := (mem_gPrimaryBall.1 hk).2; omega
              simp [β, hnot]
            rw [← Finset.sum_sdiff hsub, h1, h2, add_zero]; ring
          rw [hrew]
          have hbT := hsw X hX T hTX c hcp hc_le χ hprim he hχ
          have hbU := hsw X hX U hU_leX c hcp hc_le χ hprim he hχ
          have hU_leT : (U : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTU.le
          have hbU' : Csw * (U : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
              Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_leT (by positivity)) (by positivity)
          have htri := norm_sub_le (∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k)
            (∑ k ∈ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k)
          have hcomb : (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) +
              (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) =
              2 * Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              2 * Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1) := by ring
          linarith only [htri, hbT, hbU, hbU', hcomb]
      · intro h hhp hh2 T hT c hcp _ _ χ _ _ _
        dsimp only [β]
        exact gLambda_shifted_sum_bound hX (le_trans hT (Nat.div_le_self X U)) hhp hh2 hcp χ (fun z => U < gnorm z)
    -- Bound 3: Small-norm truncation z ∈ gPrimaryBall U for Λ, S_1, S_2
    have hsmall_U : ∀ (F : ZInt → ℝ),
        (∀ z ∈ gPrimaryBall U, |F z| ≤ (gTau z : ℝ) * Real.log (X : ℝ)) →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
          3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
      intro F hF
      have hsumF : ∑ z ∈ gPrimaryBall U, |F z| ≤ (U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ) := by
        have htau_le : ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) ≤ (U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4 := by
          calc ∑ z ∈ gPrimaryBall U, (gTau z : ℝ)
              ≤ ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) ^ 2 :=
                Finset.sum_le_sum fun z hz => by
                  have h1 : (1 : ℝ) ≤ (gTau z : ℝ) := by
                    have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
                    have : 1 ≤ gTau z := Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hz0, isPrimary_one, one_dvd z⟩⟩
                    exact_mod_cast this
                  nlinarith only [h1]
            _ ≤ (U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4 := sum_gTau_sq_le (by omega)
        have hlogU : Real.log (U : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < U)) (by exact_mod_cast hU_leX)
        calc ∑ z ∈ gPrimaryBall U, |F z|
            ≤ ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) * Real.log (X : ℝ) := Finset.sum_le_sum hF
          _ = (∑ z ∈ gPrimaryBall U, (gTau z : ℝ)) * Real.log (X : ℝ) := (Finset.sum_mul _ _ _).symm
          _ ≤ ((U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_right htau_le hlogX_pos.le
          _ ≤ (U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg U)) hlogX_pos.le
              exact pow_le_pow_left₀ (by positivity) (by linarith only [hlogU]) 4
      have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
          8 * ∑ z ∈ gPrimaryBall U, |F z| := by
        intro d hd
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
        have h1 : |∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z| ≤
            4 * ∑ z ∈ gPrimaryBall U, |F z| := by
          calc |∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z|
              ≤ ∑ u ∈ gUnits, |∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ gUnits, ∑ z ∈ gPrimaryBall U, |F z| :=
                Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
            _ = 2 * ∑ z ∈ gPrimaryBall U, |F z| := by rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
            _ ≤ 4 * ∑ z ∈ gPrimaryBall U, |F z| := by
                have hnn : 0 ≤ ∑ z ∈ gPrimaryBall U, |F z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                linarith only [hnn]
        have h2 : |(2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
            4 * ∑ z ∈ gPrimaryBall U, |F z| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (gPhi d : ℝ))]
          have hphi_le : 2 / (gPhi d : ℝ) ≤ 4 := (div_le_self (by norm_num) hphi1).trans (by norm_num)
          have hsum_le : |∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
              ∑ z ∈ gPrimaryBall U, |F z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
          exact mul_le_mul hphi_le hsum_le (abs_nonneg _) (by norm_num)
        exact (abs_sub _ _).trans (by linarith only [h1, h2])
      have hQU : (Q : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (7 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        have h2 : (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc (Q : ℝ) * (U : ℝ) ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul hQ_sqrtX hU_le_r (Nat.cast_nonneg U) (Real.sqrt_nonneg _)
          _ = (X : ℝ) ^ (7 / 10 : ℝ) := h1
          _ ≤ (X : ℝ) ^ (19 / 20 : ℝ) := h2
      have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (Q : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
          (card_gPrimaryBall_le_twenty hQ)
      have hpow56 : (Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
        have h1 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
        have h2 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
        have h3 : (Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 : (Real.log (X : ℝ) + 1) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
          rw [pow_succ]; nlinarith only [h2, (by positivity : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5)]
        exact h3.trans h4
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
          ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 8 * ∑ z ∈ gPrimaryBall U, |F z| :=
            Finset.sum_le_sum hper
        _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (8 * ∑ z ∈ gPrimaryBall U, |F z|) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (20 * (Q : ℝ)) * (8 * ((U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ))) :=
            mul_le_mul hcardQ (mul_le_mul_of_nonneg_left hsumF (by norm_num))
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
        _ = 25600000 * ((Q : ℝ) * (U : ℝ)) * ((Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ)) := by ring
        _ ≤ 3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
            have h1 : ((Q : ℝ) * (U : ℝ)) * ((Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ)) ≤
                (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul hQU hpow56 (by positivity) (by positivity)
            have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
            linarith only [h1, hnn]
    -- Define S1, S2 functions on z
    let S1 : ZInt → ℝ := fun z =>
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)
    let S2 : ZInt → ℝ := fun z =>
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m
    -- Power bounds for Type I_1 and Type I_2
    have htypeI_pow :
        (2 * Real.log ((X : ℝ) + 1) + 3) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) +
        Real.log (X : ℝ) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
      have hsqrtQ : Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg Q) ?_ (by norm_num)
          rwa [← Real.sqrt_eq_rpow]
        rwa [← Real.rpow_mul hXpos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
      have hsqrtUU : Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
        push_cast; rw [Real.sqrt_mul_self (Nat.cast_nonneg U)]; exact hU_le_r
      have hsqrtU : Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
        calc Real.sqrt (U : ℝ) ≤ (U : ℝ) := by
              have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
              nlinarith only [Real.sq_sqrt (Nat.cast_nonneg U), Real.sqrt_nonneg (U : ℝ), hU1]
          _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) := hU_le_r
      have hterm_a : Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (19 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
        calc Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ)
            ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ (Real.sqrt_nonneg _)) hsqrtUU
                (Real.sqrt_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (19 / 20 : ℝ) := h1
      have hterm_a' : Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (19 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
        calc Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ)
            ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ (Real.sqrt_nonneg _)) hsqrtU
                (Real.sqrt_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (19 / 20 : ℝ) := h1
      have hterm_b : (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) = (X : ℝ) ^ (9 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        have h2 : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) :=
              mul_le_mul hQ_sqrtX hUU_le_r (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          _ = (X : ℝ) ^ (9 / 10 : ℝ) := h1
          _ ≤ (X : ℝ) ^ (19 / 20 : ℝ) := h2
      have hterm_b' : (Q : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hU_UU : (U : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self U
        exact (mul_le_mul_of_nonneg_left hU_UU (Nat.cast_nonneg Q)).trans hterm_b
      have hterm_c : Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hQ1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hQ)
        have hmul : Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤
            Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) := by
          have : Real.sqrt (X : ℝ) * 1 ≤ Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) :=
            mul_le_mul_of_nonneg_left hQ1 (Real.sqrt_nonneg _)
          nlinarith only [this, Real.sqrt_nonneg ((U * U : ℕ) : ℝ)]
        exact hmul.trans hterm_a
      have hterm_c' : Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hU_le : Real.sqrt (U : ℝ) ≤ Real.sqrt ((U * U : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_self U)
        exact (mul_le_mul_of_nonneg_left hU_le (Real.sqrt_nonneg _)).trans hterm_c
      have hterm_d : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
        hUU_le_r.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have hterm_d' : (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
        (by exact_mod_cast Nat.le_mul_self U : (U : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hterm_d
      have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
        have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have hQXr : (Q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQX
        have := Real.log_le_log hQpos hQXr
        linarith only [this]
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
      have h204_le : (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤ 160000 * (Real.log (X : ℝ) + 1) ^ 4 := by
        calc (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ_le]) 4
          _ = 160000 * (Real.log (X : ℝ) + 1) ^ 4 := by ring
      have hlogX1_le : 2 * Real.log ((X : ℝ) + 1) + 3 ≤ 5 * (Real.log (X : ℝ) + 1) := by
        have h1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith only [hX1]
        have h2 : Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hXpos.ne'] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this]
        linarith only [h2, hlog2, hlogX_ge2]
      have hpow4 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 4 := one_le_pow₀ hlog_ge1
      have hpow5 : (Real.log (X : ℝ) + 1) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
        rw [pow_succ]; nlinarith only [hlog_ge1, (by positivity : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5)]
      have hbracket1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) * (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
        have h1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have ha : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
              12000 * (Q : ℝ) * (U : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_a', hterm_b']
          have hb : 76000 * (X : ℝ) ^ (19 / 20 : ℝ) ≤
              76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
            nlinarith only [hpow4, (by positivity : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ))]
          linarith only [ha, hb]
        have h2 : (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
            224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have hc : 800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ) ≤
              1400 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_c', hterm_d']
          calc (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
                (20 * (Real.log (Q : ℝ) + 1)) ^ 4
              ≤ (1400 * (X : ℝ) ^ (19 / 20 : ℝ)) * (160000 * (Real.log (X : ℝ) + 1) ^ 4) :=
                mul_le_mul hc h204_le (by positivity) (by positivity)
            _ = 224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by ring
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by positivity
        linarith only [h1, h2, hnn]
      have hbracket2 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
        have h1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have ha : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
              12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) := by
            linarith only [hterm_a, hterm_b]
          have hb : 76000 * (X : ℝ) ^ (19 / 20 : ℝ) ≤
              76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
            nlinarith only [hpow4, (by positivity : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ))]
          linarith only [ha, hb]
        have h2 : (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
            224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have hc : 800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ) ≤
              1400 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_c, hterm_d]
          calc (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
                (20 * (Real.log (Q : ℝ) + 1)) ^ 4
              ≤ (1400 * (X : ℝ) ^ (19 / 20 : ℝ)) * (160000 * (Real.log (X : ℝ) + 1) ^ 4) :=
                mul_le_mul hc h204_le (by positivity) (by positivity)
            _ = 224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by ring
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by positivity
        linarith only [h1, h2, hnn]
      have hp1 : (2 * Real.log ((X : ℝ) + 1) + 3) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) * (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
          15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
        calc _ ≤ (5 * (Real.log (X : ℝ) + 1)) * (3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4) :=
              mul_le_mul hlogX1_le hbracket1 (by positivity) (by positivity)
          _ = 15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 := by ring
          _ ≤ 15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul_of_nonneg_left hpow5 (by positivity)
      have hp2 : Real.log (X : ℝ) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
        calc _ ≤ (Real.log (X : ℝ) + 1) * (3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4) :=
              mul_le_mul (by linarith) hbracket2 (by positivity) (by positivity)
          _ = 3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 := by ring
          _ ≤ 3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul_of_nonneg_left hpow5 (by positivity)
      have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
      linarith only [hp1, hp2, hnn]
    -- Pointwise Vaughan triangle inequality per d via extracted helper
    have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)| ≤
          |(2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            2 * (X : ℝ) / (gPhi d : ℝ)| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S1 z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S1 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S2 z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S2 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S1 z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S1 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S2 z) -
            (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S2 z| +
          ‖gBilinearCongSum X (X / U) (X / U) α β d a - gBilinearMainSum X (X / U) (X / U) α β d‖ := by
      intro d _
      exact vaughan_per_d_triangle (by omega) hU_leX d a
    -- Check pointwise bounds for hsmall_U on gLambda, S1, S2
    have hsm_L := hsmall_U gLambda (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      rw [abs_of_nonneg (gLambda_nonneg z)]
      have htau1 : (1 : ℝ) ≤ (gTau z : ℝ) := by
        exact_mod_cast (Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hz0, isPrimary_one, one_dvd z⟩⟩ : 1 ≤ gTau z)
      have hlogz : Real.log (gnorm z : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (gnorm_pos_iff z).2 hz0)
          (by exact_mod_cast (le_trans (mem_gPrimaryBall.1 hz).2 hU_leX) : (gnorm z : ℝ) ≤ (X : ℝ))
      calc gLambda z ≤ Real.log (gnorm z : ℝ) := gLambda_le_log_gnorm hz0
        _ ≤ Real.log (X : ℝ) := hlogz
        _ = 1 * Real.log (X : ℝ) := (one_mul _).symm
        _ ≤ (gTau z : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right htau1 hlogX_pos.le)
    have hsm_S1 := hsmall_U S1 (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      have hzX : gnorm z ≤ X := le_trans (mem_gPrimaryBall.1 hz).2 hU_leX
      dsimp only [S1]
      calc |∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)|
          ≤ ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), |(gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmd := (Finset.mem_filter.1 hm).1
            have hq0 := isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
            have hq_le : gnorm (primary (z / m)) ≤ X :=
              (gnorm_le_of_dvd hz0 (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.2).trans hzX
            have hmu : |(gMu m : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
            have hlog_nn : 0 ≤ Real.log (gnorm (primary (z / m)) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (gnorm_pos_iff _).2 hq0)
            rw [abs_mul, abs_of_nonneg hlog_nn]
            calc |(gMu m : ℝ)| * Real.log (gnorm (primary (z / m)) : ℝ)
                ≤ 1 * Real.log (X : ℝ) := mul_le_mul hmu
                  (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff _).2 hq0) (by exact_mod_cast hq_le))
                  hlog_nn zero_le_one
              _ = Real.log (X : ℝ) := one_mul _
        _ ≤ ∑ _m ∈ gDivisors z, Real.log (X : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlogX_pos.le
        _ = (gTau z : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hsm_S2 := hsmall_U S2 (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      have hzX : gnorm z ≤ X := le_trans (mem_gPrimaryBall.1 hz).2 hU_leX
      dsimp only [S2]
      calc |∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m|
          ≤ ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), |vaughanC U U m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmd := (Finset.mem_filter.1 hm).1
            have hm0 := isPrimary_ne_zero (mem_gDivisors.1 hmd).2.1
            have hmX : gnorm m ≤ X := (gnorm_le_of_dvd hz0 (mem_gDivisors.1 hmd).2.2).trans hzX
            exact (abs_vaughanC_le U U hm0).trans
              (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff m).2 hm0) (by exact_mod_cast hmX))
        _ ≤ ∑ _m ∈ gDivisors z, Real.log (X : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlogX_pos.le
        _ = (gTau z : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hT1 := typeI_S1_bv_error hX hQ (by omega) hU_leX a
    have hT2 := typeI_S2_bv_error hX hQ (by omega) (by omega) hUU_leX a
    have hsum_all : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)| ≤
        ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
        3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 +
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 := (Finset.sum_le_sum hper_d).trans_eq (sum_add7 _ _ _ _ _ _ _ _)
      linarith only [h1, hmain_adj, hsm_L, hsm_S1, hsm_S2, hT1, hT2, htypeI_pow, hbil_S3]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hfin : ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
        3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 +
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤
        Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hpow_tot : 3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
          2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
          3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
        have hcoef : 3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
            2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
            3 * 10 ^ 9 * ((X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) := by
          linarith only [hnn]
        exact hcoef.trans (mul_le_mul_of_nonneg_left hcrush (by norm_num))
      have hLHS : ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
          3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
          Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
          (Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      have hC_le : Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64 ≤ Cbig := by
        dsimp only [Cbig]; linarith only [hCpsi]
      calc _ ≤ ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
            3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
            Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [hpow_tot]
        _ = (Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hLHS
        _ ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hXpos.le) (by positivity)
    exact (hsum_all.trans hfin).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (by positivity))

/-- Elementary norm triangle inequality `gnorm (x - y) ≤ 2 * (gnorm x + gnorm y)`. -/
private lemma gnorm_sub_le_two_mul_add (x y : ZInt) :
    gnorm (x - y) ≤ 2 * (gnorm x + gnorm y) := by
  have h1 : (gnorm (x - y) : ℤ) ≤ 2 * ((gnorm x : ℤ) + (gnorm y : ℤ)) := by
    rw [gnorm_eq_int, gnorm_eq_int, gnorm_eq_int]
    change (x.re - y.re) ^ 2 + 2 * (x.im - y.im) ^ 2 ≤ 2 * (x.re ^ 2 + 2 * x.im ^ 2 + (y.re ^ 2 + 2 * y.im ^ 2))
    nlinarith only [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
  exact_mod_cast h1

/-- Prime-power difference `∑_{d ≤ Q} |gPsiCong n d a - gThetaCong n d a|` for `n ≤ X` and `gnorm a ≤ X`. -/
lemma sum_gPsiCong_sub_gThetaCong_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n X Q : ℕ, 2 ≤ n → n ≤ X → 1 ≤ Q → Q ≤ X →
      ∀ a : ZInt, gnorm a ≤ X →
        ∑ d ∈ gPrimaryBall Q, |gPsiCong n d a - gThetaCong n d a| ≤
          C * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
            20 * (Q : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨Ctau, hCtau, htau⟩ := gTau_le_rpow
  refine ⟨400 * Ctau, by positivity, fun n X Q hn hnX hQ hQX a haX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hdiff_eq : ∀ d : ZInt,
      gPsiCong n d a - gThetaCong n d a =
        ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall n \ gPrimaryPrimes n).filter (fun z => d ∣ a - u * z), gLambda z := by
    intro d
    rw [gThetaCong_eq_units_primary]
    unfold gPsiCong
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsub : (gPrimaryPrimes n).filter (fun z => d ∣ a - u * z) ⊆
        (gPrimaryBall n).filter (fun z => d ∣ a - u * z) := fun z hz =>
      Finset.mem_filter.2 ⟨Finset.filter_subset _ _ (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
    have hpr : ∑ p ∈ (gPrimaryPrimes n).filter (fun p => d ∣ a - u * p), Real.log (gnorm p : ℝ) =
        ∑ p ∈ (gPrimaryPrimes n).filter (fun p => d ∣ a - u * p), gLambda p :=
      Finset.sum_congr rfl fun p hp => (gLambda_prime (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1).symm
    rw [hpr, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z; simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hsum_swap : ∑ d ∈ gPrimaryBall Q, |gPsiCong n d a - gThetaCong n d a| =
      ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
        (((gPrimaryBall Q).filter (fun d => d ∣ a - u * z)).card : ℝ) * gLambda z := by
    have h1 : ∀ d ∈ gPrimaryBall Q,
        |gPsiCong n d a - gThetaCong n d a| =
          ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
            if d ∣ a - u * z then gLambda z else 0 := by
      intro d _
      rw [hdiff_eq d, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gLambda_nonneg _)]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_swap]
  -- Split into pairs (u, z) with a = u * z (at most 1 pair!) and a ≠ u * z
  have hsplit : ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
      (((gPrimaryBall Q).filter (fun d => d ∣ a - u * z)).card : ℝ) * gLambda z =
      (∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2) +
      (∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2) := by
    rw [← Finset.sum_product', Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hcard_eq : ((gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun p1 hp1 p2 hp2 => ?_
    rcases Finset.mem_filter.1 hp1 with ⟨hpr1, heq1⟩
    rcases Finset.mem_filter.1 hp2 with ⟨hpr2, heq2⟩
    rcases Finset.mem_product.1 hpr1 with ⟨hu1, hz1⟩
    rcases Finset.mem_product.1 hpr2 with ⟨hu2, hz2⟩
    have h1 := unit_mul_primary_inj ((mem_gUnits_iff p1.1).1 hu1) ((mem_gUnits_iff p2.1).1 hu2)
      (mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hz1).1).1
      (mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hz2).1).1 (heq1.symm.trans heq2)
    exact Prod.ext h1.1 h1.2
  have hpart1 : ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
      (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
      20 * (Q : ℝ) * Real.log (X : ℝ) := by
    calc _ ≤ ∑ _p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
            (20 * (Q : ℝ)) * Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hz := (Finset.mem_sdiff.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2).1
          rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzn⟩
          have hz0 := isPrimary_ne_zero hzp
          have hc : (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤ 20 * (Q : ℝ) :=
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
              (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
              (card_gPrimaryBall_le_twenty hQ)
          have hl : gLambda p.2 ≤ Real.log (X : ℝ) :=
            (gLambda_le_log_gnorm hz0).trans
              (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff p.2).2 hz0)
                (by exact_mod_cast (le_trans hzn hnX) : (gnorm p.2 : ℝ) ≤ (X : ℝ)))
          exact mul_le_mul hc hl (gLambda_nonneg _) (by positivity)
      _ = (((gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2)).card : ℝ) *
            (20 * (Q : ℝ) * Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (20 * (Q : ℝ) * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_eq) (by positivity)
      _ = 20 * (Q : ℝ) * Real.log (X : ℝ) := one_mul _
  have hpart2 : ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
      (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
      400 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have h4_8 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      have h1 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow]; norm_num
      linarith only [h1, h2]
    have hper : ∀ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
          2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpr, hne⟩
      rcases Finset.mem_product.1 hpr with ⟨hu, hzs⟩
      have hzb := (Finset.mem_sdiff.1 hzs).1
      have hdiff_ne : a - p.1 * p.2 ≠ 0 := sub_ne_zero.2 hne
      have hsub : (gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2) ⊆ gDivisors (a - p.1 * p.2) := by
        intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdb, hdvd⟩
        exact mem_gDivisors.2 ⟨hdiff_ne, (mem_gPrimaryBall.1 hdb).1, hdvd⟩
      have hgn_diff : gnorm (a - p.1 * p.2) ≤ 4 * X := by
        have h1 := gnorm_sub_le_two_mul_add a (p.1 * p.2)
        have h2 : gnorm (p.1 * p.2) ≤ X := by
          rw [gnorm_mul, gnorm_unit ((mem_gUnits_iff p.1).1 hu), one_mul]
          exact le_trans (mem_gPrimaryBall.1 hzb).2 hnX
        omega
      have hc : (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤
          2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) := by
        calc (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ)
            ≤ (gTau (a - p.1 * p.2) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ Ctau * (gnorm (a - p.1 * p.2) : ℝ) ^ (1 / 8 : ℝ) := htau _ hdiff_ne
          _ ≤ Ctau * ((4 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgn_diff) (by norm_num)) hCtau.le
          _ = Ctau * ((4 : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) := by
              push_cast; rw [Real.mul_rpow (by norm_num) hXpos.le]
          _ ≤ 2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) := by
              have := mul_le_mul_of_nonneg_right h4_8 (Real.rpow_nonneg hXpos.le (1 / 8 : ℝ))
              nlinarith only [this, hCtau]
      exact mul_le_mul_of_nonneg_right hc (gLambda_nonneg _)
    have hpp : ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z ≤
        40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hgt : ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z = gPsi n - gTheta n := by
        unfold gPsi gTheta
        have hsub : gPrimaryPrimes n ⊆ gPrimaryBall n := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub]
        have hpr : ∑ p ∈ gPrimaryPrimes n, gLambda p = ∑ p ∈ gPrimaryPrimes n, Real.log (gnorm p : ℝ) :=
          Finset.sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.1 hp).1
        linarith only [hpr]
      rw [hgt]
      have hb := (gPsi_sub_gTheta_le n hn).2
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnX)
      have hln : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
      have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hln2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hln_nn hln 2
      have hmul := mul_le_mul hsq hln2 (sq_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hb, hmul]
    have hpow58 : (X : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
    calc _ ≤ ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
            2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 := Finset.sum_le_sum hper
      _ ≤ ∑ p ∈ gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n),
            2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (gLambda_nonneg _)
      _ = 2 * (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
          simp only [Finset.sum_product, Finset.sum_const, card_gUnits, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num; ring
      _ ≤ 4 * (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
          have hnn : 0 ≤ (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => gLambda_nonneg _)
          linarith only [hnn]
      _ ≤ 4 * (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * (40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpp (by positivity)
      _ = 320 * Ctau * ((X : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by ring
      _ = 320 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by rw [hpow58]
      _ ≤ 400 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have : 0 ≤ Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          linarith only [this]
  linarith only [hpart1, hpart2]

/-- Helper: Abel summation tail identity and bound for `gPiCong X d a - 4 * gPi X / gPhi d`. -/
lemma bv_primeBall_tail_bound {A MΔ : ℝ} (hA : 0 < A) (hMΔ_pos : 0 < MΔ)
    {X Q N1 : ℕ} (hN1_ge8 : 8 ≤ N1) (hN1_ltX : N1 < X)
    (hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ))
    (hlogN1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ))
    (a : ZInt)
    (hDelta_clean : ∀ n : ℕ, N1 ≤ n → n ≤ X →
      ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gThetaCong n d a - (2 / (gPhi d : ℝ)) * gTheta n| ≤
        MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
       ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
      10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge4]
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
  let Δ : ℕ → ZInt → ℝ := fun n d => gThetaCong n d a - (2 / (gPhi d : ℝ)) * gTheta n
  have htail_eq : ∀ d : ZInt,
      ((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
      ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)) =
      Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
      ∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro d
    have hab := abel_sum_diff (fun n => Δ n d) (fun n => 1 / Real.log (n : ℝ)) (by omega : 1 ≤ N1 + 1) (by omega : N1 + 1 ≤ X)
    rw [Nat.add_sub_cancel] at hab
    rw [← hab]
    have hL1 : (gPiCong X d a : ℝ) - (gPiCong N1 d a : ℝ) =
        ∑ n ∈ Finset.Icc (N1 + 1) X, (gThetaCong n d a - gThetaCong (n - 1) d a) * (1 / Real.log (n : ℝ)) := by
      have hsub : (gPrimeBall N1).filter (fun p => d ∣ a - p) ⊆ (gPrimeBall X).filter (fun p => d ∣ a - p) :=
        fun p hp => Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1,
          le_trans (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).2 hN1_ltX.le⟩, (Finset.mem_filter.1 hp).2⟩
      unfold gPiCong
      rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
      have hfib : (((gPrimeBall X).filter (fun p => d ∣ a - p) \
            (gPrimeBall N1).filter (fun p => d ∣ a - p)).card : ℝ) =
          ∑ n ∈ Finset.Icc (N1 + 1) X,
            ((((gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n)).card : ℝ) := by
        have h1 : (((gPrimeBall X).filter (fun p => d ∣ a - p) \
            (gPrimeBall N1).filter (fun p => d ∣ a - p)).card : ℝ) =
            ∑ _p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p), (1 : ℝ) := by simp
        rw [h1]; symm
        have h2 : ∑ n ∈ Finset.Icc (N1 + 1) X,
            ∑ _p ∈ ((gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n), (1 : ℝ) =
            ∑ _p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p), (1 : ℝ) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          rcases Finset.mem_sdiff.1 hp with ⟨hpX, hnotN1⟩
          rcases Finset.mem_filter.1 hpX with ⟨hpb, hdvd⟩
          rcases mem_gPrimeBall.1 hpb with ⟨hpr, hleX⟩
          refine Finset.mem_Icc.2 ⟨?_, hleX⟩
          by_contra hlt
          exact hnotN1 (Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨hpr, by omega⟩, hdvd⟩)
        simpa using h2
      rw [hfib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : N1 + 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hsub_n : (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p) ⊆
          (gPrimeBall n).filter (fun p => d ∣ a - p) := fun p hp =>
        Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1,
          by have := (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).2; omega⟩, (Finset.mem_filter.1 hp).2⟩
      have hsdiff_eq : ((gPrimeBall X).filter (fun p => d ∣ a - p) \
          (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n) =
          (gPrimeBall n).filter (fun p => d ∣ a - p) \ (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimeBall]
        constructor
        · rintro ⟨⟨⟨⟨hpr, _⟩, hdvd⟩, _⟩, rfl⟩; exact ⟨⟨⟨hpr, le_rfl⟩, hdvd⟩, fun h => by omega⟩
        · rintro ⟨⟨⟨hpr, hle⟩, hdvd⟩, hnot⟩
          refine ⟨⟨⟨⟨hpr, le_trans hle hnX⟩, hdvd⟩, ?_⟩, ?_⟩
          · intro h; exact hnot ⟨⟨hpr, by omega⟩, hdvd⟩
          · by_contra hne; exact hnot ⟨⟨hpr, by omega⟩, hdvd⟩
      have hth_diff : gThetaCong n d a - gThetaCong (n - 1) d a =
          ((((gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p)).card : ℝ)) * Real.log (n : ℝ) := by
        unfold gThetaCong
        rw [← Finset.sum_sdiff hsub_n, add_sub_cancel_right]
        have hcongr : ∑ p ∈ (gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ) =
            ∑ _p ∈ (gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p), Real.log (n : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← hsdiff_eq] at hp; rw [(Finset.mem_filter.1 hp).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hsdiff_eq, hth_diff]; field_simp [hlogn_ne]
    have hL2 : (gPi X : ℝ) - (gPi N1 : ℝ) =
        ∑ n ∈ Finset.Icc (N1 + 1) X, (gTheta n - gTheta (n - 1)) * (1 / Real.log (n : ℝ)) := by
      have hsub : gPrimaryPrimes N1 ⊆ gPrimaryPrimes X := fun p hp =>
        mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, le_trans (mem_gPrimaryPrimes.1 hp).2 hN1_ltX.le⟩
      unfold gPi
      rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
      have hfib : ((gPrimaryPrimes X \ gPrimaryPrimes N1).card : ℝ) =
          ∑ n ∈ Finset.Icc (N1 + 1) X, (((gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n)).card : ℝ) := by
        have h1 : ((gPrimaryPrimes X \ gPrimaryPrimes N1).card : ℝ) =
            ∑ _p ∈ gPrimaryPrimes X \ gPrimaryPrimes N1, (1 : ℝ) := by simp
        rw [h1]; symm
        have h2 : ∑ n ∈ Finset.Icc (N1 + 1) X,
            ∑ _p ∈ (gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n), (1 : ℝ) =
            ∑ _p ∈ gPrimaryPrimes X \ gPrimaryPrimes N1, (1 : ℝ) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          rcases Finset.mem_sdiff.1 hp with ⟨hpX, hnotN1⟩
          rcases mem_gPrimaryPrimes.1 hpX with ⟨hpr, hleX⟩
          refine Finset.mem_Icc.2 ⟨?_, hleX⟩
          by_contra hlt; exact hnotN1 (mem_gPrimaryPrimes.2 ⟨hpr, by omega⟩)
        simpa using h2
      rw [hfib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : N1 + 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hfilt : (gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n) =
          (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryPrimes]
        constructor
        · rintro ⟨⟨⟨hpr, _⟩, _⟩, rfl⟩; exact ⟨⟨hpr, le_rfl⟩, rfl⟩
        · rintro ⟨⟨hpr, _⟩, rfl⟩; exact ⟨⟨⟨hpr, hnX⟩, fun h => by omega⟩, rfl⟩
      rw [hfilt, gTheta_diff_eq n (by omega)]; field_simp [hlogn_ne]
    have hcomb : ((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
        ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ)) =
        ((gPiCong X d a : ℝ) - (gPiCong N1 d a : ℝ)) - (2 / (gPhi d : ℝ)) * ((gPi X : ℝ) - (gPi N1 : ℝ)) := by ring
    rw [hcomb, hL1, hL2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [Δ]; ring
  have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |((gPiCong X d a : ℝ) - 2 * (gPi X : ℝ) / (gPhi d : ℝ)) -
       ((gPiCong N1 d a : ℝ) - 2 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
      |Δ X d| * (1 / Real.log (X : ℝ)) + |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
      ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro d _
    rw [htail_eq d]
    have hlogN1_pos : 0 < Real.log ((N1 + 1 : ℕ) : ℝ) := by linarith only [hlogN1_ge, hlogX_pos]
    have htri : |Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
        |Δ X d * (1 / Real.log (X : ℝ))| + |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| +
        |∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := by
      calc _ ≤ |Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| + |_| := abs_add_le _ _
        _ ≤ (|Δ X d * (1 / Real.log (X : ℝ))| + |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))|) + |_| :=
            (add_le_add (abs_sub _ _) le_rfl)
    have h1 : |Δ X d * (1 / Real.log (X : ℝ))| = |Δ X d| * (1 / Real.log (X : ℝ)) := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hlogX_pos)]
    have h2 : |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| = |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hlogN1_pos)]
    have h3 : |∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
        ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.1 hn).1; omega
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
      have hnn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.2 (one_div_le_one_div_of_le hln_pos hln_le)
      rw [abs_mul, abs_of_nonneg hnn]
    linarith only [htri, h1, h2, h3]
  have hterm1 : (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ)) ≤
      MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hb := hDelta_clean X hN1_ltX.le le_rfl
    have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    have hinv : 1 / Real.log (X : ℝ) ≤ 1 := div_le_one_of_le₀ hlogX_ge1 hlogX_pos.le
    calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ))
        ≤ (MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * 1 :=
          mul_le_mul hb hinv (by positivity) (by positivity)
      _ = MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := mul_one _
      _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hterm2 : (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) *
        (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) ≤
      MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hb := hDelta_clean N1 le_rfl hN1_ltX.le
    have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    have hinv : 1 / Real.log ((N1 + 1 : ℕ) : ℝ) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ) := by linarith only [hlogN1_ge, hlogX_ge4]
      exact div_le_one_of_le₀ hge1 (by linarith only [hge1])
    have hN1X : (N1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hN1_ltX.le
    calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))
        ≤ (MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * 1 :=
          mul_le_mul hb hinv (by positivity) (by positivity)
      _ = MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := mul_one _
      _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          calc MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)
              ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1X hMΔ_pos.le) (by positivity)
            _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hterm3 : ∑ n ∈ Finset.Ico (N1 + 1) X,
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc _ ≤ ∑ _n ∈ Finset.Ico (N1 + 1) X, 4 * MΔ / (Real.log (X : ℝ)) ^ A := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : N1 + 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hnX : n < X := (Finset.mem_Ico.1 hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hln_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
            hlogN1_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
          have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln_ge, hlogX_pos]
          have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
          have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
          have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
            sub_nonneg.2 (one_div_le_one_div_of_le hln_pos hln1_ge)
          have hdiff_le : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
              4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
            have hsub_log : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
              have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
              have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                field_simp [hn_pos.ne']; linarith only [hcast]
              linarith only [h1, h2]
            have hrew : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                  (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
              field_simp [hln_pos.ne', hln1_pos.ne']
            rw [hrew]
            have hden : (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
              have h1 : (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hln_ge 2
                linarith only [this]
              have h2 : (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hln1_ge hln_pos.le
              exact h1.trans h2
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                  (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / ((1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_left (sub_nonneg.2 hln1_ge) (by positivity) hden
              _ ≤ (1 / (n : ℝ)) / ((1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_right hsub_log (by positivity)
              _ = 4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by field_simp [hn_pos.ne', hlogX_pos.ne']
          have hpow_ge : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2 := by
            have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
              Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
            have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
            nlinarith only [h1, h2, (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (A + 2))]
          have hDc := hDelta_clean n (by omega) hnX.le
          calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
              ≤ (MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * (4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
                mul_le_mul hDc hdiff_le hdiff_nn (by positivity)
            _ = 4 * MΔ / ((Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2) := by
                field_simp [hn_pos.ne', hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos (A + 2)).ne']
            _ ≤ 4 * MΔ / (Real.log (X : ℝ)) ^ A :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ = ((Finset.Ico (N1 + 1) X).card : ℝ) * (4 * MΔ / (Real.log (X : ℝ)) ^ A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (4 * MΔ / (Real.log (X : ℝ)) ^ A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : X - (N1 + 1) ≤ X)
      _ = 4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (|Δ X d| * (1 / Real.log (X : ℝ)) + |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
            ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hper
    _ = (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ)) +
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico (N1 + 1) X,
          (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
    _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [hterm1, hterm2, hterm3]
    _ ≤ 10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have hnn : 0 ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
        have h10 : MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
            4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 4 * (MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
            10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
        linarith only [hnn, h10]

end

end Zneg2Chen

import Mathlib
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.AtypicalPrimes
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.VaughanSplit
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.TypeIEngine
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.TypicalBound

/-!
# Quantitative cancellation of Moebius and Liouville on shifted primes

Proves `Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2` (short-interval exceptional set
bound for Moebius and Liouville on shifted primes) as an immediate corollary with `E = ∅` of
`target_mobius_liouville_rate`: for every `ε > 0`, there is `C > 0`
such that for all `N ≥ 3`,
`|∑_{p < N} μ(N - p)| ≤ C * π(N) / (log N)^(1/2 - ε)` and
`|∑_{p < N} λ(N - p)| ≤ C * π(N) / (log N)^(1/2 - ε)`.
-/

namespace KcOmegaParityExceptionalIntervalV2

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt
  KcOmegaParityExceptionalIntervalV2.AtypicalPrimes KcOmegaParityExceptionalIntervalV2.VaughanSplit
  KcOmegaParityExceptionalIntervalV2.TypeIEngine KcOmegaParityExceptionalIntervalV2.TypicalBound
open scoped BigOperators Classical

set_option maxHeartbeats 1200000 in
/-- Unconditional (via GRH in `Main`) quantitative cancellation for both `moebius` and `liouville`
on shifted primes `N - p` (`p < N`), for all `N ≥ 3`. -/
theorem target_mobius_liouville_rate :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| ≤
        C * (((Finset.range (N+1)).filter Nat.Prime).card : ℝ) / (Real.log (N:ℝ))^(1/2 - ε) ∧
      |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| ≤
        C * (((Finset.range (N+1)).filter Nat.Prime).card : ℝ) / (Real.log (N:ℝ))^(1/2 - ε) := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'1 : ε' < 1 := by linarith
  -- Obtain unified k and N_typ from TypicalBound (with A = 3)
  obtain ⟨k, hk1, N_typ, hNtyp100, hTyp⟩ :=
    typical_vonMangoldt_bound (ε := ε') (A := 3) hε'0 hε'1 (by norm_num)
  -- Obtain atypical primes bound with the same k
  obtain ⟨C_atyp, hCatyp_pos, N_atyp, hNatyp100, hAtyp⟩ :=
    atypical_primes_bound ε' hε'0 hε'half k hk1
  -- Obtain PNT lower bound
  obtain ⟨N_pi, hNpi4, hPiLo⟩ := piNat_lower_bound
  -- Ensure L = log N ≥ 100 and 10 * L^2 ≤ exp(L / 2)
  obtain ⟨L_sq, _, hLsq⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10) (α := 2) (c := 1 / 2) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  let L_min : ℝ := max 100 L_sq
  let N₀ : ℕ := max (max N_typ N_atyp) (max N_pi (⌈Real.exp L_min⌉₊ + 1))
  have hN₀_ge100 : 100 ≤ N₀ :=
    le_trans hNtyp100 (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Small-N constant
  let M_sm : ℝ := max ((Real.log (N₀ : ℝ)) ^ (1 / 2 - ε)) ((Real.log 3) ^ (1 / 2 - ε))
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hMsm_pos : 0 < M_sm := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog3_pos _) (le_max_right _ _)
  let C_big : ℝ := C_atyp + 30
  let C_tot : ℝ := max C_big ((N₀ : ℝ) * M_sm + 1)
  refine ⟨C_tot, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_big) (le_max_left _ _), fun N hN3 => ?_⟩
  -- Unified proof for both isLiou = false and isLiou = true
  have hboth : ∀ isLiou : Bool,
      |(∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn isLiou (N - p) : ℝ))| ≤
        C_tot * (piNat N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by
    intro isLiou
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    by_cases hNge : N₀ ≤ N
    · -- Large N ≥ N₀
      have hN_typ : N_typ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hNge
      have hN_atyp : N_atyp ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hNge
      have hN_pi : N_pi ≤ N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hNge
      have hN100 : 100 ≤ N := hN₀_ge100.trans hNge
      set L : ℝ := Real.log (N : ℝ)
      have hL_ge : L_min ≤ L := by
        have h1 : Real.exp L_min ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L_min⌉₊ ≤ N by
            have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hNge; omega))
        calc L_min = Real.log (Real.exp L_min) := (Real.log_exp L_min).symm
          _ ≤ L := Real.log_le_log (Real.exp_pos L_min) h1
      have hL100 : 100 ≤ L := (le_max_left _ _).trans hL_ge
      have hL1 : 1 ≤ L := by linarith
      set B : ℕ := ChowlaPoolTypeI.poolB ε' N
      set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε' / 16))⌋₊
      set W : ℕ := ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊
      set typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH ε' N j v)).card
      have hred := prime_sum_to_vonMangoldt_typical (W := W) (z := z) hN100 (by linarith) typ
        (targetFn isLiou) (abs_targetFn_le_one isLiou)
      dsimp only at hred
      have hatyp := hAtyp N hN_atyp
      dsimp only at hatyp
      have htyp := hTyp N hN_typ isLiou
      dsimp only at htyp
      have hpi_lo : (N : ℝ) / L ≤ 2 * (piNat N : ℝ) := by
        have h := hPiLo N hN_pi
        rw [div_le_iff₀ (by positivity)] at h
        rw [div_le_iff₀ hlogN_pos]
        linarith
      -- Comparison of rpow exponents: L^(1/2 - ε) ≤ L^(1/2 - ε') ≤ L^(1/2) ≤ L
      have hpow_eps : L ^ (1 / 2 - ε) ≤ L ^ (1 / 2 - ε') :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hpow_half : L ^ (1 / 2 - ε') ≤ L ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hpow_one : L ^ (1 / 2 : ℝ) ≤ L := by
        calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = L := Real.rpow_one L
      set Q : ℝ := (piNat N : ℝ) / L ^ (1 / 2 - ε)
      have hQ_ge_eps' : (piNat N : ℝ) / L ^ (1 / 2 - ε') ≤ Q :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hlogN_pos _) hpow_eps
      have hQ_ge_half : (piNat N : ℝ) / L ^ (1 / 2 : ℝ) ≤ Q :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hlogN_pos _)
          (hpow_eps.trans hpow_half)
      have hQ_ge_L : (piNat N : ℝ) / L ≤ Q :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hlogN_pos _)
          (hpow_eps.trans (hpow_half.trans hpow_one))
      -- Term 1: atypical primes ≤ C_atyp * Q
      have hterm1 : (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ) ≤ C_atyp * Q := by
        have h1 : C_atyp * (piNat N : ℝ) / L ^ (1 / 2 - ε') ≤ C_atyp * Q := by
          dsimp only [Q]; rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hQ_ge_eps' hCatyp_pos.le
        exact hatyp.trans h1
      -- Term 2a: 12 * N / L^2 ≤ 24 * Q
      have hterm2a : 12 * (N : ℝ) / L ^ 2 ≤ 24 * Q := by
        calc 12 * (N : ℝ) / L ^ 2 = 12 * ((N : ℝ) / L) / L := by ring
          _ ≤ 12 * (2 * (piNat N : ℝ)) / L := div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
          _ = 24 * ((piNat N : ℝ) / L) := by ring
          _ ≤ 24 * Q := mul_le_mul_of_nonneg_left hQ_ge_L (by norm_num)
      -- Term 2b: piNat N * (log L / L) ≤ 2 * Q
      have hterm2b : (piNat N : ℝ) * (Real.log L / L) ≤ 2 * Q := by
        have hlogL_le : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
          have h1 : Real.log (L ^ (1 / 2 : ℝ)) ≤ L ^ (1 / 2 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogN_pos (1 / 2 : ℝ))]
          rw [Real.log_rpow hlogN_pos] at h1
          linarith
        have hdiv : Real.log L / L ≤ 2 / L ^ (1 / 2 : ℝ) := by
          have hLsplit : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hlogN_pos]; norm_num
          rw [div_le_div_iff₀ hlogN_pos (Real.rpow_pos_of_pos hlogN_pos _)]
          calc Real.log L * L ^ (1 / 2 : ℝ)
              ≤ (2 * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hlogL_le (Real.rpow_nonneg hlogN_pos.le _)
            _ = 2 * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
            _ = 2 * L := by rw [← hLsplit]
        calc (piNat N : ℝ) * (Real.log L / L)
            ≤ (piNat N : ℝ) * (2 / L ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
          _ = 2 * ((piNat N : ℝ) / L ^ (1 / 2 : ℝ)) := by ring
          _ ≤ 2 * Q := mul_le_mul_of_nonneg_left hQ_ge_half (by norm_num)
      -- Term 3: 2 * max W z / L + 2 * L + 4 * sqrt N ≤ 2 * Q
      have hterm3 : 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) ≤ 2 * Q := by
        have hsqrt_eq : Real.sqrt (N : ℝ) = Real.exp (L / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]; congr 1; ring
        have hW_le_sq : (W : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [hsqrt_eq]
          have h1 : (W : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
          have h2 : (N : ℝ) ^ (1 / 40 : ℝ) = Real.exp (L / 40) := by
            rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
          exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr (by linarith)))
        have hz_le_sq : (z : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [hsqrt_eq]
          have h1 : (z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε' / 16)) := Nat.floor_le (Real.exp_nonneg _)
          have h2 : L ^ (1 / 2 - ε' / 16) ≤ L / 2 := by
            have h3 : L ^ (1 / 2 - ε' / 16) ≤ L ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            have h4 : 2 * L ^ (1 / 2 : ℝ) ≤ L := by
              have hsq : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
                have h4le : (2 : ℝ) ^ 2 ≤ L := by linarith
                have := Real.rpow_le_rpow (by positivity) h4le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
                norm_num at this; exact this
              have hmul := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hlogN_pos.le (1 / 2 : ℝ))
              rw [← Real.rpow_add hlogN_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hmul
              exact hmul
            linarith
          exact h1.trans (Real.exp_le_exp.mpr h2)
        have hmax_le : (max W z : ℝ) ≤ Real.sqrt (N : ℝ) := max_le hW_le_sq hz_le_sq
        have hL_le_sq : L ≤ Real.sqrt (N : ℝ) := by
          rw [hsqrt_eq]
          have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
          have h2 : 10 * L ^ 2 ≤ Real.exp (L / 2) := by
            have h := hLsq L ((le_max_right _ _).trans hL_ge)
            rw [Real.rpow_one, show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2] at h
            simpa only [show (1 / 2 : ℝ) * L = L / 2 by ring] using h
          nlinarith
        have h10sq : 10 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / L ^ 2 := by
          rw [le_div_iff₀ (by positivity), hsqrt_eq]
          have hN_exp : (N : ℝ) = Real.exp (L / 2) * Real.exp (L / 2) := by
            rw [← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hNpos]
          rw [hN_exp]
          have h2 : 10 * L ^ 2 ≤ Real.exp (L / 2) := by
            have h := hLsq L ((le_max_right _ _).trans hL_ge)
            rw [Real.rpow_one, show L ^ (2 : ℝ) = L ^ 2 by exact_mod_cast Real.rpow_natCast L 2] at h
            simpa only [show (1 / 2 : ℝ) * L = L / 2 by ring] using h
          have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (L / 2))
          linarith
        have hsum_le : 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) ≤ 10 * Real.sqrt (N : ℝ) := by
          have hdiv_le : 2 * (max W z : ℝ) / L ≤ 2 * Real.sqrt (N : ℝ) := by
            calc 2 * (max W z : ℝ) / L ≤ 2 * Real.sqrt (N : ℝ) / 1 :=
                  div_le_div₀ (by positivity) (by linarith) zero_lt_one hL1
              _ = 2 * Real.sqrt (N : ℝ) := div_one _
          linarith
        calc 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ)
            ≤ 10 * Real.sqrt (N : ℝ) := hsum_le
          _ ≤ (N : ℝ) / L ^ 2 := h10sq
          _ = ((N : ℝ) / L) / L := by ring
          _ ≤ (2 * (piNat N : ℝ)) / L := div_le_div_of_nonneg_right hpi_lo hlogN_pos.le
          _ = 2 * ((piNat N : ℝ) / L) := by ring
          _ ≤ 2 * Q := mul_le_mul_of_nonneg_left hQ_ge_L (by norm_num)
      -- Term 4: |typical_sum| / L ≤ (N / L^3) / L ≤ 2 * Q
      have hterm4 :
          |∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
            ArithmeticFunction.vonMangoldt n * (targetFn isLiou (N - n) : ℝ)| / L ≤ 2 * Q := by
        have hL3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
        rw [hL3] at htyp
        calc _ ≤ ((N : ℝ) / L ^ 3) / L := div_le_div_of_nonneg_right htyp hlogN_pos.le
          _ = ((N : ℝ) / L) / L ^ 3 := by ring
          _ ≤ (2 * (piNat N : ℝ)) / L ^ 3 := div_le_div_of_nonneg_right hpi_lo (by positivity)
          _ ≤ (2 * (piNat N : ℝ)) / L :=
              div_le_div_of_nonneg_left (by positivity) hlogN_pos (by nlinarith)
          _ = 2 * ((piNat N : ℝ) / L) := by ring
          _ ≤ 2 * Q := mul_le_mul_of_nonneg_left hQ_ge_L (by norm_num)
      -- Combine: (C_atyp + 24 + 2 + 2 + 2) * Q = C_big * Q ≤ C_tot * Q
      have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
      have hC_le : C_big ≤ C_tot := le_max_left _ _
      calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn isLiou (N - p) : ℝ)|
          ≤ C_big * Q := by dsimp only [C_big]; linarith
        _ ≤ C_tot * Q := mul_le_mul_of_nonneg_right hC_le hQ_nn
        _ = C_tot * (piNat N : ℝ) / L ^ (1 / 2 - ε) := by dsimp only [Q]; ring
    · -- Small N: 3 ≤ N < N₀
      have hN_le_N0 : N ≤ N₀ := by omega
      have hpi_ge1 : (1 : ℝ) ≤ (piNat N : ℝ) := by
        have h2mem : 2 ∈ (Finset.range (N + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
        have hpos : 1 ≤ piNat N := Finset.card_pos.mpr ⟨2, h2mem⟩
        exact_mod_cast hpos
      have hlog_bounds : Real.log 3 ≤ Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) :=
        ⟨Real.log_le_log (by norm_num) (by exact_mod_cast hN3),
         Real.log_le_log hNpos (by exact_mod_cast hN_le_N0)⟩
      have hrpow_le_M : (Real.log (N : ℝ)) ^ (1 / 2 - ε) ≤ M_sm := by
        by_cases hsign : 0 ≤ 1 / 2 - ε
        · exact (Real.rpow_le_rpow hlogN_pos.le hlog_bounds.2 hsign).trans (le_max_left _ _)
        · have hneg : 1 / 2 - ε ≤ 0 := by linarith
          have h1 : (Real.log (N : ℝ)) ^ (1 / 2 - ε) ≤ (Real.log 3) ^ (1 / 2 - ε) := by
            rw [show (1 / 2 - ε) = -(ε - 1 / 2) by ring, Real.rpow_neg hlogN_pos.le, Real.rpow_neg hlog3_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hlog3_pos _)
              (Real.rpow_le_rpow hlog3_pos.le hlog_bounds.1 (by linarith))
          exact h1.trans (le_max_right _ _)
      have htriv : |∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn isLiou (N - p) : ℝ)| ≤ (N₀ : ℝ) := by
        calc _ ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, |(targetFn isLiou (N - p) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) :=
              Finset.sum_le_sum fun p _ => abs_targetFn_le_one isLiou (N - p)
          _ = (((Finset.range N).filter Nat.Prime).card : ℝ) := by simp
          _ ≤ (N : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
          _ ≤ (N₀ : ℝ) := by exact_mod_cast hN_le_N0
      have hC_ge : (N₀ : ℝ) * M_sm ≤ C_tot := by
        have := le_max_right C_big ((N₀ : ℝ) * M_sm + 1)
        linarith
      calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn isLiou (N - p) : ℝ)|
          ≤ (N₀ : ℝ) := htriv
        _ = ((N₀ : ℝ) * M_sm) * 1 / M_sm := by field_simp [hMsm_pos.ne']
        _ ≤ (C_tot * (piNat N : ℝ)) / M_sm := by
            refine div_le_div_of_nonneg_right ?_ hMsm_pos.le
            exact mul_le_mul hC_ge hpi_ge1 zero_le_one (by positivity)
        _ ≤ C_tot * (piNat N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 - ε) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogN_pos _) hrpow_le_M
  constructor
  · have hm := hboth false
    have hcast : ((|∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| : ℤ) : ℝ) =
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn false (N - p) : ℝ)| := by
      rw [Int.cast_abs, Int.cast_sum]
      congr 1
    unfold piNat at hm
    simpa only [hcast] using hm
  · have hl := hboth true
    have hcast : ((|∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| : ℤ) : ℝ) =
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (targetFn true (N - p) : ℝ)| := by
      rw [Int.cast_abs, Int.cast_sum]
      congr 1
    unfold piNat at hl
    simpa only [hcast] using hl

end KcOmegaParityExceptionalIntervalV2

theorem Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2 : (by
  classical
  exact
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ a len : ℕ, X ≤ a → a + len ≤ 2*X → (Real.log (X:ℝ))^(3.6 * (10:ℝ)^8 + A) ≤ (len:ℝ) →
        ∃ E : Finset ℕ, E ⊆ Finset.Icc a (a+len) ∧ (E.card : ℝ) ≤ C * (len:ℝ) / (Real.log (X:ℝ))^A ∧
          ∀ N ∈ Finset.Icc a (a+len), N ∉ E →
            |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| ≤ C * (pi N : ℝ) / (Real.log (N:ℝ))^(1/2 - ε) ∧
            |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| ≤ C * (pi N : ℝ) / (Real.log (N:ℝ))^(1/2 - ε)) := by
  dsimp only
  intro A _hA ε hε
  obtain ⟨C, hCpos, hbound⟩ := KcOmegaParityExceptionalIntervalV2.target_mobius_liouville_rate ε hε
  refine ⟨C, hCpos, 3, fun X hX a len hXa _ _ => ?_⟩
  refine ⟨∅, Finset.empty_subset _, ?_, fun N hN _ => ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    positivity
  · have hN3 : 3 ≤ N := by
      have haN : a ≤ N := (Finset.mem_Icc.mp hN).1
      omega
    exact hbound N hN3

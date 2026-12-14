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

namespace Zneg2Chen

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Uniform Siegel–Walfisz bound for unweighted primary primes `∑_{p ∈ gPrimaryPrimes T} χ(p)`. -/
lemma gaussian_sw_primaryPrimes_uniform (E B δ : ℝ) (hE : 0 < E) (hB : 0 < B)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℕ, T ≤ X →
        ∀ c : ZInt, IsPrimary c → (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖ ≤
              C * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
              C * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primitive (E + 1) (B + 1)
    (by linarith only [hE]) (by linarith only [hB])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (E + 3) (by positivity : (0 : ℝ) < δ / 16)
  have hev2 : ∀ᶠ x : ℝ in atTop,
      (8 / δ) ^ B ≤ (δ / 8) * Real.log x ∧ Real.exp 4 ≤ x ∧ (16 : ℝ) ≤ x ^ (δ / 2) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp ((8 / δ) ^ (B + 1)) ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 4 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ^ (2 / δ) ≤ x := eventually_ge_atTop _
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    refine ⟨?_, hx2, ?_⟩
    · have hlog := Real.log_le_log (Real.exp_pos _) hx1
      rw [Real.log_exp] at hlog
      have hpow : (8 / δ) ^ (B + 1) = (8 / δ) ^ B * (8 / δ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [hpow] at hlog
      have hmul : (δ / 8) * ((8 / δ) ^ B * (8 / δ)) = (8 / δ) ^ B := by field_simp [hδ.ne']
      nlinarith only [hlog, hmul, hδ]
    · have := Real.rpow_le_rpow (by positivity) hx3 (by positivity : (0 : ℝ) ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at this
      have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
      rw [hmul, Real.rpow_one] at this
      exact this
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 16 ⌈X0⌉₊
  let Cbig : ℝ := max 40 (1000 * (Csw + 40) * ((8 / δ) ^ (E + 3) + 1))
  let Csmall : ℝ := 20 * (N0 : ℝ) + 1
  refine ⟨max Cbig Csmall, le_trans (by norm_num : (1 : ℝ) ≤ 40)
    (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X hX T hTX c hcp hc_le χ hprim he hχ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (δ / 2) := Real.one_le_rpow hX1 (by linarith only [hδ])
  have hC_ge40 : (40 : ℝ) ≤ max Cbig Csmall := le_trans (le_max_left _ _) (le_max_left _ _)
  have htriv : ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖ ≤ 20 * (T : ℝ) := by
    by_cases hT0 : T = 0
    · subst hT0
      have hempty : gPrimaryPrimes 0 = ∅ := by
        ext p; simp only [mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
        rintro ⟨hp, h0⟩; have := gnorm_prime_ge_two hp.2; omega
      simp [hempty]
    calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
        ≤ ∑ p ∈ gPrimaryPrimes T, ‖gCharEval χ p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ gPrimaryPrimes T, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ p
      _ = ((gPrimaryPrimes T).card : ℝ) := by simp
      _ ≤ ((gPrimaryBall T).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 20 * (T : ℝ) := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 hT0)
  by_cases hsmall : X ≤ N0
  · have hT_le : (T : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_trans hTX hsmall)
    have hCs : Csmall ≤ max Cbig Csmall := le_max_right _ _
    have hnonneg : 0 ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
    calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
        ≤ 20 * (T : ℝ) := htriv
      _ ≤ Csmall := by dsimp only [Csmall]; linarith only [hT_le]
      _ ≤ max Cbig Csmall := hCs
      _ ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
          have hprod : 1 ≤ (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            nlinarith only [hXδ_ge1, hlogX_pos]
          nlinarith only [hprod, hC_ge40]
      _ ≤ _ := by linarith only [hnonneg]
  · by_cases hTsmall : (T : ℝ) ≤ (X : ℝ) ^ (δ / 2)
    · have hnonneg : 0 ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
      calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
          ≤ 20 * (T : ℝ) := htriv
        _ ≤ 40 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            nlinarith only [hTsmall, hXδ_ge1, hlogX_pos]
        _ ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge40 (by positivity))
              (by linarith only [hlogX_pos])
        _ ≤ _ := by linarith only [hnonneg]
    · push_neg at hTsmall
      have hX_ge : X0 ≤ (X : ℝ) :=
        (Nat.le_ceil X0).trans (by
          have h1 : N0 < X := Nat.lt_of_not_le hsmall
          have h2 : ⌈X0⌉₊ ≤ N0 := le_max_right _ _
          exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
      obtain ⟨hlog_pow_le, hlog_big, hX_exp4, hXδ_ge16⟩ := hX0 (X : ℝ) hX_ge
      have hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 4) hX_exp4
        rwa [Real.log_exp] at this
      have hT16 : 16 ≤ T := by
        have h : (16 : ℝ) < (T : ℝ) := lt_of_le_of_lt hXδ_ge16 hTsmall
        have : 16 < T := by exact_mod_cast h
        omega
      let M : ℕ := Nat.sqrt T
      have hM_ge4 : 4 ≤ M := by
        dsimp only [M]; rw [Nat.le_sqrt]; omega
      have hMT : M < T := by
        dsimp only [M]; have hsq := Nat.sqrt_le T; nlinarith only [hsq, hT16, hM_ge4]
      have hM_real_le : (M : ℝ) ≤ Real.sqrt (T : ℝ) := by
        have hsq : ((M : ℝ)) ^ 2 ≤ (T : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le T
        calc (M : ℝ) = Real.sqrt ((M : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg M)).symm
          _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hsq
      have hsplit : ∑ p ∈ gPrimaryPrimes T, gCharEval χ p =
          (∑ p ∈ gPrimaryPrimes M, gCharEval χ p) +
          ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p := by
        have hsub : gPrimaryPrimes M ⊆ gPrimaryPrimes T := fun p hp =>
          mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, le_trans (mem_gPrimaryPrimes.1 hp).2 hMT.le⟩
        rw [← Finset.sum_sdiff hsub, add_comm]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryPrimes]
        constructor
        · rintro ⟨⟨hp, hle⟩, hnot⟩; exact ⟨⟨hp, hle⟩, by by_contra h; exact hnot ⟨hp, by omega⟩⟩
        · rintro ⟨⟨hp, hle⟩, hgt⟩; exact ⟨⟨hp, hle⟩, fun h => by omega⟩
      -- Bound for S(n) = ∑_{p ∈ gPrimaryPrimes n} log(N(p)) * χ(p) for all n ∈ [M, T]
      let S : ℕ → ℂ := fun n => ∑ p ∈ gPrimaryPrimes n, (Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p
      have hXδ4_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (δ / 4) := by
        have hsq : ((X : ℝ) ^ (δ / 4)) ^ 2 = (X : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        nlinarith only [hsq, hXδ_ge16, Real.rpow_nonneg hXpos.le (δ / 4)]
      have hn_ge_X8 : ∀ n : ℕ, M ≤ n → (X : ℝ) ^ (δ / 8) ≤ (n : ℝ) := by
        intro n hnM
        have hMsq : (T : ℝ) / 2 ≤ ((M : ℝ)) ^ 2 := by
          have hlt : (T : ℝ) < ((M : ℝ) + 1) ^ 2 := by
            have h1 : T < (M + 1) * (M + 1) := Nat.lt_succ_sqrt T
            have h2 : (T : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at h2; nlinarith only [h2]
          have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
          nlinarith only [hlt, hM4]
        have hX_split : (X : ℝ) ^ (δ / 4) ≤ (X : ℝ) ^ (δ / 2) / 2 := by
          have hmul : (X : ℝ) ^ (δ / 4) * (X : ℝ) ^ (δ / 4) = (X : ℝ) ^ (δ / 2) := by
            rw [← Real.rpow_add hXpos]; congr 1; ring
          nlinarith only [hmul, hXδ4_ge4]
        have hsq_eq : ((X : ℝ) ^ (δ / 8)) ^ 2 = (X : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        have hnM' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
        have hn_sq : ((X : ℝ) ^ (δ / 8)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have : (M : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hnM' 2
          linarith only [hsq_eq, hX_split, hTsmall, hMsq, this]
        nlinarith only [hn_sq, Real.rpow_nonneg hXpos.le (δ / 8), Nat.cast_nonneg (α := ℝ) n]
      have hlogn_ge : ∀ n : ℕ, M ≤ n → (δ / 8) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
        intro n hnM
        have h := Real.log_le_log (by positivity) (hn_ge_X8 n hnM)
        rwa [Real.log_rpow hXpos] at h
      have hS_bound : ∀ n : ℕ, M ≤ n → n ≤ T →
          ‖S n‖ ≤ (Csw + 40) * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
        intro n hnM hnT
        have hn4 : 4 ≤ n := le_trans hM_ge4 hnM
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln := hlogn_ge n hnM
        have hln_pos : 0 < Real.log (n : ℝ) := by
          have : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
          linarith only [this, hln]
        have hln_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log hn_pos (by exact_mod_cast (le_trans hnT hTX) : (n : ℝ) ≤ (X : ℝ))
        have hc_n : (gnorm c : ℝ) ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
          have hlogX_le : Real.log (X : ℝ) ≤ (8 / δ) * Real.log (n : ℝ) := by
            calc Real.log (X : ℝ) = (8 / δ) * ((δ / 8) * Real.log (X : ℝ)) := by field_simp [hδ.ne']
              _ ≤ (8 / δ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hln (by positivity)
          calc (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B := hc_le
            _ ≤ ((8 / δ) * Real.log (n : ℝ)) ^ B := Real.rpow_le_rpow hlogX_pos.le hlogX_le hB.le
            _ = (8 / δ) ^ B * (Real.log (n : ℝ)) ^ B := Real.mul_rpow (by positivity) hln_pos.le
            _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ B :=
                mul_le_mul_of_nonneg_right (le_trans hlog_big hln) (by positivity)
            _ = (Real.log (n : ℝ)) ^ (B + 1) := by
                rw [Real.rpow_add hln_pos, Real.rpow_one, mul_comm]
        have hpsi_sw := hsw n (by omega) c hcp hc_n χ hprim he hχ
        have hdiff_pp : ‖S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ ≤
            40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          have hsub : gPrimaryPrimes n ⊆ gPrimaryBall n := Finset.filter_subset _ _
          have heq : ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z - S n =
              ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z := by
            dsimp only [S]
            rw [← Finset.sum_sdiff hsub]
            have hpr : ∑ p ∈ gPrimaryPrimes n, (gLambda p : ℂ) * gCharEval χ p =
                ∑ p ∈ gPrimaryPrimes n, (Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p :=
              Finset.sum_congr rfl fun p hp => by rw [gLambda_prime (mem_gPrimaryPrimes.1 hp).1]
            rw [hpr]; ring
          rw [norm_sub_rev, heq]
          have hstep : ‖∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z‖ ≤
              gPsi n - gTheta n := by
            have hgt : gPsi n - gTheta n = ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
              unfold gPsi gTheta
              rw [← Finset.sum_sdiff hsub]
              have hpr : ∑ p ∈ gPrimaryPrimes n, gLambda p = ∑ p ∈ gPrimaryPrimes n, Real.log (gnorm p : ℝ) :=
                Finset.sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.1 hp).1
              linarith only [hpr]
            rw [hgt]
            calc ‖∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z‖
                ≤ ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, ‖(gLambda z : ℂ) * gCharEval χ z‖ := norm_sum_le _ _
              _ ≤ ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
                  exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ z)
          exact hstep.trans (gPsi_sub_gTheta_le n (by omega)).2
        have hsqrt_n_ge : (Real.log (X : ℝ)) ^ (E + 3) ≤ Real.sqrt (n : ℝ) := by
          have h1 : (X : ℝ) ^ (δ / 16) ≤ Real.sqrt (n : ℝ) := by
            have hsq : ((X : ℝ) ^ (δ / 16)) ^ 2 = (X : ℝ) ^ (δ / 8) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
            have := hn_ge_X8 n hnM
            rw [← Real.sq_sqrt hn_pos.le] at this
            nlinarith only [hsq, this, Real.rpow_nonneg hXpos.le (δ / 16), Real.sqrt_nonneg (n : ℝ)]
          exact hlog_pow_le.trans h1
        have hpp_le : 40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
            40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
          have h1 : Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (Real.log (X : ℝ)) ^ (E + 1) := by
            rw [le_div_iff₀ (by positivity)]
            have hmul : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1) = (Real.log (X : ℝ)) ^ (E + 3) := by
              rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]
              congr 1; push_cast; ring
            have hln2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hln_pos.le hln_le 2
            calc Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1)
                ≤ Real.sqrt (n : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln2 (Real.sqrt_nonneg _)) (by positivity)
              _ = Real.sqrt (n : ℝ) * (Real.log (X : ℝ)) ^ (E + 3) := by rw [mul_assoc, hmul]
              _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_n_ge (Real.sqrt_nonneg _)
              _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have h2 : (n : ℝ) / (Real.log (X : ℝ)) ^ (E + 1) ≤
              (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
            refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
            refine Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hE])
            nlinarith only [hδ1, hlogX_pos]
          calc 40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2
              = 40 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
            _ ≤ 40 * ((n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
            _ = 40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by ring
        have hsw_le : Csw * (n : ℝ) / (Real.log (n : ℝ)) ^ (E + 1) ≤
            Csw * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow (by positivity) hln (by linarith only [hE]))
        have htri : ‖S n‖ ≤ ‖S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ +
            ‖∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ := by
          have := norm_add_le (S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z)
            (∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z)
          simpa using this
        have hcomb : Csw * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) +
            40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) =
            (Csw + 40) * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by ring
        linarith only [htri, hdiff_pp, hpsi_sw, hpp_le, hsw_le, hcomb]
      -- Abel summation helper for any real-linear coordinate proj : ℂ →+ ℝ (Re or Im)
      let Dden : ℝ := ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1)
      have hDden_pos : 0 < Dden := by dsimp only [Dden]; positivity
      have hcoord : ∀ (proj : ℂ → ℝ),
          (∀ x y : ℂ, proj (x + y) = proj x + proj y) →
          (∀ s : Finset ZInt, ∀ f : ZInt → ℂ, proj (∑ x ∈ s, f x) = ∑ x ∈ s, proj (f x)) →
          (∀ (r : ℝ) (z : ℂ), proj ((r : ℂ) * z) = r * proj z) →
          (∀ z : ℂ, |proj z| ≤ ‖z‖) →
          |proj (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p)| ≤
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        intro proj hadd_p hsum_p hmul_p habs_p
        let Sp : ℕ → ℝ := fun n => proj (S n)
        have hfib : proj (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p) =
            ∑ n ∈ Finset.Icc (M + 1) T, (Sp n - Sp (n - 1)) * (1 / Real.log (n : ℝ)) := by
          rw [hsum_p]
          have hpart : ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), proj (gCharEval χ p) =
              ∑ n ∈ Finset.Icc (M + 1) T,
                ∑ p ∈ ((gPrimaryPrimes T).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n),
                  proj (gCharEval χ p) := by
            symm
            refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
            rcases Finset.mem_filter.1 hp with ⟨hpb, hgt⟩
            exact Finset.mem_Icc.2 ⟨by omega, (mem_gPrimaryPrimes.1 hpb).2⟩
          rw [hpart]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnM1 : M + 1 ≤ n := (Finset.mem_Icc.1 hn).1
          have hnT : n ≤ T := (Finset.mem_Icc.1 hn).2
          have hn2 : 2 ≤ n := by omega
          have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
          have hsub : gPrimaryPrimes (n - 1) ⊆ gPrimaryPrimes n := fun p hp =>
            mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, by have := (mem_gPrimaryPrimes.1 hp).2; omega⟩
          have hsdiff : ((gPrimaryPrimes T).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n) =
              gPrimaryPrimes n \ gPrimaryPrimes (n - 1) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryPrimes]
            constructor
            · rintro ⟨⟨⟨hp, _⟩, _⟩, rfl⟩; exact ⟨⟨hp, le_rfl⟩, fun h => by omega⟩
            · rintro ⟨⟨hp, hle⟩, hnot⟩
              refine ⟨⟨⟨hp, le_trans hle hnT⟩, ?_⟩, ?_⟩
              · by_contra hleM; exact hnot ⟨hp, by omega⟩
              · by_contra hne; exact hnot ⟨hp, by omega⟩
          have hSp_diff : Sp n - Sp (n - 1) =
              Real.log (n : ℝ) * ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1), proj (gCharEval χ p) := by
            dsimp only [Sp, S]
            rw [← Finset.sum_sdiff hsub, hadd_p, hsum_p, hsum_p]
            have hadd : ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1),
                proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) +
                ∑ p ∈ gPrimaryPrimes (n - 1), proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) -
                ∑ p ∈ gPrimaryPrimes (n - 1), proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) =
                ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1),
                  proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) := by ring
            rw [hadd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← hsdiff] at hp
            rw [hmul_p, (Finset.mem_filter.1 hp).2]
          rw [hsdiff, hSp_diff]
          field_simp [hlogn_ne]
        rw [hfib, abel_sum_diff Sp (fun n => 1 / Real.log (n : ℝ)) (by omega) (by omega), Nat.add_sub_cancel]
        have hSp_le : ∀ n : ℕ, M ≤ n → n ≤ T → |Sp n| ≤ (Csw + 40) * (n : ℝ) / Dden := by
          intro n hnM hnT
          exact (habs_p (S n)).trans (hS_bound n hnM hnT)
        have hlog_inv_le : ∀ n : ℕ, M ≤ n → 1 / Real.log (n : ℝ) ≤ (8 / δ) / Real.log (X : ℝ) := by
          intro n hnM
          have hln := hlogn_ge n hnM
          have hpos : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
          calc 1 / Real.log (n : ℝ) ≤ 1 / ((δ / 8) * Real.log (X : ℝ)) :=
                one_div_le_one_div_of_le hpos hln
            _ = (8 / δ) / Real.log (X : ℝ) := by field_simp [hδ.ne', hlogX_pos.ne']
        have hT_term : |Sp T * (1 / Real.log (T : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
          have hlnT : 0 < Real.log (T : ℝ) := by
            have := hlogn_ge T hMT.le; linarith only [this, (by positivity : 0 < (δ / 8) * Real.log (X : ℝ))]
          rw [abs_mul, abs_of_pos (one_div_pos.2 hlnT)]
          calc |Sp T| * (1 / Real.log (T : ℝ))
              ≤ ((Csw + 40) * (T : ℝ) / Dden) * ((8 / δ) / Real.log (X : ℝ)) :=
                mul_le_mul (hSp_le T hMT.le le_rfl) (hlog_inv_le T hMT.le) (by positivity) (by positivity)
            _ = (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
                dsimp only [Dden]
                rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                  rw [← Real.inv_rpow (by positivity), inv_div]
                have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) = (8 / δ) ^ (E + 2) := by
                  rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
                have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (E + 2) := by
                  rw [← Real.rpow_add_one hlogX_pos.ne']; congr 1; ring
                rw [div_mul_div_comm, ← hp2]
                have h1 : ((Csw + 40) * (T : ℝ) * (8 / δ)) /
                    ((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) =
                    (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ)) * (T : ℝ) /
                    ((Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                rw [h1, hinv, hp1]
        have hM_term : |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
          have hlnM1 : 0 < Real.log ((M + 1 : ℕ) : ℝ) := by
            have := hlogn_ge (M + 1) (by omega); linarith only [this, (by positivity : 0 < (δ / 8) * Real.log (X : ℝ))]
          rw [abs_mul, abs_of_pos (one_div_pos.2 hlnM1)]
          have hMT' : (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMT.le
          have hSpM : |Sp M| ≤ (Csw + 40) * (T : ℝ) / Dden :=
            (hSp_le M le_rfl hMT.le).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMT' (by positivity)) hDden_pos.le)
          calc |Sp M| * (1 / Real.log ((M + 1 : ℕ) : ℝ))
              ≤ ((Csw + 40) * (T : ℝ) / Dden) * ((8 / δ) / Real.log (X : ℝ)) :=
                mul_le_mul hSpM (hlog_inv_le (M + 1) (by omega)) (by positivity) (by positivity)
            _ = (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
                dsimp only [Dden]
                rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                  rw [← Real.inv_rpow (by positivity), inv_div]
                have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) = (8 / δ) ^ (E + 2) := by
                  rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
                have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (E + 2) := by
                  rw [← Real.rpow_add_one hlogX_pos.ne']; congr 1; ring
                rw [div_mul_div_comm, ← hp2]
                have h1 : ((Csw + 40) * (T : ℝ) * (8 / δ)) /
                    ((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) =
                    (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ)) * (T : ℝ) /
                    ((Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                rw [h1, hinv, hp1]
        have hIco_term : |∑ n ∈ Finset.Ico (M + 1) T,
              Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) := by
          calc |∑ n ∈ Finset.Ico (M + 1) T,
                Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
              ≤ ∑ n ∈ Finset.Ico (M + 1) T,
                  |Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Finset.Ico (M + 1) T,
                  (Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnM1 : M + 1 ≤ n := (Finset.mem_Ico.1 hn).1
                have hnT : n < T := (Finset.mem_Ico.1 hn).2
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
                have hln := hlogn_ge n (by omega)
                have hln_pos : 0 < Real.log (n : ℝ) := by
                  have : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
                  linarith only [this, hln]
                have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
                  Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
                have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
                  have := one_div_le_one_div_of_le hln_pos hln1_ge
                  linarith only [this]
                have hdiff_le : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
                    1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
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
                    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
                    field_simp [hln_pos.ne', hln1_pos.ne']
                  rw [hrew]
                  have hden : (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
                    rw [sq]; exact mul_le_mul_of_nonneg_left hln1_ge hln_pos.le
                  calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                        (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                      ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 :=
                        div_le_div_of_nonneg_left (sub_nonneg.2 hln1_ge) (sq_pos_of_pos hln_pos) hden
                    _ ≤ (1 / (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 :=
                        div_le_div_of_nonneg_right hsub_log (sq_nonneg _)
                    _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by field_simp [hn_pos.ne', hln_pos.ne']
                have hdiff_X : 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
                    (8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
                  have hsq_le : ((δ / 8) * Real.log (X : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hln 2
                  calc 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
                      ≤ 1 / ((n : ℝ) * ((δ / 8) * Real.log (X : ℝ)) ^ 2) :=
                        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le hn_pos.le)
                    _ = (8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
                        field_simp [hn_pos.ne', hlogX_pos.ne', hδ.ne']
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                calc |Sp n| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
                    ≤ ((Csw + 40) * (n : ℝ) / Dden) *
                        ((8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
                      mul_le_mul (hSp_le n (by omega) hnT.le) (hdiff_le.trans hdiff_X) hdiff_nn (by positivity)
                  _ = (Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3) := by
                      dsimp only [Dden]
                      rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                      have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                        rw [← Real.inv_rpow (by positivity), inv_div]
                      have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) ^ 2 = (8 / δ) ^ (E + 3) := by
                        rw [← Real.rpow_natCast (8 / δ) 2, ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
                      have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ (E + 3) := by
                        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
                      rw [div_mul_div_comm, ← hp2]
                      have h1 : ((Csw + 40) * (n : ℝ) * (8 / δ) ^ 2) /
                          (((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1)) * ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) =
                          (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ) ^ 2) /
                          ((Real.log (X : ℝ)) ^ (E + 1) * (Real.log (X : ℝ)) ^ 2) := by
                        field_simp [hn_pos.ne', hlogX_pos.ne',
                          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < δ / 8) (E + 1)).ne']
                      rw [h1, hinv, hp1]
            _ = ((Finset.Ico (M + 1) T).card : ℝ) *
                  ((Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (T : ℝ) * ((Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Nat.card_Ico]; exact_mod_cast (by omega : T - (M + 1) ≤ T)
            _ = (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) := by ring
        have h8δ_ge1 : (1 : ℝ) ≤ 8 / δ := by
          rw [le_div_iff₀ hδ]; linarith only [hδ1]
        have hpow_8δ : (8 / δ) ^ (E + 2) ≤ (8 / δ) ^ (E + 3) :=
          Real.rpow_le_rpow_of_exponent_le h8δ_ge1 (by linarith)
        have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
        have hpow_log2 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 2) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        have hpow_log3 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        have hbd2 : (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
          calc (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2)
              ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_8δ (by positivity)) (Nat.cast_nonneg T)) (by positivity)
            _ ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log2
        have hbd3 : (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log3
        have htri : |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ)) +
            ∑ n ∈ Finset.Ico (M + 1) T, Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
            |Sp T * (1 / Real.log (T : ℝ))| + |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| +
            |∑ n ∈ Finset.Ico (M + 1) T, Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := by
          calc |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ)) + _|
              ≤ |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| + |_| := abs_add_le _ _
            _ ≤ (|Sp T * (1 / Real.log (T : ℝ))| + |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))|) + |_| :=
                (add_le_add (abs_sub _ _) le_rfl)
        have hnn : 0 ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
        have h20 : 20 * ((Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E) =
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [htri, hT_term, hM_term, hIco_term, hbd2, hbd3, hnn, h20]
      have hre := hcoord Complex.re Complex.add_re (fun s f => Complex.re_sum s f)
        (fun r z => by simp) Complex.abs_re_le_norm
      have him := hcoord Complex.im Complex.add_im (fun s f => Complex.im_sum s f)
        (fun r z => by simp) Complex.abs_im_le_norm
      have htail : ‖∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖ ≤
          40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have h := Complex.norm_le_abs_re_add_abs_im
          (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p)
        have h40 : 20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E =
            40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [h, hre, him, h40]
      have hhead : ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ ≤
          20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have htrivM : ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ ≤ 20 * (M : ℝ) := by
          calc ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖
              ≤ ∑ p ∈ gPrimaryPrimes M, ‖gCharEval χ p‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ gPrimaryPrimes M, (1 : ℝ) :=
                Finset.sum_le_sum fun p _ => norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ p
            _ = ((gPrimaryPrimes M).card : ℝ) := by simp
            _ ≤ ((gPrimaryBall M).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ ≤ 20 * (M : ℝ) := card_gPrimaryBall_le_twenty (by omega)
        have hsqrtT_ge : (Real.log (X : ℝ)) ^ E ≤ Real.sqrt (T : ℝ) := by
          have h1 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 3) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge4]) (by linarith)
          have h2 : (X : ℝ) ^ (δ / 16) ≤ Real.sqrt (T : ℝ) := by
            have h3 : (X : ℝ) ^ (δ / 16) ≤ (X : ℝ) ^ (δ / 4) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ])
            have h4 : (X : ℝ) ^ (δ / 4) ≤ Real.sqrt (T : ℝ) := by
              have hsq : ((X : ℝ) ^ (δ / 4)) ^ 2 = (X : ℝ) ^ (δ / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
              have := hTsmall.le
              rw [← Real.sq_sqrt (Nat.cast_nonneg T)] at this
              nlinarith only [hsq, this, Real.rpow_nonneg hXpos.le (δ / 4), Real.sqrt_nonneg (T : ℝ)]
            exact h3.trans h4
          exact h1.trans (hlog_pow_le.trans h2)
        have hT_div : Real.sqrt (T : ℝ) ≤ (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
          rw [le_div_iff₀ (by positivity)]
          calc Real.sqrt (T : ℝ) * (Real.log (X : ℝ)) ^ E
              ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrtT_ge (Real.sqrt_nonneg _)
            _ = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
        have h20 : 20 * ((T : ℝ) / (Real.log (X : ℝ)) ^ E) = 20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [htrivM, hM_real_le, hT_div, h20]
      rw [hsplit]
      have htot_C : 40 * (Csw + 40) * (8 / δ) ^ (E + 3) + 20 ≤ max Cbig Csmall := by
        have h1 : 1000 * (Csw + 40) * ((8 / δ) ^ (E + 3) + 1) ≤ Cbig := le_max_right _ _
        have h2 : Cbig ≤ max Cbig Csmall := le_max_left _ _
        have h3 : 0 ≤ (Csw + 40) * (8 / δ) ^ (E + 3) := by positivity
        nlinarith only [h1, h2, h3, hCsw]
      have hC_nn : 0 ≤ max Cbig Csmall := by linarith only [hC_ge40]
      calc ‖(∑ p ∈ gPrimaryPrimes M, gCharEval χ p) +
            ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖
          ≤ ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ +
            ‖∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖ := norm_add_le _ _
        _ ≤ 20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            (add_le_add hhead htail)
        _ = (40 * (Csw + 40) * (8 / δ) ^ (E + 3) + 20) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        _ ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htot_C (Nat.cast_nonneg T)) (by positivity)
        _ ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 0 ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by positivity
            linarith only [this]

/-! ### Section 4: Gaussian Bombieri–Vinogradov for `gLambda`, `gTheta`, and `gPi` -/

/-- Weighted von Mangoldt congruence sum over `z = u * w` (`u ∈ gUnits`, `w ∈ gPrimaryBall X`) with `d ∣ a - z`. -/
def gPsiCong (X : ℕ) (d a : ZInt) : ℝ :=
  ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), gLambda z

/-- Log-weighted prime congruence sum over `gPrimeBall X` with `d ∣ a - p`. -/
def gThetaCong (X : ℕ) (d a : ZInt) : ℝ :=
  ∑ p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ)

/-- Unweighted prime count in `gPrimeBall X` with `d ∣ a - p`. -/
def gPiCong (X : ℕ) (d a : ZInt) : ℕ :=
  ((gPrimeBall X).filter (fun p => d ∣ a - p)).card

/-- Rewrite `gThetaCong` via units and primary primes. -/
lemma gThetaCong_eq_units_primary (X : ℕ) (d a : ZInt) :
    gThetaCong X d a =
      ∑ u ∈ gUnits, ∑ p ∈ (gPrimaryPrimes X).filter (fun p => d ∣ a - u * p), Real.log (gnorm p : ℝ) := by
  unfold gThetaCong
  have h1 : ∑ p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ) =
      ∑ p ∈ gPrimeBall X, if d ∣ a - p then Real.log (gnorm p : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [h1, sum_gPrimeBall_eq_sum_units_primary]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hu' : IsUnit u := (mem_gUnits_iff u).1 hu
  rw [gnorm_mul, gnorm_unit hu', one_mul]

/-- Rewrite `gPiCong` via units and primary primes. -/
lemma gPiCong_eq_units_primary (X : ℕ) (d a : ZInt) :
    (gPiCong X d a : ℝ) =
      ∑ u ∈ gUnits, (((gPrimaryPrimes X).filter (fun p => d ∣ a - u * p)).card : ℝ) := by
  unfold gPiCong
  have h1 : (((gPrimeBall X).filter (fun p => d ∣ a - p)).card : ℝ) =
      ∑ p ∈ gPrimeBall X, if d ∣ a - p then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [h1, sum_gPrimeBall_eq_sum_units_primary]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Finset.sum_boole]

/-- Auxiliary bijection identifying Vaughan Type II sum with the real part of `gBilinearCongSum`. -/
private lemma vaughan_S3_eq_bilinearCong {X U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (d a : ZInt) :
    (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m))) =
      (gBilinearCongSum X (X / V) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if V < gnorm k then (gLambda k : ℂ) else 0) d a).re := by
  unfold gBilinearCongSum
  rw [Complex.re_sum]
  have hR : ∑ u ∈ gUnits, (∑ m ∈ gPrimaryBall (X / V),
      ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
        (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
        (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
      ∑ s ∈ ((gUnits ×ˢ gPrimaryBall (X / V)) ×ˢ gPrimaryBall (X / U)).filter
        (fun s => U < gnorm s.1.2 ∧ V < gnorm s.2 ∧ gnorm s.1.2 * gnorm s.2 ≤ X ∧ d ∣ a - s.1.1 * s.1.2 * s.2),
        vaughanA U s.1.2 * gLambda s.2 := by
    have hre : ∀ u ∈ gUnits,
        (∑ m ∈ gPrimaryBall (X / V),
          ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
            (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
            (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
        ∑ m ∈ gPrimaryBall (X / V), ∑ k ∈ gPrimaryBall (X / U),
          if U < gnorm m ∧ V < gnorm k ∧ gnorm m * gnorm k ≤ X ∧ d ∣ a - u * m * k then
            vaughanA U m * gLambda k else 0 := by
      intro u _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmod : gModMk d (u * m * k) = gModMk d a ↔ d ∣ a - u * m * k := by
        rw [gModMk_eq_iff, dvd_sub_comm]
      simp only [hmod]
      by_cases hmU : U < gnorm m <;> by_cases hkV : V < gnorm k <;>
        by_cases hmk : gnorm m * gnorm k ≤ X <;> by_cases hdvd : d ∣ a - u * m * k <;>
        simp [hmU, hkV, hmk, hdvd]
    rw [Finset.sum_congr rfl hre, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
  rw [hR]
  have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z),
      ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m)) =
      ∑ t ∈ ((gUnits ×ˢ gPrimaryBall X).filter (fun p => U < gnorm p.2 ∧ d ∣ a - p.1 * p.2)).sigma
        (fun p => (gDivisors p.2).filter (fun m => U < gnorm m ∧ V < gnorm (primary (p.2 / m)))),
        vaughanA U t.2 * gLambda (primary (t.1.2 / t.2)) := by
    rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  rw [hL]
  refine Finset.sum_bij
    (fun t _ => ((t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, t.2),
      primary (t.1.2 / t.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
    rcases Finset.mem_filter.1 hp with ⟨hprod, _, hdvd⟩
    rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
    rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzX⟩
    rcases Finset.mem_filter.1 hm with ⟨hmd, hmU, hkV⟩
    have hmp := (mem_gDivisors.1 hmd).2.1
    have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
    have hu_unit := (mem_gUnits_iff t.1.1).1 hu
    let k := primary (t.1.2 / t.2)
    have hmk : primary (t.2 * k) = t.1.2 := by rw [primary_mul_cofactor hmd, primary_eq_self hzp]
    have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by simpa [primary] using hmk
    have hu'_unit := hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
    have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
      rw [← hmk_eq]; ring
    have hgn : gnorm t.2 * gnorm k ≤ X := by rw [← gnorm_eq_mul_cofactor hmd]; exact hzX
    have hm_le : gnorm t.2 ≤ X / V := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < V)]
      exact (Nat.mul_le_mul_left _ (le_of_lt hkV)).trans hgn
    have hk_le : gnorm k ≤ X / U := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U), mul_comm]
      exact (Nat.mul_le_mul_right _ (le_of_lt hmU)).trans hgn
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨(mem_gUnits_iff _).2 hu'_unit, mem_gPrimaryBall.2 ⟨hmp, hm_le⟩⟩,
      mem_gPrimaryBall.2 ⟨hkp, hk_le⟩⟩, hmU, hkV, hgn, by rw [hprod_eq]; exact hdvd⟩
  · intro t1 ht1 t2 ht2 heq
    have hm_eq : t1.2 = t2.2 := congrArg (fun x => x.1.2) heq
    have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd heq
    have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
        t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val :=
      congrArg (fun x => x.1.1) heq
    rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
    rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
    have hz1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1
    have hz2p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1
    have hz_eq : t1.1.2 = t2.1.2 := by
      have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
      have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
      rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
      rw [← h1, ← h2, hk_eq, hm_eq]
    have hu1_eq : t1.1.1 = t2.1.1 := by
      rw [hk_eq, hm_eq] at hu_eq
      exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
    rcases t1 with ⟨⟨u1, z1⟩, m1⟩
    rcases t2 with ⟨⟨u2, z2⟩, m2⟩
    simp only at hm_eq hz_eq hu1_eq; subst hm_eq; subst hz_eq; subst hu1_eq; rfl
  · intro s hs
    rcases Finset.mem_filter.1 hs with ⟨hprod, hmU, hkV, hmkX, hdvd⟩
    rcases Finset.mem_product.1 hprod with ⟨hpr1, hkb⟩
    rcases Finset.mem_product.1 hpr1 with ⟨hu, hmb⟩
    rcases mem_gPrimaryBall.1 hmb with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkb with ⟨hkp, _⟩
    have hu_unit := (mem_gUnits_iff s.1.1).1 hu
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    let z := primary (s.1.2 * s.2)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
    have hz0 := isPrimary_ne_zero hzp
    have hzX : gnorm z ≤ X := by rw [gnorm_primary, gnorm_mul]; exact hmkX
    have hzU : U < gnorm z := by
      rw [gnorm_primary, gnorm_mul]
      have hk1 : 1 ≤ gnorm s.2 := (gnorm_pos_iff s.2).2 hk0
      nlinarith only [hmU, hk1]
    have hmd : s.1.2 ∈ gDivisors z :=
      mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
    have hcof : primary (z / s.1.2) = s.2 := by
      have h1 := primary_mul_cofactor hmd
      rw [primary_eq_self hzp] at h1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1 hkp
        (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
    let u0 := s.1.1 * (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val
    have hu0_unit := hu_unit.mul (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.isUnit
    have huz : u0 * z = s.1.1 * s.1.2 * s.2 := by
      dsimp only [u0, z, primary]
      have hinv := primaryUnit_inv_mul (s.1.2 * s.2)
      calc s.1.1 * (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val *
            (primaryUnit (s.1.2 * s.2) * (s.1.2 * s.2))
          = s.1.1 * ((primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val *
              primaryUnit (s.1.2 * s.2)) * (s.1.2 * s.2) := by ring
        _ = s.1.1 * 1 * (s.1.2 * s.2) := by rw [hinv]
        _ = s.1.1 * s.1.2 * s.2 := by ring
    refine ⟨⟨(u0, z), s.1.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨(mem_gUnits_iff u0).2 hu0_unit, mem_gPrimaryBall.2 ⟨hzp, hzX⟩⟩, hzU, by rw [huz]; exact hdvd⟩,
      Finset.mem_filter.2 ⟨hmd, hmU, by rw [hcof]; exact hkV⟩⟩, ?_⟩
    rcases s with ⟨⟨u, m⟩, k⟩
    refine Prod.ext (Prod.ext ?_ rfl) hcof
    rw [hcof]
    dsimp only [u0]
    rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]

/-- Auxiliary bijection identifying Vaughan Type II main term with the real part of `gBilinearMainSum`. -/
private lemma vaughan_S3_eq_bilinearMain {X U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (d : ZInt) :
    (2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m))) =
      (gBilinearMainSum X (X / V) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if V < gnorm k then (gLambda k : ℂ) else 0) d).re := by
  unfold gBilinearMainSum
  have hcast : (2 / (gPhi d : ℂ)) = ((2 / (gPhi d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  congr 1
  have hR : (∑ m ∈ gPrimaryBall (X / V),
      ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
        (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
        (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
      ∑ s ∈ (gPrimaryBall (X / V) ×ˢ gPrimaryBall (X / U)).filter
        (fun s => U < gnorm s.1 ∧ V < gnorm s.2 ∧ gnorm s.1 * gnorm s.2 ≤ X ∧ IsCoprime (s.1 * s.2) d),
        vaughanA U s.1 * gLambda s.2 := by
    rw [Complex.re_sum]
    have hinner : ∀ m ∈ gPrimaryBall (X / V),
        (∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
          (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
          (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
        ∑ k ∈ gPrimaryBall (X / U),
          if U < gnorm m ∧ V < gnorm k ∧ gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d then
            vaughanA U m * gLambda k else 0 := by
      intro m _
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : U < gnorm m <;> by_cases h2 : V < gnorm k <;>
        by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : IsCoprime (m * k) d <;>
        simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
  rw [hR]
  have hL : ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d),
      ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m)) =
      ∑ t ∈ ((gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d)).sigma
        (fun z => (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m)))),
        vaughanA U t.2 * gLambda (primary (t.1 / t.2)) := by rw [Finset.sum_sigma]
  rw [hL]
  refine Finset.sum_bij (fun t _ => (t.2, primary (t.1 / t.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
    rcases Finset.mem_filter.1 hzf with ⟨hzb, _, hzc⟩
    rcases mem_gPrimaryBall.1 hzb with ⟨hzp, hzX⟩
    rcases Finset.mem_filter.1 hmf with ⟨hmd, hmU, hkV⟩
    have hmp := (mem_gDivisors.1 hmd).2.1
    have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
    let k := primary (t.1 / t.2)
    have hgn : gnorm t.2 * gnorm k ≤ X := by rw [← gnorm_eq_mul_cofactor hmd]; exact hzX
    have hm_le : gnorm t.2 ≤ X / V := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < V)]
      exact (Nat.mul_le_mul_left _ (le_of_lt hkV)).trans hgn
    have hk_le : gnorm k ≤ X / U := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U), mul_comm]
      exact (Nat.mul_le_mul_right _ (le_of_lt hmU)).trans hgn
    have hcop : IsCoprime (t.2 * k) d := by
      have hmk : primary (t.2 * k) = t.1 := by rw [primary_mul_cofactor hmd, primary_eq_self hzp]
      rw [← hmk] at hzc
      dsimp only [primary] at hzc
      exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).1 hzc
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨mem_gPrimaryBall.2 ⟨hmp, hm_le⟩, mem_gPrimaryBall.2 ⟨hkp, hk_le⟩⟩, hmU, hkV, hgn, hcop⟩
  · intro t1 ht1 t2 ht2 heq
    have hm_eq : t1.2 = t2.2 := congrArg Prod.fst heq
    have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := congrArg Prod.snd heq
    rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
    rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
    have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
    have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
    have hz_eq : t1.1 = t2.1 := by
      have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
      have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
      rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
      rw [← h1, ← h2, hk_eq, hm_eq]
    cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
  · intro s hs
    rcases Finset.mem_filter.1 hs with ⟨hprod, hmU, hkV, hmkX, hcop⟩
    rcases Finset.mem_product.1 hprod with ⟨hmb, hkb⟩
    rcases mem_gPrimaryBall.1 hmb with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkb with ⟨hkp, _⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    let z := primary (s.1 * s.2)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
    have hz0 := isPrimary_ne_zero hzp
    have hzX : gnorm z ≤ X := by rw [gnorm_primary, gnorm_mul]; exact hmkX
    have hzU : U < gnorm z := by
      rw [gnorm_primary, gnorm_mul]
      have hk1 : 1 ≤ gnorm s.2 := (gnorm_pos_iff s.2).2 hk0
      nlinarith only [hmU, hk1]
    have hzc : IsCoprime z d := by
      dsimp only [z, primary]
      exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 hcop
    have hmd : s.1 ∈ gDivisors z :=
      mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
    have hcof : primary (z / s.1) = s.2 := by
      have h1 := primary_mul_cofactor hmd
      rw [primary_eq_self hzp] at h1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1 hkp
        (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
    refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzU, hzc⟩,
      Finset.mem_filter.2 ⟨hmd, hmU, by rw [hcof]; exact hkV⟩⟩, ?_⟩
    cases s; exact Prod.ext rfl hcof

/-- Pointwise per-modulus Vaughan triangle inequality separating Type I and Type II errors. -/
lemma vaughan_per_d_triangle {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) (d a : ZInt) :
    |gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ)| ≤
      |(2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
        2 * (X : ℝ) / (gPhi d : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m| +
      ‖gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a -
        gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d‖ := by
  let S1 : ZInt → ℝ := fun z =>
    ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)
  let S2 : ZInt → ℝ := fun z =>
    ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m
  have hsplit_F : ∀ F : ZInt → ℝ,
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), F z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), F z) =
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), F z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), F z) := by
    intro F
    have hsub : gPrimaryBall U ⊆ gPrimaryBall X := fun z hz =>
      mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hz).1, le_trans (mem_gPrimaryBall.1 hz).2 hUX⟩
    have h1 : ∀ u : ZInt,
        ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), F z =
        (∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) +
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), F z := by
      intro u
      have hsub' : (gPrimaryBall U).filter (fun z => d ∣ a - u * z) ⊆
          (gPrimaryBall X).filter (fun z => d ∣ a - u * z) := fun z hz =>
        Finset.mem_filter.2 ⟨hsub (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
      rw [← Finset.sum_sdiff hsub', add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hzp, hzX⟩, hdvd⟩, hnot⟩
        exact ⟨⟨hzp, hzX⟩, by by_contra hle; exact hnot ⟨⟨hzp, by omega⟩, hdvd⟩, hdvd⟩
      · rintro ⟨⟨hzp, hzX⟩, hgt, hdvd⟩
        exact ⟨⟨⟨hzp, hzX⟩, hdvd⟩, fun h => by omega⟩
    have h2 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), F z =
        (∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z) +
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), F z := by
      have hsub' : (gPrimaryBall U).filter (fun z => IsCoprime z d) ⊆
          (gPrimaryBall X).filter (fun z => IsCoprime z d) := fun z hz =>
        Finset.mem_filter.2 ⟨hsub (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
      rw [← Finset.sum_sdiff hsub', add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hzp, hzX⟩, hcop⟩, hnot⟩
        exact ⟨⟨hzp, hzX⟩, by by_contra hle; exact hnot ⟨⟨hzp, by omega⟩, hcop⟩, hcop⟩
      · rintro ⟨⟨hzp, hzX⟩, hgt, hcop⟩
        exact ⟨⟨⟨hzp, hzX⟩, hcop⟩, fun h => by omega⟩
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib, h2]
    ring
  have hv_cong : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), gLambda z =
      (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), S1 z) -
      (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), S2 z) -
      (gBilinearCongSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re := by
    rw [← vaughan_S3_eq_bilinearCong hU hU d a, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases Finset.mem_filter.1 hz with ⟨hzb, hzU, _⟩
    exact gaussian_vaughan_identity hU (mem_gPrimaryBall.1 hzb).1 hzU hzU
  have hv_main : (2 / (gPhi d : ℝ)) *
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), gLambda z =
      (2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), S1 z) -
      (2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), S2 z) -
      (gBilinearMainSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re := by
    rw [← vaughan_S3_eq_bilinearMain hU hU d, ← mul_sub, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases Finset.mem_filter.1 hz with ⟨hzb, hzU, _⟩
    exact gaussian_vaughan_identity hU (mem_gPrimaryBall.1 hzb).1 hzU hzU
  have hsL := hsplit_F gLambda
  have hs1 := hsplit_F S1
  have hs2 := hsplit_F S2
  have hre_le : |(gBilinearCongSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re -
      (gBilinearMainSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re| ≤
      ‖gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a -
        gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have halg : gPsiCong X d a - 2 * (X : ℝ) / (gPhi d : ℝ) =
      ((2 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
        2 * (X : ℝ) / (gPhi d : ℝ)) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z) -
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S1 z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S1 z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S2 z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S2 z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S1 z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S1 z) -
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S2 z) -
        (2 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S2 z) -
      ((gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re -
        (gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re) := by
    unfold gPsiCong; linarith only [hv_cong, hv_main, hsL, hs1, hs2]
  have h7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
      |x1 + x2 - x3 + x4 + x5 - x6 - x7| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by
    intro x1 x2 x3 x4 x5 x6 x7
    calc |x1 + x2 - x3 + x4 + x5 - x6 - x7|
        ≤ |x1 + x2 - x3 + x4 + x5 - x6| + |x7| := abs_sub _ _
      _ ≤ |x1 + x2 - x3 + x4 + x5| + |x6| + |x7| := by linarith only [abs_sub (x1 + x2 - x3 + x4 + x5) x6]
      _ ≤ |x1 + x2 - x3 + x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le (x1 + x2 - x3 + x4) x5]
      _ ≤ |x1 + x2 - x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le (x1 + x2 - x3) x4]
      _ ≤ |x1 + x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_sub (x1 + x2) x3]
      _ ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le x1 x2]
  rw [halg]
  exact (h7 _ _ _ _ _ _ _).trans (by linarith only [hre_le])

end

end Zneg2Chen

import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step1WheelTruncation
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrStrips
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step2GrhShortL2
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3BGridComparison

/-!
# Final Assembly for `Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2`

Combines:
- Step 1 (`Step1WheelTruncation`: `sum_NS_S_sq_le`, `sum_NS_S_sub_uSq_sq_le`),
- Strip / trivial bounds (`ShiftCorrCore`: `Rtarget_eq_Rw`, `drop_prime_two_l2`;
  `ShiftCorrStrips`: `sum_NS_Rw_prime_strip_l2`, `sum_NS_Rw_wheel_strip_l2`),
- Step 2 (`Step2GrhShortL2`: `step2_grh_wheel_l2`),
- Step 3 (`Step3BGridComparison`: `step3_trapezoid_comparison_l2`),
to prove Part (i) (`L^2` bound for all intervals `I ⊆ [0, h]` and both signs) and
Part (ii) (maximal deviation count via initial-grid chaining and Markov's inequality).
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Real KcDev.SingularWheel KcDeviation

noncomputable section

/-! ### 1. Elementary Helpers -/

private lemma S_nonneg (n : ℕ) : 0 ≤ S n := by
  unfold S
  have hC2 := C2_pos
  have hprod : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
  positivity

private lemma Rtarget_nonneg (sgn : Bool) (A B : ℕ) (lo hi : ℝ) (lc rc : Bool) (n : ℕ) :
    0 ≤ Rtarget sgn A B lo hi lc rc n := by
  unfold Rtarget
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  by_cases hc : (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
  · rw [ite_eq_left hc]; exact mul_nonneg (wPrime_nonneg p) (wPrime_nonneg q)
  · rw [ite_eq_right hc]

private lemma Rtarget_eq_filter_sum (sgn : Bool) (A B : ℕ) (lo hi : ℝ) (lc rc : Bool) (n : ℕ) :
    Rtarget sgn A B lo hi lc rc n =
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p => inInterval lo hi lc rc p),
        ∑ q ∈ Finset.range (2 * n + 2),
          if (if sgn then A * p + n = B * q else A * p + B * q = n) then wPrime p * wPrime q else 0 := by
  unfold Rtarget
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hI : inInterval lo hi lc rc p
  · rw [ite_eq_left hI]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hI, and_true]
  · rw [ite_eq_right hI]
    simp only [hI, and_false, ↓reduceIte, Finset.sum_const_zero]

private lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_sub_le_two (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_add4_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma prime_strip_short_bound {B P L_s z : ℕ} {N h : ℝ}
    (hB : 0 < B) (hN : 3 ≤ N)
    (hT_log : (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ))
    (hP : P = Nat.floor h)
    (hpsi0_ge : Real.exp 4000 ≤
      min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
        (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
             (Real.log h)))
    (hz_ge40 : 40 ≤ z)
    (hLs_le : (L_s : ℝ) ≤ 10 * h * (1 / Real.log (2 +
      min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
        (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
             (Real.log h)))) / (z : ℝ) ^ 2) :
    let T := h / (B : ℝ)
    let psi0 := min (T / (Real.log (3 * N)) ^ 2)
      (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
           (Real.log h))
    let E := 1 / Real.log (2 + psi0)
    (if L_s ≤ Nat.sqrt P then
      (((L_s : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 +
      ((L_s : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2
    else
      ((L_s : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 + ((L_s : ℝ) / (B : ℝ)) ^ 2) ≤
    110 * T ^ 2 * E := by
  intro T psi0 E
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog3N_ge2 : 2 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 2 ≤ 3 * N := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) h9; rwa [Real.log_exp] at this
  have hpsi0_le_T : psi0 ≤ T / (Real.log (3 * N)) ^ 2 := min_le_left _ _
  have hpsi0_pos : 0 < psi0 := lt_of_lt_of_le (Real.exp_pos 4000) hpsi0_ge
  have hpsi0_ge2 : 2 ≤ psi0 := by linarith [Real.add_one_le_exp (4000 : ℝ)]
  have hT_pos : 0 < T := by nlinarith
  have hh_pos : 0 < h := by
    have : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hT_ge4 : 4 ≤ T := by nlinarith
  have hh_ge4 : 4 ≤ h := by
    have : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hE_pos : 0 < E := by
    dsimp only [E]
    have : 0 < Real.log (2 + psi0) := Real.log_pos (by linarith)
    positivity
  have hE_le1 : E ≤ 1 := by
    dsimp only [E]
    have hlog_ge1 : 1 ≤ Real.log (2 + psi0) := by
      have h1 : Real.exp 1 ≤ 2 + psi0 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    exact (div_le_one (by linarith)).mpr hlog_ge1
  have hinv_psi0 : 1 / psi0 ≤ 2 * E := by
    dsimp only [E]
    have hlog_le : Real.log (2 + psi0) ≤ 2 * psi0 := by
      have h1 : Real.log (2 + psi0) ≤ (2 + psi0) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    rw [div_le_iff₀ hpsi0_pos]
    calc (1 : ℝ) = Real.log (2 + psi0) / Real.log (2 + psi0) := (div_self (by
          have : 0 < Real.log (2 + psi0) := Real.log_pos (by linarith); linarith)).symm
      _ ≤ (2 * psi0) / Real.log (2 + psi0) := div_le_div_of_nonneg_right hlog_le (by
          have : 0 < Real.log (2 + psi0) := Real.log_pos (by linarith); linarith)
      _ = 2 * (1 / Real.log (2 + psi0)) * psi0 := by ring
  have hlog2_le : (Real.log (3 * N)) ^ 2 ≤ T / psi0 := by
    rw [le_div_iff₀ hpsi0_pos]
    have h1 := (le_div_iff₀ (by positivity : 0 < (Real.log (3 * N)) ^ 2)).mp hpsi0_le_T
    linarith
  split_ifs with hshort
  · -- Branch L_s ≤ Nat.sqrt P
    have hP_le_h : (P : ℝ) ≤ h := hP ▸ Nat.floor_le hh_pos.le
    have hLs_sqrt : (L_s : ℝ) ≤ Real.sqrt h := by
      have h1 : (L_s : ℝ) ≤ (Nat.sqrt P : ℝ) := by exact_mod_cast hshort
      have h2 : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le P
      exact h1.trans (h2.trans (Real.sqrt_le_sqrt hP_le_h))
    have hsqrt_h_div_B : Real.sqrt h / (B : ℝ) ≤ Real.sqrt T := by
      have hB_ge_sqrtB : Real.sqrt (B : ℝ) ≤ (B : ℝ) := by
        rw [Real.sqrt_le_left hBR.le]; nlinarith
      calc Real.sqrt h / (B : ℝ) ≤ Real.sqrt h / Real.sqrt (B : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg h) (Real.sqrt_pos.mpr hBR) hB_ge_sqrtB
        _ = Real.sqrt (h / (B : ℝ)) := (Real.sqrt_div hh_pos.le _).symm
    have hLs_div_B : (L_s : ℝ) / (B : ℝ) ≤ Real.sqrt T :=
      (div_le_div_of_nonneg_right hLs_sqrt hBR.le).trans hsqrt_h_div_B
    have hLs1_div_B : ((L_s : ℝ) + 1) / (B : ℝ) ≤ 2 * Real.sqrt T := by
      have h1 : (1 : ℝ) ≤ Real.sqrt h := Real.one_le_sqrt.mpr (by linarith)
      calc ((L_s : ℝ) + 1) / (B : ℝ) ≤ (2 * Real.sqrt h) / (B : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hBR.le
        _ = 2 * (Real.sqrt h / (B : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt T := by linarith
    have hlog1_le_sqrtT : Real.log (3 * N) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by linarith) hT_pos.le]; exact hT_log
    have ht1 : (((L_s : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 ≤ 4 * T ^ 2 * E := by
      calc (((L_s : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3
          = (((L_s : ℝ) + 1) / (B : ℝ)) * ((Real.log (3 * N)) ^ 2 * Real.log (3 * N)) := by ring
        _ ≤ (2 * Real.sqrt T) * ((T / psi0) * Real.sqrt T) :=
            mul_le_mul hLs1_div_B (mul_le_mul hlog2_le hlog1_le_sqrtT (by linarith) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * (Real.sqrt T * Real.sqrt T) * T * (1 / psi0) := by ring
        _ = 2 * T ^ 2 * (1 / psi0) := by rw [Real.mul_self_sqrt hT_pos.le]; ring
        _ ≤ 2 * T ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hinv_psi0 (by positivity)
        _ = 4 * T ^ 2 * E := by ring
    have ht2 : ((L_s : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2 ≤ 2 * T ^ 2 * E := by
      have hsq : ((L_s : ℝ) / (B : ℝ)) ^ 2 ≤ T := by
        have h1 := pow_le_pow_left₀ (by positivity) hLs_div_B 2
        rwa [Real.sq_sqrt hT_pos.le] at h1
      calc ((L_s : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2
          ≤ T * (T / psi0) := mul_le_mul hsq hlog2_le (sq_nonneg _) hT_pos.le
        _ = T ^ 2 * (1 / psi0) := by ring
        _ ≤ T ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hinv_psi0 (sq_nonneg T)
        _ = 2 * T ^ 2 * E := by ring
    have hTE_nn : 0 ≤ T ^ 2 * E := by positivity
    linarith only [ht1, ht2, hTE_nn]
  · -- Branch L_s > Nat.sqrt P
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    have hz2_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
    have hLs_B : (L_s : ℝ) / (B : ℝ) ≤ 10 * T * E := by
      have h1 : (L_s : ℝ) ≤ 10 * h * E := by
        calc (L_s : ℝ) ≤ 10 * h * E / (z : ℝ) ^ 2 := hLs_le
          _ ≤ 10 * h * E := div_le_self (by positivity) hz2_ge1
      calc (L_s : ℝ) / (B : ℝ) ≤ (10 * h * E) / (B : ℝ) := div_le_div_of_nonneg_right h1 hBR.le
        _ = 10 * T * E := by dsimp only [T]; ring
    have ht1 : ((L_s : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 ≤ 10 * T ^ 2 * E := by
      calc ((L_s : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2
          ≤ (10 * T * E) * T := mul_le_mul hLs_B hT_log (sq_nonneg _) (by positivity)
        _ = 10 * T ^ 2 * E := by ring
    have ht2 : ((L_s : ℝ) / (B : ℝ)) ^ 2 ≤ 100 * T ^ 2 * E := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (L_s : ℝ) / (B : ℝ)) hLs_B 2
      have hE2 : E ^ 2 ≤ E := by nlinarith
      calc ((L_s : ℝ) / (B : ℝ)) ^ 2 ≤ (10 * T * E) ^ 2 := hsq
        _ = 100 * T ^ 2 * E ^ 2 := by ring
        _ ≤ 100 * T ^ 2 * E := mul_le_mul_of_nonneg_left hE2 (by positivity)
    linarith only [ht1, ht2]

/-! ### 2. Part (i): `L^2` Bound Over `NSset A B N` -/

set_option maxHeartbeats 3000000 in
/-- Part (i) of `Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2`:
uniform `L^2` deviation bound for every interval `I ⊆ [0, h]` and both signs `sgn : Bool`. -/
theorem part_i_main
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (A B : ℕ), 0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B →
        ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) → (A : ℝ) * h ≤ Real.sqrt N →
          let T := h / (B : ℝ)
          let u := uAB A B
          let psi0 := min (T / (Real.log (3 * N)) ^ 2)
            (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                 (Real.log h))
          let E := 1 / Real.log (2 + psi0)
          ∀ (sgn : Bool) (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
            (∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤
              C1 * N * T ^ 2 * u * E := by
  obtain ⟨C_strip, hCstrip0, hstrip⟩ := sum_NS_Rw_prime_strip_l2
  obtain ⟨C_wstrip, hCwstrip0, hwstrip⟩ := sum_NS_Rw_wheel_strip_l2
  obtain ⟨C_step2, hCstep20, hstep2⟩ := step2_grh_wheel_l2 hGRH
  obtain ⟨C_cmp, hCcmp0, hstep3⟩ := step3_trapezoid_comparison_l2 hGRH
  let C_S : ℝ := 4 * ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27)
  let C_step1 : ℝ := (2 : ℝ) ^ 46 * Real.exp 27
  let C_reg1 : ℝ := 4001 * (8 + 8 * C_strip + 2 * C_S)
  let C_reg2 : ℝ := 16 + 440 * C_strip + 2 * C_S
  let C_reg3 : ℝ := 16 * (2 + 440 * C_strip + 48 * C_wstrip + C_cmp + 4 * C_step2 + 40000 * C_step1)
  let C1 : ℝ := max C_reg1 (max C_reg2 C_reg3)
  refine ⟨C1, lt_of_lt_of_le (by positivity : 0 < C_reg1) (le_max_left _ _), ?_⟩
  intro A B hA hB hAodd hBodd hcopAB N h hN hT_log hAh
  intro T u psi0 E sgn lo hi lc rc hlo hlohi hhi
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hN0 : 0 < N := by linarith
  have hu_pos : 0 < u := uAB_pos hA hB
  have hu_ge1 : 1 ≤ u := one_le_uAB hA hB
  have hlog3N_ge2 : 2 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 2 ≤ 3 * N := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) h9; rwa [Real.log_exp] at this
  have hT_ge4 : 4 ≤ T := by
    have : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [sq_nonneg (Real.log (3 * N) - 2)]
    exact this.trans hT_log
  have hT_pos : 0 < T := by linarith
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hh_ge_T : T ≤ h := by
    have : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hh_ge4 : 4 ≤ h := by linarith
  have hAB_le_sqrtN : ((A * B : ℕ) : ℝ) ≤ Real.sqrt N := by
    have hB_le_h : (B : ℝ) ≤ h := (one_le_div hBR).mp (by linarith : 1 ≤ T)
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hB_le_h hAR.le).trans hAh
  set P : ℕ := Nat.floor h
  have hP_le_h : (P : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hP_ge4 : 4 ≤ P := Nat.le_floor hh_ge4
  have hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N :=
    (mul_le_mul_of_nonneg_left hP_le_h hAR.le).trans hAh
  -- Common identification Rtarget = Rw (ind_I * wPrime) on NSset A B N
  let indI : ℕ → ℝ := fun p => if inInterval lo hi lc rc p then 1 else 0
  have hRtarget_eq (n : ℕ) (hn : n ∈ NSset A B N) :
      Rtarget sgn A B lo hi lc rc n = Rw sgn A B P (fun p => indI p * wPrime p) n := by
    rw [Rtarget_eq_Rw hA hB hN hlo hlohi hhi hAh hn]
    congr 1; ext p; dsimp only [indI]; split_ifs <;> ring
  have hprime2_diff :
      ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 ≤
      2 * N * T ^ 2 * u := by
    have hd := drop_prime_two_l2 (sgn := sgn) hA hB hN hAP (f := fun p => indI p * (wPrime p - wOdd p))
      (fun p hp => by unfold wOdd; rw [ite_eq_right hp, sub_self, mul_zero])
      (by
        unfold indI wOdd wPrime
        rw [ite_eq_left rfl, ite_eq_left Nat.prime_two, sub_zero]
        by_cases hI : inInterval lo hi lc rc 2
        · rw [ite_eq_left hI, one_mul, abs_of_nonneg (Real.log_nonneg (by norm_num))]
          push_cast; exact le_rfl
        · rw [ite_eq_right hI, zero_mul, abs_zero]
          exact Real.log_nonneg (by norm_num))
    have hlog2_le : (Real.log (3 * N)) ^ 2 ≤ T ^ 2 * u := by
      have hT1 : T ≤ T ^ 2 := by nlinarith
      have hTu : T ^ 2 ≤ T ^ 2 * u := by nlinarith
      exact hT_log.trans (hT1.trans hTu)
    calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2
        ≤ 2 * N * (Real.log (3 * N)) ^ 2 := hd
      _ ≤ 2 * N * (T ^ 2 * u) := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      _ = 2 * N * T ^ 2 * u := by ring
  have hS_sq_bd : ∑ n ∈ NSset A B N, (S (A * B * n)) ^ 2 ≤ C_S * N * u :=
    sum_NS_S_sq_le hA hB hAodd hBodd hN hAB_le_sqrtN
  -- Split into Regime 1 (psi0 ≤ exp 4000) vs large psi0
  by_cases hpsi0_small : psi0 ≤ Real.exp 4000
  · -- REGIME 1: psi0 ≤ exp 4000
    have hpsi0_nn : 0 ≤ psi0 := by
      dsimp only [psi0]
      refine le_min (by positivity) (le_min ?_ (Real.log_nonneg (by linarith)))
      have hlog3h : 1 ≤ Real.log (3 * h) := by
        have h1 : Real.exp 1 ≤ 3 * h := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
      have hll : 0 ≤ Real.log (Real.log (3 * h)) := Real.log_nonneg hlog3h
      positivity
    have hE_ge : 1 / 4001 ≤ E := by
      dsimp only [E]
      have hlog_pos : 0 < Real.log (2 + psi0) := Real.log_pos (by linarith)
      have hlog_le : Real.log (2 + psi0) ≤ 4001 := by
        have h1 : 2 + psi0 ≤ Real.exp 4001 := by
          have h2 : (2 : ℝ) ≤ Real.exp 4000 := by linarith [Real.add_one_le_exp (4000 : ℝ)]
          have he : (2 : ℝ) * Real.exp 4000 ≤ Real.exp 4001 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [show (4001 : ℝ) = 4000 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_pos 4000]
          linarith
        have := Real.log_le_log (by linarith) h1; rwa [Real.log_exp] at this
      exact one_div_le_one_div_of_le hlog_pos hlog_le
    have h1_le_4001E : 1 ≤ 4001 * E := by linarith
    -- Bound Rw (indI * wOdd) on full interval Ioc 0 P
    have hodd_full : ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2 ≤
        2 * C_strip * N * T ^ 2 * u := by
      let gfull : ℕ → ℝ := fun p => if p ∈ Finset.Ioc 0 P then indI p else 0
      have hEq_rw (n : ℕ) : Rw sgn A B P (fun p => indI p * wOdd p) n =
          Rw sgn A B P (fun p => gfull p * wOdd p) n := by
        unfold Rw; refine Finset.sum_congr rfl fun p hp => ?_
        have hp_le : p ≤ P := (Finset.mem_Icc.mp hp).2
        by_cases hp0 : p = 0
        · subst hp0; simp [wOdd_even_eq_zero Even.zero]
        · have hmem : p ∈ Finset.Ioc 0 P := Finset.mem_Ioc.mpr ⟨by omega, hp_le⟩
          dsimp only [gfull]; rw [ite_eq_left hmem]
      simp_rw [hEq_rw]
      have hst := hstrip sgn A B P 0 P N h gfull hA hB hAodd hBodd hcopAB hN hT_log hAh rfl (by omega)
        (fun p => by dsimp only [gfull, indI]; split_ifs <;> norm_num)
        (fun p hp => by dsimp only [gfull]; rw [zero_add] at hp; rw [ite_eq_right hp])
      have hP_gt_sqrt : ¬ (P ≤ Nat.sqrt P) := by
        intro hle
        have h1 : P * P ≤ P := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le P)
        nlinarith
      rw [ite_eq_right hP_gt_sqrt] at hst
      have hPB_le_T : (P : ℝ) / (B : ℝ) ≤ T := div_le_div_of_nonneg_right hP_le_h hBR.le
      have hbr : ((P : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 + ((P : ℝ) / (B : ℝ)) ^ 2 ≤ 2 * T ^ 2 := by
        have h1 : ((P : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 ≤ T * T :=
          mul_le_mul hPB_le_T hT_log (sq_nonneg _) hT_pos.le
        have h2 : ((P : ℝ) / (B : ℝ)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hPB_le_T 2
        nlinarith
      calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gfull p * wOdd p) n) ^ 2
          ≤ C_strip * N * u * (((P : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 + ((P : ℝ) / (B : ℝ)) ^ 2) := hst
        _ ≤ C_strip * N * u * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = 2 * C_strip * N * T ^ 2 * u := by ring
    have hRtarget_sq : ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2 ≤
        (4 + 4 * C_strip) * N * T ^ 2 * u := by
      have hpt (n : ℕ) (hn : n ∈ NSset A B N) :
          (Rtarget sgn A B lo hi lc rc n) ^ 2 ≤
          2 * (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
          2 * (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2 := by
        rw [hRtarget_eq n hn]
        have hsplit : Rw sgn A B P (fun p => indI p * wPrime p) n =
            Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n +
            Rw sgn A B P (fun p => indI p * wOdd p) n := by
          rw [← Rw_add]; congr 1; ext p; ring
        rw [hsplit]; exact sq_add_le_two _ _
      calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2
          ≤ ∑ n ∈ NSset A B N, (2 * (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
              2 * (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2) := Finset.sum_le_sum hpt
        _ = 2 * (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2) +
            2 * (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (2 * N * T ^ 2 * u) + 2 * (2 * C_strip * N * T ^ 2 * u) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hprime2_diff (by norm_num))
              (mul_le_mul_of_nonneg_left hodd_full (by norm_num))
        _ = (4 + 4 * C_strip) * N * T ^ 2 * u := by ring
    have hmain_sq : ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2 ≤ C_S * N * T ^ 2 * u := by
      have hlen : ((hi - lo) / (B : ℝ)) ^ 2 ≤ T ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hBR.le) 2
      calc ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
          = ((hi - lo) / (B : ℝ)) ^ 2 * ∑ n ∈ NSset A B N, (S (A * B * n)) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => mul_pow _ _ 2
        _ ≤ T ^ 2 * (C_S * N * u) := mul_le_mul hlen hS_sq_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg T)
        _ = C_S * N * T ^ 2 * u := by ring
    have hcomb : ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2 ≤
        (8 + 8 * C_strip + 2 * C_S) * N * T ^ 2 * u := by
      calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
          ≤ ∑ n ∈ NSset A B N, (2 * (Rtarget sgn A B lo hi lc rc n) ^ 2 +
              2 * ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) := Finset.sum_le_sum fun n _ => sq_sub_le_two _ _
        _ = 2 * (∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2) +
            2 * (∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * ((4 + 4 * C_strip) * N * T ^ 2 * u) + 2 * (C_S * N * T ^ 2 * u) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hRtarget_sq (by norm_num))
              (mul_le_mul_of_nonneg_left hmain_sq (by norm_num))
        _ = (8 + 8 * C_strip + 2 * C_S) * N * T ^ 2 * u := by ring
    have hC1_ge : C_reg1 ≤ C1 := le_max_left _ _
    calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
        ≤ (8 + 8 * C_strip + 2 * C_S) * N * T ^ 2 * u * 1 := by linarith
      _ ≤ (8 + 8 * C_strip + 2 * C_S) * N * T ^ 2 * u * (4001 * E) :=
          mul_le_mul_of_nonneg_left h1_le_4001E (by positivity)
      _ = C_reg1 * (N * T ^ 2 * u * E) := by dsimp only [C_reg1]; ring
      _ ≤ C1 * (N * T ^ 2 * u * E) := mul_le_mul_of_nonneg_right hC1_ge (by
          have : 0 ≤ E := by
            dsimp only [E]; exact div_nonneg zero_le_one (Real.log_nonneg (by linarith))
          positivity)
      _ = C1 * N * T ^ 2 * u * E := by ring
  · -- LARGE psi0 REGIME: exp 4000 < psi0
    push Not at hpsi0_small
    have hpsi0_ge : Real.exp 4000 ≤ psi0 := hpsi0_small.le
    have hpsi0_pos : 0 < psi0 := lt_of_lt_of_le (Real.exp_pos 4000) hpsi0_ge
    have hpsi0_ge1000 : 1000 ≤ psi0 := by linarith [Real.add_one_le_exp (4000 : ℝ)]
    have hpsi0_le_T : psi0 ≤ T / (Real.log (3 * N)) ^ 2 := min_le_left _ _
    have hpsi0_le_sqrtT : psi0 ≤ Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpsi0_le_logh : psi0 ≤ Real.log h := (min_le_right _ _).trans (min_le_right _ _)
    set Lam := Real.log (2 + psi0)
    have hLam_ge4000 : 4000 ≤ Lam := by
      have h1 : Real.exp 4000 ≤ 2 + psi0 := by linarith
      have := Real.log_le_log (Real.exp_pos 4000) h1; rwa [Real.log_exp] at this
    have hLam_pos : 0 < Lam := by linarith
    have hE_eq : E = 1 / Lam := rfl
    have hE_pos : 0 < E := by dsimp only [E]; positivity
    have hE_le1 : E ≤ 1 := by
      rw [hE_eq]; exact (div_le_one hLam_pos).mpr (by linarith)
    set z : ℕ := Nat.floor ((1 / 100 : ℝ) * Lam)
    have hz_ge40 : 40 ≤ z := Nat.le_floor (by linarith)
    have hz8 : 8 ≤ z := by omega
    have hz2 : 2 ≤ z := by omega
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hz_le_Lam100 : (z : ℝ) ≤ Lam / 100 := (Nat.floor_le (by linarith)).trans (by linarith)
    have hz_ge_Lam200 : Lam / 200 ≤ (z : ℝ) := by
      have hgt : (1 / 100 : ℝ) * Lam - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hinv_z : 1 / (z : ℝ) ≤ 200 * E := by
      rw [hE_eq, div_le_iff₀ hz_pos]
      have : 200 * (1 / Lam) * (z : ℝ) = (z : ℝ) / (Lam / 200) := by ring
      rw [this]; exact (one_le_div (by positivity)).mpr hz_ge_Lam200
    have hlog3h_ge3 : 3 ≤ Real.log (3 * h) := by
      have hT_ge_4psi0 : 4 * psi0 ≤ T := by
        have h1 := (le_div_iff₀ (by positivity : 0 < (Real.log (3 * N)) ^ 2)).mp hpsi0_le_T
        have h2 : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [sq_nonneg (Real.log (3 * N) - 2)]
        nlinarith
      have h1 : Real.exp 3 ≤ 3 * h := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
        have : Real.exp 3 ≤ 27 := by nlinarith [Real.exp_pos 1]
        linarith
      have := Real.log_le_log (Real.exp_pos 3) h1; rwa [Real.log_exp] at this
    have hpsi0_T : psi0 * (Real.log (3 * h)) ^ 3 ≤ Real.sqrt T := by
      have hll : 0 ≤ Real.log (Real.log (3 * h)) := Real.log_nonneg (by linarith)
      have h1 : (1 : ℝ) ≤ (1 + Real.log (Real.log (3 * h))) ^ 3 := one_le_pow₀ (by linarith only [hll])
      have hden : 0 < (Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3 := by positivity
      have h2 := (le_div_iff₀ hden).mp hpsi0_le_sqrtT
      nlinarith only [h2, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ psi0 * (Real.log (3 * h)) ^ 3)]
    have hLam_le_log3h : Lam ≤ Real.log (3 * h) := by
      have hlogh_le_h : Real.log h ≤ h := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      exact Real.log_le_log (by linarith) (by linarith)
    have hhEz2_ge : 40000 ≤ h * E / (z : ℝ) ^ 2 := by
      have h1 : 10000 / (Real.log (3 * h)) ^ 3 ≤ E / (z : ℝ) ^ 2 := by
        rw [hE_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hz2_le : (z : ℝ) ^ 2 ≤ Lam ^ 2 / 10000 := by
          have := pow_le_pow_left₀ hz_pos.le hz_le_Lam100 2
          linarith [show (Lam / 100) ^ 2 = Lam ^ 2 / 10000 by ring]
        have hLam3 : Lam ^ 3 ≤ (Real.log (3 * h)) ^ 3 := pow_le_pow_left₀ hLam_pos.le hLam_le_log3h 3
        calc 10000 * (Lam * (z : ℝ) ^ 2) ≤ 10000 * (Lam * (Lam ^ 2 / 10000)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2_le hLam_pos.le) (by norm_num)
          _ = Lam ^ 3 := by ring
          _ ≤ (Real.log (3 * h)) ^ 3 := hLam3
          _ = 1 * (Real.log (3 * h)) ^ 3 := by ring
      have hT_div_log3 : 4 ≤ T / (Real.log (3 * h)) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have hsqrtT_le_T : Real.sqrt T ≤ T := by
          have : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
          nlinarith [Real.mul_self_sqrt hT_pos.le]
        nlinarith [hpsi0_T, pow_pos (by linarith : 0 < Real.log (3 * h)) 3]
      calc (40000 : ℝ) = 10000 * 4 := by norm_num
        _ ≤ 10000 * (T / (Real.log (3 * h)) ^ 3) := by linarith
        _ = T * (10000 / (Real.log (3 * h)) ^ 3) := by ring
        _ ≤ h * (E / (z : ℝ) ^ 2) := mul_le_mul hh_ge_T h1 (by positivity) (by linarith)
        _ = h * E / (z : ℝ) ^ 2 := by ring
    have hprime2_E :
        ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 ≤
        4 * N * T ^ 2 * u * E := by
      have hd := drop_prime_two_l2 (sgn := sgn) hA hB hN hAP (f := fun p => indI p * (wPrime p - wOdd p))
        (fun p hp => by unfold wOdd; rw [ite_eq_right hp, sub_self, mul_zero])
        (by
          unfold indI wOdd wPrime
          rw [ite_eq_left rfl, ite_eq_left Nat.prime_two, sub_zero]
          by_cases hI : inInterval lo hi lc rc 2
          · rw [ite_eq_left hI, one_mul, abs_of_nonneg (Real.log_nonneg (by norm_num))]
            push_cast; exact le_rfl
          · rw [ite_eq_right hI, zero_mul, abs_zero]
            exact Real.log_nonneg (by norm_num))
      have hinv_psi0 : 1 / psi0 ≤ 2 * E := by
        rw [hE_eq, div_le_iff₀ hpsi0_pos]
        have hlog_le : Lam ≤ 2 * psi0 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        calc (1 : ℝ) = Lam / Lam := (div_self hLam_pos.ne').symm
          _ ≤ (2 * psi0) / Lam := div_le_div_of_nonneg_right hlog_le hLam_pos.le
          _ = 2 * (1 / Lam) * psi0 := by ring
      have hlog2_le : (Real.log (3 * N)) ^ 2 ≤ 2 * T ^ 2 * u * E := by
        have h1 : (Real.log (3 * N)) ^ 2 ≤ T / psi0 := by
          rw [le_div_iff₀ hpsi0_pos]
          linarith [(le_div_iff₀ (by positivity : 0 < (Real.log (3 * N)) ^ 2)).mp hpsi0_le_T]
        have hT1 : T ≤ T ^ 2 * u := by nlinarith
        calc (Real.log (3 * N)) ^ 2 ≤ T * (1 / psi0) := by linarith [show T / psi0 = T * (1 / psi0) by ring]
          _ ≤ (T ^ 2 * u) * (2 * E) := mul_le_mul hT1 hinv_psi0 (by positivity) (by positivity)
          _ = 2 * T ^ 2 * u * E := by ring
      calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2
          ≤ 2 * N * (Real.log (3 * N)) ^ 2 := hd
        _ ≤ 2 * N * (2 * T ^ 2 * u * E) := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ = 4 * N * T ^ 2 * u * E := by ring
    set a1 : ℕ := Nat.floor lo
    set b1 : ℕ := Nat.floor hi
    have ha1_le_b1 : a1 ≤ b1 := Nat.floor_mono hlohi
    have hb1_le_P : b1 ≤ P := Nat.floor_mono hhi
    -- Split into Regime 2 (short interval) vs Regime 3 (main trapezoid comparison)
    by_cases hshort_int : hi - lo ≤ 8 * h * E / (z : ℝ) ^ 2
    · -- REGIME 2: Short interval hi - lo ≤ 8 * h * E / z^2
      set a_s : ℕ := a1 - 1
      set L_s : ℕ := b1 - a_s
      have has_Ls_eq : a_s + L_s = b1 := by dsimp only [a_s, L_s]; omega
      have has_Ls_le_P : a_s + L_s ≤ P := has_Ls_eq.le.trans hb1_le_P
      have hLs_le : (L_s : ℝ) ≤ 10 * h * E / (z : ℝ) ^ 2 := by
        have h1 : L_s ≤ (b1 - a1) + 1 := by dsimp only [a_s, L_s]; omega
        have h2 : (L_s : ℝ) ≤ (b1 : ℝ) - (a1 : ℝ) + 1 := by
          have : (L_s : ℝ) ≤ ((b1 - a1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          rwa [Nat.cast_sub ha1_le_b1] at this
        have hb1_le : (b1 : ℝ) ≤ hi := Nat.floor_le (by linarith only [hlo, hlohi])
        have ha1_gt : lo - 1 < (a1 : ℝ) := Nat.sub_one_lt_floor lo
        have h8 : 8 * h * E / (z : ℝ) ^ 2 = 8 * (h * E / (z : ℝ) ^ 2) := by ring
        have h10 : 10 * h * E / (z : ℝ) ^ 2 = 10 * (h * E / (z : ℝ) ^ 2) := by ring
        linarith only [h2, hb1_le, ha1_gt, hshort_int, hhEz2_ge, h8, h10]
      have hodd_short : ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2 ≤
          110 * C_strip * N * T ^ 2 * u * E := by
        let gs : ℕ → ℝ := fun p => if p ∈ Finset.Ioc a_s (a_s + L_s) then indI p else 0
        have hEq_rw (n : ℕ) : Rw sgn A B P (fun p => indI p * wOdd p) n =
            Rw sgn A B P (fun p => gs p * wOdd p) n := by
          unfold Rw; refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp0 : p = 0
          · subst hp0; simp [wOdd_even_eq_zero Even.zero]
          · by_cases hI : inInterval lo hi lc rc p
            · have hp_ge_a1 : a1 ≤ p := by
                have hlo_p : lo ≤ (p : ℝ) := by unfold inInterval at hI; cases lc <;> simp at hI <;> linarith
                exact Nat.floor_le_of_le hlo_p
              have hp_le_b1 : p ≤ b1 := by
                have hp_hi : (p : ℝ) ≤ hi := by unfold inInterval at hI; cases rc <;> simp at hI <;> linarith
                exact Nat.le_floor hp_hi
              have hmem : p ∈ Finset.Ioc a_s (a_s + L_s) := by
                rw [has_Ls_eq]; exact Finset.mem_Ioc.mpr ⟨by dsimp only [a_s]; omega, hp_le_b1⟩
              dsimp only [gs]; rw [ite_eq_left hmem]
            · dsimp only [gs, indI]; rw [ite_eq_right hI]; split_ifs <;> simp
        simp_rw [hEq_rw]
        have hst := hstrip sgn A B P a_s L_s N h gs hA hB hAodd hBodd hcopAB hN hT_log hAh rfl has_Ls_le_P
          (fun p => by dsimp only [gs, indI]; split_ifs <;> norm_num)
          (fun p hp => by dsimp only [gs]; rw [ite_eq_right hp])
        have hbr := prime_strip_short_bound hB hN hT_log rfl hpsi0_ge hz_ge40 hLs_le
        calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gs p * wOdd p) n) ^ 2
            ≤ C_strip * N * u * _ := hst
          _ ≤ C_strip * N * u * (110 * T ^ 2 * E) := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = 110 * C_strip * N * T ^ 2 * u * E := by ring
      have hRtarget_sq : ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2 ≤
          (8 + 220 * C_strip) * N * T ^ 2 * u * E := by
        have hpt (n : ℕ) (hn : n ∈ NSset A B N) :
            (Rtarget sgn A B lo hi lc rc n) ^ 2 ≤
            2 * (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
            2 * (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2 := by
          rw [hRtarget_eq n hn]
          have hsplit : Rw sgn A B P (fun p => indI p * wPrime p) n =
              Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n +
              Rw sgn A B P (fun p => indI p * wOdd p) n := by
            rw [← Rw_add]; congr 1; ext p; ring
          rw [hsplit]; exact sq_add_le_two _ _
        calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2
            ≤ ∑ n ∈ NSset A B N, (2 * (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
                2 * (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2) := Finset.sum_le_sum hpt
          _ = 2 * (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2) +
              2 * (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * wOdd p) n) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 * N * T ^ 2 * u * E) + 2 * (110 * C_strip * N * T ^ 2 * u * E) :=
              (add_le_add) (mul_le_mul_of_nonneg_left hprime2_E (by norm_num))
                (mul_le_mul_of_nonneg_left hodd_short (by norm_num))
          _ = (8 + 220 * C_strip) * N * T ^ 2 * u * E := by ring
      have hmain_sq : ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2 ≤
          C_S * N * T ^ 2 * u * E := by
        have hlen1 : (hi - lo) / (B : ℝ) ≤ T * E := by
          have hz8_sq : (8 : ℝ) ≤ (z : ℝ) ^ 2 := by
            have : (40 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge40
            nlinarith
          have h1 : hi - lo ≤ h * E := by
            have h2 : 8 / (z : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hz8_sq
            calc hi - lo ≤ 8 * h * E / (z : ℝ) ^ 2 := hshort_int
              _ = (h * E) * (8 / (z : ℝ) ^ 2) := by ring
              _ ≤ (h * E) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = h * E := by ring
          calc (hi - lo) / (B : ℝ) ≤ (h * E) / (B : ℝ) := div_le_div_of_nonneg_right h1 hBR.le
            _ = T * E := by dsimp only [T]; ring
        have hlen_sq : ((hi - lo) / (B : ℝ)) ^ 2 ≤ T ^ 2 * E := by
          have h1 := pow_le_pow_left₀ (by positivity) hlen1 2
          have hE2 : E ^ 2 ≤ E := by nlinarith
          calc ((hi - lo) / (B : ℝ)) ^ 2 ≤ (T * E) ^ 2 := h1
            _ = T ^ 2 * E ^ 2 := by ring
            _ ≤ T ^ 2 * E := mul_le_mul_of_nonneg_left hE2 (sq_nonneg T)
        calc ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
            = ((hi - lo) / (B : ℝ)) ^ 2 * ∑ n ∈ NSset A B N, (S (A * B * n)) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => mul_pow _ _ 2
          _ ≤ (T ^ 2 * E) * (C_S * N * u) := mul_le_mul hlen_sq hS_sq_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = C_S * N * T ^ 2 * u * E := by ring
      have hC1_ge : C_reg2 ≤ C1 := (le_max_left _ _).trans (le_max_right _ _)
      calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
          ≤ ∑ n ∈ NSset A B N, (2 * (Rtarget sgn A B lo hi lc rc n) ^ 2 +
              2 * ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) := Finset.sum_le_sum fun n _ => sq_sub_le_two _ _
        _ = 2 * (∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n) ^ 2) +
            2 * (∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * ((8 + 220 * C_strip) * N * T ^ 2 * u * E) + 2 * (C_S * N * T ^ 2 * u * E) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hRtarget_sq (by norm_num))
              (mul_le_mul_of_nonneg_left hmain_sq (by norm_num))
        _ = C_reg2 * (N * T ^ 2 * u * E) := by dsimp only [C_reg2]; ring
        _ ≤ C1 * (N * T ^ 2 * u * E) := mul_le_mul_of_nonneg_right hC1_ge (by positivity)
        _ = C1 * N * T ^ 2 * u * E := by ring
    · -- REGIME 3: Main trapezoid decomposition (8 * h * E / z^2 < hi - lo)
      push Not at hshort_int
      set L : ℕ := Nat.floor (h * E / (z : ℝ) ^ 2)
      have hL_ge40000 : 40000 ≤ L := Nat.le_floor hhEz2_ge
      have hL2 : 2 ≤ L := by omega
      have hL_le : (L : ℝ) ≤ h * E / (z : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have hL_lo : h * E / (2 * (z : ℝ) ^ 2) ≤ (L : ℝ) := by
        have hgt : h * E / (z : ℝ) ^ 2 - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
        linarith only [hgt, hhEz2_ge, show h * E / (2 * (z : ℝ) ^ 2) = (h * E / (z : ℝ) ^ 2) / 2 by ring]
      have hL_le_h : (L : ℝ) ≤ h := by
        have h1 : E / (z : ℝ) ^ 2 ≤ 1 := by
          have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
            have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
            nlinarith only [hz_ge1]
          exact (div_le_one (by positivity)).mpr (hE_le1.trans hz1)
        calc (L : ℝ) ≤ h * (E / (z : ℝ) ^ 2) := by
              linarith only [hL_le, show h * E / (z : ℝ) ^ 2 = h * (E / (z : ℝ) ^ 2) by ring]
          _ ≤ h * 1 := mul_le_mul_of_nonneg_left h1 (by linarith only [hh_ge4])
          _ = h := by ring
      have h2L : a1 + 2 * L ≤ b1 := by
        have hgt : (a1 : ℝ) + 2 * (L : ℝ) < (b1 : ℝ) := by
          have ha1_le : (a1 : ℝ) ≤ lo := Nat.floor_le hlo
          have hb1_gt : hi - 1 < (b1 : ℝ) := Nat.sub_one_lt_floor hi
          have h8 : 8 * h * E / (z : ℝ) ^ 2 = 8 * (h * E / (z : ℝ) ^ 2) := by ring
          linarith only [ha1_le, hb1_gt, hL_le, hshort_int, hhEz2_ge, h8]
        have hnat : ((a1 + 2 * L : ℕ) : ℝ) < (b1 : ℝ) := by push_cast; linarith only [hgt]
        exact (Nat.cast_lt.mp hnat).le
      -- Define left and right ramp windows and split indI - trapWeight into nonneg pieces
      set aL : ℕ := a1 - 1
      set LL : ℕ := (a1 + L) - aL
      have haL_LL : aL + LL = a1 + L := by dsimp only [aL, LL]; omega
      have haL_LL_le_P : aL + LL ≤ P := by omega
      have hLL_le : (LL : ℝ) ≤ 10 * h * E / (z : ℝ) ^ 2 := by
        have h1 : LL ≤ L + 1 := by dsimp only [aL, LL]; omega
        have h2 : (LL : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast h1
        have h10 : 10 * h * E / (z : ℝ) ^ 2 = 10 * (h * E / (z : ℝ) ^ 2) := by ring
        linarith only [h2, hL_le, hhEz2_ge, h10]
      set aR : ℕ := b1 - L
      have haR_L : aR + L = b1 := by dsimp only [aR]; omega
      have haR_L_le_P : aR + L ≤ P := by omega
      let dW : ℕ → ℝ := fun p => indI p - trapWeight a1 b1 L p
      let gLp : ℕ → ℝ := fun p => if p ∈ Finset.Ioc aL (aL + LL) then max (dW p) 0 else 0
      let gLn : ℕ → ℝ := fun p => if p ∈ Finset.Ioc aL (aL + LL) then max (-dW p) 0 else 0
      let gRp : ℕ → ℝ := fun p => if p ∈ Finset.Ioc aR (aR + L) then max (dW p) 0 else 0
      let gRn : ℕ → ℝ := fun p => if p ∈ Finset.Ioc aR (aR + L) then max (-dW p) 0 else 0
      have hdW_bd (p : ℕ) : -1 ≤ dW p ∧ dW p ≤ 1 := by
        dsimp only [dW, indI]
        have h0 := trapWeight_nonneg a1 b1 L p
        have h1 := trapWeight_le_one a1 b1 L p
        split_ifs <;> constructor <;> linarith
      have hg01 (g : ℕ → ℝ) (hdef : ∀ p, (g p = 0) ∨ (g p = max (dW p) 0) ∨ (g p = max (-dW p) 0)) :
          ∀ p, 0 ≤ g p ∧ g p ≤ 1 := fun p => by
        rcases hdef p with h | h | h <;> rw [h]
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_max_right _ _, max_le (hdW_bd p).2 zero_le_one⟩
        · exact ⟨le_max_right _ _, max_le (by linarith [(hdW_bd p).1]) zero_le_one⟩
      have hdW_decomp (p : ℕ) (hp : 1 ≤ p) : dW p = (gLp p - gLn p) + (gRp p - gRn p) := by
        have hmax_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
          rcases le_total 0 x with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        by_cases hlt_a1 : p < a1
        · have hnotI : ¬ inInterval lo hi lc rc p := by
            unfold inInterval; intro ⟨h1, _⟩
            have ha1_le : (a1 : ℝ) ≤ lo := Nat.floor_le hlo
            have hp_lt : (p : ℝ) < (a1 : ℝ) := by exact_mod_cast hlt_a1
            cases lc <;> simp at h1 <;> linarith only [ha1_le, hp_lt, h1]
          have hd0 : dW p = 0 := by
            dsimp only [dW, indI]
            rw [ite_eq_right hnotI, trapWeight_eq_zero_of_le (by omega), sub_zero]
          have hnotL : p ∉ Finset.Ioc aL (aL + LL) := by
            rw [Finset.mem_Ioc]; dsimp only [aL]; omega
          have hnotR : p ∉ Finset.Ioc aR (aR + L) := by
            rw [Finset.mem_Ioc]; dsimp only [aR]; omega
          dsimp only [gLp, gLn, gRp, gRn]
          rw [hd0, ite_eq_right hnotL, ite_eq_right hnotL, ite_eq_right hnotR, ite_eq_right hnotR]; ring
        · push Not at hlt_a1
          by_cases hle_L : p ≤ a1 + L
          · have hmemL : p ∈ Finset.Ioc aL (aL + LL) := by
              rw [haL_LL, Finset.mem_Ioc]; dsimp only [aL]; omega
            have hnotR : p ∉ Finset.Ioc aR (aR + L) := by
              rw [haR_L, Finset.mem_Ioc]; dsimp only [aR]; omega
            dsimp only [gLp, gLn, gRp, gRn]
            rw [ite_eq_left hmemL, ite_eq_left hmemL, ite_eq_right hnotR, ite_eq_right hnotR,
              hmax_sub, sub_self, add_zero]
          · push Not at hle_L
            by_cases hle_R : p ≤ b1 - L
            · have hI : inInterval lo hi lc rc p := by
                unfold inInterval
                have hlo_lt : lo < (a1 : ℝ) + 1 := Nat.lt_floor_add_one lo
                have hb1_le : (b1 : ℝ) ≤ hi := Nat.floor_le (by linarith)
                have hp_ge : (a1 : ℝ) + 1 < (p : ℝ) := by exact_mod_cast (by omega : a1 + 1 < p)
                have hp_lt : (p : ℝ) < (b1 : ℝ) := by exact_mod_cast (by omega : p < b1)
                constructor
                · cases lc <;> simp <;> linarith only [hlo_lt, hp_ge]
                · cases rc <;> simp <;> linarith only [hb1_le, hp_lt]
              have hd0 : dW p = 0 := by
                dsimp only [dW, indI]
                rw [ite_eq_left hI, trapWeight_eq_one_of_mem (by omega) (by omega) (by omega), sub_self]
              have hnotL : p ∉ Finset.Ioc aL (aL + LL) := by rw [haL_LL, Finset.mem_Ioc]; omega
              have hnotR : p ∉ Finset.Ioc aR (aR + L) := by rw [haR_L, Finset.mem_Ioc]; dsimp only [aR]; omega
              dsimp only [gLp, gLn, gRp, gRn]
              rw [hd0, ite_eq_right hnotL, ite_eq_right hnotL, ite_eq_right hnotR, ite_eq_right hnotR]; ring
            · push Not at hle_R
              by_cases hle_b1 : p ≤ b1
              · have hnotL : p ∉ Finset.Ioc aL (aL + LL) := by rw [haL_LL, Finset.mem_Ioc]; omega
                have hmemR : p ∈ Finset.Ioc aR (aR + L) := by rw [haR_L, Finset.mem_Ioc]; dsimp only [aR]; omega
                dsimp only [gLp, gLn, gRp, gRn]
                rw [ite_eq_right hnotL, ite_eq_right hnotL, ite_eq_left hmemR, ite_eq_left hmemR,
                  hmax_sub, sub_self, zero_add]
              · push Not at hle_b1
                have hnotI : ¬ inInterval lo hi lc rc p := by
                  unfold inInterval; intro ⟨_, h2⟩
                  have hhi_lt : hi < (b1 : ℝ) + 1 := Nat.lt_floor_add_one hi
                  have hp_ge : (b1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : b1 + 1 ≤ p)
                  cases rc <;> simp at h2 <;> linarith only [hhi_lt, hp_ge, h2]
                have hd0 : dW p = 0 := by
                  dsimp only [dW, indI]
                  rw [ite_eq_right hnotI, trapWeight_eq_zero_of_gt hle_b1, sub_zero]
                have hnotL : p ∉ Finset.Ioc aL (aL + LL) := by rw [haL_LL, Finset.mem_Ioc]; omega
                have hnotR : p ∉ Finset.Ioc aR (aR + L) := by rw [haR_L, Finset.mem_Ioc]; omega
                dsimp only [gLp, gLn, gRp, gRn]
                rw [hd0, ite_eq_right hnotL, ite_eq_right hnotL, ite_eq_right hnotR, ite_eq_right hnotR]; ring
      -- Bound all 4 prime strips (each ≤ 110 * C_strip * N * T^2 * u * E)
      have hpstrip_bd (a_st L_st : ℕ) (g : ℕ → ℝ) (haL_le : a_st + L_st ≤ P)
          (hLs_le : (L_st : ℝ) ≤ 10 * h * E / (z : ℝ) ^ 2)
          (hg_01 : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (hg_supp : ∀ p, p ∉ Finset.Ioc a_st (a_st + L_st) → g p = 0) :
          ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wOdd p) n) ^ 2 ≤
          110 * C_strip * N * T ^ 2 * u * E := by
        have hst := hstrip sgn A B P a_st L_st N h g hA hB hAodd hBodd hcopAB hN hT_log hAh rfl haL_le hg_01 hg_supp
        have hbr := prime_strip_short_bound hB hN hT_log rfl hpsi0_ge hz_ge40 hLs_le
        calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wOdd p) n) ^ 2
            ≤ C_strip * N * u * _ := hst
          _ ≤ C_strip * N * u * (110 * T ^ 2 * E) := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = 110 * C_strip * N * T ^ 2 * u * E := by ring
      -- Bound all 4 wheel strips (each ≤ 12 * C_wstrip * N * T^2 * u * E)
      have hwstrip_bd (a_st L_st : ℕ) (g : ℕ → ℝ) (haL_le : a_st + L_st ≤ P)
          (hLs_le : (L_st : ℝ) ≤ 2 * h * E / (z : ℝ) ^ 2)
          (hg_01 : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (hg_supp : ∀ p, p ∉ Finset.Ioc a_st (a_st + L_st) → g p = 0) :
          ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wheelWeight z B p) n) ^ 2 ≤
          12 * C_wstrip * N * T ^ 2 * u * E := by
        have hst := hwstrip sgn z A B P a_st L_st N h g hz2 hA hB hAodd hBodd hcopAB hN hT_log hAh rfl haL_le hg_01 hg_supp
        have hLsB : (L_st : ℝ) / (B : ℝ) ≤ 2 * T * E / (z : ℝ) ^ 2 := by
          calc (L_st : ℝ) / (B : ℝ) ≤ (2 * h * E / (z : ℝ) ^ 2) / (B : ℝ) := div_le_div_of_nonneg_right hLs_le hBR.le
            _ = 2 * T * E / (z : ℝ) ^ 2 := by dsimp only [T]; ring
        have hlog1_le_T : Real.log (3 * N) ≤ T :=
          (by nlinarith only [hlog3N_ge2] : Real.log (3 * N) ≤ (Real.log (3 * N)) ^ 2).trans hT_log
        have h1 : (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) * Real.log (3 * N) ≤ 2 * T ^ 2 * E := by
          calc (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) * Real.log (3 * N)
              ≤ (z : ℝ) ^ 2 * (2 * T * E / (z : ℝ) ^ 2) * T :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLsB (sq_nonneg _)) hlog1_le_T (by linarith only [hlog3N_ge2]) (by positivity)
            _ = 2 * T ^ 2 * E := by field_simp [hz_pos.ne']
        have h2 : (z : ℝ) ^ 2 * Real.log (3 * N) ≤ T ^ 2 * E := by
          have hz3 : (z : ℝ) ^ 2 * Lam ≤ (Real.log (3 * h)) ^ 3 := by
            have hz_le_log : (z : ℝ) ≤ Real.log (3 * h) := (by linarith only [hz_le_Lam100, hLam_pos] : (z : ℝ) ≤ Lam).trans hLam_le_log3h
            calc (z : ℝ) ^ 2 * Lam ≤ (Real.log (3 * h)) ^ 2 * Real.log (3 * h) :=
                  mul_le_mul (pow_le_pow_left₀ hz_pos.le hz_le_log 2) hLam_le_log3h hLam_pos.le (by positivity)
              _ = (Real.log (3 * h)) ^ 3 := by ring
          have hlog3_le_sqrtT : (Real.log (3 * h)) ^ 3 ≤ Real.sqrt T := by
            have hlog3_pos : 0 < (Real.log (3 * h)) ^ 3 := pow_pos (by linarith only [hlog3h_ge3]) 3
            have : (Real.log (3 * h)) ^ 3 ≤ psi0 * (Real.log (3 * h)) ^ 3 := by
              nlinarith only [hpsi0_ge1000, hlog3_pos]
            exact this.trans hpsi0_T
          have hlogN_le_sqrtT : Real.log (3 * N) ≤ Real.sqrt T := by
            rw [Real.le_sqrt (by linarith only [hlog3N_ge2]) hT_pos.le]; exact hT_log
          rw [hE_eq, show T ^ 2 * (1 / Lam) = T ^ 2 / Lam by ring, le_div_iff₀ hLam_pos]
          calc (z : ℝ) ^ 2 * Real.log (3 * N) * Lam = ((z : ℝ) ^ 2 * Lam) * Real.log (3 * N) := by ring
            _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul (hz3.trans hlog3_le_sqrtT) hlogN_le_sqrtT (by linarith only [hlog3N_ge2]) (Real.sqrt_nonneg T)
            _ = T := Real.mul_self_sqrt hT_pos.le
            _ ≤ T ^ 2 := by nlinarith only [hT_ge4]
        have h3 : (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) ^ 2 ≤ 4 * T ^ 2 * E := by
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (L_st : ℝ) / (B : ℝ)) hLsB 2
          have hE2 : E ^ 2 ≤ E := by nlinarith only [hE_pos, hE_le1]
          have hz2_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
            have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
            nlinarith only [hz1]
          calc (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) ^ 2
              ≤ (z : ℝ) ^ 2 * (2 * T * E / (z : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = 4 * T ^ 2 * E ^ 2 / (z : ℝ) ^ 2 := by field_simp [hz_pos.ne']; ring
            _ ≤ 4 * T ^ 2 * E ^ 2 := div_le_self (by positivity) hz2_ge1
            _ ≤ 4 * T ^ 2 * E := mul_le_mul_of_nonneg_left hE2 (by positivity)
        have hbr : (z : ℝ) ^ 2 * (((L_st : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L_st : ℝ) / (B : ℝ)) ^ 2) ≤
            12 * T ^ 2 * E := by
          have hexp : (z : ℝ) ^ 2 * (((L_st : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L_st : ℝ) / (B : ℝ)) ^ 2) =
              (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) * Real.log (3 * N) +
              (z : ℝ) ^ 2 * Real.log (3 * N) +
              (z : ℝ) ^ 2 * ((L_st : ℝ) / (B : ℝ)) ^ 2 := by ring
          have hTE_nn : 0 ≤ T ^ 2 * E := by positivity
          linarith only [h1, h2, h3, hexp, hTE_nn]
        calc ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wheelWeight z B p) n) ^ 2
            ≤ C_wstrip * N * u * ((z : ℝ) ^ 2 * (((L_st : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L_st : ℝ) / (B : ℝ)) ^ 2)) := by
              linarith only [hst, show C_wstrip * N * u * (z : ℝ) ^ 2 * (((L_st : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L_st : ℝ) / (B : ℝ)) ^ 2) =
                C_wstrip * N * u * ((z : ℝ) ^ 2 * (((L_st : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L_st : ℝ) / (B : ℝ)) ^ 2)) by ring]
          _ ≤ C_wstrip * N * u * (12 * T ^ 2 * E) := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = 12 * C_wstrip * N * T ^ 2 * u * E := by ring
      have hLL_le2 : (LL : ℝ) ≤ 2 * h * E / (z : ℝ) ^ 2 := by
        have h1 : LL ≤ L + 1 := by dsimp only [aL, LL]; omega
        have h2 : (LL : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast h1
        have h2e : 2 * h * E / (z : ℝ) ^ 2 = 2 * (h * E / (z : ℝ) ^ 2) := by ring
        linarith only [h2, hL_le, hhEz2_ge, h2e]
      have hL_le2 : (L : ℝ) ≤ 2 * h * E / (z : ℝ) ^ 2 := by
        have h2e : 2 * h * E / (z : ℝ) ^ 2 = 2 * (h * E / (z : ℝ) ^ 2) := by ring
        linarith only [hL_le, hhEz2_ge, h2e]
      have hL_le10 : (L : ℝ) ≤ 10 * h * E / (z : ℝ) ^ 2 := by
        have h10 : 10 * h * E / (z : ℝ) ^ 2 = 10 * (h * E / (z : ℝ) ^ 2) := by ring
        linarith only [hL_le, hhEz2_ge, h10]
      have hgLp_01 := hg01 gLp fun p => by dsimp only [gLp]; split_ifs <;> simp
      have hgLn_01 := hg01 gLn fun p => by dsimp only [gLn]; split_ifs <;> simp
      have hgRp_01 := hg01 gRp fun p => by dsimp only [gRp]; split_ifs <;> simp
      have hgRn_01 := hg01 gRn fun p => by dsimp only [gRn]; split_ifs <;> simp
      have hpLp := hpstrip_bd aL LL gLp haL_LL_le_P hLL_le hgLp_01 (fun p hp => by dsimp only [gLp]; rw [ite_eq_right hp])
      have hpLn := hpstrip_bd aL LL gLn haL_LL_le_P hLL_le hgLn_01 (fun p hp => by dsimp only [gLn]; rw [ite_eq_right hp])
      have hpRp := hpstrip_bd aR L gRp haR_L_le_P hL_le10 hgRp_01 (fun p hp => by dsimp only [gRp]; rw [ite_eq_right hp])
      have hpRn := hpstrip_bd aR L gRn haR_L_le_P hL_le10 hgRn_01 (fun p hp => by dsimp only [gRn]; rw [ite_eq_right hp])
      have hwLp := hwstrip_bd aL LL gLp haL_LL_le_P hLL_le2 hgLp_01 (fun p hp => by dsimp only [gLp]; rw [ite_eq_right hp])
      have hwLn := hwstrip_bd aL LL gLn haL_LL_le_P hLL_le2 hgLn_01 (fun p hp => by dsimp only [gLn]; rw [ite_eq_right hp])
      have hwRp := hwstrip_bd aR L gRp haR_L_le_P hL_le2 hgRp_01 (fun p hp => by dsimp only [gRp]; rw [ite_eq_right hp])
      have hwRn := hwstrip_bd aR L gRn haR_L_le_P hL_le2 hgRn_01 (fun p hp => by dsimp only [gRn]; rw [ite_eq_right hp])
      -- Step 3 trapezoid comparison
      have hS3 := hstep3 sgn A B P a1 b1 L z N h hA hB hAodd hBodd hcopAB hN hT_log hAh hpsi0_ge rfl rfl h2L hb1_le_P hL2 hL_lo hL_le_h
      -- Step 2 GRH wheel bound
      have hVb_rpow : (VMod z B : ℝ) ≤ (2 + psi0) ^ (1 / 50 : ℝ) := by
        have h1 : (VMod z B : ℝ) ≤ (4 : ℝ) ^ z := by exact_mod_cast VMod_le_four_pow z B
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 := Real.add_one_le_exp (1 : ℝ)
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [he1, he2, Real.exp_pos 1]
        calc (VMod z B : ℝ) ≤ (4 : ℝ) ^ z := h1
          _ ≤ (Real.exp 2) ^ z := pow_le_pow_left₀ (by norm_num) h4 z
          _ = Real.exp (2 * (z : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp ((1 / 50 : ℝ) * Lam) := Real.exp_le_exp.mpr (by linarith only [hz_le_Lam100])
          _ = (2 + psi0) ^ (1 / 50 : ℝ) := by rw [Real.rpow_def_of_pos (by linarith only [hpsi0_pos] : 0 < 2 + psi0)]; dsimp only [Lam]; ring_nf
      have hVb6_Lam : (VMod z B : ℝ) ^ 6 * Lam ≤ 4 * psi0 := by
        have h6 : (VMod z B : ℝ) ^ 6 ≤ (2 + psi0) ^ (3 / 25 : ℝ) := by
          calc (VMod z B : ℝ) ^ 6 ≤ ((2 + psi0) ^ (1 / 50 : ℝ)) ^ (6 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hVb_rpow 6
            _ = (2 + psi0) ^ (3 / 25 : ℝ) := by
                rw [← Real.rpow_natCast ((2 + psi0) ^ _), ← Real.rpow_mul (by linarith only [hpsi0_pos])]; norm_num
        have hLam_rpow : Lam ≤ 2 * (2 + psi0) ^ (1 / 2 : ℝ) := by
          have h1 := log_le_rpow_div (c := 1 / 2) (x := 2 + psi0) (by norm_num) (by linarith only [hpsi0_pos])
          linarith only [h1, show (2 + psi0) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * (2 + psi0) ^ (1 / 2 : ℝ) by ring]
        calc (VMod z B : ℝ) ^ 6 * Lam
            ≤ (2 + psi0) ^ (3 / 25 : ℝ) * (2 * (2 + psi0) ^ (1 / 2 : ℝ)) :=
              mul_le_mul h6 hLam_rpow hLam_pos.le (by positivity)
          _ = 2 * ((2 + psi0) ^ (3 / 25 : ℝ) * (2 + psi0) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (2 + psi0) ^ (31 / 50 : ℝ) := by rw [← Real.rpow_add (by linarith only [hpsi0_pos])]; norm_num
          _ ≤ 2 * (2 + psi0) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hpsi0_pos]) (by norm_num)) (by norm_num)
          _ = 2 * (2 + psi0) := by rw [Real.rpow_one]
          _ ≤ 4 * psi0 := by linarith only [hpsi0_ge1000]
      have hVb2_le_T : (VMod z B : ℝ) ^ 2 ≤ T := by
        have hVb1 : (1 : ℝ) ≤ (VMod z B : ℝ) := by exact_mod_cast VMod_pos z B
        have h2le6 : (VMod z B : ℝ) ^ 2 ≤ (VMod z B : ℝ) ^ 6 := by
          have hsq : (1 : ℝ) ≤ (VMod z B : ℝ) ^ 4 := one_le_pow₀ hVb1
          nlinarith only [hsq, sq_nonneg (VMod z B : ℝ)]
        have hT_ge_4psi0 : 4 * psi0 ≤ T := by
          have h1 := (le_div_iff₀ (by positivity : 0 < (Real.log (3 * N)) ^ 2)).mp hpsi0_le_T
          have h2 : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith only [hlog3N_ge2]
          nlinarith only [h1, h2, hpsi0_pos]
        have h6_le : (VMod z B : ℝ) ^ 6 ≤ (VMod z B : ℝ) ^ 6 * Lam := by
          have h6nn : 0 ≤ (VMod z B : ℝ) ^ 6 := by positivity
          nlinarith only [h6nn, hLam_ge4000]
        linarith only [h2le6, h6_le, hVb6_Lam, hT_ge_4psi0]
      have hS2 :
          ∑ n ∈ NSset A B N,
            (Rw sgn A B P (fun p => indI p * wheelWeight z B p) n -
              (hi - lo) / (B : ℝ) * u * Sq (VAB z A B) n) ^ 2 ≤
          4 * C_step2 * N * T ^ 2 * u * E := by
        have h2 := hstep2 A B z N h lo hi sgn lc rc hA hB hAodd hBodd hcopAB hz2 hN hT_log hAh hVb2_le_T hlo hlohi hhi
        have hEq_f : (fun p => if inInterval lo hi lc rc p then wheelWeight z B p else 0) =
            (fun p => indI p * wheelWeight z B p) := by
          ext p; dsimp only [indI]; split_ifs <;> ring
        rw [hEq_f] at h2
        have hVb6_log2 : (VMod z B : ℝ) ^ 6 * (Real.log (3 * N)) ^ 2 ≤ 4 * T * E := by
          have hlog2_le : (Real.log (3 * N)) ^ 2 ≤ T / psi0 := by
            rw [le_div_iff₀ hpsi0_pos]
            linarith only [(le_div_iff₀ (by positivity : 0 < (Real.log (3 * N)) ^ 2)).mp hpsi0_le_T]
          rw [hE_eq, show 4 * T * (1 / Lam) = 4 * T / Lam by ring, le_div_iff₀ hLam_pos]
          calc (VMod z B : ℝ) ^ 6 * (Real.log (3 * N)) ^ 2 * Lam
              = ((VMod z B : ℝ) ^ 6 * Lam) * (Real.log (3 * N)) ^ 2 := by ring
            _ ≤ (4 * psi0) * (T / psi0) := mul_le_mul hVb6_Lam hlog2_le (sq_nonneg _) (by positivity)
            _ = 4 * T := by field_simp [hpsi0_pos.ne']
        calc ∑ n ∈ NSset A B N,
              (Rw sgn A B P (fun p => indI p * wheelWeight z B p) n -
                (hi - lo) / (B : ℝ) * u * Sq (VAB z A B) n) ^ 2
            ≤ C_step2 * (VMod z B : ℝ) ^ 6 * u * N * T * (Real.log (3 * N)) ^ 2 := h2
          _ = C_step2 * N * T * u * ((VMod z B : ℝ) ^ 6 * (Real.log (3 * N)) ^ 2) := by ring
          _ ≤ C_step2 * N * T * u * (4 * T * E) := mul_le_mul_of_nonneg_left hVb6_log2 (by positivity)
          _ = 4 * C_step2 * N * T ^ 2 * u * E := by ring
      -- Step 1 singular wheel truncation
      have hS1 :
          ∑ n ∈ NSset A B N,
            ((hi - lo) / (B : ℝ) * (u * Sq (VAB z A B) n - S (A * B * n))) ^ 2 ≤
          40000 * C_step1 * N * T ^ 2 * u * E := by
        have hz_le_log3N : (z : ℝ) ≤ Real.log (3 * N) := by
          have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
          have hh_le_sqrtN : h ≤ Real.sqrt N := by nlinarith only [hA1, hAh, hh_ge4]
          have hsqrtN_le_3N : Real.sqrt N ≤ 3 * N := by
            have h1 : Real.sqrt N ≤ N := by
              calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hN])
                _ = N := Real.sqrt_sq hN0.le
            linarith only [h1, hN]
          have hlogh_le : Real.log h ≤ Real.log (3 * N) :=
            Real.log_le_log (by linarith only [hh_ge4]) (hh_le_sqrtN.trans hsqrtN_le_3N)
          have h2p_le : 2 + psi0 ≤ 3 * N := by
            have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            have hlogN : Real.log N ≤ N - 1 := Real.log_le_sub_one_of_pos hN0
            have hlog3N_le : Real.log (3 * N) ≤ N + 1 := by
              rw [Real.log_mul (by norm_num) hN0.ne']
              linarith only [hlog3, hlogN]
            linarith only [hpsi0_le_logh, hlogh_le, hlog3N_le, hN]
          have hLam_le : Lam ≤ Real.log (3 * N) := Real.log_le_log (by linarith only [hpsi0_pos]) h2p_le
          linarith only [hz_le_Lam100, hLam_le, hLam_pos]
        have h1 := sum_NS_S_sub_uSq_sq_le hz8 hz_le_log3N hA hB hAodd hBodd hN hAB_le_sqrtN
        have hlen : ((hi - lo) / (B : ℝ)) ^ 2 ≤ T ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith only [hlo, hlohi, hhi]) hBR.le) 2
        have hinv_z2 : 1 / (z : ℝ) ^ 2 ≤ 40000 * E := by
          have hsq := pow_le_pow_left₀ (by positivity) hinv_z 2
          have hE2 : E ^ 2 ≤ E := by nlinarith only [hE_pos, hE_le1]
          calc 1 / (z : ℝ) ^ 2 = (1 / (z : ℝ)) ^ 2 := by ring
            _ ≤ (200 * E) ^ 2 := hsq
            _ = 40000 * E ^ 2 := by ring
            _ ≤ 40000 * E := mul_le_mul_of_nonneg_left hE2 (by norm_num)
        calc ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * (u * Sq (VAB z A B) n - S (A * B * n))) ^ 2
            = ((hi - lo) / (B : ℝ)) ^ 2 * ∑ n ∈ NSset A B N, (S (A * B * n) - u * Sq (VAB z A B) n) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
          _ ≤ T ^ 2 * (C_step1 * N * u / (z : ℝ) ^ 2) :=
              mul_le_mul hlen h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg T)
          _ = C_step1 * N * T ^ 2 * u * (1 / (z : ℝ) ^ 2) := by ring
          _ ≤ C_step1 * N * T ^ 2 * u * (40000 * E) := mul_le_mul_of_nonneg_left hinv_z2 (by positivity)
          _ = 40000 * C_step1 * N * T ^ 2 * u * E := by ring
      -- Combine all pieces via 4-group × 4-way Cauchy-Schwarz (total factor 16)
      let A_p : ℕ → ℝ := fun n =>
        Rw sgn A B P (fun p => gLp p * wOdd p) n - Rw sgn A B P (fun p => gLn p * wOdd p) n +
        Rw sgn A B P (fun p => gRp p * wOdd p) n - Rw sgn A B P (fun p => gRn p * wOdd p) n
      let A_w : ℕ → ℝ := fun n =>
        -(Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) + Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n -
        Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n + Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n
      let A_m : ℕ → ℝ := fun n =>
        Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n +
        Rw sgn A B P (fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n
      let A_g : ℕ → ℝ := fun n =>
        (Rw sgn A B P (fun p => indI p * wheelWeight z B p) n - (hi - lo) / (B : ℝ) * u * Sq (VAB z A B) n) +
        (hi - lo) / (B : ℝ) * (u * Sq (VAB z A B) n - S (A * B * n))
      have hdecomp_n (n : ℕ) (hn : n ∈ NSset A B N) :
          Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n) =
          A_p n + A_w n + A_m n + A_g n := by
        rw [hRtarget_eq n hn]
        have hRw_id :
            Rw sgn A B P (fun p => indI p * wPrime p) n - Rw sgn A B P (fun p => indI p * wheelWeight z B p) n =
            A_p n + A_w n + A_m n := by
          dsimp only [A_p, A_w, A_m]
          have h1 :
              Rw sgn A B P (fun p => gLp p * wOdd p) n - Rw sgn A B P (fun p => gLn p * wOdd p) n +
              Rw sgn A B P (fun p => gRp p * wOdd p) n - Rw sgn A B P (fun p => gRn p * wOdd p) n +
              (-(Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) + Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n -
              Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n + Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n) +
              (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n +
              Rw sgn A B P (fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n) =
              Rw sgn A B P (fun p =>
                ((gLp p - gLn p) + (gRp p - gRn p)) * (wOdd p - wheelWeight z B p) +
                indI p * (wPrime p - wOdd p) +
                trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n := by
            unfold Rw
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
            · simp only [ite_eq_left hc]; ring
            · simp only [ite_eq_right hc]; ring
          rw [h1, ← Rw_sub]
          unfold Rw
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp0 : p = 0
          · subst hp0
            have h0p : wPrime 0 = 0 := by unfold wPrime; simp [Nat.not_prime_zero]
            have h0o := wOdd_even_eq_zero Even.zero
            have h0w := wheelWeight_even_eq_zero hz2 hBodd Even.zero
            simp only [h0p, h0o, h0w, mul_zero, add_zero, sub_self]
          · have hd := hdW_decomp p (by omega)
            dsimp only [dW] at hd
            by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
            · rw [ite_eq_left hc, ite_eq_left hc]
              congr 1; linear_combination hd * (wOdd p - wheelWeight z B p)
            · rw [ite_eq_right hc, ite_eq_right hc]
        dsimp only [A_g]
        linear_combination hRw_id
      have hAp_sq : ∑ n ∈ NSset A B N, (A_p n) ^ 2 ≤ 4 * (440 * C_strip * N * T ^ 2 * u * E) := by
        have hpt (n : ℕ) : (A_p n) ^ 2 ≤
            4 * (Rw sgn A B P (fun p => gLp p * wOdd p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gLn p * wOdd p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gRp p * wOdd p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gRn p * wOdd p) n) ^ 2 := by
          dsimp only [A_p]
          have h1 := sq_add4_le (Rw sgn A B P (fun p => gLp p * wOdd p) n)
            (-(Rw sgn A B P (fun p => gLn p * wOdd p) n))
            (Rw sgn A B P (fun p => gRp p * wOdd p) n)
            (-(Rw sgn A B P (fun p => gRn p * wOdd p) n))
          have h2 : Rw sgn A B P (fun p => gLp p * wOdd p) n - Rw sgn A B P (fun p => gLn p * wOdd p) n +
              Rw sgn A B P (fun p => gRp p * wOdd p) n - Rw sgn A B P (fun p => gRn p * wOdd p) n =
              Rw sgn A B P (fun p => gLp p * wOdd p) n + -(Rw sgn A B P (fun p => gLn p * wOdd p) n) +
              Rw sgn A B P (fun p => gRp p * wOdd p) n + -(Rw sgn A B P (fun p => gRn p * wOdd p) n) := by ring
          rw [h2]; simp only [neg_sq] at h1; exact h1
        calc ∑ n ∈ NSset A B N, (A_p n) ^ 2
            ≤ _ := Finset.sum_le_sum fun n _ => hpt n
          _ = 4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gLp p * wOdd p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gLn p * wOdd p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gRp p * wOdd p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gRn p * wOdd p) n) ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by linarith only [hpLp, hpLn, hpRp, hpRn]
      have hAw_sq : ∑ n ∈ NSset A B N, (A_w n) ^ 2 ≤ 4 * (48 * C_wstrip * N * T ^ 2 * u * E) := by
        have hpt (n : ℕ) : (A_w n) ^ 2 ≤
            4 * (Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n) ^ 2 +
            4 * (Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n) ^ 2 := by
          dsimp only [A_w]
          have h1 := sq_add4_le (-(Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n))
            (Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n)
            (-(Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n))
            (Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n)
          have h2 : -(Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) +
              Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n -
              Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n +
              Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n =
              -(Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) +
              Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n +
              -(Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n) +
              Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n := by ring
          rw [h2]; simp only [neg_sq] at h1; exact h1
        calc ∑ n ∈ NSset A B N, (A_w n) ^ 2
            ≤ _ := Finset.sum_le_sum fun n _ => hpt n
          _ = 4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gLp p * wheelWeight z B p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gLn p * wheelWeight z B p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gRp p * wheelWeight z B p) n) ^ 2 +
              4 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => gRn p * wheelWeight z B p) n) ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by linarith only [hwLp, hwLn, hwRp, hwRn]
      have hAm_sq : ∑ n ∈ NSset A B N, (A_m n) ^ 2 ≤ 2 * (4 + C_cmp) * N * T ^ 2 * u * E := by
        calc ∑ n ∈ NSset A B N, (A_m n) ^ 2
            ≤ ∑ n ∈ NSset A B N, (2 * (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
                2 * (Rw sgn A B P (fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n) ^ 2) :=
              Finset.sum_le_sum fun n _ => sq_add_le_two _ _
          _ = 2 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * (wPrime p - wOdd p)) n) ^ 2 +
              2 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 * N * T ^ 2 * u * E) + 2 * (C_cmp * N * T ^ 2 * u * E) :=
              (add_le_add) (mul_le_mul_of_nonneg_left hprime2_E (by norm_num))
                (mul_le_mul_of_nonneg_left hS3 (by norm_num))
          _ = 2 * (4 + C_cmp) * N * T ^ 2 * u * E := by ring
      have hAg_sq : ∑ n ∈ NSset A B N, (A_g n) ^ 2 ≤ 2 * (4 * C_step2 + 40000 * C_step1) * N * T ^ 2 * u * E := by
        calc ∑ n ∈ NSset A B N, (A_g n) ^ 2
            ≤ ∑ n ∈ NSset A B N, (2 * (Rw sgn A B P (fun p => indI p * wheelWeight z B p) n -
                  (hi - lo) / (B : ℝ) * u * Sq (VAB z A B) n) ^ 2 +
                2 * ((hi - lo) / (B : ℝ) * (u * Sq (VAB z A B) n - S (A * B * n))) ^ 2) :=
              Finset.sum_le_sum fun n _ => sq_add_le_two _ _
          _ = 2 * ∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => indI p * wheelWeight z B p) n -
                  (hi - lo) / (B : ℝ) * u * Sq (VAB z A B) n) ^ 2 +
              2 * ∑ n ∈ NSset A B N, ((hi - lo) / (B : ℝ) * (u * Sq (VAB z A B) n - S (A * B * n))) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 * C_step2 * N * T ^ 2 * u * E) + 2 * (40000 * C_step1 * N * T ^ 2 * u * E) :=
              (add_le_add) (mul_le_mul_of_nonneg_left hS2 (by norm_num))
                (mul_le_mul_of_nonneg_left hS1 (by norm_num))
          _ = 2 * (4 * C_step2 + 40000 * C_step1) * N * T ^ 2 * u * E := by ring
      have hC1_ge : C_reg3 ≤ C1 := (le_max_right _ _).trans (le_max_right _ _)
      have h4sum :
          ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2 ≤
          4 * (∑ n ∈ NSset A B N, (A_p n) ^ 2) + 4 * (∑ n ∈ NSset A B N, (A_w n) ^ 2) +
          4 * (∑ n ∈ NSset A B N, (A_m n) ^ 2) + 4 * (∑ n ∈ NSset A B N, (A_g n) ^ 2) := by
        calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
            = ∑ n ∈ NSset A B N, (A_p n + A_w n + A_m n + A_g n) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by rw [hdecomp_n n hn]
          _ ≤ ∑ n ∈ NSset A B N, (4 * (A_p n) ^ 2 + 4 * (A_w n) ^ 2 + 4 * (A_m n) ^ 2 + 4 * (A_g n) ^ 2) :=
              Finset.sum_le_sum fun n _ => sq_add4_le _ _ _ _
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc ∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2
          ≤ 4 * (4 * (440 * C_strip * N * T ^ 2 * u * E)) +
            4 * (4 * (48 * C_wstrip * N * T ^ 2 * u * E)) +
            4 * (2 * (4 + C_cmp) * N * T ^ 2 * u * E) +
            4 * (2 * (4 * C_step2 + 40000 * C_step1) * N * T ^ 2 * u * E) :=
            h4sum.trans (add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hAp_sq (by norm_num))
              (mul_le_mul_of_nonneg_left hAw_sq (by norm_num)))
              (mul_le_mul_of_nonneg_left hAm_sq (by norm_num)))
              (mul_le_mul_of_nonneg_left hAg_sq (by norm_num)))
        _ ≤ C_reg3 * (N * T ^ 2 * u * E) := by
            dsimp only [C_reg3]
            have hbase : 0 ≤ N * T ^ 2 * u * E := by positivity
            have hCstep1_pos : 0 < C_step1 := by dsimp only [C_step1]; positivity
            have hcoef : 4 * (4 * (440 * C_strip)) + 4 * (4 * (48 * C_wstrip)) + 4 * (2 * (4 + C_cmp)) +
                4 * (2 * (4 * C_step2 + 40000 * C_step1)) ≤
                16 * (2 + 440 * C_strip + 48 * C_wstrip + C_cmp + 4 * C_step2 + 40000 * C_step1) := by
              linarith only [hCcmp0, hCstep20, hCstep1_pos]
            calc _ = (4 * (4 * (440 * C_strip)) + 4 * (4 * (48 * C_wstrip)) + 4 * (2 * (4 + C_cmp)) +
                  4 * (2 * (4 * C_step2 + 40000 * C_step1))) * (N * T ^ 2 * u * E) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hbase
        _ ≤ C1 * (N * T ^ 2 * u * E) := mul_le_mul_of_nonneg_right hC1_ge (by positivity)
        _ = C1 * N * T ^ 2 * u * E := by ring

/-! ### 3. Part (ii): Uniform Exceptional-Set Bound via Prefix-Grid Chaining -/

set_option maxHeartbeats 800000 in
open Classical in
/-- Deduction of Part (ii) (uniform exceptional-set bound `≤ C * ϑ^{-3} * (N / u) * E`) from Part (i). -/
theorem part_ii_from_part_i
    {C1 : ℝ} (hC1 : 0 < C1)
    {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hAodd : Odd A) (hBodd : Odd B)
    {N h : ℝ} (hN : 3 ≤ N) (hT_log : (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ))
    (hPart1 :
      let T := h / (B : ℝ)
      let u := uAB A B
      let psi0 := min (T / (Real.log (3 * N)) ^ 2)
        (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
             (Real.log h))
      let E := 1 / Real.log (2 + psi0)
      ∀ (sgn : Bool) (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        (∑ n ∈ NSset A B N, (Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤
          C1 * N * T ^ 2 * u * E) :
    let T := h / (B : ℝ)
    let u := uAB A B
    let psi0 := min (T / (Real.log (3 * N)) ^ 2)
      (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
           (Real.log h))
    let E := 1 / Real.log (2 + psi0)
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
      (( (NSset A B N).filter (fun n : ℕ =>
          ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
            (|Rtarget false A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n) ∨
             |Rtarget true A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n)))).card : ℝ) ≤
        (160 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * (N / u) * E := by
  intro T u psi0 E ϑ hϑ0 hϑ1
  have hN0 : 0 < N := by linarith
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hu_pos : 0 < u := uAB_pos hA hB
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hT_pos : 0 < T := lt_of_lt_of_le (sq_pos_of_pos hL_pos) hT_log
  have hh_pos : 0 < h := by
    have : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hC2_pos : 0 < C2 := C2_pos
  set K : ℕ := Nat.ceil (8 / ϑ)
  have hK_ge : (8 / ϑ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hK_lt : (K : ℝ) < 8 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 10 / ϑ := by
    push_cast
    have h2 : (2 : ℝ) ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; nlinarith
    linarith [show 8 / ϑ + 2 / ϑ = 10 / ϑ by ring]
  let x : ℕ → ℝ := fun j => (j : ℝ) * h / (K : ℝ)
  let δ : ℝ := h / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos hh_pos hK_pos_real
  have hδ_le : δ ≤ ϑ * h / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hK_pos_real (by norm_num : (0 : ℝ) < 8)]
    have h1 : 8 ≤ (K : ℝ) * ϑ := (div_le_iff₀ hϑ0).mp hK_ge
    nlinarith
  let NS := NSset A B N
  let BadGrid : ℕ → Bool → Bool → Finset ℕ := fun j rc sgn =>
    NS.filter (fun n => |Rtarget sgn A B 0 (x j) true rc n - (x j - 0) / (B : ℝ) * S (A * B * n)| >
      (ϑ / 4) * T * S (A * B * n))
  let Exc : Finset ℕ := NS.filter (fun n : ℕ =>
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      (|Rtarget false A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n) ∨
       |Rtarget true A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n)))
  let BigUnion : Finset ℕ :=
    (Finset.range (K + 1)).biUnion fun j =>
      ((BadGrid j true true ∪ BadGrid j true false) ∪
       (BadGrid j false true ∪ BadGrid j false false))
  -- Step 1: Exc ⊆ BigUnion
  have hExc_sub : Exc ⊆ BigUnion := by
    intro n hn
    by_contra hnot
    have hnNS : n ∈ NS := (Finset.mem_filter.mp hn).1
    have hgood : ∀ j ≤ K, ∀ rc sgn : Bool,
        |Rtarget sgn A B 0 (x j) true rc n - (x j / (B : ℝ)) * S (A * B * n)| ≤
          (ϑ / 4) * T * S (A * B * n) := by
      intro j hj rc sgn
      by_contra hbad
      push Not at hbad
      have hmem_bg : n ∈ BadGrid j rc sgn := by
        refine Finset.mem_filter.mpr ⟨hnNS, ?_⟩
        simpa [sub_zero] using hbad
      have hmem_u : n ∈ BigUnion := by
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        cases rc <;> cases sgn <;> simp [hmem_bg]
      exact hnot hmem_u
    rcases (Finset.mem_filter.mp hn).2 with ⟨lo, hi, lc, rc, hlo, hlohi, hhi, hfail⟩
    have hSn_nn : 0 ≤ S (A * B * n) := S_nonneg (A * B * n)
    have hhi_nn : 0 ≤ hi := hlo.trans hlohi
    have hgood_any : ∀ sgn : Bool,
        |Rtarget sgn A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| ≤
          ϑ * T * S (A * B * n) := by
      intro sgn
      rw [abs_le]
      constructor
      · -- Lower bound
        by_cases hshort : hi - lo ≤ ϑ * h
        · have hRnn := Rtarget_nonneg sgn A B lo hi lc rc n
          have h1 : (hi - lo) / (B : ℝ) ≤ ϑ * T := by
            calc (hi - lo) / (B : ℝ) ≤ (ϑ * h) / (B : ℝ) := div_le_div_of_nonneg_right hshort hBR.le
              _ = ϑ * T := by dsimp only [T]; ring
          have h2 : (hi - lo) / (B : ℝ) * S (A * B * n) ≤ ϑ * T * S (A * B * n) :=
            mul_le_mul_of_nonneg_right h1 hSn_nn
          linarith
        · push Not at hshort
          set a' : ℕ := Nat.ceil (lo * (K : ℝ) / h)
          set b' : ℕ := Nat.floor (hi * (K : ℝ) / h)
          have hlo_a' : lo ≤ x a' := by
            dsimp only [x]; rw [le_div_iff₀ hK_pos_real]
            have h1 : lo * (K : ℝ) / h ≤ (a' : ℝ) := Nat.le_ceil _
            linarith [(div_le_iff₀ hh_pos).mp h1]
          have ha'_le : x a' ≤ lo + δ := by
            dsimp only [x, δ]
            have h1 : (a' : ℝ) ≤ lo * (K : ℝ) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
            have h2 : (a' : ℝ) * h ≤ lo * (K : ℝ) + h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [div_le_iff₀ hK_pos_real]
            calc (a' : ℝ) * h ≤ lo * (K : ℝ) + h := h2
              _ = (lo + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
          have hb'_le_hi : x b' ≤ hi := by
            dsimp only [x]; rw [div_le_iff₀ hK_pos_real]
            have h1 : (b' : ℝ) ≤ hi * (K : ℝ) / h := Nat.floor_le (by positivity)
            linarith [(le_div_iff₀ hh_pos).mp h1]
          have hhi_b' : hi - δ ≤ x b' := by
            dsimp only [x, δ]
            have h1 : hi * (K : ℝ) / h - 1 ≤ (b' : ℝ) := by linarith [Nat.lt_floor_add_one (hi * (K : ℝ) / h)]
            have h2 : hi * (K : ℝ) - h ≤ (b' : ℝ) * h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [le_div_iff₀ hK_pos_real]
            calc (hi - h / (K : ℝ)) * (K : ℝ) = hi * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
              _ ≤ (b' : ℝ) * h := h2
          have ha'_le_K : a' ≤ K := Nat.ceil_le.mpr (by rw [div_le_iff₀ hh_pos]; nlinarith)
          have hb'_le_K : b' ≤ K := Nat.floor_le_of_le (by rw [div_le_iff₀ hh_pos]; nlinarith)
          have hxa'_lt_xb' : x a' < x b' := by linarith
          have hsub1 :
              (Finset.range (n + 1)).filter (fun p => inInterval 0 (x a') true true p) ⊆
              (Finset.range (n + 1)).filter (fun p => inInterval 0 (x b') true false p) := by
            intro p hp
            simp only [Finset.mem_filter, inInterval, ↓reduceIte, Bool.false_eq_true] at hp ⊢
            exact ⟨hp.1, hp.2.1, lt_of_le_of_lt hp.2.2 hxa'_lt_xb'⟩
          have hsub2 :
              (Finset.range (n + 1)).filter (fun p => inInterval 0 (x b') true false p) \
              (Finset.range (n + 1)).filter (fun p => inInterval 0 (x a') true true p) ⊆
              (Finset.range (n + 1)).filter (fun p => inInterval lo hi lc rc p) := by
            intro p hp
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hp
            rw [Finset.mem_filter]
            simp only [inInterval, ↓reduceIte, Bool.false_eq_true] at hp ⊢
            have hp_gt : x a' < (p : ℝ) := by
              by_contra hle; push Not at hle; exact hp.2 ⟨hp.1.1, hp.1.2.1, hle⟩
            refine ⟨hp.1.1, ?_, ?_⟩
            · cases lc <;> simp <;> linarith only [hlo_a', hp_gt]
            · cases rc <;> simp <;> linarith only [hb'_le_hi, hp.1.2.2]
          have hR_ge : Rtarget sgn A B 0 (x b') true false n - Rtarget sgn A B 0 (x a') true true n ≤
              Rtarget sgn A B lo hi lc rc n := by
            rw [Rtarget_eq_filter_sum, Rtarget_eq_filter_sum, Rtarget_eq_filter_sum]
            rw [← Finset.sum_sdiff hsub1]
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun p => ∑ q ∈ Finset.range (2 * n + 2),
                if (if sgn then A * p + n = B * q else A * p + B * q = n) then wPrime p * wPrime q else 0)
              hsub2 (fun p _ _ => Finset.sum_nonneg fun q _ => by
                by_cases hc : (if sgn then A * p + n = B * q else A * p + B * q = n)
                · rw [ite_eq_left hc]; exact mul_nonneg (wPrime_nonneg p) (wPrime_nonneg q)
                · rw [ite_eq_right hc])
            linarith only [hsum_le]
          have hgb := (abs_le.mp (hgood b' hb'_le_K false sgn)).1
          have hga := (abs_le.mp (hgood a' ha'_le_K true sgn)).2
          have hdiff : ((hi - lo) - (x b' - x a')) / (B : ℝ) ≤ (2 * δ) / (B : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [ha'_le, hhi_b']) hBR.le
          have h2δ_le : (2 * δ) / (B : ℝ) ≤ (ϑ / 4) * T := by
            calc (2 * δ) / (B : ℝ) ≤ (2 * (ϑ * h / 8)) / (B : ℝ) := div_le_div_of_nonneg_right (by linarith only [hδ_le]) hBR.le
              _ = (ϑ / 4) * T := by dsimp only [T]; ring
          have hdiff_S : ((hi - lo) - (x b' - x a')) / (B : ℝ) * S (A * B * n) ≤ (ϑ / 4) * T * S (A * B * n) :=
            mul_le_mul_of_nonneg_right (hdiff.trans h2δ_le) hSn_nn
          have hexp : ((hi - lo) - (x b' - x a')) / (B : ℝ) * S (A * B * n) =
              (hi - lo) / (B : ℝ) * S (A * B * n) - (x b' / (B : ℝ)) * S (A * B * n) +
              (x a' / (B : ℝ)) * S (A * B * n) := by ring
          have hq : (ϑ / 4) * T * S (A * B * n) = (1 / 4 : ℝ) * (ϑ * T * S (A * B * n)) := by ring
          have hθTS_nn : 0 ≤ ϑ * T * S (A * B * n) := by positivity
          linarith only [hR_ge, hgb, hga, hdiff_S, hexp, hq, hθTS_nn]
      · -- Upper bound
        set a : ℕ := Nat.floor (lo * (K : ℝ) / h)
        set b : ℕ := Nat.ceil (hi * (K : ℝ) / h)
        have hxa_le_lo : x a ≤ lo := by
          dsimp only [x]; rw [div_le_iff₀ hK_pos_real]
          have h1 : (a : ℝ) ≤ lo * (K : ℝ) / h := Nat.floor_le (by positivity)
          linarith [(le_div_iff₀ hh_pos).mp h1]
        have hlo_xa : lo - δ ≤ x a := by
          dsimp only [x, δ]
          have h1 : lo * (K : ℝ) / h - 1 ≤ (a : ℝ) := by linarith [Nat.lt_floor_add_one (lo * (K : ℝ) / h)]
          have h2 : lo * (K : ℝ) - h ≤ (a : ℝ) * h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [le_div_iff₀ hK_pos_real]
          calc (lo - h / (K : ℝ)) * (K : ℝ) = lo * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
            _ ≤ (a : ℝ) * h := h2
        have hhi_le_xb : hi ≤ x b := by
          dsimp only [x]; rw [le_div_iff₀ hK_pos_real]
          have h1 : hi * (K : ℝ) / h ≤ (b : ℝ) := Nat.le_ceil _
          linarith [(div_le_iff₀ hh_pos).mp h1]
        have hxb_le : x b ≤ hi + δ := by
          dsimp only [x, δ]
          have h1 : (b : ℝ) ≤ hi * (K : ℝ) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h2 : (b : ℝ) * h ≤ hi * (K : ℝ) + h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [div_le_iff₀ hK_pos_real]
          calc (b : ℝ) * h ≤ hi * (K : ℝ) + h := h2
            _ = (hi + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
        have ha_le_K : a ≤ K := Nat.floor_le_of_le (by rw [div_le_iff₀ hh_pos]; nlinarith)
        have hb_le_K : b ≤ K := Nat.ceil_le.mpr (by rw [div_le_iff₀ hh_pos]; nlinarith)
        have hxa_le_xb : x a ≤ x b := by linarith
        have hsub1 :
            (Finset.range (n + 1)).filter (fun p => inInterval 0 (x a) true false p) ⊆
            (Finset.range (n + 1)).filter (fun p => inInterval 0 (x b) true true p) := by
          intro p hp
          simp only [Finset.mem_filter, inInterval, ↓reduceIte, Bool.false_eq_true] at hp ⊢
          exact ⟨hp.1, hp.2.1, le_trans (le_of_lt hp.2.2) hxa_le_xb⟩
        have hsub2 :
            (Finset.range (n + 1)).filter (fun p => inInterval lo hi lc rc p) ⊆
            (Finset.range (n + 1)).filter (fun p => inInterval 0 (x b) true true p) \
            (Finset.range (n + 1)).filter (fun p => inInterval 0 (x a) true false p) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
          simp only [inInterval, ↓reduceIte, Bool.false_eq_true] at hp ⊢
          have hp_ge_lo : lo ≤ (p : ℝ) := by
            cases lc <;> simp only [↓reduceIte, Bool.false_eq_true] at hp <;> linarith only [hp.2.1]
          have hp_le_hi : (p : ℝ) ≤ hi := by
            cases rc <;> simp only [↓reduceIte, Bool.false_eq_true] at hp <;> linarith only [hp.2.2]
          refine ⟨⟨hp.1, by linarith only [hlo, hp_ge_lo], by linarith only [hhi_le_xb, hp_le_hi]⟩, ?_⟩
          intro hbad; linarith only [hbad.2.2, hxa_le_lo, hp_ge_lo]
        have hR_le : Rtarget sgn A B lo hi lc rc n ≤
            Rtarget sgn A B 0 (x b) true true n - Rtarget sgn A B 0 (x a) true false n := by
          rw [Rtarget_eq_filter_sum, Rtarget_eq_filter_sum, Rtarget_eq_filter_sum]
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun p => ∑ q ∈ Finset.range (2 * n + 2),
              if (if sgn then A * p + n = B * q else A * p + B * q = n) then wPrime p * wPrime q else 0)
            hsub2 (fun p _ _ => Finset.sum_nonneg fun q _ => by
              by_cases hc : (if sgn then A * p + n = B * q else A * p + B * q = n)
              · rw [ite_eq_left hc]; exact mul_nonneg (wPrime_nonneg p) (wPrime_nonneg q)
              · rw [ite_eq_right hc])
          rw [← Finset.sum_sdiff hsub1]
          linarith only [hsum_le]
        have hgb := (abs_le.mp (hgood b hb_le_K true sgn)).2
        have hga := (abs_le.mp (hgood a ha_le_K false sgn)).1
        have hdiff : ((x b - x a) - (hi - lo)) / (B : ℝ) ≤ (2 * δ) / (B : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlo_xa, hxb_le]) hBR.le
        have h2δ_le : (2 * δ) / (B : ℝ) ≤ (ϑ / 4) * T := by
          calc (2 * δ) / (B : ℝ) ≤ (2 * (ϑ * h / 8)) / (B : ℝ) := div_le_div_of_nonneg_right (by linarith only [hδ_le]) hBR.le
            _ = (ϑ / 4) * T := by dsimp only [T]; ring
        have hdiff_S : ((x b - x a) - (hi - lo)) / (B : ℝ) * S (A * B * n) ≤ (ϑ / 4) * T * S (A * B * n) :=
          mul_le_mul_of_nonneg_right (hdiff.trans h2δ_le) hSn_nn
        have hexp : ((x b - x a) - (hi - lo)) / (B : ℝ) * S (A * B * n) =
            (x b / (B : ℝ)) * S (A * B * n) - (x a / (B : ℝ)) * S (A * B * n) -
            (hi - lo) / (B : ℝ) * S (A * B * n) := by ring
        have hq : (ϑ / 4) * T * S (A * B * n) = (1 / 4 : ℝ) * (ϑ * T * S (A * B * n)) := by ring
        have hθTS_nn : 0 ≤ ϑ * T * S (A * B * n) := by positivity
        linarith only [hR_le, hgb, hga, hdiff_S, hexp, hq, hθTS_nn]
    rcases hfail with hf | hf
    · exact not_le.mpr hf (hgood_any false)
    · exact not_le.mpr hf (hgood_any true)
  -- Step 2: Markov bound on each BadGrid j rc sgn
  have hBad_card : ∀ j ≤ K, ∀ rc sgn : Bool,
      ((BadGrid j rc sgn).card : ℝ) ≤ (4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / u) * E := by
    intro j hj rc sgn
    have hxj0 : 0 ≤ x j := by dsimp only [x]; positivity
    have hxj_le : x j ≤ h := by
      dsimp only [x]
      rw [div_le_iff₀ hK_pos_real]
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
      nlinarith
    have hL2 := hPart1 sgn 0 (x j) true rc le_rfl hxj0 hxj_le
    have hthresh_pos : 0 < ((ϑ / 4) * T * (2 * C2 * u)) ^ 2 := by positivity
    have hmarkov :
        ((BadGrid j rc sgn).card : ℝ) * ((ϑ / 4) * T * (2 * C2 * u)) ^ 2 ≤
          C1 * N * T ^ 2 * u * E := by
      calc ((BadGrid j rc sgn).card : ℝ) * ((ϑ / 4) * T * (2 * C2 * u)) ^ 2
          = ∑ _n ∈ BadGrid j rc sgn, ((ϑ / 4) * T * (2 * C2 * u)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ BadGrid j rc sgn, (Rtarget sgn A B 0 (x j) true rc n - (x j - 0) / (B : ℝ) * S (A * B * n)) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hmem := Finset.mem_filter.mp hn
              have hn_mem := Finset.mem_filter.mp hmem.1
              have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn_mem.1).1; omega
              have hS_ge : 2 * C2 * u ≤ S (A * B * n) :=
                two_C2_mul_uAB_le_S hA hB hAodd hBodd hn_pos hn_mem.2.2
              have h1 : (ϑ / 4) * T * (2 * C2 * u) ≤ (ϑ / 4) * T * S (A * B * n) :=
                mul_le_mul_of_nonneg_left hS_ge (by positivity)
              have h2 : (ϑ / 4) * T * (2 * C2 * u) ≤
                  |Rtarget sgn A B 0 (x j) true rc n - (x j - 0) / (B : ℝ) * S (A * B * n)| :=
                h1.trans hmem.2.le
              have hsq := pow_le_pow_left₀ (by positivity) h2 2
              rwa [sq_abs] at hsq
        _ ≤ ∑ n ∈ NS, (Rtarget sgn A B 0 (x j) true rc n - (x j - 0) / (B : ℝ) * S (A * B * n)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ C1 * N * T ^ 2 * u * E := hL2
    have hdiv := (le_div_iff₀ hthresh_pos).mpr hmarkov
    have hsimp : C1 * N * T ^ 2 * u * E / ((ϑ / 4) * T * (2 * C2 * u)) ^ 2 =
        (4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / u) * E := by
      field_simp [hϑ0.ne', hT_pos.ne', hC2_pos.ne', hu_pos.ne']; ring
    linarith
  -- Step 3: Union bound over 4 * (K + 1) ≤ 40 / ϑ sets
  have hcard_union :
      (Exc.card : ℝ) ≤ ∑ j ∈ Finset.range (K + 1),
        (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
         ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := by
    have hnat : Exc.card ≤ ∑ j ∈ Finset.range (K + 1),
        ((BadGrid j true true).card + (BadGrid j true false).card +
         (BadGrid j false true).card + (BadGrid j false false).card) := by
      calc Exc.card ≤ BigUnion.card := Finset.card_le_card hExc_sub
        _ ≤ ∑ j ∈ Finset.range (K + 1),
              (((BadGrid j true true ∪ BadGrid j true false) ∪
                (BadGrid j false true ∪ BadGrid j false false)).card) := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (K + 1),
              ((BadGrid j true true).card + (BadGrid j true false).card +
               (BadGrid j false true).card + (BadGrid j false false).card) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := Finset.card_union_le (BadGrid j true true ∪ BadGrid j true false)
              (BadGrid j false true ∪ BadGrid j false false)
            have h2 := Finset.card_union_le (BadGrid j true true) (BadGrid j true false)
            have h3 := Finset.card_union_le (BadGrid j false true) (BadGrid j false false)
            omega
    exact_mod_cast hnat
  calc (Exc.card : ℝ)
      ≤ ∑ j ∈ Finset.range (K + 1),
          (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
           ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := hcard_union
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / u) * E)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hBad_card j hjK true true
        have h2 := hBad_card j hjK true false
        have h3 := hBad_card j hjK false true
        have h4 := hBad_card j hjK false false
        linarith
    _ = ((K + 1 : ℕ) : ℝ) * (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / u) * E)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (10 / ϑ) * (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * (N / u) * E)) := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hlog_ge2 : 2 ≤ Real.log (3 * N) := by
          have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h9 : Real.exp 2 ≤ 3 * N := by nlinarith only [he1, he2, Real.exp_pos 1, hN]
          have := Real.log_le_log (Real.exp_pos 2) h9; rwa [Real.log_exp] at this
        have hT4 : 4 ≤ T := (by nlinarith only [hlog_ge2] : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2).trans hT_log
        have hh4 : 4 ≤ h := by
          have hTB : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
          nlinarith only [hT4, hB1, hTB]
        have hE_nn : 0 ≤ E := by
          dsimp only [E]
          have hpsi0_nn : 0 ≤ psi0 := by
            dsimp only [psi0]
            have hlog3h : 1 ≤ Real.log (3 * h) := by
              have h1 : Real.exp 1 ≤ 3 * h := by linarith only [Real.exp_one_lt_d9, hh4]
              have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
            have hll : 0 ≤ Real.log (Real.log (3 * h)) := Real.log_nonneg hlog3h
            refine le_min (by positivity) (le_min (by positivity) (Real.log_nonneg (by linarith only [hh4])))
          exact div_nonneg zero_le_one (Real.log_nonneg (by linarith only [hpsi0_nn]))
        exact mul_le_mul_of_nonneg_right hK1_le (by positivity)
    _ = (160 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * (N / u) * E := by
        field_simp [hϑ0.ne', hC2_pos.ne', hu_pos.ne']; ring

/-! ### 4. Main Assembly Matching the Verbatim Target Statement -/

/-- Full assembly theorem for `Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2`. -/
theorem kc_deviation_small_prime_coefficients_v2_main
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    (by
      classical
      exact
        let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℕ), 0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B → ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) → (A : ℝ) * h ≤ Real.sqrt N → let T := h / (B : ℝ); let u := ((A * B : ℕ) : ℝ) / (Nat.totient (A * B) : ℝ); let psi0 := min (T / (Real.log (3 * N)) ^ 2) (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3)) (Real.log h)); let E := 1 / Real.log (2 + psi0); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ Nat.Coprime n (A * B))); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → (∑ n ∈ NS, ((∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + B * q = n ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤ C * N * T ^ 2 * u * E ∧ (∑ n ∈ NS, ((∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + n = B * q ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤ C * N * T ^ 2 * u * E) ∧ (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (|(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + B * q = n ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n) ∨ |(∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2), if A * p + n = B * q ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧ (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then w p * w q else 0) - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * T * S (A * B * n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / u) * E)) := by
  classical
  obtain ⟨C1, hC1, hP1⟩ := part_i_main hGRH
  let C : ℝ := max C1 (160 * C1 / C2 ^ 2)
  have hC0 : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  have hC1_le : C1 ≤ C := le_max_left _ _
  have hC2_le : 160 * C1 / C2 ^ 2 ≤ C := le_max_right _ _
  refine ⟨C, hC0, fun A B hA hB hAodd hBodd hcopAB N h hN hT_log hAh => ?_⟩
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hu_pos : 0 < uAB A B := uAB_pos hA hB
  have hlog_ge2 : 2 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 2 ≤ 3 * N := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) h9; rwa [Real.log_exp] at this
  have hT4 : 4 ≤ h / (B : ℝ) := by
    have : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [sq_nonneg (Real.log (3 * N) - 2)]
    exact this.trans hT_log
  have hh4 : 4 ≤ h := by
    have : (h / (B : ℝ)) * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hE_nn : 0 ≤ 1 / Real.log (2 +
      min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
        (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
             (Real.log h))) := by
    have hpsi0_nn : 0 ≤ min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
        (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
             (Real.log h)) := by
      refine le_min (by positivity) (le_min ?_ (Real.log_nonneg (by linarith)))
      have hlog3h : 1 ≤ Real.log (3 * h) := by
        have h1 : Real.exp 1 ≤ 3 * h := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
      have hll : 0 ≤ Real.log (Real.log (3 * h)) := Real.log_nonneg hlog3h
      positivity
    exact div_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hEq_minus (lo hi : ℝ) (lc rc : Bool) (n : ℕ) :
      (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2),
        if A * p + B * q = n ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧
          (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then
          (if Nat.Prime p then Real.log (p : ℝ) else 0) * (if Nat.Prime q then Real.log (q : ℝ) else 0) else 0) =
      Rtarget false A B lo hi lc rc n := by
    unfold Rtarget inInterval wPrime
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hEq_plus (lo hi : ℝ) (lc rc : Bool) (n : ℕ) :
      (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2),
        if A * p + n = B * q ∧ ((if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧
          (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)) then
          (if Nat.Prime p then Real.log (p : ℝ) else 0) * (if Nat.Prime q then Real.log (q : ℝ) else 0) else 0) =
      Rtarget true A B lo hi lc rc n := by
    unfold Rtarget inInterval wPrime
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [↓reduceIte]
  have hPart1_AB := hP1 A B hA hB hAodd hBodd hcopAB N h hN hT_log hAh
  constructor
  · intro lo hi lc rc hlo hlohi hhi
    constructor
    · have h1 := hPart1_AB false lo hi lc rc hlo hlohi hhi
      have hsub : (∑ n ∈ NSset A B N, (Rtarget false A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤
          C * N * (h / (B : ℝ)) ^ 2 * uAB A B * (1 / Real.log (2 +
            min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
              (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                   (Real.log h)))) := by
        refine h1.trans ?_
        have hbase : 0 ≤ N * (h / (B : ℝ)) ^ 2 * uAB A B * (1 / Real.log (2 +
            min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
              (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                   (Real.log h)))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hC1_le hbase]
      refine le_trans (le_of_eq ?_) hsub
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hEq_minus]
      rfl
    · have h1 := hPart1_AB true lo hi lc rc hlo hlohi hhi
      have hsub : (∑ n ∈ NSset A B N, (Rtarget true A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)) ^ 2) ≤
          C * N * (h / (B : ℝ)) ^ 2 * uAB A B * (1 / Real.log (2 +
            min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
              (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                   (Real.log h)))) := by
        refine h1.trans ?_
        have hbase : 0 ≤ N * (h / (B : ℝ)) ^ 2 * uAB A B * (1 / Real.log (2 +
            min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
              (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                   (Real.log h)))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hC1_le hbase]
      refine le_trans (le_of_eq ?_) hsub
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hEq_plus]
      rfl
  · intro ϑ hϑ0 hϑ1
    have hP2 := part_ii_from_part_i hC1 hA hB hAodd hBodd hN hT_log hPart1_AB ϑ hϑ0 hϑ1
    have hsub :
        (((NSset A B N).filter (fun n : ℕ =>
          ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
            (|Rtarget false A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * (h / (B : ℝ)) * S (A * B * n) ∨
             |Rtarget true A B lo hi lc rc n - (hi - lo) / (B : ℝ) * S (A * B * n)| > ϑ * (h / (B : ℝ)) * S (A * B * n)))).card : ℝ) ≤
        C * (1 / ϑ ^ 3) * (N / uAB A B) * (1 / Real.log (2 +
          min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
            (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                 (Real.log h)))) := by
      refine hP2.trans ?_
      have hbase : 0 ≤ (1 / ϑ ^ 3) * (N / uAB A B) * (1 / Real.log (2 +
          min ((h / (B : ℝ)) / (Real.log (3 * N)) ^ 2)
            (min (Real.sqrt (h / (B : ℝ)) / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
                 (Real.log h)))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hC2_le hbase]
    exact hsub

end
end KcDeviationSpcV2

import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step1WheelTruncation

/-!
# Shift Correlation Core Definitions, Elementary Wheel Bounds, and Exact `m ∈ ℤ` Extension

Provides:
1. `wPrime`, `wOdd`, `inInterval`, `Rtarget`, `Rw`, `wheelCoeff`, `wheelWeight`.
2. `Rtarget_eq_Rw` and `drop_prime_two_l2`.
3. `VMod_le_four_pow`, `VMod_div_totient_le`, `singular_le_exp_two_mul_totient_ratio`,
   `sum_Icc_singular_sq_le`, `sum_Icc_singular_le`.
4. Exact `m ∈ ℤ` extension identity `sum_NS_Rw_sq_le_diag_offdiag` and even-shift corollary
   `sum_NS_Rw_sq_le_even_shifts` (valid for arbitrary signed `f`).
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset KcDev.SingularWheel

noncomputable section

/-- Prime logarithm weight matching the target statement. -/
def wPrime (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Odd prime logarithm weight (dropping `p = 2`). -/
def wOdd (p : ℕ) : ℝ :=
  if p = 2 then 0 else wPrime p

/-- Endpoint-parameterized interval predicate matching the target statement. -/
def inInterval (lo hi : ℝ) (lc rc : Bool) (p : ℕ) : Prop :=
  (if lc = true then lo ≤ (p : ℝ) else lo < (p : ℝ)) ∧
  (if rc = true then (p : ℝ) ≤ hi else (p : ℝ) < hi)

instance (lo hi : ℝ) (lc rc : Bool) (p : ℕ) : Decidable (inInterval lo hi lc rc p) := by
  unfold inInterval; infer_instance

/-- Target prime-pair count for minus (`sgn = false`: `A*p + B*q = n`) and plus
(`sgn = true`: `A*p + n = B*q`) equations. -/
def Rtarget (sgn : Bool) (A B : ℕ) (lo hi : ℝ) (lc rc : Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (2 * n + 2),
    if (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
    then wPrime p * wPrime q else 0

/-- Weighted 1-sum operator `∑_{p ∈ [0, P], B | n ± A*p} f(p) * wPrime((n ± A*p)/B)`. -/
def Rw (sgn : Bool) (A B P : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 0 P,
    if B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n) then
      f p * wPrime ((if sgn then n + A * p else n - A * p) / B)
    else 0

/-- Wheel normalization constant `(B / φ(B)) * (VMod z B / φ(VMod z B))`. -/
def wheelCoeff (z B : ℕ) : ℝ :=
  ((B : ℝ) / (B.totient : ℝ)) * ((VMod z B : ℝ) / ((VMod z B).totient : ℝ))

/-- Wheel indicator weight on `p` coprime to `VMod z B`. -/
def wheelWeight (z B p : ℕ) : ℝ :=
  if Nat.Coprime p (VMod z B) then wheelCoeff z B else 0

lemma wPrime_nonneg (p : ℕ) : 0 ≤ wPrime p := by
  unfold wPrime
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

lemma wOdd_nonneg (p : ℕ) : 0 ≤ wOdd p := by
  unfold wOdd
  split_ifs
  · exact le_rfl
  · exact wPrime_nonneg p

lemma wOdd_le_wPrime (p : ℕ) : wOdd p ≤ wPrime p := by
  unfold wOdd
  split_ifs
  · exact wPrime_nonneg p
  · exact le_rfl

lemma wOdd_even_eq_zero {p : ℕ} (hp : Even p) : wOdd p = 0 := by
  unfold wOdd wPrime
  by_cases h2 : p = 2
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    split_ifs with hpr
    · exfalso
      obtain ⟨k, hk⟩ := hp
      have h2p : 2 ∣ p := ⟨k, by omega⟩
      rcases hpr.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
    · rfl

lemma wPrime_le_log {p : ℕ} {X : ℝ} (hX : 1 ≤ X) (hp : (p : ℝ) ≤ X) :
    wPrime p ≤ Real.log X := by
  unfold wPrime
  split_ifs with hpr
  · exact Real.log_le_log (by exact_mod_cast hpr.pos) hp
  · exact Real.log_nonneg hX

lemma wheelCoeff_pos {z B : ℕ} (hB : 0 < B) : 0 < wheelCoeff z B := by
  unfold wheelCoeff
  have hV := VMod_pos z B
  exact mul_pos
    (div_pos (by exact_mod_cast hB) (by exact_mod_cast Nat.totient_pos.mpr hB))
    (div_pos (by exact_mod_cast hV) (by exact_mod_cast Nat.totient_pos.mpr hV))

lemma wheelWeight_nonneg {z B : ℕ} (hB : 0 < B) (p : ℕ) : 0 ≤ wheelWeight z B p := by
  unfold wheelWeight
  split_ifs
  · exact (wheelCoeff_pos hB).le
  · exact le_rfl

lemma wheelWeight_even_eq_zero {z B p : ℕ} (hz : 2 ≤ z) (hBodd : Odd B) (hp : Even p) :
    wheelWeight z B p = 0 := by
  unfold wheelWeight
  have h2V : 2 ∣ VMod z B := two_dvd_VMod hz hBodd
  have hnot : ¬ Nat.Coprime p (VMod z B) := by
    intro hcop
    obtain ⟨k, hk⟩ := hp
    have h2p : 2 ∣ p := ⟨k, by omega⟩
    have h2g : 2 ∣ Nat.gcd p (VMod z B) := Nat.dvd_gcd h2p h2V
    rw [hcop.gcd_eq_one] at h2g
    omega
  simp [hnot]

lemma Rw_add (sgn : Bool) (A B P : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    Rw sgn A B P (fun p => f p + g p) n = Rw sgn A B P f n + Rw sgn A B P g n := by
  unfold Rw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; ring
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]

lemma Rw_sub (sgn : Bool) (A B P : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    Rw sgn A B P (fun p => f p - g p) n = Rw sgn A B P f n - Rw sgn A B P g n := by
  unfold Rw
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; ring
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_zero]

lemma Rw_le_of_le {sgn : Bool} {A B P : ℕ} {f g : ℕ → ℝ} (hfg : ∀ p ∈ Finset.Icc 0 P, f p ≤ g p)
    (n : ℕ) : Rw sgn A B P f n ≤ Rw sgn A B P g n := by
  unfold Rw
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact mul_le_mul_of_nonneg_right (hfg p hp) (wPrime_nonneg _)
  · rw [ite_eq_right hc, ite_eq_right hc]

lemma abs_Rw_le (sgn : Bool) (A B P : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    |Rw sgn A B P f n| ≤ Rw sgn A B P (fun p => |f p|) n := by
  unfold Rw
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  by_cases hc : B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n)
  · rw [ite_eq_left hc, ite_eq_left hc, abs_mul, abs_of_nonneg (wPrime_nonneg _)]
  · rw [ite_eq_right hc, ite_eq_right hc, abs_zero]

/-- Exact identification of `Rtarget` with `Rw` for every `n ∈ NSset A B N`. -/
lemma Rtarget_eq_Rw {sgn : Bool} {A B : ℕ} {N h lo hi : ℝ} {lc rc : Bool}
    (hA : 0 < A) (hB : 0 < B) (hN : 3 ≤ N) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ h)
    (hAh : (A : ℝ) * h ≤ Real.sqrt N) {n : ℕ} (hn : n ∈ NSset A B N) :
    Rtarget sgn A B lo hi lc rc n =
      Rw sgn A B (Nat.floor h) (fun p => if inInterval lo hi lc rc p then wPrime p else 0) n := by
  have hh0 : 0 ≤ h := by linarith
  have hN0 : 0 < N := by linarith
  have hn_gt : N < (n : ℝ) := by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have h2 : (Nat.floor N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one N]
  have hsqrtN_lt : Real.sqrt N < N := by
    calc Real.sqrt N < Real.sqrt (N ^ 2) := Real.sqrt_lt_sqrt hN0.le (by nlinarith)
      _ = N := Real.sqrt_sq hN0.le
  have hAh_lt_n : (A : ℝ) * h < (n : ℝ) := by linarith
  have hP_le_n : Nat.floor h ≤ n := by
    have h1 : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hh0
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have h2 : (Nat.floor h : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast h2.le
  unfold Rtarget Rw
  have hinner (p : ℕ) (hp : p ≤ Nat.floor h) :
      (∑ q ∈ Finset.range (2 * n + 2),
        if (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
        then wPrime p * wPrime q else 0) =
      if B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n) then
        (if inInterval lo hi lc rc p then wPrime p else 0) *
          wPrime ((if sgn then n + A * p else n - A * p) / B)
      else 0 := by
    have hAp_lt_n : A * p < n := by
      have h1 : (p : ℝ) ≤ h := (Nat.cast_le.mpr hp).trans (Nat.floor_le hh0)
      have h2 : ((A * p : ℕ) : ℝ) < (n : ℝ) := by
        rw [Nat.cast_mul]; nlinarith [show (0 : ℝ) < A by exact_mod_cast hA]
      exact_mod_cast h2
    have hAp_le_n : A * p ≤ n := hAp_lt_n.le
    set M : ℕ := if sgn then n + A * p else n - A * p
    have hM_le : M ≤ 2 * n := by
      dsimp only [M]; cases sgn <;> simp <;> omega
    by_cases hI : inInterval lo hi lc rc p
    · by_cases hdvd : B ∣ M
      · have hq0_mem : M / B ∈ Finset.range (2 * n + 2) := by
          rw [Finset.mem_range]
          have : M / B ≤ M := Nat.div_le_self M B
          omega
        have hcond_iff (q : ℕ) :
            ((if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p) ↔
            q = M / B := by
          constructor
          · rintro ⟨heq, _⟩
            have hBq : B * q = M := by
              dsimp only [M] at *
              cases sgn <;> simp at heq ⊢ <;> omega
            have hdiv : M / B = q := by rw [← hBq, Nat.mul_div_cancel_left q hB]
            exact hdiv.symm
          · rintro rfl
            refine ⟨?_, hI⟩
            have hBM : B * (M / B) = M := Nat.mul_div_cancel' hdvd
            dsimp only [M] at hBM ⊢
            cases sgn <;> simp at hBM ⊢ <;> omega
        have hsum_eq :
            (∑ q ∈ Finset.range (2 * n + 2),
              if (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
              then wPrime p * wPrime q else 0) =
            ∑ q ∈ Finset.range (2 * n + 2), if q = M / B then wPrime p * wPrime q else 0 :=
          Finset.sum_congr rfl fun q _ => by simp only [hcond_iff q]
        rw [hsum_eq, Finset.sum_ite_eq' _ _ (fun q => wPrime p * wPrime q), ite_eq_left hq0_mem]
        have hcond_r : B ∣ M ∧ (if sgn then True else A * p ≤ n) := by
          refine ⟨hdvd, ?_⟩; cases sgn <;> simp [hAp_le_n]
        simp only [M] at hcond_r ⊢
        rw [ite_eq_left hcond_r, ite_eq_left hI]
      · have hzero : ∀ q ∈ Finset.range (2 * n + 2),
            (if (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
            then wPrime p * wPrime q else 0) = 0 := by
          intro q _
          by_cases h : (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
          · exfalso; apply hdvd
            refine ⟨q, ?_⟩
            dsimp only [M]; cases sgn <;> simp at h ⊢ <;> omega
          · rw [ite_eq_right h]
        rw [Finset.sum_eq_zero hzero]
        have hnot : ¬ (B ∣ M ∧ (if sgn then True else A * p ≤ n)) := fun hc => hdvd hc.1
        simp only [M] at hnot ⊢
        rw [ite_eq_right hnot]
    · simp only [hI, and_false, ↓reduceIte, Finset.sum_const_zero, zero_mul, ite_self]
  have houter_zero : ∀ p ∈ Finset.range (n + 1), p ∉ Finset.Icc 0 (Nat.floor h) →
      (∑ q ∈ Finset.range (2 * n + 2),
        if (if sgn then A * p + n = B * q else A * p + B * q = n) ∧ inInterval lo hi lc rc p
        then wPrime p * wPrime q else 0) = 0 := by
    intro p _ hpnot
    have hgt : Nat.floor h < p := by
      simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hpnot; exact hpnot
    have hpgt_h : h < (p : ℝ) := by
      have h1 : (Nat.floor h : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one h]
    have hnotI : ¬ inInterval lo hi lc rc p := by
      unfold inInterval; intro ⟨_, h2⟩
      cases rc <;> simp at h2 <;> linarith
    simp [hnotI]
  have hsub : Finset.Icc 0 (Nat.floor h) ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub houter_zero]
  refine Finset.sum_congr rfl fun p hp => hinner p (Finset.mem_Icc.mp hp).2

/-- Dropping the single prime `p = 2` changes `Rw` in `L^2` by at most `2 * N * (log (3 N))^2`. -/
lemma drop_prime_two_l2 {sgn : Bool} {A B P : ℕ} {N : ℝ} {f : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hN : 3 ≤ N) (hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N)
    (hf_supp : ∀ p, p ≠ 2 → f p = 0) (hf2 : |f 2| ≤ Real.log 2) :
    (∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2) ≤ 2 * N * (Real.log (3 * N)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at this
  have hpt (n : ℕ) (hn : n ∈ NSset A B N) : (Rw sgn A B P f n) ^ 2 ≤ (Real.log (3 * N)) ^ 2 := by
    have h1 : |Rw sgn A B P f n| ≤ Real.log (3 * N) := by
      refine (abs_Rw_le sgn A B P f n).trans ?_
      unfold Rw
      by_cases h2P : 2 ∈ Finset.Icc 0 P
      · rw [Finset.sum_eq_single 2]
        · by_cases hc : B ∣ (if sgn then n + A * 2 else n - A * 2) ∧ (if sgn then True else A * 2 ≤ n)
          · rw [ite_eq_left hc]
            have hq_le : (((if sgn then n + A * 2 else n - A * 2) / B : ℕ) : ℝ) ≤ 3 * N := by
              have hn_le : (n : ℝ) ≤ 2 * N := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
                exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
              have hA2_le : ((A * 2 : ℕ) : ℝ) ≤ N := by
                have h2leP : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h2P).2
                have hsq : Real.sqrt N ≤ N := by
                  calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                    _ = N := Real.sqrt_sq hN0.le
                have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
                have h1' : (A : ℝ) * 2 ≤ (A : ℝ) * (P : ℝ) := mul_le_mul_of_nonneg_left h2leP hA0.le
                rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
              have hdiv_le : ((if sgn then n + A * 2 else n - A * 2) / B : ℕ) ≤
                  (if sgn then n + A * 2 else n - A * 2) := Nat.div_le_self _ _
              refine (Nat.cast_le.mpr hdiv_le).trans ?_
              cases sgn
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact (Nat.cast_le.mpr (Nat.sub_le n (A * 2))).trans (by linarith)
              · simp only [↓reduceIte, Nat.cast_add]; linarith
            have hwq : wPrime ((if sgn then n + A * 2 else n - A * 2) / B) ≤ Real.log (3 * N) :=
              wPrime_le_log (by linarith) hq_le
            have hf2_1 : |f 2| ≤ 1 := hf2.trans hlog2
            dsimp only
            calc |f 2| * wPrime ((if sgn then n + A * 2 else n - A * 2) / B)
                ≤ 1 * Real.log (3 * N) := mul_le_mul hf2_1 hwq (wPrime_nonneg _) zero_le_one
              _ = Real.log (3 * N) := one_mul _
          · rw [ite_eq_right hc]; exact Real.log_nonneg (by linarith)
        · intro p _ hp2; simp [hf_supp p hp2]
        · intro h; exact absurd h2P h
      · rw [Finset.sum_eq_zero fun p hp => by
          have hp2 : p ≠ 2 := fun h => h2P (h ▸ hp)
          simp [hf_supp p hp2]]
        exact Real.log_nonneg (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at hsq
  have hcard : ((NSset A B N).card : ℝ) ≤ 2 * N := by
    have hsub : NSset A B N ⊆ Finset.Icc 1 (Nat.floor (2 * N)) := fun n hn => by
      simp only [NSset, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, hn.1.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
  calc ∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2
      ≤ ∑ _n ∈ NSset A B N, (Real.log (3 * N)) ^ 2 := Finset.sum_le_sum hpt
    _ = ((NSset A B N).card : ℝ) * (Real.log (3 * N)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * N * (Real.log (3 * N)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-! ### Elementary Wheel and Singular Series Bounds -/

/-- `VMod z B ≤ 4 ^ z` via `VMod z B ∣ primorial z` and `primorial_le_four_pow`. -/
lemma VMod_le_four_pow (z B : ℕ) : VMod z B ≤ 4 ^ z := by
  have hdvd : VMod z B ∣ primorial z := by
    unfold VMod primorial
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have h1 := Nat.mem_primesLE.mp hp.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1.2⟩
  exact (Nat.le_of_dvd (primorial_pos z) hdvd).trans (primorial_le_four_pow z)

/-- Telescoping bound `VMod z B / φ(VMod z B) ≤ z` for `2 ≤ z`. -/
lemma VMod_div_totient_le {z B : ℕ} (hz : 2 ≤ z) :
    (VMod z B : ℝ) / ((VMod z B).totient : ℝ) ≤ (z : ℝ) := by
  have hpf : (VMod z B).primeFactors = z.primesLE.filter (fun p => ¬ p ∣ B) :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  rw [nat_div_totient_eq_prod (VMod_pos z B), hpf]
  have hsub : z.primesLE.filter (fun p => ¬ p ∣ B) ⊆ Finset.Icc 2 z := by
    intro p hp
    have h1 := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨h1.2.two_le, h1.1⟩
  have htel (m : ℕ) (hm : 2 ≤ m) :
      (∏ n ∈ Finset.Icc 2 m, (n : ℝ) / ((n : ℝ) - 1)) = (m : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have : Finset.Icc 2 2 = {2} := by decide
      rw [this, Finset.prod_singleton]; norm_num
    | succ k hk ih =>
      have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hI, Finset.prod_insert hnot, ih]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      push_cast; field_simp [hk0]; ring
  calc ∏ p ∈ z.primesLE.filter (fun p => ¬ p ∣ B), (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ n ∈ Finset.Icc 2 z, (n : ℝ) / ((n : ℝ) - 1) := by
        rw [← Finset.prod_sdiff hsub]
        have hge : 1 ≤ ∏ n ∈ Finset.Icc 2 z \ z.primesLE.filter (fun p => ¬ p ∣ B),
            (n : ℝ) / ((n : ℝ) - 1) := by
          refine one_le_prod_real _ _ fun n hn => ?_
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
          rw [one_le_div (by linarith)]; linarith
        have hnn : 0 ≤ ∏ p ∈ z.primesLE.filter (fun p => ¬ p ∣ B), (p : ℝ) / ((p : ℝ) - 1) :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
            exact div_nonneg (by linarith) (by linarith)
        nlinarith
    _ = (z : ℝ) := htel z hz

/-- `CentralSelberg.singular m ≤ Real.exp 2 * (m / φ(m))` for every `m ≥ 1`. -/
lemma singular_le_exp_two_mul_totient_ratio {m : ℕ} (hm : 1 ≤ m) :
    CentralSelberg.singular m ≤ Real.exp 2 * ((m : ℝ) / (m.totient : ℝ)) := by
  rw [nat_div_totient_eq_prod hm]
  have hsub : m.primeFactors.filter (fun p => 2 < p) ⊆ m.primeFactors := Finset.filter_subset _ _
  have hfactor : CentralSelberg.singular m =
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)) := by
    unfold CentralSelberg.singular
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith),
      (show (p : ℝ) - 2 ≠ 0 by linarith)]
    ring
  rw [hfactor]
  have hprod_le_tot :
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [← Finset.prod_sdiff hsub]
    have hge : 1 ≤ ∏ p ∈ m.primeFactors \ m.primeFactors.filter (fun p => 2 < p),
        (p : ℝ) / ((p : ℝ) - 1) := by
      refine one_le_prod_real _ _ fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
      rw [one_le_div (by linarith)]; linarith
    have hnn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hconv_le_exp :
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤
      Real.exp 2 := by
    have h1 : ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤
        ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 2))) :=
      Finset.prod_le_prod₀ (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
        have h0 : 0 ≤ (p : ℝ) * ((p : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
        linarith [div_nonneg zero_le_one h0])
        fun p _ => by linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 2)))]
    rw [← Real.exp_sum] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hsubM : m.primeFactors.filter (fun p => 2 < p) ⊆ Finset.Icc 3 (max m 3) := by
      intro p hp
      have hpm := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hpm (le_max_left _ _)⟩
    have htel (K : ℕ) (hK : 3 ≤ K) :
        (∑ n ∈ Finset.Icc 3 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2))) ≤ 2 := by
      have hterm (n : ℕ) (hn : n ∈ Finset.Icc 3 K) :
          (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) ≤
          1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have h1 : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
          field_simp [(show (n : ℝ) - 2 ≠ 0 by linarith), (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
        have hpos1 : (0 : ℝ) < ((n : ℝ) - 2) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        have hpos2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 2) := mul_pos (by linarith) (by linarith)
        rw [h1, one_div_le_one_div hpos2 hpos1]
        nlinarith
      have hsum_tel : ∀ M : ℕ, 3 ≤ M →
          (∑ n ∈ Finset.Icc 3 M, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) = 1 - 1 / ((M : ℝ) - 1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have : Finset.Icc 3 3 = {3} := by decide
          rw [this, Finset.sum_singleton]; norm_num
        | succ k hk ih =>
          have hI : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 3 k := by simp
          rw [hI, Finset.sum_insert hnot, ih]
          push_cast; ring
      calc ∑ n ∈ Finset.Icc 3 K, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2))
          ≤ ∑ n ∈ Finset.Icc 3 K, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := Finset.sum_le_sum hterm
        _ = 1 - 1 / ((K : ℝ) - 1) := hsum_tel K hK
        _ ≤ 2 := by
            have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (K : ℝ) - 1 by linarith)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun n hn _ => by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))).trans
      (htel (max m 3) (le_max_right _ _))
  have hprod_nn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      exact div_nonneg (by linarith) (by linarith)
  exact mul_le_mul hconv_le_exp hprod_le_tot hprod_nn (Real.exp_pos 2).le

lemma sum_Icc_singular_sq_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 2) ≤ Real.exp 90 * (K : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 4 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := CentralSelberg.singular_one_le k
        have h2 : (CentralSelberg.singular k) ^ 2 ≥ 1 := by nlinarith
        nlinarith [show (CentralSelberg.singular k) ^ 4 = ((CentralSelberg.singular k) ^ 2) ^ 2 by ring]
    _ ≤ Real.exp 90 * (K : ℝ) := sum_Icc_singular_pow_four_le K

lemma sum_Icc_singular_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, CentralSelberg.singular k) ≤ Real.exp 90 * (K : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 K, CentralSelberg.singular k
      ≤ ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := CentralSelberg.singular_one_le k
        nlinarith
    _ ≤ Real.exp 90 * (K : ℝ) := sum_Icc_singular_sq_le K

/-! ### Exact `m ∈ ℤ` Extension Identity -/

private def shiftZ (sgn : Bool) (A B r p : ℕ) : ℤ :=
  if sgn then ((r : ℤ) + (A : ℤ) * (p : ℤ)) / (B : ℤ)
  else ((r : ℤ) - (A : ℤ) * (p : ℤ)) / (B : ℤ)

private def numZ (sgn : Bool) (A r p : ℕ) : ℤ :=
  if sgn then (r : ℤ) + (A : ℤ) * (p : ℤ) else (r : ℤ) - (A : ℤ) * (p : ℤ)

set_option maxHeartbeats 800000 in
/-- Exact `m ∈ ℤ` extension inequality for `∑_{n ∈ NS} (Rw sgn A B P f n)^2`,
valid for arbitrary (possibly signed) `f : ℕ → ℝ`. -/
theorem sum_NS_Rw_sq_le_diag_offdiag {sgn : Bool} {A B P : ℕ} {N : ℝ} {f : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hcopAB : Nat.Coprime A B) (hN : 3 ≤ N)
    (hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N) :
    let Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
    (∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2) ≤
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) +
      2 * ∑ k ∈ Finset.Icc 1 (P / B),
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) := by
  intro Qmax
  have hN0 : 0 < N := by linarith
  have hBZ : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hAPZ : (0 : ℤ) ≤ (A : ℤ) * (P : ℤ) := by positivity
  let Rset : Finset ℕ := (Finset.range B).filter (fun r => Nat.Coprime r B)
  let Mext : ℤ := (Qmax : ℤ) + (A : ℤ) * (P : ℤ) + 2
  let Mset : Finset ℤ := Finset.Icc (-Mext) Mext
  let Lq : ℤ → ℝ := fun q => if 1 ≤ q ∧ q ≤ (Qmax : ℤ) then wPrime q.toNat else 0
  let G : ℕ → ℤ → ℝ := fun r m =>
    ∑ p ∈ Finset.Icc 0 P,
      if (B : ℤ) ∣ numZ sgn A r p then f p * Lq (m + shiftZ sgn A B r p) else 0
  -- Step 1: Bound ∑_{n ∈ NS} (Rw n)^2 ≤ ∑_{r ∈ Rset} ∑_{m ∈ Mset} (G r m)^2
  have hNS_le_G :
      (∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2) ≤
      ∑ r ∈ Rset, ∑ m ∈ Mset, (G r m) ^ 2 := by
    rw [← Finset.sum_product']
    have hmap : ∀ n ∈ NSset A B N, (n % B, ((n / B : ℕ) : ℤ)) ∈ Rset ×ˢ Mset := by
      intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hn_le : (n : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).2).trans (Nat.floor_le (by linarith))
      have hr_cop : Nat.Coprime (n % B) B := by
        have hcopB : Nat.Coprime B n := ((Nat.coprime_mul_iff_right.mp hmem.2.2).2).symm
        rw [Nat.coprime_iff_gcd_eq_one] at hcopB ⊢
        rw [← Nat.gcd_rec B n]; exact hcopB
      have hr_mem : n % B ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hB), hr_cop⟩
      have hdiv_le_Q : (n / B : ℕ) ≤ Qmax := by
        have h1 : ((n / B : ℕ) : ℝ) ≤ 3 * N / (B : ℝ) :=
          Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast hB.le))
        have h2 : n / B ≤ Nat.floor (3 * N / (B : ℝ)) := (Nat.le_floor_iff (by positivity)).mpr h1
        omega
      have hdiv0 : (0 : ℤ) ≤ ((n / B : ℕ) : ℤ) := Nat.cast_nonneg _
      have hdivZ : ((n / B : ℕ) : ℤ) ≤ (Qmax : ℤ) := by exact_mod_cast hdiv_le_Q
      have hm_mem : ((n / B : ℕ) : ℤ) ∈ Mset := by
        rw [Finset.mem_Icc]; dsimp only [Mext]; constructor <;> omega
      exact Finset.mem_product.mpr ⟨hr_mem, hm_mem⟩
    have hinj : Set.InjOn (fun n : ℕ => (n % B, ((n / B : ℕ) : ℤ))) (NSset A B N : Set ℕ) := by
      intro n1 _ n2 _ heq
      have h1 : n1 % B = n2 % B := congrArg Prod.fst heq
      have h2 : n1 / B = n2 / B := Int.ofNat.inj (congrArg Prod.snd heq)
      rw [← Nat.div_add_mod n1 B, ← Nat.div_add_mod n2 B, h1, h2]
    have heq_val : ∀ n ∈ NSset A B N, Rw sgn A B P f n = G (n % B) ((n / B : ℕ) : ℤ) := by
      intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hn_gt : N < (n : ℝ) := by
        have h1 := (Finset.mem_Icc.mp hmem.1).1
        have h2 : (Nat.floor N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one N]
      have hn_le : (n : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).2).trans (Nat.floor_le (by linarith))
      have hsqrtN_lt : Real.sqrt N < N := by
        calc Real.sqrt N < Real.sqrt (N ^ 2) := Real.sqrt_lt_sqrt hN0.le (by nlinarith)
          _ = N := Real.sqrt_sq hN0.le
      unfold Rw G
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : p ≤ P := (Finset.mem_Icc.mp hp).2
      have hAp_lt_n : A * p < n := by
        have h1 : ((A * p : ℕ) : ℝ) ≤ Real.sqrt N := by
          rw [Nat.cast_mul]
          exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpP) (Nat.cast_nonneg A)).trans hAP
        exact_mod_cast (lt_trans (lt_of_le_of_lt h1 hsqrtN_lt) hn_gt)
      have hn_decomp : (n : ℤ) = (B : ℤ) * ((n / B : ℕ) : ℤ) + ((n % B : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n B).symm
      set Mnat : ℕ := if sgn then n + A * p else n - A * p
      have hMnat_eq : (Mnat : ℤ) = (B : ℤ) * ((n / B : ℕ) : ℤ) + numZ sgn A (n % B) p := by
        dsimp only [Mnat, numZ]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.cast_sub hAp_lt_n.le, Nat.cast_mul, hn_decomp]; ring
        · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, hn_decomp]; ring
      have hdvd_iff : (B ∣ Mnat ∧ (if sgn then True else A * p ≤ n)) ↔
          (B : ℤ) ∣ numZ sgn A (n % B) p := by
        have h2 : if sgn then True else A * p ≤ n := by cases sgn <;> simp [hAp_lt_n.le]
        simp only [h2, and_true]
        rw [← Int.ofNat_dvd, hMnat_eq, dvd_add_right (dvd_mul_right (B : ℤ) _)]
      by_cases hcond : (B : ℤ) ∣ numZ sgn A (n % B) p
      · have hcondL : B ∣ Mnat ∧ (if sgn then True else A * p ≤ n) := hdvd_iff.mpr hcond
        change (if B ∣ Mnat ∧ (if sgn then True else A * p ≤ n) then f p * wPrime (Mnat / B) else 0) = _
        rw [ite_eq_left hcondL, ite_eq_left hcond]
        congr 1
        have hshift_mul : (B : ℤ) * shiftZ sgn A B (n % B) p = numZ sgn A (n % B) p := by
          unfold shiftZ numZ at hcond ⊢
          cases sgn <;> simp at hcond ⊢ <;> exact Int.mul_ediv_cancel' hcond
        have hq_eq : (((Mnat / B : ℕ) : ℤ)) = ((n / B : ℕ) : ℤ) + shiftZ sgn A B (n % B) p := by
          have h1 : (B : ℤ) * ((Mnat / B : ℕ) : ℤ) = (Mnat : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hcondL.1
          have h2 : (B : ℤ) * (((n / B : ℕ) : ℤ) + shiftZ sgn A B (n % B) p) = (Mnat : ℤ) := by
            rw [mul_add, hshift_mul, hMnat_eq]
          exact Int.eq_of_mul_eq_mul_left hBZ.ne' (h1.trans h2.symm)
        have hMnat_pos : 0 < Mnat := by dsimp only [Mnat]; cases sgn <;> simp <;> omega
        have hq_pos : 1 ≤ Mnat / B := Nat.div_pos (Nat.le_of_dvd hMnat_pos hcondL.1) hB
        have hq_le : Mnat / B ≤ Qmax := by
          have hMnat_le3N : (Mnat : ℝ) ≤ 3 * N := by
            dsimp only [Mnat]
            have hAp_le_N : ((A * p : ℕ) : ℝ) ≤ N := by
              have h1 : ((A * p : ℕ) : ℝ) ≤ Real.sqrt N := by
                rw [Nat.cast_mul]
                exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpP) (Nat.cast_nonneg A)).trans hAP
              linarith
            cases sgn
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (Nat.cast_le.mpr (Nat.sub_le n (A * p))).trans (by linarith)
            · simp only [↓reduceIte, Nat.cast_add]; linarith
          have h1 : ((Mnat / B : ℕ) : ℝ) ≤ 3 * N / (B : ℝ) :=
            Nat.cast_div_le.trans (div_le_div_of_nonneg_right hMnat_le3N (by exact_mod_cast hB.le))
          have h2 : Mnat / B ≤ Nat.floor (3 * N / (B : ℝ)) := (Nat.le_floor_iff (by positivity)).mpr h1
          omega
        have hq_range : 1 ≤ ((Mnat / B : ℕ) : ℤ) ∧ ((Mnat / B : ℕ) : ℤ) ≤ (Qmax : ℤ) :=
          ⟨by exact_mod_cast hq_pos, by exact_mod_cast hq_le⟩
        dsimp only [Lq]
        rw [← hq_eq, ite_eq_left hq_range, Int.toNat_natCast]
      · have hcondL : ¬ (B ∣ Mnat ∧ (if sgn then True else A * p ≤ n)) := fun h => hcond (hdvd_iff.mp h)
        change (if B ∣ Mnat ∧ (if sgn then True else A * p ≤ n) then f p * wPrime (Mnat / B) else 0) = _
        rw [ite_eq_right hcondL, ite_eq_right hcond]
    calc ∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2
        = ∑ n ∈ NSset A B N, (G (n % B) ((n / B : ℕ) : ℤ)) ^ 2 :=
          Finset.sum_congr rfl fun n hn => by rw [heq_val n hn]
      _ = ∑ x ∈ (NSset A B N).image (fun n => (n % B, ((n / B : ℕ) : ℤ))), (G x.1 x.2) ^ 2 :=
          (Finset.sum_image (f := fun x : ℕ × ℤ => (G x.1 x.2) ^ 2) hinj).symm
      _ ≤ ∑ x ∈ Rset ×ˢ Mset, (G x.1 x.2) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro x hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
          exact hmap n hn
  -- Step 2: Expand ∑_{r ∈ Rset} ∑_{m ∈ Mset} (G r m)^2 exactly
  have hexpand :
      (∑ r ∈ Rset, ∑ m ∈ Mset, (G r m) ^ 2) =
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) +
      2 * ∑ k ∈ Finset.Icc 1 (P / B),
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) := by
    have hshift_abs : ∀ r ∈ Rset, ∀ p ∈ Finset.Icc 0 P, |shiftZ sgn A B r p| ≤ (A : ℤ) * (P : ℤ) + 1 := by
      intro r hr p hp
      have hrB : r < B := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hpP : p ≤ P := (Finset.mem_Icc.mp hp).2
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      have hB1 : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
      have hAp_le : (A : ℤ) * (p : ℤ) ≤ (A : ℤ) * (P : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hpP) (by positivity)
      have hAp0 : (0 : ℤ) ≤ (A : ℤ) * (p : ℤ) := by positivity
      have hrlt : (r : ℤ) < (B : ℤ) := by exact_mod_cast hrB
      unfold shiftZ
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]
        have hlo : -((A : ℤ) * (P : ℤ) + 1) * (B : ℤ) ≤ (r : ℤ) - (A : ℤ) * (p : ℤ) := by nlinarith
        have hhi : (r : ℤ) - (A : ℤ) * (p : ℤ) < ((A : ℤ) * (P : ℤ) + 2) * (B : ℤ) := by nlinarith
        constructor
        · exact (Int.le_ediv_iff_mul_le hBZ).mpr (by linarith)
        · have := (Int.ediv_lt_iff_lt_mul hBZ).mpr hhi; omega
      · simp only [↓reduceIte]
        rw [abs_le]
        have hlo : 0 ≤ ((r : ℤ) + (A : ℤ) * (p : ℤ)) / (B : ℤ) := Int.ediv_nonneg (by positivity) hBZ.le
        have hhi : (r : ℤ) + (A : ℤ) * (p : ℤ) < ((A : ℤ) * (P : ℤ) + 2) * (B : ℤ) := by nlinarith
        have hlt := (Int.ediv_lt_iff_lt_mul hBZ).mpr hhi
        omega
    have hm_sum (s1 s2 : ℤ) (d : ℕ) (hs1 : |s1| ≤ (A : ℤ) * (P : ℤ) + 1)
        (hs2 : |s2| ≤ (A : ℤ) * (P : ℤ) + 1) (hdiff : s2 - s1 = (d : ℤ) ∨ s1 - s2 = (d : ℤ)) :
        (∑ m ∈ Mset, Lq (m + s1) * Lq (m + s2)) =
          ∑ q ∈ Finset.Icc 1 (Qmax - d), wPrime q * wPrime (q + d) := by
      suffices hgen : ∀ s0 : ℤ, |s0| ≤ (A : ℤ) * (P : ℤ) + 1 →
          (∑ m ∈ Mset, Lq (m + s0) * Lq (m + s0 + (d : ℤ))) =
            ∑ q ∈ Finset.Icc 1 (Qmax - d), wPrime q * wPrime (q + d) by
        rcases hdiff with h | h
        · have : ∀ m : ℤ, m + s2 = m + s1 + (d : ℤ) := fun m => by omega
          simp_rw [this]; exact hgen s1 hs1
        · have : ∀ m : ℤ, m + s1 = m + s2 + (d : ℤ) := fun m => by omega
          simp_rw [this, mul_comm (Lq (_ + (d : ℤ)))]; exact hgen s2 hs2
      intro s0 hs0
      have hsub_supp : ∀ m ∈ Mset, m ∉ (Finset.Icc 1 (Qmax - d)).image (fun q : ℕ => (q : ℤ) - s0) →
          Lq (m + s0) * Lq (m + s0 + (d : ℤ)) = 0 := by
        intro m _ hmnot
        dsimp only [Lq]
        by_cases h1 : 1 ≤ m + s0 ∧ m + s0 ≤ (Qmax : ℤ)
        · by_cases h2 : 1 ≤ m + s0 + (d : ℤ) ∧ m + s0 + (d : ℤ) ≤ (Qmax : ℤ)
          · exfalso; apply hmnot
            rw [Finset.mem_image]
            refine ⟨(m + s0).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · simp [h2]
        · simp [h1]
      have hsub_M : (Finset.Icc 1 (Qmax - d)).image (fun q : ℕ => (q : ℤ) - s0) ⊆ Mset := by
        intro m hm
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
        have hqI := Finset.mem_Icc.mp hq
        rw [abs_le] at hs0
        rw [Finset.mem_Icc]; dsimp only [Mext]; omega
      have hinj_q : Set.InjOn (fun q : ℕ => (q : ℤ) - s0) (Finset.Icc 1 (Qmax - d) : Set ℕ) := by
        intro q1 _ q2 _ heq; dsimp only at heq; omega
      rw [← Finset.sum_subset hsub_M hsub_supp, Finset.sum_image hinj_q]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqI := Finset.mem_Icc.mp hq
      dsimp only [Lq]
      have hq1 : 1 ≤ (q : ℤ) - s0 + s0 ∧ (q : ℤ) - s0 + s0 ≤ (Qmax : ℤ) := by omega
      have hq2 : 1 ≤ (q : ℤ) - s0 + s0 + (d : ℤ) ∧ (q : ℤ) - s0 + s0 + (d : ℤ) ≤ (Qmax : ℤ) := by omega
      rw [ite_eq_left hq1, ite_eq_left hq2]
      have he1 : ((q : ℤ) - s0 + s0).toNat = q := by omega
      have he2 : ((q : ℤ) - s0 + s0 + (d : ℤ)).toNat = q + d := by omega
      rw [he1, he2]
    have hr_pair (p1 p2 : ℕ) (hp1 : p1 ∈ Finset.Icc 0 P) (hp2 : p2 ∈ Finset.Icc 0 P) :
        (∑ r ∈ Rset, if (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2 then
          f p1 * f p2 * (∑ m ∈ Mset, Lq (m + shiftZ sgn A B r p1) * Lq (m + shiftZ sgn A B r p2))
        else 0) =
        if Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ)) then
          f p1 * f p2 * (∑ q ∈ Finset.Icc 1 (Qmax - A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)),
            wPrime q * wPrime (q + A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)))
        else 0 := by
      let r0 : ℕ := ((if sgn then -((A : ℤ) * (p1 : ℤ)) else (A : ℤ) * (p1 : ℤ)) % (B : ℤ)).toNat
      have hr0_lt : r0 < B := by
        have h1 : 0 ≤ (if sgn then -((A : ℤ) * (p1 : ℤ)) else (A : ℤ) * (p1 : ℤ)) % (B : ℤ) :=
          Int.emod_nonneg _ hBZ.ne'
        have h2 : (if sgn then -((A : ℤ) * (p1 : ℤ)) else (A : ℤ) * (p1 : ℤ)) % (B : ℤ) < (B : ℤ) :=
          Int.emod_lt_of_pos _ hBZ
        dsimp only [r0]; omega
      have hr0_dvd : (B : ℤ) ∣ numZ sgn A r0 p1 := by
        have h1 : (r0 : ℤ) = (if sgn then -((A : ℤ) * (p1 : ℤ)) else (A : ℤ) * (p1 : ℤ)) % (B : ℤ) := by
          have hnn : 0 ≤ (if sgn then -((A : ℤ) * (p1 : ℤ)) else (A : ℤ) * (p1 : ℤ)) % (B : ℤ) :=
            Int.emod_nonneg _ hBZ.ne'
          dsimp only [r0]; omega
        unfold numZ
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          rw [h1, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
        · simp only [↓reduceIte] at h1 ⊢
          rw [h1, Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.emod_emod]
          have : (-((A : ℤ) * (p1 : ℤ)) + (A : ℤ) * (p1 : ℤ)) = 0 := by ring
          rw [← Int.add_emod, this, Int.zero_emod]
      have hr_unique : ∀ r ∈ Finset.range B, (B : ℤ) ∣ numZ sgn A r p1 → r = r0 := by
        intro r hr hdvd
        have hrB : r < B := Finset.mem_range.mp hr
        have hsub : (B : ℤ) ∣ (r : ℤ) - (r0 : ℤ) := by
          have h := dvd_sub hdvd hr0_dvd
          unfold numZ at h
          cases sgn <;> simp at h <;> convert h using 1 <;> ring
        obtain ⟨c, hc⟩ := hsub
        have hc0 : c = 0 := by
          have hr1 : (r : ℤ) < (B : ℤ) := by exact_mod_cast hrB
          have hr2 : (r0 : ℤ) < (B : ℤ) := by exact_mod_cast hr0_lt
          nlinarith
        rw [hc0, mul_zero] at hc
        omega
      have hr0_cop_iff : Nat.Coprime r0 B ↔ Nat.Coprime p1 B := by
        have h1 : Nat.gcd r0 B = Nat.gcd (A * p1) B := by
          have hd : (B : ℤ) ∣ (if sgn then (r0 : ℤ) + (A : ℤ) * (p1 : ℤ) else (r0 : ℤ) - (A : ℤ) * (p1 : ℤ)) := hr0_dvd
          obtain ⟨c, hc⟩ := hd
          refine Nat.dvd_antisymm ?_ ?_
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right r0 B)
            have hg1 : ((Nat.gcd r0 B : ℕ) : ℤ) ∣ (r0 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left r0 B)
            have hg2 : ((Nat.gcd r0 B : ℕ) : ℤ) ∣ (B : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right r0 B)
            have hg3 : ((Nat.gcd r0 B : ℕ) : ℤ) ∣ (A : ℤ) * (p1 : ℤ) := by
              cases sgn
              · simp at hc
                have : (A : ℤ) * (p1 : ℤ) = (r0 : ℤ) - (B : ℤ) * c := by linarith
                rw [this]; exact dvd_sub hg1 (dvd_mul_of_dvd_left hg2 c)
              · simp at hc
                have : (A : ℤ) * (p1 : ℤ) = (B : ℤ) * c - (r0 : ℤ) := by linarith
                rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hg2 c) hg1
            exact Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using hg3)
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (A * p1) B)
            have hg1 : ((Nat.gcd (A * p1) B : ℕ) : ℤ) ∣ (A : ℤ) * (p1 : ℤ) := by
              simpa [Nat.cast_mul] using Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (A * p1) B)
            have hg2 : ((Nat.gcd (A * p1) B : ℕ) : ℤ) ∣ (B : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (A * p1) B)
            have hg3 : ((Nat.gcd (A * p1) B : ℕ) : ℤ) ∣ (r0 : ℤ) := by
              cases sgn
              · simp at hc
                have : (r0 : ℤ) = (B : ℤ) * c + (A : ℤ) * (p1 : ℤ) := by linarith
                rw [this]; exact dvd_add (dvd_mul_of_dvd_left hg2 c) hg1
              · simp at hc
                have : (r0 : ℤ) = (B : ℤ) * c - (A : ℤ) * (p1 : ℤ) := by linarith
                rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hg2 c) hg1
            exact Int.ofNat_dvd.mp hg3
        rw [Nat.coprime_iff_gcd_eq_one, h1, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]
        exact ⟨fun h => h.2, fun h => ⟨hcopAB, h⟩⟩
      have hdvd2_iff : (B : ℤ) ∣ numZ sgn A r0 p2 ↔ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ)) := by
        have hdiff_eq : numZ sgn A r0 p2 - numZ sgn A r0 p1 =
            if sgn then (A : ℤ) * ((p2 : ℤ) - (p1 : ℤ)) else -((A : ℤ) * ((p2 : ℤ) - (p1 : ℤ))) := by
          unfold numZ; cases sgn <;> simp <;> ring
        have hcopZ : IsCoprime (B : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hcopAB.symm
        constructor
        · intro h2
          have hsub := dvd_sub h2 hr0_dvd
          rw [hdiff_eq] at hsub
          have hAdvd : (B : ℤ) ∣ (A : ℤ) * ((p2 : ℤ) - (p1 : ℤ)) := by
            cases sgn
            · simpa using hsub
            · simpa using hsub
          exact hcopZ.dvd_of_dvd_mul_left hAdvd
        · intro hd
          have hsub : (B : ℤ) ∣ numZ sgn A r0 p2 - numZ sgn A r0 p1 := by
            rw [hdiff_eq]; cases sgn
            · simpa using dvd_mul_of_dvd_right hd (A : ℤ)
            · simpa using dvd_mul_of_dvd_right hd (A : ℤ)
          have := dvd_add hsub hr0_dvd
          rwa [sub_add_cancel] at this
      by_cases hcond : Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ))
      · have hr0_mem : r0 ∈ Rset :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_lt, hr0_cop_iff.mpr hcond.1⟩
        have hr0_dvd2 : (B : ℤ) ∣ numZ sgn A r0 p2 := hdvd2_iff.mpr hcond.2
        rw [Finset.sum_eq_single r0]
        · rw [ite_eq_left ⟨hr0_dvd, hr0_dvd2⟩, ite_eq_left hcond]
          congr 1
          set k0 : ℕ := if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B
          have hk0_eq : (B : ℤ) * (k0 : ℤ) = if p1 ≤ p2 then (p2 : ℤ) - (p1 : ℤ) else (p1 : ℤ) - (p2 : ℤ) := by
            dsimp only [k0]
            by_cases hle : p1 ≤ p2
            · rw [ite_eq_left hle, ite_eq_left hle]
              have hdN : B ∣ p2 - p1 := by
                have := hcond.2
                rw [← Nat.cast_sub hle] at this
                exact Int.ofNat_dvd.mp this
              have h1 : B * ((p2 - p1) / B) = p2 - p1 := Nat.mul_div_cancel' hdN
              have h2 : ((B * ((p2 - p1) / B) : ℕ) : ℤ) = ((p2 - p1 : ℕ) : ℤ) := by exact_mod_cast h1
              rw [Nat.cast_mul, Nat.cast_sub hle] at h2; exact h2
            · rw [ite_eq_right hle, ite_eq_right hle]
              have hle2 : p2 ≤ p1 := by omega
              have hdN : B ∣ p1 - p2 := by
                have := dvd_neg.mpr hcond.2
                have hneg : -((p2 : ℤ) - (p1 : ℤ)) = ((p1 - p2 : ℕ) : ℤ) := by rw [Nat.cast_sub hle2]; ring
                rw [hneg] at this
                exact Int.ofNat_dvd.mp this
              have h1 : B * ((p1 - p2) / B) = p1 - p2 := Nat.mul_div_cancel' hdN
              have h2 : ((B * ((p1 - p2) / B) : ℕ) : ℤ) = ((p1 - p2 : ℕ) : ℤ) := by exact_mod_cast h1
              rw [Nat.cast_mul, Nat.cast_sub hle2] at h2; exact h2
          have hsh1 : (B : ℤ) * shiftZ sgn A B r0 p1 = numZ sgn A r0 p1 := by
            unfold shiftZ numZ at hr0_dvd ⊢
            cases sgn <;> simp at hr0_dvd ⊢ <;> exact Int.mul_ediv_cancel' hr0_dvd
          have hsh2 : (B : ℤ) * shiftZ sgn A B r0 p2 = numZ sgn A r0 p2 := by
            unfold shiftZ numZ at hr0_dvd2 ⊢
            cases sgn <;> simp at hr0_dvd2 ⊢ <;> exact Int.mul_ediv_cancel' hr0_dvd2
          have hsdiff : shiftZ sgn A B r0 p2 - shiftZ sgn A B r0 p1 = ((A * k0 : ℕ) : ℤ) ∨
              shiftZ sgn A B r0 p1 - shiftZ sgn A B r0 p2 = ((A * k0 : ℕ) : ℤ) := by
            have hBdiff : (B : ℤ) * (shiftZ sgn A B r0 p2 - shiftZ sgn A B r0 p1) =
                numZ sgn A r0 p2 - numZ sgn A r0 p1 := by rw [mul_sub, hsh2, hsh1]
            unfold numZ at hBdiff
            have hcomm : (B : ℤ) * ((A : ℤ) * (k0 : ℤ)) = (A : ℤ) * ((B : ℤ) * (k0 : ℤ)) := by ring
            by_cases hle : p1 ≤ p2
            · rw [ite_eq_left hle] at hk0_eq
              cases sgn
              · right
                refine Int.eq_of_mul_eq_mul_left hBZ.ne' ?_
                simp only [Bool.false_eq_true, ↓reduceIte] at hBdiff
                rw [Nat.cast_mul, hcomm, hk0_eq]; linarith
              · left
                refine Int.eq_of_mul_eq_mul_left hBZ.ne' ?_
                simp only [↓reduceIte] at hBdiff
                rw [Nat.cast_mul, hcomm, hk0_eq]; linarith
            · rw [ite_eq_right hle] at hk0_eq
              cases sgn
              · left
                refine Int.eq_of_mul_eq_mul_left hBZ.ne' ?_
                simp only [Bool.false_eq_true, ↓reduceIte] at hBdiff
                rw [Nat.cast_mul, hcomm, hk0_eq]; linarith
              · right
                refine Int.eq_of_mul_eq_mul_left hBZ.ne' ?_
                simp only [↓reduceIte] at hBdiff
                rw [Nat.cast_mul, hcomm, hk0_eq]; linarith
          exact hm_sum _ _ (A * k0) (hshift_abs r0 hr0_mem p1 hp1) (hshift_abs r0 hr0_mem p2 hp2) hsdiff
        · intro r hr hne
          by_cases h : (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2
          · exfalso; exact hne (hr_unique r (Finset.mem_filter.mp hr).1 h.1)
          · rw [ite_eq_right h]
        · intro h; exact absurd hr0_mem h
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun r hr => ?_
        by_cases h : (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2
        · exfalso
          have hreq : r = r0 := hr_unique r (Finset.mem_filter.mp hr).1 h.1
          subst hreq
          exact hcond ⟨hr0_cop_iff.mp (Finset.mem_filter.mp hr).2, hdvd2_iff.mp h.2⟩
        · rw [ite_eq_right h]
    have hstep1 :
        (∑ r ∈ Rset, ∑ m ∈ Mset, (G r m) ^ 2) =
        ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P,
          if Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ)) then
            f p1 * f p2 * (∑ q ∈ Finset.Icc 1 (Qmax - A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)),
              wPrime q * wPrime (q + A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)))
          else 0 := by
      have hsq (r : ℕ) (m : ℤ) :
          (G r m) ^ 2 = ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P,
            if (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2 then
              f p1 * f p2 * (Lq (m + shiftZ sgn A B r p1) * Lq (m + shiftZ sgn A B r p2))
            else 0 := by
        dsimp only [G]
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        by_cases h1 : (B : ℤ) ∣ numZ sgn A r p1 <;> by_cases h2 : (B : ℤ) ∣ numZ sgn A r p2 <;>
          simp [h1, h2] <;> ring
      simp_rw [hsq]
      trans ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P,
          ∑ r ∈ Rset, if (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2 then
            f p1 * f p2 * (∑ m ∈ Mset, Lq (m + shiftZ sgn A B r p1) * Lq (m + shiftZ sgn A B r p2))
          else 0
      · have hswap1 (r : ℕ) :
            (∑ m ∈ Mset, ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P,
              if (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2 then
                f p1 * f p2 * (Lq (m + shiftZ sgn A B r p1) * Lq (m + shiftZ sgn A B r p2))
              else 0) =
            ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P,
              if (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2 then
                f p1 * f p2 * (∑ m ∈ Mset, Lq (m + shiftZ sgn A B r p1) * Lq (m + shiftZ sgn A B r p2))
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p2 _ => ?_
          by_cases h : (B : ℤ) ∣ numZ sgn A r p1 ∧ (B : ℤ) ∣ numZ sgn A r p2
          · simp only [h.1, h.2, and_self, ↓reduceIte, ← Finset.mul_sum]
          · simp [h]
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun p1 hp1 => Finset.sum_congr rfl fun p2 hp2 =>
          hr_pair p1 p2 hp1 hp2
    rw [hstep1]
    let term : ℕ → ℕ → ℝ := fun p1 p2 =>
      if Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ)) then
        f p1 * f p2 * (∑ q ∈ Finset.Icc 1 (Qmax - A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)),
          wPrime q * wPrime (q + A * (if p1 ≤ p2 then (p2 - p1) / B else (p1 - p2) / B)))
      else 0
    have hsym : ∀ p1 p2, term p1 p2 = term p2 p1 := by
      intro p1 p2
      dsimp only [term]
      have hcop_iff : (Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ))) ↔
          (Nat.Coprime p2 B ∧ (B : ℤ) ∣ ((p1 : ℤ) - (p2 : ℤ))) := by
        have h1 : ∀ a b : ℕ, Nat.Coprime a B → (B : ℤ) ∣ ((b : ℤ) - (a : ℤ)) → Nat.Coprime b B := by
          intro a b hcop hd
          obtain ⟨c, hc⟩ := hd
          rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
          have hg1 : ((Nat.gcd b B : ℕ) : ℤ) ∣ (a : ℤ) := by
            have hb : ((Nat.gcd b B : ℕ) : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left b B)
            have hB' : ((Nat.gcd b B : ℕ) : ℤ) ∣ (B : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right b B)
            have : (a : ℤ) = (b : ℤ) - (B : ℤ) * c := by linarith
            rw [this]; exact dvd_sub hb (dvd_mul_of_dvd_left hB' c)
          have hga : Nat.gcd b B ∣ Nat.gcd a B := Nat.dvd_gcd (Int.ofNat_dvd.mp hg1) (Nat.gcd_dvd_right b B)
          rw [hcop] at hga; exact Nat.dvd_one.mp hga
        constructor
        · rintro ⟨hc, hd⟩; exact ⟨h1 p1 p2 hc hd, by convert dvd_neg.mpr hd using 1; ring⟩
        · rintro ⟨hc, hd⟩; exact ⟨h1 p2 p1 hc hd, by convert dvd_neg.mpr hd using 1; ring⟩
      by_cases h : Nat.Coprime p1 B ∧ (B : ℤ) ∣ ((p2 : ℤ) - (p1 : ℤ))
      · rw [ite_eq_left h, ite_eq_left (hcop_iff.mp h)]
        by_cases heq : p1 = p2
        · subst heq; simp
        · by_cases hlt : p1 < p2
          · rw [ite_eq_left hlt.le, ite_eq_right (by omega : ¬ p2 ≤ p1), mul_comm (f p1) (f p2)]
          · have hgt : p2 < p1 := by omega
            rw [ite_eq_right (by omega : ¬ p1 ≤ p2), ite_eq_left hgt.le, mul_comm (f p1) (f p2)]
      · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hcop_iff.mpr h2))]
    have hsplit_tri :
        (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, term p1 p2) =
        (∑ p ∈ Finset.Icc 0 P, term p p) +
        2 * (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 < p2 then term p1 p2 else 0) := by
      have h3 : (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, term p1 p2) =
          (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 = p2 then term p1 p2 else 0) +
          (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 < p2 then term p1 p2 else 0) +
          (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p2 < p1 then term p1 p2 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
        rcases lt_trichotomy p1 p2 with h | rfl | h
        · simp [h, ne_of_lt h, not_lt.mpr h.le]
        · simp
        · simp [h, ne_of_gt h, not_lt.mpr h.le]
      have hdiag : (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 = p2 then term p1 p2 else 0) =
          ∑ p ∈ Finset.Icc 0 P, term p p := by
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        rw [Finset.sum_ite_eq _ p1 (fun p2 => term p1 p2), ite_eq_left hp1]
      have hgt_eq : (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p2 < p1 then term p1 p2 else 0) =
          ∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 < p2 then term p1 p2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
        rw [hsym p2 p1]
      linarith
    change (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, term p1 p2) = _
    rw [hsplit_tri]
    congr 1
    · have hdiag_eq : ∀ p ∈ Finset.Icc 0 P,
          term p p = if Nat.Coprime p B then (f p) ^ 2 * (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) else 0 := by
        intro p _
        dsimp only [term]
        simp only [sub_self, Nat.sub_self, dvd_zero, and_true, le_refl, ↓reduceIte, Nat.zero_div, mul_zero,
          Nat.sub_zero, add_zero]
        by_cases hc : Nat.Coprime p B
        · rw [ite_eq_left hc, ite_eq_left hc]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun q _ => (pow_two (wPrime q)).symm
        · rw [ite_eq_right hc, ite_eq_right hc]
      rw [Finset.sum_congr rfl hdiag_eq, ← Finset.sum_filter, ← Finset.sum_mul]
    · congr 1
      have hupper :
          (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 < p2 then term p1 p2 else 0) =
          ∑ k ∈ Finset.Icc 1 (P / B),
            (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
            (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) := by
        let S_lhs := ((Finset.Icc 0 P) ×ˢ (Finset.Icc 0 P)).filter
          (fun x => x.1 < x.2 ∧ Nat.Coprime x.1 B ∧ (B : ℤ) ∣ ((x.2 : ℤ) - (x.1 : ℤ)))
        let S_rhs := (Finset.Icc 1 (P / B)).sigma fun k =>
          (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)
        have hL : (∑ p1 ∈ Finset.Icc 0 P, ∑ p2 ∈ Finset.Icc 0 P, if p1 < p2 then term p1 p2 else 0) =
            ∑ x ∈ S_lhs, term x.1 x.2 := by
          rw [← Finset.sum_product']
          calc ∑ x ∈ Finset.Icc 0 P ×ˢ Finset.Icc 0 P, (if x.1 < x.2 then term x.1 x.2 else 0)
              = ∑ x ∈ S_lhs, (if x.1 < x.2 then term x.1 x.2 else 0) := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
                intro x hx hnot
                by_cases hlt : x.1 < x.2
                · rw [ite_eq_left hlt]
                  have hnc : ¬ (Nat.Coprime x.1 B ∧ (B : ℤ) ∣ ((x.2 : ℤ) - (x.1 : ℤ))) := by
                    intro hc; exact hnot (Finset.mem_filter.mpr ⟨hx, hlt, hc⟩)
                  dsimp only [term]; rw [ite_eq_right hnc]
                · rw [ite_eq_right hlt]
            _ = ∑ x ∈ S_lhs, term x.1 x.2 :=
                Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2.1
        have hR : (∑ k ∈ Finset.Icc 1 (P / B),
            (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
            (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))) =
            ∑ z ∈ S_rhs, (f z.2 * f (z.2 + B * z.1)) *
              (∑ q ∈ Finset.Icc 1 (Qmax - A * z.1), wPrime q * wPrime (q + A * z.1)) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_sigma' (Finset.Icc 1 (P / B))
            (fun k => (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B))
            (fun k p => (f p * f (p + B * k)) *
              (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)))
        rw [hL, hR]
        refine Finset.sum_nbij' (fun x => ⟨(x.2 - x.1) / B, x.1⟩) (fun z => (z.2, z.2 + B * z.1)) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxP, hlt, hcop, hdvd⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxP
          have h1P := (Finset.mem_Icc.mp hx1).2
          have h2P := (Finset.mem_Icc.mp hx2).2
          have hdN : B ∣ x.2 - x.1 := by
            rw [← Nat.cast_sub hlt.le] at hdvd; exact Int.ofNat_dvd.mp hdvd
          have hk1 : 1 ≤ (x.2 - x.1) / B := Nat.div_pos (Nat.le_of_dvd (by omega) hdN) hB
          have hk_le : (x.2 - x.1) / B ≤ P / B := Nat.div_le_div_right (by omega)
          have hBk : B * ((x.2 - x.1) / B) = x.2 - x.1 := Nat.mul_div_cancel' hdN
          have hx1_le : x.1 ≤ P - B * ((x.2 - x.1) / B) := by rw [hBk]; omega
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx1_le⟩, hcop⟩⟩
        · intro z hz
          obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hz
          obtain ⟨hk1, hkP⟩ := Finset.mem_Icc.mp hk
          obtain ⟨hpI, hcop⟩ := Finset.mem_filter.mp hp
          have hBk_le_P : B * z.1 ≤ P :=
            (Nat.mul_le_mul_left B hkP).trans (Nat.mul_div_le P B)
          have h2P : z.2 + B * z.1 ≤ P := by have := (Finset.mem_Icc.mp hpI).2; omega
          have h1P : z.2 ≤ P := by omega
          have hlt : z.2 < z.2 + B * z.1 := by nlinarith
          have hdvd : (B : ℤ) ∣ (((z.2 + B * z.1 : ℕ) : ℤ) - (z.2 : ℤ)) := by
            push_cast; exact ⟨(z.1 : ℤ), by ring⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h1P⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, h2P⟩⟩,
            hlt, hcop, hdvd⟩
        · intro x hx
          obtain ⟨_, hlt, _, hdvd⟩ := Finset.mem_filter.mp hx
          have hdN : B ∣ x.2 - x.1 := by
            rw [← Nat.cast_sub hlt.le] at hdvd; exact Int.ofNat_dvd.mp hdvd
          have hBk : B * ((x.2 - x.1) / B) = x.2 - x.1 := Nat.mul_div_cancel' hdN
          ext <;> dsimp only <;> omega
        · intro z _
          ext
          · dsimp only; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hB]
          · rfl
        · intro x hx
          obtain ⟨_, hlt, hcop, hdvd⟩ := Finset.mem_filter.mp hx
          have hdN : B ∣ x.2 - x.1 := by
            rw [← Nat.cast_sub hlt.le] at hdvd; exact Int.ofNat_dvd.mp hdvd
          have hBk : x.1 + B * ((x.2 - x.1) / B) = x.2 := by
            rw [Nat.mul_div_cancel' hdN]; omega
          dsimp only [term]
          rw [ite_eq_left ⟨hcop, hdvd⟩, ite_eq_left hlt.le, hBk]
      exact hupper
  exact hNS_le_G.trans hexpand.le

/-- Even-shift corollary: if `Odd B` and `f` vanishes on even integers, only even `k` survive. -/
theorem sum_NS_Rw_sq_le_even_shifts {sgn : Bool} {A B P : ℕ} {N : ℝ} {f : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hBodd : Odd B) (hcopAB : Nat.Coprime A B) (hN : 3 ≤ N)
    (hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N) (hf_odd : ∀ p, Even p → f p = 0) :
    let Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
    (∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2) ≤
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) +
      2 * ∑ k ∈ (Finset.Icc 1 (P / B)).filter Even,
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) := by
  intro Qmax
  refine (sum_NS_Rw_sq_le_diag_offdiag hA hB hcopAB hN hAP).trans ?_
  have hzero : ∀ k ∈ Finset.Icc 1 (P / B), k ∉ (Finset.Icc 1 (P / B)).filter Even →
      (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
      (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) = 0 := by
    intro k hk hnot
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun he => hnot (Finset.mem_filter.mpr ⟨hk, he⟩)
    have hBk_odd : Odd (B * k) := hBodd.mul hk_odd
    have hsum0 : ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B),
        f p * f (p + B * k) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases Nat.even_or_odd p with hp | hp
      · rw [hf_odd p hp, zero_mul]
      · have hp2 : Even (p + B * k) := hp.add_odd hBk_odd
        rw [hf_odd (p + B * k) hp2, mul_zero]
    rw [hsum0, zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]

end
end KcDeviationSpcV2

import Mathlib

/-! Real-variable facts on the intervals `I_i = ((ℓ+1)^(7^i B), (1 + 1/(2k)) (ℓ+1)^(7^i B)]` of the
proof of Corollaries 1.9 and 1.15.  Owner KPC (block cor115). -/

namespace KcCor115.C115

open Finset

/-- `c (ℓ+1)^e ≤ ℓ^(2e)` for `ℓ ≥ 4`, `e ≥ 1`, `0 ≤ c ≤ 2`. -/
lemma upper_interval (ℓ e c : ℝ) (hℓ : 4 ≤ ℓ) (he : 1 ≤ e) (_hc0 : 0 ≤ c) (hc : c ≤ 2) :
    c * (ℓ + 1) ^ e ≤ ℓ ^ (2 * e) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : (ℓ + 1) ^ e ≤ (2 * ℓ) ^ e := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hℓ0.le] at h1
  have h2 : 2 * (2 : ℝ) ^ e ≤ ℓ ^ e := by
    have e1 : 2 * (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [e1]
    calc (2 : ℝ) ^ (e + 1) ≤ (2 : ℝ) ^ (2 * e) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (4 : ℝ) ^ e := by
          rw [Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ℓ ^ e := Real.rpow_le_rpow (by norm_num) hℓ (by linarith)
  have h3 : ℓ ^ (2 * e) = ℓ ^ e * ℓ ^ e := by
    rw [← Real.rpow_add hℓ0]; ring_nf
  have hle : 0 ≤ ℓ ^ e := Real.rpow_nonneg hℓ0.le _
  have h2e : 0 ≤ (2 : ℝ) ^ e := by positivity
  rw [h3]
  calc c * (ℓ + 1) ^ e ≤ 2 * ((2 : ℝ) ^ e * ℓ ^ e) := by
        have : 0 ≤ (ℓ + 1) ^ e := by positivity
        nlinarith
    _ = (2 * (2 : ℝ) ^ e) * ℓ ^ e := by ring
    _ ≤ ℓ ^ e * ℓ ^ e := mul_le_mul_of_nonneg_right h2 hle

/-- `7^j ≥ 7 · 7^i` for `i < j`. -/
lemma seven_pow_le {i j : ℕ} (h : i < j) : 7 * (7 : ℝ) ^ i ≤ (7 : ℝ) ^ j := by
  have : (7 : ℝ) ^ (i + 1) ≤ (7 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at this
  linarith

/-- A prime of the interval `j` lies in the mark range `i` (formed with `L ∈ [ℓ, ℓ+1]`) exactly
when `i = j`. -/
lemma interval_mark (ℓ L B : ℝ) (hB : 0 < B) (hℓ : 1 ≤ ℓ) (hL1 : ℓ ≤ L) (hL2 : L ≤ ℓ + 1)
    (i j : ℕ) (p : ℝ) (hp1 : (ℓ + 1) ^ ((7 : ℝ) ^ j * B) < p)
    (hp2 : p ≤ ℓ ^ (2 * ((7 : ℝ) ^ j * B))) :
    (L ^ ((7 : ℝ) ^ i * B) < p ∧ p ≤ L ^ (2 * ((7 : ℝ) ^ i * B))) ↔ i = j := by
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 0 < L := by linarith
  have hei : 0 < (7 : ℝ) ^ i * B := by positivity
  have hej : 0 < (7 : ℝ) ^ j * B := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- i < j: the prime is too large
      have h7 := seven_pow_le hlt
      have hexp : 2 * ((7 : ℝ) ^ i * B) ≤ (7 : ℝ) ^ j * B := by nlinarith
      have a1 : L ^ (2 * ((7 : ℝ) ^ i * B)) ≤ (ℓ + 1) ^ (2 * ((7 : ℝ) ^ i * B)) :=
        Real.rpow_le_rpow hL0.le hL2 (by positivity)
      have a2 : (ℓ + 1) ^ (2 * ((7 : ℝ) ^ i * B)) ≤ (ℓ + 1) ^ ((7 : ℝ) ^ j * B) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      linarith
    · -- j < i: the prime is too small
      have h7 := seven_pow_le hgt
      have hexp : 2 * ((7 : ℝ) ^ j * B) ≤ (7 : ℝ) ^ i * B := by nlinarith
      have a1 : ℓ ^ (2 * ((7 : ℝ) ^ j * B)) ≤ ℓ ^ ((7 : ℝ) ^ i * B) :=
        Real.rpow_le_rpow_of_exponent_le hℓ hexp
      have a2 : ℓ ^ ((7 : ℝ) ^ i * B) ≤ L ^ ((7 : ℝ) ^ i * B) :=
        Real.rpow_le_rpow hℓ0.le hL1 hei.le
      linarith
  · rintro rfl
    refine ⟨lt_of_le_of_lt (Real.rpow_le_rpow hL0.le hL2 hei.le) hp1, le_trans hp2 ?_⟩
    exact Real.rpow_le_rpow hℓ0.le hL1 (by positivity)

/-- `(1 + 1/(2k))^k ≤ 2`. -/
lemma one_add_pow_le_two (k : ℕ) (hk : 1 ≤ k) : (1 + 1 / (2 * (k : ℝ))) ^ k ≤ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (2 * (k : ℝ)) ≤ Real.exp (1 / (2 * (k : ℝ))) := by
    have := Real.add_one_le_exp (1 / (2 * (k : ℝ))); linarith
  have h2 : (1 + 1 / (2 * (k : ℝ))) ^ k ≤ Real.exp (1 / (2 * (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp
  rw [h3] at h2
  have h4 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- `∏_{i<k} (ℓ+1)^(7^i B) = (ℓ+1)^(B (7^k - 1)/6)`. -/
lemma prod_Z (ℓ B : ℝ) (hℓ : 0 < ℓ + 1) (k : ℕ) :
    ∏ i : Fin k, (ℓ + 1) ^ ((7 : ℝ) ^ (i : ℕ) * B) = (ℓ + 1) ^ (B * ((7 : ℝ) ^ k - 1) / 6) := by
  rw [← Real.rpow_sum_of_pos hℓ]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => (7 : ℝ) ^ i * B) k, ← Finset.sum_mul,
    geom_sum_eq (by norm_num : (7 : ℝ) ≠ 1)]
  ring

/-- The number of prime factors: `ω(N) ≤ 2 log N`. -/
lemma card_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p hp =>
          (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h2 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h5 : (0 : ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

end KcCor115.C115

import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Formalization of the corrected divisor-square residue formula.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/empirical_residue_batch.md#a065126-σ₂m²-mod-10
-/

namespace A065126

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

/-! ### The paired geometric sum -/

/-- Pairing the terms as `q^{2i+1} + q^{2i+2} = q^{2i+1} (1 + q)` gives the geometric sum. -/
private lemma sum_pow_paired (q : ZMod 10) (e : ℕ) :
    ∑ j ∈ Finset.range (2 * e + 1), q ^ j
      = 1 + (1 + q) * ∑ i ∈ Finset.range e, q ^ (2 * i + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
      have hA : ∑ j ∈ Finset.range ((2 * e + 1) + 1), q ^ j
          = (∑ j ∈ Finset.range (2 * e + 1), q ^ j) + q ^ (2 * e + 1) :=
        Finset.sum_range_succ _ _
      have hB : ∑ j ∈ Finset.range (((2 * e + 1) + 1) + 1), q ^ j
          = (∑ j ∈ Finset.range ((2 * e + 1) + 1), q ^ j) + q ^ ((2 * e + 1) + 1) :=
        Finset.sum_range_succ _ _
      have hsplit : ∑ j ∈ Finset.range (2 * (e + 1) + 1), q ^ j
          = (∑ j ∈ Finset.range (2 * e + 1), q ^ j) + q ^ (2 * e + 1) + q ^ (2 * e + 2) := by
        rw [show 2 * (e + 1) + 1 = ((2 * e + 1) + 1) + 1 by omega, hB, hA,
          show (2 * e + 1) + 1 = 2 * e + 2 by omega]
      rw [hsplit, ih]
      have hT : ∑ i ∈ Finset.range (e + 1), q ^ (2 * i + 1)
          = (∑ i ∈ Finset.range e, q ^ (2 * i + 1)) + q ^ (2 * e + 1) :=
        Finset.sum_range_succ _ _
      rw [hT]
      have hpw : q ^ (2 * e + 2) = q ^ (2 * e + 1) * q := pow_succ q (2 * e + 1)
      rw [hpw]
      ring

/-! ### The residue classes of a prime modulo `10` -/

/-- For a prime `p` with `p % 10 = rr`, either `rr = 1 ∨ rr = 9` (so `p² ≡ 1 (mod 10)`), or the
paired factor `(1 + p²) * p²` vanishes modulo `10`. -/
private lemma prime_paired_factor (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : p % 10 = r) (hrlt : r < 10) :
    ((r = 1 ∨ r = 9) ∧ (p : ZMod 10) ^ 2 = 1) ∨
      (¬ (r = 1 ∨ r = 9) ∧ (1 + (p : ZMod 10) ^ 2) * (p : ZMod 10) ^ 2 = 0) := by
  have hp2 (heven : p % 2 = 0) : p = 2 :=
    ((Nat.dvd_prime_two_le hp (by decide)).mp (Nat.dvd_iff_mod_eq_zero.mpr heven)).symm
  have hcast : (p : ZMod 10) = (r : ZMod 10) := by
    rw [← ZMod.natCast_mod p 10, hr]
  interval_cases r
  · have h := hp2 (by omega)
    omega
  · exact Or.inl ⟨Or.inl rfl, by rw [hcast]; decide⟩
  · exact Or.inr ⟨by decide, by rw [hcast]; decide⟩
  · exact Or.inr ⟨by decide, by rw [hcast]; decide⟩
  · have h := hp2 (by omega)
    omega
  · exact Or.inr ⟨by decide, by rw [hcast]; decide⟩
  · have h := hp2 (by omega)
    omega
  · exact Or.inr ⟨by decide, by rw [hcast]; decide⟩
  · have h := hp2 (by omega)
    omega
  · exact Or.inl ⟨Or.inr rfl, by rw [hcast]; decide⟩

/-! ### The local factor at a prime -/

/-- **Local prime-power formula.**  For a prime `p` and `e ≥ 0`,

`σ₂(p^{2e}) ≡ 2e + 1 (mod 10)` if `p ≡ ±1 (mod 10)`, and `σ₂(p^{2e}) ≡ 1 (mod 10)` otherwise. -/
theorem sigma_two_sq_prime_pow (p : ℕ) (hp : p.Prime) (e : ℕ) :
    (σ 2 (p ^ (2 * e)) : ZMod 10) =
      if p % 10 = 1 ∨ p % 10 = 9 then (2 * (e : ZMod 10) + 1) else 1 := by
  have hcases := prime_paired_factor p hp (p % 10) rfl (Nat.mod_lt _ (by decide))
  rcases hcases with ⟨hcond, hq⟩ | ⟨hncond, hz⟩
  · rw [ite_eq_left hcond]
    calc (σ 2 (p ^ (2 * e)) : ZMod 10)
        = ∑ j ∈ Finset.range (2 * e + 1), ((p : ZMod 10) ^ 2) ^ j := by
          rw [sigma_apply_prime_pow hp, Nat.cast_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Nat.cast_pow, Nat.mul_comm j 2, pow_mul]
      _ = 1 + (1 + (p : ZMod 10) ^ 2) * ∑ i ∈ Finset.range e, ((p : ZMod 10) ^ 2) ^ (2 * i + 1) :=
        sum_pow_paired _ _
      _ = 2 * e + 1 := by
        rw [hq]
        have hsum : ∑ i ∈ Finset.range e, (1 : ZMod 10) = ((e : ℕ) : ZMod 10) := by
          simp [Finset.sum_const, Finset.card_range]
        simp only [one_pow]
        rw [hsum]
        ring
  · rw [ite_eq_right hncond]
    calc (σ 2 (p ^ (2 * e)) : ZMod 10)
        = ∑ j ∈ Finset.range (2 * e + 1), ((p : ZMod 10) ^ 2) ^ j := by
          rw [sigma_apply_prime_pow hp, Nat.cast_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Nat.cast_pow, Nat.mul_comm j 2, pow_mul]
      _ = 1 + (1 + (p : ZMod 10) ^ 2) * ∑ i ∈ Finset.range e, ((p : ZMod 10) ^ 2) ^ (2 * i + 1) :=
        sum_pow_paired _ _
      _ = 1 := by
        have hzero :
            (1 + (p : ZMod 10) ^ 2) * ∑ i ∈ Finset.range e, ((p : ZMod 10) ^ 2) ^ (2 * i + 1) = 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          calc (1 + (p : ZMod 10) ^ 2) * ((p : ZMod 10) ^ 2) ^ (2 * i + 1)
              = ((1 + (p : ZMod 10) ^ 2) * (p : ZMod 10) ^ 2) * ((p : ZMod 10) ^ 2) ^ (2 * i) := by
                rw [pow_add, pow_one]
                ring
            _ = 0 := by rw [hz, zero_mul]
        rw [hzero]
        ring

/-- **Local prime-power formula, `p ≡ ±1 (mod 10)`. -/
theorem sigma_two_sq_prime_pow_of_pm_one_or_nine (p : ℕ) (hp : p.Prime) (e : ℕ)
    (h : p % 10 = 1 ∨ p % 10 = 9) :
    (σ 2 (p ^ (2 * e)) : ZMod 10) = (2 * (e : ZMod 10) + 1) := by
  rw [sigma_two_sq_prime_pow p hp e, ite_eq_left h]

/-- **Local prime-power formula, `p ≢ ±1 (mod 10)`. -/
theorem sigma_two_sq_prime_pow_of_not_pm_one_or_nine (p : ℕ) (hp : p.Prime) (e : ℕ)
    (h : ¬ (p % 10 = 1 ∨ p % 10 = 9)) :
    (σ 2 (p ^ (2 * e)) : ZMod 10) = 1 := by
  rw [sigma_two_sq_prime_pow p hp e, ite_eq_right h]

/-! ### The general formula -/

/-- **General formula.**  For `m ≠ 0`,

`(σ 2 (m ^ 2) : ZMod 10) = ∏ p ∈ m.primeFactors, if p ≡ ±1 (mod 10) then 2 * m.factorization p + 1 else 1`.

The hypothesis `m ≠ 0` is needed, and the empty product (i.e. `m = 1`) is `1`. -/
theorem sigma_two_sq_mod_ten (m : ℕ) (hm : m ≠ 0) :
    (σ 2 (m ^ 2) : ZMod 10) =
      ∏ p ∈ m.primeFactors,
        if p % 10 = 1 ∨ p % 10 = 9 then (2 * (m.factorization p : ZMod 10) + 1) else 1 := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  rw [isMultiplicative_sigma.multiplicative_factorization (σ 2) hm2,
    Nat.prod_factorization_eq_prod_primeFactors,
    Nat.primeFactors_pow m (by decide : 2 ≠ 0), Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have he : (m ^ 2).factorization p = 2 * m.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
  rw [he]
  exact sigma_two_sq_prime_pow p (Nat.prime_of_mem_primeFactors hp) (m.factorization p)

/-- **General formula, product form.**  For `m ≠ 0`,

`(σ 2 (m ^ 2) : ZMod 10) = ∏ p ∈ m.primeFactors.filter (fun p => p ≡ ±1 (mod 10)), 2 * m.factorization p + 1`.

This is the corrected version of the original description of A065126: only the primes `p ≡ ±1 (mod 10)`
contribute, and each of them contributes the factor `2e + 1` with `e` the exponent of `p` in `m`. -/
theorem sigma_two_sq_mod_ten_prod (m : ℕ) (hm : m ≠ 0) :
    (σ 2 (m ^ 2) : ZMod 10) =
      ∏ p ∈ m.primeFactors.filter (fun p => p % 10 = 1 ∨ p % 10 = 9),
        (2 * (m.factorization p : ZMod 10) + 1) := by
  rw [sigma_two_sq_mod_ten m hm, ← Finset.prod_filter]

/-! ### Counterexamples to the original description -/

/-- **Counterexample.**  For `m = 121 = 11²` one has `σ₂(121²) = σ₂(11⁴) ≡ 5 (mod 10)`,
so the original claim `σ₂(m²) ≡ 3 (mod 10)` for `m = 121` is false. -/
theorem sigma_two_sq_121 : (σ 2 (121 ^ 2) : ZMod 10) = 5 := by
  have h11 : (11 : ℕ).Prime := by norm_num
  have hpow : (121 : ℕ) ^ 2 = 11 ^ (2 * 2) := by norm_num
  rw [hpow, sigma_two_sq_prime_pow 11 h11 2]
  rw [ite_eq_left (by decide : 11 % 10 = 1 ∨ 11 % 10 = 9)]
  decide

/-- **Two distinct primes `p ≡ ±1 (mod 10)`.**  The local factors multiply to `3 · 3 ≡ 9 (mod 10)`,
so the original claim `σ₂(m²) ≡ 3 (mod 10)` also fails when `m` is a product of two distinct primes
`≡ ±1 (mod 10)`. -/
theorem sigma_two_sq_two_pm_one_or_nine (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h1 : p % 10 = 1 ∨ p % 10 = 9) (h2 : q % 10 = 1 ∨ q % 10 = 9) :
    (σ 2 ((p * q) ^ 2) : ZMod 10) = 9 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop2 : Nat.Coprime (p ^ 2) (q ^ 2) := hcop.pow 2 2
  rw [show (p * q) ^ 2 = p ^ 2 * q ^ 2 by ring]
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop2, Nat.cast_mul]
  rw [show σ 2 (p ^ 2) = σ 2 (p ^ (2 * 1)) by rfl]
  rw [show σ 2 (q ^ 2) = σ 2 (q ^ (2 * 1)) by rfl]
  rw [sigma_two_sq_prime_pow p hp 1, sigma_two_sq_prime_pow q hq 1]
  simp only [ite_eq_left h1, ite_eq_left h2]
  decide

end A065126

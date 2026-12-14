import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions

namespace KcNestedSieve

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

lemma le_pow_cardFactors {d : ℕ} {R : ℝ} (hd : 1 ≤ d)
    (hR : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ R) :
    (d : ℝ) ≤ R ^ cardFactors d := by
  have hd0 : d ≠ 0 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hd0
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  rw [hcast, cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun p _ => by positivity)
    (fun p hp => pow_le_pow_left₀ (Nat.cast_nonneg p) (hR p hp) _)

lemma shift_pos_of_prime {a : ℤ} (hp : a.toNat.Prime) : 0 < a := by
  by_contra! ha
  rw [Int.toNat_of_nonpos ha] at hp
  exact Nat.not_prime_zero hp

lemma non_coprime_exception {b : ℤ} {d q : ℕ}
    (hb : b ≠ 0) (hcop : ¬ d.Coprime b.natAbs)
    (hprime : (b + (d : ℤ) * (q : ℤ)).toNat.Prime) :
    d * q ≤ 2 * b.natAbs := by
  obtain ⟨p, hpp, hpd, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  let v : ℤ := b + (d : ℤ) * (q : ℤ)
  have hv : 0 ≤ v := (shift_pos_of_prime hprime).le
  have hpb' : (p : ℤ) ∣ b := Int.dvd_natAbs.mp (by exact_mod_cast hpb)
  have hpd' : (p : ℤ) ∣ d := by exact_mod_cast hpd
  have hdiv : (p : ℤ) ∣ v := dvd_add hpb' (dvd_mul_of_dvd_left hpd' _)
  have hdiv' : p ∣ v.toNat := by
    exact_mod_cast (show (p : ℤ) ∣ (v.toNat : ℤ) by simpa only [Int.toNat_of_nonneg hv] using hdiv)
  have heq := (Nat.prime_dvd_prime_iff_eq hpp hprime).mp hdiv'
  have hB : b.natAbs ≠ 0 := by simpa using hb
  have hpB := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hpb
  have hvc : (p : ℤ) = v := by rw [heq, Int.toNat_of_nonneg hv]
  have hbB : -((b.natAbs : ℕ) : ℤ) ≤ b := by rcases Int.natAbs_eq b with h | h <;> omega
  unfold v at hvc
  exact_mod_cast (show ((d * q : ℕ) : ℤ) ≤ ((2 * b.natAbs : ℕ) : ℤ) by
    have h := (show (p : ℤ) ≤ (b.natAbs : ℤ) by exact_mod_cast hpB)
    push_cast at h hbB ⊢
    linarith only [h, hbB, hvc])

lemma parity_exception {b : ℤ} {d q : ℕ} (hparity : ¬ Even (b * (d : ℤ))) (hq : q.Prime)
    (hq2 : q ≠ 2) (hprime : (b + (d : ℤ) * (q : ℤ)).toNat.Prime) :
    d * q ≤ b.natAbs + 2 := by
  have hb : Odd b := Int.not_even_iff_odd.mp (fun h => hparity (Int.even_mul.mpr (Or.inl h)))
  have hd : Odd (d : ℤ) :=
    Int.not_even_iff_odd.mp (fun h => hparity (Int.even_mul.mpr (Or.inr h)))
  have hqodd : Odd (q : ℤ) := by exact_mod_cast hq.eq_two_or_odd'.resolve_left hq2
  let v : ℤ := b + (d : ℤ) * (q : ℤ)
  have hve : Even v := hb.add_odd (hd.mul hqodd)
  have hv : 0 ≤ v := (shift_pos_of_prime hprime).le
  have hvnat : Even v.toNat := by
    exact_mod_cast (show Even (v.toNat : ℤ) by simpa only [Int.toNat_of_nonneg hv] using hve)
  have heq : v.toNat = 2 := hprime.eq_two_or_odd'.resolve_right (by
    rintro ⟨l, hl⟩
    obtain ⟨k, hk⟩ := hvnat
    omega)
  have hv' : (2 : ℤ) = v := by
    rw [← Int.toNat_of_nonneg hv, heq]
    rfl
  have hbB : -((b.natAbs : ℕ) : ℤ) ≤ b := by rcases Int.natAbs_eq b with h | h <;> omega
  unfold v at hv'
  exact_mod_cast (show ((d * q : ℕ) : ℤ) ≤ ((b.natAbs + 2 : ℕ) : ℤ) by
    push_cast at hbB ⊢
    linarith only [hbB, hv'])

lemma nonpos_shift_exception {b : ℤ} {d q : ℕ}
    (hp : (b - (d : ℤ) * (q : ℤ)).toNat.Prime) :
    d * q ≤ b.natAbs := by
  have hp' := shift_pos_of_prime hp
  have hb : b ≤ (b.natAbs : ℤ) := by rcases Int.natAbs_eq b with h | h <;> omega
  exact_mod_cast (show ((d * q : ℕ) : ℤ) ≤ (b.natAbs : ℤ) by
    push_cast at hb ⊢
    linarith only [hb, hp'])

lemma count_exception {F : ℕ → ℕ → Prop} [DecidableRel F] (D : Finset ℕ) (M : ℕ)
    (h : ∀ d ∈ D, ∀ q ∈ D, F d q → d ≤ M ∧ q ≤ M) :
    (∑ d ∈ D, ∑ q ∈ D, if F d q then (1 : ℝ) else 0) ≤ ((M : ℝ) + 1) ^ 2 := by
  have hrow (d : ℕ) (hd : d ∈ D) :
      (∑ q ∈ D, if F d q then (1 : ℝ) else 0) ≤ if d ≤ M then (M : ℝ) + 1 else 0 := by
    by_cases hdm : d ≤ M
    · rw [if_pos hdm, ← sum_filter]
      have hsub : D.filter (F d) ⊆ range (M + 1) := by
        intro q hq
        exact mem_range.mpr (Nat.lt_succ_of_le (h d hd q (mem_filter.mp hq).1 (mem_filter.mp hq).2).2)
      calc
        _ ≤ ∑ q ∈ range (M + 1), (1 : ℝ) := sum_le_sum_of_subset_of_nonneg hsub (by simp)
        _ = _ := by simp
    · rw [if_neg hdm]
      exact (sum_eq_zero fun q hq => if_neg fun hf => hdm (h d hd q hq hf).1).le
  calc
    _ ≤ ∑ d ∈ D, if d ≤ M then (M : ℝ) + 1 else 0 := sum_le_sum hrow
    _ ≤ ∑ d ∈ range (M + 1), ((M : ℝ) + 1) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hd).2)
    _ = _ := by simp [pow_two]; ring

end
end KcNestedSieve


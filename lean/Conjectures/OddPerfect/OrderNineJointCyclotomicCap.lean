import Mathlib

namespace Conjectures.OddPerfect.OrderNineCapAux

theorem dvd_phi9 (r c : ℕ) (hc : c.Prime) (h : orderOf (r : ZMod c) = 9) :
    c ∣ r ^ 6 + r ^ 3 + 1 := by
  have := Fact.mk hc
  have h9 : (r : ZMod c) ^ 9 = 1 := by
    rw [← h]
    exact pow_orderOf_eq_one _
  have h3 : (r : ZMod c) ^ 3 ≠ 1 := by
    intro h3
    have := orderOf_dvd_of_pow_eq_one h3
    rw [h] at this
    norm_num at this
  have key : ((r : ZMod c) ^ 3 - 1) * ((r : ZMod c) ^ 6 + (r : ZMod c) ^ 3 + 1) = 0 := by
    have e : ((r : ZMod c) ^ 3 - 1) * ((r : ZMod c) ^ 6 + (r : ZMod c) ^ 3 + 1) =
        (r : ZMod c) ^ 9 - 1 := by ring
    rw [e, h9, sub_self]
  have hne : (r : ZMod c) ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr h3
  have h0 : (r : ZMod c) ^ 6 + (r : ZMod c) ^ 3 + 1 = 0 := (mul_eq_zero.mp key).resolve_left hne
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h0

theorem nine_dvd (r c e : ℕ) (hc : c.Prime) (hr : r.Prime) (hdiv : c ∣ (r ^ e).divisors.sum id)
    (h : orderOf (r : ZMod c) = 9) : 9 ∣ e + 1 := by
  have := Fact.mk hc
  rw [Nat.sum_divisors_prime_pow hr] at hdiv
  simp only [id] at hdiv
  have h0 : (∑ i ∈ Finset.range (e + 1), (r : ZMod c) ^ i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ c).mpr hdiv
    push_cast at this
    exact this
  have h1 : (r : ZMod c) ^ (e + 1) = 1 := by
    have := geom_sum_mul (r : ZMod c) (e + 1)
    rw [h0, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  rw [← h]
  exact orderOf_dvd_of_pow_eq_one h1

end Conjectures.OddPerfect.OrderNineCapAux

open Conjectures.OddPerfect.OrderNineCapAux in
theorem Conjectures.OddPerfect.OrderNineJointCyclotomicCap : (by
  classical
  exact
    ∀ (T r : ℕ) (D : Finset ℕ), 0<T → r ∈ T.primeFactors →
        (∀ c ∈ D, c.Prime ∧ Odd c ∧ c≠r ∧
          c ∣ (r^(T.factorization r)).divisors.sum id ∧ orderOf (r : ZMod c)=9) →
        let U := ∏ p ∈ T.primeFactors, p^(min 4 (T.factorization p))
        let P := ∏ c ∈ D, c
        (P ∣ r^6+r^3+1) ∧ P^2≤9*U^3) := by
  intro T r D _ hr hD U P
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hPdvd : P ∣ r ^ 6 + r ^ 3 + 1 := by
    apply Finset.prod_primes_dvd
    · intro c hc
      exact (hD c hc).1.prime
    · intro c hc
      exact dvd_phi9 r c (hD c hc).1 (hD c hc).2.2.2.2
  refine ⟨hPdvd, ?_⟩
  have hU0 : 0 < U := Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)
  rcases D.eq_empty_or_nonempty with hDe | ⟨c, hc⟩
  · have hP1 : P = 1 := by
      show ∏ c ∈ D, c = 1
      rw [hDe, Finset.prod_empty]
    rw [hP1]
    have := pow_pos hU0 3
    omega
  · obtain ⟨hcp, _, _, hcd, hco⟩ := hD c hc
    have h9 := nine_dvd r c (T.factorization r) hcp hrp hcd hco
    have he : 4 ≤ T.factorization r := by omega
    have hU : r ^ 4 ≤ U := by
      have h := Finset.single_le_prod (f := fun p => p ^ (min 4 (T.factorization p)))
        (fun p hp => Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp)) hr
      simp only [min_eq_left he] at h
      exact h
    have hP : P ≤ r ^ 6 + r ^ 3 + 1 := Nat.le_of_dvd (by positivity) hPdvd
    have hr1 : 1 ≤ r := hrp.one_lt.le
    have h3 : r ^ 6 + r ^ 3 + 1 ≤ 3 * r ^ 6 := by
      have a1 : r ^ 3 ≤ r ^ 6 := Nat.pow_le_pow_right hr1 (by norm_num)
      have a2 : 1 ≤ r ^ 6 := Nat.one_le_pow _ _ hr1
      omega
    calc P ^ 2 ≤ (3 * r ^ 6) ^ 2 := Nat.pow_le_pow_left (hP.trans h3) 2
      _ = 9 * (r ^ 4) ^ 3 := by ring
      _ ≤ 9 * U ^ 3 := by
        have := Nat.pow_le_pow_left hU 3
        omega

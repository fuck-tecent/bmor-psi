import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean#L36-L86
-/

namespace SieveParity.WeightedSieveDualsAndRoughChowla
open ArithmeticFunction
open scoped BigOperators

def IsRough (z n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z < p

lemma isRough_iff_primeFactorsList (z n : ℕ) :
    IsRough z n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, z < p :=
  ⟨fun ⟨hn, h⟩ => ⟨hn, fun p hp => let ⟨hpr, hdvd⟩ := (Nat.mem_primeFactorsList hn).mp hp; h p hpr hdvd⟩,
   fun ⟨hn, h⟩ => ⟨hn, fun p hpr hdvd => h p ((Nat.mem_primeFactorsList hn).mpr ⟨hpr, hdvd⟩)⟩⟩

theorem rough_indicator_ramare_absorption (z a q : ℕ) (ha : IsRough z a) :
    IsRough z (a * q) ↔ IsRough z q := by
  refine ⟨fun ⟨haq0, haq⟩ =>
    ⟨right_ne_zero_of_mul haq0, fun p hp hdvd => haq p hp (dvd_mul_of_dvd_right hdvd a)⟩,
    fun ⟨hq0, hq⟩ => ⟨mul_ne_zero ha.1 hq0, fun p hp hdvd => ?_⟩⟩
  rcases hp.dvd_mul.mp hdvd with hpa | hpq
  · exact ha.2 p hp hpa
  · exact hq p hp hpq

def roughIndicator (z n : ℕ) : ℤ := if n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, z < p then 1 else 0

def roughLiouville (z n : ℕ) : ℤ := (-1 : ℤ) ^ n.primeFactorsList.length * roughIndicator z n

theorem roughIndicator_ramare_absorption (z a q : ℕ) (ha : IsRough z a) :
    roughIndicator z (a * q) = roughIndicator z q := by
  have hiff : (a * q ≠ 0 ∧ ∀ p ∈ (a * q).primeFactorsList, z < p) ↔
      (q ≠ 0 ∧ ∀ p ∈ q.primeFactorsList, z < p) := by
    rw [← isRough_iff_primeFactorsList, ← isRough_iff_primeFactorsList]
    exact rough_indicator_ramare_absorption z a q ha
  simp only [roughIndicator, hiff]

theorem roughLiouville_ramare_absorption (z a q : ℕ) (ha : IsRough z a) :
    roughLiouville z (a * q) = (-1 : ℤ) ^ a.primeFactorsList.length * roughLiouville z q := by
  by_cases hq : q = 0
  · simp [hq, roughLiouville, roughIndicator]
  · simp only [roughLiouville, roughIndicator_ramare_absorption z a q ha]
    have hlen : (a * q).primeFactorsList.length = a.primeFactorsList.length + q.primeFactorsList.length := by
      rw [(Nat.perm_primeFactorsList_mul ha.1 hq).length_eq, List.length_append]
    rw [hlen, pow_add, mul_assoc]

theorem roughLiouville_prime_absorption (z p q : ℕ) (hp : p.Prime) (hpz : z < p) :
    roughLiouville z (p * q) = -roughLiouville z q := by
  have hp_rough : IsRough z p :=
    ⟨hp.ne_zero, fun r hr hrd => by rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrd]⟩
  rw [roughLiouville_ramare_absorption z p q hp_rough, Nat.primeFactorsList_prime hp]; simp

end SieveParity.WeightedSieveDualsAndRoughChowla

import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

namespace SieveParity

open ArithmeticFunction

def liouville (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ cardFactors n

theorem liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [liouville, ha, hb, hab, ↓reduceIte, cardFactors_mul ha hb, pow_add]

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp only [liouville, hp.ne_zero, ↓reduceIte, cardFactors_apply_prime hp, pow_one]

theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  simp only [liouville, hn, ↓reduceIte]
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem liouville_eq_moebius_of_squarefree {n : ℕ} (hn : Squarefree n) :
    liouville n = moebius n := by
  simp only [liouville, hn.ne_zero, ↓reduceIte, moebius_apply_of_squarefree hn]

theorem selberg_mimic_nonneg (a b : ℕ) : 0 ≤ 1 - liouville a * liouville b := by
  by_cases ha : a = 0
  · simp [liouville, ha]
  · by_cases hb : b = 0
    · simp [liouville, hb]
    · have h1 : liouville a = 1 ∨ liouville a = -1 := by
        simpa [sq_eq_one_iff] using liouville_sq ha
      have h2 : liouville b = 1 ∨ liouville b = -1 := by
        simpa [sq_eq_one_iff] using liouville_sq hb
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

theorem selberg_mimic_zero_goldbach {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    1 - liouville p * liouville q = 0 := by
  rw [liouville_prime hp, liouville_prime hq]
  norm_num

theorem selberg_mimic_branch2_identity
    {p a₁ b₂ m n : ℕ} (hp : p.Prime) (hb₂ : b₂ ≠ 0) (hn : n ≠ 0) :
    moebius a₁ * moebius m * (1 - liouville (p * a₁ * b₂) * liouville (m * n)) =
      moebius a₁ * moebius m + moebius a₁ ^ 2 * moebius m ^ 2 * liouville b₂ * liouville n := by
  by_cases ha₁ : Squarefree a₁
  · by_cases hm : Squarefree m
    · have ha₁0 : a₁ ≠ 0 := ha₁.ne_zero
      have hm0 : m ≠ 0 := hm.ne_zero
      have hpa : p * a₁ ≠ 0 := mul_ne_zero hp.ne_zero ha₁0
      rw [liouville_mul hpa hb₂, liouville_mul hp.ne_zero ha₁0, liouville_mul hm0 hn,
        liouville_prime hp, liouville_eq_moebius_of_squarefree ha₁,
        liouville_eq_moebius_of_squarefree hm]
      ring
    · simp [moebius_eq_zero_of_not_squarefree hm]
  · simp [moebius_eq_zero_of_not_squarefree ha₁]

theorem selberg_mimic_branch2_fiber_sum
    {S : Finset (ℕ × ℕ × ℕ)} {b₂ n : ℕ}
    (hb₂ : b₂ ≠ 0) (hn : n ≠ 0)
    (hS : ∀ x ∈ S, x.1.Prime) :
    (∑ x ∈ S, moebius x.2.1 * moebius x.2.2 *
        (1 - liouville (x.1 * x.2.1 * b₂) * liouville (x.2.2 * n))) =
      (∑ x ∈ S, moebius x.2.1 * moebius x.2.2) +
        liouville b₂ * liouville n *
          (∑ x ∈ S, moebius x.2.1 ^ 2 * moebius x.2.2 ^ 2) := by
  have hterm :
      ∀ x ∈ S,
        moebius x.2.1 * moebius x.2.2 *
            (1 - liouville (x.1 * x.2.1 * b₂) * liouville (x.2.2 * n)) =
          moebius x.2.1 * moebius x.2.2 +
            liouville b₂ * liouville n * (moebius x.2.1 ^ 2 * moebius x.2.2 ^ 2) := by
    intro x hx
    rw [selberg_mimic_branch2_identity (hS x hx) hb₂ hn]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

end SieveParity

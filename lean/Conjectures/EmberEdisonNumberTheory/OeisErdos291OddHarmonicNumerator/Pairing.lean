import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Formalization of the harmonic pairing used in the Wu–Yan density argument.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/erdos291_wu_yan_unconditional.md
-/

open Finset

namespace OddHarmonic

/-- For `1 ≤ i ≤ p-1` the two terms `(p-1)! / i` and `(p-1)! / (p-i)` add up to a multiple of
the prime `p`, because multiplying their sum by `i * (p-i)` gives `p * (p-1)!` and neither
factor is divisible by `p`. -/
lemma dvd_add_div_sub {p : ℕ} (hp : p.Prime) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    p ∣ (p - 1).factorial / i + (p - 1).factorial / (p - i) := by
  have hp1 := hp.one_lt
  have h1 : i * ((p - 1).factorial / i) = (p - 1).factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hi2)
  have h2 : (p - i) * ((p - 1).factorial / (p - i)) = (p - 1).factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
  have h3 : (p - i) + i = p := Nat.sub_add_cancel (by omega)
  have hkey : i * (p - i) * ((p - 1).factorial / i + (p - 1).factorial / (p - i)) =
      p * (p - 1).factorial := by
    calc i * (p - i) * ((p - 1).factorial / i + (p - 1).factorial / (p - i))
        = (p - i) * (i * ((p - 1).factorial / i)) +
            i * ((p - i) * ((p - 1).factorial / (p - i))) := by ring
      _ = (p - i) * (p - 1).factorial + i * (p - 1).factorial := by rw [h1, h2]
      _ = ((p - i) + i) * (p - 1).factorial := by ring
      _ = p * (p - 1).factorial := by rw [h3]
  have hni : ¬ p ∣ i := by
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hnj : ¬ p ∣ p - i := by
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hdvd : p ∣ i * (p - i) * ((p - 1).factorial / i + (p - 1).factorial / (p - i)) := by
    rw [hkey]
    exact dvd_mul_right p (p - 1).factorial
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact (hni h).elim
    · exact (hnj h).elim
  · exact h

/-- Reindexing the sum by the involution `i ↦ p - i` shows that the sum `A` of the terms
`(p-1)! / i` satisfies `2 * A = ∑ i ∈ Icc 1 (p-1), ((p-1)! / i + (p-1)! / (p-i))`. -/
lemma two_mul_sum_eq_sum_pair {p : ℕ} (hp : p.Prime) :
    2 * (∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i) =
      ∑ i ∈ Icc 1 (p - 1), ((p - 1).factorial / i + (p - 1).factorial / (p - i)) := by
  have hp1 := hp.one_lt
  have hreflect : ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / (p - i) =
      ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i := by
    symm
    apply Finset.sum_nbij' (fun i => p - i) (fun j => p - j)
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      omega
    · intro j hj
      simp only [mem_Icc] at hj
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      have h : p - (p - i) = i := by omega
      rw [h]
  calc 2 * ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i
      = ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i +
          ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i := two_mul _
    _ = ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i +
          ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / (p - i) := by rw [hreflect]
    _ = ∑ i ∈ Icc 1 (p - 1), ((p - 1).factorial / i + (p - 1).factorial / (p - i)) := by
        rw [Finset.sum_add_distrib]

/-- For an odd prime `p`, `p` divides `∑ i ∈ Icc 1 (p-1), (p-1)! / i`. -/
lemma dvd_sum_div_factorial {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    p ∣ ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i := by
  have hdvd2 : p ∣ 2 * ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i := by
    rw [two_mul_sum_eq_sum_pair hp]
    apply Finset.dvd_sum
    intro i hi
    exact dvd_add_div_sub hp (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  rcases (Nat.Prime.dvd_mul hp).1 hdvd2 with h2 | hA
  · obtain ⟨k, hk⟩ := hodd
    have hp1 := hp.one_lt
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · exact hA

/-- Clearing denominators: if the prime `p > n` divides `∑ i ∈ Icc 1 n, n! / i`, then `p`
divides the numerator of `∑ i ∈ Icc 1 n, (1 : ℚ) / i`.  Cross multiplication gives `p ∣ H.num * n!`, and `p` is coprime to `n!`. -/
lemma dvd_num_of_dvd_sum_div_factorial {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (hA : p ∣ ∑ i ∈ Finset.Icc 1 n, n.factorial / i) :
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i).num := by
  set K := n.factorial with hK_def
  set A := ∑ i ∈ Icc 1 n, K / i with hA_def
  set H : ℚ := ∑ i ∈ Icc 1 n, (1 : ℚ) / i with hH_def
  have hjK : ∀ j ∈ Icc 1 n, j ∣ K := fun j hj => by
    rw [hK_def]
    exact Nat.dvd_factorial (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
  have hpK : ¬ p ∣ K := by
    rw [hK_def, hp.dvd_factorial]
    omega
  have hK0 : (K : ℚ) ≠ 0 := by
    rw [hK_def]
    exact_mod_cast (Nat.factorial_pos n).ne'
  have hHA : H = (A : ℚ) / K := by
    apply (eq_div_iff hK0).mpr
    rw [hH_def, hA_def, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (mem_Icc.1 hj).1
      exact_mod_cast (show j ≠ 0 by omega)
    rw [Nat.cast_div (hjK j hj) hj0]
    ring
  have hcross : H.num * (K : ℤ) = (A : ℤ) * (H.den : ℤ) := by
    have h1 : (H.num : ℚ) / (H.den : ℚ) = (A : ℚ) / K := by
      rw [Rat.num_div_den, hHA]
    have hd : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_nz
    rw [div_eq_div_iff hd hK0] at h1
    exact_mod_cast h1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpKZ : ¬ (p : ℤ) ∣ (K : ℤ) := by exact_mod_cast hpK
  have hAZ : (p : ℤ) ∣ (A : ℤ) := Int.natCast_dvd_natCast.mpr hA
  have hdvd : (p : ℤ) ∣ H.num * (K : ℤ) := by
    rw [hcross]
    exact Dvd.dvd.mul_right hAZ (H.den : ℤ)
  have hnum : (p : ℤ) ∣ H.num := (hpZ.dvd_or_dvd hdvd).resolve_right hpKZ
  rw [hH_def] at hnum
  exact hnum

/-- If `p` is an odd prime, then `p` divides the numerator of the `(p-1)`-th harmonic number
`∑ i ∈ Icc 1 (p-1), (1 : ℚ) / i`. -/
theorem odd_prime_dvd_harmonic_num {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / i).num := by
  have hp1 := hp.one_lt
  have hA : p ∣ ∑ i ∈ Icc 1 (p - 1), (p - 1).factorial / i := dvd_sum_div_factorial hp hodd
  exact dvd_num_of_dvd_sum_div_factorial hp (by omega) hA

end OddHarmonic

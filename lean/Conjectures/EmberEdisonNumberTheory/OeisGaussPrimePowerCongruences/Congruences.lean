import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Integer congruence lemmas for the supercongruence route.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences

/-!
# Integer Gauss congruences

For a prime `p` and an integer `a`, the powers `a ^ (m * p ^ r)` satisfy
`a ^ (m * p ^ (r + 1)) ≡ a ^ (m * p ^ r)` modulo `p ^ (r + 1)`. The proof reduces to Fermat's
little theorem for integers and to a single-step lift for `p`-th powers. The congruences are
closed under integer linear combinations, finite sums and pointwise products.
-/

private theorem gauss_dvd_mul_right {a b c : ℤ} (h : a ∣ b) : a ∣ b * c := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u * c, by rw [hu]; ring⟩

private theorem gauss_dvd_mul_left {a b c : ℤ} (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨u, hu⟩ := h
  exact ⟨c * u, by rw [hu]; ring⟩

private theorem gauss_mul_dvd_mul {a b c d : ℤ} (h₁ : a ∣ b) (h₂ : c ∣ d) : a * c ∣ b * d := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  exact ⟨u * v, by rw [hu, hv]; ring⟩

private theorem gauss_dvd_pow {a b : ℤ} (h : a ∣ b) {n : ℕ} (hn : n ≠ 0) : a ∣ b ^ n := by
  obtain ⟨u, hu⟩ := h
  have hpow : a ^ n = a ^ (n - 1) * a := by
    have h1 := pow_succ a (n - 1)
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at h1
  exact ⟨u ^ n * a ^ (n - 1), by rw [hu, mul_pow, hpow]; ring⟩

private theorem gauss_dvd_pow_add_pow_sub {p : ℕ} (hp : p.Prime) (x z : ℤ) (hz : (p : ℤ) ∣ z) :
    (p : ℤ) * z ∣ (x + z) ^ p - x ^ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : (x + z) ^ p =
      (∑ i ∈ Finset.range p, x ^ i * z ^ (p - i) * (p.choose i : ℤ)) + x ^ p := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [hsum, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i < p := Finset.mem_range.mp hi
  cases i with
  | zero =>
    rw [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    have hz1 : z ∣ z ^ (p - 1) := gauss_dvd_pow dvd_rfl (by omega)
    have hz2 : z ^ p = z * z ^ (p - 1) := by
      have h1 := pow_succ' z (p - 1)
      rwa [Nat.sub_add_cancel hp.pos] at h1
    rw [hz2]
    exact gauss_mul_dvd_mul hz hz1
  | succ j =>
    have hc : (p : ℤ) ∣ (p.choose (j + 1) : ℤ) := by
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (k := j + 1) (by omega) hi'
      exact ⟨(q : ℤ), by rw [hq, Nat.cast_mul]⟩
    have hz1 : z ∣ z ^ (p - (j + 1)) := gauss_dvd_pow dvd_rfl (by omega)
    have hz2 : (p : ℤ) * z ∣ (p.choose (j + 1) : ℤ) * z ^ (p - (j + 1)) :=
      gauss_mul_dvd_mul hc hz1
    have hz3 : x ^ (j + 1) * z ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ) =
        x ^ (j + 1) * ((p.choose (j + 1) : ℤ) * z ^ (p - (j + 1))) := by ring
    rw [hz3]
    exact gauss_dvd_mul_left hz2

/-- Single-step lift: `p`-th powers of integers that are congruent modulo `p ^ (k + 1)` are
congruent modulo `p ^ (k + 2)`. -/
theorem gauss_congruence_pow_lift {p k : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : x ≡ y [ZMOD (p : ℤ) ^ (k + 1)]) : x ^ p ≡ y ^ p [ZMOD (p : ℤ) ^ (k + 2)] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  rw [ht, Int.modEq_iff_dvd]
  have h1 : (p : ℤ) ∣ (p : ℤ) ^ (k + 1) := ⟨(p : ℤ) ^ k, pow_succ' (p : ℤ) k⟩
  have hnp : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ (k + 1) * (p : ℤ) := pow_succ (p : ℤ) (k + 1)
  have h2 : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) * ((p : ℤ) ^ (k + 1) * t) := by
    refine ⟨t, ?_⟩
    rw [hnp]
    ring
  exact dvd_trans h2
    (gauss_dvd_pow_add_pow_sub hp x ((p : ℤ) ^ (k + 1) * t) (gauss_dvd_mul_right h1))

/-- Integer Gauss congruence: for a prime `p`, an integer `a` and all `m r : ℕ`,
`a ^ (m * p ^ (r + 1))` and `a ^ (m * p ^ r)` are congruent modulo `p ^ (r + 1)`. -/
theorem gauss_congruence {p : ℕ} (hp : p.Prime) (a : ℤ) (m r : ℕ) :
    a ^ (m * p ^ (r + 1)) ≡ a ^ (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)] := by
  induction r with
  | zero =>
    rw [pow_one, pow_one, pow_zero, mul_one]
    rw [pow_mul]
    exact Int.ModEq.pow_prime_eq_self hp (a ^ m)
  | succ r ih =>
    have h := gauss_congruence_pow_lift hp ih
    have h1 : (a ^ (m * p ^ (r + 1))) ^ p = a ^ (m * p ^ (r + 1 + 1)) := by
      rw [← pow_mul, mul_assoc, ← pow_succ]
    have h2 : (a ^ (m * p ^ r)) ^ p = a ^ (m * p ^ (r + 1)) := by
      rw [← pow_mul, mul_assoc, ← pow_succ]
    rw [h1, h2] at h
    exact h

/-- Gauss congruences are closed under integer linear combinations. -/
theorem gauss_congruence_linear {p : ℕ} (u v : ℕ → ℤ) (c d : ℤ)
    (hu : ∀ m r : ℕ, u (m * p ^ (r + 1)) ≡ u (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)])
    (hv : ∀ m r : ℕ, v (m * p ^ (r + 1)) ≡ v (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]) :
    ∀ m r : ℕ, c * u (m * p ^ (r + 1)) + d * v (m * p ^ (r + 1)) ≡
      c * u (m * p ^ r) + d * v (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)] :=
  fun m r => ((hu m r).mul_left c).add ((hv m r).mul_left d)

/-- Gauss congruences are closed under finite sums. -/
theorem gauss_congruence_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ)
    (hf : ∀ i ∈ s, ∀ m r : ℕ,
      f i (m * p ^ (r + 1)) ≡ f i (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]) :
    ∀ m r : ℕ, (∑ i ∈ s, f i (m * p ^ (r + 1))) ≡ (∑ i ∈ s, f i (m * p ^ r)) [ZMOD (p : ℤ) ^ (r + 1)] := by
  intro m r
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi => Int.modEq_iff_dvd.mp (hf i hi m r)

/-- Gauss congruences are closed under pointwise products. -/
theorem gauss_congruence_mul {p : ℕ} (u v : ℕ → ℤ)
    (hu : ∀ m r : ℕ, u (m * p ^ (r + 1)) ≡ u (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)])
    (hv : ∀ m r : ℕ, v (m * p ^ (r + 1)) ≡ v (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]) :
    ∀ m r : ℕ, u (m * p ^ (r + 1)) * v (m * p ^ (r + 1)) ≡
      u (m * p ^ r) * v (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)] :=
  fun m r => (hu m r).mul (hv m r)

end Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences

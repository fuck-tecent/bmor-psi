import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826ConvolutionCounterexample : (let τ : ℕ → ℚ := fun n ↦ n.divisors.card
  let T : ℕ → ℕ → ℤ := fun n k ↦
    ∑ d ∈ (Nat.gcd n k).divisors, ArithmeticFunction.moebius d * (d : ℤ)
  let a : ℕ → ℚ := fun n ↦
    ((∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors, T j d * T (j + 2) (n / d) : ℤ) : ℚ) / (n : ℚ)
  let base : ℕ → ℚ := fun d ↦ τ d * (ArithmeticFunction.moebius d : ℚ)
  let mask : ℕ → ℚ := fun d ↦
    if d % 4 = 0 ∧ (d / 4) % 2 = 1 ∧ ArithmeticFunction.moebius (d / 4) ≠ 0
    then (ArithmeticFunction.liouville d : ℚ) else 0
  let model : ℚ → ℕ → ℚ := fun κ n ↦
    ∑ d ∈ n.divisors, (base d + κ * mask d) * τ (n / d)
  ∀ κ : ℚ, a 4 ≠ model κ 4 ∨ a 12 ≠ model κ 12) := by
  intro τ T a base mask model κ
  have ha4 : a 4 = 1 := by decide +kernel
  have ha12 : a 12 = 0 := by decide +kernel
  have hlinear (n : ℕ) :
      model κ n = (∑ d ∈ n.divisors, base d * τ (n / d)) +
        κ * (∑ d ∈ n.divisors, mask d * τ (n / d)) := by
    dsimp only [model]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hb4 : (∑ d ∈ (4 : ℕ).divisors, base d * τ (4 / d)) = -1 := by decide +kernel
  have hm4 : (∑ d ∈ (4 : ℕ).divisors, mask d * τ (4 / d)) = 1 := by decide +kernel
  have hb12 : (∑ d ∈ (12 : ℕ).divisors, base d * τ (12 / d)) = 0 := by decide +kernel
  have hm12 : (∑ d ∈ (12 : ℕ).divisors, mask d * τ (12 / d)) = 1 := by decide +kernel
  by_cases h : a 4 = model κ 4
  · right
    rw [ha4, hlinear, hb4, hm4, mul_one] at h
    rw [ha12, hlinear, hb12, hm12, mul_one, zero_add]
    linarith
  · exact Or.inl h

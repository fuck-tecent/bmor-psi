import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioU4CapacityDualQ1.Duality

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py
Finite mass capacity duality for the pure-prime reweighting cap.
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioU4CapacityDualQ1 :
    (let primes := (Finset.range 2310).filter Nat.Prime
    let logp := fun p : ℕ => Real.log p
    let num := ∑ p ∈ primes, logp p
    let den := ∑ p ∈ primes.filter (fun p : ℕ => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)), logp p
    let M := num / den
    let b := fun p : ℕ => if 2 * p ≥ 2310 ∧ (2310 - p).Prime then 0 else M * logp p
    0 < den ∧
    (∀ p ∈ primes, 0 ≤ b p ∧ b p ≤ M * logp p) ∧
    (∀ p ∈ primes, 2 * p ≥ 2310 ∧ (2310 - p).Prime → b p = 0) ∧
    (∑ p ∈ primes, b p = ∑ p ∈ primes, logp p) ∧
    (∃ t : ℝ,
      (∑ p ∈ primes.filter (fun p : ℕ => ¬ (2 * p ≥ 2310 ∧ (2310 - p).Prime)),
        max t 0 * logp p = 1) ∧
      (∑ p ∈ primes, t * logp p = M)) ∧
    (∀ (b' : ℕ → ℝ) (M' : ℝ),
      (∀ p ∈ primes, 0 ≤ b' p) →
      (∀ p ∈ primes, b' p ≤ M' * logp p) →
      (∀ p ∈ primes, 2 * p ≥ 2310 ∧ (2310 - p).Prime → b' p = 0) →
      (∑ p ∈ primes, b' p = ∑ p ∈ primes, logp p) →
      M ≤ M')) := by
  exact VisioU4CapacityDualQ1.capacity_duality

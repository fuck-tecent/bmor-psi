import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioSelbergParityFiber.Fiber

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioSelbergParityFiber :
    (let liouvilleValue := (fun n : ℕ => if n = 0 then (0 : ℤ) else (-1 : ℤ) ^ ArithmeticFunction.cardFactors n)
(∀ p q : ℕ, p.Prime → q.Prime → 1 - liouvilleValue p * liouvilleValue q = 0) ∧
(∀ (S : Finset (ℕ × ℕ × ℕ)) (b n : ℕ), b ≠ 0 → n ≠ 0 →
  (∀ x ∈ S, x.1.Prime) →
  (∑ x ∈ S, ArithmeticFunction.moebius x.2.1 * ArithmeticFunction.moebius x.2.2 *
      (1 - liouvilleValue (x.1 * x.2.1 * b) * liouvilleValue (x.2.2 * n))) =
    (∑ x ∈ S, ArithmeticFunction.moebius x.2.1 * ArithmeticFunction.moebius x.2.2) +
      liouvilleValue b * liouvilleValue n * (∑ x ∈ S, ArithmeticFunction.moebius x.2.1 ^ 2 * ArithmeticFunction.moebius x.2.2 ^ 2))) := by
  exact ⟨fun _ _ hp hq => SieveParity.selberg_mimic_zero_goldbach hp hq,
    fun _ _ _ hb hn hS => SieveParity.selberg_mimic_branch2_fiber_sum hb hn hS⟩

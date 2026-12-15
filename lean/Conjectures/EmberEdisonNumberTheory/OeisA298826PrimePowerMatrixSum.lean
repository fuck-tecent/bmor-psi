import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum.Coefficients

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum : (∀ (p e : ℕ), p.Prime →
    (∑ j ∈ Finset.Icc 1 (p ^ e), ∑ d ∈ (p ^ e).divisors,
      (∑ k ∈ d.divisors.filter (fun k => k ∣ j),
        (ArithmeticFunction.moebius k : ℤ) * (k : ℤ)) *
      (∑ f ∈ ((p ^ e) / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (p ^ e : ℤ) *
      (if e = 0 then 1 else if p = 2 then (e : ℤ) - 1 else 1 - (e : ℤ))) := by
  intro p e hp
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum.a298825_matrix_sum_prime_pow hp

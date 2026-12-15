import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum.Coefficients
import Conjectures.EmberEdisonNumberTheory.OeisA298826Multiplicativity.Multiplicative
import Conjectures.EmberEdisonNumberTheory.OeisA298826LocalSeries.LocalSeries

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826LocalSeries : (∀ (p : ℕ), p.Prime →
      (∑' e : ℕ,
        (Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.a (p ^ e) : ℝ) /
          (p : ℝ) ^ e) =
        if p = 2 then 2 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  intro p hp
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct.tsum_a_prime_pow hp

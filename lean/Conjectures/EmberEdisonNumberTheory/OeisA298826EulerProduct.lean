import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826LocalSeries.LocalSeries
import Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct.EulerProduct

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct : (Summable (fun n : ℕ => |(Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.a n : ℝ)| / (n : ℝ)) ∧
    (∑' n : ℕ, (Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.a n : ℝ) / (n : ℝ)) =
      ∏' p : Nat.Primes, if p.val = 2 then 2 else 1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct.summable_abs_a_div_nat,
    Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct.tsum_a_div_nat_eq_eulerProduct⟩

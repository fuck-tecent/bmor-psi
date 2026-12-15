import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Counting
import Conjectures.EmberEdisonNumberTheory.OeisA298826MatrixCrt.Matrix

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826MatrixCrt : (∀ (n : ℕ), 0 < n →
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (n : ℤ) * ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
      ((ArithmeticFunction.moebius e : ℤ) *
        (ArithmeticFunction.moebius f : ℤ)) *
        (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0)) := by
  intro n hn
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.a298826_matrix_crt n hn

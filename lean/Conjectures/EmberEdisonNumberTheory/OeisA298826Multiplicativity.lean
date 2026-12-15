import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution.Convolution
import Conjectures.EmberEdisonNumberTheory.OeisA298826Multiplicativity.Multiplicative

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826Multiplicativity : (Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G.IsMultiplicative ∧
  ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G).IsMultiplicative) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.isMultiplicative_G, Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.isMultiplicative_a⟩

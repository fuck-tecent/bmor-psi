import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution.Convolution
import Conjectures.EmberEdisonNumberTheory.OeisA298826GPrimePowers.PrimePowers

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826GPrimePowers : (∀ (p e : ℕ), p.Prime →
  Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G (p ^ e) =
    if e = 0 then 1 else if e = 1 then -2 else if e = 2 ∧ p = 2 then 2 else 0) := by
  intro p e hp
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G_apply_prime_pow hp

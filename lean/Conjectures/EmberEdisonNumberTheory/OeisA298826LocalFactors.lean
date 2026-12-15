import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors.LocalFactors

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors : (∀ (p e : ℕ), Nat.Prime p →
  Finset.sum (Finset.range (e + 1)) (fun j ↦
    (if j = 0 then (1 : ℤ) else if j = 1 then -2
     else if j = 2 then (if p = 2 then 2 else 0) else 0) * (((e + 1 : ℕ) : ℤ) - j)) =
    if e = 0 then 1 else if p = 2 then (e : ℤ) - 1 else 1 - (e : ℤ)) := by
  intro p e _
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors.localConv_cases p e

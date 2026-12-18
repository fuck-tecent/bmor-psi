import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisGaussDoldDivisibility.MobiusDivisibility

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/bala_Fkn_family.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisGaussDoldDivisibility : (∀ (f : ℕ → ℤ),
  (∀ (p : ℕ), p.Prime → ∀ (m r : ℕ), 0 < m →
    f (m * p ^ (r + 1)) ≡ f (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]) ↔
  (∀ (n : ℕ), 0 < n →
    (n : ℤ) ∣ n.divisors.sum (fun d => ArithmeticFunction.moebius d * f (n / d)))) := by
  intro f
  exact OeisGaussDold.gauss_iff_dold f

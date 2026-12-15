import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Counting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826Crt : (∀ (e f h n : ℕ), 0 < e → 0 < f → Nat.lcm e f ∣ n →
    ((Finset.Icc 1 n).filter (fun j => e ∣ j ∧ f ∣ j + h)).card =
      if Nat.gcd e f ∣ h then n / Nat.lcm e f else 0) := by
  intro e f h n he hf hn
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.card_solSet e f h n he hf hn

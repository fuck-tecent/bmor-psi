import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPrimeGapPatternMoments.PrimeGaps.PatternMoments

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimeGapPatternMoments :
    (∀ (n : ℕ) (e : Equiv.Perm (Fin n)) (r : Fin n)
      (K : Type*) [AddCommMonoid K] (w : Fin (n + n) → K),
      (∑ i ∈ Finset.univ.filter (fun i => Fin.append id e i = r), w i) =
        w (r.castAdd n) + w ((e.symm r).natAdd n)) := by
  intro n e r K _ w
  exact OAI.LargePrimeGaps.permutedLabels_fiber_sum e r w

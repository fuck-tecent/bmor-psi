import Mathlib
import Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsSecondMoment.DivisorWeights

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAI.
https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean#L2033
-/

theorem Conjectures.EmberEdisonNumberTheory.OpenaiLongGapsSecondMoment : (by
  classical
  exact ∀ (α ι : Type) [Fintype α] [Fintype ι]
      (size : α → ℕ), (∀ p, 1 < size p) → ∀ (k : ℕ)
      (root : (p : α) → Fin k → Fin (size p)), (∀ p, Function.Injective (root p)) →
      ∀ (σ : ι → α → Option (Fin k)), Function.Injective σ → ∀ (c : ι → ℝ) (ε : ℝ),
      let row := fun (p : α) (j : Option (Fin k)) => match j with
        | none => (1 : ℝ)
        | some _ => 1 + ((k : ℝ) - 1) / ((size p : ℝ) - 1)
      let basis := fun (p : α) (j : Option (Fin k)) (t : Fin (size p)) => match j with
        | none => (1 : ℝ)
        | some i => Real.sqrt ((size p : ℝ) - 1) *
            (if t = root p i then -1 else 1 / ((size p : ℝ) - 1))
      (∀ i, (∏ p, row p (σ i p)) - 1 ≤ ε) →
      |Finset.expect Finset.univ (fun (t : (p : α) → Fin (size p)) =>
        (∑ i, c i * (∏ p, basis p (σ i p) (t p))) ^ 2) -
        ∑ i, c i ^ 2| ≤ ε * ∑ i, c i ^ 2) := by
  classical
  intro α ι _ _ size hsize k root hroot σ hσ c ε
  dsimp only
  intro hb
  exact LongGapsBetweenPrimes.indexed_product_second_moment size hsize root hroot σ hσ c ε hb

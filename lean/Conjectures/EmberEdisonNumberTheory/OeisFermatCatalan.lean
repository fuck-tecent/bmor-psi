import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisFermatCatalan.FermatCatalan

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/FermatCatalan.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisFermatCatalan : (by
  exact
    let S : Set (Fin 6 → ℕ) := {f | (∀ i, 0 < f i) ∧
      ({0, 1, 2} : Set (Fin 6)).Pairwise (fun i j => (f i).Coprime (f j)) ∧
      f 0 ^ f 3 + f 1 ^ f 4 = f 2 ^ f 5 ∧
      (∑ i ∈ Finset.Icc 3 5, (1 : ℝ) / f i) < 1}
    ((fun f : Fin 6 → ℕ => (f 0 ^ f 3, f 1 ^ f 4, f 2 ^ f 5)) '' S).Finite ∧
      {f ∈ S | 2 ≤ f 0 ∧ 2 ≤ f 1 ∧ 2 ≤ f 2}.Finite) := by
  exact ⟨FermatCatalanFromAlpoge.fermat_catalan_of_weak OpenAIAbcBridge.platformWeakStatement,
    FermatCatalanFromAlpoge.fermat_catalan_tuples_of_weak OpenAIAbcBridge.platformWeakStatement⟩

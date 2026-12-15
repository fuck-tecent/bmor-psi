import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple.MergeSortWeightedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveStructuralSortWeightedTriple.StructuralSortWeightedTriple

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveStructuralSortWeightedTriple : (∃ (merge : ℕ → List ℕ → List ℕ → List ℕ)
  (pass : List (List ℕ) → List (List ℕ)) (loop : ℕ → List (List ℕ) → List ℕ),
  (∀ xs ys, merge 0 xs ys = ys) ∧
  (∀ n ys, merge (n + 1) [] ys = ys) ∧
  (∀ n x xs, merge (n + 1) (x :: xs) [] = x :: xs) ∧
  (∀ n x xs y ys, merge (n + 1) (x :: xs) (y :: ys) =
    if x ≤ y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys) ∧
  pass [] = [] ∧ (∀ xs, pass [xs] = [xs]) ∧
  (∀ xs ys rest, pass (xs :: ys :: rest) =
    merge (xs.length + ys.length) xs ys :: pass rest) ∧
  loop 0 [] = [] ∧ (∀ xs rest, loop 0 (xs :: rest) = xs) ∧
  (∀ n, loop (n + 1) [] = []) ∧ (∀ n xs, loop (n + 1) [xs] = xs) ∧
  (∀ n xs ys rest, loop (n + 1) (xs :: ys :: rest) = loop n (pass (xs :: ys :: rest))) ∧
  (∀ xs : List ℕ, loop xs.length (xs.map (fun x => [x])) = Landau.sortNats xs)) := by
  refine ⟨Landau.mergeFuel, Landau.mergePairs, Landau.mergeAll, ?_, ?_, ?_, ?_, rfl,
    ?_, ?_, rfl, ?_, ?_, ?_, ?_, Landau.sortNatsFuel_eq_sortNats⟩
  all_goals intros <;> rfl

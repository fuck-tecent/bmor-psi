import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos935Complete
import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos367All
import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos137

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Unconditional935.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts : (by
  exact
    let B := fun n : ℕ => ∏ p ∈ n.factorization.support with 2 ≤ n.factorization p, p ^ n.factorization p
    (∀ ε : ℝ, 0 < ε → ∀ l : ℕ, 1 ≤ l → Filter.Eventually (fun n : ℕ =>
      (B (∏ m ∈ Finset.Icc n (n + l), m) : ℝ) < (n : ℝ) ^ (2 + ε)) Filter.atTop) ∧
    (∀ l : ℕ, 2 ≤ l → Filter.Tendsto
      (fun n : ℕ => (B (∏ m ∈ Finset.Icc n (n + l), m) : ℝ) / (n : ℝ) ^ (l + 1))
      Filter.atTop (nhds 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ e : ℕ → ℝ,
      Asymptotics.IsLittleO Filter.atTop e (1 : ℕ → ℝ) ∧
      Filter.Eventually (fun n : ℕ =>
        ((∏ m ∈ Finset.Ico n (n + k), B m) : ℝ) ≤ (n : ℝ) ^ (2 + e n)) Filter.atTop) ∧
    (∀ k : ℕ, 3 ≤ k →
      {n : ℕ | ∀ p ∈ (∏ x ∈ Finset.Ioc n (n + k), x).primeFactors,
        p ^ 2 ∣ (∏ x ∈ Finset.Ioc n (n + k), x)}.Finite)) := by
  dsimp only
  have h : AbcStatement.AbcInequality := OpenAIAbcBridge.platformWeakStatement
  have h935 := erdos_935_parts_i_and_iii_of_abc h
  refine ⟨h935.1, h935.2, ?_, Erdos137Abc.erdos_137_finite_of_abc h⟩
  simpa only [Nat.cast_prod, Erdos367.B] using Erdos367All.erdos_367_parts_i_of_abc h

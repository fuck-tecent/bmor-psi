import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts.Erdos935Complete
import Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts.Erdos367All
import Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts.Erdos137

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Unconditional935.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos935ConsecutivePowerfulParts : (by
  exact
    let B := fun n : ℕ => ∏ p ∈ n.factorization.support with 2 ≤ n.factorization p,
      p ^ n.factorization p
    (∀ ε : ℝ, 0 < ε → ∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in Filter.atTop,
      (B (∏ m ∈ Finset.Icc n (n + l), m) : ℝ) < (n : ℝ) ^ (2 + ε)) ∧
    (∀ l : ℕ, 2 ≤ l → Filter.Tendsto
      (fun n : ℕ => (B (∏ m ∈ Finset.Icc n (n + l), m) : ℝ) / (n : ℝ) ^ (l + 1))
      Filter.atTop (nhds 0)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ((∏ m ∈ Finset.Ico n (n + k), B m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)) ∧
    ∀ k : ℕ, 3 ≤ k → {n : ℕ | ∀ p ∈ (∏ m ∈ Finset.Ioc n (n + k), m).primeFactors,
      p ^ 2 ∣ ∏ m ∈ Finset.Ioc n (n + k), m}.Finite) := by
  let h : AbcStatement.AbcInequality := Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
  have h935 := erdos_935_parts_i_and_iii_of_abc h
  refine ⟨h935.1, h935.2, ?_, ?_⟩
  · intro k hk
    obtain ⟨e, he, hbound⟩ := Erdos367All.erdos_367_parts_i_of_abc h k hk
    exact ⟨e, (Asymptotics.isLittleO_one_iff (F := ℝ)).mp he, hbound⟩
  · intro k hk
    exact Erdos137Abc.erdos_137_finite_of_abc h k hk

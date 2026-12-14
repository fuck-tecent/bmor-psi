import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedProgressionInputs

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PublishedComplexZeroDensity.lean
Apache License 2.0.
-/

namespace OAI



namespace Ostmann
open scoped Classical BigOperators

structure PrimitiveComplexCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1

noncomputable def PrimitiveComplexCharacter.L (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  @DirichletCharacter.LFunction χ.modulus ⟨χ.positive.ne'⟩ χ.character



structure ComplexZeroEnumeration (χ : PrimitiveComplexCharacter) where
  zeros : ℕ → ℂ
  in_strip : ∀ i, 0 < (zeros i).re ∧ (zeros i).re < 1
  actual_zero : ∀ i, χ.L (zeros i) = 0
  finite_height : ∀ T : ℝ, {i | |(zeros i).im| ≤ T}.Finite

noncomputable def ComplexZeroEnumeration.heightIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) : Finset ℕ := (Z.finite_height T).toFinset

@[simp] theorem ComplexZeroEnumeration.mem_heightIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (T : ℝ) (i : ℕ) :
    i ∈ Z.heightIndices T ↔ |(Z.zeros i).im| ≤ T := Set.Finite.mem_toFinset _

noncomputable def ComplexZeroEnumeration.count {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (σ T : ℝ) : ℕ :=
  ((Z.heightIndices T).filter (fun i => σ ≤ (Z.zeros i).re)).card



def PublishedComplexZeroDensity (Z : ∀ χ, ComplexZeroEnumeration χ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (T σ : ℝ), 2 ≤ T →
    1 / 2 ≤ σ → σ ≤ 1 → ∀ F : Finset PrimitiveComplexCharacter,
    (∀ χ ∈ F, χ.modulus ≤ Q) →
    (∑ χ ∈ F, ((Z χ).count σ T : ℝ)) ≤
      C * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) *
        (Real.log ((Q : ℝ) * T)) ^ 13



def PublishedComplexZeroRegion (Z : ∀ χ, ComplexZeroEnumeration χ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (Q : ℕ), 101 ≤ Q → ∀ T : ℝ, 2 ≤ T →
    ∃ exception : Option PrimitiveComplexCharacter,
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q → some χ ≠ exception →
      ∀ i : ℕ, |((Z χ).zeros i).im| ≤ T →
        c / Real.log (2 * (Q : ℝ) * T) ≤ 1 - ((Z χ).zeros i).re

end Ostmann

end OAI

import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteZeroDensityWeight.Ostmann.ZeroDensity.ActualZeros

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualZeros.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteZeroDensityWeight :
    (by
  classical
  exact ∀ (ι : Type) (s : Finset ι) (gap : ι → ℝ) (M A B u b : ℝ),
    0 < M → 0 ≤ A → 0 ≤ B → 2 * A ≤ M → u ≤ b →
    (∀ i ∈ s, u ≤ gap i ∧ 0 ≤ gap i ∧ gap i ≤ b) →
    (∀ t ∈ Set.Icc u b, (((s.filter fun i => gap i ≤ t).card : ℝ)) ≤ B * Real.exp (A * t)) →
      s.sum (fun i => Real.exp (-M * gap i)) ≤ (⌊M * b⌋₊ + 1 : ℝ) * B * Real.exp (1 - M * u / 2)) := by
  classical
  intro ι s gap M A B u b hM hA hB hMA hub hgap hcount
  exact OAI.Ostmann.ZeroDensity.finite_density_exp_sum_le s gap hM hA hB hMA
    (fun i hi => (hgap i hi).1) (fun i hi => (hgap i hi).2.1) (fun i hi => (hgap i hi).2.2)
    (OAI.Ostmann.ZeroDensity.extend_density_bound s gap hA hB hub (fun i hi => (hgap i hi).2.2) hcount)

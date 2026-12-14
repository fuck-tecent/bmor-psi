import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanCharacterDistanceDivergence.JointDickman.CharacterDistanceDivergence

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterDistanceDivergence.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanCharacterDistanceDivergence :
    (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ R : ℝ, ∀ᶠ X : ℝ in Filter.atTop, ∀ t : ℝ, |t| ≤ X →
      R ≤ ((Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime).sum (fun p =>
        (1 - (χ (p : ZMod q) * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) *
          Complex.I)).re) / (p : ℝ))) := by
  classical
  intro q hq χ hχ R
  filter_upwards [OAI.JointDickman.characterDistanceDivergence q χ hχ R] with X hX
  intro t ht
  specialize hX t ht
  unfold OAI.JointDickman.PublishedInputs.primeDistanceSquared at hX
  refine hX.trans_eq (Finset.sum_congr rfl ?_)
  intro p hp
  rw [OAI.JointDickman.characterArithmetic_prime χ (Finset.mem_filter.mp hp).2]

import Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeCharacterEstimate.JointDickman.ArithmeticInputs
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/CharacterInputs.lean
Apache License 2.0.
-/

namespace OAI



namespace JointDickman

open Finset


noncomputable def squarefreeCharacterSum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z Y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, (squarefreeWeight z n : ℂ) * χ (n : ZMod q)

namespace PublishedInputs



def SquarefreeCharacterEstimateInput : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∀ C D : ℝ, 0 < C → 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧
      ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
        (q : ℝ) ≤ (Real.log Y) ^ C →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖squarefreeCharacterSum χ z Y‖ ≤ K * Y * (Real.log Y) ^ (-D)

end PublishedInputs

end JointDickman

end OAI

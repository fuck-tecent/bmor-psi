import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeCharacterEstimate.JointDickman.SquarefreeCharacterDischarge

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeCharacterDischarge.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeCharacterEstimate :
    (by
  classical
  exact ∀ z C D : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ C → 0 ≤ D →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
      (q : ℝ) ≤ (Real.log Y) ^ C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖(Finset.Ioc 0 ⌊Y⌋₊).sum (fun n =>
          ((if Squarefree n then z ^ ArithmeticFunction.cardFactors n else 0 : ℝ) : ℂ) *
            χ (n : ZMod q))‖ ≤ K * Y * (Real.log Y) ^ (-D)) := by
  classical
  intro z C D hz hz1 hC hD
  simpa only [OAI.JointDickman.squarefreeCharacterSum, OAI.JointDickman.squarefreeWeight,
    ArithmeticFunction.coe_mk] using
      OAI.JointDickman.squarefreeCharacterSum_all_cutoffs hz hz1 hC hD

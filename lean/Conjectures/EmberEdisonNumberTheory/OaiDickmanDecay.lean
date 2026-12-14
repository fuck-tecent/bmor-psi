import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay.JointDickman.Arithmetic.DickmanDistribution

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DickmanDistribution.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay :
    (∃ ρ : ℝ → ℝ, Continuous ρ ∧ Antitone ρ ∧ (∀ t, 0 < ρ t) ∧
      (∀ t, t ≤ 1 → ρ t = 1) ∧
      (∀ t, 1 < t → HasDerivAt ρ (-ρ (t - 1) / t) t) ∧
      (∀ rate : ℝ, Filter.Tendsto (fun t => Real.exp (rate * t) * ρ t) Filter.atTop (nhds 0))) := by
  refine ⟨OAI.Erdos970.NumberTheoryLean.Dickman.rho,
    OAI.Erdos970.NumberTheoryLean.Dickman.rho_continuous,
    OAI.Erdos970.NumberTheoryLean.Dickman.rho_antitone,
    OAI.Erdos970.NumberTheoryLean.Dickman.rho_pos,
    fun _ h => OAI.Erdos970.NumberTheoryLean.Dickman.rho_initial h,
    fun _ h => OAI.Erdos970.NumberTheoryLean.Dickman.rho_hasDerivAt h, ?_⟩
  intro rate
  exact OAI.Erdos970.NumberTheoryLean.DickmanDecay.rho_faster_than_exponential rate

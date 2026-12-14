import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanOrderingFromJointLaw.JointDickman.Amplification.Ordering

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/Ordering.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanOrderingFromJointLaw :
    (by
  classical
  exact
    let count := fun (P : ℕ → Prop) (N : ℕ) => ((Finset.Icc 2 N).filter P).card
    let density := fun (P : ℕ → Prop) (X : ℝ) => (count P ⌊X⌋₊ : ℝ) / X
    let event := fun (a b : ℝ) (n : ℕ) =>
      (n.maxPrimeFac : ℝ) ≤ (n : ℝ)^a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ)^b
    let limit := fun (a b : ℝ) => OAI.Erdos970.NumberTheoryLean.Dickman.rho (1/a) * OAI.Erdos970.NumberTheoryLean.Dickman.rho (1/b)
    (∀ (a b : ℝ), 0 < a → a < 1 → 0 < b → b < 1 →
      Filter.Tendsto (density (event a b)) Filter.atTop (nhds (limit a b))) →
    Filter.Tendsto (density (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac)) Filter.atTop (nhds (1/2)) ∧
    Filter.Tendsto (density (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac)) Filter.atTop (nhds (1/2))) := by
  classical
  intro count density event limit h
  exact ⟨OAI.JointDickman.increasingOrderLaw_of_jointDickmanLaw h,
    OAI.JointDickman.decreasingOrderLaw_of_jointDickmanLaw h⟩

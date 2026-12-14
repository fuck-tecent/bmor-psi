import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMovingThresholds.JointDickman.Amplification.MovingLimit

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MovingLimit.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanMovingThresholds :
    (by
  classical
  exact
    let count := fun (P : ℕ → Prop) (N : ℕ) => ((Finset.Icc 2 N).filter P).card
    let event := fun (a b : ℝ) (base n : ℕ) =>
      (n.maxPrimeFac : ℝ) ≤ (base : ℝ)^a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (base : ℝ)^b
    let fixed := fun (a b : ℝ) (N : ℕ) => (count (event a b N) N : ℝ) / N
    let moving := fun (a b X : ℝ) => (count (fun n => event a b n n) ⌊X⌋₊ : ℝ) / X
    let limit := fun (a b : ℝ) => OAI.Erdos970.NumberTheoryLean.Dickman.rho (1/a) * OAI.Erdos970.NumberTheoryLean.Dickman.rho (1/b)
    (∀ (c d : ℚ), 0 < c → c < 1 → 0 < d → d < 1 →
      Filter.Tendsto (fixed (c : ℝ) (d : ℝ)) Filter.atTop (nhds (limit (c : ℝ) (d : ℝ)))) →
    ∀ (a b : ℝ), 0 < a → a < 1 → 0 < b → b < 1 →
      Filter.Tendsto (moving a b) Filter.atTop (nhds (limit a b))) := by
  classical
  intro count event fixed moving limit hfixed
  apply OAI.JointDickman.jointDickmanLaw_of_rational_fixedScale
  intro c d hc hc1 hd hd1
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [OAI.JointDickman.dickmanCDF, not_le.mpr hc', not_le.mpr hd', ite_false]
  exact hfixed c d hc hc1 hd hd1

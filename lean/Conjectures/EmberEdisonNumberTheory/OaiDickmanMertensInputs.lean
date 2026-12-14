import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/MertensDischarge.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs :
    (by
  classical
  exact
    let primes := fun x : ℝ => (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
    (∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(primes x).sum (fun p => 1 / (p : ℝ)) - Real.log (Real.log x) - M| ≤ C / Real.log x) ∧
    Filter.Tendsto (fun x : ℝ => Real.log x * (primes x).prod (fun p => 1 - 1 / (p : ℝ)))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) := by
  exact ⟨OAI.JointDickman.primeReciprocalMertensInput,
    OAI.JointDickman.primeProductMertensInput⟩

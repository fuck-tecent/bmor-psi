import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanRoughEulerCorrection.JointDickman.Arithmetic.RoughConvolution

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughConvolution.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanRoughEulerCorrection :
    (by
  classical
  exact
    ∀ (E : Finset ℕ) (z : ℝ) (N : ℕ),
      let squarefreeWeight := fun n : ℕ =>
        if Squarefree n then z ^ ArithmeticFunction.cardFactors n else 0
      let correction := fun n : ℕ =>
        if n = 0 then 0 else if n.primeFactors ⊆ E then (-z) ^ ArithmeticFunction.cardFactors n else 0
      (Finset.Ioc 0 N).sum (fun n => if Disjoint n.primeFactors E then squarefreeWeight n else 0) =
        (Finset.Ioc 0 N).sum (fun v => correction v * (Finset.Ioc 0 (N / v)).sum squarefreeWeight)) := by
  intro E z N
  exact OAI.JointDickman.roughSquarefreeWeight_summatory E z N

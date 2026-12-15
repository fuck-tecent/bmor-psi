import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge.PrimeGapsTheory.Variational.MkApprox

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSmoothWitness :
    (∀ (k : ℕ), 2 ≤ k →
    ∀ (θ : ℝ), θ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (ε : ℝ), 0 < ε →
    ∀ (ρ : ℝ), ρ = θ * PrimeGaps.M k / 2 - ε →
    ∃ F : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      tsupport F ⊆ EuclideanSpace.scaledStdSimplex k 1 ∧
      ∃ hmem : MeasureTheory.MemLp F 2
          (MeasureTheory.volume.restrict (EuclideanSpace.scaledStdSimplex k 1)),
        0 < ‖hmem.toLp F‖ ^ 2 ∧
        ∃ δ : ℝ, 0 < δ ∧ ρ * ‖hmem.toLp F‖ ^ 2 <
          (θ / 2 - δ) * (∑ m, PrimeGaps.J m (hmem.toLp F))) := by
  intro k hk θ hθ ε hε ρ hρ
  exact PrimeGaps.maynard_smooth_witness_ineq k hk θ hθ ε hε ρ hρ

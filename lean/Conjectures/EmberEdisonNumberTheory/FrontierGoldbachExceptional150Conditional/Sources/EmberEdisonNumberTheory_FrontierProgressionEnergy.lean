import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierProgressionEnergy_Goldbach_ProgressionSqrt

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy :
    (by
  classical
  exact Goldbach.MovingWindowBound →
    ∀ E ∈ ({Goldbach.sumFailures, Goldbach.diffFailuresAt} : Set (ℕ → Finset ℕ)),
      ∃ (C : ℝ) (B : ℕ), 0 < C ∧
        ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
          A ⊆ (Finset.range H).filter (fun j => n₀ + d * j ∈ E X) →
          (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * X) ^ B *
            (Finset.addEnergy A A : ℝ)) := by
  classical
  intro h E hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl
  · exact Goldbach.rowSumEnergyBound_of h
  · exact Goldbach.rowDiffEnergyBound_of h

import Mathlib

theorem Conjectures.Goldbach.OaiStepIrrationalPair : (by
  classical
  exact
    ∀ t : ℝ, Irrational t → LinearIndependent ℚ ![(t : ℂ), 1]) := by
  intro t ht
  refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
  intro q hq
  change q • (1 : ℂ) = (t : ℂ) at hq
  apply ht
  refine ⟨q, ?_⟩
  simpa [Rat.smul_def] using congrArg Complex.re hq

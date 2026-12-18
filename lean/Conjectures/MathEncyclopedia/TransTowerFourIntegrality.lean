import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences

-- Uses the verified Schanuel consequences of markprizmic1-source, via the project port.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6e207aa/lean/Conjectures/EmberEdisonNumberTheory/OeisSchanuelExponentialConsequences.lean

theorem Conjectures.MathEncyclopedia.TransTowerFourIntegrality : (by
  classical
  exact
    ¬ ∃ (n : ℤ), Real.pi ^ Real.pi ^ Real.pi ^ Real.pi = n) := by
  rintro ⟨n, hn⟩
  exact Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.2.2.2.2.2.2.2.1 (hn.symm ▸ (isAlgebraic_intCast n : IsAlgebraic ℚ (n : ℝ)))

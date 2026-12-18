import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences

-- Uses the verified Schanuel consequences of markprizmic1-source, via the project port.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6e207aa/lean/Conjectures/EmberEdisonNumberTheory/OeisSchanuelExponentialConsequences.lean

theorem Conjectures.MathEncyclopedia.TransTowerFour : (by
  classical
  exact
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (Real.pi ^ Real.pi)))) := by
  exact Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.2.2.2.2.2.2.2.1

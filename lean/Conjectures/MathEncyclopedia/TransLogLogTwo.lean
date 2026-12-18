import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences

-- Uses the verified Schanuel consequences of markprizmic1-source, via the project port.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6e207aa/lean/Conjectures/EmberEdisonNumberTheory/OeisSchanuelExponentialConsequences.lean

theorem Conjectures.MathEncyclopedia.TransLogLogTwo : (by
  classical
  exact
    Transcendental ℚ ((2 : ℝ).log.log)) := by
  exact Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.2.2.2.2.2.2.2.2

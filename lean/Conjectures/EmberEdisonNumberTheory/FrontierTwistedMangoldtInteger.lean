import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger.Goldbach.TwistedMangoldtContour

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger :
    (by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
        K * Real.sqrt ((N : ℝ) + 1) *
          Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2) := by
  classical
  refine ⟨FrontierTwist.primTwistedConst, FrontierTwist.primTwistedConst_pos, ?_⟩
  intro q _ χ hprim N t hN
  have h := FrontierTwist.primitive_twisted_vonMangoldt_bound χ hprim hN t
    (LFunction_eq_zero_re q χ)
  simpa only [FrontierTwist.phase, add_assoc, show (2 : ℝ) + 2 = 4 by norm_num] using h

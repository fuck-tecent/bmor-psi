import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorMoment
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.ImprimitiveConductorWeightLinear

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.BilinearTensorFourthMomentExplicit (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

def primitiveBilinearQFactor (Q : ℕ) : ℝ :=
  2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12

lemma one_le_primitiveBilinearQFactor (Q : ℕ) :
    1 ≤ primitiveBilinearQFactor Q := by
  unfold primitiveBilinearQFactor
  have h : 0 ≤ (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) := by
    positivity
  linarith

end

end AnalyticNumberTheory.LargeSieve

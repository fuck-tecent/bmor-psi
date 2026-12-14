import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorEnergy

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorMoment (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Finset
open scoped BigOperators ArithmeticFunction

noncomputable def divisorSquarePrefix (X : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (1 : ℤ) X, ((t.toNat.divisors.card : ℝ) ^ 2)

def DivisorSquareMomentBound (C : ℝ) : Prop :=
  ∀ X : ℕ, divisorSquarePrefix X ≤
    C * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 3

end AnalyticNumberTheory.LargeSieve

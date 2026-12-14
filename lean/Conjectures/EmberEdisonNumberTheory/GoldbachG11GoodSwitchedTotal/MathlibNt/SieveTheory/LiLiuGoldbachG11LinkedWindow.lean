import Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal.MathlibNt.SieveTheory.LiLiuGoldbachG11PrimeCutoffBoundary
import Conjectures.EmberEdisonNumberTheory.GoldbachG11GoodSwitchedTotal.MathlibNt.SieveTheory.LiLiuGoldbachG11PiLiEndpoints

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachG11LinkedWindow (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def goldbachG11LinkedPrimeWindow (N : ℕ) (ε : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter fun r => r.Prime ∧
    goldbachG11PiLiLo N ε m < (r : ℝ) ∧ (r : ℝ) ≤ goldbachG11PiLiHi N m

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

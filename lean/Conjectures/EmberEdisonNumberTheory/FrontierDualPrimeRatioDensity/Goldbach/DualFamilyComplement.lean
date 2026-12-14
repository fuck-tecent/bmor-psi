import Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatioDensity.Goldbach.DualFamily

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DualFamilyComplement (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DualFamily

open Finset

theorem dual_family_exceptional_sdiff (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (((Finset.univ : Finset (ZMod N)ˣ) \ ratioSet N).card : ℝ) ≤ C * Real.log N ^ 5 := by
  simpa only [Finset.filter_notMem_eq_sdiff] using dual_family_exceptional H

end Goldbach.DualFamily

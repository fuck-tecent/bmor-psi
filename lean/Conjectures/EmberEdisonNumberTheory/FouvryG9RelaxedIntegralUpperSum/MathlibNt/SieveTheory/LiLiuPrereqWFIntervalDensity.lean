import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity
import Mathlib.Analysis.Complex.ExponentialBounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuPrereqWFIntervalDensity (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open Finset
open scoped Classical

def DimensionOneProductBound (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w < z →
    (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

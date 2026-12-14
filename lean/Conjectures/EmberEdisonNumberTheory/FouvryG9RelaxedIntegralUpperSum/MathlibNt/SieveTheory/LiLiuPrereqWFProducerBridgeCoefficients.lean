import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuPrereqWFRounding

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeCoefficients (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset
open scoped Classical

theorem lowerAdmissibleSet_iff_natCeil (L : ℝ) (s : Finset ℕ) :
    LowerAdmissibleSet L s ↔
      ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
        (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < ⌈L⌉₊ := by
  simp only [LowerAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow]

theorem setWeight_eq_natCeil_tests (L : ℝ) (s : Finset ℕ) :
    setWeight L s =
      if s.prod id < ⌈L⌉₊ ∧
          (∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
            (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < ⌈L⌉₊)
      then if Even s.card then 1 else -1
      else 0 := by
  simp only [setWeight, lowerAdmissibleSet_iff_natCeil, Nat.lt_ceil]

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

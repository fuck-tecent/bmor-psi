import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishMediumPnt.PrimeNumberTheoremAnd.MediumPNT

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/PrimeNumberTheoremAnd/MediumPNT.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishMediumPnt :
    (∃ c : ℝ, 0 < c ∧
  Asymptotics.IsBigO Filter.atTop
    (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))) := by
  exact MediumPNT

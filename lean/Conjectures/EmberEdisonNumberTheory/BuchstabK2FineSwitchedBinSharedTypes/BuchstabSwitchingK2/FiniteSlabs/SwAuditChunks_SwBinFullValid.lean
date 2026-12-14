import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinValidSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

structure SwBinFullValid (stepInv j : ℕ) (b : SwBin18) : Prop where
  binValid : SwBin18Valid stepInv j b
  exactCount_eq : 0 < b.exactCount → (swBinPrimes stepInv j).card = b.exactCount
  restCount_nn : 0 ≤ b.restCountSci.mant
  restCount_ge : (((swBinPrimes stepInv j) \ b.small.toFinset).card : ℝ) ≤
    b.restCountSci.val

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

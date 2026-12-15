import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

theorem checkSmallRange_true_of_forall (pm si stride : ℕ) :
    ∀ n j : ℕ,
      (∀ i, j ≤ i → i < j + n → checkSmallBin pm stride i (bins18For si i) = true) →
      checkSmallRange pm si stride n j = true
  | 0, _, _ => rfl
  | n + 1, j, h => by
      have hj : checkSmallBin pm stride j (bins18For si j) = true :=
        h j le_rfl (by omega)
      have htail := checkSmallRange_true_of_forall pm si stride n (j+1)
        (fun i hlo hhi => h i (by omega) (by omega))
      simpa only [checkSmallRange, hj, ↓reduceIte] using htail

theorem checkSmallRange_append (pm si stride : ℕ) {n m j : ℕ}
    (left : checkSmallRange pm si stride n j = true)
    (right : checkSmallRange pm si stride m (j + n) = true) :
    checkSmallRange pm si stride (n + m) j = true := by
  apply checkSmallRange_true_of_forall
  intro i hlow hhigh
  by_cases h : i < j + n
  · exact checkSmallRange_spec pm si stride n j left i hlow h
  · exact checkSmallRange_spec pm si stride m (j + n) right i (by omega) (by omega)

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean#L314
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveRangeSavingSum : (∀ (n b steps start count : ℕ),
      (Landau.recursiveCertificateDataRange n b steps start count).savingSum =
        ∑ i ∈ Finset.Ico start (start + count), (Landau.recursiveCellData n b steps i).saving) := by
  intro n b steps start count
  induction count with
  | zero => simp [Landau.recursiveCertificateDataRange]
  | succ count ih =>
    rw [Landau.recursiveCertificateDataRange_add n b steps start count 1, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (by omega : start ≤ start + count)]
    have hOne :
        (Landau.recursiveCertificateDataRange n b steps (start + count) 1).savingSum =
          (Landau.recursiveCellData n b steps (start + count)).saving := by
      simp [Landau.recursiveCertificateDataRange]
    change
      (Landau.recursiveCertificateDataRange n b steps start count).savingSum +
          (Landau.recursiveCertificateDataRange n b steps (start + count) 1).savingSum = _
    rw [ih, hOne]

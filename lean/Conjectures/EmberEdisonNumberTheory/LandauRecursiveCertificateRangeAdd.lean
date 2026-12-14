import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd : ((∀ n b t start len more : ℕ,
      Landau.recursiveCertificateDataRange n b t start (len + more) =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange n b t start len)
          (Landau.recursiveCertificateDataRange n b t (start + len) more)) ∧
      (∀ n b t : ℕ, Landau.recursiveCertificateDataRange n b t 0 n =
        Landau.recursiveCertificateData n b t)) := by
  exact ⟨Landau.recursiveCertificateDataRange_add, Landau.recursiveCertificateDataRange_full⟩

import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19.Assembly

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19 : (Landau.recursiveCertificateDataRange 1200 300 160 12 8 = ⟨5848929937706, 280989870725, 431559972964, 8⟩) := by
  exact Landau.Cells12Through19.cells_12_to_19

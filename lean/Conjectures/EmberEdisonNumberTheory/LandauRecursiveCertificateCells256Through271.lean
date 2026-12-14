import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Assembly

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271 : (Landau.recursiveCertificateDataRange 1200 300 160 256 16 = ⟨12962806191518, 5397047027320, 3631596516853, 16⟩) := by
  exact Landau.Cells256Through271.cells_256_to_271

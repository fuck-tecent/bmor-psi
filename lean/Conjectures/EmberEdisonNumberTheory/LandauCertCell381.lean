import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauCertCell381.Assemble

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauCertCell381 : (Landau.recursiveCertificateDataRange 1200 300 160 381 1 = ⟨718149155181, 375597738602, 421845071008, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauCertCell381.Assemble.result

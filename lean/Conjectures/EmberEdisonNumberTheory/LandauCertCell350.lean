import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauCertCell350.Assemble

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauCertCell350 : (Landau.recursiveCertificateDataRange 1200 300 160 350 1 = ⟨744696897676, 365330586350, 358423149458, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauCertCell350.Assemble.Result.cell350_certificateDataRange

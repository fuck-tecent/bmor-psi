import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.Cell1Assembly
import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1 : (Landau.recursiveCertificateDataRange 1200 300 160 1 1 = ⟨709978228344, 2315919230, 48904607799, 1⟩) :=
  Landau.Cell1Replay.cell1_certificateDataRange

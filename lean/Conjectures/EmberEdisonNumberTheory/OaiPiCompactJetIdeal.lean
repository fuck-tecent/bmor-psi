import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.LocalAlgebra.IdealModule
import Conjectures.EmberEdisonNumberTheory.OaiPiCompactJetIdeal.Jets.CompactJetIdealCoherent

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Jets/CompactJetIdealCoherent.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiCompactJetIdeal : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (I : X.IdealSheafData),
    (OAI.PiExponentSeshadri.IdealModule.closedModule I).IsFinitePresentation) := by
  exact OAI.PiExponent.CompactJetIdeal.closedModule_isFinitePresentation

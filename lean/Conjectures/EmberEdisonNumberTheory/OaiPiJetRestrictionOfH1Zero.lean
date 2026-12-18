import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Approximation.CoherentTwistPresentation
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.LocalAlgebra.IdealModule
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero.Ampleness.ArchivedJetLifting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupJetSurjectivity.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero : (∀ {X : AlgebraicGeometry.Scheme.{0}}
  (I : X.IdealSheafData) (A : OAI.PiExponentSeshadri.Geometry.LineBundle X) (n : ℕ),
  (∀ z : OAI.PiExponentSeshadri.Geometry.cohomology
    ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor A n).obj (OAI.PiExponentSeshadri.IdealModule.closedModule (I ^ n))) 1, z = 0) →
  Function.Surjective (fun s : OAI.PiExponentSeshadri.Geometry.GlobalSections X (OAI.PiExponentSeshadri.Geometry.modulePow X A.sheaf n) =>
    CategoryTheory.CategoryStruct.comp s
      (CategoryTheory.CategoryStruct.comp (OAI.PiExponentSeshadri.Geometry.moduleTwistUnitIso A n).inv
        ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor A n).map (OAI.PiExponentSeshadri.IdealModule.structureMap (I ^ n).subschemeι))))) := by
  intro X I A n hzero
  exact OAI.PiExponent.BlowupJetSurjectivity.jetRestriction_surjective_of_h1_zero I A n hzero

import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Ampleness.BlowupIdeal
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Approximation.CoherentTwistPresentation
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Approximation.FrameSections
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Approximation.GlobalSectionClearing
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Approximation.OpenBaseChange
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.IdealSheafPowers
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.LineBundleCoherent
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.LineBundleTensor
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.LocalAlgebra.IdealPowerAnnihilator
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.LocalAlgebra.IdealPullbackMap
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.OpenSquare
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Polynomials.FrameCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.CanonicalRecoveryProperties

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/CanonicalRecoveryProperties.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties : (∀ {X Y : AlgebraicGeometry.Scheme.{0}}
      (f : Quiver.Hom Y X) [AlgebraicGeometry.QuasiCompact f]
      (I : X.IdealSheafData) (E : OAI.PiExponentSeshadri.Geometry.LineBundle Y)
      (n : ℕ) (U : X.Opens)
      (ordinary : Quiver.Hom (OAI.PiExponentSeshadri.IdealModule.closedModule (I ^ n))
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj
          (OAI.PiExponentSeshadri.Geometry.modulePow Y E.sheaf n)))
      (e : CategoryTheory.Iso
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj
          (OAI.PiExponentSeshadri.IdealModule.closedModule ((I ^ n).comap f)))
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj
          (OAI.PiExponentSeshadri.Geometry.modulePow Y E.sheaf n)))
      (hordinary : ordinary =
        CategoryTheory.CategoryStruct.comp
          (OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f (I ^ n)) e.hom),
      Function.Bijective (ordinary.app U) ↔
        Function.Bijective
          ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f (I ^ n)).app U)) := by
  intro X Y f _ I E n U ordinary e hordinary
  rw [hordinary]
  have hb := CategoryTheory.ConcreteCategory.bijective_of_isIso (e.hom.app U)
  change Function.Bijective
    (e.hom.app U ∘
      ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f (I ^ n)).app U)) ↔ _
  exact hb.of_comp_iff' _

import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.IdealSheafPowers
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.LocalAlgebra.IdealPullbackMap
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.OpenSquare
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.CanonicalRecoveryProperties
import Conjectures.EmberEdisonNumberTheory.OaiPiGlobalReesRecoveryComparison.Ampleness.GlobalReesRecoveryComparison

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/GlobalReesRecoveryComparison.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiGlobalReesRecoveryComparison : (∀ {X Y Y' : AlgebraicGeometry.Scheme.{0}} {R : CommRingCat.{0}}
      (f : Quiver.Hom Y X) [AlgebraicGeometry.QuasiCompact f]
      (j : Quiver.Hom (AlgebraicGeometry.Spec R) X) [AlgebraicGeometry.IsOpenImmersion j]
      (k : Quiver.Hom Y' Y) [AlgebraicGeometry.IsOpenImmersion k]
      (f' : Quiver.Hom Y' (AlgebraicGeometry.Spec R)) [AlgebraicGeometry.QuasiCompact f']
      (h : CategoryTheory.CategoryStruct.comp k f =
        CategoryTheory.CategoryStruct.comp f' j)
      (I : X.IdealSheafData)
      (J : Ideal R)
      (hcenter : I.comap j = OAI.PiExponentSeshadri.IdealPullback.specIdeal J)
      (n : ℕ) (U : X.Opens) (U' : (AlgebraicGeometry.Spec R).Opens) (V' : Y'.Opens)
      (hj : (AlgebraicGeometry.Scheme.Hom.opensFunctor j).obj U' = U)
      (hk : (AlgebraicGeometry.Scheme.Hom.opensFunctor k).obj V' =
        (TopologicalSpace.Opens.map f.base).obj U)
      (hv : V' = (TopologicalSpace.Opens.map f'.base).obj U'),
      Function.Bijective
        ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f (I ^ n)).app U) ↔
      Function.Bijective
        ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f'
          (OAI.PiExponentSeshadri.IdealPullback.specIdeal (J ^ n))).app U')) := by
  intro X Y Y' R f _ j _ k _ f' _ h I J hcenter n U U' V' hj hk hv
  have hraw := OAI.PiExponent.CanonicalRecoveryProperties.comap_open_square
    f j k f' h (I ^ n) U U' V' hj hk hv
  have hJ : (I ^ n).comap j =
      OAI.PiExponentSeshadri.IdealPullback.specIdeal (J ^ n) := by
    rw [OAI.PiExponentSeshadri.IdealPullback.comap_pow, hcenter,
      ← OAI.PiExponentSeshadri.IdealPullback.specIdeal_pow]
  exact hraw.trans (iff_of_eq (congrArg (fun K => Function.Bijective
    ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f' K).app U')) hJ))

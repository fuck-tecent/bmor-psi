import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.RingTheory.Localization.FractionRing
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry.Lang

 



structure Admissible {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Sp K) (D : Set X) (P : Set (Sp K ⟶ X)) : Prop where
  rational : ∀ x ∈ P, x ≫ p = 𝟙 _
  integral : D = ∅ ∨
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
      (_ : Algebra A K) (_ : IsFractionRing A K)
      (M : Scheme.{0}) (m : M ⟶ Sp A)
      (_ : LocallyOfFiniteType m) (_ : QuasiCompact m)
      (F : Scheme.{0}) (i : F ⟶ M) (v : F ⟶ X),
      IsPullback i (v ≫ p) m (Sp.map (algebraMap A K)) ∧
      (∀ z, v z ∉ D) ∧
      ∀ x ∈ P, ∃ (s : Sp A ⟶ M) (y : Sp K ⟶ F),
        s ≫ m = 𝟙 _ ∧ y ≫ i = Sp.map (algebraMap A K) ≫ s ∧ y ≫ v = x

end OAI.NumberTheory.Vojta.Geometry.Lang

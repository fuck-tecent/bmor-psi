import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition.Geometry_AlgebraicPoint_FieldOfDefinition

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition :
    (∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
        (X : AlgebraicGeometry.Scheme) (π : Quiver.Hom X (AlgebraicGeometry.Sp K))
        (x : AlgebraicGeometry.Scheme.pt X Ω),
      CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.pt.hom x) π =
        AlgebraicGeometry.Sp.map (algebraMap K Ω) →
      ∃ F : IntermediateField K Ω, ∃ y : AlgebraicGeometry.Scheme.pt X F,
        AlgebraicGeometry.Scheme.pt.map y F.val.toRingHom = x ∧
        CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.pt.hom y) π =
          AlgebraicGeometry.Sp.map (algebraMap K F) ∧
        ∀ E : IntermediateField K Ω,
          (∃ z : AlgebraicGeometry.Scheme.pt X E, AlgebraicGeometry.Scheme.pt.map z E.val.toRingHom = x) ↔ F ≤ E) := by
  intro K Ω _ _ _ X π x hx
  let a : OAI.NumberTheory.Vojta.Geometry.AlgPoint π Ω := ⟨x, hx⟩
  refine ⟨a.field, a.desc, a.map_desc, a.desc_over, ?_⟩
  exact fun E => a.defined_iff E

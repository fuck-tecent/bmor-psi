import Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition.Geometry_AlgebraicPoint_FieldOfDefinition
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFiniteFieldOfDefinition.Geometry_AlgebraicPoint_FiniteDefinitionField

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaFiniteFieldOfDefinition :
    (∀ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
      {X : AlgebraicGeometry.Scheme}
      {π : Quiver.Hom X (AlgebraicGeometry.Sp K)}
      [AlgebraicGeometry.IsSeparated π] [AlgebraicGeometry.LocallyOfFiniteType π]
      (x : OAI.NumberTheory.Vojta.Geometry.AlgPoint π Ω), Module.Finite K x.field) := by
  intro K Ω _ _ _ _ X π _ _ x
  infer_instance

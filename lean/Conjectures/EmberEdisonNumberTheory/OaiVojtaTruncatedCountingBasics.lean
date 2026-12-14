import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints.Statements
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geometry_Counting_Discriminant

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics :
    ((∀ (F : Type) [Field F] [NumberField F],
      0 ≤ OAI.NumberTheory.Vojta.normalizedLogDiscriminant F) ∧
    (∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
      (X : AlgebraicGeometry.Scheme) (π : Quiver.Hom X (OAI.NumberTheory.Vojta.sp K))
      (M : OAI.NumberTheory.Vojta.CountingModel π) (x : OAI.NumberTheory.Vojta.Pt π F),
      OAI.NumberTheory.Vojta.count M ∅ x = 0 ∧ ∀ D : Set X, 0 ≤ OAI.NumberTheory.Vojta.count M D x)) := by
  constructor
  · intro F _ _
    exact OAI.NumberTheory.Vojta.Geometry.logDiscr_nonneg (F := F)
  · intro K F _ _ _ _ _ X π M x
    constructor
    · rw [OAI.NumberTheory.Vojta.Comparison.count_eq_geometry]
      exact OAI.NumberTheory.Vojta.Geometry.ReductionModel.count_empty _ _
    · intro D
      rw [OAI.NumberTheory.Vojta.Comparison.count_eq_geometry]
      exact OAI.NumberTheory.Vojta.Geometry.ReductionModel.count_nonneg _ _ _

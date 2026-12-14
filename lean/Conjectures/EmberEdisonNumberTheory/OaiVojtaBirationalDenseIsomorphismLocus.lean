import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBirationalDenseIsomorphismLocus.Geometry_Birational_IsomorphismLocus

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaBirationalDenseIsomorphismLocus :
    (∀ {X Y : AlgebraicGeometry.Scheme} (f : Quiver.Hom X Y),
      AlgebraicGeometry.IsSeparated f → AlgebraicGeometry.IsReduced X →
      (∃ (U : AlgebraicGeometry.Scheme) (i : Quiver.Hom U X),
        AlgebraicGeometry.IsOpenImmersion i ∧ AlgebraicGeometry.IsDominant i ∧
          AlgebraicGeometry.IsOpenImmersion (CategoryTheory.CategoryStruct.comp i f) ∧
            AlgebraicGeometry.IsDominant (CategoryTheory.CategoryStruct.comp i f)) →
      Dense {y : Y | ∃ U : Y.Opens,
        CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict f U) ∧ y ∈ U}) := by
  intro X Y f hsep hred h
  letI := hsep
  letI := hred
  have hd := OAI.NumberTheory.Vojta.Geometry.Birat.dense_isoLocus (f := f) h
  apply hd.mono
  intro y hy
  exact OAI.NumberTheory.Vojta.Geometry.mem_isoLocus.mp hy

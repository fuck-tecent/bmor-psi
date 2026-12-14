import Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition.Geo_Point_Residue
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.NumberTheory.NumberField.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

 

def AlgPoint {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (Ω : Type) [Field Ω] [Algebra K Ω] :=
  {x : X.pt Ω // x.hom ≫ π = Sp.map (algebraMap K Ω)}

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

abbrev support : X := x.val.support

lemma liesOver : π.pt x.val = Sp.pt (algebraMap K Ω) :=
  Scheme.pt.ext x.property

 
def field : IntermediateField K Ω :=
  x.val.evalField.toIntermediateField (K := K) (fun r => by
    apply Scheme.pt.evalField_pt_le π x.val
    rw [x.liesOver, Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
    exact Subfield.subset_closure ⟨r, rfl⟩)

lemma defined_iff (E : IntermediateField K Ω) :
    (∃ y : X.pt E, y.map E.val.toRingHom = x.val) ↔ x.field ≤ E := by
  have he : Set.range E.val.toRingHom = E := Subtype.range_coe
  rw [Scheme.pt.exists_map_field_iff, he, ← x.val.coe_evalField]
  rfl

def fromResidue : X.residueField x.support →+* x.field :=
  x.val.evalRes.codRestrict x.field (fun r => ⟨r, rfl⟩)

lemma fromResidue_surjective : Function.Surjective x.fromResidue := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

 
def desc : X.pt x.field := (X.ptRes x.support).map x.fromResidue

lemma map_desc : x.desc.map x.field.val.toRingHom = x.val := by
  rw [desc, Scheme.pt.map_map]
  exact x.val.ptRes_map_evalRes

lemma support_desc : x.desc.support = x.support := by
  rw [← x.desc.support_map x.field.val.toRingHom, x.map_desc]

lemma desc_over : x.desc.hom ≫ π = Sp.map (algebraMap K x.field) := by
  have : π.pt x.desc = Sp.pt (algebraMap K x.field) := by
    apply Scheme.pt.map_field_injective x.field.val.toRingHom
    dsimp only
    rw [← Scheme.pt.pt_map, x.map_desc, x.liesOver, Sp.pt_map]
    rfl
  exact congrArg Scheme.pt.hom this

instance : IsPreimmersion x.desc.hom := by
  have : IsClosedImmersion (Sp.map x.fromResidue) :=
    IsClosedImmersion.spec_of_surjective _ x.fromResidue_surjective
  rw [desc, Scheme.pt.hom_map]
  infer_instance


end AlgPoint
end OAI.NumberTheory.Vojta.Geometry

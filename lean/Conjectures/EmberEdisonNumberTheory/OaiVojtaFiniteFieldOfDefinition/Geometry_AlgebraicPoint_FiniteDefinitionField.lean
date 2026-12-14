import Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition.Geometry_AlgebraicPoint_FieldOfDefinition

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry
namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

variable [Algebra.IsAlgebraic K Ω] [IsSeparated π] [LocallyOfFiniteType π]

instance : Module.Finite K x.field := by
  have hi : IsIntegralHom (x.desc.hom ≫ π) := by
    rw [x.desc_over]
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hi' := IsIntegralHom.of_comp x.desc.hom π
  have hcl : IsClosedImmersion x.desc.hom :=
    .of_isPreimmersion _ x.desc.hom.isClosedMap.isClosed_range
  have h : IsFinite (x.desc.hom ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [x.desc_over] at h
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp h)

instance [NumberField K] : NumberField x.field :=
  NumberField.of_module_finite K _

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry

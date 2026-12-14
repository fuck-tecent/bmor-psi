import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Conjectures.Erdos.MerelFrobeniusDegree.B06
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

-- Polarization.SectionBound
section

/-!
# A common valuation bound for the sections of a line

For any valuation ring containing the base field, choose a frame around
its center. The section divided by this frame is a regular function there.
A finite cover supplies a single finite set of possible frame values.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Seesaw TopologicalSpace

universe u

/-- The generic values of all sections of a fixed line satisfy a common valuation bound. -/
theorem section_bound {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] [IsProper A.hom] (L : GermLine A.left) :
    let _ := sectionAlgebra A
    ∃ s : Finset A.left.functionField, ∀ a : Coeff A.left, IsSection L a →
      BoundedBy K s (a (genericPoint A.left)) := by
  classical
  let _ := sectionAlgebra A
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  choose U hx hu using L.property
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set A.left))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let η := genericPoint A.left
  let g : A.left → A.left.functionField := fun z => L.val z η
  refine ⟨F.image g, fun a ha V hV => ?_⟩
  obtain ⟨x, h⟩ := valuation_center A V hV
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  obtain ⟨w, hw⟩ := section_on_frame (u := L.val z) (U z) (hu z) ha
  have : Nonempty (U z) := ⟨⟨x, hxz⟩⟩
  have hη : η ∈ U z :=
    ((genericPoint_spec A.left).mem_open_set_iff (U z).isOpen).mpr ⟨x, trivial, hxz⟩
  refine ⟨g z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, _, h (A.left.presheaf.germ (U z) x hxz w), ?_⟩
  rw [A.left.algebraMap_germ_eq_germToFunctionField]
  change a η = (L.val z η : A.left.functionField) * A.left.presheaf.germ (U z) η hη w
  rw [hw η hη, Units.mul_inv_cancel_left]

end MerelFD.Polarization

end

-- Polarization.SectionFiniteType
section

/-!
# Essential finite type of the function field

The structural scalar map factors through the stalk of the base scheme.
The first factor comes from an affine localization and the second is the
stalk map of a morphism locally of finite type.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

private theorem germ_essFiniteType {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) : (X.presheaf.germ U x hx).hom.EssFiniteType := by
  let z : U := ⟨x, hx⟩
  let _ := X.presheaf.algebra_section_stalk z
  have := hU.isLocalization_stalk z
  exact (RingHom.essFiniteType_algebraMap (R := Γ(X, U)) (S := X.presheaf.stalk z)).mpr
    (Algebra.EssFiniteType.of_isLocalization _ (hU.primeIdealOf z).asIdeal.primeCompl)

/-- The function field with the scalar action of the section space is essentially of finite type. -/
theorem section_essFiniteType {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] [LocallyOfFiniteType A.hom] :
    let _ := sectionAlgebra A
    Algebra.EssFiniteType K A.left.functionField := by
  let η := genericPoint A.left
  have hΓ : (Scheme.ΓSpecIso (.of K)).inv.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2).essFiniteType
  have h₁ := germ_essFiniteType ⊤ (isAffineOpen_top _) (A.hom η) trivial
  have h₂ := LocallyOfFiniteType.stalkMap A.hom η
  have h := hΓ.comp (h₁.comp h₂)
  rw [← CommRingCat.hom_comp, A.hom.germ_stalkMap ⊤ η trivial] at h
  exact h

end MerelFD.Polarization

end

-- Polarization.FiniteSections
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Seesaw

universe u

/-- Global sections of a line on a proper integral scheme over a perfect
field form a finite dimensional space. No projectivity is needed. -/
theorem finite_sections {K : Type u} [Field K] [PerfectField K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] [IsProper A.hom] (L : GermLine A.left) :
    FiniteDimensional K (SectionSpace A L) := by
  let _ := sectionAlgebra A
  have := section_essFiniteType A
  obtain ⟨s, hs⟩ := section_bound A L
  exact finite_of_bounded (sectionGeneric A L) (generic_section_injective A L) s
    (fun a => hs a.val a.property)

end MerelFD.Polarization

end

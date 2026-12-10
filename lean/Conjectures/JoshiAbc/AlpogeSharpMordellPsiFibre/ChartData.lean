import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.GenericChart

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

structure PolyChart (F : Type) [Field F] (X : Scheme.{0}) [IsIntegral X] where
  j : PolySpec F ⟶ X
  openImmersion : IsOpenImmersion j
  fieldIso : X.functionField ≅ CommRingCat.of (RatFunc F)
  generic_eq : Spec.map fieldIso.hom ≫ X.fromSpecStalk (genericPoint X) =
    Spec.map (polToField F) ≫ j

namespace PolyChart
variable {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X] (c : PolyChart F X)
instance : IsOpenImmersion c.j := c.openImmersion
abbrev U := c.j.opensRange
theorem affineU : IsAffineOpen c.U := isAffineOpen_opensRange c.j

def openIso : PolySpec F ≅ Spec Γ(X,c.U) := c.j.isoOpensRange ≪≫ c.affineU.isoSpec

def sections : CommRingCat.of (Polynomial F) ≅ Γ(X,c.U) where
  hom := Spec.preimage c.openIso.inv
  inv := Spec.preimage c.openIso.hom
  hom_inv_id := by
    apply Spec.map_injective
    simp [Spec.map_comp]
  inv_hom_id := by
    apply Spec.map_injective
    simp [Spec.map_comp]

theorem spec_sections_comp : Spec.map c.sections.hom ≫ c.j = c.affineU.fromSpec := by
  change Spec.map (Spec.preimage c.openIso.inv) ≫ c.j = _
  rw [Spec.map_preimage]
  change (c.affineU.isoSpec.inv ≫ c.j.isoOpensRange.inv) ≫ c.j = _
  rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, IsAffineOpen.isoSpec_inv_ι]

theorem eta_mem : genericPoint X ∈ c.U := by
  exact ⟨_,genericPoint_eq_of_isOpenImmersion c.j⟩

theorem sections_generic :
    c.sections.hom ≫ X.presheaf.germ c.U (genericPoint X) c.eta_mem ≫ c.fieldIso.hom = polToField F := by
  apply Spec.map_injective
  apply (cancel_mono c.j).mp
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, c.spec_sections_comp]
  change Spec.map c.fieldIso.hom ≫ c.affineU.fromSpecStalk c.eta_mem = _
  rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk, c.generic_eq]

def value (p : Polynomial F) : X.functionField := c.fieldIso.inv (polToField F p)
abbrev t := c.value Polynomial.X

theorem germ_eq (p : Polynomial F) (y : X) (hy : y ∈ c.U) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ c.U y hy (c.sections.hom p)) =
      c.value p := by
  have hne : Nonempty c.U := ⟨⟨_,hy⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]
  apply c.fieldIso.commRingCatIsoToRingEquiv.injective
  change c.fieldIso.hom ((X.presheaf.germ c.U (genericPoint X) c.eta_mem) (c.sections.hom p)) =
    c.fieldIso.hom (c.fieldIso.inv (polToField F p))
  rw [show c.fieldIso.hom (c.fieldIso.inv (polToField F p)) = _ from
    c.fieldIso.commRingCatIsoToRingEquiv.apply_symm_apply _]
  exact congrArg (fun f : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (RatFunc F) => f p) c.sections_generic

theorem regular (p : Polynomial F) (y : X) (hy : y ∈ c.U) : c.value p ∈ PsiFibreCoordinates.LR y :=
  ⟨_,c.germ_eq p y hy⟩

theorem unit_iff (y : X) (hy : y ∈ c.U) (p : Polynomial F) :
    (c.value p ≠ 0 ∧ c.value p ∈ PsiFibreCoordinates.LR y ∧ (c.value p)⁻¹ ∈ PsiFibreCoordinates.LR y) ↔
      y ∈ X.basicOpen (c.sections.hom p) := by
  rw [X.mem_basicOpen' _ ⟨y,hy⟩]
  let a := X.presheaf.germ c.U y hy (c.sections.hom p)
  have ha : algebraMap (X.presheaf.stalk y) X.functionField a = c.value p := c.germ_eq p y hy
  constructor
  · rintro ⟨hn, _, b, hb⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨b, IsFractionRing.injective (X.presheaf.stalk y) X.functionField ?_⟩
    change algebraMap _ X.functionField (a*b) = _
    rw [map_mul, ha, hb, mul_inv_cancel₀ hn, map_one]
  · rintro ⟨v, hv⟩
    have he : (algebraMap (X.presheaf.stalk y) X.functionField) (v : X.presheaf.stalk y) = c.value p := by
      simpa only [hv] using ha
    have hunit := v.isUnit.map (algebraMap (X.presheaf.stalk y) X.functionField)
    refine ⟨he ▸ hunit.ne_zero, c.regular p y hy, ↑(v⁻¹), ?_⟩
    rw [← he, map_units_inv]

end PolyChart
end
end PsiFibre

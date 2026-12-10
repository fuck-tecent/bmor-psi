import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.RationalCurve

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable {F : Type} [Field F]

abbrev SpecK (F : Type) [Field F] := Spec (CommRingCat.of F)
abbrev PolyLine (F : Type) [Field F] := line (SpecK F)
abbrev PolySpec (F : Type) [Field F] := Spec (CommRingCat.of (Polynomial F))
abbrev polToField (F : Type) [Field F] :
    CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (RatFunc F) :=
  CommRingCat.ofHom (algebraMap (Polynomial F) (RatFunc F))

local instance : IsIntegral (PolyLine F) := line_integral F

/-- The chosen field isomorphism remembers the generic point of the actual affine chart. -/
theorem chartFieldExists (F : Type) [Field F] :
    ∃ e : (PolyLine F).functionField ≅ CommRingCat.of (RatFunc F),
      Spec.map e.hom ≫ (PolyLine F).fromSpecStalk (genericPoint (PolyLine F)) =
        Spec.map (polToField F) ≫ affinePolynomial F := by
  let A := CommRingCat.of (Polynomial F)
  have : IsDomain A := inferInstanceAs (IsDomain (Polynomial F))
  let _ : Algebra (Polynomial F) (Spec A).functionField := AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec A
  have _ : IsFractionRing (Polynomial F) (Spec A).functionField := functionField_isFractionRing_of_affine A
  obtain ⟨g, hg⟩ := genericRingIsoOfOpen (affinePolynomial F)
  let a : (Spec A).functionField ≃+* RatFunc F := IsFractionRing.ringEquivOfRingEquiv (.refl (Polynomial F))
  refine ⟨g ≪≫ a.toCommRingCatIso, ?_⟩
  rw [Iso.trans_hom, Spec.map_comp, Category.assoc, hg, ← Category.assoc]
  congr 1
  have ha : (Spec A).fromSpecStalk (genericPoint (Spec A)) =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial F) (Spec A).functionField)) :=
    Spec.fromSpecStalk_eq' A _
  rw [ha, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl (Polynomial F)) p

def fieldChart (F : Type) [Field F] := (chartFieldExists F).choose
theorem fieldChart_spec (F : Type) [Field F] :
    Spec.map (fieldChart F).hom ≫ (PolyLine F).fromSpecStalk (genericPoint (PolyLine F)) =
      Spec.map (polToField F) ≫ affinePolynomial F := (chartFieldExists F).choose_spec

def parameter (F : Type) [Field F] : (PolyLine F).functionField := (fieldChart F).inv RatFunc.X

theorem fieldChart_over (F : Type) [Field F] :
    Spec.map (fieldChart F).hom ≫ (PolyLine F).fromSpecStalk (genericPoint (PolyLine F)) ≫
      PolyLine F ↘ SpecK F = Spec.map (CommRingCat.ofHom (algebraMap F (RatFunc F))) := by
  rw [← Category.assoc, fieldChart_spec, Category.assoc, affinePolynomial_over, ← Spec.map_comp]
  rfl

theorem parameter_ne_constant (c : F) :
    parameter F ≠ (fieldChart F).inv (RatFunc.C c) := by
  intro h
  apply RatFunc.transcendental_X (K := F)
  have eq : (RatFunc.X : RatFunc F) = RatFunc.C c :=
    (fieldChart F).symm.commRingCatIsoToRingEquiv.injective h
  rw [eq]
  exact isAlgebraic_algebraMap _

end
end PsiFibre

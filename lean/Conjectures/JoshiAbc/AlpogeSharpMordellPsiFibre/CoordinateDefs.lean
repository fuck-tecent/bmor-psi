import Mathlib

/- Adapted from the Defs file of AlpogeSharpMordellDiscHeightInfimum on main 47fa4090b. -/

noncomputable section

namespace PsiFibreCoordinates

open AlgebraicGeometry CategoryTheory

abbrev Sch := AlgebraicGeometry.Scheme.{0}

abbrev Pt (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) :=
  {x : AlgebraicGeometry.Spec (CommRingCat.of F) ⟶ X //
    CategoryTheory.CategoryStruct.comp x hom = CategoryTheory.CategoryStruct.id _}

def LR {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) :=
  (algebraMap (X.presheaf.stalk y) X.functionField).range

def gn (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (_ : AlgebraicGeometry.GeometricallyIntegral hom) : ℕ :=
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := (CategoryTheory.CategoryStruct.comp
    (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv
      hom.appTop) (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra
  Module.finrank F ↥(⨅ x : X, Submodule.span F {s | ∃ c ∈ LR x, ∃ u ∈ LR x,
    s = c • KaehlerDifferential.D F X.functionField u})

abbrev A (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    [hInt : AlgebraicGeometry.IsIntegral X] : Algebra F X.functionField :=
  (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp
    (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv hom.appTop)
      (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra

def VA {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y), algebraMap _ X.functionField a = f


end PsiFibreCoordinates

end

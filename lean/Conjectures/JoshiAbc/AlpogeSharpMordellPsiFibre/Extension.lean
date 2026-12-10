import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.ProjectiveModel

namespace PsiFibre

open CategoryTheory AlgebraicGeometry
theorem isoOfGenericIso {S X Y : Scheme.{0}} [S.IsSeparated] [X.Over S] [Y.Over S]
    [IsProper (X ↘ S)] [IsProper (Y ↘ S)] [IsIntegral X] [IsIntegral Y]
    (hx : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hy : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (e : Spec X.functionField ≅ Spec Y.functionField)
    (he : (e.hom ≫ Y.fromSpecStalk (genericPoint Y)) ≫ Y ↘ S =
      X.fromSpecStalk (genericPoint X) ≫ X ↘ S) :
    ∃ i : X ≅ Y, i.hom ≫ Y ↘ S = X ↘ S ∧
      X.fromSpecStalk (genericPoint X) ≫ i.hom = e.hom ≫ Y.fromSpecStalk (genericPoint Y) := by
  let x := X.fromSpecStalk (genericPoint X)
  let y := Y.fromSpecStalk (genericPoint Y)
  change (e.hom ≫ y) ≫ Y ↘ S = x ≫ X ↘ S at he
  have hi : (e.inv ≫ x) ≫ X ↘ S = y ≫ Y ↘ S := by
    rw [Category.assoc, ← he]
    simp
  let f := Scheme.psiFibre_homOfFunctionField hx (e.hom ≫ y) he
  let g := Scheme.psiFibre_homOfFunctionField hy (e.inv ≫ x) hi
  have hf : x ≫ f = e.hom ≫ y := Scheme.psiFibre_fromSpecStalk_homOfFunctionField hx _ he
  have hg : y ≫ g = e.inv ≫ x := Scheme.psiFibre_fromSpecStalk_homOfFunctionField hy _ hi
  let : X.IsSeparated := Scheme.IsSeparated.psiFibre_of_isSeparated (X ↘ S)
  let : Y.IsSeparated := Scheme.IsSeparated.psiFibre_of_isSeparated (Y ↘ S)
  have hfg : f ≫ g = 𝟙 X := by
    apply ext_of_isDominant (ι := X.fromSpecStalk (genericPoint X))
    change x ≫ f ≫ g = x ≫ 𝟙 X
    rw [← Category.assoc, hf, Category.assoc, hg]
    simp
  have hgf : g ≫ f = 𝟙 Y := by
    apply ext_of_isDominant (ι := Y.fromSpecStalk (genericPoint Y))
    change y ≫ g ≫ f = y ≫ 𝟙 Y
    rw [← Category.assoc, hg, Category.assoc, hf]
    simp
  refine ⟨⟨f,g,hfg,hgf⟩, ?_, hf⟩
  change Scheme.psiFibre_homOfFunctionField hx _ he ≫ Y ↘ S = X ↘ S
  rw [← Scheme.Hom.isOver_iff]
  exact Scheme.psiFibre_isOver_homOfFunctionField hx _ he

end PsiFibre

import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Exceptional_LogGeneralType
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.Algebra.Rat
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

 
def sectionsOf {X Y : Scheme.{0}} (f : X ⟶ Y) :=
  { s : Y ⟶ X // s ≫ f = 𝟙 Y }

 
def sectionBC {X Y T : Scheme.{0}} {f : X ⟶ Y} (s : sectionsOf f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.val) (𝟙 T) (by rw [Category.assoc, s.property]; simp)

def IntegralFinitenessTheorem : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (exceptional π D)ᶜ
    let incl := Sp.map (algebraMap K K')
    
    (D = ∅ → Set.Finite {x : Sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := Sp.map (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good}

end OAI.NumberTheory.Vojta.Geometry

import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Exceptional_LogGeneralType
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

 
structure ExceptionalProperties {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  closed : IsClosed (exceptional π D)
  ne_univ : exceptional π D ≠ Set.univ
  subset : D ⊆ exceptional π D
   
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = exceptional p (q ⁻¹' D)
   

  baseChange_algClosed {K : Type} [Field K] [IsAlgClosed K]
      {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      q ⁻¹' exceptional π D = badUnion p (q ⁻¹' D)
  eq_badUnion [IsAlgClosed k] : exceptional π D = badUnion π D
   



  slope {H : X.Line} (h : H.IsAmple) :
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [IsProjective (f ≫ π)]
        [GeometricallyIntegral (f ≫ π)] [Nontrivial Y],
        SNC (f ≫ π) (f ⁻¹' D) → Big (f.lineMap H) →
        f ⁻¹' exceptional π D ≠ Set.univ →
        QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H)

 
structure ExceptionalFacts {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (D : Set X) : Prop where
  geom_iff : GeomLogGeneral π D ↔ LogGeneral π D
   
  big_iff {V : Scheme.{0}} {f : V ⟶ X} (h : Resolves π D f) :
      Big (logCanonical (f ≫ π) (f ⁻¹' D)) ↔ GeomLogGeneral π D
  baseChange {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Sp K} {q : Y ⟶ X}
      {i : Sp K ⟶ Sp k} (h : IsPullback q p π i) :
      GeomLogGeneral p (q ⁻¹' D) ↔ GeomLogGeneral π D
  props : GeomLogGeneral π D → ExceptionalProperties π D

 
def ExceptionalLocusTheorem : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] [GeometricallyIntegral π]
    {D : Set X}, IsClosed D → D ≠ Set.univ → ExceptionalFacts π D

end OAI.NumberTheory.Vojta.Geometry

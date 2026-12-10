import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneDescent
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26ExistenceReduction

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

theorem node_of_etale_neighbour {A : Type} [CommRing A] {X W : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} (u : W ⟶ X) [Etale u] (w : W) {b : A}
    (h : Node (u ≫ f) w b) : Node f (u w) b := by
  obtain ⟨Z,l,r,z,hl,hr,comm,point,cross⟩ := h
  exact ⟨Z,l ≫ u,r,z,inferInstance,hr,(Category.assoc ..).trans comm,congrArg u point,cross⟩

/-- Descent of an étale node chart constructed on any lifted neighbourhood
and over any étale extension of the original base. -/
theorem node_of_lifted_chart {A B : Type} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [Algebra A B] [Algebra.Etale A B] {X W : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (g : W ⟶ Spec (.of B)) (u : W ⟶ X) [Etale u]
    (comm : u ≫ f = g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (w : W) (y : X) (hy : u w = y) (hp : (f y).asIdeal ≠ ⊥)
    (h : B) (hn : Node g w h) : ∃ b : A, Node f y b := by
  have e : (Spec.map (CommRingCat.ofHom (algebraMap A B))) (g w) = f y :=
    ((congrArg (fun k : W ⟶ Spec (.of A) => k w) comm).symm).trans (congrArg f hy)
  have q : (g w).asIdeal.under A ≠ ⊥ := by
    change ((Spec.map (CommRingCat.ofHom (algebraMap A B))) (g w)).asIdeal ≠ ⊥
    rwa [e]
  obtain ⟨b,hb⟩ := node_descends_etale_dedekind q hn
  exact ⟨b,hy ▸ node_of_etale_neighbour u w (comm.symm ▸ hb)⟩

end ParshinThickness

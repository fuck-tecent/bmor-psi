import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27ModelCover

open AlgebraicGeometry CategoryTheory

namespace ParshinThickness

/-- What the affine calculation must supply before descending to the arithmetic model. -/
def LiftedNode {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (y : X) : Prop :=
  ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E)
    (W : Scheme.{0}) (u : W ⟶ X) (g : W ⟶ Spec (.of E)) (w : W) (h : E),
    Etale u ∧ u w = y ∧ u ≫ f = g ≫ Spec.map (CommRingCat.ofHom (algebraMap R E)) ∧ Node g w h

theorem local_to_model {A : Type} [CommRing A] [IsDedekindDomain A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (y : X) (hp : (f y).asIdeal ≠ ⊥)
    (U : X.Opens) (hU : IsAffineOpen U) (hy : y ∈ U)
    (V : (Spec (.of A)).Opens) (hV : IsAffineOpen V) (uv : U ≤ f ⁻¹ᵁ V)
    (h : LiftedNode (R := Γ(Spec (.of A),V)) (Spec.map (f.appLE V U uv)) (hU.primeIdealOf ⟨y,hy⟩)) :
    ∃ b : A, Node f y b := by
  obtain ⟨E, rE, aE, eE, W,u,g,w,h,eu,hw,hf,hn⟩ := h
  let : CommRing E := rE
  let : Algebra (↑Γ(Spec (.of A),V)) E := aE
  let : Algebra.Etale (↑Γ(Spec (.of A),V)) E := eE
  let : Etale u := eu
  obtain ⟨ρ,eρ⟩ := Spec.map_surjective hV.fromSpec
  let := ρ.hom.toAlgebra
  have hbase : Algebra.Etale A Γ(Spec (.of A),V) := by
    change ρ.hom.Etale
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    rw [eρ]
    infer_instance
  let μ := (algebraMap Γ(Spec (.of A),V) E).comp ρ.hom
  let := μ.toAlgebra
  have hμ : μ.Etale := RingHom.Etale.stableUnderComposition _ _ hbase
    (RingHom.etale_algebraMap.mpr inferInstance)
  have : Algebra.Etale A E := hμ
  apply node_of_lifted_chart f g (u ≫ hU.fromSpec) _ w y _ hp h hn
  · rw [Category.assoc, ← hV.SpecMap_appLE_fromSpec f hU uv, ← Category.assoc]
    refine (congrArg (fun k : W ⟶ Spec Γ(Spec (.of A),V) => k ≫ hV.fromSpec) hf).trans ?_
    erw [Category.assoc, ← eρ, ← Spec.map_comp]
    rfl
  · change hU.fromSpec (u w) = y
    rw [hw, hU.fromSpec_primeIdealOf]

end ParshinThickness

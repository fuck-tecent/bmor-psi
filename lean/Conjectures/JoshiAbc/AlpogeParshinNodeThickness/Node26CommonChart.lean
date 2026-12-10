import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Transport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoldbachNode

namespace ParshinThickness

theorem common_node_neighbourhood {A : Type} [CommRing A] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {y : X} {b c : A} (hb : Node f y b) (hc : Node f y c) :
    ∃ (W : Scheme.{0}) (v : W ⟶ Spec (.of (NodeRing b))) (s : W ⟶ Spec (.of (NodeRing c))) (w : W),
      Etale v ∧ Etale s ∧ v ≫ nodeBase b = s ≫ nodeBase c ∧
      nodeBase b (v w) = f y ∧ coordinateCrossing b (v w) ∧ coordinateCrossing c (s w) := by
  obtain ⟨Y,u,v,z,hu,hv,eb,hz,cb⟩ := hb
  obtain ⟨Z,r,s,t,hr,hs,ec,ht,cc⟩ := hc
  obtain ⟨w,hwl,hwr⟩ := Scheme.Pullback.exists_preimage_pullback z t (hz.trans ht.symm)
  let l := pullback.fst u r
  let k := pullback.snd u r
  have sq : l ≫ u = k ≫ r := pullback.condition
  have bEq : nodeBase b (v z) = f y :=
    ((congrArg (fun g : Y ⟶ Spec (.of A) => g z) eb).symm).trans (congrArg f hz)
  refine ⟨pullback u r, l ≫ v, k ≫ s, w, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← eb, ← ec, ← Category.assoc, sq, Category.assoc]
  · change nodeBase b (v (l w)) = _
    rwa [show l w = z from hwl]
  · change coordinateCrossing b (v (l w))
    rwa [show l w = z from hwl]
  · change coordinateCrossing c (s (k w))
    rwa [show k w = t from hwr]

end ParshinThickness

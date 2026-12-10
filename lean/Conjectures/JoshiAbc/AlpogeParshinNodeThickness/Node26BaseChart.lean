import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Rescale
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Necessary
import Mathlib.AlgebraicGeometry.Pullbacks

open AlgebraicGeometry CategoryTheory Limits GoldbachNode

namespace ParshinThickness

variable {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (b : A)

noncomputable def baseNode : NodeRing b →+* NodeRing (ρ b) :=
  nodeMap b ((scalar (ρ b)).comp ρ) (coord (ρ b) 0) (coord (ρ b) 1) (coord_mul _)

theorem baseNode_scalar (a : A) : baseNode ρ b (scalar b a) = scalar (ρ b) (ρ a) := by
  unfold baseNode
  rw [nodeMap_scalar]; rfl

theorem baseNode_coord (i : Fin 2) : baseNode ρ b (coord b i) = coord (ρ b) i := by
  unfold baseNode
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [nodeMap_x]
  · rw [nodeMap_y]

private theorem node_ext' {R D : Type} [CommRing R] [CommRing D] {h : R}
    {f g : NodeRing h →+* D} (hs : ∀ r, f (scalar h r) = g (scalar h r))
    (hc : ∀ i, f (coord h i) = g (coord h i)) : f = g := by
  have he : f.comp (Ideal.Quotient.mk _) = g.comp (Ideal.Quotient.mk _) :=
    MvPolynomial.ringHom_ext hs hc
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun he p

private abbrev Coc := PushoutCocone (CommRingCat.ofHom (scalar b)) (CommRingCat.ofHom ρ)
private theorem compatible (s : Coc ρ b) (r : A) :
    s.inl.hom (scalar b r) = s.inr.hom (ρ r) :=
  congrArg (fun φ : CommRingCat.of A ⟶ s.pt => φ.hom r) s.condition

private noncomputable def extend (s : Coc ρ b) : NodeRing (ρ b) →+* s.pt :=
  nodeMap (ρ b) s.inr.hom (s.inl.hom (coord b 0)) (s.inl.hom (coord b 1))
    (by rw [← map_mul, coord_mul]; exact compatible ρ b s b)

private theorem extend_scalar (s : Coc ρ b) (a : B) :
    extend ρ b s (scalar (ρ b) a) = s.inr.hom a := by unfold extend; rw [nodeMap_scalar]
private theorem extend_coord (s : Coc ρ b) (i : Fin 2) :
    extend ρ b s (coord (ρ b) i) = s.inl.hom (coord b i) := by
  unfold extend
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [nodeMap_x]
  · rw [nodeMap_y]

theorem baseNode_pushout : IsPushout (CommRingCat.ofHom (scalar b)) (CommRingCat.ofHom ρ)
    (CommRingCat.ofHom (baseNode ρ b)) (CommRingCat.ofHom (scalar (ρ b))) where
  w := CommRingCat.hom_ext <| RingHom.ext <| baseNode_scalar ρ b
  isColimit' := ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom (extend ρ b s))
    (fun s => CommRingCat.hom_ext <| node_ext' (fun a => by
        change extend ρ b s (baseNode ρ b (scalar b a)) = _
        rw [baseNode_scalar,extend_scalar,compatible])
      (fun i => by
        change extend ρ b s (baseNode ρ b (coord b i)) = _
        rw [baseNode_coord,extend_coord]))
    (fun s => CommRingCat.hom_ext <| RingHom.ext (extend_scalar ρ b s))
    (fun s m hl hr => CommRingCat.hom_ext <| node_ext' (fun a => by
        change m.hom (scalar (ρ b) a) = extend ρ b s (scalar (ρ b) a)
        rw [extend_scalar]
        exact congrArg (fun k : CommRingCat.of B ⟶ s.pt => k.hom a) hr)
      (fun i => by
        change m.hom (coord (ρ b) i) = extend ρ b s (coord (ρ b) i)
        rw [extend_coord, ←baseNode_coord ρ b i]
        exact congrArg (fun k : CommRingCat.of (NodeRing b) ⟶ s.pt => k.hom (coord b i)) hl))⟩

theorem baseNode_pullback :
    IsPullback (Spec.map (CommRingCat.ofHom (baseNode ρ b)))
      (Spec.map (CommRingCat.ofHom (scalar (ρ b))))
      (Spec.map (CommRingCat.ofHom (scalar b))) (Spec.map (CommRingCat.ofHom ρ)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (baseNode_pushout ρ b)

theorem node_comp_etale_base [Etale (Spec.map (CommRingCat.ofHom ρ))]
    {X : Scheme.{0}} (g : X ⟶ Spec (.of B)) (y : X) (h : Node g y (ρ b)) :
    Node (g ≫ Spec.map (CommRingCat.ofHom ρ)) y b := by
  obtain ⟨Y,u,v,z,hu,hv,hcomm,hy,hcross⟩ := h
  let k := Spec.map (CommRingCat.ofHom (baseNode ρ b))
  have hk : Etale k := MorphismProperty.of_isPullback (P := @Etale)
    (baseNode_pullback ρ b).flip inferInstance
  refine ⟨Y,u,v ≫ k,z,hu,inferInstance,?_,hy,?_⟩
  · rw [← Category.assoc, hcomm, Category.assoc, Category.assoc]
    exact congrArg (v ≫ ·) (baseNode_pullback ρ b).w.symm
  · intro i
    change baseNode ρ b (coord b i) ∈ (v z).asIdeal
    rw [baseNode_coord]
    exact hcross i

end ParshinThickness

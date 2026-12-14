import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T2
import Conjectures.Erdos.MerelGeometricProjector.D16

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

lemma spread [IsIntegral X.left] [LocallyOfFiniteType Y.hom]
    {κ : CommRingCat.of k ⟶ X.left.functionField}
    {x : aff κ ⟶ X} (hx : Generic x) (r : aff κ ⟶ Y) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (_ : Nonempty U.left)
      (j : U ⟶ X) (_ : IsOpenImmersion j.left)
      (F : U ⟶ Y) (η : aff κ ⟶ U), η ≫ j = x ∧ η ≫ F = r := by
  have h : r.left ≫ Y.hom = X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom :=
    (Over.w r).trans ((Over.w x).symm.trans
      (congrArg (fun t => t ≫ X.hom) hx))
  let A := Scheme.PartialMap.ofFromSpecStalk X.hom Y.hom r.left h
  have hu : genericPoint X.left ∈ A.domain :=
    Scheme.PartialMap.mem_domain_ofFromSpecStalk X.hom Y.hom r.left h
  let U := Over.mk (A.domain.ι ≫ X.hom)
  let j : U ⟶ X := Over.homMk A.domain.ι rfl
  let F : U ⟶ Y := Over.homMk A.hom
    (Scheme.PartialMap.ofFromSpecStalk_comp X.hom Y.hom r.left h)
  let a := A.domain.fromSpecStalkOfMem _ hu
  have ha : a ≫ A.domain.ι = x.left := (A.domain.fromSpecStalkOfMem_ι _ hu).trans (Eq.symm hx)
  have h₀ : a ≫ U.hom = (aff κ).hom := by
    change a ≫ A.domain.ι ≫ X.hom = _
    rw [← Category.assoc,ha,Over.w]
  refine ⟨U,⟨⟨genericPoint X.left,hu⟩⟩,j,inferInstanceAs (IsOpenImmersion A.domain.ι),
    F,Over.homMk a h₀,Over.OverMorphism.ext ha,Over.OverMorphism.ext ?_⟩
  exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk X.hom Y.hom r.left h

def Relation {K : Type} [Field K] [IsIntegral Y.left] {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    (G : GroupLaw X) (H : GroupLaw Y) (i : Y ⟶ X)
    (x : aff κ ⟶ X) (r : aff κ ⟶ Y) (n : ℕ) : Prop :=
  ∃ (B : Type) (_inst : Field B) (w : CommRingCat.of k ⟶ CommRingCat.of B)
    (b c : aff w ⟶ aff κ) (t : aff w ⟶ Y),
    let _ := G (aff w)
    let _ := H (aff w)
    center t = genericPoint Y.left ∧ c ≫ x = b ≫ x + t ≫ i ∧ c ≫ r = b ≫ r + n • t

set_option maxHeartbeats 2000000 in
lemma finish [CharZero k] [IsIntegral X.left] [IsIntegral Y.left]
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    {κ : CommRingCat.of k ⟶ X.left.functionField} {x : aff κ ⟶ X} (hx : Generic x)
    (i : Y ⟶ X) (r : aff κ ⟶ Y) (n : ℕ) (h : Relation G H i x r n) :
    let _ := H Y
    ∃ f : X ⟶ Y, Linear G H f ∧ i ≫ f = n • 𝟙 Y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨U,_,j,_,F,η,hx',hr⟩ := spread hx r
  obtain ⟨f,hf,hdiff⟩ := affine_extension G hG H hH j F
  obtain ⟨B,_,w,b,c,t,ht,h₁,h₂⟩ := h
  have e := hdiff _ (c ≫ η) (b ≫ η)
  dsimp only at e
  rw [Category.assoc c,Category.assoc b,hx',Category.assoc c,Category.assoc b,hr,
    h₁,h₂,add_sub_cancel_left,add_sub_cancel_left] at e
  have hdom : IsDominant t.left := by
    refine ⟨fun y => closure_mono ?_ (genericPoint_specializes y).mem_closure⟩
    exact Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint B,ht⟩
  refine ⟨f,hf,Over.OverMorphism.ext ?_⟩
  apply ext_of_isDominant_of_isSeparated Y.hom
    ((Over.w _).trans (Over.w _).symm) t.left
  have hh : t ≫ i ≫ f = t ≫ (n • 𝟙 Y) := by
    rw [← Category.assoc,e,show t ≫ (n • 𝟙 Y) = n • (t ≫ 𝟙 Y) from
      map_nsmul (pull H hH t) n (𝟙 Y),Category.comp_id]
  exact congrArg (fun c => c.left) hh

end
end MGPAuxMerelDifferential.Trace

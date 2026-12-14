import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D5

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E : Type} [Field k] [Field E] {X : Over (Spec (CommRingCat.of k))}

lemma field_stalk (p : Spec (CommRingCat.of k)) :
    ∃ f : CommRingCat.of k ⟶ (Spec (CommRingCat.of k)).presheaf.stalk p,
      Spec.map f = (Spec (CommRingCat.of k)).fromSpecStalk p ∧ f.hom.EssFiniteType := by
  have h : p = closedPoint k := @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
  subst p
  let R := CommRingCat.of k
  refine ⟨(stalkClosedPointIso R).inv,Spec_stalkClosedPointIso R,?_⟩
  apply RingHom.FiniteType.essFiniteType
  apply RingHom.FiniteType.of_surjective
  intro a
  refine ⟨(stalkClosedPointIso R).hom a,?_⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (stalkClosedPointIso R).hom_inv_id) a

lemma ess_stalk [LocallyOfFiniteType X.hom] (x : X.left)
    (v : CommRingCat.of k ⟶ X.left.presheaf.stalk x)
    (hv : Spec.map v = X.left.fromSpecStalk x ≫ X.hom) : v.hom.EssFiniteType := by
  obtain ⟨f,hf,he⟩ := field_stalk (X.hom x)
  have h : v = f ≫ X.hom.stalkMap x := by
    rw [← Spec.map_inj,hv,Spec.map_comp,hf,Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [h]
  exact he.comp (LocallyOfFiniteType.stalkMap X.hom x)

lemma ess_generic [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {v : CommRingCat.of k ⟶ X.left.functionField} {x : aff v ⟶ X}
    (hx : Generic x) : v.hom.EssFiniteType := by
  apply ess_stalk (X := X) (genericPoint X.left)
  rw [← show x.left = _ from hx]
  exact (Over.w x).symm

lemma ess_residue [LocallyOfFiniteType X.hom] (x : X.left)
    (v : CommRingCat.of k ⟶ X.left.residueField x)
    (hv : Spec.map v = X.left.fromSpecResidueField x ≫ X.hom) : v.hom.EssFiniteType := by
  obtain ⟨u,hu⟩ := Spec.map_surjective (X.left.fromSpecStalk x ≫ X.hom)
  have h : v = u ≫ X.left.residue x := by
    rw [← Spec.map_inj,hv,Spec.map_comp,hu,Scheme.fromSpecResidueField,Category.assoc]
  rw [h]
  exact (ess_stalk x u hu).comp
    (RingHom.FiniteType.of_surjective _ (X.left.residue_surjective x)).essFiniteType

lemma minimal_closed {Z : Type} [TopologicalSpace Z] [T0Space Z] [NoetherianSpace Z]
    (A : Set Z) (ha : A.Nonempty) :
    ∃ z ∈ A, ∀ y ∈ A, z ⤳ y → y = z := by
  let c : Z → Closeds Z := fun x => ⟨closure {x},isClosed_closure⟩
  let w : WellFounded ((· < ·) : Closeds Z → Closeds Z → Prop) := wellFounded_lt
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := w.has_min (c '' A) (ha.image c)
  refine ⟨x,hx,fun y hy e => ?_⟩
  have he : c y ≤ c x := e.closure_subset
  have hg : c x ≤ c y := by
    by_contra hn
    exact hm (c y) ⟨y,hy,rfl⟩ (lt_of_le_not_ge he hn)
  exact (Specializes.antisymm (specializes_iff_closure_subset.mpr hg)
    (specializes_iff_closure_subset.mpr he)).eq

end
end MGPAuxMerelDifferential.Trace

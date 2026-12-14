import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D12

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y T : Over (Spec (CommRingCat.of k))}

lemma through_geom (T : Over (Spec (CommRingCat.of k))) (x : T.left) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T)
      (m : Spec (CommRingCat.of L) ⟶ Spec (T.left.residueField x)), Epi m ∧
        m ≫ T.left.fromSpecResidueField x = p.left := by
  let K := T.left.residueField x
  obtain ⟨v,hv⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have _ : CharZero K := (RingHom.charZero_iff v.hom.injective).mp inferInstance
  let L := AlgebraicClosure K
  let m := Spec.map (ar K L)
  let u := v ≫ ar K L
  refine ⟨L,inferInstance,inferInstance,inferInstance,u,
    Over.homMk (m ≫ T.left.fromSpecResidueField x) ?_,m,field_epi (ar K L),rfl⟩
  change (m ≫ T.left.fromSpecResidueField x) ≫ T.hom = Spec.map u
  rw [Category.assoc,← hv]
  exact (Spec.map_comp _ _).symm

lemma ext_geom [AlgebraicGeometry.IsReduced T.left] [IsSeparated Y.hom]
    (a b : T ⟶ Y) (h : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T), p ≫ a = p ≫ b) :
    a = b := by
  apply Over.OverMorphism.ext
  refine ext_of_fromSpecResidueField_eq _ _ Y.hom Set.univ dense_univ ?_
    ((Over.w a).trans (Over.w b).symm)
  intro x _
  obtain ⟨L,_,_,_,u,p,m,_,hm⟩ := through_geom T x
  rw [← cancel_epi m,← Category.assoc,← Category.assoc,hm]
  exact congrArg (fun e => e.left) (h L u p)

lemma surjective_geom (a : U ⟶ T)
    (h : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T),
      ∃ (V : Over (Spec (CommRingCat.of k))) (_ : Nonempty V.left)
        (b : V ⟶ aff u) (q : V ⟶ U), q ≫ a = b ≫ p) :
    Surjective a.left := by
  rw [surjective_iff]
  intro x
  obtain ⟨L,_,_,_,u,p,m,_,hm⟩ := through_geom T x
  obtain ⟨V,hV,b,q,hq⟩ := h L u p
  let z := Classical.arbitrary V.left
  refine ⟨q.left z,?_⟩
  have e : q.left ≫ a.left = b.left ≫ p.left := congrArg (fun e => e.left) hq
  rw [← Scheme.Hom.comp_apply,e,← hm,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

set_option maxHeartbeats 1750000 in
lemma coincidence [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    [IsProper Y.hom] [AlgebraicGeometry.IsReduced T.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Coincides G H i F T := by
  let _ : ∀ V, AddCommGroup (V ⟶ X) := G
  let _ : ∀ V, AddCommGroup (V ⟶ Y) := H
  intro a b c d e
  apply ext_geom
  intro L _ _ _ u p
  rw [pre_sub H hH,pre_sub H hH,← Category.assoc p a,← Category.assoc p b,
    ← Category.assoc p c,← Category.assoc p d]
  apply coincides_field u G hG H hH i F
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ← pre_sub G hG,← pre_sub G hG,e]

end
end MGPAuxMerelDifferential

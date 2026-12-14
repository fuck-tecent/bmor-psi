import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D9
import Conjectures.Erdos.MerelGeometricProjector.D11
import Conjectures.Erdos.MerelGeometricProjector.Pair

namespace MGPAuxMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
open BC
variable {L : Type} [Field L] {X U : Over (Spec (CommRingCat.of L))}

lemma translate_iso (G : GroupLaw X) (hG : Pulls G)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ X) :
    let _ := G X
    IsIso ((𝟙 X + PB.term X ≫ t : X ⟶ X).left) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let α := (𝟙 X + PB.term X ≫ t : X ⟶ X)
  let β := (𝟙 X - PB.term X ≫ t : X ⟶ X)
  have hab : α ≫ β = 𝟙 X := by
    unfold β
    rw [pre_sub G hG,Category.comp_id,← Category.assoc,PB.term_comp]
    unfold α
    abel
  have hba : β ≫ α = 𝟙 X := by
    unfold α
    rw [pre_add G hG,Category.comp_id,← Category.assoc,PB.term_comp]
    unfold β
    abel
  exact ⟨β.left,congrArg (fun e => e.left) hab,congrArg (fun e => e.left) hba⟩

lemma shift_lift [IsIntegral X.left] [Nonempty U.left] (G : GroupLaw X) (hG : Pulls G)
    (i : U ⟶ X) [IsOpenImmersion i.left] {v : CommRingCat.of L ⟶ X.left.functionField}
    (x : aff v ⟶ X) (hx : Generic x) (t : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ X) :
    let _ := G (aff v)
    ∃ y : aff v ⟶ U, y ≫ i = x + PB.term (aff v) ≫ t := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let β := (𝟙 X + PB.term X ≫ (-t) : X ⟶ X)
  have _ : IsIso β.left := translate_iso G hG (-t)
  have _ : IsOpenImmersion (i ≫ β).left := inferInstanceAs (IsOpenImmersion (i.left ≫ β.left))
  obtain ⟨y,hy⟩ := generic_lift (i ≫ β) x hx
  refine ⟨y,?_⟩
  unfold β at hy
  rw [← Category.assoc,pre_add G hG,Category.comp_id,← Category.assoc _ (PB.term X),
    PB.term_comp,pre_neg G hG] at hy
  rw [← hy]
  abel

lemma res_term {R : CommRingCat.{0}} (u : R ⟶ CommRingCat.of L) :
    ∃ e : res (Spec.map u) (Over.mk (𝟙 (Spec (CommRingCat.of L)))) ⟶ aff u, e.left = 𝟙 _ :=
  ⟨Over.homMk (𝟙 _) rfl,rfl⟩

variable {k : Type} [Field k] {Z V : Over (Spec (CommRingCat.of k))}

set_option maxHeartbeats 2400000 in
lemma common_shift [CharZero L] [IsAlgClosed L] [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] [Nonempty V.left]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw Z) (hG : Pulls G) (i : V ⟶ Z) [IsOpenImmersion i.left] :
    ∃ (T : Over (Spec (CommRingCat.of k))) (_ : Nonempty T.left) (p : T ⟶ aff u)
      (_ : Epi p) (a : T ⟶ V),
        let _ := G T
        ∀ t : aff u ⟶ Z, ∃ b : T ⟶ V, (b ≫ i) - (a ≫ i) = p ≫ t := by
  let f := Spec.map u
  let J := law Z f G
  have hJ := pulls f G hG
  let I := act f i
  have _ : IsOpenImmersion I.left := act_open f i
  have _ : Surjective f := by
    rw [surjective_iff]
    exact fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim _ _⟩
  have _ : Nonempty (base V f).left := by
    have h : Surjective (pullback.fst V.hom f) := by infer_instance
    obtain ⟨a,_⟩ := (surjective_iff _).mp h (Classical.arbitrary V.left)
    exact ⟨a⟩
  have _ := integral_group _ hJ
  obtain ⟨v,x,hx⟩ := generic_exists (X := base Z f)
  obtain ⟨a,ha⟩ := generic_lift I x hx
  let P := Over.mk (𝟙 (Spec (CommRingCat.of L)))
  let W := aff v
  let T := res f W
  obtain ⟨e,he⟩ := res_term u
  let p : T ⟶ aff u := liftMap f (PB.term W) ≫ e
  have ep : Epi p := by
    have hl : p.left = Spec.map v := by
      change Spec.map v ≫ e.left = Spec.map v
      rw [he]
      exact Category.comp_id (Spec.map v)
    have _ : Epi p.left := by rw [hl]; exact field_epi (L := (base Z f).left.functionField) v
    exact Over.epi_of_epi_left p
  let _ := G T
  let _ := J W
  refine ⟨T,⟨IsLocalRing.closedPoint (base Z f).left.functionField⟩,p,ep,
    compEquiv V f W a,?_⟩
  intro _ t
  let s := (compEquiv Z f P).symm (e ≫ t)
  obtain ⟨b,hb⟩ := shift_lift J hJ I x hx s
  refine ⟨compEquiv V f W b,?_⟩
  have hxy : (b ≫ I) - (a ≫ I) = PB.term W ≫ s := by rw [hb,ha]; abel
  have h := congrArg (compEquiv Z f W) hxy
  have hm : compEquiv Z f W ((b ≫ I) - (a ≫ I)) =
      compEquiv Z f W (b ≫ I) - compEquiv Z f W (a ≫ I) :=
    map_sub (addEquiv f G W) _ _
  unfold I at hm h
  rw [hm,act_app,act_app,natE] at h
  unfold s at h
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (Category.assoc _ _ _).symm

end
end MGPAuxMerelDifferential

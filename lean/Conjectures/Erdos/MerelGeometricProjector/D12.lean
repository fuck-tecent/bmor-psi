import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D9
import Conjectures.Erdos.MerelGeometricProjector.D11

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k : Type} [Field k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

lemma vertical_diff (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y)
    {Z : Over (Spec (CommRingCat.of k))} (r s : Z ⟶ U)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (h : let _ := G Z; r ≫ i - s ≫ i = PB.term Z ≫ t) :
    let _ := H Z
    Stationary (r ≫ F - s ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  intro _ L _ _ _ v p
  have hv : (p ≫ r) ≫ i - (p ≫ s) ≫ i = PB.term (aff (du v)) ≫ t := by
    rw [Category.assoc,Category.assoc,← pre_sub G hG,h,← Category.assoc,PB.term_comp]
  have he := BC.preserves v G hG H hH i F (p ≫ r) (p ≫ s)
  rw [pre_sub H hH,← Category.assoc p r,← Category.assoc p s]
  apply he
  rw [hv,← Category.assoc,PB.term_comp]

def Coincides (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (T : Over (Spec (CommRingCat.of k))) : Prop :=
  let _ := G T
  let _ := H T
  ∀ a b c d : T ⟶ U, (a ≫ i) - (b ≫ i) = (c ≫ i) - (d ≫ i) →
    (a ≫ F) - (b ≫ F) = (c ≫ F) - (d ≫ F)

set_option maxHeartbeats 1800000 in
lemma coincides_closed [CharZero k] [IsAlgClosed k]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Coincides G H i F (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
  let P := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  have _ := integral_group G hG
  intro a b c d he
  let t := (a ≫ i) - (b ≫ i)
  let j := (PB.term U ≫ t) + i
  let V := PB.obj i j
  let r := PB.fst i j
  let s := PB.snd i j
  have hj (z w : P ⟶ U) (h : (z ≫ i) - (w ≫ i) = t) : z ≫ i = w ≫ j := by
    have hw : w ≫ PB.term U = 𝟙 P := Over.OverMorphism.ext (Over.w w)
    unfold j
    rw [pre_add G hG,← Category.assoc,hw,Category.id_comp,← h,sub_add_cancel]
  let x := PB.lift i j a b (hj a b rfl)
  let y := PB.lift i j c d (hj c d he.symm)
  have _ : Nonempty V.left := ⟨x.left (IsLocalRing.closedPoint k)⟩
  have _ : IsOpenImmersion s.left := by
    change IsOpenImmersion (Limits.pullback.snd i.left j.left)
    infer_instance
  have _ : IsIntegral V.left := isIntegral_of_isOpenImmersion (s.left ≫ i.left)
  have hr : (r ≫ i) - (s ≫ i) = PB.term V ≫ t := by
    rw [PB.condition]
    unfold j
    rw [pre_add G hG,← Category.assoc,PB.term_comp,add_sub_cancel_right]
  obtain ⟨q,hq⟩ := stationary_const _ (vertical_diff G hG H hH i F r s t hr)
  have e : x ≫ (r ≫ F - s ≫ F) = y ≫ (r ≫ F - s ≫ F) := by
    rw [← hq,← Category.assoc,← Category.assoc,PB.term_comp,PB.term_comp]
  rw [pre_sub H hH,pre_sub H hH,← Category.assoc x r,← Category.assoc x s,
    ← Category.assoc y r,← Category.assoc y s] at e
  simpa only [r,s,x,y,PB.lift_fst,PB.lift_snd] using e

set_option maxHeartbeats 1900000 in
lemma coincides_field {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) : Coincides G H i F (aff u) := by
  let v := Spec.map u
  let P := aff (𝟙 (CommRingCat.of L))
  let _ := G (aff u)
  let _ := H (aff u)
  let _ := BC.law X v G P
  let _ := BC.law Y v H P
  have _ := BC.act_open v i
  have hC := coincides_closed _ (BC.pulls v G hG) _ (BC.pulls v H hH)
    (BC.act v i) (BC.act v F)
  have ht : P = Over.mk (𝟙 _) := by unfold P aff; rw [Spec.map_id]
  have hp : Coincides (BC.law X v G) (BC.law Y v H) (BC.act v i) (BC.act v F) P := by
    rw [ht]
    exact hC
  let β := BC.point u (Category.comp_id u) U
  intro a b c d e
  obtain ⟨a,rfl⟩ := β.surjective a
  obtain ⟨b,rfl⟩ := β.surjective b
  obtain ⟨c,rfl⟩ := β.surjective c
  obtain ⟨d,rfl⟩ := β.surjective d
  have hc := hp a b c d (by
    apply (BC.point u (Category.comp_id u) X).injective
    unfold v
    simp only [BC.point_sub _ _ G hG,BC.point_linear]
    exact e)
  have h := congrArg (BC.point u (Category.comp_id u) Y) hc
  unfold v at h
  simp only [BC.point_sub _ _ H hH,BC.point_linear] at h
  exact h

end
end MGPAuxMerelDifferential

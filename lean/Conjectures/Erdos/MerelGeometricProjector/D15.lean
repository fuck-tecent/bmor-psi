import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D13
import Conjectures.Erdos.MerelGeometricProjector.D14

namespace MGPAuxMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

lemma descend_vertical {W : Over (Spec (CommRingCat.of k))}
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y)
    (δ : W ⟶ X) [Smooth δ.left] [QuasiCompact δ.left] [Surjective δ.left]
    (r s : W ⟶ U) (hd : let _ := G W; (r ≫ i) - (s ≫ i) = δ) :
    let _ := H W
    ∃ f : X ⟶ Y, δ ≫ f = (r ≫ F) - (s ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  have _ : Smooth W.hom := by rw [← Over.w δ]; infer_instance
  let P := PB.obj δ δ
  let l := PB.fst δ δ
  let m := PB.snd δ δ
  have _ : Smooth P.hom := by
    change Smooth (pullback.snd δ.left δ.left ≫ W.hom)
    infer_instance
  have _ := MGPAuxMPTLocalGeometry.reduced_scheme P.hom
  have he : l ≫ ((r ≫ F) - (s ≫ F)) = m ≫ ((r ≫ F) - (s ≫ F)) := by
    rw [pre_sub H hH,pre_sub H hH,← Category.assoc l r,← Category.assoc l s,
      ← Category.assoc m r,← Category.assoc m s]
    apply coincidence G hG H hH i F
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      ← pre_sub G hG,← pre_sub G hG,hd]
    exact PB.condition δ δ
  apply Transfer.descend δ (by infer_instance)
  intro T a b hab
  have h := congrArg (fun z : P ⟶ Y => PB.lift δ δ a b hab ≫ z) he
  simpa only [l,m,← Category.assoc,PB.lift_fst,PB.lift_snd] using h

def Difference (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (f : X ⟶ Y) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (a b : T ⟶ U),
    let _ := G T
    let _ := H T
    ((a ≫ i) - (b ≫ i)) ≫ f = (a ≫ F) - (b ≫ F)

set_option maxHeartbeats 2800000 in
lemma descent [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    ∃ f : X ⟶ Y, Difference G H i F f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let P := PB.prod U X
  let l := PB.left U X
  let m := PB.right U X
  let j : P ⟶ X := m + l ≫ i
  let W := PB.obj i j
  let r := PB.fst i j
  let v := PB.snd i j
  let s := v ≫ l
  let δ := v ≫ m
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : Smooth U.hom := by rw [← Over.w i]; infer_instance
  have _ : QuasiCompact U.hom := by rw [← Over.w i]; infer_instance
  have _ : Smooth m.left := by
    change Smooth (pullback.snd U.hom X.hom)
    infer_instance
  have _ : QuasiCompact m.left := by
    change QuasiCompact (pullback.snd U.hom X.hom)
    infer_instance
  have _ : Smooth P.hom := by rw [← Over.w m]; infer_instance
  have _ : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have _ : IsOpenImmersion v.left := by
    change IsOpenImmersion (pullback.snd i.left j.left)
    infer_instance
  have _ : Smooth δ.left := by change Smooth (v.left ≫ m.left); infer_instance
  have _ : QuasiCompact δ.left := by change QuasiCompact (v.left ≫ m.left); infer_instance
  have hd : (r ≫ i) - (s ≫ i) = δ := by
    rw [PB.condition]
    change (v ≫ (m + l ≫ i)) - ((v ≫ l) ≫ i) = v ≫ m
    rw [pre_add G hG,Category.assoc,add_sub_cancel_right]
  have lift (T : Over (Spec (CommRingCat.of k))) (a b : T ⟶ U) :
      ∃ p : T ⟶ W, p ≫ r = a ∧ p ≫ s = b := by
    let t := (a ≫ i) - (b ≫ i)
    have h : a ≫ i = PB.pair b t ≫ j := by
      unfold j l m
      rw [pre_add G hG,← Category.assoc,PB.pair_left,PB.pair_right]
      exact (sub_add_cancel _ _).symm
    exact ⟨PB.lift i j a (PB.pair b t) h,PB.lift_fst ..,by
      unfold s v l
      rw [← Category.assoc,PB.lift_snd,PB.pair_left]⟩
  have _ : Surjective δ.left := by
    apply surjective_geom
    intro L _ _ _ u p
    obtain ⟨T,hT,q,_,a,ha⟩ := common_shift u G hG i
    obtain ⟨b,hb⟩ := ha p
    obtain ⟨z,hr,hs⟩ := lift T b a
    exact ⟨T,hT,q,z,by rw [← hd,pre_sub G hG,← Category.assoc z r,
      ← Category.assoc z s,hr,hs,hb]⟩
  obtain ⟨f,hf⟩ := descend_vertical G hG H hH i F δ r s hd
  refine ⟨f,?_⟩
  intro T a b
  obtain ⟨z,hr,hs⟩ := lift T a b
  have h : z ≫ δ ≫ f = z ≫ ((r ≫ F) - (s ≫ F)) := by rw [hf]
  rw [← hd,← Category.assoc,pre_sub G hG,pre_sub H hH,
    ← Category.assoc z r,← Category.assoc z s,← Category.assoc z r,← Category.assoc z s,hr,hs] at h
  exact h

end
end MGPAuxMerelDifferential

import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D15

namespace MGPAuxMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

omit [CharZero k] [IsProper Y.hom] in
set_option maxHeartbeats 1700000 in
lemma linear_field [Nonempty U.left] {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) {f : X ⟶ Y}
    (hf : Difference G H i F f) (x y : aff u ⟶ X) :
    let _ := G (aff u)
    let _ := H (aff u)
    (x + y) ≫ f = x ≫ f + y ≫ f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨T,_,p,_,a,ha⟩ := common_shift u G hG i
  obtain ⟨b,hb⟩ := ha y
  obtain ⟨c,hc⟩ := ha (x+y)
  rw [pre_add G hG] at hc
  have hx : (c ≫ i) - (b ≫ i) = p ≫ x := by
    calc
      _ = ((c ≫ i) - (a ≫ i)) - ((b ≫ i) - (a ≫ i)) := by abel
      _ = _ := by rw [hc,hb,add_sub_cancel_right]
  rw [← cancel_epi p,pre_add H hH,← Category.assoc p x,← Category.assoc p y,
    ← Category.assoc p (x+y),pre_add G hG,← hc,← hx,← hb,hf T,hf T,hf T]
  abel

set_option maxHeartbeats 1700000 in
lemma linear_diff [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) {f : X ⟶ Y}
    (hf : Difference G H i F f) : Linear G H f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let P := PB.prod X X
  let r := PB.left X X
  let s := PB.right X X
  have _ : Smooth P.hom := by
    change Smooth (pullback.snd X.hom X.hom ≫ X.hom)
    infer_instance
  have _ := MGPAuxMPTLocalGeometry.reduced_scheme P.hom
  have h : (r+s) ≫ f = r ≫ f + s ≫ f := by
    apply ext_geom
    intro L _ _ _ u p
    rw [← Category.assoc,pre_add G hG,pre_add H hH,← Category.assoc p r,
      ← Category.assoc p s]
    exact linear_field u G hG H hH i F hf _ _
  intro T x y
  have ht := congrArg (fun z : P ⟶ Y => PB.pair x y ≫ z) h
  rw [← Category.assoc,pre_add G hG,pre_add H hH,
    ← Category.assoc (PB.pair x y) r,← Category.assoc (PB.pair x y) s] at ht
  unfold r s at ht
  rw [PB.pair_left,PB.pair_right] at ht
  exact ht

theorem affine_extension [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    ∃ f : X ⟶ Y, Linear G H f ∧ Difference G H i F f := by
  obtain ⟨f,hf⟩ := descent G hG H hH i F
  exact ⟨f,linear_diff G hG H hH i F hf,hf⟩

end
end MGPAuxMerelDifferential

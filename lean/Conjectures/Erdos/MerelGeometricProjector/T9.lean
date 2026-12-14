import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T2
import Conjectures.Erdos.MerelGeometricProjector.T4
import Conjectures.Erdos.MerelGeometricProjector.D14

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open BC
variable {k L Ω B : Type} [Field k] [Field L] [Field Ω] [Field B]
    {Y : Over (Spec (CommRingCat.of k))}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {u : CommRingCat.of k ⟶ CommRingCat.of Ω}

lemma fiber_surj (Y : Over (Spec (CommRingCat.of k)))
    (d : CommRingCat.of L ⟶ CommRingCat.of Ω) (hd : δ ≫ d = u) :
    Surjective (pair (stem Y u ≫ sc d hd) (coord Y u)).left := by
  let r := (pair (stem Y u ≫ sc d hd) (coord Y u)).left
  have h₁ : r ≫ pullback.fst Y.hom (Spec.map δ) = pullback.fst Y.hom (Spec.map u) :=
    congrArg (fun m => m.left) (coord_pair (stem Y u ≫ sc d hd) (coord Y u))
  have h₂ : pullback.snd Y.hom (Spec.map u) ≫ Spec.map d =
      r ≫ pullback.snd Y.hom (Spec.map δ) :=
    congrArg (fun m => m.left) (stem_pair (stem Y u ≫ sc d hd) (coord Y u)).symm
  have h : IsPullback (pullback.snd Y.hom (Spec.map u)) r
      (Spec.map d) (pullback.snd Y.hom (Spec.map δ)) := by
    refine IsPullback.of_bot ?_ h₂ (IsPullback.of_hasPullback Y.hom (Spec.map δ)).flip
    rw [h₁,← Spec.map_comp,hd]
    exact (IsPullback.of_hasPullback _ _).flip
  have e : Surjective (Spec.map d) := by
    rw [surjective_iff]
    intro z
    exact ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩
  exact MorphismProperty.of_isPullback (P := @Surjective) h e

lemma project_generic {P Q : Over (Spec (CommRingCat.of k))}
    [IsIntegral P.left] [IsIntegral Q.left] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (p : aff w ⟶ P) (hp : center p = genericPoint P.left)
    (q : P ⟶ Q) (hq : Surjective q.left) :
    center (p ≫ q) = genericPoint Q.left := by
  obtain ⟨t,ht⟩ := (surjective_iff _).mp hq (genericPoint Q.left)
  change q.left (center p) = _
  rw [hp]
  exact generic_image q.left ht

set_option maxHeartbeats 2200000 in
lemma shift_generic [IsIntegral (Fiber Y u).left]
    (H : GroupLaw Y) (hH : Pulls H)
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    (t : aff (u ≫ w) ⟶ Fiber Y u)
    (ht : center t = genericPoint (Fiber Y u).left)
    (hs : t ≫ stem Y u = sc w (u := u) rfl)
    (z : aff u ⟶ Y) :
    let _ := H (aff (u ≫ w))
    center (pair (sc w (u := u) rfl) (t ≫ coord Y u + sc w (u := u) rfl ≫ z)) =
      genericPoint (Fiber Y u).left := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let f := Spec.map u
  let V := base Y f
  let O := Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
  let J := law Y f H
  have hJ := pulls f H hH
  let _ := J V
  obtain ⟨e,he⟩ := res_term u
  let b := (compEquiv Y f O).symm (e ≫ z)
  let β := (𝟙 V + PB.term V ≫ b : V ⟶ V)
  let r := liftMap f β
  have _ : IsIso β.left := translate_iso J hJ b
  have hr : Surjective r.left := inferInstanceAs (Surjective β.left)
  have hr₁ : r ≫ coord Y u = coord Y u + stem Y u ≫ z := by
    have hj : liftMap f (PB.term V) ≫ e = stem Y u := by
      apply Over.OverMorphism.ext
      change V.hom ≫ e.left = V.hom
      rw [he]
      exact Category.comp_id V.hom
    have hh : compEquiv Y f V β = compEquiv Y f V (𝟙 V) +
        compEquiv Y f V (PB.term V ≫ b) := map_add (addEquiv f H V) _ _
    have hc : compEquiv Y f V (𝟙 V) = coord Y u :=
      Over.OverMorphism.ext (Category.id_comp _)
    have hβ : compEquiv Y f V β = r ≫ coord Y u := by
      have hl := natE f β (𝟙 V)
      rw [Category.comp_id,hc] at hl
      exact hl
    rw [hβ,hc,natE] at hh
    unfold b at hh
    rw [Equiv.apply_symm_apply,← Category.assoc _ e,hj] at hh
    exact hh
  have hr₂ : r ≫ stem Y u = stem Y u := Over.OverMorphism.ext (Over.w β)
  have heq : t ≫ r = pair (sc w (u := u) rfl)
      (t ≫ coord Y u + sc w (u := u) rfl ≫ z) := by
    apply fiber_ext
    · rw [coord_pair,Category.assoc,hr₁,pre_add H hH,← Category.assoc t _ z,hs]
    · rw [stem_pair,Category.assoc,hr₂,hs]
  dsimp only
  rw [← heq]
  exact project_generic t ht r hr

lemma joint_generic_shift [IsIntegral (Fiber Y u).left] [IsIntegral (Fiber Y δ).left]
    (H : GroupLaw Y) (hH : Pulls H)
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    (t : aff (u ≫ w) ⟶ Fiber Y u)
    (ht : center t = genericPoint (Fiber Y u).left)
    (hs : t ≫ stem Y u = sc w (u := u) rfl)
    (d : CommRingCat.of L ⟶ CommRingCat.of Ω) (hd : δ ≫ d = u) (z : aff u ⟶ Y) :
    let _ := H (aff (u ≫ w))
    center (pair (sc (d ≫ w) (u := δ) (by rw [← Category.assoc,hd]))
      (t ≫ coord Y u + sc w (u := u) rfl ≫ z)) = genericPoint (Fiber Y δ).left := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let y := t ≫ coord Y u + sc w (u := u) rfl ≫ z
  let a := pair (sc w (u := u) rfl) y
  have h := project_generic a (shift_generic H hH t ht hs z) _ (fiber_surj Y d hd)
  have heq : a ≫ pair (stem Y u ≫ sc d hd) (coord Y u) =
      pair (sc (d ≫ w) (u := δ) (by rw [← Category.assoc,hd])) y := by
    unfold a
    apply fiber_ext
    · rw [coord_pair,Category.assoc,coord_pair,coord_pair]
    · rw [stem_pair,Category.assoc,stem_pair,← Category.assoc,stem_pair,sc_comp]
  rw [heq] at h
  exact h

end
end MGPAuxMerelDifferential.Trace

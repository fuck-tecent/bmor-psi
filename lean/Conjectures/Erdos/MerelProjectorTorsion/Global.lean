import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Eq
import Conjectures.Erdos.MerelProjectorTorsion.Clopen

namespace MerelProjNorm.Diagram
open CategoryTheory AlgebraicGeometry

variable {S : Scheme.{0}} {X Y Z : Over S} {n : ℕ} (P : Diagram X Y Z n)
  [IsProper P.r.left] [IsProper P.K.hom] [Mono P.u]

set_option maxHeartbeats 1600000 in
lemma kernel (hN : P.NormRule)
    [IsOpenImmersion P.inc.left] [IsClosedImmersion P.inc.left]
    [TopologicalSpace.NoetherianSpace P.K.left]
    [IsIso (P.inc.left ≫ P.K.hom).fromNormalization]
    [Surjective P.mX.left] [Flat P.mX.left] [QuasiCompact P.mX.left]
    (T : Over S) (a b : T ⟶ X) :
    let _ := P.G T
    a ≫ P.q = b ≫ P.q ↔ ∃ z : T ⟶ Y, z ≫ P.i = a-b := by
  let _ : ∀ U : Over S, AddCommGroup (U ⟶ X) := P.G
  let _ : ∀ U : Over S, AddCommGroup (U ⟶ Z) := P.D
  have hK {U : Over S} (x : U ⟶ P.K) (y : U ⟶ Y) :
      x.left ≫ P.K.hom.toNormalization =
        (y ≫ P.inc).left ≫ P.K.hom.toNormalization ↔
      ∃ z : U ⟶ Y, z ≫ P.inc = x := by
    have hw : x.left ≫ P.K.hom = y.left ≫ P.inc.left ≫ P.K.hom := by rw [Over.w,Over.w,Over.w]
    change x.left ≫ P.K.hom.toNormalization =
      (y.left ≫ P.inc.left) ≫ P.K.hom.toNormalization ↔ _
    rw [Category.assoc, fiber_iff P.K.hom P.inc.left x.left y.left hw]
    constructor
    · rintro ⟨z,hz⟩
      exact over_factor P.inc x z hz
    · rintro ⟨z,rfl⟩
      exact ⟨z.left,rfl⟩
  obtain ⟨U,t,c,he,hte,_⟩ := Transfer.cover P.mX b
  have hc : c ≫ P.mX = t ≫ b := he.symm
  have all (hr : a ≫ P.r = b ≫ P.r) :=
    P.local_kernel hN hK (t ≫ a) (t ≫ b) c hc (by rw [Category.assoc,Category.assoc,hr])
  constructor
  · intro h
    have hr : a ≫ P.r = b ≫ P.r := by
      rw [← P.q_l,← Category.assoc,h,Category.assoc]
    obtain ⟨u,hu⟩ := (all hr).mp (by rw [Category.assoc,Category.assoc,h])
    rw [← pre_sub P.G P.g] at hu
    have : IsClosedImmersion P.i.left := P.ci
    have : Mono P.i := Over.mono_of_mono_left P.i
    obtain ⟨z,hz⟩ := Transfer.descend t hte u (by
      intro R l r e
      apply (cancel_mono P.i).mp
      rw [Category.assoc,Category.assoc,hu,← Category.assoc,e,Category.assoc])
    refine ⟨z,Transfer.cancelCover t hte _ _ ?_⟩
    rw [← Category.assoc,hz,hu]
  · rintro ⟨z,hz⟩
    have hr : a ≫ P.r = b ≫ P.r := by
      apply sub_eq_zero.mp
      rw [← post_sub P.hr,← hz,P.ri]
    apply Transfer.cancelCover t hte
    rw [← Category.assoc,← Category.assoc]
    refine (all hr).mpr ⟨t ≫ z,?_⟩
    rw [Category.assoc,hz,pre_sub P.G P.g]

end MerelProjNorm.Diagram

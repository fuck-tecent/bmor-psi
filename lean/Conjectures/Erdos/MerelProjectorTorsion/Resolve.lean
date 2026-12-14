import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Geometry
import Conjectures.Erdos.MerelProjectorTorsion.Global
import Conjectures.Erdos.MerelProjectorTorsion.DescGroup
import Conjectures.Erdos.MerelProjectorTorsion.Geometric

namespace MerelProjNorm
open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k]
variable {X Y Z : Over (Spec (CommRingCat.of k))}

def Good (X : Over (Spec (CommRingCat.of k))) (G : GroupLaw X) : Prop :=
  IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧ Pulls G

lemma multiplication {G : GroupLaw X} (hX : Good X G) {g : ℕ} (hg : 1 ≤ g)
    (hx : topologicalKrullDim X.left = g) {n : ℕ} (hn : 1 ≤ n) :
    let _ := G X
    let m : X ⟶ X := n • 𝟙 X
    IsFinite m.left ∧ Etale m.left ∧ Surjective m.left := by
  intro _ m
  have hf : IsFinite m.left := MPTLocal.finite k g n hg hn X G hX hx
  have he : Etale m.left := MPTLocal.etale k g n hg hn X G hX hx
  refine ⟨hf,he,(Scheme.Hom.one_le_finrank_iff_surjective _).mp ?_⟩
  intro y
  have hd : m.left.finrank y = n ^ (2*g) := MPTLocal.degree k g n hg hn X G hX hx y
  change 1 ≤ m.left.finrank y
  rw [hd]
  exact Nat.pow_pos hn

namespace Diagram
variable {n : ℕ} (P : Diagram X Y Z n) [IsProper P.r.left]

set_option maxHeartbeats 2500000 in
lemma quotient
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    [IsProper Z.hom] [Smooth Z.hom] [GeometricallyConnected Z.hom]
    [Etale P.mX.left] [Surjective P.mX.left] [QuasiCompact P.mX.left]
    [Etale P.mY.left]
    [Etale P.mZ.left] [Surjective P.mZ.left] [QuasiCompact P.mZ.left]
    [Surjective P.r.left] :
    ∃ D : GroupLaw P.W, Good P.W D ∧ Linear P.G D P.q ∧ Surjective P.q.left ∧
      LocallyOfFiniteType P.q.left ∧ topologicalKrullDim P.W.left = topologicalKrullDim Z.left ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
        let _ := P.G T
        let _ := D T
        x ≫ P.q = 0 ↔ ∃ y : T ⟶ Y, y ≫ P.i = x := by
  have _ : IsClosedImmersion P.u.left := P.closed_u
  have _ : Mono P.u := Over.mono_of_mono_left P.u
  have _ : IsProper P.K.hom := by rw [← Over.w P.u]; infer_instance
  have _ : TopologicalSpace.NoetherianSpace P.K.left := noeth P.K
  obtain ⟨ho,hc⟩ := P.open_inc
  have _ : IsIso (P.inc.left ≫ P.K.hom).fromNormalization := P.split_inc
  obtain ⟨he,hf,hN⟩ := P.cover_rule
  have _ : Etale P.r.left.fromNormalization := he
  obtain ⟨hlfin,hls,hqp,hqs⟩ := norm_proper P.r.left
  have _ : IsFinite P.l.left := hlfin
  have _ : Surjective P.l.left := hls
  have _ : IsProper P.q.left := hqp
  have _ : Surjective P.q.left := hqs
  obtain ⟨D,hD,hd⟩ := group_descent P.G P.H P.g P.i P.hi P.q (P.kernel hN)
  have hW : Good P.W D :=
    ⟨inferInstanceAs (IsProper (P.l.left ≫ Z.hom)), inferInstanceAs (Smooth (P.l.left ≫ Z.hom)),
      connected_image P.q,hD⟩
  refine ⟨D,hW,hd,hqs,inferInstance,dim_finite P.l.left,?_⟩
  intro T x
  let _ := P.G T
  let _ := D T
  have h : x ≫ P.q = (0 : T ⟶ X) ≫ P.q ↔ ∃ z : T ⟶ Y, z ≫ P.i = x - 0 :=
    P.kernel hN T x 0
  rw [post_zero hd,sub_zero] at h
  exact h

end Diagram
end MerelProjNorm

import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Diagram
import Conjectures.Erdos.MerelProjectorTorsion.Pair

namespace MerelProjNorm.Diagram
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable {S : Scheme.{0}} {X Y Z : Over S} {n : ℕ} (P : Diagram X Y Z n)

abbrev A := PB.obj P.r P.mZ
abbrev B := PB.prod P.K Z
abbrev a : P.A ⟶ X := PB.fst P.r P.mZ
abbrev b : P.A ⟶ Z := PB.snd P.r P.mZ
abbrev c : P.B ⟶ P.K := PB.left P.K Z
abbrev d' : P.B ⟶ Z := PB.right P.K Z

def extract : P.A ⟶ P.K := by
  let _ := P.G P.A
  let _ := P.D P.A
  let _ := P.D Z
  exact P.put (P.a - P.b ≫ P.j) (by
    rw [post_sub P.hr, P.rj,show P.a ≫ P.r = P.b ≫ P.mZ from PB.condition _ _]
    change P.b ≫ (n • 𝟙 Z) - n • P.b = 0
    rw [pre_n P.D P.d,sub_self])

lemma extract_u : let _ := P.G P.A; P.extract ≫ P.u = P.a - P.b ≫ P.j := by
  simp only [extract,put_u]

def forward : P.A ⟶ P.B := PB.pair P.extract P.b

lemma forward_c : P.forward ≫ P.c = P.extract := PB.pair_left _ _
lemma forward_b : P.forward ≫ P.d' = P.b := PB.pair_right _ _

def combine : P.B ⟶ P.A := by
  let _ := P.G P.B
  let _ := P.D P.B
  exact PB.lift P.r P.mZ (P.c ≫ P.u + P.d' ≫ P.j) P.d' (by
    rw [post_add P.hr,P.kill,P.rj,zero_add]
    exact (pre_n P.D P.d n P.d').symm)

lemma combine_a : let _ := P.G P.B
    P.combine ≫ P.a = P.c ≫ P.u + P.d' ≫ P.j := by
  simp only [combine,a,PB.lift_fst]

lemma combine_b : P.combine ≫ P.b = P.d' := by
  simp only [combine,b,PB.lift_snd]

lemma forward_combine : P.forward ≫ P.combine = 𝟙 P.A := by
  let _ := P.G P.A
  let _ := P.G P.B
  apply PB.ext P.r P.mZ
  · change (P.forward ≫ P.combine) ≫ P.a = 𝟙 _ ≫ P.a
    rw [Category.assoc,P.combine_a,pre_add P.G P.g,← Category.assoc P.forward P.c,
      P.forward_c,P.extract_u,← Category.assoc P.forward P.d',P.forward_b,
      sub_add_cancel,Category.id_comp]
  · change (P.forward ≫ P.combine) ≫ P.b = 𝟙 _ ≫ P.b
    rw [Category.assoc,P.combine_b,P.forward_b,Category.id_comp]

lemma combine_forward [Mono P.u] : P.combine ≫ P.forward = 𝟙 P.B := by
  let _ := P.G P.A
  let _ := P.G P.B
  apply PB.ext (PB.term P.K) (PB.term Z)
  · change (P.combine ≫ P.forward) ≫ P.c = 𝟙 _ ≫ P.c
    rw [Category.assoc,P.forward_c,Category.id_comp]
    apply (cancel_mono P.u).mp
    rw [Category.assoc,P.extract_u,pre_sub P.G P.g,P.combine_a,
      ← Category.assoc P.combine P.b,P.combine_b,add_sub_cancel_right]
  · change (P.combine ≫ P.forward) ≫ P.d' = 𝟙 _ ≫ P.d'
    rw [Category.assoc,P.forward_b,P.combine_b,Category.id_comp]

def iso [Mono P.u] : pullback P.r.left P.mZ.left ≅ pullback P.K.hom Z.hom where
  hom := P.forward.left
  inv := P.combine.left
  hom_inv_id := congrArg (fun l : P.A ⟶ P.A => l.left) P.forward_combine
  inv_hom_id := congrArg (fun l : P.B ⟶ P.B => l.left) P.combine_forward

lemma iso_snd [Mono P.u] : P.iso.hom ≫ pullback.snd P.K.hom Z.hom =
    pullback.snd P.r.left P.mZ.left :=
  congrArg (fun l : P.A ⟶ Z => l.left) P.forward_b

end
end MerelProjNorm.Diagram

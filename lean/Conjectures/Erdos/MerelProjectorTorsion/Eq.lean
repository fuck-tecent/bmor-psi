import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Iso

namespace MerelProjNorm
open CategoryTheory AlgebraicGeometry

variable {S : Scheme.{0}} {X Y Z T : Over S}

lemma over_factor {A B : Over S} (i : A ⟶ B) (x : T ⟶ B) (z : T.left ⟶ A.left)
    (hz : z ≫ i.left = x.left) : ∃ a : T ⟶ A, a ≫ i = x := by
  have he : z ≫ A.hom = T.hom := by rw [← Over.w i,← Category.assoc,hz,Over.w]
  exact ⟨Over.homMk z he,Over.OverMorphism.ext hz⟩

namespace Diagram

noncomputable section

variable {n : ℕ} (P : Diagram X Y Z n) [IsProper P.r.left]

def W : Over S := Over.mk (P.r.left.fromNormalization ≫ Z.hom)

def q : X ⟶ P.W :=
  Over.homMk P.r.left.toNormalization (by
    change P.r.left.toNormalization ≫ P.r.left.fromNormalization ≫ Z.hom = X.hom
    rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,Over.w])

def l : P.W ⟶ Z := Over.homMk P.r.left.fromNormalization rfl

lemma q_l : P.q ≫ P.l = P.r := Over.OverMorphism.ext P.r.left.toNormalization_fromNormalization

def NormRule [IsProper P.K.hom] : Prop :=
  ∀ {T : Over S} (x y : T ⟶ P.A), x ≫ P.b = y ≫ P.b →
   ((x ≫ P.a) ≫ P.q = (y ≫ P.a) ≫ P.q ↔
     (x ≫ P.extract).left ≫ P.K.hom.toNormalization =
       (y ≫ P.extract).left ≫ P.K.hom.toNormalization)

section Compare
variable [IsProper P.K.hom] [Mono P.u]

set_option maxHeartbeats 1200000 in
lemma local_kernel (hN : P.NormRule)
    (hK : ∀ {T : Over S} (x : T ⟶ P.K) (y : T ⟶ Y),
      x.left ≫ P.K.hom.toNormalization =
        (y ≫ P.inc).left ≫ P.K.hom.toNormalization ↔
      ∃ z : T ⟶ Y, z ≫ P.inc = x)
    (a b c : T ⟶ X) (hc : c ≫ P.mX = b) (hr : a ≫ P.r = b ≫ P.r) :
    let _ := P.G T
    a ≫ P.q = b ≫ P.q ↔ ∃ z : T ⟶ Y, z ≫ P.i = a-b := by
  let _ := P.G T
  let _ := P.D T
  let _ := P.H T
  let z := c ≫ P.r
  let t := c ≫ P.s
  have hb : n • c = b := (pre_n P.G P.g n c).symm.trans hc
  have hbz : b ≫ P.r = z ≫ P.mZ := by
    rw [← hb,post_n P.hr]
    exact (pre_n P.D P.d n z).symm
  let x := PB.lift P.r P.mZ a z (hr.trans hbz)
  let y := PB.lift P.r P.mZ b z hbz
  have hxa : x ≫ P.a = a := PB.lift_fst ..
  have hya : y ≫ P.a = b := PB.lift_fst ..
  have hxb : x ≫ P.b = z := PB.lift_snd ..
  have hyb : y ≫ P.b = z := PB.lift_snd ..
  have htotal : t ≫ P.i + z ≫ P.j = b := by
    unfold t z
    rw [Category.assoc,Category.assoc,P.total,hb]
  have eq' (v : T ⟶ P.A) : (v ≫ P.extract) ≫ P.u =
      v ≫ P.a - (v ≫ P.b) ≫ P.j := by
    rw [Category.assoc,P.extract_u,pre_sub P.G P.g,Category.assoc]
  have hy : y ≫ P.extract = t ≫ P.inc := by
    apply (cancel_mono P.u).mp
    rw [eq',hya,hyb,Category.assoc t P.inc,P.inc_u,← htotal,add_sub_cancel_right]
  have hx : (x ≫ P.extract) ≫ P.u = a - z ≫ P.j := by rw [eq',hxa,hxb]
  have h := hN x y (hxb.trans hyb.symm)
  rw [hxa,hya,hy,hK] at h
  rw [h]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v-t,?_⟩
    rw [post_sub P.hi,← P.inc_u,← Category.assoc v,hv,hx,P.inc_u,
      ← htotal]
    abel
  · rintro ⟨v,hv⟩
    refine ⟨v+t,?_⟩
    apply (cancel_mono P.u).mp
    rw [Category.assoc,P.inc_u,post_add P.hi,hv,hx,← htotal]
    abel

end Compare
end
end Diagram
end MerelProjNorm

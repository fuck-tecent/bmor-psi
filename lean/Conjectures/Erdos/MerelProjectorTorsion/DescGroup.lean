import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Group

namespace MerelProjNorm
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Transfer

variable {S : Scheme.{0}} {X Y W : Over S}

private abbrev create {D : Type} (a : D → D → D) (e : D) (n : D → D)
    (hA : ∀ x y z, a (a x y) z = a x (a y z)) (hC : ∀ x y, a x y = a y x)
    (hE : ∀ x, a e x = x) (hI : ∀ x, a (n x) x = e) : AddCommGroup D := by
  let _ : Add D := ⟨a⟩
  let _ : Zero D := ⟨e⟩
  let _ : Neg D := ⟨n⟩
  exact { AddGroup.ofLeftAxioms hA hE hI with add_comm := hC }

set_option maxHeartbeats 2000000 in
lemma group_descent (G : GroupLaw X) (H : GroupLaw Y) (hG : Pulls G)
    (i : Y ⟶ X) (hi : Linear H G i)
    (v : X ⟶ W) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (hk : ∀ (T : Over S) (a b : T ⟶ X),
      let _ := G T
      a ≫ v = b ≫ v ↔ ∃ y : T ⟶ Y, y ≫ i = a-b) :
    ∃ D : GroupLaw W, Pulls D ∧ Linear G D v := by
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ Y) := H
  let add (T : Over S) (x y : T ⟶ X) := (x + y) ≫ v
  have na : Bin add := by
    intro T U u x y
    unfold add
    rw [← Category.assoc, pre_add G hG]
  have ca (T : Over S) (a b c d : T ⟶ X) (hab : a ≫ v = b ≫ v)
      (hcd : c ≫ v = d ≫ v) : add T a c = add T b d := by
    obtain ⟨y,hy⟩ := (hk T a b).mp hab
    obtain ⟨z,hz⟩ := (hk T c d).mp hcd
    apply (hk T (a+c) (b+d)).mpr
    exact ⟨y+z, by rw [post_add hi,hy,hz]; abel⟩
  obtain ⟨A,hA,hp⟩ := extend_two v add na ca
  let minus (T : Over S) (x _ : T ⟶ X) := (-x) ≫ v
  have nm : Bin minus := by
    intro T U u x y
    unfold minus
    rw [← Category.assoc, pre_neg G hG]
  have cm (T : Over S) (a b c d : T ⟶ X) (hab : a ≫ v = b ≫ v)
      (_hcd : c ≫ v = d ≫ v) : minus T a c = minus T b d := by
    obtain ⟨y,hy⟩ := (hk T b a).mp hab.symm
    exact (hk T (-a) (-b)).mpr ⟨y, by rw [hy]; abel⟩
  obtain ⟨N,hN,hn⟩ := extend_two v minus nm cm
  unfold Bin at hA hN
  unfold add at hp
  unfold minus at hn
  have assoc (T : Over S) (a b c : T ⟶ W) : A T (A T a b) c = A T a (A T b c) := by
    obtain ⟨U,u,hu,x,y,z,hx,hy,hz⟩ := cover_three v a b c
    apply (cancel_epi u).mp
    rw [hA,hA,hA,hA,hx,hy,hz,hp,hp,hp,hp,add_assoc]
  have comm (T : Over S) (a b : T ⟶ W) : A T a b = A T b a := by
    obtain ⟨U,u,hu,x,y,_,hx,hy,_⟩ := cover_three v a b b
    apply (cancel_epi u).mp
    rw [hA,hA,hx,hy,hp,hp,add_comm]
  let e (T : Over S) := (0 : T ⟶ X) ≫ v
  have unit (T : Over S) (a : T ⟶ W) : A T (e T) a = a := by
    obtain ⟨U,u,x,hx,hu,_⟩ := cover v a
    have : Epi u := Over.epi_of_epi_left u
    apply (cancel_epi u).mp
    unfold e
    rw [hA,← Category.assoc,pre_zero G hG,hx,hp,zero_add]
  have inv (T : Over S) (a : T ⟶ W) : A T (N T a a) a = e T := by
    obtain ⟨U,u,x,hx,hu,_⟩ := cover v a
    have : Epi u := Over.epi_of_epi_left u
    apply (cancel_epi u).mp
    unfold e
    rw [hA,hN,← Category.assoc u _ v,pre_zero G hG,hx,hn,hp,neg_add_cancel]
  let D : GroupLaw W :=
    fun T => create (A T) (e T) (fun a => N T a a) (assoc T) (comm T) (unit T) (inv T)
  exact ⟨D,hA,fun T x y => (hp T x y).symm⟩

end MerelProjNorm

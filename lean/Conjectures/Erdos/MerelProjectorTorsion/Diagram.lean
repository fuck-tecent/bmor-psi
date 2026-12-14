import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Group

namespace MerelProjNorm
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {S : Scheme.{0}}

structure Diagram (X Y Z : Over S) (n : ℕ) where
  G : GroupLaw X
  H : GroupLaw Y
  D : GroupLaw Z
  g : Pulls G
  h : Pulls H
  d : Pulls D
  i : Y ⟶ X
  j : Z ⟶ X
  s : X ⟶ Y
  r : X ⟶ Z
  hi : Linear H G i
  hj : Linear D G j
  hs : Linear G H s
  hr : Linear G D r
  ci : IsClosedImmersion i.left
  cj : IsClosedImmersion j.left
  ri : ∀ (T : Over S) (y : T ⟶ Y), let _ := D T; (y ≫ i) ≫ r = 0
  rj : ∀ (T : Over S) (z : T ⟶ Z), let _ := D T; (z ≫ j) ≫ r = n • z
  total : ∀ (T : Over S) (x : T ⟶ X), let _ := G T; x ≫ s ≫ i + x ≫ r ≫ j = n • x

namespace Diagram

variable {X Y Z : Over S} {n : ℕ} (P : Diagram X Y Z n)

def mX : X ⟶ X :=
  let _ := P.G X
  n • 𝟙 X

def mY : Y ⟶ Y :=
  let _ := P.H Y
  n • 𝟙 Y

def mZ : Z ⟶ Z :=
  let _ := P.D Z
  n • 𝟙 Z

def e : Over.mk (𝟙 S) ⟶ Z :=
  let _ := P.D (Over.mk (𝟙 S))
  0

def K : Over S := Over.mk (pullback.snd P.r.left P.e.left)

def u : P.K ⟶ X := Over.homMk (pullback.fst P.r.left P.e.left) (by
  have he : P.e.left ≫ Z.hom = 𝟙 S := Over.w P.e
  change pullback.fst P.r.left P.e.left ≫ X.hom = pullback.snd _ _
  rw [← Over.w P.r,← Category.assoc,pullback.condition,Category.assoc,he]
  exact Category.comp_id _)

lemma closed_u [Subsingleton S] : IsClosedImmersion P.u.left := by
  have : IsClosedImmersion P.e.left :=
    isClosedImmersion_of_comp_eq_id Z.hom P.e.left (Over.w P.e)
  exact inferInstanceAs (IsClosedImmersion (pullback.fst P.r.left P.e.left))

lemma kill {T : Over S} (a : T ⟶ P.K) :
    let _ := P.D T
    (a ≫ P.u) ≫ P.r = 0 := by
  let _ := P.D T
  let _ := P.D (Over.mk (𝟙 S))
  let b : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
  have he : (a ≫ P.u) ≫ P.r = b ≫ P.e := by
    apply Over.OverMorphism.ext
    let a₀ : T.left ⟶ pullback P.r.left P.e.left := a.left
    change (a₀ ≫ pullback.fst P.r.left P.e.left) ≫ P.r.left = T.hom ≫ P.e.left
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (fun x => x ≫ P.e.left) (Over.w a)
  exact he.trans (pre_zero P.D P.d b)

def put {T : Over S} (x : T ⟶ X) (h : let _ := P.D T; x ≫ P.r = 0) :
    T ⟶ P.K := by
  let _ := P.D T
  let b : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
  have he : x ≫ P.r = b ≫ P.e := h.trans (pre_zero P.D P.d b).symm
  have hw : x.left ≫ P.r.left = T.hom ≫ P.e.left :=
    congrArg (fun l : T ⟶ Z => l.left) he
  exact Over.homMk (pullback.lift x.left T.hom hw) (pullback.lift_snd ..)

lemma put_u {T : Over S} (x : T ⟶ X) (h : let _ := P.D T; x ≫ P.r = 0) :
    P.put x h ≫ P.u = x := Over.OverMorphism.ext (pullback.lift_fst ..)

def inc : Y ⟶ P.K := P.put P.i (by
  have h := P.ri Y (𝟙 Y)
  rw [Category.id_comp] at h
  exact h)

lemma inc_u : P.inc ≫ P.u = P.i := P.put_u _ _

lemma u_s_i :
    (P.u ≫ P.s) ≫ P.i = P.u ≫ P.mX := by
  let _ := P.G P.K
  let _ := P.D P.K
  have hx := P.total P.K P.u
  have h0 := P.kill (𝟙 P.K)
  rw [Category.id_comp] at h0
  change P.u ≫ P.s ≫ P.i + P.u ≫ P.r ≫ P.j = n • P.u at hx
  rw [← Category.assoc P.u P.r,h0,post_zero P.hj,add_zero] at hx
  rw [Category.assoc]
  exact hx.trans (pre_n P.G P.g n P.u).symm

lemma inc_s [Mono P.i] : P.inc ≫ P.u ≫ P.s = P.mY := by
  apply (cancel_mono P.i).mp
  rw [← Category.assoc P.inc P.u,P.inc_u]
  let _ := P.G Y
  let _ := P.D Y
  let _ := P.H Y
  have hs := P.total Y P.i
  change P.i ≫ P.s ≫ P.i + P.i ≫ P.r ≫ P.j = n • P.i at hs
  have h0 := P.ri Y (𝟙 Y)
  rw [Category.id_comp] at h0
  rw [← Category.assoc P.i P.r,h0,post_zero P.hj,add_zero] at hs
  rw [Category.assoc]
  exact hs.trans (post_n P.hi n (𝟙 Y) |>.trans (by rw [Category.id_comp])).symm

end Diagram
end
end MerelProjNorm

import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Dominance
import Conjectures.Erdos.MerelEndomorphismRank.Family

namespace MerelTower.Relative

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {S : Scheme.{0}} (q X : Over S)
    (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (hG : NaturalGroup G)

set_option maxHeartbeats 1400000 in
private lemma lift_injective {Y : Over q.left} (i : Y ⟶ changeBase q X)
    [IsClosedImmersion i.left] (T : Over S) :
    Function.Injective (fun y : T ⟶ forget q Y => (y ≫ base q Y,y ≫ view q X Y i)) := by
  intro a b h
  have hp := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  apply Over.OverMorphism.ext
  rw [← cancel_mono i.left]
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    have e : i.left ≫ pullback.fst q.hom X.hom = Y.hom := Over.w i
    rw [e]
    exact congrArg (fun k : T ⟶ q => k.left) hp
  · rw [Category.assoc,Category.assoc]
    exact congrArg (fun k : T ⟶ X => k.left) hi

include hG in
set_option maxHeartbeats 1500000 in
private lemma lift_group {Y : Over q.left} (i : Y ⟶ changeBase q X)
    (hi : ClosedGroup i (relGroup q X G)) (pts : ∀ U : Over q.left, Nonempty (U ⟶ Y))
    (T : Over S) (t : T ⟶ q) :
    let _ := G T
    ∃ D : AddSubgroup (T ⟶ X), ∀ x,
      (x ∈ D ↔ ∃ y : T ⟶ forget q Y, y ≫ base q Y = t ∧ y ≫ view q X Y i = x) := by
  let _ : ∀ W, AddCommGroup (W ⟶ X) := G
  let U := Over.mk t.left
  let r : T ⟶ forget q U := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact Over.w t)
  let L (u : U ⟶ Y) : T ⟶ X := r ≫ view q X U (u ≫ i)
  have diff (u v : U ⟶ Y) : ∃ w, L w = L u - L v := by
    obtain ⟨w,hw⟩ := hi U u v
    refine ⟨w,?_⟩
    unfold L
    rw [hw,view_minus q X G]
    exact map_sub (pullGrp G hG r) _ _
  have eq (u : U ⟶ Y) : L u = (r ≫ under q u) ≫ view q X Y i := by
    unfold L
    rw [view_pull,Category.assoc]
  have _ : Nonempty (U ⟶ Y) := pts U
  let D := AddSubgroup.ofSub (Set.range L) (Set.range_nonempty L)
    (by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      rw [← sub_eq_add_neg]
      exact diff u v)
  refine ⟨D,fun x => ?_⟩
  change x ∈ Set.range L ↔ _
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨r ≫ under q u,?_,(eq u).symm⟩
    rw [Category.assoc,base_pull]
    exact Over.OverMorphism.ext (Category.id_comp _)
  · rintro ⟨y,hy,rfl⟩
    let u : U ⟶ Y := Over.homMk y.left (congrArg (fun a : T ⟶ q => a.left) hy)
    have hu : r ≫ under q u = y := Over.OverMorphism.ext (Category.id_comp _)
    exact ⟨u,by rw [eq,hu]⟩


variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

include hG in
set_option maxHeartbeats 2000000 in
lemma cancel (κ : Spec (CommRingCat.of F) ⟶ S) [IsIntegralHom κ]
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (g : ℕ) (hg : topologicalKrullDim X.left = g)
    (hs : ¬ SubWitness G (Over.mk κ) g)
    (a b : Family (Over.mk κ) X) (ha : Good G a) (hb : Good G b)
    (hn : ¬ Trivial G b) (hz : Trivial G (fun T p x => a T p (b T p x))) :
    Trivial G a := by
  let q' := Over.mk κ
  let A := changeBase q' X
  let GA := relGroup q' X G
  have hGA : NaturalGroup GA := natural_group q' X G hG
  have _ : IsProper A.hom := inferInstanceAs (IsProper (pullback.fst κ X.hom))
  have _ : Smooth A.hom := inferInstanceAs (Smooth (pullback.fst κ X.hom))
  have _ : GeometricallyConnected A.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst κ X.hom))
  have _ : AlgebraicGeometry.IsReduced A.left := MERLocalGeometry.reduced_scheme A.hom
  have _ : IsIntegralHom (pullback.snd κ X.hom) :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom)
      (IsPullback.of_hasPullback κ X.hom) ‹IsIntegralHom κ›
  have hdim : topologicalKrullDim A.left ≤ g :=
    (dim_integral (pullback.snd κ X.hom)).trans hg.le
  have simpA : Simple (F := F) (X := A) GA g := by
    intro Y i hi hp hsm hgc hgr pts d hd hdg he
    exact hs ⟨d,hd,hdg,forget q' Y,base q' Y,view q' X Y i,hp,hsm,hgc,he,
      lift_injective q' X i, lift_group q' X G hG i hgr pts⟩
  let _ : ∀ T : Over q'.left, AddCommGroup (T ⟶ A) := GA
  let f := arrow q' X a
  let r := arrow q' X b
  have hne : ∃ (T : Over q'.left) (x : T ⟶ A), x ≫ r ≠ 0 := by
    by_contra h
    apply hn
    apply vanishing q' X G b hb.1 hG
    intro T x
    by_contra hbad
    exact h ⟨T,x,hbad⟩
  have _ : IsDominant r.left :=
    dominant_nonzero (F := F) (X := A) GA hGA g hdim simpA r (post_sub q' X G b hb) hne
  have hzero (T : Over q'.left) (x : T ⟶ A) : x ≫ (0 : A ⟶ A) = 0 :=
    map_zero (pullGrp GA hGA x)
  have hcomp : r ≫ f = r ≫ (0 : A ⟶ A) := by
    apply (view q' X A).injective
    rw [hzero,view_zero q' X G]
    unfold f r
    rw [post q' X a ha.1]
    have hpost := post q' X b hb.1 A (𝟙 A)
    rw [Category.id_comp] at hpost
    rw [hpost]
    exact hz _ _ _
  have hfa : f = (0 : A ⟶ A) := by
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated A.hom
      ((Over.w f).trans (Over.w (0 : A ⟶ A)).symm) r.left
      (congrArg (fun k : A ⟶ A => k.left) hcomp)
  apply vanishing q' X G a ha.1 hG
  intro T x
  change x ≫ f = 0
  rw [hfa,hzero]

end MerelTower.Relative

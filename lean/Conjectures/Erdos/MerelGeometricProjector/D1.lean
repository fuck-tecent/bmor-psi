import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D0
import Conjectures.Erdos.MerelGeometricProjector.Group

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section

variable {k A B : CommRingCat.{0}} {X U Y : Over (Spec k)}
    {u : k ⟶ A} {w : k ⟶ B}

lemma range_sc (x : aff (du u) ⟶ X) :
    Set.range x.left ⊆ Set.range (red u ≫ x).left := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := cover A a
  exact ⟨b,rfl⟩

lemma op_lift {P T : Over (Spec k)} (i : U ⟶ X) [IsOpenImmersion i.left] (p : P ⟶ T)
    (hp : Function.Surjective p.left) (x : T ⟶ X) (y : P ⟶ U)
    (h : p ≫ x = y ≫ i) : ∃ z : T ⟶ U, z ≫ i = x := by
  have hr : Set.range x.left ⊆ Set.range i.left := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := hp a
    exact ⟨y.left b,congrArg (fun e : P ⟶ X => e.left b) h.symm⟩
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

structure Direction (G : GroupLaw X) where
  v : aff (du (𝟙 k)) ⟶ X
  zero : let _ := G (aff (𝟙 k)); red (𝟙 k) ≫ v = 0

variable {G : GroupLaw X} (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (H : GroupLaw Y) (hH : Pulls H) (F : U ⟶ Y)

def shift (x : aff u ⟶ X) : aff (du u) ⟶ X :=
  let _ := G (aff (du u))
  (lift₀ u ≫ x) + (baseD u ≫ d.v)

include hG in
lemma red_shift (x : aff u ⟶ X) : red u ≫ shift d x = x := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  unfold shift baseD
  rw [pre_add G hG,← Category.assoc,red_lift,Category.id_comp,
    ← Category.assoc,red_ext,Category.assoc,d.zero,pre_zero G hG,add_zero]

include hG in
lemma ext_shift (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ X) :
    extD f hf ≫ shift d x = shift d (sc f hf ≫ x) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  unfold shift
  rw [pre_add G hG,← Category.assoc,ext_lift,Category.assoc,← Category.assoc _ (baseD u),
    ext_base]

def shifted (hG : Pulls G) (x : aff u ⟶ U) : aff (du u) ⟶ U :=
  Classical.choose (op_lift i (red u) (cover A) (shift d (x ≫ i)) x (red_shift hG d _))

lemma shifted_spec (hG : Pulls G) (x : aff u ⟶ U) :
    shifted d i hG x ≫ i = shift d (x ≫ i) :=
  Classical.choose_spec (op_lift i (red u) (cover A) (shift d (x ≫ i)) x (red_shift hG d _))

include hG in
lemma red_shifted (x : aff u ⟶ U) : red u ≫ shifted d i hG x = x := by
  have _ : Mono i := Over.mono_of_mono_left i
  rw [← cancel_mono i,Category.assoc,shifted_spec,red_shift hG]

include hG in
lemma ext_shifted (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ U) :
    extD f hf ≫ shifted d i hG x = shifted d i hG (sc f hf ≫ x) := by
  have _ : Mono i := Over.mono_of_mono_left i
  rw [← cancel_mono i,Category.assoc,shifted_spec,ext_shift hG,shifted_spec,Category.assoc]

def grad (hG : Pulls G) (x : aff u ⟶ U) : aff (du u) ⟶ Y :=
  let _ := H (aff (du u))
  (shifted d i hG x ≫ F) - (lift₀ u ≫ x ≫ F)

include hH in
lemma red_grad (hG : Pulls G) (x : aff u ⟶ U) :
    let _ := H (aff u)
    red u ≫ grad d i H F hG x = 0 := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold grad
  rw [pre_sub H hH,← Category.assoc,red_shifted,← Category.assoc _ (lift₀ u),red_lift,
    Category.id_comp,sub_self]

include hH in
lemma ext_grad (hG : Pulls G) (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ U) :
    extD f hf ≫ grad d i H F hG x = grad d i H F hG (sc f hf ≫ x) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold grad
  rw [pre_sub H hH,← Category.assoc,ext_shifted,← Category.assoc _ (lift₀ u),ext_lift,
    Category.assoc,Category.assoc]

end
end MGPAuxMerelDifferential

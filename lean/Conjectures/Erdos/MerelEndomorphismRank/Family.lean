import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Image

namespace MerelTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {S : Scheme.{0}}

section Base
variable {X q : Over S}

abbrev Family (q X : Over S) := ∀ T : Over S, (T ⟶ q) → (T ⟶ X) → (T ⟶ X)

def Natural (f : Family q X) : Prop :=
  ∀ (T U : Over S) (u : T ⟶ U) (p : U ⟶ q) (x : U ⟶ X),
    u ≫ f U p x = f T (u ≫ p) (u ≫ x)

def Good (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (f : Family q X) : Prop :=
  Natural f ∧ ∀ (T : Over S) (p : T ⟶ q) (x y : T ⟶ X),
    f T p (@Add.add _ (G T).toAdd x y) = @Add.add _ (G T).toAdd (f T p x) (f T p y)

def Trivial (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (f : Family q X) : Prop :=
  ∀ (T : Over S) (p : T ⟶ q) (x : T ⟶ X),
    let _ := G T
    f T p x = 0

def linear (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (f : Family q X)
    (hf : Good G f) (T : Over S) (p : T ⟶ q) :
    let _ := G T
    (T ⟶ X) →+ (T ⟶ X) := by
  let _ := G T
  exact AddMonoidHom.mk' (f T p) (hf.2 T p)

def SubWitness (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (q : Over S) (g : ℕ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ h < g ∧
    ∃ (Y : Over S) (p : Y ⟶ q) (i : Y ⟶ X),
      IsProper p.left ∧ Smooth p.left ∧ GeometricallyConnected p.left ∧
      topologicalKrullDim Y.left = h ∧
      (∀ T : Over S, Function.Injective (fun y : T ⟶ Y => (y ≫ p,y ≫ i))) ∧
      ∀ (T : Over S) (t : T ⟶ q),
        let _ := G T
        ∃ D : AddSubgroup (T ⟶ X), ∀ x, (x ∈ D ↔ ∃ y : T ⟶ Y, y ≫ p = t ∧ y ≫ i = x)

end Base

namespace Relative

variable (q X : Over S)

abbrev changeBase : Over q.left := Over.mk (pullback.fst q.hom X.hom)
abbrev forget (T : Over q.left) : Over S := Over.mk (T.hom ≫ q.hom)
abbrev base (T : Over q.left) : forget q T ⟶ q := Over.homMk T.hom rfl

def under {T U : Over q.left} (a : T ⟶ U) : forget q T ⟶ forget q U :=
  Over.homMk a.left (by
    change a.left ≫ U.hom ≫ q.hom = T.hom ≫ q.hom
    rw [← Category.assoc,Over.w])

def view (T : Over q.left) : (T ⟶ changeBase q X) ≃ (forget q T ⟶ X) where
  toFun x := Over.homMk (x.left ≫ pullback.snd q.hom X.hom) (by
    change _ ≫ X.hom = T.hom ≫ q.hom
    have h : x.left ≫ pullback.fst q.hom X.hom = T.hom := Over.w x
    rw [Category.assoc,← pullback.condition,← Category.assoc,h])
  invFun x := Over.homMk (pullback.lift T.hom x.left (Over.w x).symm) (pullback.lift_fst ..)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (Over.w x).symm
    · exact pullback.lift_snd ..
  right_inv x := Over.OverMorphism.ext (pullback.lift_snd ..)

lemma view_pull {T U : Over q.left} (a : T ⟶ U) (x : U ⟶ changeBase q X) :
    view q X T (a ≫ x) = under q a ≫ view q X U x :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

lemma base_pull {T U : Over q.left} (a : T ⟶ U) :
    under q a ≫ base q U = base q T := Over.OverMorphism.ext (Over.w a)

variable (G : ∀ T : Over S, AddCommGroup (T ⟶ X))

abbrev relGroup (T : Over q.left) : AddCommGroup (T ⟶ changeBase q X) := by
  let _ := G (forget q T)
  exact (view q X T).addCommGroup

def relRead (T : Over q.left) :
    let _ := relGroup q X G T
    let _ := G (forget q T)
    (T ⟶ changeBase q X) ≃+ (forget q T ⟶ X) := by
  let _ := G (forget q T)
  exact (view q X T).addEquiv

lemma view_plus (T : Over q.left) (x y : T ⟶ changeBase q X) :
    let _ := relGroup q X G T
    let _ := G (forget q T)
    view q X T (x+y) = view q X T x + view q X T y := by
  let _ := relGroup q X G T
  let _ := G (forget q T)
  exact map_add (relRead q X G T) x y

lemma view_minus (T : Over q.left) (x y : T ⟶ changeBase q X) :
    let _ := relGroup q X G T
    let _ := G (forget q T)
    view q X T (x-y) = view q X T x - view q X T y := by
  let _ := relGroup q X G T
  let _ := G (forget q T)
  exact map_sub (relRead q X G T) x y

lemma view_zero (T : Over q.left) :
    let _ := relGroup q X G T
    let _ := G (forget q T)
    view q X T 0 = 0 := by
  let _ := relGroup q X G T
  let _ := G (forget q T)
  exact map_zero (relRead q X G T)

lemma natural_group (hG : NaturalGroup G) : NaturalGroup (relGroup q X G) := by
  intro T U a x y
  let _ := relGroup q X G T
  let _ := relGroup q X G U
  change a ≫ (x + y) = (a ≫ x) + (a ≫ y)
  apply (view q X T).injective
  rw [view_pull,view_plus q X G,view_plus q X G,view_pull,view_pull]
  exact hG _ _ _ _ _

def arrow (f : Family q X) : changeBase q X ⟶ changeBase q X :=
  (view q X _).symm (f _ (base q (changeBase q X)) (view q X _ (𝟙 (changeBase q X))))

lemma post (f : Family q X) (hf : Natural f) (T : Over q.left)
    (x : T ⟶ changeBase q X) :
    view q X T (x ≫ arrow q X f) = f _ (base q T) (view q X T x) := by
  rw [view_pull]
  unfold arrow
  rw [Equiv.apply_symm_apply,hf,base_pull,← view_pull,Category.comp_id]

lemma post_sub (f : Family q X) (hf : Good G f) (T : Over q.left)
    (x y : T ⟶ changeBase q X) :
    let _ := relGroup q X G T
    (x-y) ≫ arrow q X f = x ≫ arrow q X f - y ≫ arrow q X f := by
  let _ := relGroup q X G T
  let _ := G (forget q T)
  apply (view q X T).injective
  rw [view_minus q X G,post q X f hf.1,post q X f hf.1,post q X f hf.1,view_minus q X G]
  exact map_sub (linear G f hf _ (base q T)) _ _

lemma vanishing (f : Family q X) (hf : Natural f) (hG : NaturalGroup G)
    (h : ∀ (T : Over q.left) (x : T ⟶ changeBase q X),
      let _ := relGroup q X G T
      x ≫ arrow q X f = 0) : Trivial G f := by
  let _ := G
  intro T t x
  let U := Over.mk t.left
  let a : forget q U ⟶ T := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact (Over.w t).symm)
  let b : T ⟶ forget q U := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact Over.w t)
  have ht : a ≫ t = base q U := Over.OverMorphism.ext (Category.id_comp _)
  have hb : b ≫ a = 𝟙 T := Over.OverMorphism.ext (Category.id_comp _)
  have hu := post q X f hf U ((view q X U).symm (a ≫ x))
  rw [h U _,view_zero q X G,Equiv.apply_symm_apply,← ht,← hf] at hu
  have hv := congrArg (pullGrp G hG b) hu
  rw [map_zero] at hv
  change 0 = b ≫ a ≫ f T t x at hv
  rw [← Category.assoc,hb,Category.id_comp] at hv
  exact hv.symm

end Relative
end
end MerelTower

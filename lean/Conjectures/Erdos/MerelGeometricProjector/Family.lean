import Mathlib

namespace MGPAuxMerelProjNorm.Transfer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {S : Scheme.{0}} {B Q T X U R : Over S}

lemma cancelCover (i : U ⟶ T) (hi : EffectiveEpi i.left) (a b : T ⟶ X)
    (h : i ≫ a = i ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  apply (cancel_epi i.left).mp
  exact congrArg (fun g : U ⟶ X => g.left) h

lemma descend (i : U ⟶ T) (hi : EffectiveEpi i.left) (w : U ⟶ X)
    (hw : ∀ (Z : Over S) (a b : Z ⟶ U), a ≫ i = b ≫ i → a ≫ w = b ≫ w) :
    ∃ d : T ⟶ X, i ≫ d = w := by
  have comp {Z : Scheme.{0}} (a b : Z ⟶ U.left) (h : a ≫ i.left = b ≫ i.left) :
      a ≫ w.left = b ≫ w.left := by
    let V : Over S := Over.mk (a ≫ U.hom)
    let l : V ⟶ U := Over.homMk a rfl
    let r : V ⟶ U := Over.homMk b (by
      change b ≫ U.hom = a ≫ U.hom
      rw [← Over.w i, ← Category.assoc, ← Category.assoc, h])
    exact congrArg (fun u : V ⟶ X => u.left) (hw V l r (Over.OverMorphism.ext h))
  let d := EffectiveEpi.desc i.left w.left comp
  have hd : i.left ≫ d = w.left := EffectiveEpi.fac i.left w.left comp
  have hd' : d ≫ X.hom = T.hom := by
    apply (cancel_epi i.left).mp
    rw [← Category.assoc, hd, Over.w, Over.w]
  exact ⟨Over.homMk d hd',Over.OverMorphism.ext hd⟩

set_option maxHeartbeats 860000 in
lemma cover (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (p : T ⟶ B) :
    ∃ (P : Over S) (i : P ⟶ T) (t : P ⟶ Q), i ≫ p = t ≫ v ∧ EffectiveEpi i.left ∧
      ∀ (Z : Over S) (a : Z ⟶ T) (b : Z ⟶ Q), a ≫ p = b ≫ v →
        ∃ k : Z ⟶ P, k ≫ i = a ∧ k ≫ t = b := by
  let l := pullback.fst p.left v.left
  let r := pullback.snd p.left v.left
  have h : l ≫ p.left = r ≫ v.left := pullback.condition
  let P : Over S := Over.mk (l ≫ T.hom)
  let i : P ⟶ T := Over.homMk l rfl
  let t : P ⟶ Q := Over.homMk r (by
    change r ≫ Q.hom = l ≫ T.hom
    rw [← Over.w v, ← Over.w p, ← Category.assoc, ← Category.assoc, h])
  have hu : EffectiveEpi (pullback.fst p.left v.left) := by
    infer_instance
  refine ⟨P,i,t,Over.OverMorphism.ext h,hu,?_⟩
  intro Z a b e
  have eq : a.left ≫ p.left = b.left ≫ v.left := congrArg (fun u : Z ⟶ B => u.left) e
  let k := pullback.lift a.left b.left eq
  have hl : k ≫ l = a.left := pullback.lift_fst _ _ _
  have hr : k ≫ r = b.left := pullback.lift_snd _ _ _
  have hk : k ≫ P.hom = Z.hom := by
    change k ≫ l ≫ T.hom = Z.hom
    rw [← Category.assoc,hl,Over.w]
  exact ⟨Over.homMk k hk, Over.OverMorphism.ext hl, Over.OverMorphism.ext hr⟩

set_option maxHeartbeats 1200000 in
private lemma descendFamily (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (f : ∀ Z : Over S, (Z ⟶ Q) → (Z ⟶ R) → (Z ⟶ X))
    (hf : ∀ (Y Z : Over S) (a : Y ⟶ Z) (q : Z ⟶ Q) (x : Z ⟶ R),
      a ≫ f Z q x = f Y (a ≫ q) (a ≫ x))
    (hc : ∀ (Y : Over S) (u w : Y ⟶ Q), u ≫ v = w ≫ v →
      ∀ x : Y ⟶ R, f Y u x = f Y w x)
    (p : T ⟶ B) (x : T ⟶ R) :
    ∃ d : T ⟶ X, ∀ (U : Over S) (u : U ⟶ T) (q : U ⟶ Q), u ≫ p = q ≫ v →
      u ≫ d = f U q (u ≫ x) := by
  obtain ⟨P,i,t,e,hi,hpb⟩ := cover v p
  have hw (Z : Over S) (a b : Z ⟶ P) (h : a ≫ i = b ≫ i) :
      a ≫ f P t (i ≫ x) = b ≫ f P t (i ≫ x) := by
    rw [hf,hf,← Category.assoc a i,← Category.assoc b i,h]
    apply hc
    rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, ← Category.assoc, h]
  obtain ⟨d,hd⟩ := descend i hi (f P t (i ≫ x)) hw
  refine ⟨d,?_⟩
  intro U u q e'
  obtain ⟨k,hk,ht⟩ := hpb U u q e'
  rw [← hk, Category.assoc, hd, hf, ht, Category.assoc]



def Bin (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ R) → (T ⟶ X)) : Prop :=
  ∀ (T U : Over S) (j : T ⟶ U) (x : U ⟶ Q) (y : U ⟶ R),
    j ≫ f U x y = f T (j ≫ x) (j ≫ y)

section Fpqc
variable (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]

private lemma extend_one (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ R) → (T ⟶ X)) (hf : Bin f)
    (hc : ∀ (T : Over S) (a b : T ⟶ Q), a ≫ v = b ≫ v → ∀ y, f T a y = f T b y) :
    ∃ g : ∀ T : Over S, (T ⟶ B) → (T ⟶ R) → (T ⟶ X),
      Bin g ∧ ∀ (T : Over S) (x : T ⟶ Q) (y : T ⟶ R), g T (x ≫ v) y = f T x y := by
  have ex (Z : Over S) (x : Z ⟶ B) (y : Z ⟶ R) := descendFamily v f hf hc x y
  choose g h using ex
  refine ⟨g,?_,?_⟩
  · intro T U j x y
    obtain ⟨P,i,t,e,hi,_⟩ := cover v (j ≫ x)
    apply cancelCover i hi
    rw [← Category.assoc, h U x y P (i ≫ j) t (by rw [Category.assoc,e]),
      h T _ _ P i t e,Category.assoc]
  · intro T x y
    simpa only [Category.id_comp] using h T (x ≫ v) y T (𝟙 T) x (Category.id_comp _)

set_option maxHeartbeats 900000 in
lemma extend_two (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ Q) → (T ⟶ B)) (hf : Bin f)
    (hc : ∀ (T : Over S) (a b c d : T ⟶ Q), a ≫ v = b ≫ v → c ≫ v = d ≫ v →
      f T a c = f T b d) :
    ∃ g : ∀ T : Over S, (T ⟶ B) → (T ⟶ B) → (T ⟶ B),
      Bin g ∧ ∀ (T : Over S) (a b : T ⟶ Q), g T (a ≫ v) (b ≫ v) = f T a b := by
  obtain ⟨g,hg,he⟩ := extend_one v f hf (fun T a b h y => hc T a b y y h rfl)
  unfold Bin at hg
  have hc' (T : Over S) (a b : T ⟶ Q) (h : a ≫ v = b ≫ v) (y : T ⟶ B) :
      g T y a = g T y b := by
    obtain ⟨P,i,t,e,hi,_⟩ := cover v y
    apply cancelCover i hi
    rw [hg,hg,e,he,he]
    apply hc P _ _ _ _ rfl
    rw [Category.assoc,Category.assoc,h]
  obtain ⟨w,hw,hw'⟩ := extend_one v (X := B) (R := B) (fun T a y => g T y a)
    (fun _ _ _ _ _ => hg _ _ _ _ _) hc'
  exact ⟨fun T x y => w T y x,fun _ _ _ _ _ => hw _ _ _ _ _,fun T a b =>
    (hw' T b _).trans (he T a b)⟩

lemma cover_three (a b c : T ⟶ B) :
    ∃ (P : Over S) (i : P ⟶ T) (_h : Epi i) (x y z : P ⟶ Q),
      i ≫ a = x ≫ v ∧ i ≫ b = y ≫ v ∧ i ≫ c = z ≫ v := by
  obtain ⟨P,i,x,ha,hi,_⟩ := cover v a
  obtain ⟨L,j,y,hb,hj,_⟩ := cover v (i ≫ b)
  obtain ⟨M,k,z,hc,hk,_⟩ := cover v (j ≫ i ≫ c)
  have : Epi i := Over.epi_of_epi_left _
  have : Epi j := Over.epi_of_epi_left _
  have : Epi k := Over.epi_of_epi_left _
  refine ⟨M,k ≫ j ≫ i,inferInstance,k ≫ j ≫ x,k ≫ y,z,?_,?_,?_⟩
  · simp only [Category.assoc,ha]
  · simp only [Category.assoc,hb]
  · simpa only [Category.assoc] using hc

end Fpqc
end MGPAuxMerelProjNorm.Transfer

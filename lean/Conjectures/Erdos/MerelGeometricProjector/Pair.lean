import Mathlib

namespace MGPAuxMerelProjNorm.PB
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {S : Scheme.{0}} {X Y Z T : Over S} (r : X ⟶ Z) (p : Y ⟶ Z)

def obj : Over S := Over.mk (pullback.snd r.left p.left ≫ Y.hom)

def fst : obj r p ⟶ X := Over.homMk (pullback.fst r.left p.left) (by
  change pullback.fst r.left p.left ≫ X.hom = pullback.snd r.left p.left ≫ Y.hom
  rw [← Over.w r, ← Over.w p, ← Category.assoc,pullback.condition,Category.assoc])

def snd : obj r p ⟶ Y := Over.homMk (pullback.snd r.left p.left) rfl

lemma condition : fst r p ≫ r = snd r p ≫ p := Over.OverMorphism.ext pullback.condition

def lift (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) : T ⟶ obj r p := by
  have h' : a.left ≫ r.left = b.left ≫ p.left := congrArg (fun k : T ⟶ Z => k.left) h
  exact Over.homMk (pullback.lift a.left b.left h') (by
    change pullback.lift a.left b.left h' ≫ pullback.snd r.left p.left ≫ Y.hom = T.hom
    rw [← Category.assoc,pullback.lift_snd,Over.w])

lemma lift_fst (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) :
    lift r p a b h ≫ fst r p = a := Over.OverMorphism.ext (pullback.lift_fst ..)

lemma lift_snd (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) :
    lift r p a b h ≫ snd r p = b := Over.OverMorphism.ext (pullback.lift_snd ..)

lemma ext {a b : T ⟶ obj r p} (ha : a ≫ fst r p = b ≫ fst r p)
    (hb : a ≫ snd r p = b ≫ snd r p) : a = b := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext (f := r.left) (g := p.left)
    (congrArg (fun k : T ⟶ X => k.left) ha) (congrArg (fun k : T ⟶ Y => k.left) hb)

def term (A : Over S) : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)

lemma term_comp (a : T ⟶ X) : a ≫ term X = term T := Over.OverMorphism.ext (Over.w a)

abbrev prod (A B : Over S) := obj (term A) (term B)
abbrev left (A B : Over S) := fst (term A) (term B)
abbrev right (A B : Over S) := snd (term A) (term B)

def pair (a : T ⟶ X) (b : T ⟶ Y) : T ⟶ prod X Y :=
  lift _ _ a b ((term_comp a).trans (term_comp b).symm)

lemma pair_left (a : T ⟶ X) (b : T ⟶ Y) : pair a b ≫ left X Y = a := lift_fst ..
lemma pair_right (a : T ⟶ X) (b : T ⟶ Y) : pair a b ≫ right X Y = b := lift_snd ..

end
end MGPAuxMerelProjNorm.PB

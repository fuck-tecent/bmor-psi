import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D7
import Conjectures.Erdos.MerelGeometricProjector.D5

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open BC

variable {k L A : CommRingCat.{0}} {Y : Over (Spec k)}

abbrev Fiber (Y : Over (Spec k)) (δ : k ⟶ L) :=
  res (Spec.map δ) (base Y (Spec.map δ))

abbrev coord (Y : Over (Spec k)) (δ : k ⟶ L) : Fiber Y δ ⟶ Y :=
  Over.homMk (pullback.fst Y.hom (Spec.map δ)) pullback.condition

abbrev stem (Y : Over (Spec k)) (δ : k ⟶ L) : Fiber Y δ ⟶ aff δ :=
  apex (Spec.map δ) _

def pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    T ⟶ Fiber Y δ :=
  Over.homMk (pullback.lift y.left j.left ((Over.w y).trans (Over.w j).symm)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ Spec.map δ = _
    rw [← Category.assoc,pullback.lift_snd]
    exact Over.w j)

lemma coord_pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    pair j y ≫ coord Y δ = y :=
  Over.OverMorphism.ext (pullback.lift_fst ..)

lemma stem_pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    pair j y ≫ stem Y δ = j :=
  Over.OverMorphism.ext (pullback.lift_snd ..)

lemma fiber_ext {T : Over (Spec k)} {δ : k ⟶ L} {p q : T ⟶ Fiber Y δ}
    (h₁ : p ≫ coord Y δ = q ≫ coord Y δ) (h₂ : p ≫ stem Y δ = q ≫ stem Y δ) :
    p = q := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun t => t.left) h₁
  · exact congrArg (fun t => t.left) h₂

lemma stem_generic (Y : Over (Spec k)) (δ : k ⟶ L) [IsIntegral (Fiber Y δ).left] :
    ∃ (v : L ⟶ (Fiber Y δ).left.functionField) (p : aff (δ ≫ v) ⟶ Fiber Y δ),
      Generic p ∧ p ≫ stem Y δ = sc v (u := δ) rfl ∧
      Spec.map v = (Fiber Y δ).left.fromSpecStalk (genericPoint (Fiber Y δ).left) ≫
        (base Y (Spec.map δ)).hom := by
  have _ : IsIntegral (base Y (Spec.map δ)).left := inferInstanceAs (IsIntegral (Fiber Y δ).left)
  obtain ⟨v,p,hp⟩ := generic_exists (X := base Y (Spec.map δ))
  let q : aff (δ ≫ v) ⟶ Fiber Y δ := Over.homMk p.left (by
    change p.left ≫ (base Y (Spec.map δ)).hom ≫ Spec.map δ = Spec.map (δ ≫ v)
    rw [← Category.assoc,Over.w,Spec.map_comp]
    rfl)
  have he : q.left = p.left := rfl
  refine ⟨v,q,he.trans hp,Over.OverMorphism.ext ?_,?_⟩
  · change q.left ≫ _ = Spec.map v
    rw [he]
    exact Over.w p
  · unfold Generic at hp
    exact (Over.w p).symm.trans (congrArg (fun f => f ≫ (base Y (Spec.map δ)).hom) hp)

lemma generic_image {U X : Scheme.{0}} [IsIntegral U] [IsIntegral X]
    (f : U ⟶ X) {t : U} (h : f t = genericPoint X) :
    f (genericPoint U) = genericPoint X := by
  have hs := (genericPoint_specializes t).map f.continuous
  rw [h] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq

lemma sc_ext {u : k ⟶ L} {w : k ⟶ A} (a b : L ⟶ A)
    (ha : u ≫ a = w) (hb : u ≫ b = w) (h : sc a ha = sc b hb) : a = b :=
  Spec.map_inj.mp (congrArg (fun x => x.left) h)

end
end MGPAuxMerelDifferential.Trace

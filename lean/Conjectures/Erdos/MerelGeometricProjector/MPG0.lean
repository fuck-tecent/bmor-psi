import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D7

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential.BC

noncomputable section

variable {S : Scheme.{0}} {X Y q T : Over S}

lemma subgroup_law (G : GroupLaw X) (hG : Pulls G)
    (j : Y ⟶ X) [Mono j]
    (h : ∀ U, let _ := G U
      ∃ D : AddSubgroup (U ⟶ X), ∀ z, z ∈ D ↔ ∃ y : U ⟶ Y, y ≫ j = z) :
    ∃ J : GroupLaw Y, Pulls J ∧ Linear J G j := by
  let _ : ∀ U, AddCommGroup (U ⟶ X) := G
  have h' (U : Over S) : ∃ D : AddSubgroup (U ⟶ X),
      ∀ z, z ∈ D ↔ ∃ y : U ⟶ Y, y ≫ j = z := h U
  choose D hD using h'
  let p (U : Over S) (y : U ⟶ Y) : D U :=
    ⟨y ≫ j,(hD U _).mpr ⟨y,rfl⟩⟩
  have hp (U : Over S) : Function.Bijective (p U) := by
    refine ⟨fun y z he => (cancel_mono j).mp (congrArg Subtype.val he),?_⟩
    intro z
    obtain ⟨y,hy⟩ := (hD U z).mp z.property
    exact ⟨y,Subtype.ext hy⟩
  let e (U : Over S) := Equiv.ofBijective (p U) (hp U)
  let J : GroupLaw Y := fun U => (e U).addCommGroup
  let _ : ∀ U, AddCommGroup (U ⟶ Y) := J
  have hj : Linear J G j := by
    intro U x y
    have hh : e U (x+y) = e U x + e U y := map_add (e U).addEquiv x y
    exact congrArg Subtype.val hh
  refine ⟨J,?_,hj⟩
  intro U V u x y
  apply (cancel_mono j).mp
  change (u ≫ (x+y)) ≫ j = (u ≫ x + u ≫ y) ≫ j
  rw [Category.assoc,post_add hj,pre_add G hG,post_add hj,Category.assoc,Category.assoc]

abbrev viewed (p : Y ⟶ q) : Over q.left := Over.mk p.left

def lower {U : Over q.left} (p : Y ⟶ q) (z : U ⟶ viewed p) :
    res q.hom U ⟶ Y :=
  Over.homMk z.left (by
    change z.left ≫ Y.hom = U.hom ≫ q.hom
    rw [← Over.w p,← Category.assoc]
    exact congrArg (fun w => w ≫ q.hom) (Over.w z))

lemma lower_spec {U : Over q.left} (p : Y ⟶ q) (z : U ⟶ viewed p) :
    lower p z ≫ p = apex q.hom U :=
  Over.OverMorphism.ext (Over.w z)

def inclusion (p : Y ⟶ q) (i : Y ⟶ X) : viewed p ⟶ base X q.hom :=
  (compEquiv X q.hom (viewed p)).symm (lower p (𝟙 _) ≫ i)

lemma subj {U : Over q.left} (p : Y ⟶ q) (i : Y ⟶ X) (z : U ⟶ viewed p) :
    compEquiv X q.hom U (z ≫ inclusion p i) = lower p z ≫ i := by
  rw [natE,inclusion,Equiv.apply_symm_apply,← Category.assoc]
  exact congrArg (fun t => t ≫ i) (Over.OverMorphism.ext (Category.comp_id _))

lemma monic (p : Y ⟶ q) (i : Y ⟶ X)
    (hm : ∀ U, Function.Injective (fun y : U ⟶ Y => (y ≫ p,y ≫ i))) :
    Mono (inclusion p i) := by
  constructor
  intro U a b h
  have he := congrArg (compEquiv X q.hom U) h
  rw [subj,subj] at he
  have hf : lower p a = lower p b := hm _ (Prod.ext
    ((lower_spec p a).trans (lower_spec p b).symm) he)
  exact Over.OverMorphism.ext (congrArg (fun w => w.left) hf)

lemma law_from_family (G : GroupLaw X) (hG : Pulls G)
    (p : Y ⟶ q) (i : Y ⟶ X) [Mono (inclusion p i)]
    (h : ∀ (U : Over S) (t : U ⟶ q), let _ := G U
      ∃ D : AddSubgroup (U ⟶ X), ∀ z, z ∈ D ↔ ∃ y : U ⟶ Y, y ≫ p = t ∧ y ≫ i = z) :
    ∃ J : GroupLaw (viewed p), Pulls J ∧ Linear J (law X q.hom G) (inclusion p i) := by
  let _ : ∀ U, AddCommGroup (U ⟶ X) := G
  let _ : ∀ U, AddCommGroup (U ⟶ base X q.hom) := law X q.hom G
  apply subgroup_law _ (pulls q.hom G hG)
  intro U
  obtain ⟨D,hD⟩ := h _ (apex q.hom U)
  refine ⟨D.comap (addEquiv q.hom G U).toAddMonoidHom,?_⟩
  intro z
  change compEquiv X q.hom U z ∈ D ↔ _
  rw [hD]
  constructor
  · rintro ⟨y,hy,hi⟩
    let x : U ⟶ viewed p := Over.homMk y.left (congrArg (fun w => w.left) hy)
    refine ⟨x,(compEquiv X q.hom U).injective ?_⟩
    rw [subj]
    exact hi
  · rintro ⟨x,rfl⟩
    exact ⟨lower p x,lower_spec p x,(subj p i x).symm⟩

end
end MGPAuxMerelFamily

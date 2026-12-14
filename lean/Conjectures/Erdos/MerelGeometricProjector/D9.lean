import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D7
import Conjectures.Erdos.MerelGeometricProjector.D8

namespace MGPAuxMerelDifferential.BC

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section

variable {k L A : CommRingCat.{0}} {X U Y : Over (Spec k)}
variable (u : k ⟶ L) {w : L ⟶ A} {t : k ⟶ A} (h : u ≫ w = t)

def resIso (h : u ≫ w = t) : aff t ≅ res (Spec.map u) (aff w) where
  hom := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map w ≫ Spec.map u = Spec.map t
    rw [Category.id_comp,← Spec.map_comp,h])
  inv := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map t = Spec.map w ≫ Spec.map u
    rw [Category.id_comp,← Spec.map_comp,h])
  hom_inv_id := Over.OverMorphism.ext (Category.id_comp _)
  inv_hom_id := Over.OverMorphism.ext (Category.id_comp _)

def point (h : u ≫ w = t) (X : Over (Spec k)) :
    (aff w ⟶ base X (Spec.map u)) ≃ (aff t ⟶ X) :=
  (compEquiv X (Spec.map u) (aff w)).trans {
    toFun := fun x => (resIso u h).hom ≫ x
    invFun := fun x => (resIso u h).inv ≫ x
    left_inv := fun x => by dsimp only; rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    right_inv := fun x => by dsimp only; rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp] }

lemma point_apply (h : u ≫ w = t) (x : aff w ⟶ base X (Spec.map u)) :
    point u h X x = (resIso u h).hom ≫ compEquiv X (Spec.map u) (aff w) x :=
  rfl

lemma point_linear (h : u ≫ w = t) (x : aff w ⟶ base U (Spec.map u)) (i : U ⟶ X) :
    point u h X (x ≫ act (Spec.map u) i) = point u h U x ≫ i := by
  rw [point_apply,act_app,point_apply,Category.assoc]

lemma point_sub (h : u ≫ w = t) (G : GroupLaw X) (hG : Pulls G)
    (x y : aff w ⟶ base X (Spec.map u)) :
    let _ := law X (Spec.map u) G (aff w)
    let _ := G (aff t)
    point u h X (x-y) = point u h X x - point u h X y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ := law X (Spec.map u) G (aff w)
  have hxy : compEquiv X (Spec.map u) (aff w) (x-y) =
      compEquiv X (Spec.map u) (aff w) x - compEquiv X (Spec.map u) (aff w) y :=
    map_sub (addEquiv (Spec.map u) G (aff w)) x y
  dsimp only
  rw [point_apply u h (x-y),point_apply u h x,point_apply u h y,hxy,pre_sub G hG]

lemma dual_base (h : u ≫ w = t) : u ≫ du w = du t := by
  unfold du
  rw [← Category.assoc,h]

set_option maxHeartbeats 1500000 in
lemma point_drop (h : u ≫ w = t) (x : aff (du w) ⟶ base X (Spec.map u)) :
    point u (dual_base u h) X (drop w ≫ x) =
      drop t ≫ point u (dual_base u h) X x := by
  rw [point_apply,point_apply u _ x,natE,← Category.assoc,← Category.assoc]
  refine congrArg (fun c => c ≫ compEquiv X (Spec.map u) (aff (du w)) x)
    (Over.OverMorphism.ext ?_)
  change 𝟙 _ ≫ (Spec.map (inc A) ≫ Spec.map (fst A)) =
    (Spec.map (inc A) ≫ Spec.map (fst A)) ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

set_option maxHeartbeats 1500000 in
lemma preserves_iff (h : u ≫ w = t) (G : GroupLaw X) (hG : Pulls G)
    (H : GroupLaw Y) (hH : Pulls H) (i : U ⟶ X) (F : U ⟶ Y) :
    Preserves (law X (Spec.map u) G) (law Y (Spec.map u) H)
      (act (Spec.map u) i) (act (Spec.map u) F) w ↔ Preserves G H i F t := by
  let _ := G (aff (du t))
  let _ := H (aff (du t))
  let _ := law X (Spec.map u) G (aff (du w))
  let _ := law Y (Spec.map u) H (aff (du w))
  have e {Z : Over (Spec k)} (J : GroupLaw Z) (hJ : Pulls J) (j : U ⟶ Z)
      (a b : aff (du w) ⟶ base U (Spec.map u)) :
      let _ := J (aff (du t))
      let _ := law Z (Spec.map u) J (aff (du w))
      let r := act (Spec.map u) j
      let p := point u (dual_base u h) U
      drop w ≫ (a ≫ r - b ≫ r) = a ≫ r - b ≫ r ↔
        drop t ≫ (p a ≫ j - p b ≫ j) = p a ≫ j - p b ≫ j := by
    let _ := J (aff (du t))
    let _ := law Z (Spec.map u) J (aff (du w))
    dsimp only
    rw [← (point u (dual_base u h) Z).injective.eq_iff,point_drop u h,point_sub _ _ _ hJ,
      point_linear,point_linear]
  constructor
  · intro l a b
    obtain ⟨a,rfl⟩ := (point u (dual_base u h) U).surjective a
    obtain ⟨b,rfl⟩ := (point u (dual_base u h) U).surjective b
    exact fun ha => (e H hH F a b).mp (l a b ((e G hG i a b).mpr ha))
  · intro l a b ha
    exact (e H hH F a b).mpr (l _ _ ((e G hG i a b).mp ha))

lemma preserves {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (v : k ⟶ CommRingCat.of E) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Preserves G H i F v := by
  let s := Spec.map v
  have _ := act_open s i
  apply (preserves_iff v (Category.comp_id v) G hG H hH i F).mp
  exact preserves_closed _ (pulls s G hG) _ (pulls s H hH) _ _

end
end MGPAuxMerelDifferential.BC

import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.MPG0

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential.BC

noncomputable section
variable {S : Scheme.{0}} {X q U V : Over S}

def relIso (t : U ⟶ q) : U ≅ res q.hom (viewed t) where
  hom := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ t.left ≫ q.hom = U.hom
    rw [Category.id_comp,Over.w])
  inv := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ U.hom = t.left ≫ q.hom
    rw [Category.id_comp,Over.w])
  hom_inv_id := Over.OverMorphism.ext (Category.id_comp _)
  inv_hom_id := Over.OverMorphism.ext (Category.id_comp _)

def transport (X : Over S) (t : U ⟶ q) : (viewed t ⟶ base X q.hom) ≃ (U ⟶ X) :=
  (compEquiv X q.hom (viewed t)).trans
    { toFun := fun z => (relIso t).hom ≫ z
      invFun := fun z => (relIso t).inv ≫ z
      left_inv := fun z => by dsimp only; rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
      right_inv := fun z => by dsimp only; rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp] }

lemma transport_add (G : GroupLaw X) (hG : Pulls G) (t : U ⟶ q)
    (x y : viewed t ⟶ base X q.hom) :
    let _ := G U
    let _ := law X q.hom G (viewed t)
    transport X t (x + y) = transport X t x + transport X t y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ := law X q.hom G (viewed t)
  exact map_add ((pull G hG (relIso t).hom).comp (addEquiv q.hom G (viewed t)).toAddMonoidHom) x y

def tr (G : GroupLaw X) (hG : Pulls G) (t : U ⟶ q) :
    let _ := G U
    let _ := law X q.hom G (viewed t)
    (viewed t ⟶ base X q.hom) ≃+ (U ⟶ X) := by
  let _ := G U
  let _ := law X q.hom G (viewed t)
  exact { toEquiv := transport X t, map_add' := transport_add G hG t }

def overMap (u : U ⟶ V) (t : V ⟶ q) : viewed (u ≫ t) ⟶ viewed t :=
  Over.homMk u.left rfl

lemma rel_natural (u : U ⟶ V) (t : V ⟶ q)
    (x : viewed t ⟶ base X q.hom) :
    transport X (u ≫ t) (overMap u t ≫ x) = u ≫ transport X t x := by
  change (relIso (u ≫ t)).hom ≫ compEquiv X q.hom _ (overMap u t ≫ x) =
    u ≫ (relIso t).hom ≫ compEquiv X q.hom _ x
  rw [natE,← Category.assoc,← Category.assoc]
  refine congrArg (fun a => a ≫ compEquiv X q.hom _ x) (Over.OverMorphism.ext ?_)
  exact (Category.id_comp u.left).trans (Category.comp_id u.left).symm

abbrev Family (q X : Over S) := ∀ T : Over S, (T ⟶ q) → (T ⟶ X) → (T ⟶ X)

def encode (e : base X q.hom ⟶ base X q.hom) : Family q X :=
  fun _ t x => transport X t ((transport X t).symm x ≫ e)

lemma encode_eta (e : base X q.hom ⟶ base X q.hom)
    (t : U ⟶ q) (z : viewed t ⟶ base X q.hom) :
    encode e U t (transport X t z) = transport X t (z ≫ e) := by
  unfold encode
  rw [Equiv.symm_apply_apply]

lemma encode_natural (e : base X q.hom ⟶ base X q.hom)
    (u : U ⟶ V) (t : V ⟶ q) (x : V ⟶ X) :
    u ≫ encode e V t x = encode e U (u ≫ t) (u ≫ x) := by
  obtain ⟨z,rfl⟩ := (transport X t).surjective x
  rw [encode_eta,← rel_natural,← rel_natural,encode_eta,Category.assoc]

lemma encode_linear (G : GroupLaw X) (hG : Pulls G)
    (e : base X q.hom ⟶ base X q.hom)
    (he : Linear (law X q.hom G) (law X q.hom G) e)
    (t : U ⟶ q) (x y : U ⟶ X) :
    let _ := G U
    encode e U t (x+y) = encode e U t x + encode e U t y := by
  let _ := G U
  let _ := law X q.hom G (viewed t)
  obtain ⟨z,rfl⟩ := (transport X t).surjective x
  obtain ⟨w,rfl⟩ := (transport X t).surjective y
  dsimp only
  rw [← transport_add G hG,encode_eta,encode_eta,encode_eta,post_add he,transport_add G hG]

end
end MGPAuxMerelFamily

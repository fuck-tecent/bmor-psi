import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.TotallySplit
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private noncomputable def geoPullbackSections {T X Y : Scheme.{0}} (f : X ⟶ Y) (p : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = p} ≃
      {s : T ⟶ pullback f p // s ≫ pullback.snd f p = 𝟙 T} where
  toFun x := ⟨pullback.lift x.val (𝟙 T) (by rw [x.property, Category.id_comp]), by simp⟩
  invFun s := ⟨s.val ≫ pullback.fst f p, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.property, Category.id_comp]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · simp
    · simp [s.property]

private lemma geoEtaleCount (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [Module.Finite F A] [Algebra.Etale F A] :
    ENat.card (A →ₐ[F] F) = (Module.finrank F A : ENat) := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower F inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum F A
  let s := Algebra.FormallyEtale.equivPiOfIsSepClosed F A
  rw [ENat.card_congr e, s.toLinearEquiv.finrank_eq, Module.finrank_pi,
    ENat.card_eq_coe_fintype_card]

private lemma geo_sections {F : Type} [Field F] {Z : AlgebraicGeometry.Scheme.{0}}
    [AlgebraicGeometry.IsAffine Z] (g : Z ⟶ Spec (CommRingCat.of F)) :
    let φ := Spec.preimage (Z.isoSpec.inv ≫ g)
    letI := φ.hom.toAlgebra
    Nonempty ({s : Spec (CommRingCat.of F) ⟶ Z // s ≫ g = 𝟙 _} ≃
      (Γ(Z, ⊤) →ₐ[F] F)) := by
  intro φ
  let := φ.hom.toAlgebra
  have hφ : Spec.map φ = Z.isoSpec.inv ≫ g := Spec.map_preimage _
  refine ⟨{
    toFun := fun s => { toRingHom := (Spec.preimage (s.val ≫ Z.isoSpec.hom)).hom
                        commutes' := ?_ }
    invFun := fun f => ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Z.isoSpec.inv, ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro r
    have h : φ ≫ Spec.preimage (s.val ≫ Z.isoSpec.hom) = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, hφ, Category.assoc,
        Iso.hom_inv_id_assoc, s.property, Spec.map_id]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r
  · have h : φ ≫ CommRingCat.ofHom f.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact f.commutes r
    rw [Category.assoc, ← hφ, ← Spec.map_comp, h, Spec.map_id]
  · intro s
    apply Subtype.ext
    change Spec.map (Spec.preimage (s.val ≫ Z.isoSpec.hom)) ≫ Z.isoSpec.inv = s.val
    rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro f
    apply AlgHom.toRingHom_injective
    change (Spec.preimage ((Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Z.isoSpec.inv) ≫ Z.isoSpec.hom)).hom = f.toRingHom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map, CommRingCat.hom_ofHom]

private lemma geoCount {F : Type} [Field F] [IsAlgClosed F]
    {Z : Scheme.{0}} [IsAffine Z] (g : Z ⟶ Spec (CommRingCat.of F))
    [IsFinite g] [Etale g] (d : ℕ) (hd : ∀ t, g.finrank t = d) :
    ENat.card {s : Spec (CommRingCat.of F) ⟶ Z // s ≫ g = 𝟙 _} = (d : ENat) := by
  let φ := Spec.preimage (Z.isoSpec.inv ≫ g)
  let : Algebra F Γ(Z, ⊤) := φ.hom.toAlgebra
  have he : Spec.map φ = Z.isoSpec.inv ≫ g := Spec.map_preimage _
  have hf : Module.Finite F Γ(Z, ⊤) :=
    (IsFinite.SpecMap_iff φ).mp (by rw [he]; infer_instance)
  have het : Algebra.Etale F Γ(Z, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mp (by rw [he]; infer_instance)
  have hr := Scheme.Hom.finrank_SpecMap_algebraMap F Γ(Z, ⊤) (IsLocalRing.closedPoint F)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  change (Spec.map φ).finrank (IsLocalRing.closedPoint F) = Module.finrank F Γ(Z, ⊤) at hr
  rw [he, Scheme.Hom.finrank_comp_left_of_isIso] at hr
  have hk : Module.finrank F Γ(Z, ⊤) = d := hr.symm.trans (hd (IsLocalRing.closedPoint F))
  obtain ⟨e⟩ := geo_sections g
  exact (ENat.card_congr e).trans ((geoEtaleCount F Γ(Z, ⊤)).trans (congrArg Nat.cast hk))

theorem Conjectures.Erdos.MerelGeometricFiber : (by
  classical
  exact
    ∀ (F : Type) [Field F] [IsAlgClosed F],
    let T := AlgebraicGeometry.Spec (CommRingCat.of F)
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsFinite f → AlgebraicGeometry.Etale f →
    ∀ d : ℕ, (∀ y : Y, AlgebraicGeometry.Scheme.Hom.finrank f y = d) →
    ∀ p : Quiver.Hom T Y,
    Set.encard {x : Quiver.Hom T X | CategoryTheory.CategoryStruct.comp x f = p} = (d : ENat)) := by
  classical
  intro F _ _ T X Y f hf he d hd p
  change ENat.card {x : T ⟶ X // x ≫ f = p} = (d : ENat)
  refine (ENat.card_congr (geoPullbackSections f p)).trans ?_
  have : IsAffine (pullback f p) := isAffine_of_isAffineHom (pullback.snd f p)
  refine geoCount (F := F) (pullback.snd f p) d ?_
  intro y
  exact (Scheme.Hom.finrank_pullback_snd f p y).trans (hd (p y))

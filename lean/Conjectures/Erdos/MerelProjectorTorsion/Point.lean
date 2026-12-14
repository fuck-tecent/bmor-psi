import Mathlib

set_option maxHeartbeats 1500000 in
private theorem merelCountFromEtale : (by
  classical
  exact
    ∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
      [Module.Finite F A] [Algebra.Etale F A],
    Set.encard (Set.univ : Set (A →ₐ[F] F)) = (Module.finrank F A : ENat)) := by
  classical
  intro F A _ _ _ _ _ _
  let _ : IsArtinianRing A := IsArtinianRing.of_finite F A
  let _ : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  let e : A ≃ₐ[F] (PrimeSpectrum A → F) :=
    Algebra.FormallyEtale.equivPiOfIsSepClosed F A
  let proj (p : PrimeSpectrum A) : A →ₐ[F] F :=
    (Pi.evalAlgHom F (fun _ : PrimeSpectrum A => F) p).comp e.toAlgHom
  have hf : Function.Bijective proj := by
    constructor
    · intro p q h
      by_contra hpq
      let a := e.symm (Pi.single p (1 : F))
      have hh : e a p = e a q := congrArg (fun f : A →ₐ[F] F => f a) h
      have ea : e a = Pi.single p (1 : F) := e.apply_symm_apply _
      rw [ea, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hpq)] at hh
      exact one_ne_zero hh
    · intro f
      let p : PrimeSpectrum F := ⟨⊥, inferInstance⟩
      refine ⟨p.comap f, ?_⟩
      ext x
      change e x (p.comap f) = f x
      exact (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap f x p).trans
        (Algebra.FormallyEtale.equivPiOfIsSepClosed_self_apply (f x) p)
  let q := Equiv.ofBijective proj hf
  let _ : Fintype (A →ₐ[F] F) := Fintype.ofEquiv (PrimeSpectrum A) q
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Fintype.card_congr q]
  exact congrArg (fun n : ℕ => (n : ENat))
    ((Module.finrank_fintype_fun_eq_card F).symm.trans e.toLinearEquiv.finrank_eq.symm)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MPTLocalSections

private noncomputable def liftSections {X Y T : Scheme.{0}} (f : X ⟶ Y) (p : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = p} ≃
      {s : T ⟶ pullback f p // s ≫ pullback.snd f p = 𝟙 T} where
  toFun x := ⟨pullback.lift (f := f) (g := p) x.1 (𝟙 T) (by rw [x.2, Category.id_comp]),
    pullback.lift_snd _ _ _⟩
  invFun s := ⟨s.1 ≫ pullback.fst f p, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]⟩
  left_inv x := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans s.2.symm

set_option maxHeartbeats 1400000 in
private lemma sections {F : Type} [Field F] [IsAlgClosed F]
    {S : Scheme.{0}} [IsAffine S] (g : S ⟶ Spec (CommRingCat.of F))
    [IsFinite g] [Etale g] (d : ℕ) (hd : ∀ t, g.finrank t = d) :
    ENat.card {s : Spec (CommRingCat.of F) ⟶ S // s ≫ g = 𝟙 _} = (d : ENat) := by
  classical
  let A : CommRingCat := Γ(S, ⊤)
  let e : S ≅ Spec A := S.isoSpec
  let u : CommRingCat.of F ⟶ A := Spec.preimage (e.inv ≫ g)
  let _ : Algebra F A := u.hom.toAlgebra
  have h : Spec.algebraMap F A = e.inv ≫ g := Spec.map_preimage _
  have hF : IsFinite (Spec.algebraMap F A) := by rw [h]; infer_instance
  have hE : Etale (Spec.algebraMap F A) := by rw [h]; infer_instance
  have hfin : Module.Finite F A := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap F A))).mp hF)
  have het : Algebra.Etale F A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap F A))).mp hE)
  have hr : Module.finrank F A = d := by
    let t : PrimeSpectrum F := ⟨⊥, inferInstance⟩
    have eq : (Spec.algebraMap F A).finrank t = d := by
      rw [h, Scheme.Hom.finrank_comp_left_of_isIso]
      exact hd t
    change (Spec.map (CommRingCat.ofHom (algebraMap F A))).finrank t = d at eq
    rw [Scheme.Hom.finrank_SpecMap_algebraMap F A t,
      Module.rankAtStalk_eq_finrank_of_free] at eq
    exact eq
  let E : (Spec (CommRingCat.of F) ⟶ S) ≃ (Spec (CommRingCat.of F) ⟶ Spec A) :=
    { toFun := fun s => s ≫ e.hom
      invFun := fun s => s ≫ e.inv
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have hE' : {s : Spec (CommRingCat.of F) ⟶ S // s ≫ g = 𝟙 _} ≃ (A →ₐ[F] F) := by
    refine (E.subtypeEquiv ?_).trans (Spec.homEquivAlgHom (R := F) (A := A) (B := F))
    intro s
    change s ≫ g = 𝟙 _ ↔ (s ≫ e.hom) ≫ Spec.algebraMap F A = Spec.algebraMap F F
    have hi : Spec.algebraMap F F = 𝟙 _ := Spec.map_id _
    rw [h, hi, Category.assoc, e.hom_inv_id_assoc]
  have he := merelCountFromEtale F A
  rw [Set.encard_univ, hr] at he
  exact (ENat.card_congr hE').trans he

end MPTLocalSections

set_option maxHeartbeats 700000 in
theorem MPTLocalSections.pointCount : (
by
  classical
  exact
    ∀ (F : Type) [Field F] [IsAlgClosed F],
    let T := AlgebraicGeometry.Spec (CommRingCat.of F)
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsFinite f → AlgebraicGeometry.Etale f →
    ∀ d : ℕ, (∀ y : Y, AlgebraicGeometry.Scheme.Hom.finrank f y = d) →
    ∀ p : Quiver.Hom T Y,
    Set.encard {x : Quiver.Hom T X | CategoryTheory.CategoryStruct.comp x f = p} = (d : ENat)
) := by
  classical
  intro F _ _ T X Y f hf he d hd p
  refine (ENat.card_congr (MPTLocalSections.liftSections f p)).trans ?_
  apply MPTLocalSections.sections (F := F) (pullback.snd f p) d
  intro t
  rw [Scheme.Hom.finrank_pullback_snd, hd]

import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Valuative at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- The constants `E → K` of the curve. -/
abbrev algE {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C] (t : C ⟶ Spec (.of E)) :
    E →+* C.functionField :=
  ((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom

lemma fromSpecStalk_comp_eq {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) :
    C.fromSpecStalk (genericPoint C) ≫ t = Spec.map (CommRingCat.ofHom (algE t)) := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom]
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, Scheme.ΓSpecIso_naturality]
  simp [algE]

lemma appLE_congr {X Y : Scheme.{0}} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (U : Y.Opens) (V : X.Opens)
    (e₁ : V ≤ g₁ ⁻¹ᵁ U) (e₂ : V ≤ g₂ ⁻¹ᵁ U) : g₁.appLE U V e₁ = g₂.appLE U V e₂ := by
  subst h; rfl

/-- **Centre of a valuation (L5, scheme part).** -/
theorem exists_center {E : Type} [Field E] {C X : Scheme.{0}} [IsIntegral C]
    {A : Type} [CommRing A] [Algebra A E]
    (t : C ⟶ Spec (.of E)) (f : X ⟶ Spec (.of A)) (i : C ⟶ X)
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap A E))))
    [IsProper f]
    (R : ValuationSubring C.functionField)
    (hR : ∀ a : A, algE t (algebraMap A E a) ∈ R) :
    ∃ y₀ : X, ∀ U : X.Opens, y₀ ∈ U → ∃ h : genericPoint C ∈ i ⁻¹ᵁ U,
      ∀ a : Γ(X, U), (i.app U ≫ C.presheaf.germ _ _ h).hom a ∈ R := by
  have hEx : ValuativeCriterion.Existence f := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  let φR : A →+* R := ((algE t).comp (algebraMap A E)).codRestrict R hR
  let i₁ : Spec (.of C.functionField) ⟶ X := C.fromSpecStalk (genericPoint C) ≫ i
  let i₂ : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom φR)
  have hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap R C.functionField))) f i₂ := by
    constructor
    simp only [i₁, i₂, Category.assoc, sq.w]
    rw [← Category.assoc, fromSpecStalk_comp_eq, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let S : ValuativeCommSq f :=
    { R := R, K := C.functionField, i₁ := i₁, i₂ := i₂, commSq := hsq }
  obtain ⟨⟨l, hl₁, -⟩⟩ := (hEx S).exists_lift
  change Spec.map (CommRingCat.ofHom (algebraMap R C.functionField)) ≫ l = i₁ at hl₁
  refine ⟨l (IsLocalRing.closedPoint R), fun U hU => ?_⟩
  have hall : ∀ p, l p ∈ U := fun p =>
    ((IsLocalRing.specializes_closedPoint p).map l.base.hom.continuous).mem_open U.isOpen hU
  have hgen : genericPoint C ∈ i ⁻¹ᵁ U := by
    let pt := IsLocalRing.closedPoint (C.presheaf.stalk (genericPoint C))
    have h1 : i₁ pt = i (genericPoint C) := by
      show i (C.fromSpecStalk (genericPoint C) pt) = _
      rw [Scheme.fromSpecStalk_closedPoint]
    show i (genericPoint C) ∈ U
    rw [← h1, ← hl₁]
    exact hall ((Spec.map (CommRingCat.ofHom (algebraMap R C.functionField))) pt)
  refine ⟨hgen, fun a => ?_⟩
  let ψ := CommRingCat.ofHom (algebraMap R C.functionField)
  have e₁ : (⊤ : (Spec (.of R)).Opens) ≤ l ⁻¹ᵁ U := fun p _ => hall p
  have e₂ : (⊤ : (Spec (.of C.functionField)).Opens) ≤ i₁ ⁻¹ᵁ U := fun p _ => by
    rw [← hl₁]; exact hall _
  have hA : i₁.appLE U ⊤ e₂ = l.appLE U ⊤ e₁ ≫ (Spec.map ψ).appTop := by
    rw [appLE_congr hl₁.symm U ⊤ e₂ (by rw [hl₁]; exact e₂), Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]
    rfl
  have hB : i₁.appLE U ⊤ e₂ = (i.app U ≫ C.presheaf.germ _ _ hgen) ≫
      (Scheme.ΓSpecIso (C.presheaf.stalk (genericPoint C))).inv := by
    show (C.fromSpecStalk (genericPoint C) ≫ i).appLE U ⊤ e₂ = _
    rw [Scheme.Hom.comp_appLE]
    show i.app U ≫ ((C.fromSpecStalk (genericPoint C)).app (i ⁻¹ᵁ U) ≫ _) = _
    rw [Scheme.fromSpecStalk_app hgen]
    simp only [Category.assoc, ← Functor.map_comp]
    have hid : ∀ g : Opposite.op (⊤ : (Spec (C.presheaf.stalk (genericPoint C))).Opens) ⟶
        Opposite.op ⊤, (Spec (C.presheaf.stalk (genericPoint C))).presheaf.map g = 𝟙 _ :=
      fun g => by rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    erw [hid, Category.comp_id]
  have hmor : (i.app U ≫ C.presheaf.germ _ _ hgen) =
      l.appLE U ⊤ e₁ ≫ (Spec.map ψ).appTop ≫
        (Scheme.ΓSpecIso (C.presheaf.stalk (genericPoint C))).hom := by
    rw [← Category.assoc, ← hA, hB, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hmor, Scheme.ΓSpecIso_naturality]
  exact Subtype.prop _

end

end PsiFibreParshinGSFS

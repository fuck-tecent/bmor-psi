import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.ChartBase
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsTranscendental

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Curve at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open CategoryTheory AlgebraicGeometry KaehlerDifferential

noncomputable section

theorem smooth_curve_data {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    (∃ ω₀ : Ω[C.functionField⁄E], ∀ ω, ∃ c : C.functionField, ω = c • ω₀) ∧
      ∃ G : Finset C.functionField,
        IntermediateField.adjoin E (G : Set C.functionField) = ⊤ := by
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  obtain ⟨W₀, hW₀, W, hW, hgenW, e, hsmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := t)
      (genericPoint C)
  have hW₀top : W₀ = ⊤ := by
    apply SetLike.coe_injective
    apply Set.eq_univ_of_forall
    intro q
    have hq : q = t (genericPoint C) := Subsingleton.elim _ _
    rw [hq]
    exact e hgenW
  subst hW₀top
  let E' := Γ(Spec (.of E), ⊤)
  let S := Γ(C, W)
  have : Nonempty W := ⟨⟨genericPoint C, hgenW⟩⟩
  let : Algebra E E' := (Scheme.ΓSpecIso (.of E)).inv.hom.toAlgebra
  let : Algebra E' S := (t.appLE ⊤ W e).hom.toAlgebra
  let : Algebra E S := (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e).hom).toAlgebra
  have : IsScalarTower E E' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E S C.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial) a) =
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e ≫
        C.presheaf.germ W (genericPoint C) hgenW) a)
    rw [PsiFibreParshinPointwiseHelper.appLE_top_germ_eq t W e hgenW]
  have : IsFractionRing S C.functionField :=
    functionField_isFractionRing_of_isAffineOpen (X := C) W hW
  have : IsDomain S :=
    Function.Injective.isDomain (algebraMap S C.functionField)
      (IsFractionRing.injective S C.functionField)
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 E' S := hsmooth
  have hbij : Function.Bijective (algebraMap E E') :=
    (Scheme.ΓSpecIso (.of E)).symm.commRingCatIsoToRingEquiv.bijective
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 E E' :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective hbij
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension (1 + 0) E S :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 0 1 E E' S
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 E S := h1
  have : Algebra.IsStandardSmooth E S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  exact ⟨omega_span_one (E := E) (S := S) (K := C.functionField),
    exists_finset_adjoin_eq_top (E := E) (S := S) (K := C.functionField)⟩

/-- **L2 + L3.** There is `t ∈ K` with `D t ≠ 0` spanning `Ω[K⁄E]`, and `K` is finite
over `ℚ(t)`. -/
theorem exists_good_ratFunc {E : Type} [Field E] [NumberField E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∃ φ : RatFunc ℚ →+* C.functionField, D E C.functionField (φ RatFunc.X) ≠ 0 ∧
      (∀ ω : Ω[C.functionField⁄E], ∃ c : C.functionField, ω = c • D E C.functionField (φ RatFunc.X)) ∧
      (letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) C.functionField) := by
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  obtain ⟨⟨ω₀, hω₀⟩, G, hG⟩ := smooth_curve_data t
  have hnt : Nontrivial Ω[C.functionField⁄E] :=
    PsiFibreParshinPointwiseHelper.nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one t
  have hτ : ∃ τ : C.functionField, D E C.functionField τ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have htop := KaehlerDifferential.span_range_derivation E C.functionField
    have hbot : Submodule.span C.functionField
        (Set.range (D E C.functionField)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨τ, rfl⟩
      exact hcon τ
    rw [hbot] at htop
    obtain ⟨a, b, hab⟩ := hnt
    apply hab
    have ha : a ∈ (⊥ : Submodule C.functionField Ω[C.functionField⁄E]) := htop ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule C.functionField Ω[C.functionField⁄E]) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  obtain ⟨τ, hτ⟩ := hτ
  obtain ⟨c₀, hc₀⟩ := hω₀ (D E C.functionField τ)
  have hc₀ne : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₀
    exact hτ hc₀
  have hspan : ∀ ω : Ω[C.functionField⁄E], ∃ c : C.functionField,
      ω = c • D E C.functionField τ := by
    intro ω
    obtain ⟨c, hc⟩ := hω₀ ω
    refine ⟨c * c₀⁻¹, ?_⟩
    rw [hc, hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀ne, mul_one]
  obtain ⟨φ, hφX, hfin⟩ := exists_ratFunc_finite τ hτ hspan G hG
  exact ⟨φ, hφX ▸ hτ, hφX ▸ hspan, hfin⟩

end

end PsiFibreParshinGSFS

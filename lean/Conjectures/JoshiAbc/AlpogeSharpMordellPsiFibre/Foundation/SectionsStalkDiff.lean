import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.ChartBase

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.StalkDiff at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- The germ at the generic point of a section over `W` lies in `O_{C,y}` for `y ∈ W`. -/
lemma stalk_algebraMap_germ {C : Scheme.{0}} [IsIntegral C] (W : C.Opens)
    (hgen : genericPoint C ∈ W) (y : C) (hy : y ∈ W) (r : Γ(C, W)) :
    algebraMap (C.presheaf.stalk y) C.functionField (C.presheaf.germ W y hy r) =
      (C.presheaf.germ W (genericPoint C) hgen).hom r := by
  have := TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := W) hy
    ((genericPoint_spec C).specializes trivial)
  show (C.presheaf.germ W y hy ≫ C.presheaf.stalkSpecializes
    ((genericPoint_spec C).specializes trivial)).hom r = _
  rw [this]

lemma germ_mem_stalkRange {C : Scheme.{0}} [IsIntegral C] (W : C.Opens)
    (hgen : genericPoint C ∈ W) (y : C) (hy : y ∈ W) (r : Γ(C, W)) :
    (C.presheaf.germ W (genericPoint C) hgen).hom r ∈ stalkRange y :=
  ⟨C.presheaf.germ W y hy r, stalk_algebraMap_germ W hgen y hy r⟩

/-- **Subtask C (differentials of the local ring).** On a chart with generator `ϑ`,
`D u ∈ O_{C,y} · ϑ` for every `u ∈ O_{C,y}`. -/
theorem stalk_D_mem {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (ϑ : KaehlerDifferential E C.functionField),
      (∀ a, KaehlerDifferential.D E C.functionField (resP i U h a) = resP i U h (δ a) • ϑ) →
      ∀ (y : C), i y ∈ U → ∀ u ∈ stalkRange y,
        ∃ c ∈ stalkRange y, KaehlerDifferential.D E C.functionField u = c • ϑ := by
  intro h ϑ hϑ y hy u hu
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  obtain ⟨V, hUV, hU, hV, -⟩ := hch
  have hUne : U ≠ ⊥ := by
    rintro rfl
    simp at h
  obtain ⟨hVtop, hAff, -, -, eAlg, heAlg⟩ :=
    PsiFibreParshinPointwiseHelper.pullback_affine_pushout_data (R := NumberField.RingOfIntegers E)
      (E := E) t f i sq U V hUV hU hV hUne
  let : Algebra Γ(Spec (.of (NumberField.RingOfIntegers E)), V) Γ(X, U) :=
    (f.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(Spec (.of (NumberField.RingOfIntegers E)), V) E :=
    (((PsiFibreParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appLE V ⊤ hVtop ≫
      (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  let : Algebra E Γ(C, i ⁻¹ᵁ U) :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  let DD := KaehlerDifferential.D E C.functionField
  -- the subring of good elements
  let S : Subring C.functionField :=
    { carrier := {x | x ∈ stalkRange y ∧ ∃ c ∈ stalkRange y, DD x = c • ϑ}
      mul_mem' := by
        rintro a b ⟨ha, ca, hca, hDa⟩ ⟨hb, cb, hcb, hDb⟩
        refine ⟨mul_mem ha hb, a * cb + b * ca, add_mem (mul_mem ha hcb) (mul_mem hb hca), ?_⟩
        rw [Derivation.leibniz, hDa, hDb, smul_smul, smul_smul, add_smul]
      one_mem' := ⟨one_mem _, 0, zero_mem _, by simp⟩, add_mem' := by
        rintro a b ⟨ha, ca, hca, hDa⟩ ⟨hb, cb, hcb, hDb⟩
        refine ⟨add_mem ha hb, ca + cb, add_mem hca hcb, ?_⟩
        rw [map_add, hDa, hDb, add_smul]
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
      neg_mem' := by
        rintro a ⟨ha, ca, hca, hDa⟩
        refine ⟨neg_mem ha, -ca, neg_mem hca, ?_⟩
        rw [map_neg, hDa, neg_smul] }
  have hyW : y ∈ i ⁻¹ᵁ U := hy
  let g := (C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom
  -- constants are good
  have hconst : ∀ e : E, algebraMap E C.functionField e ∈ S := by
    intro e
    refine ⟨germ_mem_stalkRange ⊤ trivial y trivial _, 0, zero_mem _, ?_⟩
    rw [zero_smul]
    exact Derivation.map_algebraMap _ e
  -- restrictions are good
  have hres : ∀ b : Γ(X, U), resP i U h b ∈ S := fun b =>
    ⟨res_mem_stalk i U h y hy b, resP i U h (δ b), res_mem_stalk i U h y hy (δ b), hϑ b⟩
  -- all sections over `i ⁻¹ᵁ U` are good
  have hsec : ∀ r : Γ(C, i ⁻¹ᵁ U), g r ∈ S := by
    intro r
    obtain ⟨z, rfl⟩ := eAlg.surjective r
    induction z using TensorProduct.inductionOn with
    | tmul e b =>
      have hz : e ⊗ₜ b = e • (1 ⊗ₜ b :
          TensorProduct Γ(Spec (.of (NumberField.RingOfIntegers E)), V) E Γ(X, U)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, Algebra.smul_def, map_mul, heAlg]
      refine S.mul_mem ?_ (hres b)
      have := PsiFibreParshinPointwiseHelper.germ_comp_tAppLE_eq t i U h e
      exact this ▸ hconst e
    | add x z hx hz => rw [map_add, map_add]; exact S.add_mem hx hz
  -- inverses of good elements that are units of the stalk
  have hinv : ∀ x ∈ S, x⁻¹ ∈ stalkRange y → x⁻¹ ∈ S := by
    rintro x ⟨hx, c, hc, hDx⟩ hxi
    refine ⟨hxi, -(x⁻¹ ^ 2 * c), neg_mem (mul_mem (pow_mem hxi 2) hc), ?_⟩
    rw [Derivation.leibniz_inv, hDx, smul_smul, neg_mul]
  -- localization
  obtain ⟨s, rfl⟩ := hu
  let : Algebra Γ(C, i ⁻¹ᵁ U) (C.presheaf.stalk y) :=
    (C.presheaf.germ (i ⁻¹ᵁ U) y hyW).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (C.presheaf.stalk y) (hAff.primeIdealOf ⟨y, hyW⟩).asIdeal :=
    hAff.isLocalization_stalk ⟨y, hyW⟩
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective
    (hAff.primeIdealOf ⟨y, hyW⟩).asIdeal.primeCompl s
  have hunit : IsUnit (algebraMap Γ(C, i ⁻¹ᵁ U) (C.presheaf.stalk y) (q : Γ(C, i ⁻¹ᵁ U))) :=
    IsLocalization.map_units _ q
  have hq : algebraMap Γ(C, i ⁻¹ᵁ U) (C.presheaf.stalk y) (q : Γ(C, i ⁻¹ᵁ U)) =
      C.presheaf.germ (i ⁻¹ᵁ U) y hyW q := rfl
  have hr : algebraMap Γ(C, i ⁻¹ᵁ U) (C.presheaf.stalk y) r =
      C.presheaf.germ (i ⁻¹ᵁ U) y hyW r := rfl
  set φ := algebraMap (C.presheaf.stalk y) C.functionField
  have hspec := IsLocalization.mk'_spec (C.presheaf.stalk y) r q
  have h1 : φ (IsLocalization.mk' (C.presheaf.stalk y) r q) * g q = g r := by
    rw [← stalk_algebraMap_germ _ h y hyW, ← stalk_algebraMap_germ _ h y hyW, ← hq, ← hr,
      ← map_mul, hspec]
  have hgq : IsUnit (g q) := by
    rw [← stalk_algebraMap_germ _ h y hyW, ← hq]
    exact hunit.map φ
  have hgqi : (g q)⁻¹ ∈ stalkRange y := by
    obtain ⟨w, hw⟩ := hunit
    refine ⟨(w⁻¹ : (C.presheaf.stalk y)ˣ), ?_⟩
    rw [← stalk_algebraMap_germ _ h y hyW, ← hq, ← hw]
    exact map_units_inv φ w
  have hu' : φ (IsLocalization.mk' (C.presheaf.stalk y) r q) = g r * (g q)⁻¹ := by
    rw [← h1, mul_assoc, mul_inv_cancel₀ hgq.ne_zero, mul_one]
  rw [hu']
  exact (S.mul_mem (hsec r) (hinv _ (hsec q) hgqi)).2

end

end PsiFibreParshinGSFS

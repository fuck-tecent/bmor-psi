import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan

namespace G7

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem fin_aux {R E M : Type} [CommRing R] [Field E] [Algebra R E] [AddCommGroup M] [Module R M]
    [Module E M] [IsScalarTower R E M] (G : Submodule R M) (hG : Module.Finite R G) :
    FiniteDimensional E (Submodule.span E (G : Set M)) := by
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := G)).1 hG
  rw [← hs, Submodule.span_span_of_tower]
  infer_instance

theorem genus_generic (C : Scheme.{0}) (t : C ⟶ Spec (.of ℚ)) [SmoothOfRelativeDimension 1 t]
    [IsProper t] [GeometricallyIntegral t] (X : Scheme.{0})
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers ℚ))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers ℚ) ℚ))))
    (hp : IsProper f) (hfl : Flat f) (hred : GeometricallyReduced f)
    (hnodes : ∀ y, ∃ U δ, y ∈ U ∧ ParshinGSFS.chartP f U δ) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra ℚ C.functionField := ParshinGSFS.algE' t
    ∀ (ω₁ : KaehlerDifferential ℚ C.functionField) (x c : C.functionField)
      (U₀ : X.Opens) (h₀ : genericPoint C ∈ i ⁻¹ᵁ U₀) (δ₀ : Γ(X, U₀) → Γ(X, U₀)),
      ParshinGSFS.chartP f U₀ δ₀ →
      (∀ a, KaehlerDifferential.D ℚ C.functionField (ParshinGSFS.resP i U₀ h₀ a) =
        ParshinGSFS.resP i U₀ h₀ (δ₀ a) • ω₁) →
      c ≠ 0 → KaehlerDifferential.D ℚ C.functionField x = c • ω₁ →
      (∀ (U : X.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) (ϑ : KaehlerDifferential ℚ C.functionField),
        (∃ δ, ParshinGSFS.chartP f U δ ∧ ∀ a, KaehlerDifferential.D ℚ C.functionField
          (ParshinGSFS.resP i U h a) = ParshinGSFS.resP i U h (δ a) • ϑ) →
        ∃ a, PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) =
          ParshinGSFS.resP i U h a • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ϑ)) →
      (∀ (U : X.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) (ϑ : KaehlerDifferential ℚ C.functionField),
        (∃ δ, ParshinGSFS.chartP f U δ ∧ ∀ a, KaehlerDifferential.D ℚ C.functionField
          (ParshinGSFS.resP i U h a) = ParshinGSFS.resP i U h (δ a) • ϑ) →
        ∃ a, PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => x • ω₁) =
          ParshinGSFS.resP i U h a • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ϑ)) →
      2 ≤ Module.finrank ℚ (⨅ y : C, let A := (algebraMap (C.presheaf.stalk y) C.functionField).range;
        Submodule.span ℚ {s : KaehlerDifferential ℚ C.functionField |
          ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D ℚ C.functionField u} :
          Submodule ℚ (KaehlerDifferential ℚ C.functionField)) := by
  letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  letI : Algebra ℚ C.functionField := ParshinGSFS.algE' t
  intro ω₁ x c U₀ h₀ δ₀ hch hgen hc hDx hst1 hst2
  have h := Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan
  dsimp only at h
  obtain ⟨hfin, hspan⟩ := h ℚ C t X f i 1 ⟨sq, hp, hfl, hred, hnodes⟩ one_pos
  clear h
  -- ω₁ ≠ 0
  have hω : ω₁ ≠ 0 := by
    intro h0
    obtain ⟨τ, hτ, -, -⟩ := ParshinGSFS.exists_good_ratFunc t
    have hmem : (τ RatFunc.X) ∈ ParshinGSFS.stalkRange (genericPoint C) := by
      refine ⟨τ RatFunc.X, ?_⟩
      simp [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
    obtain ⟨c', -, hc'⟩ := ParshinGSFS.specC t f i sq U₀ δ₀ hch h₀ ω₁ hgen (genericPoint C) h₀ _ hmem
    exact hτ (by rw [hc', h0, smul_zero])
  have hx : ∀ q : ℚ, x ≠ algebraMap ℚ C.functionField q := by
    intro q hq
    have : KaehlerDifferential.D ℚ C.functionField x = 0 := by
      rw [hq, Derivation.map_algebraMap]
    rw [hDx] at this
    exact hω ((smul_eq_zero.1 this).resolve_left hc)
  have hli : LinearIndependent ℚ ![ω₁, x • ω₁] := by
    rw [LinearIndependent.pair_iff]
    intro s r hsr
    rw [← algebraMap_smul C.functionField s ω₁, ← algebraMap_smul C.functionField r (x • ω₁), smul_smul, ← add_smul] at hsr
    have h1 := (smul_eq_zero.1 hsr).resolve_right hω
    by_cases hr : r = 0
    · subst hr
      simp only [map_zero, zero_mul, add_zero] at h1
      exact ⟨(algebraMap ℚ C.functionField).injective (by simpa using h1), rfl⟩
    · exfalso
      apply hx (-s / r)
      have hr' : algebraMap ℚ C.functionField r ≠ 0 := by
        rw [← map_zero (algebraMap ℚ C.functionField)]; exact (algebraMap ℚ _).injective.ne hr
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h1
  set T : Submodule ℚ (TensorPower C.functionField 1 (KaehlerDifferential ℚ C.functionField)) :=
    (⨅ (y : C) (_ : y ∉ (∅ : Set C)), Submodule.span ℚ
      {ω : TensorPower C.functionField 1 (KaehlerDifferential ℚ C.functionField) |
        let A := (algebraMap (C.presheaf.stalk y) C.functionField).range;
        ∃ c ∈ A, ∃ u : Fin 1 → C.functionField, (∀ j, u j ∈ A) ∧
          ω = c • PiTensorProduct.tprod C.functionField
            (fun j => KaehlerDifferential.D ℚ C.functionField (u j))}) with hT
  have hTfin : FiniteDimensional ℚ T := by rw [← hspan]; exact fin_aux _ hfin
  have hm1 : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) ∈ T := by
    rw [← hspan]
    apply Submodule.subset_span
    simp only [SetLike.mem_coe, Submodule.mem_iInf]
    intro U h ϑ hg
    obtain ⟨a, ha⟩ := hst1 U h ϑ hg
    exact Submodule.subset_span ⟨a, ha.symm⟩
  have hm2 : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => x • ω₁) ∈ T := by
    rw [← hspan]
    apply Submodule.subset_span
    simp only [SetLike.mem_coe, Submodule.mem_iInf]
    intro U h ϑ hg
    obtain ⟨a, ha⟩ := hst2 U h ϑ hg
    exact Submodule.subset_span ⟨a, ha.symm⟩
  let e : KaehlerDifferential ℚ C.functionField ≃ₗ[C.functionField]
      TensorPower C.functionField 1 (KaehlerDifferential ℚ C.functionField) :=
    (PiTensorProduct.subsingletonEquiv (R := C.functionField)
      (s := fun _ : Fin 1 => KaehlerDifferential ℚ C.functionField) (0 : Fin 1)).symm
  have he : ∀ v, e v = PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => v) := fun v =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (0 : Fin 1) v
  let eQ := e.restrictScalars ℚ
  have hforms : (⨅ y : C, let A := (algebraMap (C.presheaf.stalk y) C.functionField).range;
        Submodule.span ℚ {s : KaehlerDifferential ℚ C.functionField |
          ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D ℚ C.functionField u} :
          Submodule ℚ (KaehlerDifferential ℚ C.functionField)) = T.map eQ.symm.toLinearMap := by
    rw [hT, Submodule.map_iInf _ eQ.symm.injective]
    refine iInf_congr fun y => ?_
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_pos]
    rw [Submodule.map_span]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨c, hc, u, hu, rfl⟩
      refine ⟨c • PiTensorProduct.tprod C.functionField
        (fun _ : Fin 1 => KaehlerDifferential.D ℚ C.functionField u), ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩, ?_⟩
      rw [← he]
      show e.symm (c • e _) = _
      rw [map_smul, LinearEquiv.symm_apply_apply]
    · rintro ⟨w, ⟨c, hc, u, hu, rfl⟩, rfl⟩
      refine ⟨c, hc, u 0, hu 0, ?_⟩
      have hu' : (fun j => KaehlerDifferential.D ℚ C.functionField (u j)) =
          fun _ : Fin 1 => KaehlerDifferential.D ℚ C.functionField (u 0) := by
        funext j; rw [Subsingleton.elim j 0]
      rw [hu', ← he]
      show e.symm (c • e _) = _
      rw [map_smul, LinearEquiv.symm_apply_apply]
  rw [hforms, LinearEquiv.finrank_map_eq]
  have hli2 : LinearIndependent ℚ ![PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁),
      PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => x • ω₁)] := by
    have := hli.map' eQ.toLinearMap eQ.ker
    convert this using 1
    ext j
    fin_cases j
    · exact (he ω₁).symm
    · exact (he (x • ω₁)).symm
  have h2 := finrank_span_eq_card hli2
  refine le_of_eq_of_le (by rw [h2]; simp) (Submodule.finrank_mono ?_)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact hm1
  · exact hm2

end
end G7

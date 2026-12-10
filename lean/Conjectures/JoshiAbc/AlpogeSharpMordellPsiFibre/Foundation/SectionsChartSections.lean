import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.ChartBase

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.ChartSections at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

/-- On an affine open of an integral scheme, a rational function regular at every point of it
is a section over it. -/
lemma cs_exists_section_of_forall_stalk {C : Scheme.{0}} [IsIntegral C] (W : C.Opens)
    (hW : IsAffineOpen W) (hgen : genericPoint C ∈ W) (g : C.functionField)
    (hg : ∀ y : C, y ∈ W → g ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range) :
    ∃ c : Γ(C, W), C.presheaf.germ W (genericPoint C) hgen c = g := by
  let I : Ideal Γ(C, W) :=
    { carrier := {d | ∃ a : Γ(C, W), C.presheaf.germ W (genericPoint C) hgen d * g =
        C.presheaf.germ W (genericPoint C) hgen a}, add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simp only [map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha⟩
        exact ⟨c * a, by simp only [smul_eq_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases hI : I = ⊤
  · obtain ⟨a, ha⟩ : (1 : Γ(C, W)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
  let p : Spec Γ(C, W) := ⟨m, hm.isPrime⟩
  have hp : hW.fromSpec p ∈ W := by
    have : hW.fromSpec p ∈ Set.range hW.fromSpec := ⟨p, rfl⟩
    rwa [hW.range_fromSpec] at this
  let _ := TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨hW.fromSpec p, hp⟩
  have hloc : IsLocalization.AtPrime (C.presheaf.stalk (hW.fromSpec p)) p.asIdeal :=
    hW.isLocalization_stalk' p hp
  obtain ⟨s, hs⟩ := hg _ hp
  obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
  have hspec := TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := W) hp
    ((genericPoint_spec C).specializes trivial)
  have key : ∀ x : Γ(C, W), algebraMap (C.presheaf.stalk (hW.fromSpec p)) C.functionField
      (algebraMap Γ(C, W) _ x) = C.presheaf.germ W (genericPoint C) hgen x := by
    intro x
    rw [← hspec]; rfl
  have hd : (d : Γ(C, W)) ∈ I := by
    refine ⟨a, ?_⟩
    rw [← hs, ← key, ← key, ← map_mul]
    congr 1
    rw [mul_comm]
    exact IsLocalization.mk'_spec _ _ _
  exact (d.2 (hIm hd)).elim

/-- Clearing denominators in `E ⊗[A] B`. -/
lemma cs_tensor_clear {R A E B : Type} [CommRing R] [IsDomain R] [CommRing A] [Field E] [CommRing B]
    [Algebra R E] [IsFractionRing R E] [Algebra A E] [Algebra A B] (ψ : R →+* A)
    (hψ : ∀ r, algebraMap A E (ψ r) = algebraMap R E r) (x : E ⊗[A] B) :
    ∃ N : R, N ≠ 0 ∧ ∃ b : B, algebraMap R E N • x = (1 : E) ⊗ₜ[A] b := by
  have h1 : ∀ (r : R) (b : B), algebraMap R E r • ((1 : E) ⊗ₜ[A] b) = (1 : E) ⊗ₜ[A] (ψ r • b) := by
    intro r b
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hψ, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hnz : ∀ s ∈ nonZeroDivisors R, s ≠ 0 := fun s hs => nonZeroDivisors.ne_zero hs
  induction x using TensorProduct.inductionOn with
  | tmul e b =>
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) e
    refine ⟨s, hnz s hs, ψ r • b, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀]
    · rw [← h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    · exact (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr (hnz s hs)
  | add x y hx hy =>
    obtain ⟨N₁, hN₁, b₁, hb₁⟩ := hx
    obtain ⟨N₂, hN₂, b₂, hb₂⟩ := hy
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, ψ N₂ • b₁ + ψ N₁ • b₂, ?_⟩
    rw [smul_add, map_mul, mul_smul, mul_smul, smul_comm (algebraMap R E N₁) _ x, hb₁, hb₂, h1, h1,
      TensorProduct.tmul_add]

/-- The `E`-algebra structure on the function field (same as in the G2 spec). -/
private abbrev algE' {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C] (t : C ⟶ Spec (.of E)) :
    Algebra E C.functionField :=
  (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra

/-- **Subtask B (regular functions on a chart).** A function regular at every point of
`C ∩ U` is, up to a nonzero algebraic integer, the restriction of a section over `U`. -/
theorem chart_sections {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField := algE' t
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (g : C.functionField),
      (∀ y : C, i y ∈ U → g ∈ stalkRange y) →
      ∃ N : NumberField.RingOfIntegers E, N ≠ 0 ∧ ∃ a : Γ(X, U),
        algebraMap E C.functionField (N : E) * g = resP i U h a := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  intro h g hg
  obtain ⟨V, hUV, hU, hV, -⟩ := hch
  have hUne : U ≠ ⊥ := by
    rintro rfl
    exact h
  obtain ⟨hVtop, hAff, -, -, hrest⟩ :=
    PsiFibreParshinPointwiseHelper.pullback_affine_pushout_data (R := NumberField.RingOfIntegers E)
      t f i sq U V hUV hU hV hUne
  let A := Γ(Spec (.of (NumberField.RingOfIntegers E)), V)
  let : Algebra A Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra A E :=
    (((PsiFibreParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appLE V ⊤ hVtop ≫
      (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  let : Algebra E Γ(C, i ⁻¹ᵁ U) :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  obtain ⟨eAlg, heAlg⟩ := hrest
  obtain ⟨c, hc⟩ := cs_exists_section_of_forall_stalk (i ⁻¹ᵁ U) hAff h g (fun y hy => hg y hy)
  let ψ : NumberField.RingOfIntegers E →+* A :=
    ((Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv ≫
      (Spec (.of (NumberField.RingOfIntegers E))).presheaf.map (homOfLE le_top).op).hom
  have hψ : ∀ r, algebraMap A E (ψ r) = algebraMap (NumberField.RingOfIntegers E) E r := by
    intro r
    show ((Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv ≫
      (Spec (.of (NumberField.RingOfIntegers E))).presheaf.map (homOfLE le_top).op ≫
      (PsiFibreParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appLE V ⊤ hVtop ≫
      (Scheme.ΓSpecIso (.of E)).hom) r = _
    simp only [Scheme.Hom.map_appLE_assoc]
    have e1 : (PsiFibreParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appLE ⊤ ⊤ le_top =
        (PsiFibreParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [e1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  obtain ⟨N, hN, b, hb⟩ := cs_tensor_clear ψ hψ (eAlg.symm c)
  refine ⟨N, hN, b, ?_⟩
  have h1 : resP i U h b = C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h (i.app U b) := rfl
  have h2 : eAlg (algebraMap (NumberField.RingOfIntegers E) E N • eAlg.symm c) =
      algebraMap E Γ(C, i ⁻¹ᵁ U) (algebraMap (NumberField.RingOfIntegers E) E N) * c := by
    rw [map_smul, AlgEquiv.apply_symm_apply, Algebra.smul_def]
  have h3 := PsiFibreParshinPointwiseHelper.germ_comp_tAppLE_eq t i U h
    (algebraMap (NumberField.RingOfIntegers E) E N)
  rw [h1, ← heAlg, ← hb, h2, map_mul, hc]
  exact congrArg (· * g) h3.symm

end

end PsiFibreParshinGSFS

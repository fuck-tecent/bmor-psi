import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Etale.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-
SPDX-License-Identifier: Apache-2.0

Original contribution by jixinwang99 (@jixinwang99) to the Goldbach Proofs project.
Source: lean/Conjectures/JoshiAbc/AlpogeSharpMordellFiniteBadReduction.lean
Commit: b44ccd69e7d73dfceff10452e6c48db7e3f0d679
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b44ccd69e7d73dfceff10452e6c48db7e3f0d679/lean/Conjectures/JoshiAbc/AlpogeSharpMordellFiniteBadReduction.lean

Excerpt assembled for L-joshi-abc-alpoge-parshin-finite-local-node-support.
It retains the maps to valuation rings, closure in a proper model, spreading of
smoothness, and the rational-map and projective-chart construction of the unmarked
proper model. The marked-point and étale-marking arguments and the original final
theorem were omitted. The extracted proofs and their upstream attributions are
reproduced unchanged. The source contains contributions adapted from the Tau Ceti
contributors and AxiomMath/Stacks, identified beside the corresponding sections.

The complete Apache License, Version 2.0 accompanies this repository in LICENSE.
-/


section

section
open IsDedekindDomain

namespace MarkedReduction

variable {F : Type} [Field F] [NumberField F]


theorem finite_places_containing (a : (NumberField.RingOfIntegers F)) (ha : a ≠ 0) :
    {v : (HeightOneSpectrum (NumberField.RingOfIntegers F)) | a ∈ v.asIdeal}.Finite := by
  have h := Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)
  exact h.subset fun v hv => Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))

noncomputable def integralToValuationRing (v : (HeightOneSpectrum (NumberField.RingOfIntegers F))) : (NumberField.RingOfIntegers F) →+* (v.valuation F).valuationSubring :=
  (algebraMap (NumberField.RingOfIntegers F) F).codRestrict _ fun a => v.valuation_le_one a

noncomputable def awayToValuationRing (a : (NumberField.RingOfIntegers F)) (v : (HeightOneSpectrum (NumberField.RingOfIntegers F))) (hv : a ∉ v.asIdeal) :
    Localization.Away a →+* (v.valuation F).valuationSubring := by
  let φ := integralToValuationRing (F := F) v
  have h := (v.valuation_eq_one_iff_notMem (K := F)).mpr hv
  have hn : algebraMap (NumberField.RingOfIntegers F) F a ≠ 0 := fun e => by simp [e] at h
  let ai : (v.valuation F).valuationSubring :=
    ⟨(algebraMap (NumberField.RingOfIntegers F) F a)⁻¹, by change v.valuation F _ ≤ 1; simp [h]⟩
  exact IsLocalization.Away.lift a (g := φ) (IsUnit.of_mul_eq_one ai (Subtype.ext (mul_inv_cancel₀ hn)))

noncomputable def awayToField (a : (NumberField.RingOfIntegers F)) (ha : a ≠ 0) : Localization.Away a →+* F :=
  IsLocalization.Away.lift a (g := algebraMap (NumberField.RingOfIntegers F) F) (isUnit_iff_ne_zero.mpr (by simpa using ha))

theorem awayToValuationRing_comp (a : (NumberField.RingOfIntegers F)) (ha : a ≠ 0) (v : (HeightOneSpectrum (NumberField.RingOfIntegers F))) (hv : a ∉ v.asIdeal) :
    (v.valuation F).valuationSubring.subtype.comp (awayToValuationRing a v hv) = awayToField a ha := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  ext b
  simp only [RingHom.comp_apply, awayToValuationRing, awayToField, IsLocalization.Away.lift_eq]
  rfl

end MarkedReduction
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

-- The affine-open argument is adapted from AxiomMath/Stacks, Tag 081I,
-- StacksFrontier.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticImage.
private theorem dominant_to_image {X Y : Scheme} (g : X ⟶ Y) [QuasiCompact g] :
    IsSchemeTheoreticallyDominant g.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  let W : Y.affineOpens → g.image.affineOpens := fun U =>
    ⟨g.imageι ⁻¹ᵁ U.val, U.property.preimage g.imageι⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top W
    (g.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)) fun U => ?_
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (g.toImage_app_injective U)

/-- Closing a closed subscheme of a generic fibre recovers that same closed
subscheme on restriction. The generic fibre inclusion need only be a flat
quasi-compact monomorphism, so the base may have infinitely many closed points. -/
theorem closure_pullback {D X M : Scheme} (z : D ⟶ X) (j : X ⟶ M)
    [IsClosedImmersion z] [Mono j] [Flat j] [QuasiCompact j] :
    IsPullback (z ≫ j).toImage z (z ≫ j).imageι j := by
  let k := (z ≫ j).imageι
  let c := (z ≫ j).toImage
  have hw : c ≫ k = z ≫ j := Scheme.Hom.toImage_imageι _
  let e := pullback.lift c z hw
  have hf : e ≫ pullback.fst k j = c := pullback.lift_fst ..
  have hs : e ≫ pullback.snd k j = z := pullback.lift_snd ..
  have outer : IsPullback (𝟙 D) (e ≫ pullback.snd k j) (c ≫ k) j := by
    apply IsPullback.of_horiz_isIso_mono
    exact ⟨by rw [Category.id_comp, hs, hw]⟩
  have inner : IsPullback (𝟙 D) e c (pullback.fst k j) :=
    outer.of_bot (by rw [Category.id_comp, hf]) (.of_hasPullback k j)
  have : IsSchemeTheoreticallyDominant c := dominant_to_image _
  have hd : IsSchemeTheoreticallyDominant e := .of_isPullback inner
  have : IsClosedImmersion (e ≫ pullback.snd k j) := by
    rw [hs]
    infer_instance
  have : IsClosedImmersion e := .of_comp_isClosedImmersion _ (pullback.snd k j)
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hd.ker_eq_bot
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso e) hf hs
end MarkedReduction
end

section
open CategoryTheory AlgebraicGeometry IsDedekindDomain

namespace MarkedReduction

/-- A single principal open works for two simultaneous open conditions on
proper families, provided both conditions hold above the generic point. -/
theorem common_open_of_proper {R : Type} [CommRing R] [IsDomain R]
    {M Z : Scheme.{0}} (t : M ⟶ Spec (.of R)) (d : Z ⟶ Spec (.of R))
    [IsProper t] [IsProper d] (U : M.Opens) (V : Z.Opens)
    (hu : ∀ x : M, t x = (⊥ : PrimeSpectrum R) → x ∈ U)
    (hv : ∀ x : Z, d x = (⊥ : PrimeSpectrum R) → x ∈ V) :
    ∃ a : R, a ≠ 0 ∧
      (∀ x : M, t x ∈ PrimeSpectrum.basicOpen a → x ∈ U) ∧
      (∀ x : Z, d x ∈ PrimeSpectrum.basicOpen a → x ∈ V) := by
  let W : Set (PrimeSpectrum R) := (t '' (U : Set M)ᶜ ∪ d '' (V : Set Z)ᶜ)ᶜ
  have hw : IsOpen W :=
    ((t.isClosedMap _ U.isOpen.isClosed_compl).union
      (d.isClosedMap _ V.isOpen.isClosed_compl)).isOpen_compl
  have hη : (⊥ : PrimeSpectrum R) ∈ W := by
    rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · exact hx (hu x he)
    · exact hx (hv x he)
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη hw
  refine ⟨a, ?_, ?_, ?_⟩
  · simpa using ha
  · intro x hx
    by_contra hn
    exact hW hx (Or.inl ⟨x, hn, rfl⟩)
  · intro x hx
    by_contra hn
    exact hW hx (Or.inr ⟨x, hn, rfl⟩)

end MarkedReduction
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

universe u

theorem property_generic_residue_fiber (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {M X : Scheme.{u}}
    (t : M ⟶ Spec (.of R)) (f : X ⟶ Spec (.of K)) (i : X ⟶ M) (hf : P f)
    (sq : IsPullback i f t (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    P (t.fiberToSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)) := by
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let e := IsLocalization.algEquiv (nonZeroDivisors R) K (⊥ : Ideal R).ResidueField
  let q := Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv ≫
    Spec.map (CommRingCat.ofHom e.toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hq : q ≫ b = (Spec (.of R)).fromSpecResidueField p := by
    refine Eq.trans ?_ (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p)
    change (_ ≫ _) ≫ _ = _ ≫ _
    rw [Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    exact e.commutes r
  have hbig : IsPullback (t.fiberι p) (t.fiberToSpecResidueField p) t (q ≫ b) := by
    rw [hq]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback (hbig.of_right' sq) hf

end MarkedReduction
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace MarkedReduction

/-- An affine chart is smooth at every prime over zero as soon as its generic fibre is
formally smooth. The chart algebra need not be flat over the base. -/
theorem isSmoothAt_of_generic_formallySmooth {R S K : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra.FormallySmooth K (K ⊗[R] S)] (q : PrimeSpectrum S)
    (h : q.asIdeal.comap (algebraMap R S) = ⊥) : Algebra.IsSmoothAt R q.asIdeal := by
  let L := K ⊗[R] S
  letI : Algebra S L := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  have hd : Disjoint (M : Set S) q.asIdeal := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨r, hr, rfl⟩ hq
    have hr0 : r ∈ (⊥ : Ideal R) := h ▸ (show r ∈ q.asIdeal.comap (algebraMap R S) from hq)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) hr0
  have hr : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S L)) := by
    rwa [PrimeSpectrum.localization_comap_range L M]
  obtain ⟨w, rfl⟩ := hr
  have : Algebra.FormallySmooth R K := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth R L := Algebra.FormallySmooth.comp R K L
  have : Algebra.FormallySmooth R (Localization.AtPrime w.asIdeal) :=
    Algebra.FormallySmooth.comp R L _
  let q' := w.comap (algebraMap S L)
  have : IsLocalization.AtPrime (Localization.AtPrime w.asIdeal) q'.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ w.asIdeal
  exact Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv q'.asIdeal.primeCompl (Localization.AtPrime w.asIdeal)
      (Localization.AtPrime q'.asIdeal)).restrictScalars R)

universe u

theorem affine_mem_smoothLocus_of_genericSmooth {R S : CommRingCat.{u}} [IsDomain R]
    (f : Spec S ⟶ Spec R) [LocallyOfFinitePresentation f]
    (x : PrimeSpectrum S) (hx : f x = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R))
    [hf : Smooth (f.fiberToSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R))] :
    x ∈ f.smoothLocus := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  algebraize [φ.hom]
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have : MorphismProperty.RespectsIso (@Smooth.{u}) := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hsm : (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)).Smooth := by
    rw [← CommRingCat.hom_ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)),
      ← HasRingHomProperty.Spec_iff (P := @Smooth),
      ← MorphismProperty.arrow_mk_iso_iff (P := (@Smooth : MorphismProperty Scheme.{u}))
        (Spec.fiberToSpecResidueFieldIso R S p)]
    exact hf
  have : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber S) :=
    RingHom.formallySmooth_algebraMap.mp hsm.formallySmooth
  let q := x.comap φ.hom
  letI : x.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver q.asIdeal x.asIdeal
  have hxs := isSmoothAt_of_generic_formallySmooth (K := p.asIdeal.ResidueField) x (congrArg PrimeSpectrum.asIdeal hx)
  change ((Spec.map φ).stalkMap x).hom.FormallySmooth
  rw [RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso φ x)]
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R)
    (A := Localization.AtPrime q.asIdeal) (B := Localization.AtPrime x.asIdeal)).mp hxs

theorem generic_fiber_subset_smoothLocus {R : CommRingCat.{u}} [IsDomain R] {X : Scheme.{u}}
    (f : X ⟶ Spec R) [LocallyOfFinitePresentation f]
    [hf : Smooth (f.fiberToSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R))] :
    f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} ⊆ (f.smoothLocus : Set X) := by
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  intro x hx
  obtain ⟨i, z, rfl⟩ := X.affineCover.exists_eq x
  let g := X.affineCover.f i
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (X.affineCover.f i))
  have : LocallyOfFinitePresentation g := inferInstanceAs (LocallyOfFinitePresentation (X.affineCover.f i))
  have hgf : LocallyOfFinitePresentation (g ≫ f) := locallyOfFinitePresentation_comp g f
  have he : (g ≫ f) z = p := hx
  have hgfsm : Smooth ((g ≫ f).fiberToSpecResidueField p) := by
    change Smooth (pullback.snd (g ≫ f) ((Spec R).fromSpecResidueField p))
    rw [← pullbackRightPullbackFstIso_inv_snd_snd f ((Spec R).fromSpecResidueField p) g]
    have : Smooth (pullback.snd f ((Spec R).fromSpecResidueField p)) := hf
    infer_instance
  have hz := @affine_mem_smoothLocus_of_genericSmooth R (X.affineOpenCover.X i) inferInstance (g ≫ f) hgf z he hgfsm
  change z ∈ g ⁻¹ᵁ f.smoothLocus
  exact (Scheme.Hom.preimage_smoothLocus_eq g f).symm ▸ hz

end MarkedReduction
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

/-- A principal open on the base over which every point lies in the smooth
locus gives a smooth model over the corresponding localized ring. -/
theorem smooth_after_localizing {R : Type} [CommRing R]
    {M : Scheme.{0}} (t : M ⟶ Spec (.of R)) [LocallyOfFinitePresentation t] (a : R)
    (h : ∀ x : M, t x ∈ PrimeSpectrum.basicOpen a → x ∈ t.smoothLocus) :
    Smooth (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  let g := pullback.snd t b
  let j := pullback.fst t b
  have hw : j ≫ t = g ≫ b := pullback.condition
  have hj : ∀ x, j x ∈ t.smoothLocus := by
    intro x
    apply h
    have he := congrArg (fun f : _ ⟶ Spec (.of R) => f x) hw
    change t (j x) = b (g x) at he
    rw [he]
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le ⟨g x, rfl⟩
  have hsm : Smooth (j ≫ t) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => hj x)
  have hgb : Smooth (g ≫ b) := hw ▸ hsm
  have sq : IsPullback (𝟙 _) g (g ≫ b) b :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact MorphismProperty.of_isPullback sq hgb

theorem exists_smooth_principal_open {R : Type} [CommRing R] [IsDomain R]
    {M : Scheme.{0}} (t : M ⟶ Spec (.of R)) [IsProper t] [LocallyOfFinitePresentation t]
    (h : ∀ x : M, t x = (⊥ : PrimeSpectrum R) → x ∈ t.smoothLocus) :
    ∃ a : R, a ≠ 0 ∧
      Smooth (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))) := by
  obtain ⟨a, ha, hu, _⟩ := common_open_of_proper t t t.smoothLocus t.smoothLocus h h
  exact ⟨a, ha, smooth_after_localizing t a hu⟩

end MarkedReduction
end
end

section




/-

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.

Adapted from TauCetiProject/TauCeti, commit d91980bdc255,

AlgebraicGeometry/Morphisms/Dominant, Morphisms/Separated, and Birational/RationalMap.

Apache License, Version 2.0. The license is reproduced in the repository LICENSE.

Changes: retain the results used by the chart extension and give explicit compositions.

-/



open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

theorem Scheme.IsSeparated.of_isSeparated (f : X ⟶ S) [IsSeparated f] [S.IsSeparated] :
    X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

instance isDominant_fromSpecStalk_genericPoint [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono
    (Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩)⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

theorem Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem (U : X.Opens) {x y : X} (h : y ⤳ x)
    (hx : x ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem y (h.mem_open U.2 hx) := by
  rw [← cancel_mono U.ι]
  simp [SpecMap_stalkSpecializes_fromSpecStalk]

theorem PartialMap.SpecMap_stalkSpecializes_fromSpecStalkOfMem [IrreducibleSpace X]
    (g : X.PartialMap Y) {x : X} (hx : x ∈ g.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  unfold PartialMap.fromFunctionField PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc, Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem]

theorem RationalMap.toPartialMap_domain [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    f.toPartialMap.domain = f.domain := (rfl)

noncomputable def RationalMap.toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : X ⟶ Y :=
  X.topIso.inv ≫ X.homOfLE (f.toPartialMap_domain.trans hf).ge ≫ f.toPartialMap.hom

theorem RationalMap.fromSpecStalk_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) (x : X) :
    X.fromSpecStalk x ≫ f.toHom hf = f.toPartialMap.fromSpecStalkOfMem
      ((f.toPartialMap_domain.trans hf).ge (Set.mem_univ x)) := by
  rw [toHom, PartialMap.fromSpecStalkOfMem, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Opens.ι _)]
  simp

theorem RationalMap.fromSpecStalk_genericPoint_toHom [IsIntegral X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) :
    X.fromSpecStalk (genericPoint X) ≫ f.toHom hf = f.fromFunctionField := by
  rw [fromSpecStalk_toHom]
  conv_rhs => rw [← f.toRationalMap_toPartialMap, fromFunctionField_toRationalMap]

variable [X.Over S] [Y.Over S] [IsIntegral X] [UniversallyClosed (Y ↘ S)] [LocallyOfFiniteType (Y ↘ S)]

theorem RationalMap.domain_ofFunctionField_eq_top
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S) :
    (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).domain = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have := hX x
  have hηx := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hsq : CommSq φ (Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField))) (Y ↘ S) (X.fromSpecStalk x ≫ X ↘ S) :=
    ⟨by rw [hφ, ← SpecMap_stalkSpecializes_fromSpecStalk_assoc hηx]; rfl⟩
  obtain ⟨l, hl₁, hl₂⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ (Y ↘ S) ‹_›).1
    { R := X.presheaf.stalk x, K := X.functionField, i₁ := φ, i₂ := _, commSq := hsq }
    |>.exists_lift
  dsimp only at hl₁ hl₂
  let g := PartialMap.ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂
  refine RationalMap.mem_domain.mpr ⟨g, PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, ?_⟩
  refine RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [fromFunctionField_ofFunctionField, fromFunctionField_toRationalMap, ← hl₁,
    ← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (X ↘ S) (Y ↘ S) l hl₂,
    ← g.SpecMap_stalkSpecializes_fromSpecStalkOfMem]
  rfl

variable [S.IsSeparated] [IsSeparated (Y ↘ S)]

noncomputable def homOfFunctionField (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (φ : Spec X.functionField ⟶ Y) (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S) : X ⟶ Y :=
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ S)
  (RationalMap.ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).toHom
    (RationalMap.domain_ofFunctionField_eq_top hX φ hφ)

variable (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
  (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S)

theorem fromSpecStalk_homOfFunctionField :
    X.fromSpecStalk (genericPoint X) ≫ homOfFunctionField hX φ hφ = φ := by
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ S)
  rw [homOfFunctionField, RationalMap.fromSpecStalk_genericPoint_toHom,
    RationalMap.fromFunctionField_ofFunctionField]

instance isOver_homOfFunctionField : (homOfFunctionField hX φ hφ).IsOver S := by
  rw [Hom.isOver_iff]
  refine ext_of_isDominant (ι := X.fromSpecStalk (genericPoint X)) ?_
  rw [← Category.assoc, fromSpecStalk_homOfFunctionField, hφ]

end AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

/-- A morphism from an entire nonempty open of a nonsingular curve to a proper
target extends over the whole curve, with equality on the specified open. -/
theorem extend_chart_to_proper {X P S : Scheme.{0}} [IsIntegral X] [S.IsSeparated]
    (f : X ⟶ S) (p : P ⟶ S) [IsProper p]
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (h : U.toScheme ⟶ P) (hw : h ≫ p = U.ι ≫ f) :
    ∃ g : X ⟶ P, g ≫ p = f ∧ U.ι ≫ g = h := by
  letI : X.Over S := ⟨f⟩
  letI : P.Over S := ⟨p⟩
  have : UniversallyClosed (P ↘ S) := inferInstanceAs (UniversallyClosed p)
  have : LocallyOfFiniteType (P ↘ S) := inferInstanceAs (LocallyOfFiniteType p)
  have : IsSeparated (P ↘ S) := inferInstanceAs (IsSeparated p)
  obtain ⟨x⟩ := ‹Nonempty U›
  have hη : genericPoint X ∈ U := (genericPoint_specializes x.val).mem_open U.isOpen x.property
  let j := U.fromSpecStalkOfMem (genericPoint X) hη
  have hj : j ≫ U.ι = X.fromSpecStalk (genericPoint X) := U.fromSpecStalkOfMem_ι _ _
  let φ := j ≫ h
  have hφ : φ ≫ P ↘ S = X.fromSpecStalk (genericPoint X) ≫ X ↘ S := by
    change (j ≫ h) ≫ p = X.fromSpecStalk (genericPoint X) ≫ f
    rw [Category.assoc, hw, ← Category.assoc, hj]
  let g := Scheme.homOfFunctionField hv φ hφ
  have hg : g ≫ p = f := (Scheme.Hom.isOver_iff S).mp
    (inferInstanceAs ((Scheme.homOfFunctionField hv φ hφ).IsOver S))
  have : IsDominant (j ≫ U.ι) := by rw [hj]; infer_instance
  have : IsDominant j := IsDominant.of_comp_of_isOpenImmersion j U.ι
  refine ⟨g, hg, ext_of_isDominant_of_isSeparated p (by rw [Category.assoc, hg, hw]) j ?_⟩
  rw [← Category.assoc, hj]
  exact Scheme.fromSpecStalk_homOfFunctionField hv φ hφ

end MarkedReduction
end

section

-- Adapted for this proof from AxiomMath/Stacks, revision 73a233be04f7, under Apache-2.0.
-- Source files: Limits/ProjectiveSpace, Limits/AffineIntoProjective, Morphisms/PseudoCoherentFrom.
-- https://github.com/AxiomMath/Stacks/tree/73a233be04f7/StacksFrontier/AlgebraicGeometry
-- License: https://github.com/AxiomMath/Stacks/blob/73a233be04f7/LICENSE
-- The chosen total-degree grading is local to the constructions below.

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

universe u

local instance polynomialGrading (σ : Type*) (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

def ProjectiveSpaceZ (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

def ProjectiveSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (ProjectiveSpaceZ.{u} n))

namespace ProjectiveSpace

section GradeZero

variable (σ : Type*) (R : Type u) [CommRing R]

instance : IsScalarTower R (MvPolynomial.homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  ⟨fun x y z ↦ by
    change ((x • y : MvPolynomial.homogeneousSubmodule σ R 0) : MvPolynomial σ R) * z = _
    rw [Submodule.coe_smul]
    exact smul_mul_assoc x _ z⟩

instance [Finite σ] :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

def gradeZeroEquiv : R ≃+* (MvPolynomial.homogeneousSubmodule σ R 0) :=
  RingEquiv.ofBijective (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)) <| by
    refine ⟨fun a b hab ↦ MvPolynomial.C_injective σ R ?_, ?_⟩
    · simpa [SetLike.GradeZero.coe_algebraMap] using congrArg Subtype.val hab
    · rintro ⟨y, hy⟩
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_range] at hy
      obtain ⟨r, hr⟩ := hy
      exact ⟨r, Subtype.ext (by simpa [SetLike.GradeZero.coe_algebraMap] using hr)⟩

end GradeZero

variable (n : ℕ) (S : Scheme.{u})

instance over : (ProjectiveSpace n S).CanonicallyOver S where
  hom := pullback.fst _ _

lemma over_hom : (ProjectiveSpace n S ↘ S) =
    pullback.fst (terminal.from S) (terminal.from (ProjectiveSpaceZ.{u} n)) :=
  rfl

def toProjectiveSpaceZ : ProjectiveSpace n S ⟶ ProjectiveSpaceZ.{u} n :=
  pullback.snd _ _

def specGradeZeroIsTerminal :
    IsTerminal (Spec (.of (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0))) :=
  specULiftZIsTerminal.ofIso
    (asIso (Spec.map (gradeZeroEquiv (Fin (n + 1)) (ULift.{u} ℤ)).toCommRingCatIso.hom)).symm

theorem isProper_terminal_from : IsProper (terminal.from (ProjectiveSpaceZ.{u} n)) := by
  change IsProper (terminal.from
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))
  rw [terminal.hom_ext (terminal.from _) (Proj.toSpecZero _ ≫
      ((specGradeZeroIsTerminal n).uniqueUpToIso terminalIsTerminal).hom),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

instance instIsProperOver : IsProper (ProjectiveSpace n S ↘ S) := by
  rw [over_hom]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback (terminal.from S) (terminal.from (ProjectiveSpaceZ.{u} n))).flip
    (isProper_terminal_from n)

instance [CompactSpace S] : CompactSpace (ProjectiveSpace n S) :=
  QuasiCompact.compactSpace_of_compactSpace (ProjectiveSpace n S ↘ S)

def baseChangeIso {S T : Scheme.{u}} (g : S ⟶ T) :
    pullback (ProjectiveSpace n T ↘ T) g ≅ ProjectiveSpace n S :=
  (pullbackSymmetry (pullback.fst (terminal.from T)
      (terminal.from (ProjectiveSpaceZ.{u} n))) g).trans
    ((pullbackRightPullbackFstIso
        (terminal.from T) (terminal.from (ProjectiveSpaceZ.{u} n)) g).trans
      (pullback.congrHom (terminal.comp_from g) rfl))

theorem baseChangeIso_hom_over {S T : Scheme.{u}} (g : S ⟶ T) :
    (baseChangeIso n g).hom ≫ (ProjectiveSpace n S ↘ S) =
      pullback.snd (ProjectiveSpace n T ↘ T) g := by
  change ((pullbackSymmetry (pullback.fst (terminal.from T)
      (terminal.from (ProjectiveSpaceZ.{u} n))) g).hom ≫
    (pullbackRightPullbackFstIso
      (terminal.from T) (terminal.from (ProjectiveSpaceZ.{u} n)) g).hom ≫
    (pullback.congrHom (terminal.comp_from g) rfl).hom) ≫
      pullback.fst (terminal.from S) (terminal.from (ProjectiveSpaceZ.{u} n)) =
    pullback.snd (pullback.fst (terminal.from T)
      (terminal.from (ProjectiveSpaceZ.{u} n))) g
  simp only [Category.assoc, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id,
    pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst]

end ProjectiveSpace

end AlgebraicGeometry

end

open CategoryTheory Limits HomogeneousLocalization MvPolynomial

noncomputable section

namespace AlgebraicGeometry

universe u

namespace ProjectiveSpace

local instance polynomialGrading (σ : Type*) (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable (n : ℕ) (R : Type u) [CommRing R]

def dehomogenize : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  eval₂Hom C (fun i => Fin.cases (motive := fun _ => MvPolynomial (Fin n) R) 1 X i)

theorem X_mem_homogeneousSubmodule (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X R _)

theorem X_mem_homogeneousSubmodule_smul (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R (1 • 1) := by
  simpa using X_mem_homogeneousSubmodule n R i

theorem C_mem_homogeneousSubmodule_smul (r : R) :
    (C r : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R (0 • 1) := by
  simp

theorem isUnit_dehomogenize_X_zero : IsUnit (dehomogenize n R (X (0 : Fin (n + 1)))) := by
  simp [dehomogenize]

def awayChartHom :
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) →+* MvPolynomial (Fin n) R :=
  (Localization.awayLift (dehomogenize n R) (X 0) (isUnit_dehomogenize_X_zero n R)).comp
    (algebraMap _ _)

def awayChartInv : MvPolynomial (Fin n) R →+*
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) :=
  eval₂Hom ((fromZeroRingHom _ _).comp (algebraMap R _))
    (fun i => Away.mk _ (X_mem_homogeneousSubmodule n R 0) 1 (X i.succ)
      (X_mem_homogeneousSubmodule_smul n R i.succ))

theorem awayChartHom_mk (j : ℕ) (a : MvPolynomial (Fin (n + 1)) R)
    (ha : a ∈ homogeneousSubmodule (Fin (n + 1)) R (j • 1)) :
    awayChartHom n R (Away.mk _ (X_mem_homogeneousSubmodule n R 0) j a ha) =
      dehomogenize n R a := by
  have h1 : dehomogenize n R (X 0) * 1 = 1 := by simp [dehomogenize]
  rw [awayChartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.awayLift_mk (dehomogenize n R) _ a 1 h1 j]
  simp

theorem awayChartInv_C (r : R) : awayChartInv n R (C r) =
    Away.mk _ (X_mem_homogeneousSubmodule n R 0) 0 (C r) (C_mem_homogeneousSubmodule_smul n R r) :=
  by
  apply HomogeneousLocalization.val_injective
  rw [awayChartInv, eval₂Hom_C, Away.val_mk]
  change (HomogeneousLocalization.mk _).val = _
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]

theorem awayChartHom_comp_awayChartInv :
    (awayChartHom n R).comp (awayChartInv n R) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [awayChartInv_C, awayChartHom_mk, dehomogenize]
  · simp [awayChartInv, awayChartHom_mk, dehomogenize]

theorem adjoin_range_X_homogeneousSubmodule_zero :
    Algebra.adjoin ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
      (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
  have key : ∀ p : MvPolynomial (Fin (n + 1)) R,
      p ∈ Algebra.adjoin ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
        (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
        exact Subalgebra.algebraMap_mem _
          (⟨C r, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C (Fin (n + 1)) r)⟩ :
            ↥(homogeneousSubmodule (Fin (n + 1)) R 0))
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact eq_top_iff.2 fun p _ => key p

theorem awayChartInv_prod_X (a : ℕ) (ai : Fin (n + 1) → ℕ) (hai : ∑ i, ai i • 1 = a • 1)
    (h : (∏ i, (X i : MvPolynomial (Fin (n + 1)) R) ^ ai i) ∈
      homogeneousSubmodule (Fin (n + 1)) R (a • 1)) :
    awayChartInv n R (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ ai j.succ) =
      Away.mk _ (X_mem_homogeneousSubmodule n R 0) a (∏ i, X i ^ ai i) h := by
  have hsum : ai 0 + ∑ j : Fin n, ai j.succ = a := by
    simpa [Fin.sum_univ_succ] using hai
  apply HomogeneousLocalization.val_injective
  rw [map_prod]
  simp only [map_pow, awayChartInv, eval₂Hom_X']
  rw [← HomogeneousLocalization.algebraMap_apply, map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_pow, Localization.mk_prod]
  rw [Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp only [SubmonoidClass.coe_pow, pow_one, Finset.prod_pow_eq_pow_sum, Fin.prod_univ_succ]
  rw [← hsum]
  ring

theorem awayChartInv_algebraMap_mem_range
    (b : ↥(homogeneousSubmodule (Fin (n + 1)) R 0)) :
    algebraMap _ (Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0)) b ∈
      Set.range (awayChartInv n R) := by
  refine ⟨C ((gradeZeroEquiv (Fin (n + 1)) R).symm b), ?_⟩
  rw [awayChartInv, eval₂Hom_C, HomogeneousLocalization.algebraMap_eq]
  change (fromZeroRingHom _ _) ((algebraMap R _) _) = (fromZeroRingHom _ _) b
  congr 1
  exact (gradeZeroEquiv (Fin (n + 1)) R).apply_symm_apply b

def awayChartInvRange : Subalgebra ↥(homogeneousSubmodule (Fin (n + 1)) R 0)
    (Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0)) :=
  { (awayChartInv n R).range.toSubsemiring with
    algebraMap_mem' := awayChartInv_algebraMap_mem_range n R }

theorem awayChartInv_surjective : Function.Surjective (awayChartInv n R) := by
  intro x
  have h := HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
    (X_mem_homogeneousSubmodule n R 0) (Fin (n + 1))
    (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (adjoin_range_X_homogeneousSubmodule_zero n R) (fun _ => 1)
    (X_mem_homogeneousSubmodule n R)
  have hx : x ∈ awayChartInvRange n R := by
    refine Algebra.adjoin_le ?_ (h.symm.le Algebra.mem_top)
    rintro y ⟨a, ai, hai, -, rfl⟩
    exact ⟨_, awayChartInv_prod_X n R a ai hai _⟩
  exact hx

def awayChartEquiv : MvPolynomial (Fin n) R ≃+*
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X 0) :=
  RingEquiv.ofBijective (awayChartInv n R)
    ⟨Function.LeftInverse.injective (g := awayChartHom n R) fun p => by
      rw [← RingHom.comp_apply, awayChartHom_comp_awayChartInv, RingHom.id_apply],
      awayChartInv_surjective n R⟩

def awayChartEquivZ (n : ℕ) : MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ) ≃+*
    Away (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X 0) :=
  ((MvPolynomial.renameEquiv (ULift.{u} ℤ) (Equiv.ulift (α := Fin n))).toRingEquiv).trans
    (awayChartEquiv n (ULift.{u} ℤ))

def affineChartZ (n : ℕ) : Spec (CommRingCat.of
    (MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ))) ⟶ ProjectiveSpaceZ.{u} n :=
  Spec.map (awayChartEquivZ.{u} n).symm.toCommRingCatIso.hom ≫
    Proj.awayι _ (X 0) (X_mem_homogeneousSubmodule n (ULift.{u} ℤ) 0) Nat.one_pos

instance isOpenImmersion_affineChartZ : IsOpenImmersion (affineChartZ.{u} n) := by
  have hf : IsOpenImmersion
      (Spec.map (RingEquiv.toCommRingCatIso (R := Away (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X 0)) (S := MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ)) (awayChartEquivZ.{u} n).symm).hom) := inferInstance
  have hg : IsOpenImmersion (Proj.awayι (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
      (X 0) (X_mem_homogeneousSubmodule n (ULift.{u} ℤ) 0) Nat.one_pos) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ hf hg

variable (S : Scheme.{u})

def affineChart : AffineSpace (ULift.{u} (Fin n)) S ⟶ ProjectiveSpace n S :=
  pullback.lift (AffineSpace (ULift.{u} (Fin n)) S ↘ S)
    (AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S ≫ affineChartZ.{u} n)
    (terminal.hom_ext _ _)

theorem affineChart_over : affineChart n S ≫ (ProjectiveSpace n S ↘ S) =
    AffineSpace (ULift.{u} (Fin n)) S ↘ S :=
  pullback.lift_fst _ _ _

theorem toSpecMvPoly_affineChartZ :
    AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S ≫ affineChartZ.{u} n =
      affineChart n S ≫ toProjectiveSpaceZ n S :=
  (pullback.lift_snd _ _ _).symm

theorem isPullback_affineChart :
    IsPullback (AffineSpace.toSpecMvPoly (ULift.{u} (Fin n)) S) (affineChart n S)
      (affineChartZ.{u} n) (toProjectiveSpaceZ n S) := by
  have t : IsPullback (toProjectiveSpaceZ n S) (ProjectiveSpace n S ↘ S)
      (terminal.from (ProjectiveSpaceZ.{u} n)) (terminal.from S) :=
    (IsPullback.of_hasPullback _ _).flip
  refine IsPullback.of_bot ?_ (toSpecMvPoly_affineChartZ n S) t
  rw [affineChart_over, terminal.comp_from]
  exact (IsPullback.of_hasPullback _ _).flip

instance isOpenImmersion_affineChart : IsOpenImmersion (affineChart n S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
    (isPullback_affineChart n S) inferInstance

end ProjectiveSpace
end AlgebraicGeometry
end

namespace AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry
universe u

theorem exists_isClosedImmersion_affineSpace {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      IsClosedImmersion i ∧ i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f := by
  have hft : RingHom.FiniteType (f.appTop).hom :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f ‹_›
  let _ : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appTop).hom.toAlgebra
  obtain ⟨s, hs⟩ : (⊤ : Subalgebra Γ(S, ⊤) Γ(X, ⊤)).FG := hft.out
  classical
  set v : ULift.{u} (Fin s.card) → Γ(X, ⊤) := fun i => (s.equivFin.symm i.down : Γ(X, ⊤))
    with hv
  have hrange : Set.range v = (s : Set Γ(X, ⊤)) := by
    ext x
    simp only [hv, Set.mem_range, Finset.mem_coe]
    refine ⟨?_, fun hx => ⟨⟨s.equivFin ⟨x, hx⟩⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i.down).property
  have hsurj : Function.Surjective (MvPolynomial.aeval v (R := Γ(S, ⊤))) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hrange, hs]
  have hover : AffineSpace.homOfVector f v ≫
      (AffineSpace.over (ULift.{u} (Fin s.card)) S).hom = f :=
    AffineSpace.homOfVector_over _ _
  refine ⟨s.card, AffineSpace.homOfVector f v, ?_, hover⟩
  have key : ((AffineSpace.homOfVector f v).appTop).hom.comp
      (MvPolynomial.eval₂Hom ((AffineSpace.over (ULift.{u} (Fin s.card)) S).hom.appTop).hom
        (AffineSpace.coord S)) = (MvPolynomial.aeval v (R := Γ(S, ⊤))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hover]
      rfl
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  refine IsClosedImmersion.of_surjective_of_isAffine _ (Function.Surjective.of_comp
    (g := MvPolynomial.eval₂Hom ((AffineSpace.over (ULift.{u} (Fin s.card)) S).hom.appTop).hom
      (AffineSpace.coord S)) ?_)
  rw [← RingHom.coe_comp, key]
  exact hsurj

end AlgebraicGeometry
end

section

open IsLocalRing

namespace MarkedReduction

/-- In an étale chart over a principal ideal domain, the maximal ideal of
the local ring is generated by a generator from the base. -/
theorem valuation_at_etale_chart {A B : Type} [CommRing A] [IsPrincipalIdealRing A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] (g : A →+* B) (hg : g.Etale)
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  letI : Algebra A B := g.toAlgebra
  haveI : Algebra.Etale A B := RingHom.etale_algebraMap.mp hg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.comap (algebraMap A B)
  haveI : q.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 5 2).mp
  rw [← h]
  exact Submodule.IsPrincipal.map_ringHom (algebraMap A (Localization.AtPrime q))
    (inferInstance : Submodule.IsPrincipal p)

/-- A standard smooth integral chart of relative dimension one over a field
has valuation rings as its local rings. -/
theorem valuation_at_smooth_curve_chart {K B : Type} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  haveI : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K B
  exact valuation_at_etale_chart g.toRingHom hg q

end MarkedReduction
end

section

open AlgebraicGeometry CategoryTheory

namespace MarkedReduction

/-- On a smooth integral curve over a field every local ring is a valuation
ring. At each point an étale coordinate supplies a generator of the maximal
ideal, including the zero maximal ideal at the generic point. -/
theorem curve_stalk_valuation {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, hVU, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    have : y = f x := Subsingleton.elim _ _
    exact this ▸ hVU hx
  subst U
  let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  letI : Field Γ(Spec (.of K), ⊤) := (eK.isField (Field.toIsField K)).toField
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  letI := (f.appLE ⊤ V hVU).hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(X, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mp hs
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have hval := valuation_at_smooth_curve_chart (K := Γ(Spec (.of K), ⊤)) q
  letI := ((X.presheaf.germ V x hx).hom).toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x,hx⟩
  let e := IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  apply ValuationRing.iff_dvd_total.mpr
  refine ⟨fun a b => ?_⟩
  exact ((ValuationRing.iff_dvd_total.mp hval).total (e a) (e b)).imp
    (map_dvd_iff e).mp (map_dvd_iff e).mp

end MarkedReduction
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

/-- A coordinate map on a nonempty affine open of a proper regular curve extends to projective
space, and retains the *original* closed affine-chart immersion. -/
theorem exists_extended_projective_chart {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of F)) [IsProper f] (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (ha : IsAffineOpen U) :
    ∃ (n : ℕ) (g : X ⟶ ProjectiveSpace n (Spec (.of F)))
      (A : (ProjectiveSpace n (Spec (.of F))).Opens) (k : U.toScheme ⟶ A.toScheme),
      IsClosedImmersion k ∧ U.ι ≫ g = k ≫ A.ι ∧ g ≫ (ProjectiveSpace n (Spec (.of F)) ↘ Spec (.of F)) = f := by
  let S := Spec (.of F)
  have : IsAffine U.toScheme := ha
  obtain ⟨n, j, hj, he⟩ := exists_isClosedImmersion_affineSpace (U.ι ≫ f)
  let Y := ProjectiveSpace n S
  let a := ProjectiveSpace.affineChart n S
  have hja : (j ≫ a) ≫ (Y ↘ S) = U.ι ≫ f := by
    rw [Category.assoc, ProjectiveSpace.affineChart_over]
    exact he
  obtain ⟨g, hover, hg⟩ := extend_chart_to_proper f (Y ↘ S) hv U (j ≫ a) hja
  refine ⟨n, g, a.opensRange, j ≫ a.isoOpensRange.hom, inferInstance, ?_, hover⟩
  rw [hg, Category.assoc, a.isoOpensRange_hom_ι]

/-- A finite cover by nonempty affine opens, expressed in terms of opens on the actual scheme. -/
theorem exists_finite_nonempty_affine_cover (X : Scheme.{0}) [CompactSpace X] :
    ∃ (I : Type) (_ : Fintype I) (U : I → X.Opens), (⨆ i, U i) = ⊤ ∧
      (∀ i, Nonempty (U i)) ∧ ∀ i, IsAffineOpen (U i) := by
  classical
  let W := fun x : X => (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hx (x : X) : x ∈ W x := X.affineCover.covers x
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, (W x : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) hcov
  refine ⟨t, inferInstance, fun i => W i, top_unique ?_, fun i => ⟨⟨i.val, hx i.val⟩⟩,
    fun i => isAffineOpen_opensRange _⟩
  intro x _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyt⟩, hxy⟩

theorem exists_extended_projective_charts {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of F)) [IsProper f] (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ (I : Type) (_ : Fintype I) (U : I → X.Opens) (n : I → ℕ)
      (g : ∀ i, X ⟶ ProjectiveSpace (n i) (Spec (.of F)))
      (A : ∀ i, (ProjectiveSpace (n i) (Spec (.of F))).Opens)
      (k : ∀ i, (U i).toScheme ⟶ (A i).toScheme),
      (⨆ i, U i) = ⊤ ∧ (∀ i, Nonempty (U i)) ∧ (∀ i, IsClosedImmersion (k i)) ∧
      (∀ i, (U i).ι ≫ g i = k i ≫ (A i).ι) ∧
      ∀ i, g i ≫ (ProjectiveSpace (n i) (Spec (.of F)) ↘ Spec (.of F)) = f := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨I, hI, U, hU, hn, ha⟩ := exists_finite_nonempty_affine_cover X
  choose n g A k hk hcomm hover using fun i => exists_extended_projective_chart f hv (U i) (ha i)
  exact ⟨I, hI, U, n, g, A, k, hU, hn, hk, hcomm, hover⟩

end MarkedReduction
end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedCurveSpreading

/-- Finitely many maps into schemes proper over the same base factor through one common
proper scheme over that base, with a projection recovering each map. -/
theorem common_proper_ambient {I : Type} [Finite I] {X S : Scheme.{0}} (x : X ⟶ S)
    (P : I → Scheme.{0}) (p : ∀ i, P i ⟶ S) (hp : ∀ i, IsProper (p i))
    (g : ∀ i, X ⟶ P i) (hg : ∀ i, g i ≫ p i = x) :
    ∃ (M : Scheme.{0}) (t : M ⟶ S) (j : X ⟶ M), IsProper t ∧ j ≫ t = x ∧
      ∀ i, ∃ r : M ⟶ P i, r ≫ p i = t ∧ j ≫ r = g i := by
  classical
  let := Fintype.ofFinite I
  suffices h : ∀ A : Finset I, ∃ (M : Scheme.{0}) (t : M ⟶ S) (j : X ⟶ M),
      IsProper t ∧ j ≫ t = x ∧ ∀ i ∈ A, ∃ r : M ⟶ P i, r ≫ p i = t ∧ j ≫ r = g i by
    obtain ⟨M, t, j, ht, hj, hA⟩ := h Finset.univ
    exact ⟨M, t, j, ht, hj, fun i => hA i (Finset.mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨S, 𝟙 S, x, inferInstance, Category.comp_id _, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨M, t, j, ht, hj, hA⟩ := ih
    let q := pullback.fst t (p a)
    let r := pullback.snd t (p a)
    let j' := pullback.lift j (g a) (hj.trans (hg a).symm)
    have : IsProper (p a) := hp a
    have hq : IsProper q := inferInstanceAs (IsProper (pullback.fst t (p a)))
    refine ⟨pullback t (p a), q ≫ t, j', inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, show j' ≫ q = j from pullback.lift_fst .., hj]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨r, pullback.condition.symm, pullback.lift_snd ..⟩
      · obtain ⟨s, hs, hjs⟩ := hA i hi
        refine ⟨q ≫ s, by rw [Category.assoc, hs], ?_⟩
        rw [← Category.assoc, show j' ≫ q = j from pullback.lift_fst .., hjs]

/-- Assemble finitely many compatible maps from a generic fibre using one proper ambient
scheme over the original base. Each generic coordinate map is recovered by a projection. -/
theorem common_proper_ambient_on_fiber {I : Type} [Finite I] {X B S : Scheme.{0}}
    (f : X ⟶ B) (b : B ⟶ S) (P Q : I → Scheme.{0})
    (p : ∀ i, P i ⟶ S) (hp : ∀ i, IsProper (p i))
    (q : ∀ i, Q i ⟶ B) (v : ∀ i, Q i ⟶ P i) (sq : ∀ i, IsPullback (v i) (q i) (p i) b)
    (g : ∀ i, X ⟶ Q i) (hg : ∀ i, g i ≫ q i = f) :
    ∃ (M : Scheme.{0}) (t : M ⟶ S) (j : X ⟶ pullback t b), IsProper t ∧
      j ≫ pullback.snd t b = f ∧ ∀ i, ∃ r : pullback t b ⟶ Q i,
        r ≫ q i = pullback.snd t b ∧ j ≫ r = g i := by
  obtain ⟨M, t, j, ht, hj, hP⟩ := common_proper_ambient (f ≫ b) P p hp (fun i => g i ≫ v i)
    (fun i => by rw [Category.assoc, (sq i).w, ← Category.assoc, hg])
  let j' := pullback.lift j f hj
  refine ⟨M, t, j', ht, pullback.lift_snd .., ?_⟩
  intro i
  obtain ⟨r, hr, hjr⟩ := hP i
  let l := pullback.fst t b
  let l' := pullback.snd t b
  have h : (l ≫ r) ≫ p i = l' ≫ b := by rw [Category.assoc, hr]; exact pullback.condition
  let r' := (sq i).lift (l ≫ r) l' h
  have hr' : r' ≫ q i = l' := (sq i).lift_snd _ _ _
  refine ⟨r', hr', (sq i).hom_ext ?_ ?_⟩
  · rw [Category.assoc, show r' ≫ v i = l ≫ r from (sq i).lift_fst .., ← Category.assoc,
        show j' ≫ l = j from pullback.lift_fst .., hjr]
  · rw [Category.assoc, hr', show j' ≫ l' = f from pullback.lift_snd .., hg]

end MarkedCurveSpreading

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

universe u

/-- If an extended coordinate morphism embeds a dense open as a closed subscheme of a target
chart, that open equals the whole inverse image of the chart. -/
theorem chart_eq_preimage {X Y : Scheme.{u}} [PreirreducibleSpace X] (f : X ⟶ Y)
    [IsSeparated f] (U : X.Opens) [Nonempty U] (A : Y.Opens) (k : U.toScheme ⟶ A.toScheme)
    [IsClosedImmersion k] (h : U.ι ≫ f = k ≫ A.ι) : U = f ⁻¹ᵁ A := by
  let V := f ⁻¹ᵁ A
  have hle : U ≤ V := by
    intro x hx
    have he := congrArg (fun z : U.toScheme ⟶ Y => z ⟨x, hx⟩) h
    change f x = (k ⟨x, hx⟩).val at he
    change f x ∈ A
    rw [he]
    exact (k ⟨x, hx⟩).property
  let j := X.homOfLE hle
  let t := f.resLE A V le_rfl
  have hkt : j ≫ t = k := by
    rw [← cancel_mono A.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.homOfLE_ι]
    exact h
  have : IsProper (j ≫ t) := hkt ▸ (inferInstance : IsProper k)
  have : IsProper j := IsProper.of_comp j t
  have : PreirreducibleSpace V := V.ι.isOpenEmbedding.preirreducibleSpace
  have hd : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  have hr : Set.range j = Set.univ := j.isClosedMap.isClosed_range.closure_eq ▸ hd.closure_range
  apply le_antisymm hle
  intro x hx
  obtain ⟨w, hw⟩ := Set.range_eq_univ.mp hr ⟨x, hx⟩
  have hval : w.val = x :=
    (X.homOfLE_apply hle w).symm.trans (congrArg (fun z : V => z.val) hw)
  exact hval ▸ w.property

/-- A proper map into a joint target is a closed immersion if its coordinate maps extend
closed affine-chart embeddings on a nonempty-open cover. The target can in particular be
a product of proper projective spaces, and the coordinate maps its projections. -/
theorem closedImmersion_of_extended_chart_maps {X Y : Scheme.{u}} [PreirreducibleSpace X]
    (h : X ⟶ Y) [IsProper h] {ι : Type u} (P : ι → Scheme.{u}) (π : ∀ i, Y ⟶ P i)
    [∀ i, IsSeparated (h ≫ π i)] (U : ι → X.Opens) [∀ i, Nonempty (U i)]
    (covers : ⨆ i, U i = ⊤) (A : ∀ i, (P i).Opens)
    (k : ∀ i, (U i).toScheme ⟶ (A i).toScheme) [∀ i, IsClosedImmersion (k i)]
    (fac : ∀ i, (U i).ι ≫ h ≫ π i = k i ≫ (A i).ι) : IsClosedImmersion h := by
  have hU (i : ι) : U i = (h ≫ π i) ⁻¹ᵁ A i :=
    chart_eq_preimage (h ≫ π i) (U i) (A i) (k i) (fac i)
  have hpre (i : ι) : IsImmersion ((U i).ι ≫ h) := by
    have : IsImmersion (((U i).ι ≫ h) ≫ π i) := by
      rw [Category.assoc, fac i]
      infer_instance
    exact IsImmersion.of_comp _ (π i)
  have hs : SurjectiveOnStalks h := by
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SurjectiveOnStalks) U covers]
    intro i
    infer_instance
  have hinj : Function.Injective h := by
    intro x y hxy
    obtain ⟨i, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, U i from covers ▸ trivial)
    have hy : y ∈ U i := by
      rw [hU i] at hx ⊢
      change π i (h x) ∈ A i at hx
      change π i (h y) ∈ A i
      exact hxy ▸ hx
    have he : ((U i).ι ≫ h) ⟨x, hx⟩ = ((U i).ι ≫ h) ⟨y, hy⟩ := hxy
    exact congrArg Subtype.val (((U i).ι ≫ h).isEmbedding.injective he)
  exact ⟨.of_continuous_injective_isClosedMap h.continuous hinj h.isClosedMap⟩

end MarkedReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MarkedReduction

/-- A finite affine-chart embedding on each member of a cover gives one proper model
of the entire curve, provided the individual projective coordinate maps extend. -/
theorem proper_model_of_extended_projective_charts {B S X : Scheme.{0}}
    (b : B ⟶ S) [Flat b] [Mono b] [QuasiCompact b]
    (f : X ⟶ B) [IsProper f] [PreirreducibleSpace X] {I : Type} [Finite I]
    (n : I → ℕ) (g : ∀ i, X ⟶ ProjectiveSpace (n i) B)
    (hg : ∀ i, g i ≫ (ProjectiveSpace (n i) B ↘ B) = f)
    (U : I → X.Opens) [∀ i, Nonempty (U i)] (cover : ⨆ i, U i = ⊤)
    (A : ∀ i, (ProjectiveSpace (n i) B).Opens)
    (k : ∀ i, (U i).toScheme ⟶ (A i).toScheme) [∀ i, IsClosedImmersion (k i)]
    (fac : ∀ i, (U i).ι ≫ g i = k i ≫ (A i).ι) :
    ∃ (M : Scheme.{0}) (t : M ⟶ S) (i : X ⟶ M), IsProper t ∧ IsPullback i f t b := by
  classical
  let P (i : I) := ProjectiveSpace (n i) S
  let Q (i : I) := ProjectiveSpace (n i) B
  let p (i : I) : P i ⟶ S := ProjectiveSpace (n i) S ↘ S
  let q (i : I) : Q i ⟶ B := ProjectiveSpace (n i) B ↘ B
  let e (i : I) : pullback (p i) b ≅ Q i := ProjectiveSpace.baseChangeIso (n i) b
  let v (i : I) : Q i ⟶ P i := (e i).inv ≫ pullback.fst (p i) b
  have hw (i : I) : (e i).inv ≫ pullback.snd (p i) b = q i := by
    rw [← ProjectiveSpace.baseChangeIso_hom_over (n i) b]
    exact Iso.inv_hom_id_assoc (e i) _
  have sq (i : I) : IsPullback (v i) (q i) (p i) b := by
    apply IsPullback.of_iso_pullback _ (e i).symm rfl (hw i)
    exact ⟨by dsimp [v]; rw [Category.assoc, pullback.condition, ← Category.assoc, hw]⟩
  obtain ⟨M, t, j, ht, hj, hcoord⟩ := MarkedCurveSpreading.common_proper_ambient_on_fiber
    f b P Q p (fun i => inferInstanceAs (IsProper (ProjectiveSpace (n i) S ↘ S))) q v sq g hg
  choose r hr hgr using hcoord
  have : IsProper (j ≫ pullback.snd t b) := hj ▸ inferInstanceAs (IsProper f)
  have : IsProper j := IsProper.of_comp j (pullback.snd t b)
  have (i : I) : IsSeparated (j ≫ r i) := by
    have : IsSeparated ((j ≫ r i) ≫ q i) := by
      rw [hgr, show g i ≫ q i = f from hg i]
      infer_instance
    exact IsSeparated.of_comp _ (q i)
  have : IsClosedImmersion j := closedImmersion_of_extended_chart_maps j Q r U cover A k
    (fun i => by rw [hgr]; exact fac i)
  let a := pullback.fst t b
  have ha : Flat a := inferInstanceAs (Flat (pullback.fst t b))
  have ha' : Mono a := inferInstanceAs (Mono (pullback.fst t b))
  have ha'' : QuasiCompact a := inferInstanceAs (QuasiCompact (pullback.fst t b))
  let co := (closure_pullback j a).paste_vert (IsPullback.of_hasPullback t b)
  refine ⟨(j ≫ a).image, (j ≫ a).imageι ≫ t, (j ≫ a).toImage, inferInstance, ?_⟩
  exact hj ▸ co

end MarkedReduction
end

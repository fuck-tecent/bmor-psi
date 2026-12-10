import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.GoodReduction
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

namespace ParshinSpreading

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {C : Scheme.{0}}

private theorem unmarkedProperModel (t : C ⟶ Spec (.of F)) [SmoothOfRelativeDimension 1 t]
    [IsProper t] [GeometricallyIntegral t] :
    ∃ (M : Scheme.{0}) (f : M ⟶ Spec (.of (NumberField.RingOfIntegers F))) (i : C ⟶ M),
      IsProper f ∧ IsPullback i t f (Spec.map (CommRingCat.ofHom
        (algebraMap (NumberField.RingOfIntegers F) F))) := by
  classical
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let R := NumberField.RingOfIntegers F
  let b := Spec.map (CommRingCat.ofHom (algebraMap R F))
  have : Flat b := by
    change Flat (Spec.map (CommRingCat.ofHom _))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors R))
  have : IsPreimmersion b := IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have : QuasiCompact b := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R F))))
  obtain ⟨I, fi, U, n, g, A, k, hcov, hn, hk, hfac, hg⟩ :=
    MarkedReduction.exists_extended_projective_charts t (MarkedReduction.curve_stalk_valuation t)
  exact MarkedReduction.proper_model_of_extended_projective_charts b t n g hg U hcov A k hfac

/-- One nonzero element of the ring of integers cuts out all the excluded places. -/
private theorem smoothModelAway (t : C ⟶ Spec (.of F)) [SmoothOfRelativeDimension 1 t]
    [IsProper t] [GeometricallyIntegral t] :
    ∃ (a : NumberField.RingOfIntegers F) (ha : a ≠ 0) (M : Scheme.{0})
      (f : M ⟶ Spec (.of (Localization.Away a))) (i : C ⟶ M),
      Smooth f ∧ IsProper f ∧
        IsPullback i t f (Spec.map (CommRingCat.ofHom (MarkedReduction.awayToField a ha))) := by
  let R := NumberField.RingOfIntegers F
  obtain ⟨M, f, i, hf, sq⟩ := unmarkedProperModel t
  let : IsProper f := hf
  let : Smooth t := SmoothOfRelativeDimension.smooth 1 t
  let : Smooth (f.fiberToSpecResidueField (⊥ : PrimeSpectrum R)) :=
    MarkedReduction.property_generic_residue_fiber _ f t i inferInstance sq
  obtain ⟨a, ha, hsm⟩ := MarkedReduction.exists_smooth_principal_open f
    (fun x hx => MarkedReduction.generic_fiber_subset_smoothLocus f hx)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
  let u := Spec.map (CommRingCat.ofHom (MarkedReduction.awayToField a ha))
  have hub : u ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
    rw [show u ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)) ≫
      CommRingCat.ofHom (MarkedReduction.awayToField a ha)) from (Spec.map_comp ..).symm]
    apply congrArg (fun φ : R →+* F => Spec.map (CommRingCat.ofHom φ))
    exact RingHom.ext fun r => IsLocalization.Away.lift_eq a
      (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha)) r
  have src : IsPullback i t f (u ≫ b) := hub ▸ sq
  let cut : IsPullback (pullback.fst f b) (pullback.snd f b) f b := .of_hasPullback f b
  refine ⟨a, ha, _, pullback.snd f b, cut.lift i (t ≫ u) (by rw [src.w, Category.assoc]),
    hsm, inferInstance, src.of_right' cut⟩

theorem smoothModelsAtGoodPlaces (t : C ⟶ Spec (.of F)) [SmoothOfRelativeDimension 1 t]
    [IsProper t] [GeometricallyIntegral t] :
    {l : HeightOneSpectrum (NumberField.RingOfIntegers F) |
      ¬ ∃ (M : Scheme.{0}) (f : M ⟶ Spec (.of (l.valuation F).valuationSubring)) (i : C ⟶ M),
        Smooth f ∧ IsProper f ∧ IsPullback i t f
          (Spec.map (CommRingCat.ofHom (l.valuation F).valuationSubring.subtype))}.Finite := by
  obtain ⟨a, ha, M, f, i, hsm, hp, sq⟩ := smoothModelAway t
  let : Smooth f := hsm
  let : IsProper f := hp
  refine (MarkedReduction.finite_places_containing a ha).subset ?_
  intro l hbad
  by_contra hl
  let u := Spec.map (CommRingCat.ofHom (l.valuation F).valuationSubring.subtype)
  let b := Spec.map (CommRingCat.ofHom (MarkedReduction.awayToValuationRing a l hl))
  have hub : u ≫ b = Spec.map (CommRingCat.ofHom (MarkedReduction.awayToField a ha)) := by
    rw [show u ≫ b = Spec.map (CommRingCat.ofHom (MarkedReduction.awayToValuationRing a l hl) ≫
      CommRingCat.ofHom (l.valuation F).valuationSubring.subtype) from (Spec.map_comp ..).symm]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
      (MarkedReduction.awayToValuationRing_comp a ha l hl)
  have src : IsPullback i t f (u ≫ b) := hub ▸ sq
  let cut : IsPullback (pullback.fst f b) (pullback.snd f b) f b := .of_hasPullback f b
  exact hbad ⟨_, pullback.snd f b, cut.lift i (t ≫ u) (by rw [src.w, Category.assoc]),
    inferInstance, inferInstance, src.of_right' cut⟩

private theorem standardDimension_unique {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {m n : ℕ} (f : R →+* S) (hm : f.IsStandardSmoothOfRelativeDimension m)
    (hn : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f) : m = n := by
  classical
  obtain ⟨s, htop, hs⟩ := hn
  let q : PrimeSpectrum S := Classical.arbitrary _
  obtain ⟨t, ht, htq⟩ : ∃ t ∈ s, t ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_le_iff.mp (htop ▸ Ideal.span_le.mpr h))
  let T := Localization.Away t
  have hT : Nontrivial T := by
    rcases subsingleton_or_nontrivial T with h | h
    · have h0 := (IsLocalization.subsingleton_iff (M := Submonoid.powers t) (S := T)).mp h
      obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp h0
      exact (htq (q.isPrime.mem_of_pow_mem j (hj ▸ q.asIdeal.zero_mem))).elim
    · exact h
  let g := (algebraMap S T).comp f
  have hms : g.IsStandardSmoothOfRelativeDimension m :=
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).right
      T t f hm
  let := g.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension m R T := hms
  have : Algebra.IsStandardSmoothOfRelativeDimension n R T := hs t ht
  exact_mod_cast (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := T) m).symm.trans
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := T) n)

private theorem relativeDimension_unique {X Y : Scheme.{0}} [Nonempty X] (f : X ⟶ Y) {m n : ℕ}
    [SmoothOfRelativeDimension m f] [SmoothOfRelativeDimension n f] : m = n := by
  let x : X := Classical.arbitrary _
  obtain ⟨U, hU, V, hV, hx, e, hm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := m) (f := f) x
  let : Nonempty V := ⟨x, hx⟩
  exact standardDimension_unique _ hm (HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f
    inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e)

private theorem relativeDimension_on_chart {X Y : Scheme.{0}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) {m : ℕ} (hm : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m) :
    SmoothOfRelativeDimension m (V.ι ≫ f) := by
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  have H : SmoothOfRelativeDimension m (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension m)]
    have hr := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)
    apply RingHom.locally_of hr
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.hom_comp, CommRingCat.hom_comp]
    exact hr.2 _ U.topIso.commRingCatIsoToRingEquiv
      (hr.1 _ V.topIso.symm.commRingCatIsoToRingEquiv hm)
  rw [← f.resLE_comp_ι e]
  exact inferInstanceAs (SmoothOfRelativeDimension (m + 0) (f.resLE U V e ≫ U.ι))

/-- A dense base-changed fibre detects the relative dimension on every smooth chart. -/
private theorem relativeDimension_of_dense_pullback {C M G S : Scheme.{0}}
    (i : C ⟶ M) (t : C ⟶ G) (f : M ⟶ S) (b : G ⟶ S)
    (sq : IsPullback i t f b) (hdense : DenseRange i) {n : ℕ}
    [Smooth f] [SmoothOfRelativeDimension n t] : SmoothOfRelativeDimension n f := by
  classical
  constructor
  intro x
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let := (f.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hstd.toAlgebra.out
  let m := P.dimension
  have hm : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hchart := relativeDimension_on_chart f hU hV e hm
  let z := pullback.snd V.ι i
  let y := pullback.fst V.ι i
  have sqV : IsPullback y z V.ι i := .of_hasPullback _ _
  have whole : IsPullback y (z ≫ t) (V.ι ≫ f) b := sqV.paste_vert sq
  have : SmoothOfRelativeDimension m (z ≫ t) := MorphismProperty.of_isPullback whole hchart
  have : IsOpenImmersion z := inferInstanceAs (IsOpenImmersion (pullback.snd V.ι i))
  have : SmoothOfRelativeDimension n (z ≫ t) :=
    HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n) z t inferInstance
  obtain ⟨c, hc⟩ := hdense.exists_mem_open V.isOpen ⟨x, hx⟩
  have : Nonempty ↑(pullback V.ι i) := by
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.ι) (g := i)
      (⟨i c, hc⟩ : V) c rfl
    exact ⟨w⟩
  have hmn : m = n := relativeDimension_unique (z ≫ t)
  exact ⟨U, hU, V, hV, hx, e, hmn ▸ hm⟩

omit [NumberField F] in
private theorem generic_dense_of_injective {R : Type} [CommRing R] [IsDomain R]
    (φ : R →+* F) (hφ : Function.Injective φ) {M : Scheme.{0}}
    (i : C ⟶ M) (t : C ⟶ Spec (.of F)) (f : M ⟶ Spec (.of R)) [Flat f]
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom φ))) : DenseRange i := by
  let b := Spec.map (CommRingCat.ofHom φ)
  have : IsDominant b := by
    constructor
    change DenseRange (PrimeSpectrum.comap φ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hφ]
    exact bot_le
  have : IsSchemeTheoreticallyDominant b := IsSchemeTheoreticallyDominant.of_isDominant b
  have : QuasiCompact b := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom φ)))
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isPullback sq.flip
  have : QuasiCompact i := MorphismProperty.of_isPullback sq.flip (inferInstance : QuasiCompact b)
  exact i.denseRange

/-- Outside a finite set of places the original curve is the generic fibre of a smooth proper
relative curve over the valuation ring. -/
theorem finite_bad_smooth_models (t : C ⟶ Spec (.of F)) [SmoothOfRelativeDimension 1 t]
    [IsProper t] [GeometricallyIntegral t] :
    {l : HeightOneSpectrum (NumberField.RingOfIntegers F) |
      ¬ ∃ (M : Scheme.{0}) (f : M ⟶ Spec (.of (l.valuation F).valuationSubring)) (i : C ⟶ M),
        SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ IsPullback i t f
          (Spec.map (CommRingCat.ofHom (l.valuation F).valuationSubring.subtype))}.Finite := by
  refine (smoothModelsAtGoodPlaces t).subset ?_
  intro l hbad hs
  obtain ⟨M, f, i, hsm, hp, sq⟩ := hs
  let : Smooth f := hsm
  have hdense := generic_dense_of_injective (l.valuation F).valuationSubring.subtype
    Subtype.val_injective i t f sq
  exact hbad ⟨M, f, i, relativeDimension_of_dense_pullback i t f _ sq hdense, hp, sq⟩

end ParshinSpreading

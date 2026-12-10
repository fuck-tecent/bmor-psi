import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Spec
import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.SmoothChart

/-!
# Reverse direction, part 2: charts at points with formally smooth stalk map

Near such a point `f` is smooth, hence standard smooth of some relative dimension `r` on a
small affine chart. Smooth maps are open, so the chart meets the generic fibre, which is the
smooth curve `C`; comparing ranks of differentials on a common localization gives `r = 1`.
The Jacobian chart then comes from `ParshinSmoothChart.algebra_chart`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre

namespace SmoothChartAux

/-- The relative dimension of a locally standard smooth ring map to a nonzero ring is unique. -/
theorem relDim_unique {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {n m : ℕ} (hn : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) φ)
    (hm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m) φ) : n = m := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  have pick : ∀ s : Set S, Ideal.span s = ⊤ → ∃ t ∈ s, t ∉ M := by
    intro s hs
    by_contra h
    push Not at h
    exact hM.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  obtain ⟨s1, hs1, h1⟩ := hn
  obtain ⟨s2, hs2, h2⟩ := hm
  obtain ⟨t1, ht1, ht1M⟩ := pick s1 hs1
  obtain ⟨t2, ht2, ht2M⟩ := pick s2 hs2
  let S1 := Localization.Away t1
  let S2 := Localization.Away t2
  let T := Localization.Away (algebraMap S S1 t2)
  let T' := Localization.Away (algebraMap S S2 t1)
  have hT : RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap S1 T).comp ((algebraMap S S1).comp φ)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).2
      T (algebraMap S S1 t2) _ (h1 t1 ht1)
  have hT' : RingHom.IsStandardSmoothOfRelativeDimension m
      ((algebraMap S2 T').comp ((algebraMap S S2).comp φ)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).2
      T' (algebraMap S S2 t1) _ (h2 t2 ht2)
  have iT : IsLocalization.Away (t1 * t2) T := inferInstance
  have iT' : IsLocalization.Away (t1 * t2) T' := inferInstance
  let e : T' ≃ₐ[S] T := IsLocalization.algEquiv (Submonoid.powers (t1 * t2)) T' T
  have hcomp : (e.toRingEquiv.toRingHom).comp ((algebraMap S2 T').comp ((algebraMap S S2).comp φ))
      = (algebraMap S1 T).comp ((algebraMap S S1).comp φ) := by
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  have hT'' : RingHom.IsStandardSmoothOfRelativeDimension m
      ((algebraMap S1 T).comp ((algebraMap S S1).comp φ)) :=
    hcomp ▸ RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ e.toRingEquiv hT'
  have hnt : Nontrivial T := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    have h0 : algebraMap S T 1 = 0 := Subsingleton.elim _ _
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (t1 * t2)) T 1).mp h0
    simp only [mul_one] at hk
    have : (t1 * t2) ^ k ∈ M := hk ▸ M.zero_mem
    rcases hM.isPrime.mem_or_mem (hM.isPrime.mem_of_pow_mem k this) with h | h
    · exact ht1M h
    · exact ht2M h
  let : Algebra R T := ((algebraMap S1 T).comp ((algebraMap S S1).comp φ)).toAlgebra
  have a1 : Algebra.IsStandardSmoothOfRelativeDimension n R T := hT
  have a2 : Algebra.IsStandardSmoothOfRelativeDimension m R T := hT''
  have r1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R)
    (S := T) n
  have r2 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R)
    (S := T) m
  exact_mod_cast r1.symm.trans r2

/-- The relative dimension of a smooth morphism from a nonempty scheme is unique. -/
theorem scheme_relDim_unique {X Y : Scheme.{0}} (g : X ⟶ Y) {n m : ℕ}
    (hn : SmoothOfRelativeDimension n g) (hm : SmoothOfRelativeDimension m g) (x : X) :
    n = m := by
  obtain ⟨U, hU, V, hV, hx, e, -⟩ :=
    hn.exists_isStandardSmoothOfRelativeDimension x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact relDim_unique _
    (HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension n) g hn ⟨U, hU⟩ ⟨V, hV⟩ e)
    (HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension m) g hm ⟨U, hU⟩ ⟨V, hV⟩ e)

/-- A smooth open piece of a model with a cartesian smooth curve as generic fibre has
relative dimension one. -/
theorem relDim_eq_one {E A : Type} [Field E] [CommRing A] [Algebra A E]
    (hinj : Function.Injective (algebraMap A E))
    {C X : Scheme.{0}} (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t]
    (f : X ⟶ Spec (.of A)) (i : C ⟶ X) (hc : Cart t f i)
    {W : Scheme.{0}} (j : W ⟶ X) [IsOpenImmersion j] {r : ℕ}
    (hr : SmoothOfRelativeDimension r (j ≫ f)) (w : W) : r = 1 := by
  have : Smooth (j ≫ f) := hr.smooth
  let ιm : Spec (.of E) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A E))
  let pt : Spec (.of E) := ⟨⊥, Ideal.isPrime_bot⟩
  have hopen : IsOpen (Set.range (j ≫ f)) := by
    have := (j ≫ f).isOpenMap Set.univ isOpen_univ
    rwa [Set.image_univ] at this
  have hsp : ιm pt ⤳ (j ≫ f) w := by
    refine (PrimeSpectrum.le_iff_specializes (R := A) (ιm pt) ((j ≫ f) w)).mp ?_
    change Ideal.comap (algebraMap A E) ⊥ ≤ _
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨w', hw'⟩ := hsp.mem_open hopen ⟨w, rfl⟩
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := ιm) (j w') pt
    (by rw [← hw']; rfl)
  let c := hc.isoPullback.inv z
  have hic : i c = j w' := by
    rw [← hz1]
    change (hc.isoPullback.inv ≫ i) z = _
    rw [IsPullback.isoPullback_inv_fst]
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i) w' c hic.symm
  have sq : IsPullback (pullback.fst j i) (pullback.snd j i ≫ t) (j ≫ f) ιm :=
    (IsPullback.of_hasPullback j i).paste_vert hc
  have h1 : SmoothOfRelativeDimension r (pullback.snd j i ≫ t) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension r) sq hr
  have h2 : SmoothOfRelativeDimension (0 + 1) (pullback.snd j i ≫ t) := inferInstance
  exact scheme_relDim_unique _ h1 h2 p

end SmoothChartAux

theorem smoothChart : SmoothChartStmt := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i hc _ _ _ y hy
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U, hU, V, hV, hVU, hyV, hs⟩ := exists_smooth_of_formallySmooth_stalk f y hy
  let g := f.resLE U V hVU
  have : Smooth g := by
    have : IsAffine U := hU
    have : IsAffine V := hV
    rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
    exact (RingHom.Smooth.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f U V hVU)).mpr hs
  obtain ⟨U', hU', V', hV', hyV', e', hs'⟩ := Smooth.exists_isStandardSmooth g ⟨y, hyV⟩
  obtain ⟨r, hr⟩ : ∃ r, (g.appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension r := by
    let := (g.appLE U' V' e').hom.toAlgebra
    have : Algebra.IsStandardSmooth _ _ := hs'
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := this.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  let g' := g.resLE U' V' e'
  have hg' : SmoothOfRelativeDimension r g' := by
    have : IsAffine U' := hU'
    have : IsAffine V' := hV'
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension r)]
    have : (RingHom.toMorphismProperty
        (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r))).RespectsIso :=
      RingHom.toMorphismProperty_respectsIso_iff.mp
        (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
        (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r)))
        (arrowResLEAppIso g U' V' e')).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hr)
  have hr1 : r = 1 := by
    have h3 : SmoothOfRelativeDimension (r + 0 + 0) (g' ≫ U'.ι ≫ U.ι) := inferInstance
    have heq : g' ≫ U'.ι ≫ U.ι = (V'.ι ≫ V.ι) ≫ f := by
      simp only [g', g, Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    rw [heq] at h3
    exact SmoothChartAux.relDim_eq_one (IsFractionRing.injective A E) t f i hc (V'.ι ≫ V.ι) h3
      ⟨⟨y, hyV⟩, hyV'⟩
  subst hr1
  let := (g.appLE U' V' e').hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 _ _ := hr
  obtain ⟨d, n, P, hd, -, hur⟩ := ParshinSmoothChart.algebra_chart this
  have hle := (Scheme.Hom.le_resLE_preimage_iff f hVU U' V').mp e'
  refine ⟨V.ι ''ᵁ V', d, ⟨⟨y, hyV⟩, hyV', rfl⟩, U.ι ''ᵁ U', hle,
    hV'.image_of_isOpenImmersion V.ι, hU'.image_of_isOpenImmersion U.ι, ?_⟩
  have hap : g.appLE U' V' e' = f.appLE (U.ι ''ᵁ U') (V.ι ''ᵁ V') hle :=
    Scheme.Hom.resLE_appLE f hVU U' V' e'
  rw [← hap]
  exact ⟨d, fun _ => rfl, ⟨n, P, hd⟩, hur⟩

end ParshinFibre

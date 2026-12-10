import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.GlueSmooth
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Glue
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.SmoothChart

/-!
# N1: from the scheme hypotheses to ring data around a non-smooth point

`ParshinFibre.NodeGeomToAlg.geomToAlg : ParshinFibre.NodeSpec.GeomToAlgStmt`.

* `smooth_iff`        : smoothness of the stalk map at `x ∈ U` is formal smoothness of `Γ(U)_Q`.
* `setting_sections`  : `Γ(U)` is flat and finitely presented over `A`.
* `smoothDim`         : at a smooth point, `Ω` has rank one (relative dimension one, via
                        `SmoothChartAux.relDim_eq_one`).
* `geomNode_of_node`  : a split node in a geometric fibre gives `GeomNodeAt`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre.NodeGeomToAlg

open ParshinFibre.NodeSpec

theorem smooth_iff {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI := sectionsAlgebra f U
    (f.stalkMap x).hom.FormallySmooth ↔
      Algebra.FormallySmooth A (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let _ := sectionsAlgebra f U
  have h := formallySmooth_stalkMap_iff (f := f) ⊤ (isAffineOpen_top _) U hU le_top hx
  rw [h]
  let _ : Algebra Γ(Spec (.of A), ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  change Algebra.FormallySmooth Γ(Spec (.of A), ⊤) _ ↔ _
  rw [← RingHom.formallySmooth_algebraMap, ← RingHom.formallySmooth_algebraMap]
  have he : algebraMap A (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) =
      (algebraMap Γ(Spec (.of A), ⊤) (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)).comp
        (Scheme.ΓSpecIso (.of A)).inv.hom := rfl
  rw [he]
  have hP := RingHom.FormallySmooth.respectsIso
  let e : A ≃+* Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  change _ ↔ RingHom.FormallySmooth (RingHom.comp _ e.toRingHom)
  constructor
  · intro H; exact hP.2 _ e H
  · intro H
    have := hP.2 _ e.symm H
    convert this using 1
    ext a
    simp

theorem fromSpec_comp {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := sectionsAlgebra f U
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem geomNode_of_node {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    (U : X.Opens) (hU : IsAffineOpen U) (k : Type) [Field k] [IsAlgClosed k]
    (o : Spec (.of k) ⟶ Spec (.of A)) (y' : ↥(pullback f o)) (hy : pullback.fst f o y' ∈ U)
    (hN : Node (pullback.snd f o) y' 0) :
    letI := sectionsAlgebra f U
    GeomNodeAt A Γ(X, U) (hU.primeIdealOf ⟨_, hy⟩).asIdeal := by
  let _ := sectionsAlgebra f U
  obtain ⟨β, rfl⟩ := Spec.map_surjective o
  let _ : Algebra A k := β.hom.toAlgebra
  obtain ⟨Y, u, v, z, hu, hv, huv, hz, hX⟩ := hN
  -- the affine piece Spec (B ⊗ k) of the pullback
  let a : Spec (.of (TensorProduct A Γ(X, U) k)) ⟶ Spec (.of Γ(X, U)) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let b : Spec (.of (TensorProduct A Γ(X, U) k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
  have sqT : IsPullback a b (hU.fromSpec ≫ f) (Spec.map β) := by
    rw [show hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U))) from
      fromSpec_comp f U hU]
    have hβ : β = CommRingCat.ofHom (algebraMap A k) := rfl
    rw [hβ]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A Γ(X, U) k)
  let m : Spec (.of (TensorProduct A Γ(X, U) k)) ⟶ pullback f (Spec.map β) :=
    pullback.lift (a ≫ hU.fromSpec) b (by rw [Category.assoc]; exact sqT.w)
  have hmb : m ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  have hma : m ≫ pullback.fst _ _ = a ≫ hU.fromSpec := pullback.lift_fst _ _ _
  have sq1 : IsPullback a m hU.fromSpec (pullback.fst f (Spec.map β)) :=
    IsPullback.of_bot (by rw [hmb]; exact sqT) hma.symm (IsPullback.of_hasPullback _ _)
  have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq1
    inferInstance
  -- the point
  let p := hU.primeIdealOf ⟨_, hy⟩
  have hp : hU.fromSpec p = pullback.fst f (Spec.map β) y' := hU.fromSpec_primeIdealOf _
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := hU.fromSpec)
    (g := pullback.fst f (Spec.map β)) p y' hp
  let y'' := sq1.isoPullback.inv w
  have hy''m : m y'' = y' := by
    rw [← hw2, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
  have hy''a : a y'' = p := by
    rw [← hw1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  obtain ⟨z₁, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := m) z y''
    (by rw [hz, hy''m])
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    (pullback u m).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₁) isOpen_univ
  replace hW : IsAffineOpen W := hW
  obtain ⟨z₂, hz₂⟩ : z₁ ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hzW
  let C := Γ(pullback u m, W)
  let eT : TensorProduct A k Γ(X, U) →+* TensorProduct A Γ(X, U) k :=
    (Algebra.TensorProduct.comm A k Γ(X, U)).toRingEquiv.toRingHom
  let g1 : Spec (.of C) ⟶ Spec (.of (TensorProduct A k Γ(X, U))) :=
    hW.fromSpec ≫ pullback.snd u m ≫ Spec.map (CommRingCat.ofHom eT)
  let g2 : Spec (.of C) ⟶ Spec (.of (NodeRing (0 : k))) :=
    hW.fromSpec ≫ pullback.fst u m ≫ v
  have : IsIso (Spec.map (CommRingCat.ofHom eT)) := by
    have : IsIso (CommRingCat.ofHom eT) :=
      (Algebra.TensorProduct.comm A k Γ(X, U)).toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  have hg1 : Etale g1 := inferInstance
  have hg2 : Etale g2 := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g1
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g2
  have hφe : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφ]; exact hg1
  have hψe : ψ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hψ]; exact hg2
  have hz₂p : z₂.asIdeal.IsPrime := z₂.isPrime
  refine ⟨k, inferInstance, inferInstance, inferInstance, z₂.asIdeal.comap φ.hom,
    Ideal.comap_isPrime _ _, ?_, C, inferInstance, (φ.hom : TensorProduct A k Γ(X, U) →+* C),
    (ψ.hom : NodeRing (0 : k) →+* C), z₂.asIdeal, z₂.isPrime,
    hφe, hψe, ?_, rfl, ?_⟩
  · -- comap to B
    rw [Ideal.comap_comap]
    have key : Spec.map φ ≫ Spec.map (CommRingCat.ofHom
        Algebra.TensorProduct.includeRight.toRingHom) = hW.fromSpec ≫ pullback.snd u m ≫ a := by
      rw [hφ]
      simp only [g1, Category.assoc, ← Spec.map_comp]
      congr 3
    have := congrArg (fun g => (g z₂).asIdeal) key
    simp only [Scheme.Hom.comp_apply] at this
    rw [hz₂, hz2, hy''a] at this
    exact this
  · intro c
    have key : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) =
        Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (NodeRing (0 : k)))) := by
      rw [hφ, hψ]
      simp only [g1, g2, Category.assoc]
      rw [← huv, pullback.condition_assoc, hmb, ← Spec.map_comp]
      congr 3
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at key
    exact congrArg (fun g => g.hom c) key
  · intro j
    have := hX j
    change _ ∈ (Spec.map ψ z₂).asIdeal
    rw [hψ]
    simp only [g2, Scheme.Hom.comp_apply]
    rw [hz₂, hz1]
    exact this

theorem sections_algebraMap {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    (U : X.Opens) :
    letI := sectionsAlgebra f U
    (f.appLE ⊤ U le_top).hom = (algebraMap A Γ(X, U)).comp
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toRingHom := by
  ext a
  change _ = (f.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of A)).inv.hom
    ((Scheme.ΓSpecIso (.of A)).hom.hom a))
  simp

/-- Transfer a ring-hom property from `Γ(Spec A, ⊤) → Γ(X, U)` to `A → Γ(X, U)`. -/
theorem prop_sections {P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (U : X.Opens) :
    letI := sectionsAlgebra f U
    P (f.appLE ⊤ U le_top).hom ↔ P (algebraMap A Γ(X, U)) := by
  let _ := sectionsAlgebra f U
  rw [sections_algebraMap f U]
  constructor
  · intro H
    have := hP.2 _ (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm H
    convert this using 1
    ext a
    simp
  · intro H
    exact hP.2 _ _ H

theorem setting_sections (E : Type) {A : Type} [Field E] [NumberField E] [CommRing A]
    [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Flat f] (U : X.Opens) (hU : IsAffineOpen U) :
    letI := sectionsAlgebra f U
    Setting E A Γ(X, U) := by
  let _ := sectionsAlgebra f U
  have : LocallyOfFinitePresentation f := lfp_of_proper f
  constructor
  · have h := HasRingHomProperty.appLE (P := @Flat) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    exact (prop_sections RingHom.Flat.respectsIso f U).mp h
  · have h := HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    exact (prop_sections RingHom.finitePresentation_respectsIso f U).mp h

theorem smoothDim {E A : Type} [Field E] [CommRing A] [Algebra A E]
    (hinj : Function.Injective (algebraMap A E))
    {C X : Scheme.{0}} (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t]
    (f : X ⟶ Spec (.of A)) (i : C ⟶ X) (hc : Cart t f i) [LocallyOfFinitePresentation f]
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (hs : letI := sectionsAlgebra f U
      Algebra.FormallySmooth A (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)) :
    letI := sectionsAlgebra f U
    SmoothDimLeOne A Γ(X, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ := sectionsAlgebra f U
  refine ⟨hs, ?_⟩
  have : Algebra.FinitePresentation A Γ(X, U) :=
    (prop_sections RingHom.finitePresentation_respectsIso f U).mp
      (HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) f inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top)
  have : Algebra.IsSmoothAt A (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hs
  obtain ⟨g, hg, hstd⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  obtain ⟨r, hr⟩ : ∃ r, Algebra.IsStandardSmoothOfRelativeDimension r A (Localization.Away g) := by
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  -- scheme side: the relative dimension is one
  have hxW : x ∈ X.basicOpen g := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ g).mpr hg
  have hW : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hr1 : r = 1 := by
    let _ : Algebra A Γ(X, X.basicOpen g) := sectionsAlgebra f (X.basicOpen g)
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have : IsScalarTower A Γ(X, U) Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq (fun a => by
        have key := Scheme.Hom.appLE_map f (U := ⊤) (V := U) le_top
          (homOfLE (X.basicOpen_le g)).op
        exact (congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) key).symm)
    have h1 : Algebra.IsStandardSmoothOfRelativeDimension r A Γ(X, X.basicOpen g) :=
      .of_algEquiv r ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g)
        Γ(X, X.basicOpen g)).restrictScalars A)
    have h2 : (f.appLE ⊤ (X.basicOpen g) le_top).hom.IsStandardSmoothOfRelativeDimension r :=
      (prop_sections (P := fun φ => RingHom.IsStandardSmoothOfRelativeDimension r φ)
        RingHom.isStandardSmoothOfRelativeDimension_respectsIso f (X.basicOpen g)).mpr h1
    have hg' : SmoothOfRelativeDimension r (f.resLE ⊤ (X.basicOpen g) le_top) := by
      have : IsAffine (X.basicOpen g) := hW
      have : IsAffine (⊤ : (Spec (.of A)).Opens) := isAffineOpen_top _
      rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension r)]
      have : (RingHom.toMorphismProperty
          (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r))).RespectsIso :=
        RingHom.toMorphismProperty_respectsIso_iff.mp
          (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso)
      exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
          (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r)))
          (arrowResLEAppIso f ⊤ (X.basicOpen g) le_top)).mpr
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ h2)
    have h3 : SmoothOfRelativeDimension (r + 0)
        (f.resLE ⊤ (X.basicOpen g) le_top ≫ (⊤ : (Spec (.of A)).Opens).ι) := inferInstance
    have heq : f.resLE ⊤ (X.basicOpen g) le_top ≫ (⊤ : (Spec (.of A)).Opens).ι =
        (X.basicOpen g).ι ≫ f := Scheme.Hom.resLE_comp_ι _ _
    rw [heq] at h3
    exact SmoothChartAux.relDim_eq_one hinj t f i hc (X.basicOpen g).ι h3 ⟨x, hxW⟩
  subst hr1
  -- algebra side: `Ω` of the local ring is free of rank one
  set Q := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let T := Localization.Away g
  let BQ := Localization.AtPrime Q
  have hle : Submonoid.powers g ≤ Q.primeCompl :=
    (Submonoid.powers_le (P := Q.primeCompl)).mpr hg
  let _ : Algebra T BQ := IsLocalization.localizationAlgebraOfSubmonoidLe T BQ (Submonoid.powers g) Q.primeCompl hle
  have : IsScalarTower Γ(X, U) T BQ :=
    IsLocalization.localization_isScalarTower_of_submonoid_le T BQ (Submonoid.powers g) Q.primeCompl hle
  have : IsLocalization ((Q.primeCompl).map (algebraMap Γ(X, U) T)) BQ :=
    IsLocalization.isLocalization_of_submonoid_le T BQ (Submonoid.powers g) Q.primeCompl hle
  have : Algebra.FormallyEtale T BQ :=
    Algebra.FormallyEtale.of_isLocalization ((Q.primeCompl).map (algebraMap Γ(X, U) T))
  have : IsScalarTower A T BQ := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A Γ(X, U) T, ← IsScalarTower.algebraMap_apply Γ(X, U) T BQ]
    rfl)
  have : Nontrivial T := RingHom.domain_nontrivial (algebraMap T BQ)
  have hrk : Module.rank T Ω[T⁄A] = 1 := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      (R := A) (S := T) 1
    simpa using this
  have : Module.Free T Ω[T⁄A] := inferInstance
  have hfr : Module.finrank T Ω[T⁄A] = 1 := Module.finrank_eq_of_rank_eq (by simpa using hrk)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A T BQ
  have : Module.Free BQ Ω[BQ⁄A] := .of_equiv e
  have h4 : Module.finrank BQ Ω[BQ⁄A] = 1 := by
    rw [← e.finrank_eq, Module.finrank_baseChange, hfr]
  change Module.finrank Q.ResidueField (TensorProduct BQ Q.ResidueField Ω[BQ⁄A]) ≤ 1
  rw [Module.finrank_baseChange, h4]

theorem geomToAlg : GeomToAlgStmt := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i hc _ _ hg y hy
  have : LocallyOfFinitePresentation f := lfp_of_proper f
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hnode : ∀ x (hx : x ∈ U), ¬ (f.stalkMap x).hom.FormallySmooth →
      letI := sectionsAlgebra f U
      GeomNodeAt A Γ(X, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx hns
    obtain ⟨k, _, _, o, y', rfl⟩ := exists_geometric_point f x
    rcases hg k o y' with hsm | hN
    · exact absurd (smooth_of_geometric_smooth f k o y' hsm) hns
    · exact geomNode_of_node f U hU k o y' hx hN
  refine ⟨U, hU, hyU, setting_sections E f U hU, ?_, (smooth_iff f U hU y hyU).not.mp hy,
    hnode y hyU hy⟩
  intro Q hQ
  obtain ⟨x, hx, hxQ⟩ : ∃ x, ∃ hx : x ∈ U, (hU.primeIdealOf ⟨x, hx⟩).asIdeal = Q := by
    have hx : hU.fromSpec ⟨Q, hQ⟩ ∈ U := by
      show _ ∈ (U : Set X)
      rw [← hU.range_fromSpec]; exact ⟨_, rfl⟩
    refine ⟨_, hx, ?_⟩
    have : hU.primeIdealOf ⟨_, hx⟩ = ⟨Q, hQ⟩ :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
    rw [this]
  subst hxQ
  by_cases hs : (f.stalkMap x).hom.FormallySmooth
  · exact Or.inl (smoothDim (IsFractionRing.injective A E) t f i hc U hU x hx
      ((smooth_iff f U hU x hx).mp hs))
  · exact Or.inr (hnode x hx hs)

end ParshinFibre.NodeGeomToAlg

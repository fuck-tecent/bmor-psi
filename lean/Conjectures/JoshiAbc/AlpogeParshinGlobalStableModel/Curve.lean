import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Stable
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Genus
import Conjectures.JoshiAbc.AlpogeParshinLocalGenerator
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Model

namespace GS

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial NumberField

/-! ## 泛纤维 C 与嵌入 i -/

/-- ℚ 上的泛纤维。 -/
abbrev C : Scheme.{0} :=
  Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ)))
def t : C ⟶ Spec (.of ℚ) := Limits.pullback.snd _ _
def i : C ⟶ 𝒳 := Limits.pullback.fst _ _

theorem fibre : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ))) :=
  IsPullback.of_hasPullback _ _

/-! ## B5（GS）：C 的性质 -/

/-! ## t_smooth 的辅助引理（G5） -/

section TSmooth

/-- 两元一关系的展示，在某个偏导数处局部化后是相对维数 1 的标准光滑代数。 -/
theorem ssord_of_pres {Rb Sb Tb : Type} [CommRing Rb] [CommRing Sb] [CommRing Tb] [Algebra Rb Sb]
    [Algebra Rb Tb] [Algebra Sb Tb] [IsScalarTower Rb Sb Tb]
    (P : Algebra.Presentation Rb Sb (Fin 2) (Fin 1)) (Fz : MvPolynomial (Fin 2) ℤ)
    (hrel : P.relation 0 = map (Int.castRingHom Rb) Fz) (j : Fin 2)
    [hT : IsLocalization.Away (aeval P.val (pderiv j Fz)) Tb] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 Rb Tb := by
  classical
  let P' : Algebra.PreSubmersivePresentation Rb Sb (Fin 2) (Fin 1) :=
    { P with map := fun _ => j, map_inj := fun a b _ => Subsingleton.elim a b }
  have hj : P'.jacobian = aeval P.val (pderiv j Fz) := by
    rw [P'.jacobian_eq_jacobiMatrix_det, Matrix.det_unique, P'.jacobiMatrix_apply,
      P'.algebraMap_apply]
    change aeval P.val (pderiv j (P.relation 0)) = _
    rw [hrel, pderiv_map]
    have : Int.castRingHom Rb = algebraMap ℤ Rb := rfl
    rw [this, aeval_map_algebraMap]
  haveI : IsLocalization.Away P'.jacobian Tb := hj ▸ hT
  let Q := Algebra.SubmersivePresentation.localizationAway Tb P'.jacobian
  have hP : IsUnit (algebraMap Sb Tb P'.jacobian) := IsLocalization.Away.algebraMap_isUnit _
  let W : Algebra.SubmersivePresentation Rb Tb (Unit ⊕ Fin 2) (Unit ⊕ Fin 1) :=
    { Q.toPreSubmersivePresentation.comp P' with
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def]
        exact hP.mul Q.jacobian_isUnit }
  refine W.isStandardSmoothOfRelativeDimension ?_
  change (Q.toPreSubmersivePresentation.comp P').dimension = 1
  rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  change (Algebra.Presentation.localizationAway Tb P'.jacobian).dimension + P.dimension = 1
  rw [Algebra.Presentation.localizationAway_dimension_zero]
  simp [Algebra.Presentation.dimension]

/-- 雅可比证书：若 F = F_x = F_y = 0 推出 249 = 0，而 249 可逆，则两个偏导生成单位理想。 -/
theorem span_derivs_eq_top {Sb : Type} [CommRing Sb] (Fz : MvPolynomial (Fin 2) ℤ)
    (hcert : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v Fz = 0 →
      aeval v (pderiv 0 Fz) = 0 → aeval v (pderiv 1 Fz) = 0 → (249 : R) = 0)
    (v : Fin 2 → Sb) (hv : aeval v Fz = 0) (h249 : IsUnit (249 : Sb)) :
    Ideal.span {aeval v (pderiv 0 Fz), aeval v (pderiv 1 Fz)} = ⊤ := by
  set J := Ideal.span {aeval v (pderiv 0 Fz), aeval v (pderiv 1 Fz)}
  let π : Sb →+* Sb ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q : MvPolynomial (Fin 2) ℤ, aeval (fun i => π (v i)) q = π (aeval v q) := fun q =>
    (MvPolynomial.comp_aeval_apply (f := v) π.toIntAlgHom q).symm
  have h := hcert (Sb ⧸ J) (fun i => π (v i)) ((hπ _).trans (by rw [hv, map_zero]))
    ((hπ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))))
    ((hπ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))))
  have h' : π 249 = 0 := by rw [map_ofNat]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h'
  exact Ideal.eq_top_of_isUnit_mem _ h' h249

theorem cert249Z : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v F = 0 →
    aeval v (pderiv 0 F) = 0 → aeval v (pderiv 1 F) = 0 → (249 : R) = 0 := by
  intro R _ v h0 h1 h2
  simp [F, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X] at h0 h1 h2
  exact (certZ (v 0) (v 1) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2)).1

theorem cert249X : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v G = 0 →
    aeval v (pderiv 0 G) = 0 → aeval v (pderiv 1 G) = 0 → (249 : R) = 0 := by
  intro R _ v h0 h1 h2
  simp [G, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X] at h0 h1 h2
  exact (certX (v 0) (v 1) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2)).1

/-- 截面环同构于 ℤ[x,y]/(Fz) 时，在 A = Γ(Spec 𝓞ℚ) 上给出以 Fz 为关系的展示。 -/
theorem pres_of_equiv {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (hA : Function.Bijective (Int.castRingHom A))
    (Fz : MvPolynomial (Fin 2) ℤ) (e : B ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz}) :
    ∃ P : Algebra.Presentation A B (Fin 2) (Fin 1),
      P.relation 0 = map (Int.castRingHom A) Fz := by
  let eA : ℤ ≃+* A := RingEquiv.ofBijective (Int.castRingHom A) hA
  let FA : MvPolynomial (Fin 2) A := map (Int.castRingHom A) Fz
  let v : Fin 1 → MvPolynomial (Fin 2) A := ![FA]
  have hspan : Ideal.span (Set.range v) =
      (Ideal.span {Fz}).map ((MvPolynomial.mapEquiv (Fin 2) eA : _ ≃+* _) :
        MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) A) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    simp [v, FA, eA]
    rfl
  let e1 := Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin 2) eA) hspan
  let eAB : (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)) ≃+* B := e1.symm.trans e.symm
  let E : (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)) ≃ₐ[A] B :=
    AlgEquiv.ofRingEquiv (f := eAB) (fun x => by
      have := ringHom_ext_of_bij hA (eAB.toRingHom.comp
        (algebraMap A (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)))) (algebraMap A B)
      exact congrArg (fun φ : A →+* B => φ x) this)
  exact ⟨(Algebra.Presentation.naive (v := v)).ofAlgEquiv E, rfl⟩

theorem i_preimage_affine (U : 𝒳.Opens) (hU : IsAffineOpen U) : IsAffineOpen (i ⁻¹ᵁ U) := by
  have hVtop : (⊤ : (Spec (.of ℚ)).Opens) ≤
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ)) ⁻¹ᵁ ⊤ := le_top
  have hUY : i ⁻¹ᵁ U = i ⁻¹ᵁ U ⊓ t ⁻¹ᵁ ⊤ := by simp
  have : IsAffine ((⊤ : (Spec (.of (𝓞 ℚ))).Opens) : Scheme.{0}) := isAffineOpen_top _
  have : IsAffine ((⊤ : (Spec (.of ℚ)).Opens) : Scheme.{0}) := isAffineOpen_top _
  have : IsAffine (U : Scheme.{0}) := hU
  exact .of_isIso (Scheme.Hom.isPullback_resLE fibre hVtop (le_top : U ≤ f ⁻¹ᵁ ⊤) hUY).isoPullback.hom

/-- 一张 chart 上的局部光滑性。 -/
theorem smooth_on_chart (U : 𝒳.Opens) (hU : IsAffineOpen U) (Fz : MvPolynomial (Fin 2) ℤ)
    (eU : Γ(𝒳, U) ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz})
    (hcert : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v Fz = 0 →
      aeval v (pderiv 0 Fz) = 0 → aeval v (pderiv 1 Fz) = 0 → (249 : R) = 0)
    (x : C) (hx : x ∈ i ⁻¹ᵁ U) :
    ∃ (U' : (Spec (.of ℚ)).affineOpens) (V : C.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ t ⁻¹ᵁ U'.1),
      RingHom.IsStandardSmoothOfRelativeDimension 1 (t.appLE U' V e).hom := by
  classical
  let bM := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ))
  have hVtop : (⊤ : (Spec (.of ℚ)).Opens) ≤ bM ⁻¹ᵁ ⊤ := le_top
  have hUS : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have hUY : i ⁻¹ᵁ U = i ⁻¹ᵁ U ⊓ t ⁻¹ᵁ ⊤ := by simp
  have hiso := isIso_pushoutSection_of_isAffineOpen fibre hVtop hUS hUY
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hpush := (isIso_pushoutSection_iff fibre hVtop hUS hUY).mp hiso
  have hCU : IsAffineOpen (i ⁻¹ᵁ U) := i_preimage_affine U hU
  have htU : i ⁻¹ᵁ U ≤ t ⁻¹ᵁ ⊤ := by simp
  let A := Γ(Spec (.of (𝓞 ℚ)), ⊤)
  let B := Γ(𝒳, U)
  let K := Γ(Spec (.of ℚ), ⊤)
  let CU := Γ(C, i ⁻¹ᵁ U)
  letI : Algebra A B := (f.appLE ⊤ U hUS).hom.toAlgebra
  letI : Algebra A K := (bM.appLE ⊤ ⊤ hVtop).hom.toAlgebra
  letI : Algebra K CU := (t.appLE ⊤ (i ⁻¹ᵁ U) htU).hom.toAlgebra
  letI : Algebra B CU := (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI : Algebra A CU := (f.appLE ⊤ U hUS ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : IsScalarTower A B CU := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A K CU := IsScalarTower.of_algebraMap_eq' (by
    change (f.appLE ⊤ U hUS ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl).hom =
      (bM.appLE ⊤ ⊤ hVtop ≫ t.appLE ⊤ (i ⁻¹ᵁ U) htU).hom
    rw [hpush.w])
  haveI hP : Algebra.IsPushout A B K CU :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  haveI := hP.symm
  let eqv : TensorProduct A K B ≃ₐ[K] CU := Algebra.IsPushout.equiv (R := A) (S := K) (R' := B) (S' := CU)
  obtain ⟨PB, hPB⟩ := pres_of_equiv (A := A) (B := B) base_bij Fz eU
  let PK : Algebra.Presentation K CU (Fin 2) (Fin 1) := (PB.baseChange K).ofAlgEquiv eqv
  have hrelK : PK.relation 0 = map (Int.castRingHom K) Fz := by
    change map (algebraMap A K) (PB.relation 0) = _
    rw [hPB, map_map,
      RingHom.ext_int ((algebraMap A K).comp (Int.castRingHom A)) (Int.castRingHom K)]
  have haev : ∀ q : MvPolynomial (Fin 2) ℤ,
      aeval PK.val (map (Int.castRingHom K) q) = aeval PK.val q := by
    intro q
    have : Int.castRingHom K = algebraMap ℤ K := rfl
    rw [this, aeval_map_algebraMap]
  have hv : aeval PK.val Fz = 0 := by
    rw [← haev, ← hrelK, PK.aeval_val_relation]
  have h249 : IsUnit (249 : CU) := by
    have h1 : (249 : CU) = algebraMap K CU ((Scheme.ΓSpecIso (.of ℚ)).inv (249 : ℚ)) := by
      rw [map_ofNat, map_ofNat]
    rw [h1]
    exact ((IsUnit.map (Scheme.ΓSpecIso (.of ℚ)).inv.hom (by norm_num : IsUnit (249 : ℚ)))).map _
  have hspan := span_derivs_eq_top Fz hcert PK.val hv h249
  have hcov := iSup_basicOpen_of_span_eq_top (i ⁻¹ᵁ U) _ hspan
  have hx' : x ∈ ⨆ s ∈ ({aeval PK.val (pderiv 0 Fz), aeval PK.val (pderiv 1 Fz)} : Set CU),
      C.basicOpen s := by rw [hcov]; exact hx
  have hex : ∃ j : Fin 2, x ∈ C.basicOpen (aeval PK.val (pderiv j Fz)) := by
    simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    obtain ⟨s, hs, hxs⟩ := hx'
    rcases hs with rfl | rfl
    · exact ⟨0, hxs⟩
    · exact ⟨1, hxs⟩
  obtain ⟨j, hj⟩ := hex
  set s := aeval PK.val (pderiv j Fz)
  have hVt : C.basicOpen s ≤ t ⁻¹ᵁ ⊤ := le_top
  refine ⟨⟨⊤, isAffineOpen_top _⟩, ⟨C.basicOpen s, hCU.basicOpen s⟩, hj, hVt, ?_⟩
  let T := Γ(C, C.basicOpen s)
  letI : Algebra K T := (t.appLE ⊤ (C.basicOpen s) hVt).hom.toAlgebra
  haveI : IsScalarTower K CU T := IsScalarTower.of_algebraMap_eq' (by
    change (t.appLE ⊤ (C.basicOpen s) hVt).hom =
      (t.appLE ⊤ (i ⁻¹ᵁ U) htU ≫ C.presheaf.map (homOfLE (C.basicOpen_le s)).op).hom
    rw [Scheme.Hom.appLE_map])
  haveI : IsLocalization.Away s T := hCU.isLocalization_basicOpen s
  exact ssord_of_pres (Rb := K) (Sb := CU) (Tb := T) PK Fz hrelK j

end TSmooth

theorem t_smooth : SmoothOfRelativeDimension 1 t := by
  rw [HasRingHomProperty.iff_exists_appLE_locally (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.IsStandardSmoothOfRelativeDimension 1)
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway 1).left
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso]
  intro x
  have hx : i x ∈ UZ ⊔ UX := by rw [cover]; trivial
  rcases hx with hx | hx
  · exact smooth_on_chart UZ UZ_affine F eZ cert249Z x hx
  · exact smooth_on_chart UX UX_affine G eX cert249X x hx
theorem t_proper : IsProper t := by
  have := f_isProper
  exact inferInstanceAs (IsProper (Limits.pullback.snd f _))
/-! ### G6：t 几何整（两卡在任意特征 0 域上都是整环，且在纤维上相交） -/

section G6GeomInt

open TensorProduct

theorem tensor_BZ_domain (K : Type) [Field K] (h2 : (2 : K) ≠ 0) : IsDomain (K ⊗[ℤ] BZ) := by
  have : IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) F}) := by
    rw [map_F]
    exact Quad.isDomain (G6.hns_of_notSq _ (fun c => by unfold hF gF; exact G6.notSq_F h2 c))
  exact (tensorQuotEquiv K F).injective.isDomain (tensorQuotEquiv K F).toRingHom

theorem tensor_BX_domain (K : Type) [Field K] (h2 : (2 : K) ≠ 0) : IsDomain (K ⊗[ℤ] BX) := by
  have : IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) G}) := by
    rw [map_G]
    exact Quad.isDomain (G6.hns_of_notSq _ (fun c => by unfold hG gG; exact G6.notSq_G h2 c))
  exact (tensorQuotEquiv K G).injective.isDomain (tensorQuotEquiv K G).toRingHom

/-- x 卡上的点 (x, y) = (−1, 0)。 -/
def evZ (K : Type) [CommRing K] : BZ →+* K :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom K) ![-1, 0]) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [F])

theorem evZ_x (K : Type) [CommRing K] : evZ K xZ = -1 := by
  simp [evZ, xZ]

end G6GeomInt

instance t_geomIntegral : GeometricallyIntegral t := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have : φ.hom 2 = φ.hom 0 := by rw [map_ofNat, map_zero, h0]
    exact two_ne_zero (φ.hom.injective this)
  have hP := h.paste_horiz fibre
  rw [← Spec.map_comp] at hP
  haveI := tensor_BZ_domain K h2
  haveI := tensor_BX_domain K h2
  exact G6.integral_of_two_charts Rat.ringOfIntegersEquiv f UZ UX UZ_affine UX_affine cover eZ eX _
    (eZ.symm xZ) inter_eq_basicOpen_x.symm ((evZ K).comp eZ.toRingHom)
    (by simp [evZ_x]) (fst ≫ i) snd hP

instance : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t

/-- 冻结题面中的 ℚ-代数结构（逐字）。 -/
instance algK : Algebra ℚ C.functionField :=
  ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp
    (AlgebraicGeometry.Scheme.ΓSpecIso (.of ℚ)).inv t.appTop)
    (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra

/-- 冻结题面中的 forms = H⁰(C, Ω¹)。 -/
def forms : Submodule ℚ (KaehlerDifferential ℚ C.functionField) :=
  ⨅ x : C, let A := (algebraMap (C.presheaf.stalk x) C.functionField).range;
    Submodule.span ℚ {s : KaehlerDifferential ℚ C.functionField |
      ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D ℚ C.functionField u}

/-- 冻结题面中的 res。 -/
def res (U : 𝒳.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.functionField :=
  (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom

/-- 冻结题面中的生成元谓词。 -/
def IsGen (U : 𝒳.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U)
    (ϑ : KaehlerDifferential ℚ C.functionField) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, KaehlerDifferential.D ℚ C.functionField (res U h a) = res U h (δ a) • ϑ

/-! ### 函数域中的坐标（GS1 的粘合关系 + 泛点在两卡中） -/

theorem BZ_nontrivial : Nontrivial BZ := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
  intro hu
  have := hu.map (MvPolynomial.eval (fun _ => (0 : ℤ)))
  simp [F] at this

theorem BX_nontrivial : Nontrivial BX := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
  intro hu
  have := hu.map (MvPolynomial.eval (fun _ => (0 : ℤ)))
  simp [G] at this

theorem UZ_ne_bot : UZ ≠ ⊥ := by
  intro h
  haveI := BZ_nontrivial
  haveI : Nontrivial Γ(𝒳, UZ) := eZ.toEquiv.nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum Γ(𝒳, UZ)) := inferInstance
  obtain ⟨x, hx⟩ := UZ_affine.isoSpec.inv p
  rw [h] at hx
  exact hx

theorem UX_ne_bot : UX ≠ ⊥ := by
  intro h
  haveI := BX_nontrivial
  haveI : Nontrivial Γ(𝒳, UX) := eX.toEquiv.nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum Γ(𝒳, UX)) := inferInstance
  obtain ⟨x, hx⟩ := UX_affine.isoSpec.inv p
  rw [h] at hx
  exact hx

theorem gen_UZ : genericPoint C ∈ i ⁻¹ᵁ UZ := by
  haveI := f_flat
  obtain ⟨-, -, -, h, -⟩ := ParshinLocalGenHelper.pullback_affine_pushout_data (E := ℚ) (R := 𝓞 ℚ)
    t f i fibre UZ ⊤ le_top UZ_affine (isAffineOpen_top _) UZ_ne_bot
  exact h

theorem gen_UX : genericPoint C ∈ i ⁻¹ᵁ UX := by
  haveI := f_flat
  obtain ⟨-, -, -, h, -⟩ := ParshinLocalGenHelper.pullback_affine_pushout_data (E := ℚ) (R := 𝓞 ℚ)
    t f i fibre UX ⊤ le_top UX_affine (isAffineOpen_top _) UX_ne_bot
  exact h

theorem iapp_UZ_injective : Function.Injective (i.app UZ) := by
  haveI := f_flat
  obtain ⟨-, -, h, -, -⟩ := ParshinLocalGenHelper.pullback_affine_pushout_data (E := ℚ) (R := 𝓞 ℚ)
    t f i fibre UZ ⊤ le_top UZ_affine (isAffineOpen_top _) UZ_ne_bot
  exact h

theorem iapp_UX_injective : Function.Injective (i.app UX) := by
  haveI := f_flat
  obtain ⟨-, -, h, -, -⟩ := ParshinLocalGenHelper.pullback_affine_pushout_data (E := ℚ) (R := 𝓞 ℚ)
    t f i fibre UX ⊤ le_top UX_affine (isAffineOpen_top _) UX_ne_bot
  exact h

theorem res_restrict (U V : 𝒳.Opens) (hVU : V ≤ U) (hU : genericPoint C ∈ i ⁻¹ᵁ U)
    (hV : genericPoint C ∈ i ⁻¹ᵁ V) (a : Γ(𝒳, U)) :
    res V hV (𝒳.presheaf.map (homOfLE hVU).op a) = res U hU a := by
  simp only [res]
  change (𝒳.presheaf.map (homOfLE hVU).op ≫ i.app V ≫ C.presheaf.germ _ _ hV).hom a = _
  rw [Scheme.Hom.naturality_assoc, TopCat.Presheaf.germ_res']

def xK : C.functionField := res UZ gen_UZ (eZ.symm xZ)
def yK : C.functionField := res UZ gen_UZ (eZ.symm yZ)
def uK : C.functionField := res UX gen_UX (eX.symm uX)
def vK : C.functionField := res UX gen_UX (eX.symm vX)

theorem gen_W : genericPoint C ∈ i ⁻¹ᵁ (UZ ⊓ UX) := ⟨gen_UZ, gen_UX⟩

theorem xK_mul_uK : xK * uK = 1 := by
  rw [xK, uK, ← res_restrict UZ (UZ ⊓ UX) inf_le_left gen_UZ gen_W,
    ← res_restrict UX (UZ ⊓ UX) inf_le_right gen_UX gen_W, ← map_mul]
  have := overlap_xu
  simp only [rZ, rX] at this
  rw [this, map_one]
theorem vK_eq : vK = yK * uK ^ 3 := by
  rw [vK, yK, uK, ← res_restrict UZ (UZ ⊓ UX) inf_le_left gen_UZ gen_W,
    ← res_restrict UX (UZ ⊓ UX) inf_le_right gen_UX gen_W,
    ← res_restrict UX (UZ ⊓ UX) inf_le_right gen_UX gen_W, ← map_pow, ← map_mul]
  have := overlap_v
  simp only [rZ, rX] at this
  rw [this]
theorem res_UZ_injective : Function.Injective (res UZ gen_UZ) :=
  (germ_injective_of_isIntegral C (genericPoint C) gen_UZ).comp iapp_UZ_injective
theorem res_UX_injective : Function.Injective (res UX gen_UX) :=
  (germ_injective_of_isIntegral C (genericPoint C) gen_UX).comp iapp_UX_injective

/-- 微分 dx/F_y，F_y = 2y + x³ + 1。 -/
def ω₁ : KaehlerDifferential ℚ C.functionField :=
  (2 * yK + xK ^ 3 + 1)⁻¹ • KaehlerDifferential.D ℚ C.functionField xK
/-- 微分 x·dx/F_y（在 ∞ 卡上 = −du/G_v）。 -/
def ω₂ : KaehlerDifferential ℚ C.functionField := xK • ω₁


/-! ## B2（GS）：平坦与几何既约 -/


/-! ## B3（GS2）：两张 chart -/

/-- B3：x 卡是 chart（展示 ℤ[x,y]/(F)，导子 δg = g_x F_y − g_y F_x，雅可比商 ≅ ℤ/249）。 -/
theorem chart_UZ : ∃ δ, IsChart f UZ δ :=
  chart_of_alg f UZ UZ_affine F eZ 142 230 hcertZ
theorem chart_UX : ∃ δ, IsChart f UX δ :=
  chart_of_alg f UX UX_affine G eX 121 161 hcertX

/-- B3 推论（GS2 顺带给出）：两卡上的生成元。
dx/F_y 是 UZ 的生成元，−du/G_v = ω₂ 是 UX 的生成元。 -/
theorem Fy_eq : aeval (fun i => res UZ gen_UZ (eZ.symm (Ideal.Quotient.mk _ (X i)))) (pderiv 1 F) =
    2 * yK + xK ^ 3 + 1 := by
  have hp : pderiv 1 F = 2 * X 1 + X 0 ^ 3 + 1 := by
    simp [F, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X]
    ring
  rw [hp]
  simp
  rfl

theorem Fy_ne : (2 * yK + xK ^ 3 + 1 : C.functionField) ≠ 0 := by
  rw [← Fy_eq, ← hom_eval]
  intro h
  rw [← map_zero (res UZ gen_UZ)] at h
  have h' := res_UZ_injective h
  rw [← map_zero eZ.symm] at h'
  exact mk_ne_zero_of_eval F (pderiv 1 F) 0 (by simp [F])
    (by simp [F, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X]) (eZ.symm.injective h')

theorem gen_ω₁ : IsGen UZ gen_UZ ω₁ := by
  obtain ⟨δ, hc, hadd, hmul, hint, h0, h1⟩ := chart_of_alg' f UZ UZ_affine F eZ 142 230 hcertZ
  refine ⟨δ, hc, gen_generic (res UZ gen_UZ) (KaehlerDifferential.D ℚ C.functionField) δ F eZ
    hadd hmul hint h0 h1 ω₁ ?_ ?_⟩
  · rw [Fy_eq]; exact Fy_ne
  · rw [Fy_eq, ω₁, smul_smul, mul_inv_cancel₀ Fy_ne, one_smul]
    rfl

theorem Gv_eq : aeval (fun i => res UX gen_UX (eX.symm (Ideal.Quotient.mk _ (X i)))) (pderiv 1 G) =
    2 * vK + 1 + uK ^ 3 := by
  have hp : pderiv 1 G = 2 * X 1 + 1 + X 0 ^ 3 := by
    simp [G, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X]
    ring
  rw [hp]
  simp
  rfl

theorem gen_ω₂ : IsGen UX gen_UX (-ω₂) := by
  obtain ⟨δ, hc, hadd, hmul, hint, h0, h1⟩ := chart_of_alg' f UX UX_affine G eX 121 161 hcertX
  refine ⟨δ, hc, gen_generic (res UX gen_UX) (KaehlerDifferential.D ℚ C.functionField) δ G eX
    hadd hmul hint h0 h1 (-ω₂) ?_ ?_⟩
  · rw [← hom_eval]
    intro h
    rw [← map_zero (res UX gen_UX)] at h
    have h' := res_UX_injective h
    rw [← map_zero eX.symm] at h'
    exact mk_ne_zero_of_eval G (pderiv 1 G) 0 (by simp [G])
      (by simp [G, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X]) (eX.symm.injective h')
  · rw [Gv_eq]
    change KaehlerDifferential.D ℚ C.functionField uK = _
    have hxu := xK_mul_uK
    have hA : (2 * vK + 1 + uK ^ 3) * xK = uK ^ 2 * (2 * yK + xK ^ 3 + 1) := by
      rw [vK_eq]
      linear_combination (2 * yK * uK ^ 2 + uK ^ 2 - xK - xK ^ 2 * uK) * hxu
    have hs : (2 * vK + 1 + uK ^ 3) * xK * (2 * yK + xK ^ 3 + 1)⁻¹ = uK ^ 2 := by
      rw [hA, mul_assoc, mul_inv_cancel₀ Fy_ne, mul_one]
    have hD : xK • KaehlerDifferential.D ℚ C.functionField uK +
        uK • KaehlerDifferential.D ℚ C.functionField xK = 0 := by
      rw [← Derivation.leibniz, hxu, Derivation.map_one_eq_zero]
    simp only [ω₂, ω₁]
    linear_combination (norm := module) uK • hD - hxu • KaehlerDifferential.D ℚ C.functionField uK +
      hs • KaehlerDifferential.D ℚ C.functionField xK

theorem nodes : ∀ y : 𝒳, ∃ U δ, y ∈ U ∧ IsChart f U δ := by
  intro y
  have hy : y ∈ UZ ⊔ UX := by rw [cover]; trivial
  rcases hy with hy | hy
  · obtain ⟨δ, hδ⟩ := chart_UZ; exact ⟨UZ, δ, hy, hδ⟩
  · obtain ⟨δ, hδ⟩ := chart_UX; exact ⟨UX, δ, hy, hδ⟩

/-! ## B4（GS3）：稳定性，n = 1 -/

open ParshinPointwiseHelper in
theorem stable_Z : ∀ (U : 𝒳.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) ϑ, IsGen U h ϑ →
    ∃ a, PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) =
      res U h a • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ϑ) ∧
      U ⊓ UZ = 𝒳.basicOpen a := by
  have := t_smooth
  have := t_proper
  have hω : ω₁ = (-uK) • (-ω₂) := by
    rw [ω₂, smul_neg, neg_smul, neg_neg, smul_smul, mul_comm, xK_mul_uK, one_smul]
  have hω₂ : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) =
      res UX gen_UX (-(eX.symm uX)) • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => -ω₂) := by
    rw [map_neg]
    change _ = (-uK) • _
    conv_lhs => rw [hω]
    rw [tprod_smul_pow, pow_one]
  have hω₁ : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) =
      res UZ gen_UZ 1 • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) := by
    rw [map_one, one_smul]
  have hc₂ : UZ ⊓ UX = 𝒳.basicOpen (-(eX.symm uX)) := by
    rw [← neg_one_mul, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ isUnit_one.neg,
      inf_eq_right.mpr (𝒳.basicOpen_le _), inter_eq_basicOpen_u]
  exact GS3Stable.stable_of_two_charts C t 𝒳 f i fibre f_isProper f_flat f_geomReduced nodes 1
    Nat.one_pos UZ UX cover gen_UZ gen_UX ω₁ (-ω₂) gen_ω₁ gen_ω₂ _ 1 (-(eX.symm uX))
    hω₁ hω₂ (Scheme.basicOpen_one _) hc₂

open ParshinPointwiseHelper in
theorem stable_X : ∀ (U : 𝒳.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) ϑ, IsGen U h ϑ →
    ∃ a, PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₂) =
      res U h a • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ϑ) ∧
      U ⊓ UX = 𝒳.basicOpen a := by
  have := t_smooth
  have := t_proper
  have hω₁ : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₂) =
      res UX gen_UX (-1) • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => -ω₂) := by
    rw [map_neg, map_one, ← pow_one (-1 : C.functionField), ← tprod_smul_pow, neg_one_smul, neg_neg]
  have hω₂ : PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₂) =
      res UZ gen_UZ (eZ.symm xZ) • PiTensorProduct.tprod C.functionField (fun _ : Fin 1 => ω₁) := by
    change _ = xK • _
    rw [← pow_one xK, ← tprod_smul_pow]
    rfl
  have hc₁ : 𝒳.basicOpen (-1 : Γ(𝒳, UX)) = UX := Scheme.basicOpen_of_isUnit _ isUnit_one.neg
  have hc₂ : UX ⊓ UZ = 𝒳.basicOpen (eZ.symm xZ) := by
    rw [inf_comm, inter_eq_basicOpen_x]
  exact GS3Stable.stable_of_two_charts C t 𝒳 f i fibre f_isProper f_flat f_geomReduced nodes 1
    Nat.one_pos UX UZ (by rw [sup_comm, cover]) gen_UX gen_UZ (-ω₂) ω₁ gen_ω₂ gen_ω₁ _ (-1) (eZ.symm xZ)
    hω₁ hω₂ hc₁ hc₂

/-- B5：亏格下界（含 forms 有限维）。 -/
theorem genus_ge_two : 2 ≤ Module.finrank ℚ forms := by
  haveI := t_smooth
  haveI := t_proper
  obtain ⟨δ₀, hch, hgen⟩ := gen_ω₁
  have hDx : KaehlerDifferential.D ℚ C.functionField xK = (2 * yK + xK ^ 3 + 1) • ω₁ := by
    rw [ω₁, smul_smul, mul_inv_cancel₀ Fy_ne, one_smul]
  exact G7.genus_generic C t 𝒳 f i fibre f_isProper f_flat f_geomReduced nodes ω₁ xK
    (2 * yK + xK ^ 3 + 1) UZ gen_UZ δ₀ hch hgen Fy_ne hDx
    (fun U h ϑ hg => (stable_Z U h ϑ hg).imp fun _ ha => ha.1)
    (fun U h ϑ hg => (stable_X U h ϑ hg).imp fun _ ha => ha.1)

end

end GS

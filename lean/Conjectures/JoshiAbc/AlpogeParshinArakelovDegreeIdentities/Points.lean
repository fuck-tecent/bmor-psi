import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs

open AlgebraicGeometry CategoryTheory

namespace ArakDeg

noncomputable section

section Coord

variable {E K : Type} [Field E] [Field K] [Algebra E K]

/-- the set of elements whose differential is a multiple of `D t` contains `E(t)` -/
theorem coord_D_mem_span_of_mem (t : K) {x : K} (hx : x ∈ IntermediateField.adjoin E {t}) :
    KaehlerDifferential.D E K x ∈ K ∙ KaehlerDifferential.D E K t := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.mem_span_singleton_self _
  | algebraMap x => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h1 =>
    rw [Derivation.leibniz_inv]
    exact Submodule.smul_mem _ _ h1
  | mul x y _ _ h1 h2 =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)

theorem coord_span_of_algebraic [CharZero E] (t : K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) K) (ω : KaehlerDifferential E K) :
    ω ∈ K ∙ KaehlerDifferential.D E K t := by
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : Algebra.IsSeparable F K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_isSeparable F K
  have h0 : KaehlerDifferential.map E F K K ω = 0 := Subsingleton.elim _ _
  obtain ⟨u, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map E F K ω).mp h0
  clear h0
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul k w =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ _ ?_
    have hw : w ∈ Submodule.span F (Set.range (KaehlerDifferential.D E F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, rfl⟩ := hw
      rw [KaehlerDifferential.map_D]
      exact coord_D_mem_span_of_mem t y.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a w _ hw =>
      rw [LinearMap.map_smul]
      exact Submodule.smul_of_tower_mem _ a hw

/-- in a function field of transcendence degree one, `K` is finite over `E(t)` for every
transcendental `t` -/
theorem coord_finite (hK : PluriRank.FFHyp E K) (t : K) (ht : Transcendental E t) :
    FiniteDimensional (IntermediateField.adjoin E {t}) K := by
  obtain ⟨t0, ht0, -, hfin⟩ := hK.sep
  have alg0 : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range fun _ : Unit => t0)) K := by
    rw [Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin E {t0}) (IntermediateField.adjoin E {t0}) K
  have hb0 : IsTranscendenceBasis E (fun _ : Unit => t0) :=
    (algebraicIndependent_unique_type_iff.mpr ht0).isTranscendenceBasis_iff_isAlgebraic.mpr alg0
  have htr := hb0.cardinalMk_eq_trdeg
  have hb : IsTranscendenceBasis E (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      htr.symm.le
  have alg := hb.isAlgebraic_field
  rw [Set.range_const] at alg
  set F := IntermediateField.adjoin E {t}
  have hint : IsIntegral F t0 := (alg.isAlgebraic t0).isIntegral
  have hF1 : FiniteDimensional F (IntermediateField.adjoin F {t0}) :=
    IntermediateField.adjoin.finiteDimensional hint
  set L := IntermediateField.adjoin F {t0}
  have hle : IntermediateField.adjoin E {t0} ≤ L.restrictScalars E := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin F {t0} (Set.mem_singleton t0)
  let : Algebra (IntermediateField.adjoin E {t0}) L :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin E {t0}) L K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite L K := Module.Finite.of_restrictScalars_finite (IntermediateField.adjoin E {t0}) L K
  exact Module.Finite.trans L K

end Coord

/-- in a function field of one variable (char 0), every transcendental element is a separating
coordinate: `K` is finite over `E(t)` and `dt` spans the differentials. -/
theorem coord_of_transcendental {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    (hK : PluriRank.FFHyp E K) (t : K) (ht : Transcendental E t) :
    FiniteDimensional (IntermediateField.adjoin E {t}) K ∧ KaehlerDifferential.D E K t ≠ 0 ∧
      ∀ ω : KaehlerDifferential E K, ∃ c : K, ω = c • KaehlerDifferential.D E K t := by
  have hfin := coord_finite hK t ht
  have hspan := coord_span_of_algebraic t (Algebra.IsAlgebraic.of_finite (IntermediateField.adjoin E {t}) K)
  refine ⟨hfin, ?_, fun ω => ?_⟩
  · intro h0
    obtain ⟨t0, -, hD0, -⟩ := hK.sep
    have := hspan (KaehlerDifferential.D E K t0)
    rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    exact hD0 this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ω)
    exact ⟨c, hc.symm⟩

section Points

variable {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]

omit [IsIntegral C] in
theorem pts_germ_top (p : Spec (.of ℂ) ⟶ C) :
    C.presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo p =
      p.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := by
  rw [Scheme.germ_stalkClosedPointTo p ⊤ trivial]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op, eqToHom_map]
  rfl

omit [IsIntegral C] in
theorem pts_comp (q : C ⟶ Spec (.of E)) (σ : E →+* ℂ) (p : Spec (.of ℂ) ⟶ C)
    (hp : p ≫ q = Spec.map (CommRingCat.ofHom σ)) (e : E) :
    Scheme.stalkClosedPointTo p (C.presheaf.germ ⊤ _ trivial
      (q.appTop ((Scheme.ΓSpecIso (.of E)).inv e))) = σ e := by
  have h1 := congrArg (fun f => (Scheme.ΓSpecIso (.of E)).inv ≫ Scheme.Hom.appTop f ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom) hp
  simp only [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc] at h1
  rw [show σ e = (CommRingCat.ofHom σ) e from rfl, ← h1]
  simp only [Scheme.Hom.comp_appTop, Category.assoc, ← pts_germ_top]
  rfl

theorem pts_isGeneric [Algebra E C.functionField] (q : C ⟶ Spec (.of E)) (σ : E →+* ℂ)
    (hA : ∀ e, algebraMap E C.functionField e =
      C.presheaf.germ ⊤ (genericPoint C) trivial (q.appTop ((Scheme.ΓSpecIso (.of E)).inv e)))
    (t : C.functionField)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField)
    (T : ℂ) (hT : ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0)
    (p : Spec (.of ℂ) ⟶ C) (hp : p ≫ q = Spec.map (CommRingCat.ofHom σ)) (hv : HV p t T) :
    p (IsLocalRing.closedPoint ℂ) = genericPoint C := by
  obtain ⟨a, hat, haT⟩ := hv
  let φ := (Scheme.stalkClosedPointTo p).hom
  let ι := algebraMap (C.presheaf.stalk (p (IsLocalRing.closedPoint ℂ))) C.functionField
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let β := (C.presheaf.germ ⊤ (p (IsLocalRing.closedPoint ℂ)) trivial).hom.comp
    (q.appTop.hom.comp (Scheme.ΓSpecIso (.of E)).inv.hom)
  have hφβ : φ.comp β = σ := RingHom.ext (pts_comp q σ p hp)
  have hιβ : ι.comp β = algebraMap E C.functionField := by
    ext e
    rw [hA]
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := C) (U := ⊤) trivial _
  have hunit : ∀ g : Polynomial E, g ≠ 0 → IsUnit (g.eval₂ β a) := by
    intro g hg
    apply isUnit_of_map_unit φ
    rw [Polynomial.hom_eval₂, hφβ]
    change IsUnit (Polynomial.eval₂ σ (Scheme.stalkClosedPointTo p a) g)
    rw [haT, ← Polynomial.eval_map]
    exact (hT g hg).isUnit
  have hιg : ∀ g : Polynomial E, ι (g.eval₂ β a) = Polynomial.aeval t g := by
    intro g
    rw [Polynomial.hom_eval₂, hιβ, Polynomial.aeval_def]
    congr 1
  have hF : ∀ y ∈ IntermediateField.adjoin E {t}, y ∈ ι.range := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E y).mp hy
    by_cases hs : s = 0
    · exact ⟨0, by simp [hs]⟩
    · obtain ⟨u, hu⟩ := hunit s hs
      refine ⟨r.eval₂ β a * ↑u⁻¹, ?_⟩
      rw [map_mul, hιg, div_eq_mul_inv, ← hιg s, ← hu]
      congr 1
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hfield : ∀ b : C.presheaf.stalk (p (IsLocalRing.closedPoint ℂ)), b ≠ 0 → IsUnit b := by
    intro b hb
    let A : Subalgebra (IntermediateField.adjoin E {t}) C.functionField :=
      { ι.range.toSubsemiring with algebraMap_mem' := fun c => hF c c.2 }
    have hbA : ι b ∈ A := ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := A.inv_mem_of_algebraic (x := ⟨ι b, hbA⟩) (hK.isAlgebraic _)
    refine IsUnit.of_mul_eq_one (a := b) c (hι ?_)
    rw [map_mul, map_one]
    rw [hc]
    exact mul_inv_cancel₀ (by intro h; apply hb; apply hι; rw [h, map_zero])
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p (IsLocalRing.closedPoint ℂ))) isOpen_univ
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have hη : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr ⟨_, trivial, hxU⟩
  have h1 : hU.primeIdealOf ⟨_, hxU⟩ = hU.primeIdealOf ⟨_, hη⟩ := by
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    refine le_antisymm (fun s hs => ?_) bot_le
    have hnot : ¬ IsUnit (C.presheaf.germ U _ hxU s) := fun hu =>
      ((hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hxU⟩ s).mp
        ((C.mem_basicOpen s _ hxU).mpr hu)) hs
    have h0 : C.presheaf.germ U _ hxU s = 0 := by
      by_contra h
      exact hnot (hfield (C.presheaf.germ U _ hxU s) h)
    have : s = 0 := germ_injective_of_isIntegral C _ hxU (by rw [h0, map_zero])
    rw [this]
    exact zero_mem _
  have := congrArg hU.fromSpec h1
  rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this

/-- the point of `C` over `Spec ℂ` attached to an embedding of the function field -/
def ptsPt (τ : C.functionField →+* ℂ) : Spec (.of ℂ) ⟶ C :=
  (SpecToEquivOfLocalRing C (.of ℂ)).symm
    ⟨genericPoint C, (CommRingCat.ofHom τ : C.presheaf.stalk (genericPoint C) ⟶ .of ℂ),
      ⟨fun a ha => isUnit_iff_ne_zero.mpr (fun h => by
        rw [h] at ha
        simp at ha)⟩⟩

theorem ptsPt_eq_iff (τ : C.functionField →+* ℂ) (p : Spec (.of ℂ) ⟶ C) :
    p = ptsPt τ ↔ ∃ h₁ : p (IsLocalRing.closedPoint ℂ) = genericPoint C,
      Scheme.stalkClosedPointTo p =
        (C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom ≫ CommRingCat.ofHom τ := by
  rw [ptsPt, Equiv.eq_symm_apply, SpecToEquivOfLocalRing_eq_iff]
  rfl

theorem pts_hv_iff (τ : C.functionField →+* ℂ) (p : Spec (.of ℂ) ⟶ C)
    (h₁ : p (IsLocalRing.closedPoint ℂ) = genericPoint C)
    (h₂ : Scheme.stalkClosedPointTo p =
        (C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom ≫ CommRingCat.ofHom τ)
    (f : C.functionField) (z : ℂ) : HV p f z ↔ τ f = z := by
  have hι : ∀ a, algebraMap _ C.functionField a =
      (C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom a := fun a => rfl
  have hφ : ∀ a, Scheme.stalkClosedPointTo p a =
      τ ((C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom a) := fun a => by
    rw [h₂]
    rfl
  constructor
  · rintro ⟨a, ha, hz⟩
    rw [← hz, hφ, ← hι, ha]
  · intro h
    refine ⟨(C.presheaf.stalkCongr (Inseparable.of_eq h₁)).inv f, ?_, ?_⟩
    · rw [hι, Iso.inv_hom_id_apply]
    · rw [hφ, Iso.inv_hom_id_apply, h]

theorem pts_comp_iff [Algebra E C.functionField] (q : C ⟶ Spec (.of E)) (σ : E →+* ℂ)
    (hA : ∀ e, algebraMap E C.functionField e =
      C.presheaf.germ ⊤ (genericPoint C) trivial (q.appTop ((Scheme.ΓSpecIso (.of E)).inv e)))
    (τ : C.functionField →+* ℂ) (p : Spec (.of ℂ) ⟶ C)
    (h₁ : p (IsLocalRing.closedPoint ℂ) = genericPoint C)
    (h₂ : Scheme.stalkClosedPointTo p =
        (C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom ≫ CommRingCat.ofHom τ) :
    p ≫ q = Spec.map (CommRingCat.ofHom σ) ↔ τ.comp (algebraMap E C.functionField) = σ := by
  have key : ∀ e, ((Scheme.ΓSpecIso (.of E)).inv ≫ (p ≫ q).appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom) e = τ (algebraMap E C.functionField e) := by
    intro e
    rw [hA, Scheme.Hom.comp_appTop, Category.assoc, ← pts_germ_top, h₂]
    have hg := C.presheaf.germ_stalkSpecializes (U := ⊤) (y := p (IsLocalRing.closedPoint ℂ))
      trivial ((genericPoint_spec C).specializes trivial)
    rw [← hg]
    rfl
  constructor
  · intro hp
    ext e
    rw [RingHom.comp_apply, ← key]
    simp only [hp, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  · intro h
    apply ext_of_isAffine
    rw [← cancel_epi (Scheme.ΓSpecIso (.of E)).inv, ← cancel_mono (Scheme.ΓSpecIso (.of ℂ)).hom]
    simp only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    ext e
    rw [key, ← RingHom.comp_apply, h]
    rfl

end Points

/-- over a value `T` transcendental over `σ(E)`, the complex points with `t = T` are exactly the
embeddings of the function field (they all lie over the generic point). -/
theorem points_generic {E : Type} [Field E] (C : Scheme.{0}) [IsIntegral C] (q : C ⟶ Spec (.of E))
    (σ : E →+* ℂ) (t : C.functionField) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField →
    ∀ T : ℂ, (∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0) →
    ∃ e : {p : Spec (.of ℂ) ⟶ C // p ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p t T} ≃
        {τ : C.functionField →+* ℂ // τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T},
      ∀ p f z, HV p.1 f z ↔ (e p).1 f = z := by
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  intro halg T hT
  have hA : ∀ e, algebraMap E C.functionField e =
      C.presheaf.germ ⊤ (genericPoint C) trivial (q.appTop ((Scheme.ΓSpecIso (.of E)).inv e)) :=
    fun _ => rfl
  have hpt : ∀ τ : C.functionField →+* ℂ, ∃ h₁ : ptsPt τ (IsLocalRing.closedPoint ℂ) = genericPoint C,
      Scheme.stalkClosedPointTo (ptsPt τ) =
        (C.presheaf.stalkCongr (Inseparable.of_eq h₁)).hom ≫ CommRingCat.ofHom τ :=
    fun τ => (ptsPt_eq_iff τ (ptsPt τ)).mp rfl
  let F : {τ : C.functionField →+* ℂ // τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T} →
      {p : Spec (.of ℂ) ⟶ C // p ≫ q = Spec.map (CommRingCat.ofHom σ) ∧ HV p t T} :=
    fun τ => ⟨ptsPt τ.1, by
      obtain ⟨h₁, h₂⟩ := hpt τ.1
      exact ⟨(pts_comp_iff q σ hA τ.1 _ h₁ h₂).mpr τ.2.1,
        (pts_hv_iff τ.1 _ h₁ h₂ t T).mpr τ.2.2⟩⟩
  have hFinj : Function.Injective F := by
    intro τ₁ τ₂ h
    have h' : ptsPt τ₁.1 = ptsPt τ₂.1 := congrArg Subtype.val h
    obtain ⟨h₁, h₂⟩ := hpt τ₁.1
    obtain ⟨k₁, k₂⟩ := hpt τ₂.1
    apply Subtype.ext
    ext f
    have e1 := (pts_hv_iff τ₁.1 _ h₁ h₂ f (τ₁.1 f)).mpr rfl
    rw [h'] at e1
    exact ((pts_hv_iff τ₂.1 _ k₁ k₂ f (τ₁.1 f)).mp e1).symm
  have hFsurj : Function.Surjective F := by
    rintro ⟨p, hp, hv⟩
    have hx := pts_isGeneric q σ hA t halg T hT p hp hv
    let τ : C.functionField →+* ℂ :=
      ((C.presheaf.stalkCongr (Inseparable.of_eq hx)).inv ≫ Scheme.stalkClosedPointTo p).hom
    have h₂ : Scheme.stalkClosedPointTo p =
        (C.presheaf.stalkCongr (Inseparable.of_eq hx)).hom ≫ CommRingCat.ofHom τ := by
      ext a
      change _ = Scheme.stalkClosedPointTo p ((C.presheaf.stalkCongr (Inseparable.of_eq hx)).inv
        ((C.presheaf.stalkCongr (Inseparable.of_eq hx)).hom a))
      rw [Iso.hom_inv_id_apply]
    refine ⟨⟨τ, (pts_comp_iff q σ hA τ p hx h₂).mp hp, (pts_hv_iff τ p hx h₂ t T).mp hv⟩, ?_⟩
    apply Subtype.ext
    exact ((ptsPt_eq_iff τ p).mpr ⟨hx, h₂⟩).symm
  refine ⟨(Equiv.ofBijective F ⟨hFinj, hFsurj⟩).symm, fun p f z => ?_⟩
  set τ := (Equiv.ofBijective F ⟨hFinj, hFsurj⟩).symm p
  have hp : p = F τ := ((Equiv.ofBijective F ⟨hFinj, hFsurj⟩).apply_symm_apply p).symm
  obtain ⟨h₁, h₂⟩ := hpt τ.1
  rw [hp]
  exact pts_hv_iff τ.1 _ h₁ h₂ f z

end

end ArakDeg

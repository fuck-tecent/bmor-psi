import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsValuative
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsStalkDiff
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsChartUnit
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsCurve
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.SectionsChartSections

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4a at 47fa4090b. -/

open AlgebraicGeometry CategoryTheory


namespace PsiFibrePluriRankB4a

open PsiFibrePluriRank CategoryTheory.Limits

noncomputable section

/-- Copied from MarkedReduction (GoodReduction.lean on main, by jixinwang99). -/
theorem valuation_at_etale_chart {A B : Type} [CommRing A] [IsPrincipalIdealRing A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] (g : A →+* B) (hg : g.Etale)
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let : Algebra A B := g.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp hg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.comap (algebraMap A B)
  have : q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime q)).out 5 2).mp
  rw [← h]
  exact Submodule.IsPrincipal.map_ringHom (algebraMap A (Localization.AtPrime q))
    (inferInstance : Submodule.IsPrincipal p)

theorem valuation_at_smooth_curve_chart {K B : Type} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K B
  exact valuation_at_etale_chart g.toRingHom hg q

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
  let : Field Γ(Spec (.of K), ⊤) := (eK.isField (Field.toIsField K)).toField
  let : Nonempty V := ⟨⟨x, hx⟩⟩
  let := (f.appLE ⊤ V hVU).hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(X, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mp hs
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have hval := valuation_at_smooth_curve_chart (K := Γ(Spec (.of K), ⊤)) q
  let := ((X.presheaf.germ V x hx).hom).toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x,hx⟩
  let e := IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  apply ValuationRing.iff_dvd_total.mpr
  refine ⟨fun a b => ?_⟩
  exact ((ValuationRing.iff_dvd_total.mp hval).total (e a) (e b)).imp
    (map_dvd_iff e).mp (map_dvd_iff e).mp

variable {C : Scheme.{0}} [IsIntegral C]

/-- the image of the local ring at `y` as a valuation subring of the function field -/
def stalkVS (y : C) (hv : ValuationRing (C.presheaf.stalk y)) : ValuationSubring C.functionField where
  toSubring := (algebraMap (C.presheaf.stalk y) C.functionField).range
  mem_or_inv_mem' x := by
    rcases ValuationRing.isInteger_or_isInteger (C.presheaf.stalk y) x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩

lemma mem_stalkVS (y : C) (hv : ValuationRing (C.presheaf.stalk y)) (x : C.functionField) :
    x ∈ stalkVS y hv ↔ x ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range := Iff.rfl

/-- every valuation subring containing `k` contains some local ring -/
theorem exists_stalk_le {k : Type} [Field k] (t : C ⟶ Spec (.of k)) [IsProper t]
    (R : ValuationSubring C.functionField)
    (hR : ∀ a : k, PsiFibreParshinGSFS.algE t a ∈ R) :
    ∃ y : C, ∀ x ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range, x ∈ R := by
  have sq : IsPullback (𝟙 C) t t (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    have : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
      rw [Algebra.algebraMap_self]; exact Spec.map_id _
    rw [this]; exact IsPullback.of_id_fst
  obtain ⟨y, hy⟩ := PsiFibreParshinGSFS.exists_center (A := k) t t (𝟙 C) sq R (fun a => hR a)
  refine ⟨y, ?_⟩
  rintro x ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq C.presheaf s
  obtain ⟨hgen, hmem⟩ := hy U hyU
  have h1 := PsiFibreParshinGSFS.stalk_algebraMap_germ U hgen y hyU a
  rw [h1]
  have h2 := hmem a
  exact h2

/-- local generator of differentials at a point (either some `D u` generates, or all vanish) -/
theorem local_gen_stalk {k : Type} [Field k] (t : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 t]
    (y : C) :
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∃ π ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range,
      ∀ u ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range,
        ∃ r ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range,
          KaehlerDifferential.D k C.functionField u = r • KaehlerDifferential.D k C.functionField π := by
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  let O := C.presheaf.stalk y
  let : Algebra k O :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ y trivial).hom.toAlgebra
  have : IsScalarTower k O C.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change _ = algebraMap O C.functionField (C.presheaf.germ ⊤ y trivial
      (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom a))
    rw [PsiFibreParshinGSFS.stalk_algebraMap_germ ⊤ trivial y trivial]
    rfl
  obtain ⟨ω, hω⟩ := PsiFibreParshinGSFS.stalk_omega_span1 t y (fun _ => rfl)
  let Φ := KaehlerDifferential.map k k O C.functionField
  have hΦ : ∀ s : O, Φ (KaehlerDifferential.D k O s) =
      KaehlerDifferential.D k C.functionField (algebraMap O C.functionField s) :=
    fun s => KaehlerDifferential.map_D k k O C.functionField s
  choose a ha using fun s : O => hω (KaehlerDifferential.D k O s)
  by_cases hu : ∃ s₀ : O, IsUnit (a s₀)
  · obtain ⟨s₀, hs₀⟩ := hu
    refine ⟨algebraMap O _ s₀, ⟨s₀, rfl⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine ⟨algebraMap O _ (a s * hs₀.unit⁻¹), ⟨_, rfl⟩, ?_⟩
    have hk : a s • ω = (a s * hs₀.unit⁻¹) • (a s₀ • ω) := by
      rw [smul_smul, mul_assoc]
      congr 2
      exact (IsUnit.val_inv_mul hs₀).symm ▸ (mul_one _).symm
    rw [← hΦ, ← hΦ, ha s, ha s₀, hk, LinearMap.map_smul, algebraMap_smul]
  · simp only [not_exists] at hu
    have hall : ∀ z ∈ Submodule.span O (Set.range (KaehlerDifferential.D k O)),
        ∃ b ∈ IsLocalRing.maximalIdeal O, z = b • ω := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        exact ⟨a s, (IsLocalRing.mem_maximalIdeal _).mpr (hu s), ha s⟩
      | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨b, hb, rfl⟩ := hx
        obtain ⟨b', hb', rfl⟩ := hy
        exact ⟨b + b', Ideal.add_mem _ hb hb', by rw [add_smul]⟩
      | smul c x _ hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        exact ⟨c * b, Ideal.mul_mem_left _ c hb, by rw [smul_smul]⟩
    have hω0 : ω = 0 := by
      obtain ⟨b, hb, hbω⟩ := hall ω (by
        rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top)
      have hunit : IsUnit (1 - b) := by
        exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits b
          ((IsLocalRing.mem_maximalIdeal b).mp hb)
      have h1 : (1 - b) • ω = 0 := by rw [sub_smul, one_smul, ← hbω, sub_self]
      have h2 := congrArg (fun z => ((hunit.unit⁻¹ : Oˣ) : O) • z) h1
      simp only [smul_smul, smul_zero, IsUnit.val_inv_mul, one_smul] at h2
      exact h2
    refine ⟨0, ⟨0, map_zero _⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine ⟨0, ⟨0, map_zero _⟩, ?_⟩
    rw [← hΦ, ha s, hω0, smul_zero, map_zero, zero_smul]

section Assemble

variable {k : Type} [Field k] (t : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 t] [IsProper t]

theorem pluri_eq (m : ℕ) :
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    regPluri k C m = ffPluri k C.functionField m := by
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  apply le_antisymm
  · refine le_iInf₂ fun R hR => ?_
    obtain ⟨y, hy⟩ := exists_stalk_le t R (fun a => hR a)
    refine (iInf_le _ y).trans (Submodule.span_mono ?_)
    rintro ω ⟨c, hc, u, hu, rfl⟩
    exact ⟨c, hy c hc, u, fun j => hy _ (hu j), rfl⟩
  · refine le_iInf fun y => ?_
    have hk : ∀ a : k, algebraMap k C.functionField a ∈ stalkVS y (curve_stalk_valuation t y) :=
      fun a => PsiFibreParshinGSFS.germ_mem_stalkRange ⊤ trivial y trivial
        (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom a)
    exact iInf₂_le (stalkVS y (curve_stalk_valuation t y)) hk

theorem local_gen_R :
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∀ R : ValuationSubring C.functionField, (∀ a : k, algebraMap k C.functionField a ∈ R) → R ≠ ⊤ →
      ∃ π ∈ R, ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k C.functionField u =
        r • KaehlerDifferential.D k C.functionField π := by
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  intro R hR hRtop
  obtain ⟨y, hy⟩ := exists_stalk_le t R (fun a => hR a)
  have hv := curve_stalk_valuation t y
  have : LocallyOfFiniteType t := inferInstance
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian t
  let V := stalkVS y hv
  let f : C.presheaf.stalk y →+* V :=
    { toFun := fun s => ⟨algebraMap _ C.functionField s, s, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hf : Function.Surjective f := by
    rintro ⟨_, s, rfl⟩
    exact ⟨s, rfl⟩
  have : IsPrincipalIdealRing V := IsPrincipalIdealRing.of_surjective f hf
  have hVR : V = R := ValuationSubring.eq_of_le_of_ne_top (A := V) (fun x hx => hy x hx) hRtop
  obtain ⟨π, hπ, hgen⟩ := local_gen_stalk t y
  refine ⟨π, hVR ▸ hπ, fun u hu => ?_⟩
  have hu' : u ∈ V := hVR ▸ hu
  obtain ⟨r, hr, hr'⟩ := hgen u ((mem_stalkVS y hv u).mp hu')
  exact ⟨r, hVR ▸ hr, hr'⟩

end Assemble

theorem transcendental_of_D {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] (τ : K)
    (h : KaehlerDifferential.D k K τ ≠ 0) : Transcendental k τ := by
  intro halg
  apply h
  have hint : IsIntegral k τ := halg.isIntegral
  have hsep : (minpoly k τ).Separable := (minpoly.irreducible hint).separable
  have h0 := (KaehlerDifferential.D k K).map_aeval (minpoly k τ) τ
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval k τ))

theorem sep_part {k : Type} [Field k] [NumberField k] (t : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 t] :
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∃ τ : C.functionField, Transcendental k τ ∧ KaehlerDifferential.D k C.functionField τ ≠ 0 ∧
      FiniteDimensional (IntermediateField.adjoin k {τ}) C.functionField := by
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  obtain ⟨φ, hD, -, hfin⟩ := PsiFibreParshinGSFS.exists_good_ratFunc t
  refine ⟨φ RatFunc.X, transcendental_of_D _ hD, hD, ?_⟩
  let L := IntermediateField.adjoin k {φ RatFunc.X}
  have : CharZero C.functionField :=
    charZero_of_injective_algebraMap (algebraMap k C.functionField).injective
  have : IsScalarTower ℚ k C.functionField := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ C.functionField), eq_ratCast (algebraMap ℚ k), map_ratCast]
  have hmem : ∀ f, φ f ∈ L := by
    let S : Subfield (RatFunc ℚ) := L.toSubfield.comap φ
    have hX : RatFunc.X ∈ S := IntermediateField.mem_adjoin_simple_self k _
    have hS : ∀ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p ∈ S := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        rw [RatFunc.algebraMap_C, RatFunc.C, eq_ratCast]
        exact SubfieldClass.ratCast_mem S a
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a h =>
        rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
        exact mul_mem h hX
    intro f
    have hf : f ∈ S := by
      rw [← RatFunc.num_div_denom f]
      exact div_mem (hS _) (hS _)
    exact hf
  let : Algebra (RatFunc ℚ) C.functionField := φ.toAlgebra
  let : Algebra (RatFunc ℚ) L := (φ.codRestrict L hmem).toAlgebra
  have : IsScalarTower (RatFunc ℚ) L C.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite (RatFunc ℚ) L C.functionField

open scoped TensorProduct in
/-- a finite extension `L` with `L ⊗ L` a domain is trivial -/
theorem finrank_eq_one_of_tensor_domain {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] (h : IsDomain (L ⊗[k] L)) : Module.finrank k L = 1 := by
  have hfield : IsField (L ⊗[k] L) :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap k (L ⊗[k] L)).injective).mp
      (Field.toIsField k)
  let m := Algebra.TensorProduct.lmul' (R := k) (S := L)
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    obtain ⟨w, hw⟩ := hfield.mul_inv_cancel hne
    have h1 : m (z * w) = 1 := by rw [hw, map_one]
    rw [map_mul, hz, zero_mul] at h1
    exact zero_ne_one h1
  have hle := LinearMap.finrank_le_finrank_of_injective (f := m.toLinearMap) hinj
  rw [Module.finrank_tensorProduct] at hle
  have hpos : 0 < Module.finrank k L := Module.finrank_pos
  nlinarith

open scoped TensorProduct in
theorem const_part {k : Type} [Field k] (t : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 t]
    [GeometricallyIntegral t] :
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∀ x : C.functionField, IsIntegral k x → x ∈ (algebraMap k C.functionField).range := by
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫
      C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  intro x hx
  -- x lies in every local ring
  have hxy : ∀ y : C, x ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range := by
    intro y
    let V := stalkVS y (curve_stalk_valuation t y)
    have hk : ∀ a : k, algebraMap k C.functionField a ∈ V := fun a =>
      PsiFibreParshinGSFS.germ_mem_stalkRange ⊤ trivial y trivial
        (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom a)
    let : Algebra k V := ((algebraMap k C.functionField).codRestrict V hk).toAlgebra
    have : IsScalarTower k V C.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hxV : IsIntegral V x := hx.tower_top
    obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxV
    rw [← hv]
    exact v.2
  -- an affine open and a section b₀ with germ x
  obtain ⟨U, hU, hgU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint C) trivial
  obtain ⟨b₀, hb₀⟩ :=
    PsiFibreParshinGSFS.cs_exists_section_of_forall_stalk U hU hgU x (fun y _ => hxy y)
  have hUt : U ≤ t ⁻¹ᵁ ⊤ := by simp
  let : Algebra k Γ(C, U) := ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appLE ⊤ U hUt).hom.toAlgebra
  let φB : Γ(C, U) →ₐ[k] C.functionField :=
    { (C.presheaf.germ U (genericPoint C) hgU).hom with
      commutes' := fun a => by
        change ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appLE ⊤ U hUt ≫
          C.presheaf.germ U (genericPoint C) hgU).hom a =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom a
        rw [PsiFibreParshinPointwiseHelper.appLE_top_germ_eq t U hUt hgU] }
  have hφB : Function.Injective φB := germ_injective_of_isIntegral C (genericPoint C) hgU
  have hroot : Polynomial.aeval b₀ (minpoly k x) = 0 := by
    apply hφB
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    change Polynomial.aeval ((C.presheaf.germ U (genericPoint C) hgU).hom b₀) (minpoly k x) = 0
    rw [hb₀, minpoly.aeval]
  let L := IntermediateField.adjoin k {x}
  have : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional hx
  have : Nonempty U := ⟨⟨_, hgU⟩⟩
  let σ : L →ₐ[k] Γ(C, U) := (AdjoinRoot.liftAlgHom (minpoly k x) (Algebra.ofId k Γ(C, U)) b₀
      (by rw [Polynomial.aeval_def] at hroot; exact hroot)).comp
    (IntermediateField.adjoinRootEquivAdjoin k hx).symm.toAlgHom
  have hσ : Function.Injective σ := σ.toRingHom.injective
  -- the base change of C to L
  let fL : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsIntegral (pullback t fL) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd t fL)
  have H : IsPullback (pullback.fst t fL) (pullback.snd t fL) t fL := IsPullback.of_hasPullback t fL
  have hUST : (⊤ : (Spec (.of L)).Opens) ≤ fL ⁻¹ᵁ ⊤ := by simp
  let UY := pullback.fst t fL ⁻¹ᵁ U ⊓ pullback.snd t fL ⁻¹ᵁ ⊤
  have hiso := isIso_pushoutSection_of_isAffineOpen H hUST hUt (UY := UY) rfl
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hpush := (isIso_pushoutSection_iff H hUST hUt (UY := UY) rfl).mp hiso
  have hpush' : IsPushout (CommRingCat.ofHom (algebraMap k Γ(C, U)))
      (CommRingCat.ofHom (algebraMap k L))
      ((pullback.fst t fL).appLE U UY (by simp [UY]))
      ((Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd t fL).appLE ⊤ UY (by simp [UY])) := by
    refine IsPushout.of_iso hpush (Scheme.ΓSpecIso (.of k)) (Iso.refl _) (Scheme.ΓSpecIso (.of L))
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      change _ = (Scheme.ΓSpecIso (.of k)).hom ≫ ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appLE ⊤ U hUt)
      rw [Iso.hom_inv_id_assoc]
    · have e : fL.appLE ⊤ ⊤ hUST = fL.appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      rw [e, Scheme.ΓSpecIso_naturality]
    · simp
    · simp
  let hp := (CommRingCat.isPushout_tensorProduct k L Γ(C, U)).flip
  let iso : CommRingCat.of (L ⊗[k] Γ(C, U)) ≅ Γ(pullback t fL, UY) :=
    hp.isoPushout.trans hpush'.isoPushout.symm
  -- UY is nonempty
  have : Surjective fL := ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  obtain ⟨p, hp0⟩ := (pullback.fst t fL).surjective (genericPoint C)
  have : Nonempty UY := ⟨⟨p, by
    change p ∈ pullback.fst t fL ⁻¹ᵁ U ∧ p ∈ pullback.snd t fL ⁻¹ᵁ ⊤
    refine ⟨?_, trivial⟩
    change (pullback.fst t fL) p ∈ U
    rw [hp0]; exact hgU⟩⟩
  have hdom1 : IsDomain (L ⊗[k] Γ(C, U)) :=
    Function.Injective.isDomain iso.commRingCatIsoToRingEquiv.toRingHom
      iso.commRingCatIsoToRingEquiv.injective
  let ψ := Algebra.TensorProduct.map (AlgHom.id k L) σ
  have hψ : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) σ.toLinearMap hσ
  have hdom2 : IsDomain (L ⊗[k] L) := Function.Injective.isDomain ψ.toRingHom hψ
  have h1 := finrank_eq_one_of_tensor_domain hdom2
  have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self k x
  rw [hbot, IntermediateField.mem_bot] at hxL
  exact hxL

end

end PsiFibrePluriRankB4a

namespace PsiFibrePluriRank

open PsiFibrePluriRankB4a

theorem B4a_toFF (k : Type) [Field k] [NumberField k]
    (C : Scheme.{0}) (t : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t] :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    FFHyp k C.functionField ∧ ∀ m, 0 < m → regPluri k C m = ffPluri k C.functionField m := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra k C.functionField := (((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  exact ⟨⟨sep_part t, const_part t, local_gen_R t⟩, fun m _ => pluri_eq t m⟩

end PsiFibrePluriRank

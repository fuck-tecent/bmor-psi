import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Transcendental at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open KaehlerDifferential

noncomputable section

/-- In characteristic zero, a field extension with vanishing Kähler differentials is algebraic. -/
theorem isAlgebraic_of_subsingleton {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F]
    (h : Subsingleton Ω[K⁄F]) : Algebra.IsAlgebraic F K := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  by_contra hna
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  have hne : s.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    subst he
    apply hna
    have h1 : Algebra.IsAlgebraic
        (IntermediateField.adjoin F (Set.range ((↑) : (∅ : Set K) → K))) K :=
      hs.isAlgebraic_field
    have h2 : IntermediateField.adjoin F (Set.range ((↑) : (∅ : Set K) → K)) = ⊥ := by
      simp
    rw [h2] at h1
    exact Algebra.IsAlgebraic.trans F (⊥ : IntermediateField F K) K
  obtain ⟨y, hy⟩ := hne
  let x : s → K := Subtype.val
  have hx : AlgebraicIndependent F x := hs.1
  set P := IntermediateField.adjoin F (Set.range x)
  have : Algebra.IsAlgebraic P K := hs.isAlgebraic_field
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_isSeparable P K
  let Φ := hx.aevalEquivField
  let R := MvPolynomial s F
  let : Algebra R P := (Φ.toRingHom.comp (algebraMap R (FractionRing R))).toAlgebra
  let Φ' : FractionRing R ≃ₐ[R] P :=
    { Φ.toRingEquiv with commutes' := fun _ => rfl }
  have : IsLocalization (nonZeroDivisors R) P :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) Φ'
  have : Algebra.FormallyEtale R P := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let : Algebra R K := ((algebraMap P K).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.comp R P K
  have : IsScalarTower F R K := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    show algebraMap F K c = algebraMap P K (Φ (algebraMap R (FractionRing R) (algebraMap F R c)))
    rw [← IsScalarTower.algebraMap_apply F R (FractionRing R), AlgEquiv.commutes]
    rfl
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F R K
  let b := KaehlerDifferential.mvPolynomialBasis F s
  let ℓ : Ω[R⁄F] →ₗ[R] K := (Algebra.linearMap R K) ∘ₗ (b.coord ⟨y, hy⟩)
  let L : Ω[K⁄F] →ₗ[K] K := (ℓ.liftBaseChange K) ∘ₗ e.symm.toLinearMap
  have hxy : algebraMap R K (MvPolynomial.X ⟨y, hy⟩) = y := by
    show ((hx.aevalEquivField (algebraMap R (FractionRing R) (MvPolynomial.X ⟨y, hy⟩)) : K)) = y
    rw [hx.aevalEquivField_algebraMap_apply_coe]
    simp [x]
  have he : e ((1 : K) ⊗ₜ D F R (MvPolynomial.X ⟨y, hy⟩)) = D F K y := by
    show mapBaseChange F R K _ = _
    rw [mapBaseChange_tmul, one_smul, map_D, hxy]
  have hL : L (D F K y) = 1 := by
    rw [← he]
    show (ℓ.liftBaseChange K) (e.symm (e _)) = 1
    rw [LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
    simp only [ℓ, b, LinearMap.comp_apply, Module.Basis.coord_apply, Algebra.linearMap_apply]
    erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
    simp
  rw [Subsingleton.elim (D F K y) 0, map_zero] at hL
  exact zero_ne_one hL

/-- If `Ω[K⁄E]` is spanned by `D t`, then `K` is algebraic over `E⟮t⟯`. -/
theorem isAlgebraic_adjoin_of_span {E K : Type} [Field E] [Field K] [Algebra E K] [CharZero E]
    (t : K) (h : ∀ ω : Ω[K⁄E], ∃ c : K, ω = c • D E K t) :
    Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) K := by
  apply isAlgebraic_of_subsingleton
  constructor
  intro ω₁ ω₂
  have hzero : ∀ ω : Ω[K⁄IntermediateField.adjoin E {t}], ω = 0 := by
    intro ω
    obtain ⟨ω', rfl⟩ := KaehlerDifferential.map_surjective E (IntermediateField.adjoin E {t}) K ω
    obtain ⟨c, rfl⟩ := h ω'
    rw [map_smul]
    have : KaehlerDifferential.map E (IntermediateField.adjoin E {t}) K K (D E K t) = 0 := by
      rw [map_D, Algebra.algebraMap_self, RingHom.id_apply]
      exact (D (IntermediateField.adjoin E {t}) K).map_algebraMap
        ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
    rw [this, smul_zero]
  rw [hzero ω₁, hzero ω₂]

/-- Passing from `Ω[K⁄E]` to `Ω[K⁄ℚ]` for an algebraic base `E`. -/
theorem span_rat {E K : Type} [Field E] [Field K] [Algebra E K] [CharZero E]
    [Algebra.IsAlgebraic ℚ E] [CharZero K] [IsScalarTower ℚ E K]
    (t : K) (h : ∀ ω : Ω[K⁄E], ∃ c : K, ω = c • D E K t) :
    ∀ ω : Ω[K⁄ℚ], ∃ c : K, ω = c • D ℚ K t := by
  have : Algebra.FormallyEtale ℚ E := Algebra.FormallyEtale.of_isSeparable ℚ E
  have hinj : Function.Injective (KaehlerDifferential.map ℚ E K K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℚ E K x).1 hx
    have : Subsingleton (TensorProduct E K Ω[E⁄ℚ]) := inferInstance
    rw [Subsingleton.elim y 0, map_zero]
  intro ω
  obtain ⟨c, hc⟩ := h (KaehlerDifferential.map ℚ E K K ω)
  refine ⟨c, hinj ?_⟩
  rw [hc, map_smul, map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- A standard smooth algebra of relative dimension one: the differentials of the
fraction field are spanned by one element. -/
theorem omega_span_one {E S K : Type} [Field E] [CommRing S] [IsDomain S] [Field K]
    [Algebra E S] [Algebra S K] [Algebra E K] [IsScalarTower E S K] [IsFractionRing S K]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 E S] :
    ∃ ω₀ : Ω[K⁄E], ∀ ω : Ω[K⁄E], ∃ c : K, ω = c • ω₀ := by
  have : Algebra.IsStandardSmooth E S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have : Module.Free S Ω[S⁄E] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hrank : Module.rank S Ω[S⁄E] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := E) (S := S) 1
  let b := Module.Free.chooseBasis S Ω[S⁄E]
  have hcard := b.mk_eq_rank''
  rw [hrank, Cardinal.eq_one_iff_unique] at hcard
  obtain ⟨hsub, ⟨i₀⟩⟩ := hcard
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale E S K
  refine ⟨e ((1 : K) ⊗ₜ b i₀), fun ω => ?_⟩
  have hb : ∀ m : Ω[S⁄E], m = b.repr m i₀ • b i₀ := by
    intro m
    conv_lhs => rw [← b.sum_repr m]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => absurd (hsub.elim j i₀) hj)
      (fun h => absurd (Finset.mem_univ i₀) h)]
  have key : ∀ x : TensorProduct S K Ω[S⁄E], ∃ c : K, x = c • ((1 : K) ⊗ₜ b i₀) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul k m =>
      refine ⟨k * algebraMap S K (b.repr m i₀), ?_⟩
      conv_lhs => rw [hb m]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨c₁, rfl⟩ := hx
      obtain ⟨c₂, rfl⟩ := hy
      exact ⟨c₁ + c₂, by rw [add_smul]⟩
  obtain ⟨c, hc⟩ := key (e.symm ω)
  refine ⟨c, ?_⟩
  rw [← map_smul, ← hc, LinearEquiv.apply_symm_apply]

/-- A finite type algebra: its fraction field is finitely generated as a field. -/
theorem exists_finset_adjoin_eq_top {E S K : Type} [Field E] [CommRing S] [Field K]
    [Algebra E S] [Algebra S K] [Algebra E K] [IsScalarTower E S K] [IsFractionRing S K]
    [Algebra.FiniteType E S] :
    ∃ G : Finset K, IntermediateField.adjoin E (G : Set K) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra E S).FG)
  refine ⟨s.image (algebraMap S K), ?_⟩
  set Z := IntermediateField.adjoin E ((s.image (algebraMap S K) : Finset K) : Set K)
  have hS : ∀ x : S, algebraMap S K x ∈ Z := by
    intro x
    have : x ∈ (Z.toSubalgebra.comap (IsScalarTower.toAlgHom E S K)) := by
      have hle : Algebra.adjoin E (s : Set S) ≤ Z.toSubalgebra.comap (IsScalarTower.toAlgHom E S K) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        apply IntermediateField.subset_adjoin
        simp only [Finset.coe_image]
        exact Set.mem_image_of_mem _ hy
      exact hle (hs ▸ Algebra.mem_top)
    exact this
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective S z
  exact div_mem (hS x) (hS y)

/-- An element with nonzero differential is transcendental over `ℚ`. -/
theorem transcendental_of_D_ne_zero {E K : Type} [Field E] [Field K] [Algebra E K] [CharZero E]
    [CharZero K]
    [IsScalarTower ℚ E K] (t : K) (ht : D E K t ≠ 0) : Transcendental ℚ t := by
  intro halg
  apply ht
  have hint : IsIntegral ℚ t := halg.isIntegral
  have hsep : (minpoly ℚ t).Separable := (minpoly.irreducible hint).separable
  have h0 := (D ℚ K).map_aeval (minpoly ℚ t) t
  rw [minpoly.aeval, map_zero] at h0
  have hDt : D ℚ K t = 0 := by
    have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ t)
    exact (smul_eq_zero.1 h0.symm).resolve_left hne
  have := congrArg (KaehlerDifferential.map ℚ E K K) hDt
  rw [map_D, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

/-- **L3 (algebraic core).** -/
theorem exists_ratFunc_finite {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]
    (t : K) (ht : D E K t ≠ 0)
    (hspan : ∀ ω : Ω[K⁄E], ∃ c : K, ω = c • D E K t)
    (G : Finset K) (hG : IntermediateField.adjoin E (G : Set K) = ⊤) :
    ∃ φ : RatFunc ℚ →+* K, φ RatFunc.X = t ∧
      (letI := φ.toAlgebra; FiniteDimensional (RatFunc ℚ) K) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq (fun q => by
    rw [eq_ratCast, eq_ratCast, map_ratCast])
  have hspanQ := span_rat t hspan
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {t}) K :=
    isAlgebraic_adjoin_of_span t hspanQ
  have htr : Transcendental ℚ t := transcendental_of_D_ne_zero t ht
  have hinj : ∀ p : Polynomial ℚ, p ≠ 0 → Polynomial.eval₂ (algebraMap ℚ K) t p ≠ 0 := by
    intro p hp h0
    exact htr ⟨p, hp, h0⟩
  let φ : RatFunc ℚ →+* K := RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) t)
    (fun p hp => Submonoid.mem_comap.2
      (mem_nonZeroDivisors_of_ne_zero (hinj p (nonZeroDivisors.ne_zero hp))))
  have hφX : φ RatFunc.X = t := by
    rw [← RatFunc.algebraMap_X]
    simp [φ]
  refine ⟨φ, hφX, ?_⟩
  set Q₁ := IntermediateField.adjoin ℚ ({t} : Set K)
  -- `K` is finite over `ℚ⟮t⟯`
  let bE := Module.finBasis ℚ E
  let B : Set K := Set.range (fun i => algebraMap E K (bE i)) ∪ (G : Set K)
  have : Finite B := Set.Finite.to_subtype ((Set.finite_range _).union G.finite_toSet)
  set Z := IntermediateField.adjoin Q₁ B
  have hE : ∀ e : E, algebraMap E K e ∈ Z := by
    intro e
    rw [← bE.sum_repr e, map_sum]
    refine sum_mem (fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem Z _)
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩))
  let ZE : IntermediateField E K := Z.toSubfield.toIntermediateField hE
  have hZE : IntermediateField.adjoin E (G : Set K) ≤ ZE := by
    rw [IntermediateField.adjoin_le_iff]
    intro g hg
    show g ∈ Z
    exact IntermediateField.subset_adjoin _ _ (Or.inr hg)
  rw [hG] at hZE
  have hZ : Z = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact hZE (show z ∈ (⊤ : IntermediateField E K) from trivial)
  have hfinZ : FiniteDimensional Q₁ Z :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg.isAlgebraic x).isIntegral)
  have hfinQ : FiniteDimensional Q₁ K := by
    rw [hZ] at hfinZ
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  -- transfer along `φ`
  have hQφ : ∀ z ∈ Q₁, ∃ r, φ r = z := by
    let W : IntermediateField ℚ K := φ.fieldRange.toIntermediateField
      (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    have hle : Q₁ ≤ W := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨RatFunc.X, hφX⟩
    intro z hz
    exact hle hz
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Q₁) (M := K)
  let := φ.toAlgebra
  rw [FiniteDimensional, Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range s, Set.finite_range s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span Q₁ (Set.range s) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  choose r hr using fun i => hQφ (c i) (c i).2
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show φ (r i) * s i = c i • s i
  rw [hr i]
  rfl

end

end PsiFibreParshinGSFS

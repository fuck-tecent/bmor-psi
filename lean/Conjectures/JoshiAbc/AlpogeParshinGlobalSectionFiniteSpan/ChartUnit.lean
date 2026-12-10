import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Defs
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart.Base

namespace ParshinGSFS

open CategoryTheory AlgebraicGeometry MvPolynomial Module
open scoped TensorProduct

noncomputable section

section JacAlg

variable {A B κ : Type} [CommRing A] [CommRing B] [Algebra A B] [Field κ] [Algebra B κ] {n : ℕ}

lemma cc_range_le_span (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    LinearMap.range (P.toExtension.cotangentComplex.baseChange κ) ≤
      Submodule.span κ (Set.range fun i => (1 : κ) ⊗ₜ[B]
        P.toExtension.cotangentComplex
          (Algebra.Extension.Cotangent.mk ⟨P.relation i, P.relation_mem_ker i⟩)) := by
  set W := Submodule.span κ (Set.range fun i => (1 : κ) ⊗ₜ[B]
        P.toExtension.cotangentComplex
          (Algebra.Extension.Cotangent.mk ⟨P.relation i, P.relation_mem_ker i⟩))
  have hle : Ideal.span (Set.range P.relation) ≤ P.ker := P.span_range_relation_eq_ker.le
  have key : ∀ p (hp : p ∈ Ideal.span (Set.range P.relation)),
      (1 : κ) ⊗ₜ[B] P.toExtension.cotangentComplex
        (Algebra.Extension.Cotangent.mk ⟨p, hle hp⟩) ∈ W := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      have h0 : ∀ h, (Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨(0 : P.Ring), h⟩) = 0 :=
        fun h => by rw [← map_zero (Algebra.Extension.Cotangent.mk (P := P.toExtension))]; rfl
      rw [h0, map_zero, TensorProduct.tmul_zero]
      exact W.zero_mem
    | add x y hx hy ihx ihy =>
      have hadd : (Algebra.Extension.Cotangent.mk (P := P.toExtension)
          ⟨x + y, hle (Submodule.add_mem _ hx hy)⟩) =
          Algebra.Extension.Cotangent.mk ⟨x, hle hx⟩ + Algebra.Extension.Cotangent.mk ⟨y, hle hy⟩ := by
        rw [← map_add]; rfl
      rw [hadd, map_add, TensorProduct.tmul_add]
      exact W.add_mem ihx ihy
    | smul a x hx ihx =>
      have hsm : (Algebra.Extension.Cotangent.mk (P := P.toExtension)
          ⟨a • x, hle (Submodule.smul_mem _ a hx)⟩) =
          (show P.toExtension.Ring from a) • Algebra.Extension.Cotangent.mk ⟨x, hle hx⟩ := by
        rw [← map_smul]
        congr 1
      have hsm2 : (show P.toExtension.Ring from a) • Algebra.Extension.Cotangent.mk
          (P := P.toExtension) ⟨x, hle hx⟩ = (algebraMap P.toExtension.Ring B a) •
          Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨x, hle hx⟩ := rfl
      rw [hsm, hsm2, map_smul, TensorProduct.tmul_smul]
      have hsm3 : ∀ z : κ ⊗[B] P.toExtension.CotangentSpace,
          (algebraMap P.toExtension.Ring B a) • z =
            (algebraMap B κ (algebraMap P.toExtension.Ring B a)) • z :=
        fun z => (algebraMap_smul κ _ z).symm
      rw [hsm3]
      exact W.smul_mem _ ihx
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact W.zero_mem
  | tmul c m =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
    rw [LinearMap.baseChange_tmul]
    have hx' : x ∈ Ideal.span (Set.range P.relation) := P.span_range_relation_eq_ker ▸ hx
    have := W.smul_mem c (key x hx')
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    exact this
  | add x y hx hy => rw [map_add]; exact W.add_mem hx hy

/-- **Linear algebra core of the Jacobian criterion.** -/
theorem exists_jac_ne_zero (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))
    (hΩ : ∃ ω : κ ⊗[B] Ω[B⁄A], ∀ z, ∃ c : κ, z = c • ω) :
    ∃ j, algebraMap B κ (aeval P.val (jacP P.relation (X j))) ≠ 0 := by
  classical
  set Q := P.toExtension
  let f := Q.cotangentComplex.baseChange κ
  let g := Q.toKaehler.baseChange κ
  have hex : Function.Exact f g := by
    have := lTensor_exact κ Q.exact_cotangentComplex_toKaehler Q.toKaehler_surjective
    simpa [f, g, LinearMap.baseChange_eq_lTensor] using this
  have hsurj : Function.Surjective g := by
    have := LinearMap.lTensor_surjective κ Q.toKaehler_surjective
    simpa [g, LinearMap.baseChange_eq_lTensor] using this
  let bV : Basis (Fin (n + 1)) κ (κ ⊗[B] Q.CotangentSpace) := P.cotangentSpaceBasis.baseChange κ
  let v : Fin n → κ ⊗[B] Q.CotangentSpace := fun i => (1 : κ) ⊗ₜ[B]
        Q.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨P.relation i, P.relation_mem_ker i⟩)
  haveI : Module.Finite κ (κ ⊗[B] Q.CotangentSpace) := Module.Finite.of_basis bV
  have hrange : LinearMap.range f ≤ Submodule.span κ (Set.range v) := cc_range_le_span P
  have hfr : finrank κ (κ ⊗[B] Ω[B⁄A]) ≤ 1 := by
    obtain ⟨ω, hω⟩ := hΩ
    exact finrank_le_one ω fun w => by obtain ⟨c, hc⟩ := hω w; exact ⟨c, hc.symm⟩
  have hV : finrank κ (κ ⊗[B] Q.CotangentSpace) = n + 1 := by
    rw [finrank_eq_card_basis bV, Fintype.card_fin]
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
  have hq : finrank κ ((κ ⊗[B] Q.CotangentSpace) ⧸ LinearMap.ker g) ≤ 1 := by
    rw [(g.quotKerEquivOfSurjective hsurj).finrank_eq]; exact hfr
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
  have hn1 : n ≤ finrank κ (Submodule.span κ (Set.range v)) := by
    have h1 : n ≤ finrank κ (LinearMap.ker g) := by omega
    rw [hker] at h1
    exact h1.trans (Submodule.finrank_mono hrange)
  have hn2 : finrank κ (Submodule.span κ (Set.range v)) ≤ n := by
    have := finrank_range_le_card (R := κ) v
    rw [Fintype.card_fin] at this
    exact this
  have hli : LinearIndependent κ v := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact le_antisymm hn1 hn2
  have hne : ∃ j, bV j ∉ Submodule.span κ (Set.range v) := by
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span κ (Set.range bV) ≤ Submodule.span κ (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hcon j
    rw [bV.span_eq] at htop
    have := Submodule.finrank_mono htop
    rw [finrank_top, hV] at this
    omega
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, ?_⟩
  have hli2 : LinearIndependent κ (Fin.cons (bV j) v : Fin (n + 1) → _) :=
    linearIndependent_finCons.mpr ⟨hli, hj⟩
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) κ :=
    Matrix.of fun i k => bV.repr ((Fin.cons (bV j) v : Fin (n + 1) → _) i) k
  have hM : IsUnit M := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    have := hli2.map' bV.equivFun.toLinearMap bV.equivFun.ker
    convert this using 1
    funext i
    ext k
    rfl
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  let φ : MvPolynomial (Fin (n + 1)) A →+* κ :=
    (algebraMap B κ).comp (aeval P.val).toRingHom
  have hφ : algebraMap B κ (aeval P.val (jacP P.relation (X j))) = M.det := by
    change φ (jacP P.relation (X j)) = M.det
    rw [jacP, RingHom.map_det]
    congr 1
    ext i k
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero,
        M, Basis.repr_self, pderiv_X]
      by_cases h : k = j
      · subst h; simp [φ]
      · simp [φ, h, Pi.single_apply, Finsupp.single_apply, Ne.symm h]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, M, v,
        bV, Algebra.Extension.cotangentComplex_mk, Basis.baseChange_repr_tmul,
        Algebra.Generators.cotangentSpaceBasis_repr_one_tmul]
      rw [Algebra.smul_def, mul_one]
      erw [Algebra.Generators.cotangentSpaceBasis_repr_one_tmul]
      rfl
  rw [hφ]
  exact hdet

end JacAlg

section Span1

/-- One-generated modules. -/
def Span1 (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ ω : M, ∀ z : M, ∃ c : R, z = c • ω

lemma span1_of_equiv {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (h : Span1 R N) : Span1 R M := by
  obtain ⟨ω, hω⟩ := h
  refine ⟨e.symm ω, fun z => ?_⟩
  obtain ⟨c, hc⟩ := hω (e z)
  refine ⟨c, ?_⟩
  rw [← map_smul, ← hc, LinearEquiv.symm_apply_apply]

lemma span1_baseChange {R M : Type} (T : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing T] [Algebra R T] (h : Span1 R M) : Span1 T (T ⊗[R] M) := by
  obtain ⟨ω, hω⟩ := h
  refine ⟨(1 : T) ⊗ₜ ω, fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | tmul k m =>
    obtain ⟨c, rfl⟩ := hω m
    refine ⟨k * algebraMap R T c, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    obtain ⟨c₁, rfl⟩ := hx
    obtain ⟨c₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, by rw [add_smul]⟩

theorem omega_span1_of_etale {E S T : Type} [Field E] [CommRing S] [CommRing T]
    [Algebra E S] [Algebra S T] [Algebra E T] [IsScalarTower E S T] [Algebra.FormallyEtale S T]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 E S] [Nontrivial S] :
    Span1 T Ω[T⁄E] := by
  haveI : Algebra.IsStandardSmooth E S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  haveI : Module.Free S Ω[S⁄E] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hrank : Module.rank S Ω[S⁄E] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := E) (S := S) 1
  let b := Module.Free.chooseBasis S Ω[S⁄E]
  have hcard := b.mk_eq_rank''
  rw [hrank, Cardinal.eq_one_iff_unique] at hcard
  obtain ⟨hsub, ⟨i₀⟩⟩ := hcard
  have hS : Span1 S Ω[S⁄E] := by
    refine ⟨b i₀, fun m => ⟨b.repr m i₀, ?_⟩⟩
    conv_lhs => rw [← b.sum_repr m]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => absurd (hsub.elim j i₀) hj)
      (fun h => absurd (Finset.mem_univ i₀) h)]
  exact span1_of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale E S T).symm
    (span1_baseChange T hS)

end Span1

lemma appLE_germ_eq {E : Type} [Field E] {C : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) (W : C.Opens) (hW : W ≤ t ⁻¹ᵁ ⊤) (y : C) (hy : y ∈ W) :
    t.appLE ⊤ W hW ≫ C.presheaf.germ W y hy = t.appTop ≫ C.presheaf.germ ⊤ y trivial := by
  change t.app ⊤ ≫ C.presheaf.map (homOfLE hW).op ≫ C.presheaf.germ W y hy =
    t.app ⊤ ≫ C.presheaf.germ ⊤ y trivial
  rw [TopCat.Presheaf.germ_res]
  rfl

lemma germ_algebraMap_eq {C X : Scheme.{0}} [IsIntegral C] (i : C ⟶ X) (U : X.Opens)
    (h : genericPoint C ∈ i ⁻¹ᵁ U) (y : C) (hy' : y ∈ i ⁻¹ᵁ U) (a : Γ(X, U)) :
    algebraMap (C.presheaf.stalk y) C.functionField
      (C.presheaf.germ (i ⁻¹ᵁ U) y hy' (i.app U a)) = resP i U h a := by
  have := TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := i ⁻¹ᵁ U) hy'
    ((genericPoint_spec C).specializes trivial)
  show (C.presheaf.germ (i ⁻¹ᵁ U) y hy' ≫ C.presheaf.stalkSpecializes
    ((genericPoint_spec C).specializes trivial)).hom (i.app U a) = _
  rw [this]
  rfl

/-- Near any point `y`, the differentials of the local ring `O_{C,y}` are one-generated. -/
theorem stalk_omega_span1 {E : Type} [Field E] {C : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] (y : C)
    [Algebra E (C.presheaf.stalk y)]
    (hE : ∀ e, algebraMap E (C.presheaf.stalk y) e =
      ((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ y trivial).hom e) :
    Span1 (C.presheaf.stalk y) Ω[C.presheaf.stalk y⁄E] := by
  obtain ⟨W₀, hW₀, W, hW, hyW, e, hsmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := t) y
  have hW₀top : W₀ = ⊤ := by
    apply SetLike.coe_injective
    apply Set.eq_univ_of_forall
    intro q
    have hq : q = t y := Subsingleton.elim _ _
    rw [hq]
    exact e hyW
  subst hW₀top
  let E' := Γ(Spec (.of E), ⊤)
  let S := Γ(C, W)
  let : Algebra E E' := (Scheme.ΓSpecIso (.of E)).inv.hom.toAlgebra
  let : Algebra E' S := (t.appLE ⊤ W e).hom.toAlgebra
  let : Algebra E S := (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e).hom).toAlgebra
  have : IsScalarTower E E' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra S (C.presheaf.stalk y) := (C.presheaf.germ W y hyW).hom.toAlgebra
  have : IsScalarTower E S (C.presheaf.stalk y) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [hE]
    change (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ y trivial) a) =
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e ≫ C.presheaf.germ W y hyW) a)
    rw [appLE_germ_eq t W e y hyW]
  have : IsLocalization.AtPrime (C.presheaf.stalk y) (hW.primeIdealOf ⟨y, hyW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hyW⟩
  have : Algebra.FormallyEtale S (C.presheaf.stalk y) :=
    Algebra.FormallyEtale.of_isLocalization (hW.primeIdealOf ⟨y, hyW⟩).asIdeal.primeCompl
  have : Nontrivial S := (algebraMap S (C.presheaf.stalk y)).domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 E' S := hsmooth
  have hbij : Function.Bijective (algebraMap E E') :=
    (Scheme.ΓSpecIso (.of E)).symm.commRingCatIsoToRingEquiv.bijective
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 E E' :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective hbij
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension (1 + 0) E S :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 0 1 E E' S
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 E S := h1
  exact omega_span1_of_etale (S := S)

lemma span1_chain {A B CU O κ E : Type} [CommRing A] [CommRing B] [CommRing CU] [CommRing O]
    [Field κ] [Field E] [Algebra A B] [Algebra A E] [Algebra A CU] [Algebra B CU] [Algebra E CU]
    [IsScalarTower A B CU] [IsScalarTower A E CU] [Algebra.IsPushout A E B CU]
    [Algebra CU O] [Algebra E O] [IsScalarTower E CU O] [Algebra.FormallyEtale CU O]
    [Algebra O κ] [Algebra CU κ] [IsScalarTower CU O κ] [Algebra B κ] [IsScalarTower B CU κ]
    (hO : Span1 O Ω[O⁄E]) : Span1 κ (κ ⊗[B] Ω[B⁄A]) := by
  have h1 : Span1 O (O ⊗[CU] Ω[CU⁄E]) :=
    span1_of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale E CU O) hO
  have h2 : Span1 κ (κ ⊗[CU] Ω[CU⁄E]) :=
    span1_of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange CU O κ κ Ω[CU⁄E]).symm
      (span1_baseChange κ h1)
  have h3 : Span1 κ (κ ⊗[CU] (CU ⊗[B] Ω[B⁄A])) :=
    span1_of_equiv (LinearEquiv.baseChange CU κ _ _
      (KaehlerDifferential.tensorKaehlerEquiv A E B CU)) h2
  exact span1_of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange B CU κ κ Ω[B⁄A]).symm h3

/-- **Subtask A (Jacobian criterion).** On a chart, `δ` does not vanish at points of the
generic fibre: some `δ b` is a unit of `O_{C,y}`. -/
theorem chart_unit_at {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (y : C), i y ∈ U →
      ∃ b : Γ(X, U), resP i U h (δ b) ≠ 0 ∧ resP i U h (δ b) ∈ stalkRange y ∧
        (resP i U h (δ b))⁻¹ ∈ stalkRange y := by
  letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  intro h y hy
  have hy' : y ∈ i ⁻¹ᵁ U := hy
  obtain ⟨V, hUV, hU, hV, hrest⟩ := hch
  letI : Algebra Γ(Spec (.of (NumberField.RingOfIntegers E)), V) Γ(X, U) :=
    (f.appLE V U hUV).hom.toAlgebra
  obtain ⟨d, hdδ, ⟨n, P, hP⟩, -⟩ := hrest
  have hUne : U ≠ ⊥ := by
    rintro rfl
    exact hy
  obtain ⟨hVtop, hAff, -, -, eAlg, heAlg⟩ :=
    ParshinPointwiseHelper.pullback_affine_pushout_data t f i sq U V hUV hU hV hUne
  let A := Γ(Spec (.of (NumberField.RingOfIntegers E)), V)
  let B := Γ(X, U)
  let CU := Γ(C, i ⁻¹ᵁ U)
  let O := C.presheaf.stalk y
  letI : Algebra A E :=
    (((ParshinPointwiseHelper.baseMap (NumberField.RingOfIntegers E) E).appLE V ⊤ hVtop ≫
      (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  letI : Algebra E CU :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  letI : Algebra B CU := (i.app U).hom.toAlgebra
  letI : Algebra A CU := ((algebraMap B CU).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B CU := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAE : IsScalarTower A E CU := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change i.app U (algebraMap A B a) = algebraMap E CU (algebraMap A E a)
    have e1 : (1 : E) ⊗ₜ[A] (algebraMap A B a) = (algebraMap A E a) ⊗ₜ[A] (1 : B) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [← heAlg, ← AlgEquiv.commutes eAlg, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, e1]
  letI : Algebra B (E ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have hpush : Algebra.IsPushout A E B CU := by
    refine Algebra.IsPushout.of_equiv (S' := E ⊗[A] B) eAlg ?_
    ext b
    exact heAlg b
  letI : Algebra CU O := (C.presheaf.germ (i ⁻¹ᵁ U) y hy').hom.toAlgebra
  letI : Algebra E O := ((algebraMap CU O).comp (algebraMap E CU)).toAlgebra
  have : IsScalarTower E CU O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.AtPrime O (hAff.primeIdealOf ⟨y, hy'⟩).asIdeal :=
    hAff.isLocalization_stalk ⟨y, hy'⟩
  have : Algebra.FormallyEtale CU O :=
    Algebra.FormallyEtale.of_isLocalization (hAff.primeIdealOf ⟨y, hy'⟩).asIdeal.primeCompl
  -- `Ω[O⁄E]` is one-generated
  have hO : Span1 O Ω[O⁄E] := by
    refine stalk_omega_span1 t y fun e => ?_
    change (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp) ≫
      C.presheaf.germ (i ⁻¹ᵁ U) y hy') e) = _
    rw [appLE_germ_eq t (i ⁻¹ᵁ U) (by simp) y hy']
  let κ := IsLocalRing.ResidueField O
  letI : Algebra CU κ := ((algebraMap O κ).comp (algebraMap CU O)).toAlgebra
  have : IsScalarTower CU O κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra B κ := ((algebraMap CU κ).comp (algebraMap B CU)).toAlgebra
  have : IsScalarTower B CU κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h4 : Span1 κ (κ ⊗[B] Ω[B⁄A]) := span1_chain (CU := CU) (O := O) (E := E) hO
  obtain ⟨j, hj⟩ := exists_jac_ne_zero (κ := κ) P h4
  let b : B := MvPolynomial.aeval P.val (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) A)
  have hδ : δ b = MvPolynomial.aeval P.val
      (jacP P.relation (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) A)) := by
    rw [← hdδ, hP]
  let u : O := C.presheaf.germ (i ⁻¹ᵁ U) y hy' (i.app U (δ b))
  have hu : IsUnit u := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hr : IsLocalRing.residue O u = algebraMap B κ (δ b) := rfl
    rw [hr, hδ]
    exact hj
  have hres : algebraMap O C.functionField u = resP i U h (δ b) :=
    germ_algebraMap_eq i U h y hy' (δ b)
  have hne : resP i U h (δ b) ≠ 0 := by
    rw [← hres]
    exact (hu.map (algebraMap O C.functionField)).ne_zero
  refine ⟨b, hne, res_mem_stalk i U h y hy (δ b), ?_⟩
  refine ⟨((hu.unit⁻¹ : Oˣ) : O), ?_⟩
  rw [← hres]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul]
  change algebraMap O C.functionField (((hu.unit⁻¹ : Oˣ) : O) * (hu.unit : O)) = 1
  rw [Units.inv_mul, map_one]

end

end ParshinGSFS

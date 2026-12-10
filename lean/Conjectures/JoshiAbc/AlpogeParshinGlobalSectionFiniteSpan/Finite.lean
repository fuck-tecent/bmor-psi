import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Algebra
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Curve
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Valuative

namespace ParshinGSFS

open CategoryTheory AlgebraicGeometry Polynomial KaehlerDifferential

noncomputable section

/-- Integral over `ℤ[s]` with `s ∈ R` implies membership in the valuation subring `R`. -/
lemma mem_of_isIntegralElem {K : Type} [Field K] (R : ValuationSubring K) {s y : K} (hs : s ∈ R)
    (hy : (eval₂RingHom (Int.castRingHom K) s).IsIntegralElem y) : y ∈ R := by
  set g := eval₂RingHom (Int.castRingHom K) s
  have hg : ∀ c : ℤ[X], g c ∈ Subring.closure ({s} : Set K) := by
    intro c
    have hle : g.range ≤ Subring.closure ({s} : Set K) := by
      rintro _ ⟨c, rfl⟩
      induction c using Polynomial.induction_on with
      | C a => simp [g, intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a h =>
        rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_mem h (by simpa [g] using Subring.subset_closure (Set.mem_singleton s))
    exact hle ⟨c, rfl⟩
  obtain ⟨p, hpm, hp⟩ := hy
  let g' : ℤ[X] →+* Subring.closure ({s} : Set K) := g.codRestrict _ hg
  have hint : IsIntegral (Subring.closure ({s} : Set K)) y := by
    refine ⟨p.map g', hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  have hmem : y ∈ (integralClosure (Subring.closure ({s} : Set K)) K).toSubring := hint
  rw [← iInf_valuationSubring_superset] at hmem
  simp only [Subring.mem_iInf] at hmem
  exact hmem ⟨R, by simpa using hs⟩

/-- Algebraic integers lie in every valuation subring. -/
lemma intsE_mem {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]
    (R : ValuationSubring K) (c : NumberField.RingOfIntegers E) :
    algebraMap E K (c : E) ∈ R := by
  have h1 : IsIntegral ℤ (algebraMap E K (c : E)) :=
    (NumberField.RingOfIntegers.isIntegral_coe c).map (IsScalarTower.toAlgHom ℤ E K)
  obtain ⟨p, hpm, hp⟩ := h1
  refine mem_of_isIntegralElem R (s := 1) R.one_mem ⟨p.map C, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hp
  ext a
  simp

lemma tensorPower_eq_smul {K M : Type} [Field K] [AddCommGroup M] [Module K M] (m : ℕ)
    (ω₀ : M) (h : ∀ ω : M, ∃ c : K, ω = c • ω₀) (w : TensorPower K m M) :
    ∃ c : K, w = c • PiTensorProduct.tprod K (fun _ : Fin m => ω₀) := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    choose c hc using fun j => h (v j)
    refine ⟨r * ∏ j, c j, ?_⟩
    have hv : PiTensorProduct.tprod K v =
        (∏ j, c j) • PiTensorProduct.tprod K (fun _ : Fin m => ω₀) := by
      have h2 := (PiTensorProduct.tprod K (s := fun _ : Fin m => M)).map_smul_univ c (fun _ => ω₀)
      rw [show v = fun j => c j • ω₀ from funext hc]
      simpa using h2
    rw [hv, smul_smul]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul _ _ _).symm⟩

lemma span_subset_smul {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {m : ℕ}
    (R : ValuationSubring K) (P : TensorPower K m Ω[K⁄E]) {ι : Type} (g : ι → K)
    (hg : ∀ a, g a ∈ R) (w : TensorPower K m Ω[K⁄E])
    (hw : w ∈ Submodule.span (NumberField.RingOfIntegers E) (Set.range fun a => g a • P)) :
    ∃ r ∈ R, w = r • P := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨g a, hg a, rfl⟩
  | zero => exact ⟨0, R.zero_mem, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨(c • (1 : K)) * a, mul_mem ?_ ha, ?_⟩
    · have : c • (1 : K) = algebraMap E K (c : E) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this]
      exact intsE_mem R c
    · rw [← smul_smul, smul_one_smul]

lemma eval₂_mem {K : Type} [Field K] (R : ValuationSubring K) {s : K} (hs : s ∈ R)
    (p : ℤ[X]) : eval₂ (Int.castRingHom K) s p ∈ R := by
  induction p using Polynomial.induction_on with
  | C a =>
    convert intCast_mem R a using 1
    first
    | exact eval₂_C _ _
    | rw [← C_eq_intCast, eval₂_C]; rfl
    | simp [eval₂_intCast]
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X]
    exact mul_mem h hs

lemma tprod_ne_zero' {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (m : ℕ) {ϑ : M} (hϑ : ϑ ≠ 0) :
    PiTensorProduct.tprod K (fun _ : Fin m => ϑ) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hϑ
  let ml := (MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap (fun _ => φ)
  let Ψ : TensorPower K m M →ₗ[K] K := PiTensorProduct.lift ml
  intro hzero
  have hval : Ψ (PiTensorProduct.tprod K (fun _ : Fin m => ϑ)) = (φ ϑ) ^ m := by
    simp [Ψ, ml]
  rw [hzero, map_zero] at hval
  exact pow_ne_zero m hφ hval.symm

lemma fg_of_restrictScalars {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (N : Submodule S M)
    (h : (N.restrictScalars R).FG) : N.FG := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ N.restrictScalars R := hs ▸ Submodule.subset_span hx
    exact this
  · intro x hx
    have hx' : x ∈ N.restrictScalars R := hx
    rw [← hs] at hx'
    exact Submodule.span_le_restrictScalars R S (s : Set M) hx'

theorem G1 : let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ AlgebraicGeometry.Spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
let pw := (fun {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (ω : KaehlerDifferential E K) => PiTensorProduct.tprod K (fun _ : Fin m => ω));
let gen := (fun {E : Type} [Field E] {C X T : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ T) (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) => ∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ);
let gs := (fun {E : Type} [Field E] [NumberField E] {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) => (⨅ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) (_ : gen f i U h ϑ), Submodule.span (ints E) (Set.range fun a => res i U h a • pw m ϑ) : Submodule (ints E) (TensorPower C.functionField m (KaehlerDifferential E C.functionField))));
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra E C.functionField := alg t; model t f i → 0 < m → Module.Finite (ints E) (gs f i m)) := by
  intro jac sec pre chart model ints alg res pw gen gs E _ _ C t _ _ _ X f i m
  intro hmodel hm
  classical
  haveI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  letI : Algebra E C.functionField := alg t
  obtain ⟨sq, hprop, hflat, -, hnodes⟩ := hmodel
  haveI := hprop
  haveI := hflat
  obtain ⟨φ, hDτ, hspan, hfin⟩ := exists_good_ratFunc (E := E) t
  set τ : C.functionField := φ RatFunc.X with hτdef
  -- the line `TensorPower` is one-dimensional
  set P₀ : TensorPower C.functionField m (KaehlerDifferential E C.functionField) :=
    PiTensorProduct.tprod C.functionField (fun _ : Fin m => KaehlerDifferential.D E C.functionField τ)
    with hP₀def
  have hP₀ : P₀ ≠ 0 := tprod_ne_zero' m hDτ
  let κ₀ : C.functionField →ₗ[C.functionField]
      TensorPower C.functionField m (KaehlerDifferential E C.functionField) :=
    LinearMap.toSpanSingleton C.functionField _ P₀
  have hκinj : Function.Injective κ₀ := by
    intro a b hab
    have : (a - b) • P₀ = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hP₀)
  have hκsurj : Function.Surjective κ₀ := fun w => by
    obtain ⟨c, hc⟩ := tensorPower_eq_smul m _ hspan w
    exact ⟨c, hc.symm⟩
  let κ := (LinearEquiv.ofBijective κ₀ ⟨hκinj, hκsurj⟩).symm
  have hκ : ∀ c : C.functionField, κ (c • P₀) = c := fun c =>
    (LinearEquiv.ofBijective κ₀ ⟨hκinj, hκsurj⟩).symm_apply_apply c
  -- a finite cover by charts
  choose U δ hyU hch using hnodes
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨Y₀, hY₀⟩ := isCompact_univ.elim_finite_subcover (fun y => ((U y : X.Opens) : Set X))
    (fun y => (U y).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hyU x⟩)
  have hgenex : ∀ y, ∀ hg : genericPoint C ∈ pre i (U y),
      ∃ ϑ : KaehlerDifferential E C.functionField, gen f i (U y) hg ϑ := by
    intro y hg
    obtain ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩ := hch y
    have hne : U y ≠ ⊥ := fun h => by
      have := hyU y
      rw [h] at this
      exact this
    obtain ⟨h', -, ϑ, hϑ, -⟩ := ParshinPointwiseHelper.exists_unique_local_generator C t X f i sq
      (U y) (δ y) V hUV hU hV hne d hd_eq n P hd_jac hnodal
    exact ⟨ϑ, δ y, hch y, hϑ⟩
  choose ϑ hϑ using hgenex
  let lam : X → C.functionField := fun y =>
    if hg : genericPoint C ∈ pre i (U y) then κ (pw m (ϑ y hg)) else 1
  have hfin' := fin_comp φ hfin
  have hτ' : (φ.comp σ) RatFunc.X = τ⁻¹ := by
    simp [τ, σ_X]
  choose a ha0 ha using fun y => exists_int_mult φ hfin (lam y)
  choose b hb0 hb using fun y => exists_int_mult (φ.comp σ) hfin' (lam y)
  simp only [hτ'] at hb
  let q : C.functionField := ∏ y ∈ Y₀, eval₂ (Int.castRingHom C.functionField) τ (a y)
  let r : C.functionField := ∏ y ∈ Y₀, eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b y)
  have hq : q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro y _
    have : eval₂ (Int.castRingHom C.functionField) τ (a y) = φ (zι (a y)) := by
      show _ = (φ.comp zι) (a y)
      rw [comp_zι]; rfl
    rw [this, map_ne_zero_iff _ φ.injective, map_ne_zero_iff _ zι_injective]
    exact ha0 y
  have hr : r ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro y _
    have : eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b y) = φ (σ (zι (b y))) := by
      show _ = ((φ.comp σ).comp zι) (b y)
      rw [comp_σ_zι]; rfl
    rw [this, map_ne_zero_iff _ φ.injective, map_ne_zero_iff _ σ.injective,
      map_ne_zero_iff _ zι_injective]
    exact hb0 y
  -- the key local computation
  have hloc : ∀ ω ∈ gs f i m, ∀ R : ValuationSubring C.functionField, ∃ y ∈ Y₀,
      ∃ hg : genericPoint C ∈ pre i (U y), ∃ r' ∈ R, κ ω = r' * lam y := by
    intro ω hω R
    obtain ⟨y₀, hy₀⟩ := exists_center t f i sq R (fun c => intsE_mem R c)
    have hy₀' : y₀ ∈ ⋃ y ∈ Y₀, ((U y : X.Opens) : Set X) := hY₀ (Set.mem_univ y₀)
    simp only [Set.mem_iUnion] at hy₀'
    obtain ⟨y, hyY, hy⟩ := hy₀'
    obtain ⟨hg, hres⟩ := hy₀ (U y) hy
    refine ⟨y, hyY, hg, ?_⟩
    have hmem : ω ∈ Submodule.span (NumberField.RingOfIntegers E)
        (Set.range fun a => res i (U y) hg a • pw m (ϑ y hg)) := by
      simp only [gs, Submodule.mem_iInf] at hω
      exact hω (U y) hg (ϑ y hg) (hϑ y hg)
    obtain ⟨r', hr', hω'⟩ := span_subset_smul R (pw m (ϑ y hg)) (res i (U y) hg) hres ω hmem
    refine ⟨r', hr', ?_⟩
    rw [hω', map_smul, smul_eq_mul]
    simp only [lam]
    rw [dif_pos hg]
  let M : Submodule ℤ C.functionField :=
    Submodule.map (κ.toLinearMap.restrictScalars ℤ) ((gs f i m).restrictScalars ℤ)
  have hMfg : M.FG := by
    refine fg_of_valuation φ hfin M q r hq hr ?_ ?_
    · rintro _ ⟨ω, hω, rfl⟩ R hτR
      obtain ⟨y, hyY, hg, r', hr', hκω⟩ := hloc ω hω R
      show q * κ ω ∈ R
      rw [hκω]
      simp only [q]
      rw [← Finset.mul_prod_erase Y₀ _ hyY]
      have h1 : eval₂ (Int.castRingHom C.functionField) τ (a y) * lam y ∈ R :=
        mem_of_isIntegralElem R hτR (ha y)
      have h2 : ∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ (a z) ∈ R :=
        prod_mem (fun z _ => eval₂_mem R hτR (a z))
      have : eval₂ (Int.castRingHom C.functionField) τ (a y) *
          (∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ (a z)) * (r' * lam y) =
          (eval₂ (Int.castRingHom C.functionField) τ (a y) * lam y) *
          (∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ (a z)) * r' := by ring
      rw [this]
      exact mul_mem (mul_mem h1 h2) hr'
    · rintro _ ⟨ω, hω, rfl⟩ R hτR
      obtain ⟨y, hyY, hg, r', hr', hκω⟩ := hloc ω hω R
      show r * κ ω ∈ R
      rw [hκω]
      simp only [r]
      rw [← Finset.mul_prod_erase Y₀ _ hyY]
      have h1 : eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b y) * lam y ∈ R :=
        mem_of_isIntegralElem R hτR (hb y)
      have h2 : ∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b z) ∈ R :=
        prod_mem (fun z _ => eval₂_mem R hτR (b z))
      have : eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b y) *
          (∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b z)) * (r' * lam y) =
          (eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b y) * lam y) *
          (∏ z ∈ Y₀.erase y, eval₂ (Int.castRingHom C.functionField) τ⁻¹ (b z)) * r' := by ring
      rw [this]
      exact mul_mem (mul_mem h1 h2) hr'
  have hfg : ((gs f i m).restrictScalars ℤ).FG :=
    Submodule.fg_of_fg_map_injective (κ.toLinearMap.restrictScalars ℤ) κ.injective hMfg
  exact Module.Finite.iff_fg.2 (fg_of_restrictScalars _ hfg)

end

end ParshinGSFS

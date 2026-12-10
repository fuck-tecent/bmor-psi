import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Defs
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.StalkDiff
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.ChartUnit
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.ChartSections
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Finite

namespace ParshinGSFS

open CategoryTheory AlgebraicGeometry

noncomputable section

abbrev algE' {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C] (t : C ⟶ Spec (.of E)) :
    Algebra E C.functionField :=
  (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra

def SpecA : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ),
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (y : C), i y ∈ U →
      ∃ b : Γ(X, U), resP i U h (δ b) ≠ 0 ∧ resP i U h (δ b) ∈ stalkRange y ∧
        (resP i U h (δ b))⁻¹ ∈ stalkRange y

def SpecB : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ),
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField := algE' t
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (g : C.functionField),
      (∀ y : C, i y ∈ U → g ∈ stalkRange y) →
      ∃ N : NumberField.RingOfIntegers E, N ≠ 0 ∧ ∃ a : Γ(X, U),
        algebraMap E C.functionField (N : E) * g = resP i U h a

def SpecC : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E)))) [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) (hch : chartP f U δ),
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField := algE' t
    ∀ (h : genericPoint C ∈ i ⁻¹ᵁ U) (ϑ : KaehlerDifferential E C.functionField),
      (∀ a, KaehlerDifferential.D E C.functionField (resP i U h a) = resP i U h (δ a) • ϑ) →
      ∀ (y : C), i y ∈ U → ∀ u ∈ stalkRange y,
        ∃ c ∈ stalkRange y, KaehlerDifferential.D E C.functionField u = c • ϑ

theorem specA : SpecA := by
  intro E _ _ C X t _ _ _ f i sq _ U δ hch
  exact chart_unit_at t f i sq U δ hch

theorem specB : SpecB := by
  intro E _ _ C X t _ _ _ f i sq _ U δ hch
  exact chart_sections t f i sq U δ hch

lemma const_mem_stalk {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) (y : C) (e : E) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    algebraMap E C.functionField e ∈ stalkRange y :=
  germ_mem_stalkRange ⊤ trivial y trivial (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop).hom e)

lemma spec_const_eq {R E : Type} [CommRing R] [Field E] [Algebra R E] (c : R)
    (h : ⊤ ≤ (ParshinPointwiseHelper.baseMap R E) ⁻¹ᵁ ⊤) :
    (((ParshinPointwiseHelper.baseMap R E).appLE ⊤ ⊤ h ≫ (Scheme.ΓSpecIso (.of E)).hom).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom c)) = algebraMap R E c := by
  have h1 : (ParshinPointwiseHelper.baseMap R E).appLE ⊤ ⊤ h =
      (ParshinPointwiseHelper.baseMap R E).appTop := by
    rw [Scheme.Hom.appLE]
    have h2 : (homOfLE h).op = 𝟙 (Opposite.op ((ParshinPointwiseHelper.baseMap R E) ⁻¹ᵁ ⊤)) :=
      Subsingleton.elim _ _
    rw [h2]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h1, Scheme.ΓSpecIso_naturality]
  simp

lemma const_res {E : Type} [Field E] [NumberField E] {C X : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E))
    (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f
      (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    (U : X.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) (c : NumberField.RingOfIntegers E) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop) ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    ∃ s : Γ(X, U), resP i U h s = algebraMap E C.functionField (c : E) := by
  refine ⟨(f.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv.hom c), ?_⟩
  have := ParshinPointwiseHelper.res_comp_appLE_eq t f i sq U ⊤ le_top le_top h
    ((Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv.hom c)
  refine this.trans ?_
  congr 1
  exact spec_const_eq _ _

lemma ints_smul {E K M : Type} [Field E] [NumberField E] [Field K] [Algebra E K]
    [AddCommGroup M] [Module K M] (m : ℕ) (c : NumberField.RingOfIntegers E)
    (w : TensorPower K m M) :
    c • w = algebraMap E K (c : E) • w := by
  have : c • (1 : K) = algebraMap E K (c : E) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [← this, smul_one_smul]

theorem specC : SpecC := by
  intro E _ _ C X t _ _ _ f i sq _ U δ hch
  exact stalk_D_mem t f i sq U δ hch

theorem G2 (hA : SpecA) (hB : SpecB) (hC : SpecC) : let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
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
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra E C.functionField := alg t; model t f i → 0 < m → Submodule.span E (gs f i m : Set _) = (⨅ (y : C) (_ : y ∉ (∅ : Set C)), Submodule.span E {ω : TensorPower C.functionField m (KaehlerDifferential E C.functionField) | let A := (algebraMap (C.presheaf.stalk y) C.functionField).range; ∃ c ∈ A, ∃ u : Fin m → C.functionField, (∀ j, u j ∈ A) ∧ ω = c • PiTensorProduct.tprod C.functionField (fun j => KaehlerDifferential.D E C.functionField (u j))})) := by
  have PC := Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart
  dsimp only at PC ⊢
  intro E _ _ C t _ _ _ X f i m hmodel hm
  classical
  haveI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  letI : Algebra E C.functionField := algE' t
  have PCi := PC E C t X f i m hmodel hm
  obtain ⟨sq, hprop, hflat, -, hnodes⟩ := hmodel
  haveI := hprop
  haveI := hflat
  apply le_antisymm
  · -- (≤)
    refine Submodule.span_le.2 fun ω hω => ?_
    rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro y
    rw [Submodule.mem_iInf]
    intro _
    apply Submodule.subset_span
    obtain ⟨U, hyU, hg, ϑ, ⟨δ, hch, hϑ⟩, a, rfl⟩ := (PCi ω).1 hω (i y)
    obtain ⟨b, hb0, -, hbA'⟩ := hA t f i sq U δ hch hg y hyU
    have hϑv : (resP i U hg (δ b))⁻¹ •
        KaehlerDifferential.D E C.functionField (resP i U hg b) = ϑ := by
      rw [hϑ b, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    refine ⟨resP i U hg a * ((resP i U hg (δ b))⁻¹) ^ m,
      mul_mem (res_mem_stalk i U hg y hyU a) (pow_mem hbA' m),
      fun _ => resP i U hg b, fun _ => res_mem_stalk i U hg y hyU b, ?_⟩
    rw [mul_smul, ← ParshinPointwiseHelper.tprod_smul_pow, hϑv]
  · -- (≥)
    intro ω hω
    have hωy : ∀ y : C, ω ∈ Submodule.span E {ω : TensorPower C.functionField m
        (KaehlerDifferential E C.functionField) | ∃ c ∈ stalkRange y,
          ∃ u : Fin m → C.functionField, (∀ j, u j ∈ stalkRange y) ∧
            ω = c • PiTensorProduct.tprod C.functionField
              (fun j => KaehlerDifferential.D E C.functionField (u j))} := by
      intro y
      have h1 := hω
      rw [Submodule.mem_iInf] at h1
      have h2 := h1 y
      rw [Submodule.mem_iInf] at h2
      exact h2 (Set.notMem_empty y)
    obtain ⟨φ, -, hspan, -⟩ := exists_good_ratFunc (E := E) t
    choose U δ hyU hch using hnodes
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    obtain ⟨Y₀, hY₀⟩ := isCompact_univ.elim_finite_subcover (fun y => ((U y : X.Opens) : Set X))
      (fun y => (U y).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hyU x⟩)
    have hgenex : ∀ x, ∃ hg : genericPoint C ∈ i ⁻¹ᵁ U x,
        ∃ ϑ : KaehlerDifferential E C.functionField, ϑ ≠ 0 ∧
          ∀ a, KaehlerDifferential.D E C.functionField (resP i (U x) hg a) =
            resP i (U x) hg (δ x a) • ϑ := by
      intro x
      obtain ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩ := hch x
      have hne : U x ≠ ⊥ := fun h => by
        have := hyU x
        rw [h] at this
        exact this
      obtain ⟨hg, -, ϑ, hϑ, -⟩ := ParshinPointwiseHelper.exists_unique_local_generator C t X f i sq
        (U x) (δ x) V hUV hU hV hne d hd_eq n P hd_jac hnodal
      exact ⟨hg, ϑ, ParshinPointwiseHelper.generator_ne_zero C t X f i sq (U x) hg V hUV hU hV
        (δ x) ϑ hϑ, hϑ⟩
    choose hg ϑ hϑne hϑ using hgenex
    have hspanϑ : ∀ x, ∀ w : KaehlerDifferential E C.functionField,
        ∃ c : C.functionField, w = c • ϑ x := by
      intro x w
      obtain ⟨c, hc⟩ := hspan w
      obtain ⟨c0, hc0⟩ := hspan (ϑ x)
      have hc0ne : c0 ≠ 0 := by
        rintro rfl
        exact hϑne x (by rw [hc0, zero_smul])
      refine ⟨c / c0, ?_⟩
      rw [hc, hc0, smul_smul, div_mul_cancel₀ c hc0ne]
    choose g hgω using fun x => tensorPower_eq_smul m (ϑ x) (hspanϑ x) ω
    have hgA : ∀ x, ∀ z : C, i z ∈ U x → g x ∈ stalkRange z := by
      intro x z hz
      have key : ∀ w ∈ Submodule.span E {ω : TensorPower C.functionField m
          (KaehlerDifferential E C.functionField) | ∃ c ∈ stalkRange z,
            ∃ u : Fin m → C.functionField, (∀ j, u j ∈ stalkRange z) ∧
              ω = c • PiTensorProduct.tprod C.functionField
                (fun j => KaehlerDifferential.D E C.functionField (u j))},
          ∃ c ∈ stalkRange z, w = c • PiTensorProduct.tprod C.functionField
            (fun _ : Fin m => ϑ x) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨c, hc, u, hu, rfl⟩ := hw
          choose cj hcj hDu using fun j =>
            hC t f i sq (U x) (δ x) (hch x) (hg x) (ϑ x) (hϑ x) z hz (u j) (hu j)
          refine ⟨c * ∏ j, cj j, mul_mem hc (prod_mem fun j _ => hcj j), ?_⟩
          have h2 := (PiTensorProduct.tprod C.functionField
            (s := fun _ : Fin m => KaehlerDifferential E C.functionField)).map_smul_univ
              cj (fun _ => ϑ x)
          rw [show (fun j => KaehlerDifferential.D E C.functionField (u j)) =
            fun j => cj j • ϑ x from funext hDu, h2, smul_smul]
          rfl
        | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        | add w₁ w₂ _ _ h₁ h₂ =>
          obtain ⟨c₁, hc₁, rfl⟩ := h₁
          obtain ⟨c₂, hc₂, rfl⟩ := h₂
          exact ⟨c₁ + c₂, add_mem hc₁ hc₂, (add_smul _ _ _).symm⟩
        | smul e w _ h =>
          obtain ⟨c, hc, rfl⟩ := h
          refine ⟨algebraMap E C.functionField e * c, mul_mem (const_mem_stalk t z e) hc, ?_⟩
          rw [mul_smul, algebraMap_smul]
      obtain ⟨c, hc, hωc⟩ := key ω (hωy z)
      have hP : PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ x) ≠ 0 :=
        tprod_ne_zero' m (hϑne x)
      have : g x = c := smul_left_injective C.functionField hP ((hgω x).symm.trans hωc)
      rw [this]
      exact hc
    choose N hN0 a hNa using fun x =>
      hB t f i sq (U x) (δ x) (hch x) (hg x) (g x) (hgA x)
    set Nt : NumberField.RingOfIntegers E := ∏ x ∈ Y₀, N x with hNt
    have hNt0 : Nt ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hN0 x
    have hNω := (PCi (Nt • ω)).2 fun y => by
      have hy : y ∈ ⋃ x ∈ Y₀, ((U x : X.Opens) : Set X) := hY₀ (Set.mem_univ y)
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      obtain ⟨s, hs⟩ := const_res t f i sq (U x) (hg x) (∏ z ∈ Y₀.erase x, N z)
      refine ⟨U x, hyx, hg x, ϑ x, ⟨δ x, hch x, hϑ x⟩, s * a x, ?_⟩
      show Nt • ω = resP i (U x) (hg x) (s * a x) • _
      rw [map_mul, hs, ← hNa x, ints_smul, hNt, ← Finset.prod_erase_mul _ _ hx, hgω x,
        smul_smul]
      congr 1
      push_cast
      ring
    have hmem := Submodule.subset_span (R := E) hNω
    have hNE : ((Nt : NumberField.RingOfIntegers E) : E) ≠ 0 := fun h =>
      hNt0 (NumberField.RingOfIntegers.coe_eq_zero_iff.1 h)
    have h3 := Submodule.smul_mem _ ((Nt : E))⁻¹ hmem
    rwa [ints_smul, algebraMap_smul, inv_smul_smul₀ hNE] at h3

end

end ParshinGSFS

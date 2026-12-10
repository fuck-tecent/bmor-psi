import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinSectionsAllCharts
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart


namespace GS3Stable

noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential MvPolynomial ParshinPointwiseHelper

/-! Copies of the frozen-statement predicates (bodies verbatim, so they are
definitionally equal to the let-bound versions in the frozen statement). -/

def jac {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsChart {X T : Scheme.{0}} (f : X ⟶ T) (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(X, U) Γ(X, U), (∀ a, d a = δ a) ∧
      (∃ (n : ℕ) (P : Algebra.Presentation Γ(T, V) Γ(X, U) (Fin (n + 1)) (Fin n)),
        ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧
      Algebra.FormallyUnramified Γ(T, V) (Γ(X, U) ⧸ Ideal.span (Set.range d))

/-! Local comparison: two chart expressions of the same pluri-differential
have the same non-vanishing locus on the overlap. -/

section Compare

variable {E : Type} [Field E] [NumberField E]
variable (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
variable [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
variable (X : Scheme.{0}) (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)

omit [SmoothOfRelativeDimension 1 t] [IsProper t] in
/-- Injectivity of the generic restriction on a nonempty affine open lying over an affine open. -/
lemma res_injective_of_affine
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (W : X.Opens) (V : (Spec (.of (NumberField.RingOfIntegers E))).Opens) (hWV : W ≤ f ⁻¹ᵁ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (hWne : W ≠ ⊥) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    ∃ hgen : genericPoint C ∈ i ⁻¹ᵁ W,
    Function.Injective (i.app W ≫ C.presheaf.germ (i ⁻¹ᵁ W) (genericPoint C) hgen).hom := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  obtain ⟨_, _, hinj, hgen, _⟩ :=
    pullback_affine_pushout_data (E := E) (R := NumberField.RingOfIntegers E) t f i sq W V hWV hW hV hWne
  exact ⟨hgen, (germ_injective_of_isIntegral C (genericPoint C) hgen).comp hinj⟩

/-- Two chart expressions of the same pluri-differential have the same
non-vanishing locus on the overlap of the charts. -/
lemma basicOpen_iff_of_two_charts
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (U₁ U₂ : X.Opens) (z : X) (hz : z ∈ U₁ ⊓ U₂)
    (h₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₁)
    (h₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₂)
    (V₁ V₂ : (Spec (.of (NumberField.RingOfIntegers E))).Opens)
    (hUV₁ : U₁ ≤ f ⁻¹ᵁ V₁) (hUV₂ : U₂ ≤ f ⁻¹ᵁ V₂)
    (hU₁ : IsAffineOpen U₁) (hV₁ : IsAffineOpen V₁)
    (hU₂ : IsAffineOpen U₂) (hV₂ : IsAffineOpen V₂)
    (d₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
          Derivation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁) Γ(X, U₁) Γ(X, U₁))
    (n₁ : ℕ)
    (P₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
          Algebra.Presentation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁) Γ(X, U₁) (Fin (n₁ + 1)) (Fin n₁))
    (hd₁_jac : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
               ∀ p, d₁ (aeval P₁.val p) = aeval P₁.val (jacPoly P₁.relation p))
    (hnodal₁ : letI := (f.appLE V₁ U₁ hUV₁).hom.toAlgebra
               Algebra.FormallyUnramified Γ(Spec (.of (NumberField.RingOfIntegers E)), V₁)
                 (Γ(X, U₁) ⧸ Ideal.span (Set.range d₁)))
    (d₂ : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
          Derivation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₂) Γ(X, U₂) Γ(X, U₂))
    (n₂ : ℕ)
    (P₂ : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
          Algebra.Presentation Γ(Spec (.of (NumberField.RingOfIntegers E)), V₂) Γ(X, U₂) (Fin (n₂ + 1)) (Fin n₂))
    (hd₂_jac : letI := (f.appLE V₂ U₂ hUV₂).hom.toAlgebra
               ∀ p, d₂ (aeval P₂.val p) = aeval P₂.val (jacPoly P₂.relation p))
    (ϑ₁ ϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
             letI : Algebra E C.functionField :=
               (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
             Ω[C.functionField⁄E])
    (hϑ₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∀ a : Γ(X, U₁),
             D E C.functionField ((i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a) =
               (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom (d₁ a) • ϑ₁)
    (hϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∀ a : Γ(X, U₂),
             D E C.functionField ((i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom a) =
               (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom (d₂ a) • ϑ₂)
    (m : ℕ) (a₁ : Γ(X, U₁)) (a₂ : Γ(X, U₂))
    (heq : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a₁ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₁) =
             (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom a₂ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₂)) :
    z ∈ X.basicOpen a₁ ↔ z ∈ X.basicOpen a₂ := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  obtain ⟨W, hzW, hWle, hW, w, hw⟩ := exists_transition_unit C t X f i sq U₁ U₂ z hz h₁ h₂ V₁ V₂
    hUV₁ hUV₂ hU₁ hV₁ hU₂ hV₂ d₁ n₁ P₁ hd₁_jac hnodal₁ d₂ n₂ P₂ hd₂_jac ϑ₁ ϑ₂ hϑ₁ hϑ₂
  obtain ⟨g, hgle, hzg⟩ := hU₁.exists_basicOpen_le ⟨z, hzW⟩ hz.1
  have hW'₁ : X.basicOpen g ≤ U₁ := X.basicOpen_le g
  have hW'₂ : X.basicOpen g ≤ U₂ := hgle.trans (hWle.trans inf_le_right)
  have hW'ne : X.basicOpen g ≠ ⊥ := fun hbot => by
    have : z ∈ (⊥ : X.Opens) := hbot ▸ hzg
    exact this
  obtain ⟨hW'gen, hinj⟩ := res_injective_of_affine C t X f i sq (X.basicOpen g) V₁
    (hW'₁.trans hUV₁) (hU₁.basicOpen g) hV₁ hW'ne
  have hϑ₁ne : ϑ₁ ≠ 0 := generator_ne_zero C t X f i sq U₁ h₁ V₁ hUV₁ hU₁ hV₁ (fun a => d₁ a) ϑ₁ hϑ₁
  have hpw : PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₁) ≠ 0 := tprod_ne_zero m hϑ₁ne
  rw [hw, tprod_smul_pow, smul_smul] at heq
  have hK := smul_left_injective C.functionField hpw heq
  -- restrict everything to the affine open `X.basicOpen g`
  have e₁ := res_comp_map_eq i hW'₁ hW'gen h₁ a₁
  have e₂ := res_comp_map_eq i hW'₂ hW'gen h₂ a₂
  have e₃ := res_comp_map_eq i hgle hW'gen hW w.1
  have hres : X.presheaf.map (homOfLE hW'₁).op a₁ =
      X.presheaf.map (homOfLE hW'₂).op a₂ * (X.presheaf.map (homOfLE hgle).op w.1) ^ m := by
    apply hinj
    rw [map_mul, map_pow, e₁, e₂, e₃]
    exact hK
  have hunit : IsUnit ((X.presheaf.map (homOfLE hgle).op w.1) ^ m) :=
    (w.isUnit.map (X.presheaf.map (homOfLE hgle).op).hom).pow m
  have hbo := congrArg X.basicOpen hres
  rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hunit, Scheme.basicOpen_res,
    Scheme.basicOpen_res] at hbo
  constructor
  · intro ha
    have : z ∈ X.basicOpen g ⊓ X.basicOpen a₁ := ⟨hzg, ha⟩
    rw [hbo] at this
    exact this.1.2
  · intro ha
    have : z ∈ X.basicOpen g ⊓ X.basicOpen a₂ ⊓ X.basicOpen g := ⟨⟨hzg, ha⟩, hzg⟩
    rw [← hbo] at this
    exact this.2

/-- Version of `basicOpen_iff_of_two_charts` phrased with the generator predicate. -/
lemma basicOpen_iff_of_gen
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (U₁ U₂ : X.Opens) (z : X) (hz : z ∈ U₁ ⊓ U₂)
    (h₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₁)
    (h₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ U₂)
    (ϑ₁ ϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
             letI : Algebra E C.functionField :=
               (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
             Ω[C.functionField⁄E])
    (hg₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∃ δ, IsChart f U₁ δ ∧ ∀ a : Γ(X, U₁),
             D E C.functionField ((i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a) =
               (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom (δ a) • ϑ₁)
    (hg₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∃ δ, IsChart f U₂ δ ∧ ∀ a : Γ(X, U₂),
             D E C.functionField ((i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom a) =
               (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom (δ a) • ϑ₂)
    (m : ℕ) (a₁ : Γ(X, U₁)) (a₂ : Γ(X, U₂))
    (heq : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           (i.app U₁ ≫ C.presheaf.germ (i ⁻¹ᵁ U₁) (genericPoint C) h₁).hom a₁ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₁) =
             (i.app U₂ ≫ C.presheaf.germ (i ⁻¹ᵁ U₂) (genericPoint C) h₂).hom a₂ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₂)) :
    z ∈ X.basicOpen a₁ ↔ z ∈ X.basicOpen a₂ := by
  obtain ⟨δ₁, ⟨V₁, hUV₁, hU₁, hV₁, d₁, hd₁, ⟨n₁, P₁, hj₁⟩, hn₁⟩, hϑ₁⟩ := hg₁
  obtain ⟨δ₂, ⟨V₂, hUV₂, hU₂, hV₂, d₂, hd₂, ⟨n₂, P₂, hj₂⟩, _⟩, hϑ₂⟩ := hg₂
  exact basicOpen_iff_of_two_charts C t X f i sq U₁ U₂ z hz h₁ h₂ V₁ V₂ hUV₁ hUV₂ hU₁ hV₁ hU₂ hV₂
    d₁ n₁ P₁ hj₁ hn₁ d₂ n₂ P₂ hj₂ ϑ₁ ϑ₂ (fun a => by rw [hd₁]; exact hϑ₁ a)
    (fun a => by rw [hd₂]; exact hϑ₂ a) m a₁ a₂ heq

/-- Stability from two charts: a pluri-differential `ω` which is a unit multiple of
`ϑ₁^m` on `W₁` and equals `c₂ ϑ₂^m` on `W₂` with `W₁ ⊓ W₂ = D(c₂)`, has
non-vanishing locus exactly `U ⊓ W₁` on every chart `U`. -/
theorem stable_of_two_charts
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    (hprop : IsProper f) (hflat : Flat f) (hred : GeometricallyReduced f)
    (hnodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ)
    (m : ℕ) (hm : 0 < m)
    (W₁ W₂ : X.Opens) (hcover : W₁ ⊔ W₂ = ⊤)
    (h₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ W₁)
    (h₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
          genericPoint C ∈ i ⁻¹ᵁ W₂)
    (ϑ₁ ϑ₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
             letI : Algebra E C.functionField :=
               (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
             Ω[C.functionField⁄E])
    (hg₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∃ δ, IsChart f W₁ δ ∧ ∀ a : Γ(X, W₁),
             D E C.functionField ((i.app W₁ ≫ C.presheaf.germ (i ⁻¹ᵁ W₁) (genericPoint C) h₁).hom a) =
               (i.app W₁ ≫ C.presheaf.germ (i ⁻¹ᵁ W₁) (genericPoint C) h₁).hom (δ a) • ϑ₁)
    (hg₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ∃ δ, IsChart f W₂ δ ∧ ∀ a : Γ(X, W₂),
             D E C.functionField ((i.app W₂ ≫ C.presheaf.germ (i ⁻¹ᵁ W₂) (genericPoint C) h₂).hom a) =
               (i.app W₂ ≫ C.presheaf.germ (i ⁻¹ᵁ W₂) (genericPoint C) h₂).hom (δ a) • ϑ₂)
    (ω : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
         letI : Algebra E C.functionField :=
           (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
         TensorPower C.functionField m (KaehlerDifferential E C.functionField))
    (c₁ : Γ(X, W₁)) (c₂ : Γ(X, W₂))
    (hω₁ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ω = (i.app W₁ ≫ C.presheaf.germ (i ⁻¹ᵁ W₁) (genericPoint C) h₁).hom c₁ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₁))
    (hω₂ : letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
           letI : Algebra E C.functionField :=
             (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
           ω = (i.app W₂ ≫ C.presheaf.germ (i ⁻¹ᵁ W₂) (genericPoint C) h₂).hom c₂ •
               PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ₂))
    (hc₁ : X.basicOpen c₁ = W₁) (hc₂ : W₁ ⊓ W₂ = X.basicOpen c₂) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∀ (U : X.Opens) (h : genericPoint C ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.functionField⁄E]),
      (∃ δ, IsChart f U δ ∧ ∀ a : Γ(X, U),
        D E C.functionField ((i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom a) =
          (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom (δ a) • ϑ) →
      ∃ a : Γ(X, U), ω = (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom a •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ) ∧
        U ⊓ W₁ = X.basicOpen a := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  have hmodel := And.intro sq (And.intro hprop (And.intro hflat (And.intro hred hnodes)))
  have HP := Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart
  have HA := Conjectures.JoshiAbc.AlpogeParshinSectionsAllCharts
  dsimp only at HP HA
  have hgs := (HP E C t X f i m hmodel hm ω).mpr (by
    intro y
    have hy : y ∈ W₁ ⊔ W₂ := by rw [hcover]; trivial
    rcases hy with hy | hy
    · exact ⟨W₁, hy, h₁, ϑ₁, hg₁, c₁, hω₁⟩
    · exact ⟨W₂, hy, h₂, ϑ₂, hg₂, c₂, hω₂⟩)
  have hall := (HA E C t X f i m hmodel hm ω).mp hgs
  intro U h ϑ hg
  obtain ⟨a, ha⟩ := hall U h ϑ hg
  refine ⟨a, ha, ?_⟩
  have := hflat
  ext z
  constructor
  · rintro ⟨hzU, hz1⟩
    have key := basicOpen_iff_of_gen C t X f i sq U W₁ z ⟨hzU, hz1⟩ h h₁ ϑ ϑ₁ hg hg₁ m a c₁
      (ha.symm.trans hω₁)
    rw [hc₁] at key
    exact key.mpr hz1
  · intro hz
    have hzU : z ∈ U := X.basicOpen_le a hz
    refine ⟨hzU, ?_⟩
    have hy : z ∈ W₁ ⊔ W₂ := by rw [hcover]; trivial
    rcases hy with hy | hy
    · exact hy
    · have key := basicOpen_iff_of_gen C t X f i sq U W₂ z ⟨hzU, hy⟩ h h₂ ϑ ϑ₂ hg hg₂ m a c₂
        (ha.symm.trans hω₂)
      have hz2 : z ∈ X.basicOpen c₂ := key.mp hz
      rw [← hc₂] at hz2
      exact hz2.1

end Compare

end

end GS3Stable


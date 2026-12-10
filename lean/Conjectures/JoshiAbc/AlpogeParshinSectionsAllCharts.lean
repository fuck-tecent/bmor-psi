import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.JoshiAbc.AlpogeParshinSectionsAllCharts : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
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
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra E C.functionField := alg t; model t f i → 0 < m → (∀ ω, ω ∈ gs f i m ↔ ∀ U h ϑ, gen f i U h ϑ → ∃ a, ω = res i U h a • pw m ϑ))) := by
  dsimp only
  intro E _ _ C t _ _ _ X f i m hmodel _ ω
  letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t
  letI : Algebra E C.functionField :=
    ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra
  have hcomm : CategoryTheory.CategoryStruct.comp i f =
      CategoryTheory.CategoryStruct.comp t (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))) :=
    hmodel.1.w
  have hspan_eq : ∀ (U : X.Opens) (h : genericPoint C ∈ (TopologicalSpace.Opens.map i.base).obj U)
      (ϑ : KaehlerDifferential E C.functionField),
      ∀ v, v ∈ Submodule.span (NumberField.RingOfIntegers E)
        (Set.range fun a => ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ)) ↔
        ∃ a, v = ((CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom a) •
          PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ) := by
    intro U h ϑ v
    set resU := (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom
    set p := PiTensorProduct.tprod C.functionField (fun _ : Fin m => ϑ)
    have hsmul_mem : ∀ (r : NumberField.RingOfIntegers E) (a : X.presheaf.obj (Opposite.op U)),
        ∃ b : X.presheaf.obj (Opposite.op U), r • (resU a • p) = resU b • p := by
      intro r a
      let cr : X.presheaf.obj (Opposite.op U) :=
        (CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CategoryStruct.comp
            (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
            f.appTop)
          (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op)).hom r
      refine ⟨cr * a, ?_⟩
      have hcr : resU cr = algebraMap E C.functionField (algebraMap (NumberField.RingOfIntegers E) E r) := by
        have hnat : CategoryTheory.CategoryStruct.comp
            (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op) (i.app U) =
            CategoryTheory.CategoryStruct.comp i.appTop
              (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op) :=
          i.c.naturality (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op
        have hgerm : CategoryTheory.CategoryStruct.comp
            (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op)
            (C.presheaf.germ _ (genericPoint C) h) =
            C.presheaf.germ ⊤ (genericPoint C) trivial :=
          C.presheaf.germ_res (CategoryTheory.homOfLE le_top) (genericPoint C) h
        have hcomp_if : CategoryTheory.CategoryStruct.comp f.appTop i.appTop =
            CategoryTheory.CategoryStruct.comp
              (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop
              t.appTop := by
          have := congrArg (fun g : C ⟶ AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers E)) => g.appTop) hcomm
          simpa [AlgebraicGeometry.Scheme.Hom.comp_appTop] using this
        have hspec_nat : CategoryTheory.CategoryStruct.comp
            (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
            (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop =
            CategoryTheory.CategoryStruct.comp
              (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))
              (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv := by
          exact (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).symm
        have hchain : CategoryTheory.CategoryStruct.comp
            (CategoryTheory.CategoryStruct.comp
              (CategoryTheory.CategoryStruct.comp
                (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                f.appTop)
              (X.presheaf.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op))
            (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ (genericPoint C) h)) =
            CategoryTheory.CategoryStruct.comp
              (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))
              (CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop)
                (C.presheaf.germ ⊤ (genericPoint C) trivial)) := by
          calc _ = CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp
                  (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                  (CategoryTheory.CategoryStruct.comp f.appTop i.appTop))
                (CategoryTheory.CategoryStruct.comp
                  (C.presheaf.map (CategoryTheory.homOfLE (le_top : (TopologicalSpace.Opens.map i.base).obj U ≤ ⊤)).op)
                  (C.presheaf.germ _ (genericPoint C) h)) := by
                simp only [CategoryTheory.Category.assoc]
                rw [← CategoryTheory.Category.assoc (X.presheaf.map _), hnat]
                simp only [CategoryTheory.Category.assoc]
            _ = CategoryTheory.CategoryStruct.comp
                (CategoryTheory.CategoryStruct.comp
                  (CategoryTheory.CategoryStruct.comp
                    (AlgebraicGeometry.Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers E))).inv
                    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))).appTop)
                  t.appTop)
                (C.presheaf.germ ⊤ (genericPoint C) trivial) := by
                rw [hgerm, hcomp_if]
                simp only [CategoryTheory.Category.assoc]
            _ = _ := by
                rw [hspec_nat]
                simp only [CategoryTheory.Category.assoc]
        exact congrArg (fun φ => φ.hom r) hchain
      rw [map_mul, hcr, mul_smul]
      have hsm : r • (resU a • p) = (algebraMap (NumberField.RingOfIntegers E) C.functionField r) • (resU a • p) := by
        rw [algebraMap_smul]
      rw [hsm, IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers E) E C.functionField]
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun w _ => ∃ a, w = resU a • p) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [ha, hb, map_add, add_smul]⟩
      · rintro r _ _ ⟨a, ha⟩
        rcases hsmul_mem r a with ⟨b, hb⟩
        exact ⟨b, by rw [ha, hb]⟩
    · rintro ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a, rfl⟩
  simp only [Submodule.mem_iInf]
  constructor
  · intro hω U h ϑ hgen
    exact (hspan_eq U h ϑ ω).mp (hω U h ϑ hgen)
  · intro hω U h ϑ hgen
    exact (hspan_eq U h ϑ ω).mpr (hω U h ϑ hgen)

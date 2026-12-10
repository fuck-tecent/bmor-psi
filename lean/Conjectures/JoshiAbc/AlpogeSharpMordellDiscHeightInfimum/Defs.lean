import Mathlib

/-!
DL 公共定义（题面 let 的逐字搬运）

把冻结题面里的 let 定义搬成顶层 def（逐字照抄，保证 defeq），
然后把结论拆成若干块。带占位的是待做的块；其余已证。
-/

noncomputable section

namespace DLSpec

open AlgebraicGeometry CategoryTheory

abbrev Sch := AlgebraicGeometry.Scheme.{0}

abbrev Pt (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) :=
  {x : AlgebraicGeometry.Spec (CommRingCat.of F) ⟶ X //
    CategoryTheory.CategoryStruct.comp x hom = CategoryTheory.CategoryStruct.id _}

def LR {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) :=
  (algebraMap (X.presheaf.stalk y) X.functionField).range

def gn (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (_ : AlgebraicGeometry.GeometricallyIntegral hom) : ℕ :=
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := (CategoryTheory.CategoryStruct.comp
    (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv
      hom.appTop) (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra
  Module.finrank F ↥(⨅ x : X, Submodule.span F {s | ∃ c ∈ LR x, ∃ u ∈ LR x,
    s = c • KaehlerDifferential.D F X.functionField u})

def A (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    [hInt : AlgebraicGeometry.IsIntegral X] : Algebra F X.functionField :=
  (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp
    (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv hom.appTop)
      (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra

def VA {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y), algebraMap _ X.functionField a = f

def Poly (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (_ : AlgebraicGeometry.IsIntegral X) (_ : Algebra F X.functionField) (x : Pt F X hom)
    (Δ : Finset X) (u : X.functionField) (f : Polynomial F) : Prop :=
  IntermediateField.adjoin F {u} = ⊤ ∧ u ∉ LR (x.1 (IsLocalRing.closedPoint F)) ∧ f.Monic ∧
  ∀ p : Polynomial F, f ∣ p ↔ ∀ y ∈ Δ, VA y (Polynomial.aeval u p)

def IDD {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F (LaurentSeries F)}
    (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] LaurentSeries E) (μ : E) :
    Prop :=
  μ ≠ 0 ∧ (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : LaurentSeries E),
    f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
    (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1

def J {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] LaurentSeries F) :=
  Algebra.adjoin F (j '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap F K a ∈ P) →
    (∃ y ∈ P, (j y).order < 0) → f ∈ P})

def DH {F : Type} [Field F] [NumberField F] (g : ℕ) {U : Subalgebra F (LaurentSeries F)}
    (I : Ideal U) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (χ : Fin (Module.finrank F (U ⧸ I)) → U →ₐ[F] E)
    (μ : NumberField.InfinitePlace E → E) (ν : NumberField.FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : U →ₐ[F] LaurentSeries E, IDD g χ v.1 ι (μ v)) ∧
    (∀ v, ∃ ι : U →ₐ[F] LaurentSeries E, IDD g χ v.1 ι (ν v)) ∧
    {v : NumberField.FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : NumberField.InfinitePlace E, v.mult * Real.log (v (μ v)) +
      ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v))) ≤ Module.finrank F E * h

/-- 题面 DL 的第 (i) 项（多项式/根差高度）。 -/
def PartI (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (h : ℝ) :
    Prop :=
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := A F X hom
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (u : X.functionField) (f : Polynomial F)
    (n : ℕ) (α : Fin n → E),
    Poly F X hom inferInstance inferInstance x Δ u f →
    f.map (algebraMap F E) = ∏ i : Fin n, ((Polynomial.X : Polynomial E) - Polynomial.C (α i)) →
      Height.logHeight (fun p : Fin n × Fin n => α p.1 - α p.2) ≤ Module.finrank ℚ E * h

/-- 题面 DL 的第 (ii) 项（圆盘高度）。 -/
def PartII (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (h : ℝ) :
    Prop :=
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := A F X hom
  ∀ (j : X.functionField →ₐ[F] LaurentSeries F) (I : Ideal (J j)),
      0 < gn F X hom hi →
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      (∀ f (a : J j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ Δ, VA y f)) →
      DH (gn F X hom hi) I (Module.finrank ℚ F * h)

/-- 题面的 DL。 -/
def DL (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (h : ℝ) :
    Prop :=
  PartI F X hom hi x Δ h ∧ PartII F X hom hi x Δ h


end DLSpec

end

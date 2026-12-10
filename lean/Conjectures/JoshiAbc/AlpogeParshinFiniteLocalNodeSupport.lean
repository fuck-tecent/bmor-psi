import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.SmoothChart
import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.NodeRingPoint
import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.Spreading

namespace ParshinAssembly

private abbrev RingReduced (R : Type*) [CommRing R] : Prop := IsReduced R

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

private theorem reducedOfStandardSmooth {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    {f : A →+* B} (hf : f.IsStandardSmooth) : RingReduced B := by
  obtain ⟨n, g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let R := MvPolynomial (Fin n) A
  let K := FractionRing R
  let : Algebra R B := g.toAlgebra
  have he : Algebra.Etale R B := hg
  have hred : RingReduced (K ⊗[R] B) :=
    Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

private theorem reducedOfSmoothOverField {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures AlgebraicGeometry.isReduced_of_isReduced_stalk
  intro x
  obtain ⟨V, hV, U, hU, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  let : Nonempty V := ⟨⟨f x, e hx⟩⟩
  have : RingReduced (X.presheaf.obj (Opposite.op U)) := reducedOfStandardSmooth hs
  let : Algebra (X.presheaf.obj (Opposite.op U)) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact isReduced_localizationPreserves (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _
    inferInstance

theorem geometricallyReducedOfSmooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y W fst snd sq
  have : Smooth snd := MorphismProperty.of_isPullback sq (inferInstance : Smooth f)
  exact reducedOfSmoothOverField snd

end ParshinAssembly


theorem Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport : (let S := AlgebraicGeometry.Scheme;
let spec := AlgebraicGeometry.Spec;
let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : S) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : S} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : S} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : S} (t : C ⟶ spec (.of E)) (f : X ⟶ spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : S} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : S} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
let pw := (fun {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (ω : KaehlerDifferential E K) => PiTensorProduct.tprod K (fun _ : Fin m => ω));
let gen := (fun {E : Type} [Field E] {C X T : S} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ T) (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) => ∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ);
let gs := (fun {E : Type} [Field E] [NumberField E] {C X : S} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) => (⨅ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) (_ : gen f i U h ϑ), Submodule.span (ints E) (Set.range fun a => res i U h a • pw m ϑ) : Submodule (ints E) (TensorPower C.functionField m (KaehlerDifferential E C.functionField))));
let frame := (fun {E : Type} [Field E] [NumberField E] {C X : S} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) {n : ℕ} (ξ : Fin n → gs f i m) (s : Fin n → C.functionField) (t : C.functionField) => Module.finrank (ints E) (gs f i m) = n ∧ LinearIndependent (ints E) ξ ∧ Transcendental E t ∧ ∀ j, (ξ j).1 = s j • pw m (KaehlerDifferential.D E C.functionField t));
let nodeRing := (fun {A : Type} [CommRing A] (b : A) => MvPolynomial (Fin 2) A ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b});
let node := (fun {A : Type} [CommRing A] {X : S} (f : X ⟶ spec (.of A)) (y : X) (b : A) => ∃ (Y : S) (u : Y ⟶ X) (v : Y ⟶ spec (.of (nodeRing b))) (z : Y), AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ CategoryTheory.CategoryStruct.comp u f = CategoryTheory.CategoryStruct.comp v (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _))) ∧ u z = y ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal);
let thick := (fun {A : Type} [CommRing A] {X : S} (f : X ⟶ spec (.of A)) (P : Ideal A) (y : X) (m : ℕ) => ∃ π ∈ P, π ∉ P ^ 2 ∧ node f y (π ^ m));
let genus := (fun {E : Type} [Field E] (C : S) [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] => Module.finrank E ↥(⨅ x : C, let A := (algebraMap (C.presheaf.stalk x) C.functionField).range; Submodule.span E {s : KaehlerDifferential E C.functionField | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D E C.functionField u} : Submodule E (KaehlerDifferential E C.functionField)));
let stable := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : S} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (q : C ⟶ spec (.of E)) (f : X ⟶ spec (.of R)) (i : C ⟶ X) => model q f i ∧ ∀ y, ∃ n > 0, ∃ (ω : TensorPower C.functionField n (KaehlerDifferential E C.functionField)) (W : X.Opens), y ∈ W ∧ AlgebraicGeometry.IsAffineOpen W ∧ ∀ U h ϑ, gen f i U h ϑ → ∃ a, ω = res i U h a • pw n ϑ ∧ U ⊓ W = X.basicOpen a);
let Place := (fun (F : Type) [Field F] => IsDedekindDomain.HeightOneSpectrum (ints F));
let localRing := (fun {F : Type} [Field F] [NumberField F] (l : Place F) => (l.valuation F).valuationSubring);
let nodes := (fun {A : Type} [CommRing A] {X : S} (f : X ⟶ spec (.of A)) (P : Ideal A) [P.IsPrime] => {q : (spec (.of (AlgebraicClosure P.ResidueField)) ⟶ X) × ℕ // CategoryTheory.CategoryStruct.comp q.1 f = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ thick f P (q.1 (IsLocalRing.closedPoint _)) q.2});
let nu := (fun {F : Type} [Field F] [NumberField F] {C : S} (q : C ⟶ spec (.of F)) (l : Place F) => ⨅ (X : S) (f : X ⟶ spec (.of (localRing l))) (i : C ⟶ X) (_ : model q f i), ENat.card (nodes f (IsLocalRing.maximalIdeal _)));
(∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : S) (t : C ⟶ spec (.of F)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t]
  (D : S) (u : D ⟶ spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 u] [AlgebraicGeometry.IsProper u] [AlgebraicGeometry.GeometricallyIntegral u]
  (p : D ⟶ C) (X : S) (f : X ⟶ spec (.of (ints E))) (i : D ⟶ X),
  letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t;
  letI : Algebra F C.functionField := alg t;
  letI : AlgebraicGeometry.IsIntegral D := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton u;
  letI : Algebra E D.functionField := alg u;
  CategoryTheory.IsPullback p u t (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F E))) →
  2 ≤ genus (E := F) C → stable u f i →
  ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → gs f i 1) (ξ₂ : Fin n₂ → gs f i 2) s₁ s₂ t₁ t₂, frame f i 1 ξ₁ s₁ t₁ → frame f i 2 ξ₂ s₂ t₂ →
  {l | nu t l ≠ 0}.Finite)) := by
  classical
  intro S spec jac sec pre chart model ints alg res pw gen gs frame nodeRing node thick genus stable
    Place localRing nodes nu F E _ _ _ _ _ C t ht hp hi D u _ _ _ p X f i
  repeat' intro
  apply (ParshinSpreading.finite_bad_smooth_models t).subset
  intro l hl hm
  obtain ⟨M, m, j, hs, hpM, sq⟩ := hm
  let : AlgebraicGeometry.SmoothOfRelativeDimension 1 m := hs
  have : AlgebraicGeometry.Smooth m := AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 m
  have hmodel : model t m j := ⟨sq, hpM, inferInstance,
    ParshinAssembly.geometricallyReducedOfSmooth m, ParshinSmoothChart.exists_affine_chart m⟩
  let Q := nodes m (IsLocalRing.maximalIdeal _)
  have hempty : IsEmpty Q := by
    constructor
    rintro ⟨⟨q, k⟩, _, π, _, _, hn⟩
    exact ParshinNodeDescent.no_smooth_node m _ (π ^ k) hn
  have hle : nu t l ≤ ENat.card Q :=
    iInf_le_of_le M (iInf_le_of_le m (iInf_le_of_le j (iInf_le _ hmodel)))
  exact hl (bot_unique (hle.trans ((ENat.card_eq_zero_iff_empty Q).2 hempty).le))

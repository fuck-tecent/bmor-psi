import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26ThicknessUnique
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Reduction

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

/-- The geometric point and exponent pairs of the published statement form a finite type. -/
theorem finite_published_thickness_pairs :
let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let nodeRing := (fun {A : Type} [CommRing A] (b : A) => MvPolynomial (Fin 2) A ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b});
let node := (fun {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (y : X) (b : A) => ∃ (Y : AlgebraicGeometry.Scheme) (u : Y ⟶ X) (v : Y ⟶ AlgebraicGeometry.Spec (.of (nodeRing b))) (z : Y), AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ CategoryTheory.CategoryStruct.comp u f = CategoryTheory.CategoryStruct.comp v (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _))) ∧ u z = y ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal);
let thick := (fun {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (P : Ideal A) (y : X) (m : ℕ) => ∃ π ∈ P, π ∉ P ^ 2 ∧ node f y (π ^ m));
(∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (i : C ⟶ X), model t f i →
    Finite (Σ P : PrimeSpectrum A, {q : (AlgebraicGeometry.Spec (.of (AlgebraicClosure P.asIdeal.ResidueField)) ⟶ X) × ℕ // CategoryTheory.CategoryStruct.comp q.1 f = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ thick f P.asIdeal (q.1 (IsLocalRing.closedPoint _)) q.2})) := by
  dsimp only
  intro E A _ _ _ _ _ _ C t _ _ _ X f i H
  exact finite_thick_points_of_unique f (finite_geometric_points_of_model E A C t X f i H)
    (fun _ _ _ hs ht => unique_thickness hs ht)

/-- The one remaining local assertion is existence of an ordinary node chart
over the original base at every nonsmooth point. -/
theorem published_conclusion_iff_local_node_chart :
let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let nodeRing := (fun {A : Type} [CommRing A] (b : A) => MvPolynomial (Fin 2) A ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b});
let node := (fun {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (y : X) (b : A) => ∃ (Y : AlgebraicGeometry.Scheme) (u : Y ⟶ X) (v : Y ⟶ AlgebraicGeometry.Spec (.of (nodeRing b))) (z : Y), AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ CategoryTheory.CategoryStruct.comp u f = CategoryTheory.CategoryStruct.comp v (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _))) ∧ u z = y ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal);
let thick := (fun {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (P : Ideal A) (y : X) (m : ℕ) => ∃ π ∈ P, π ∉ P ^ 2 ∧ node f y (π ^ m));
(∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (i : C ⟶ X), model t f i →
    (((∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, thick f (f y).asIdeal y m) ∧ ∀ m, thick f (f y).asIdeal y m → 0 < m ∧ (∀ m', thick f (f y).asIdeal y m' → m' = m) ∧ ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → node f y (π ^ m)) ∧ Finite (Σ P : PrimeSpectrum A, {q : (AlgebraicGeometry.Spec (.of (AlgebraicClosure P.asIdeal.ResidueField)) ⟶ X) × ℕ // CategoryTheory.CategoryStruct.comp q.1 f = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ thick f P.asIdeal (q.1 (IsLocalRing.closedPoint _)) q.2})) ↔ ∀ y, ¬ (f.stalkMap y).hom.FormallySmooth → ∃ b : A, node f y b)) := by
  dsimp only
  intro E A _ _ _ _ _ _ C t _ _ _ X f i H
  have reduced := published_conclusion_iff_unique_local_thickness E A C t X f i H
  refine reduced.trans ⟨?_, ?_⟩
  · intro locals y hy
    obtain ⟨_, ⟨π,_,_,hn⟩, _⟩ := locals y hy
    exact ⟨_,hn⟩
  · intro existsChart y hy
    obtain ⟨sq, proper, _, _, _⟩ := H
    have : Smooth t := SmoothOfRelativeDimension.smooth 1 t
    have : Smooth (f.fiberToSpecResidueField (⊥ : PrimeSpectrum A)) :=
      MarkedReduction.property_generic_residue_fiber _ f t i inferInstance sq
    obtain ⟨b,hb⟩ := existsChart y hy
    obtain ⟨m,hm⟩ := exists_thickness_of_node hb
    exact ⟨m,hm,fun _ hn => unique_thickness hn hm⟩

end ParshinThickness

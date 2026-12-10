import Mathlib

/-!
# Shared interface for L-joshi-abc-alpoge-parshin-geometric-fibre-criterion

Named versions of the let-bound predicates of the frozen statement, the four
block statements (as `Prop`s), and the assembly `frozen_of_blocks`.

Blocks:
* PG1  `FwdStmt`        : model  ->  geometric fibres are smooth-or-node.
* PG2a `GeomRedStmt`    : reverse, `GeometricallyReduced f`.
* PG2b `SmoothChartStmt`: reverse, chart at points with formally smooth stalk map.
* PG3  `NodeChartStmt`  : reverse, chart at points with non-smooth stalk map.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre

/-- Jacobian of the frozen statement (row 0 is `p`, rows `1..n` the relations). -/
noncomputable abbrev jac {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det

/-- The chart predicate of the frozen statement, verbatim. -/
abbrev Chart {X T : Scheme.{0}} (f : X ⟶ T) (U : X.Opens)
    (δ : X.presheaf.obj (Opposite.op U) → X.presheaf.obj (Opposite.op U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ (TopologicalSpace.Opens.map f.base).obj V),
    IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation (T.presheaf.obj (Opposite.op V)) (X.presheaf.obj (Opposite.op U))
        (X.presheaf.obj (Opposite.op U)),
      (∀ a, d a = δ a) ∧
      (∃ (n : ℕ) (P : Algebra.Presentation (T.presheaf.obj (Opposite.op V))
          (X.presheaf.obj (Opposite.op U)) (Fin (n + 1)) (Fin n)),
        ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧
      Algebra.FormallyUnramified (T.presheaf.obj (Opposite.op V))
        (X.presheaf.obj (Opposite.op U) ⧸ Ideal.span (Set.range d))

/-- Every point has a chart. -/
abbrev AllCharts {X T : Scheme.{0}} (f : X ⟶ T) : Prop :=
  ∀ y, ∃ U δ, y ∈ U ∧ Chart f U δ

/-- Cartesian generic fibre. -/
abbrev Cart {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) (f : X ⟶ Spec (.of R)) (i : C ⟶ X) : Prop :=
  IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap R E)))

/-- The model predicate of the frozen statement. -/
abbrev Model {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) (f : X ⟶ Spec (.of R)) (i : C ⟶ X) : Prop :=
  Cart t f i ∧ IsProper f ∧ Flat f ∧ GeometricallyReduced f ∧ AllCharts f

/-- `A[x0,x1]/(x0 x1 - b)`. -/
abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b}

/-- The node predicate of the frozen statement, verbatim. -/
abbrev Node {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) (y : X) (b : A) :
    Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ X) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y),
    Etale u ∧ Etale v ∧ u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧
    u z = y ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

/-- Every geometric fibre is smooth or has a split node at each point. -/
abbrev GeomFibres {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
    (y : ↥(pullback f o)),
    ((pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ Node (pullback.snd f o) y 0

/-- Right-hand side of the frozen iff. -/
abbrev Rhs {E A : Type} [Field E] [CommRing A] [Algebra A E] {C X : Scheme.{0}}
    (t : C ⟶ Spec (.of E)) (f : X ⟶ Spec (.of A)) (i : C ⟶ X) : Prop :=
  Cart t f i ∧ IsProper f ∧ Flat f ∧ GeomFibres f

/-! ## Block statements -/

/-- PG1 (forward). -/
def FwdStmt : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
    Model t f i → GeomFibres f

/-- PG2a (reverse, geometric reducedness). -/
def GeomRedStmt : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
    Cart t f i → IsProper f → Flat f → GeomFibres f → GeometricallyReduced f

/-- PG2b (reverse, chart at a point whose stalk map is formally smooth). -/
def SmoothChartStmt : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
    Cart t f i → IsProper f → Flat f → GeomFibres f →
    ∀ y : X, (f.stalkMap y).hom.FormallySmooth → ∃ U δ, y ∈ U ∧ Chart f U δ

/-- PG3 (reverse, chart at a point whose stalk map is not formally smooth). -/
def NodeChartStmt : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
    Cart t f i → IsProper f → Flat f → GeomFibres f →
    ∀ y : X, ¬ (f.stalkMap y).hom.FormallySmooth → ∃ U δ, y ∈ U ∧ Chart f U δ

/-! ## Assembly -/

theorem iff_of_blocks (h1 : FwdStmt) (h2 : GeomRedStmt) (h3 : SmoothChartStmt)
    (h4 : NodeChartStmt) :
    ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
      [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
      [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
      Model t f i ↔ Rhs t f i := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i
  constructor
  · intro hm
    exact ⟨hm.1, hm.2.1, hm.2.2.1, h1 E A C t X f i hm⟩
  · rintro ⟨hc, hp, hfl, hg⟩
    refine ⟨hc, hp, hfl, h2 E A C t X f i hc hp hfl hg, fun y => ?_⟩
    by_cases hy : (f.stalkMap y).hom.FormallySmooth
    · exact h3 E A C t X f i hc hp hfl hg y hy
    · exact h4 E A C t X f i hc hp hfl hg y hy

/-- The frozen statement, verbatim, from the four blocks. -/
theorem frozen_of_blocks (h1 : FwdStmt) (h2 : GeomRedStmt) (h3 : SmoothChartStmt)
    (h4 : NodeChartStmt) : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let nodeRing := (fun {A : Type} [CommRing A] (b : A) => MvPolynomial (Fin 2) A ⧸ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b});
let node := (fun {A : Type} [CommRing A] {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (y : X) (b : A) => ∃ (Y : AlgebraicGeometry.Scheme) (u : Y ⟶ X) (v : Y ⟶ AlgebraicGeometry.Spec (.of (nodeRing b))) (z : Y), AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧ CategoryTheory.CategoryStruct.comp u f = CategoryTheory.CategoryStruct.comp v (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A _))) ∧ u z = y ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal);
(∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (i : C ⟶ X), model t f i ↔ CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (o : AlgebraicGeometry.Spec (.of k) ⟶ AlgebraicGeometry.Spec (.of A)) (y : ↥(CategoryTheory.Limits.pullback f o)), ((CategoryTheory.Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ node (CategoryTheory.Limits.pullback.snd f o) y 0)) :=
  iff_of_blocks h1 h2 h3 h4

end ParshinFibre

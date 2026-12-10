import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Count
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Sec26Fibre

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

/-- Finiteness of geometric singular points, under the website's original model assumptions. -/
theorem finite_geometric_points_of_model :
let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of A)) (i : C ⟶ X), model t f i →
    Finite (Σ P : PrimeSpectrum A, {p : Spec (.of (GeometricField P)) ⟶ X //
        p ≫ f = geometricOrigin P ∧ ¬ (f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}) := by
  dsimp only
  intro E A _ _ _ _ _ _ C t _ _ _ X f i H
  obtain ⟨sq, proper, _, _, charts⟩ := H
  have : Smooth t := SmoothOfRelativeDimension.smooth 1 t
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact finite_geometric_singular_support f (finite_singular_primes t f i sq)
    (fun P => finite_nonsmooth_geometric_points f (geometricOrigin P) charts)

end ParshinThickness

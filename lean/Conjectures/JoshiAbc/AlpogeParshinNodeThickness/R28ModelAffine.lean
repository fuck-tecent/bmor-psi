import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27AffineReduction
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfacePoint
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceUnramified

open AlgebraicGeometry CategoryTheory Algebra MvPolynomial ParshinJacobian

namespace ParshinThickness.R28

private theorem smooth_of_no_relations {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (P : Presentation A B (Fin (0+1)) (Fin 0)) : Algebra.Smooth A B := by
  let Q : PreSubmersivePresentation A B (Fin (0+1)) (Fin 0) :=
    { P with map := Fin.elim0, map_inj := fun i => i.elim0 }
  let W : SubmersivePresentation A B (Fin (0+1)) (Fin 0) :=
    { Q with jacobian_isUnit := by rw [Q.jacobian_eq_jacobiMatrix_det,Matrix.det_isEmpty,map_one]; exact isUnit_one }
  have := W.isStandardSmooth
  infer_instance

noncomputable abbrev geomPrime {A B k : Type} [CommRing A] [CommRing B] [Field k]
    [Algebra A B] [Algebra A k] (q : B →ₐ[A] k) : PrimeSpectrum B :=
  ⟨RingHom.ker q.toRingHom, RingHom.ker_isPrime _⟩

local instance {A B k : Type} [CommRing A] [CommRing B] [Field k]
    [Algebra A B] [Algebra A k] (q : B →ₐ[A] k) : (geomPrime q).asIdeal.IsPrime :=
  (geomPrime q).isPrime

/-- A single smooth surface cut out by the retained relations, at a chosen
geometric point where its complementary minor is invertible. -/
def ModelSurfaceCase : Prop :=
  ∀ (A B k : Type) [CommRing A] [CommRing B] [Field k] [IsAlgClosed k]
    [Algebra A B] [Algebra A k] (n : ℕ)
    (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (q : B →ₐ[A] k)
    (d : Derivation A B B),
    (∀ p, d (aeval P.val p) = aeval P.val (determinant P.relation p)) →
    FormallyUnramified A (B ⧸ Ideal.span (Set.range d)) →
    (¬ Algebra.IsSmoothAt A (geomPrime q).asIdeal) →
    ∀ (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)),
      q (Surface.toCurve P i (Surface.minor P i a j)) ≠ 0 →
      LiftedNode (Spec.map (CommRingCat.ofHom (algebraMap A B))) (geomPrime q)

theorem affine_of_surface_case (H : ModelSurfaceCase) {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (p : PrimeSpectrum B) (hns : ¬ Algebra.IsSmoothAt A p.asIdeal)
    {n : ℕ} (P : Presentation A B (Fin (n+1)) (Fin n)) (d : Derivation A B B)
    (hd : ∀ f, d (aeval P.val f) = aeval P.val (determinant P.relation f))
    (hu : FormallyUnramified A (B ⧸ Ideal.span (Set.range d))) :
    LiftedNode (Spec.map (CommRingCat.ofHom (algebraMap A B))) p := by
  classical
  cases n with
  | zero =>
    have := smooth_of_no_relations P
    exact False.elim (hns inferInstance)
  | succ n =>
    let k := AlgebraicClosure p.asIdeal.ResidueField
    let q : B →ₐ[A] k := IsScalarTower.toAlgHom A B k
    have eq : geomPrime q = p := by
      apply PrimeSpectrum.ext
      change RingHom.ker (algebraMap B k) = p.asIdeal
      rw [IsScalarTower.algebraMap_eq B p.asIdeal.ResidueField k, RingHom.ker_comp_of_injective]
      · exact Ideal.ker_algebraMap_residueField p.asIdeal
      · exact (algebraMap p.asIdeal.ResidueField k).injective
    have hns' : ¬ Algebra.IsSmoothAt A (geomPrime q).asIdeal := by
      change geomPrime q ∉ Algebra.smoothLocus A B
      rw [eq]
      exact hns
    letI : (RingHom.ker q.toRingHom).IsPrime := RingHom.ker_isPrime _
    obtain ⟨i,a,j,hminor⟩ := Surface.localized_at_nonsmooth P q hns' d hd hu
    exact eq ▸ H A B k n P q d hd hu hns' i a j hminor

end ParshinThickness.R28

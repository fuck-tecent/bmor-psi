import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.Field
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace ParshinThickness

theorem finite_geometric_points_of_unramified (R S k : Type*) [CommRing R] [CommRing S]
    [Field k] [Algebra R S] [Algebra R k] [Algebra.FiniteType R S]
    [Algebra.FormallyUnramified R S] : Finite (S →ₐ[R] k) := by
  have : Module.Finite k (k ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free k _
  exact Finite.of_injective (Algebra.TensorProduct.liftEquivRight (R := R) (S := k) (B := S) k)
    (Algebra.TensorProduct.liftEquivRight (R := R) (S := k) (B := S) k).injective

theorem finite_geometric_points_annihilating_derivation {R S k : Type*}
    [CommRing R] [CommRing S] [Field k] [Algebra R S] [Algebra R k] [Algebra.FiniteType R S]
    (d : S → S) [Algebra.FormallyUnramified R (S ⧸ Ideal.span (Set.range d))] :
    Finite {g : S →ₐ[R] k // ∀ x, g (d x) = 0} := by
  let I := Ideal.span (Set.range d)
  have := finite_geometric_points_of_unramified R (S ⧸ I) k
  have van (g : {g : S →ₐ[R] k // ∀ x, g (d x) = 0}) (x : S) (hx : x ∈ I) : g.val x = 0 := by
    have hle : I ≤ RingHom.ker g.val.toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact g.property i)
    exact hle hx
  let inject (g : {g : S →ₐ[R] k // ∀ x, g (d x) = 0}) : S ⧸ I →ₐ[R] k :=
    Ideal.Quotient.liftₐ I g.val (van g)
  refine Finite.of_injective inject ?_
  intro x y h
  apply Subtype.ext
  exact (Ideal.Quotient.liftₐ_comp I x.val _).symm.trans
    ((congrArg (fun f : S ⧸ I →ₐ[R] k => f.comp (Ideal.Quotient.mkₐ R I)) h).trans
      (Ideal.Quotient.liftₐ_comp I y.val _))

end ParshinThickness

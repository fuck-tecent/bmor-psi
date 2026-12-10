import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27CriticalTaylor
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfacePlane
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceSection

open Algebra MvPolynomial
open scoped TensorProduct

namespace ParshinThickness.Critical

variable {A : Type} [CommRing A]

section Tensor
variable {E S : Type} [CommRing E] [CommRing S] [Algebra A E] [Algebra A S]

noncomputable def retraction (f : S →ₐ[A] E) : (E ⊗[A] S) →ₐ[E] E :=
  Algebra.TensorProduct.lift (AlgHom.id E E) f (fun _ _ => Commute.all _ _)

@[simp] theorem retraction_tmul (f : S →ₐ[A] E) (e : E) (x : S) :
    retraction f (e ⊗ₜ[A] x) = e * f x := Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem retraction_restrictScalars (f : S →ₐ[A] E) :
    (retraction f).restrictScalars A = Algebra.TensorProduct.lift (AlgHom.id A E) f
      (fun _ _ => Commute.all _ _) := by
  ext
  all_goals simp [retraction]

noncomputable def centered (f : S →ₐ[A] E) (x : S) : E ⊗[A] S :=
  1 ⊗ₜ[A] x - f x ⊗ₜ[A] 1

@[simp] theorem retraction_centered (f : S →ₐ[A] E) (x : S) : retraction f (centered f x) = 0 := by
  simp [centered]

theorem centered_mem_kernel (f : S →ₐ[A] E) (x : S) :
    centered f x ∈ RingHom.ker (retraction f).toRingHom := retraction_centered f x

theorem centered_mem_square (f : S →ₐ[A] E) (x : S) (h : Square.TensorDifferenceInSquare f x) :
    centered f x ∈ (RingHom.ker (retraction f).toRingHom)^2 := by
  have eq := congrArg AlgHom.toRingHom (retraction_restrictScalars f)
  change (retraction f).toRingHom = _ at eq
  rw [eq]
  exact h

variable {k : Type} [Field k] [Algebra A k]

noncomputable def fieldPoint (f : S →ₐ[A] E) (e : E →ₐ[A] k) : (E ⊗[A] S) →ₐ[A] k :=
  e.comp ((retraction f).restrictScalars A)

@[simp] theorem fieldPoint_tmul (f : S →ₐ[A] E) (e : E →ₐ[A] k) (c : E) (x : S) :
    fieldPoint f e (c ⊗ₜ[A] x) = e (c * f x) := by
  change e (retraction f _) = _
  rw [retraction_tmul]

@[simp] theorem fieldPoint_centered (f : S →ₐ[A] E) (e : E →ₐ[A] k) (x : S) :
    fieldPoint f e (centered f x) = 0 := by
  change e (retraction f _) = _
  rw [retraction_centered, map_zero]

end Tensor

section Model
variable {B k : Type} [CommRing B] [Algebra A B] [Field k] [Algebra A k] {n : ℕ}
variable (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
  (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable abbrev ModelRetraction :=
  retraction (criticalSurface27 P i a j)

theorem centered_equation :
    centered (criticalSurface27 P i a j) (Surface.localEquation P i a j) ∈
    (RingHom.ker (ModelRetraction P i a j).toRingHom)^2 :=
  centered_mem_square _ _ (Square.tensor_equation_minus_value_mem_sq P i a j)

theorem lift_field_point (q : B →ₐ[A] k) (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P)))) :
    ∃ e : CriticalBase27 P i a j →ₐ[A] k,
      ∀ p : P.Ring, fieldPoint (criticalSurface27 P i a j) e
        ((1 : CriticalBase27 P i a j) ⊗ₜ[A]
          (algebraMap (Surface.Ambient P i) (Surface.LocalSurface P i a j) (Ideal.Quotient.mk _ p))) =
          q ((aeval P.val) p) := by
  obtain ⟨e,he⟩ := critical_surface_point P i a j q hm hu hun
  refine ⟨e, fun p => ?_⟩
  rw [fieldPoint_tmul, one_mul, criticalCoordinate27_ambient]
  have eq : e.comp (aeval (criticalCoordinate27 P i a j)) = q.comp (aeval P.val) := by
    ext l
    simpa using he l
  exact AlgHom.congr_fun eq p

end Model
end ParshinThickness.Critical

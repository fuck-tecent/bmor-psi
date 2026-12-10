import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28CriticalSquare

open Algebra MvPolynomial
open scoped TensorProduct
namespace ParshinThickness.Critical

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k] {n : ℕ}
variable (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
  (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

theorem lift_field_point_agrees_cut (q : B →ₐ[A] k) (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P))))
    (hunit : IsUnit (q (Surface.toCurve P i (Surface.minor P i a j)))) :
    ∃ e : CriticalBase27 P i a j →ₐ[A] k, e.comp (criticalSurface27 P i a j) =
      ((IsLocalization.Away.liftAlgHom (Surface.toCurve P i (Surface.minor P i a j)) hunit) :
        Surface.LocalCurve P i a j →ₐ[A] k).comp (Surface.cut P i a j) := by
  obtain ⟨e,he⟩ := lift_field_point P i a j q hm hu hun
  refine ⟨e,?_⟩
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (.powers (Surface.minor P i a j))
  apply RingHom.ext
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  let z := Ideal.Quotient.mk (Surface.ideal P i) p
  change e (criticalSurface27 P i a j (algebraMap (Surface.Ambient P i) _ z)) =
    IsLocalization.Away.lift (g := q.toRingHom) _ hunit
      (Surface.cut P i a j (algebraMap (Surface.Ambient P i) _ z))
  have hleft := he p
  rw [fieldPoint_tmul, one_mul] at hleft
  rw [hleft]
  simp only [Surface.cut, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq,
    IsLocalization.Away.lift_eq]
  rfl

end ParshinThickness.Critical

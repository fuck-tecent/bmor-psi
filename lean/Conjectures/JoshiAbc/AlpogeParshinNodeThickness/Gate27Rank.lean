import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27Minor
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27Linear
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27Tangent
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Sec26CriticalLocus

open Algebra MvPolynomial Matrix ParshinJacobian
open scoped BigOperators

namespace ParshinThickness

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]

noncomputable def fibreJacobian {n : ℕ} (P : Presentation A B (Fin (n+1)) (Fin n))
    (q : B →ₐ[A] k) : Matrix (Fin n) (Fin (n+1)) k :=
  Matrix.of fun i j => (q.comp (aeval P.val)) (pderiv j (P.relation i))

/-- At a geometric singular point the presentation loses at most one
independent equation.  The witness is an explicitly indexed, nonzero minor. -/
theorem exists_subminor_ne_zero_of_unramified {n : ℕ}
    (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (q : B →ₐ[A] k)
    (hm : ∀ j, q (maximalMinor P j) = 0)
    (hu : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P)))) :
    ∃ (a : Fin (n+1+1)) (i j : Fin (n+1)),
      ((fibreJacobian P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det ≠ 0 := by
  classical
  by_contra! h
  let g := q.comp (aeval P.val)
  obtain ⟨v,hv,hJ⟩ := exists_jacobian_kernel_vector (fibreJacobian P q)
  apply hv
  apply tangent_zero_of_chart_minor_derivatives P q hm hu v
  · intro i
    simpa only [direction_apply, Matrix.mulVec, dotProduct, fibreJacobian, Matrix.of_apply, Pi.zero_apply, mul_comm]
      using congrFun hJ i
  · intro a
    rw [direction_apply]
    apply Finset.sum_eq_zero
    intro l _
    suffices hh : g (pderiv l (minorPolynomial27 P a)) = 0 by
      change v l * g _ = 0
      rw [hh, mul_zero]
    let M := Matrix.of fun (i j : Fin (n+1)) => pderiv (a.succAbove j) (P.relation i)
    apply eval_deriv_det_eq_zero g.toRingHom (pderiv l) M
    intro i j
    rw [RingHom.map_det_submatrix]
    exact h a i j

theorem exists_subminor_at_nonsmooth {n : ℕ}
    (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (q : B →ₐ[A] k)
    [(RingHom.ker q.toRingHom).IsPrime]
    (hns : ¬ Algebra.IsSmoothAt A (RingHom.ker q.toRingHom))
    (d : Derivation A B B) (hd : ∀ p, d (aeval P.val p) = aeval P.val (determinant P.relation p))
    (hu : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range d))) :
    ∃ (a : Fin (n+1+1)) (i j : Fin (n+1)),
      ((fibreJacobian P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det ≠ 0 := by
  rw [chart_ideal_eq_maximal_minors P d hd] at hu
  apply exists_subminor_ne_zero_of_unramified P q _ hu
  intro j
  have h := derivation_vanishes_at_critical_point P q hns (P.val j)
  rw [signed_minor_on_coordinate, map_mul, mul_eq_zero] at h
  exact h.resolve_left (((isUnit_neg_one (α := B)).pow (j : ℕ)).map q.toMonoidHom).ne_zero

end ParshinThickness

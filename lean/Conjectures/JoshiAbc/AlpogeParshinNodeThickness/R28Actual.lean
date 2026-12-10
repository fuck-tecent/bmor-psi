import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28ModelTransport
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28CriticalPoint
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28SectionNode

open AlgebraicGeometry CategoryTheory Algebra MvPolynomial ParshinJacobian

namespace ParshinThickness.R28

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
variable {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
  (q : B →ₐ[A] k) (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

local instance : (geomPrime q).asIdeal.IsPrime := (geomPrime q).isPrime

theorem critical_data_from_chart (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (determinant P.relation p))
    (hu : FormallyUnramified A (B ⧸ Ideal.span (Set.range d)))
    (hns : ¬ Algebra.IsSmoothAt A (geomPrime q).asIdeal)
    (hp : q (Surface.toCurve P i (Surface.minor P i a j)) ≠ 0) :
    (∀ l, q (maximalMinor P l) = 0) ∧
      IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det ∧
      FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P))) := by
  have : (RingHom.ker q.toRingHom).IsPrime := RingHom.ker_isPrime _
  refine ⟨?_, ?_, ?_⟩
  · intro l
    have h := derivation_vanishes_at_critical_point P q hns (P.val l)
    rw [signed_minor_on_coordinate, map_mul, mul_eq_zero] at h
    exact h.resolve_left (((isUnit_neg_one (α := B)).pow (l : ℕ)).map q.toMonoidHom).ne_zero
  · rw [Surface.minor_at_point] at hp
    exact isUnit_iff_ne_zero.mpr hp
  · rwa [chart_ideal_eq_maximal_minors P d hd] at hu

/-- The critical section made from the original relations supplies a nodal chart
over the exact geometric point from which the complementary minor was chosen. -/
theorem modelSurfaceCase : ModelSurfaceCase := by
  intro A B k _ _ _ _ _ _ n P q d hd hu hns i a j hp
  obtain ⟨hm, hdet, hun⟩ := critical_data_from_chart P q i a j d hd hu hns hp
  have hunit : IsUnit (q (Surface.toCurve P i (Surface.minor P i a j))) := isUnit_iff_ne_zero.mpr hp
  let γ : Surface.LocalCurve P i a j →ₐ[A] k := IsLocalization.Away.liftAlgHom _ hunit
  let eqv := Surface.hypersurfaceEquiv P i a j
  let ev := γ.comp eqv.toAlgHom
  obtain ⟨e,he⟩ := Critical.lift_field_point_agrees_cut P i a j q hm hdet hun hunit
  apply lift_from_selected_hypersurface P q i a j ev
  · intro b
    change γ (eqv (eqv.symm (algebraMap B _ b))) = q b
    rw [eqv.apply_symm_apply]
    exact IsLocalization.Away.lift_eq (g := q.toRingHom) _ hunit b
  · apply liftedNode_of_section_square _ (Surface.etale_planeCoords P i a j)
      (criticalSurface27 P i a j) e _ (Critical.centered_equation P i a j)
      (Surface.critical_quotient_unramified P i a j d hd hu)
    intro s
    change γ (Surface.cut P i a j s) = 0 ↔ e (criticalSurface27 P i a j s) = 0
    rw [show e (criticalSurface27 P i a j s) = γ (Surface.cut P i a j s) from AlgHom.congr_fun he s]

end ParshinThickness.R28

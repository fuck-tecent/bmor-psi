import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27Surface
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27Rank

open Algebra MvPolynomial

namespace ParshinThickness.Surface

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
variable {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (q : B →ₐ[A] k)
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

theorem minor_at_point : q (toCurve P i (minor P i a j)) =
    ((fibreJacobian P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det := by
  classical
  let F := ambientPresentation P i a j
  change q (toCurve P i F.jacobian) = _
  rw [F.jacobian_eq_jacobiMatrix_det]
  change q (toCurve P i (Ideal.Quotient.mk _ F.jacobiMatrix.det)) = _
  rw [toCurve_mk]
  change (q.comp (aeval P.val)).toRingHom _ = _
  rw [RingHom.map_det, ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext r c
  simp [PreSubmersivePresentation.jacobiMatrix_apply, F, ambientPresentation,
    Presentation.naive, fibreJacobian, retained]

theorem localized_at_nonsmooth [hprime : (RingHom.ker q.toRingHom).IsPrime]
    (hns : ¬ Algebra.IsSmoothAt A (RingHom.ker q.toRingHom))
    (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (ParshinJacobian.determinant P.relation p))
    (hu : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range d))) :
    ∃ (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1)),
      q (toCurve P i (minor P i a j)) ≠ 0 := by
  obtain ⟨a,i,j,h⟩ := exists_subminor_at_nonsmooth P q hns d hd hu
  exact ⟨i,a,j, (minor_at_point P q i a j).symm ▸ h⟩

end ParshinThickness.Surface

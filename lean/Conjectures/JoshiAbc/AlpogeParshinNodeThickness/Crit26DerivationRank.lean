import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace ParshinNodeThickness

/-- A relation satisfied by both coordinates of every vector in the image
of an injective endomorphism of a free module of rank two is zero.
The coefficient ring may contain nilpotents and may have infinite length. -/
theorem coefficients_zero_of_injective_coordinate_pair {B : Type*} [CommRing B]
    (L : (Fin 2 → B) →ₗ[B] (Fin 2 → B)) (hL : Function.Injective L)
    (a b : B) (h : ∀ v, a * L v 0 + b * L v 1 = 0) : a = 0 ∧ b = 0 := by
  classical
  let A := LinearMap.toMatrix' L
  have hm : Function.Injective A.mulVec := by
    intro v w he
    apply hL
    simpa only [A, LinearMap.toMatrix'_mulVec] using he
  have hv : Function.Injective A.vecMul :=
    Matrix.vecMul_injective_iff.mpr
      (Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hm)).linearIndependent_row
  let coeffs : Fin 2 → B := ![a, b]
  have hrow : A.vecMul coeffs = 0 := by
    funext j
    simpa [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two, coeffs, LinearMap.toMatrix'_apply]
      using h (Pi.single j 1)
  have heq : coeffs = 0 := hv (by simpa using hrow)
  exact ⟨congrFun heq 0, congrFun heq 1⟩

end ParshinNodeThickness

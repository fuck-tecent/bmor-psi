import Conjectures.PlanarJacobian.DegreeWindowReduction.Standard
import Mathlib.Tactic.Ring

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]

-- The two-variable chain rule from PlaneCoordinate.derivative_bind
-- (CoordinateComponent.lean), specialized here to avoid importing Mathlib.
private theorem orbit_chain (G : Fin 2 → MvPolynomial (Fin 2) k)
    (P : MvPolynomial (Fin 2) k) (i : Fin 2) :
    pderiv i (bind₁ G P) =
      pderiv i (G 0) * bind₁ G (pderiv 0 P) +
      pderiv i (G 1) * bind₁ G (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private theorem orbit_det (G : Fin 2 → MvPolynomial (Fin 2) k)
    (U V : MvPolynomial (Fin 2) k) :
    pderiv 0 (bind₁ G U) * pderiv 1 (bind₁ G V) -
      pderiv 1 (bind₁ G U) * pderiv 0 (bind₁ G V) =
    (pderiv 0 (G 0) * pderiv 1 (G 1) - pderiv 1 (G 0) * pderiv 0 (G 1)) *
      bind₁ G (pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V) := by
  simp only [orbit_chain, map_sub, map_mul]
  ring

theorem unit_after_substitution {G F : Fin 2 → MvPolynomial (Fin 2) k}
    (h : (fun i => bind₁ G (F i)) = X) {U V : MvPolynomial (Fin 2) k}
    (hj : IsUnit (pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V)) :
    IsUnit (pderiv 0 (bind₁ G U) * pderiv 1 (bind₁ G V) -
      pderiv 1 (bind₁ G U) * pderiv 0 (bind₁ G V)) := by
  have h₀ : bind₁ G (F 0) = X 0 := congrFun h 0
  have h₁ : bind₁ G (F 1) = X 1 := congrFun h 1
  have eq := (orbit_det G (F 0) (F 1)).symm
  rw [h₀, h₁] at eq
  simp only [pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), one_mul, zero_mul, sub_zero] at eq
  rw [orbit_det]
  refine IsUnit.mul ?_ (hj.map (bind₁ G))
  exact ⟨⟨_, _, eq, (mul_comm _ _).trans eq⟩, rfl⟩

end DegreeWindow

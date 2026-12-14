import Mathlib.Tactic.FinCases
import Conjectures.PlanarJacobian.DegreeWindowReduction.Orbit
import Conjectures.PlanarJacobian.DegreeWindowReduction.OrbitJac

noncomputable section
namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]

structure MinimalPair (P Q : MvPolynomial (Fin 2) k) : Prop where
  jacobian : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q)
  bad : ¬ invertiblePair P Q
  least : ∀ H J, Mutual H J → P.totalDegree + Q.totalDegree ≤
    (bind₁ H P).totalDegree + (bind₁ H Q).totalDegree

theorem minimal_representative {U V : MvPolynomial (Fin 2) k}
    (hj : IsUnit (pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V))
    (bad : ¬ invertiblePair U V) :
    ∃ G F, Mutual G F ∧ MinimalPair (bind₁ G U) (bind₁ G V) ∧
      0 < (F 0).totalDegree ∧ 0 < (F 1).totalDegree ∧
      bind₁ F (bind₁ G U) = U ∧ bind₁ F (bind₁ G V) = V := by
  obtain ⟨G,F,h,m⟩ := minimum_pair_degree U V
  exact ⟨G,F,h,⟨unit_after_substitution h.1 hj,h.bad bad,m⟩,
    h.inverse_positive 0,h.inverse_positive 1,h.symm.restore U,h.symm.restore V⟩

/-- The horizontal coordinate is changed when the top monomial is a pure y power. -/
theorem triangular_mutual (c : k) (r : ℕ) :
    Mutual (k := k) ![X 0 - C c * X 1 ^ r, X 1] ![X 0 + C c * X 1 ^ r, X 1] := by
  constructor <;> funext i <;> fin_cases i <;> simp

theorem MinimalPair.shear_bound {P Q : MvPolynomial (Fin 2) k} (s : MinimalPair P Q)
    (c : k) (r : ℕ) :
    let H : Fin 2 → MvPolynomial (Fin 2) k := ![X 0 - C c * X 1 ^ r, X 1]
    P.totalDegree + Q.totalDegree ≤ (bind₁ H P).totalDegree + (bind₁ H Q).totalDegree :=
  s.least _ _ (triangular_mutual c r)

end DegreeWindow

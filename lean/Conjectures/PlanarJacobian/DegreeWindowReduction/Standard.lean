import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains
import Conjectures.PlanarJacobian.DegreeWindowReduction.Rectangle
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace DegreeWindow
open MvPolynomial

variable {k : Type*} [Field k]

def invertiblePair (P Q : MvPolynomial (Fin 2) k) : Prop :=
  ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
    (fun i => bind₁ ![P, Q] (G i)) = X ∧
    (fun i => bind₁ G (![P, Q] i)) = X

structure Standard (P Q : MvPolynomial (Fin 2) k) (a b : ℕ) : Prop where
  positive : 0 < a
  order : a < b
  jacobian : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q)
  bad : ¬ invertiblePair P Q
  left : ∀ e ∈ P.support, e 0 ≤ 2*a ∧ e 1 ≤ 2*b
  right : ∀ e ∈ Q.support, e 0 ≤ 3*a ∧ e 1 ≤ 3*b
  leftTop : ∃ e ∈ P.support, e 0 = 2*a ∧ e 1 = 2*b
  rightTop : ∃ e ∈ Q.support, e 0 = 3*a ∧ e 1 = 3*b
  vertical : ∀ e ∈ P.support, e 0 = 2*a → e 0 < e 1

/-- A positive-degree inverse substitution and a chain suffice for the
degree test. No assumption about preservation of total degrees is needed. -/
theorem classify_standard {P Q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (s : Standard P Q a b) (chain : Chain.Complete (Chain.start a b))
    (F : Fin 2 → MvPolynomial (Fin 2) k)
    (h0 : 0 < (F 0).totalDegree) (h1 : 0 < (F 1).totalDegree)
    (deg : (bind₁ F P).totalDegree = 72) :
    (F 0).totalDegree = 1 ∧ (F 1).totalDegree = 1 ∧
      ((a = 8 ∧ b = 28) ∨ (a = 9 ∧ b = 27)) := by
  rw [rectangle_degree P (2*a) (2*b) s.left s.leftTop F h0 h1] at deg
  exact Chain.recover s.positive s.order h0 h1 deg chain

end DegreeWindow

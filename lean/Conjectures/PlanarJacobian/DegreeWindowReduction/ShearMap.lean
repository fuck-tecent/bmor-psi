import Conjectures.PlanarJacobian.DegreeWindowReduction.Slice

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra Polynomial
variable {k : Type*} [Field k]

/-- In the row coordinate the terms containing both y-degrees cancel. -/
def rowBracket (w v : ℤ) (p q : k[X]) : k[X] :=
  C (v : k) * (p.derivative * q) - C (w : k) * (p * q.derivative)

theorem rowBracket_monomials (w v : ℤ) (i j : ℕ) (a b : k) :
    rowBracket w v (monomial i a) (monomial j b) =
      monomial (i + j - 1) (((v : k) * i - (w : k) * j) * a * b) :=
  lineBracket_monomials w v i j a b

theorem shear_four_jac {F G : L k} {c : k} (α : k)
    (hj : jac F G = single (0, 0) c) :
    ∃ F' G', ShearFour α F F' ∧ ShearFour α G G' ∧ jac F' G' = single (0, 0) c :=
  shift_jac 4 α hj

end DegreeWindow

import Mathlib

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

/- Arithmetic tactics and congruence lemmas use the typeclass operation. -/
theorem natRemainder_eq (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

theorem intRemainder_eq (a b : ℤ) : Int.emod a b = HMod.hMod a b := rfl

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

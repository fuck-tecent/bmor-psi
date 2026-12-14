import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.ValuativePairs
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.contracts
open Polynomial
variable {B : Type} [CommRing B]

/-- Generic univariate Newton criterion over a ring. -/
lemma correct (q : B[X]) (x e : B) (he : q.eval x = e * ((derivative q).eval x)^2)
    (small : ∀ g : B[X], ∃ t, t = -1 + e * g.eval t) :
    ∃ y, q.eval y = 0 ∧ e ∣ y-x := by
  let d := (derivative q).eval x
  let r := (taylor x q).divX.divX
  have eq (z : B) : q.eval (z+x) = (r.eval z * z + d) * z + e*d^2 := by
    have s := divX_mul_X_add (taylor x q)
    conv_lhs at s => lhs; lhs; rw [← divX_mul_X_add (taylor x q).divX]
    rw [coeff_divX, taylor_coeff_zero, taylor_coeff_one, he] at s
    rw [← taylor_eval]
    conv_lhs => rw [← s]
    simp [d, r]
  obtain ⟨t, ht⟩ := small (-(r.comp (C (e*d) * X) * X^2))
  rw [eval_neg, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_pow, eval_X] at ht
  refine ⟨e*d*t + x, ?_, by rw [add_sub_cancel_right, mul_assoc]; exact dvd_mul_right ..⟩
  rw [eq]
  linear_combination e * d^2 * ht

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.contracts

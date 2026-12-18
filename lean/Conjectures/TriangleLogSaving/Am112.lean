import Conjectures.TriangleLogSaving.Am112.AmEnvelope
import Conjectures.TriangleLogSaving.Am112.AmShift

/- Independent unconditional proof. Center the two divisibility indicators at
every small prime; multiply over squarefree moduli of bounded size, then
square. Distinct moduli give zero complete mean by CRT. In the diagonal
term average the coinciding residues over strictly positive shifts. The
von Mangoldt mass supported on small bases is treated via a divisor sum.
Finally dyadic summation handles the band and the infinite tail. -/
theorem Conjectures.TriangleLogSaving.Am112 : (
open MeasureTheory in
open scoped Classical in
let a := fun (x : ℝ) (n : ℕ) =>
 ArithmeticFunction.vonMangoldt n * min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 3 ≤ T → T ≤ x →
 let b := fun p : ℕ × ℕ =>
   if 1 ≤ p.1 ∧ p.1 < p.2 ∧ T*Real.log ((p.2:ℝ)/p.1) ≤ 2*Real.pi
   then a x p.1*a x p.2 else 0
 Summable b ∧ T*(∑' p, b p) ≤ C*x^2
) := by
  exact PairBudget.envelope PairBudget.shift

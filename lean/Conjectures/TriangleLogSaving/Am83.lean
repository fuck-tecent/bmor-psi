import Conjectures.TriangleLogSaving.Am83.AirSolution

/- Independent proof. Write m=K-n and remove the integer part of the
quadratic phase using the parity of m(m+1). On a fixed multiple of the
cube-root scale the remaining phase approximates a cubic by the mean
value theorem. The middle arc has increasing phase steps bounded away
from both integers, so the elementary summation lemma developed by our
team for Am82b bounds this part. Discard a thin strip at the far end.
For the limiting integral, integration by parts controls its tails;
a direct real-part estimate prevents vanishing at the origin. -/
theorem Conjectures.TriangleLogSaving.Am83 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let I := fun K : ℕ => (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)
let C := fun (K : ℕ) (p : ℝ) =>
 let t := 2*Real.pi*((K:ℝ)+p)^2
 let A := ∑ n ∈ I K, e (t*Real.log ((K:ℝ)/n)) / (Real.sqrt n:ℂ)
 ‖A‖^2 / (∑ n ∈ I K, 1/(n:ℝ))

∃ A : ℝ → ℂ, (∀ u : ℝ, Filter.Tendsto
 (fun R : ℝ => ∫ x in (0:ℝ)..R, e (2*Real.pi*(x^3/3+2*u*x)))
 Filter.atTop (nhds (A u))) ∧ A 0 ≠ 0 ∧
 ∀ U ε : ℝ, 0 < U → 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
 ∀ K : ℕ, N ≤ K → ∀ b : ℝ, b = 1/4 ∨ b = 3/4 → ∀ u : ℝ, |u| ≤ U →
 |C K (b+u/(K:ℝ)^(1/3:ℝ))/(K:ℝ)^(1/6:ℝ)-‖A u‖^2| ≤ ε
) := by
  exact TopAiry.complete

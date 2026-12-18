import Conjectures.TriangleLogSaving.Am106b.RamEstimate

/- Independent proof. Introduce a probability mass f on even squarefree
integers, with divisibility probabilities v(q), such that the singular
series is the divisor sum of h f(h). A Mobius correction gives
sum for h<=x of h^2 f(h) = x + O(x^(3/4)). Apply a hyperbola split at
D near X^(5/6); the upper range cancels the constant term arising
from centering the discrete sawtooth. Group its Fourier modes by their
reduced denominators. For the off-diagonal energy apply weighted
Cauchy and count ar-bq=t in each residue class. The diagonal tails
vanish by a summable Euler majorant. -/
theorem Conjectures.TriangleLogSaving.Am106b : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let I := fun q : ℕ => (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)
let v : ℕ → ℝ := fun q => if Squarefree q then 1/(q.totient:ℝ)^2 else 0
let B := fun Q n : ℕ => ∑ q ∈ Finset.Icc 2 Q, (v q:ℂ) *
 ∑ a ∈ I q, e (2*Real.pi*a*n/q) / (1-e (-2*Real.pi*a/q))

let w := fun p : ℕ => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
∃ C : ℝ, 0 < C ∧ HasProd w C ∧
 let S := fun n : ℕ => if Even n then
  2*C*(∏ p ∈ n.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2)) else 0
 let U := fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, ((k:ℝ)-1)*(S k-1))/(n:ℝ)
 ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ Q : ℕ, M ≤ Q → ∃ N : ℕ, 1 ≤ N ∧
 ∀ X : ℕ, N ≤ X →
 (∑ n ∈ Finset.Icc 1 X, ‖(U n:ℂ)+1/2-B Q n‖^2) ≤ ε*X
) := by
  exact RamPrefix.complete

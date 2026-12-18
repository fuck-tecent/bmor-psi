import Conjectures.TriangleLogSaving.Q04.CutSolution

/- Independent proof under precisely the requested RH.
Truncate Perron at N and bound the integer jumps uniformly. The
discrete mean square follows by splitting the integers into halves
and applying the first derivative test on the upper half. A product
inequality reduces the two-zero sum to a Lorentzian local bound
and the order-one moment estimate. Finally each ordered pair
(a,b) occurs in exactly N+1-a-b cuts. -/
theorem Conjectures.TriangleLogSaving.Q04 : (
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let S : ℕ → ℝ := fun N =>
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a*z b
let P := fun (N : ℕ) (y : ℝ) => ∑ a ∈ Finset.Ico 1 N,
 ((z a * ((N-a:ℕ):ℝ) / ((N:ℝ)-1) * Real.sqrt (N-a:ℕ) : ℝ):ℂ) *
 e (y*Real.log (N-a:ℕ))
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 (N:ℝ)) ∧
 let E := fun j => ∑ a ∈ Finset.Icc 1 j, z a
 let A := ∑ y ∈ Γ, (m y:ℂ)*P N y/ρ y
 let R := ∑ j ∈ Finset.Ico 1 N, E j * E (N-j)
 |R| ≤ C*(N:ℝ)^2 ∧
 |S N + R/((N:ℝ)-1) + 4*A.re| ≤ C*N*(Real.log N)^2
) := by
  exact CutAvg.complete

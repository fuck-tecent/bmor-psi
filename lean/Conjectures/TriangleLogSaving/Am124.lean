import Conjectures.TriangleLogSaving.Am124.HalfSolution

/- Independent proof conditional on precisely the stated RH.
Use truncated Perron with the half-weight at an integer, and integrate
the centered pole expansion on the same vertical interval. Translating
each nontrivial pole shifts the integral limits; integration by parts
and a local zero count control both ends, including the exact cutoff.
The two half-triangles overlap exactly on their central square. -/
theorem Conjectures.TriangleLogSaving.Am124 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let P := fun (N : ℕ) (y : ℝ) => ∑ n ∈ Finset.Icc 1 (N/2),
 ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * (Real.sqrt (N-n:ℕ):ℂ) *
 e (y*Real.log (N-n:ℕ))
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b

∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 ((N:ℝ)^2)) ∧
 let I := Finset.Icc 1 (N/2)
 let B := ∑ n ∈ I, z n
 let J := ∑ n ∈ I, z n*ArithmeticFunction.vonMangoldt (N-n)
 let A := ∑ y ∈ Γ, (m y:ℂ)*P N y/ρ y
 |S N + B^2 + 4*A.re - J + 2*Real.log (2*Real.pi)*B| ≤ C*(Real.log N)^2
) := by
  exact HalfJump.complete

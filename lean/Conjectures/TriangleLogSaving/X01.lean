import Conjectures.TriangleLogSaving.X01.Cutoff

/- A uniform RH-conditional cutoff identity.  The two quadratic costs
are estimated separately on integer dyadic intervals: the discrete
gradient for the lower zeros, and the weighted samples for the upper
zeros. The short arithmetic increments use a positive pair bound.
No hypothesis on a conjectural signed zero correlation is needed. -/
theorem Conjectures.TriangleLogSaving.X01 : (
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let S : ℕ → ℝ := fun N =>
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a*z b
let A := fun N h : ℕ => (∑ i ∈ Finset.range h, S (N-i))/(h:ℝ)
let U := fun N j : ℕ => A N (2^j) - A N (2^(j+1))
let P := fun (N : ℕ) (y : ℝ) => ∑ a ∈ Finset.Ico 1 N,
 ((z a * ((N-a:ℕ):ℝ) / ((N:ℝ)-1) * Real.sqrt (N-a:ℕ) : ℝ):ℂ) *
 e (y*Real.log (N-a:ℕ))
let V := fun (Γ : Finset ℝ) (N j : ℕ) =>
 -4 * (∑ y ∈ Γ.filter (fun y => y ≤ (N:ℝ)/2^j ∧
   (j+1 = Nat.clog 2 N ∨ (N:ℝ)/2^(j+1) < y)), (m y:ℂ)*P N y/ρ y).re
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 (N:ℝ)) ∧
 ∀ k ≤ Nat.clog 2 N, |∑ j ∈ Finset.Ico k (Nat.clog 2 N), (U N j - V Γ N j)| ≤ C*N*(Real.log N)^2
) := by
  intro rh
  obtain ⟨C,hC,h⟩ := EdgeCut.complete rh
  refine ⟨C,hC,fun N hn => ?_⟩
  exact ⟨CutAvg.positiveOrdinates rh N, CutAvg.positiveOrdinates_spec rh N, h N hn⟩


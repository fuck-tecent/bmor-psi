import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CrossInterval
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag.Bessel
open Finset

theorem cross_kernel {N : ℕ} {a b : ℤ} {V : ℤ → ℝ} {μ E : ℝ}
    (hN : 0 < N) (ha : a ≠ 0) (hb : b ≠ 0) (hE : 0 ≤ E)
    (h : ∀ (z : ℤ) (n : ℕ), |∑ j ∈ range n,
      (V (z + (j:ℤ) * ↑(Nat.lcm a.natAbs b.natAbs)) - μ)| ≤ E)
    (x y : ℤ) :
    |∑ s ∈ seg N, ∑ t ∈ seg N, if x + a*s = y + b*t then V (x+a*s) - μ else 0| ≤ E := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨z,k,he⟩ := cross_sum_grid (n+1) ha hb x y
  unfold seg
  rw [he (fun x => V x - μ)]
  rcases k with _ | k
  · simpa using hE
  · exact h z (k+1)

end GBDiag.Bessel

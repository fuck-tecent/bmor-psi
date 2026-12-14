import Mathlib
import Conjectures.Goldbach.LinnikFiveUnconditional
import Conjectures.Goldbach.LogCorrelationIff
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.Conclusion

/-! Five short distinct powers of two. The estimates are adapted from
BlueLinnikSubpowerTripleVariance (Goldbach-Proofs, d602db3e9) to the
issued Linnik vocabulary. The two auxiliary moduli select
unit classes with enough permitted exponent residues on both sides. -/

theorem Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p:ℝ) else 0
    let R := fun m : ℕ => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n / 20
      let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
      c*(n:ℝ)*(L:ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d < n), R (n-d)) := by
  exact Five.Line.first

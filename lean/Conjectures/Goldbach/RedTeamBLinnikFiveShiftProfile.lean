import Mathlib
import Conjectures.Goldbach.LinnikFiveUnconditional
import Conjectures.Goldbach.LogCorrelationIff
import Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile.Proportion

/-! Cauchy-Schwarz and the first two moments give a positive proportion of
distinct shifts with large convolution. At a Goldbach exception the central
convolution vanishes, so each such shift contributes a squared difference. -/

theorem Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log p else 0
    let R := fun m : ℕ => ∑ k ∈ Finset.range (m+1), w k * w (m-k)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n / 20
      let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
      let W := D.filter (fun d => d < n ∧ c*n ≤ R (n-d))
      c*(L:ℝ)^5 ≤ (W.card:ℝ) ∧
        ((¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
          R n = 0 ∧ c^3*(n:ℝ)^2*(L:ℝ)^5 ≤ ∑ d ∈ W, (R (n-d) - R n)^2)) := by
  exact ShiftProfile.profile

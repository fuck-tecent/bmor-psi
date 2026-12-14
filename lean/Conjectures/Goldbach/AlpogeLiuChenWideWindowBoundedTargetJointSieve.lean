import Mathlib
import Conjectures.Goldbach.AlpogeLiuChenWideWindowUpperBandJointSieve

theorem Conjectures.Goldbach.AlpogeLiuChenWideWindowBoundedTargetJointSieve : (by
  classical
  exact
    ∀ N : ℕ, 4*10^18 ≤ N → N < 4*10^42 → Even N →
      let sources := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ p+r*q = N ∧
          Real.sqrt (N : ℝ)/20 < (r : ℝ) ∧ 20000*q ≤ 20001*r
      (sources.card : ℝ) ≤ 21*(N : ℝ)/(50000*(Real.log (N : ℝ))^2)) := by
  intro N hN _ hEven
  exact Conjectures.Goldbach.AlpogeLiuChenWideWindowUpperBandJointSieve N hN hEven

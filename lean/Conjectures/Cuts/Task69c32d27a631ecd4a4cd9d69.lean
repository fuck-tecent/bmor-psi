import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Exec3Up
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Exec3LoTail
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15Bridge

private theorem sum_primes_eq_theta (n : ℕ) :
    (∑ p ∈ Finset.range (n + 1) with Nat.Prime p, Real.log (p : ℝ)) = Chebyshev.theta (n : ℝ) := by
  rw [Chebyshev.theta, Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp_lt, hp⟩
    exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hp_lt⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hp_le, hp⟩

theorem Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69 : ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log ↑x3 - ↑x1| ≤ ↑x1 / ((8400 : ℝ) * Real.log ↑x1) - (Real.log (4 : ℝ) * √↑x1 + (2 : ℝ) * ↑x1 ^ (1 / 3 : ℝ) * Real.log ↑x1 + (3 : ℝ) * Real.log ↑x1) := by
  intro x1 hx1
  rw [sum_primes_eq_theta]
  change |Chebyshev.theta (x1 : ℝ) - (x1 : ℝ)| ≤ M69c.PsiSubTheta.thetaBudget (x1 : ℝ)
  have hup := M69c.Exec3Up.theta_upper_all x1 hx1
  have hlo : (x1 : ℝ) - M69c.PsiSubTheta.thetaBudget (x1 : ℝ) ≤ Chebyshev.theta (x1 : ℝ) := by
    by_cases hsplit : x1 ≤ 1873000000000
    · exact M69c.Psi15Bridge.theta_lower_head x1 hx1 hsplit
    · exact M69c.Exec3LoTail.theta_lower_tail x1 (Nat.le_of_not_le hsplit)
  rw [abs_le]
  constructor <;> linarith

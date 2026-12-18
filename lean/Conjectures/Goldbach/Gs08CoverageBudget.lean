import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.Gs08CoverageBudget : (by
  classical
  exact
    ∀ k n c : ℝ, 17 ≤ k → 0 < n → n ≤ c*k^2 → let d := k^3/n; 1/(2*d*c)+1/(2*d*(n/2)) < 1/k) := by
  intro k n c hk hn h d
  have kp : 0 < k := by linarith
  have cp : 0 < c := pos_of_mul_pos_left (hn.trans_le h) (sq_nonneg k)
  unfold d
  field_simp
  nlinarith [mul_pos cp (show 0 < k^2-2 by nlinarith)]

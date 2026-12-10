import Mathlib
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17

-- Upper bound at x from the half-point bound of Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17
-- (author psyear, commit 9017c2b238ed) applied at 2 * x, with log x at most log (2 * x).
theorem Conjectures.Cuts.Task403fef03f7314792065e206b : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  have h := Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17 x1 x2 (2 * x3) h1 h2 h3 h4 h5 (by omega)
  have hdiv : 2 * x3 / 2 = x3 := Nat.mul_div_cancel_left x3 (by norm_num)
  rw [hdiv] at h
  have hc : ((2 * x3 : ℕ) : ℝ) = 2 * (x3 : ℝ) := by push_cast; ring
  rw [hc] at h
  have hx : (0 : ℝ) < (x3 : ℝ) := by exact_mod_cast (show 0 < x3 by omega)
  have hx1 : (1 : ℝ) < (x3 : ℝ) := by exact_mod_cast (show 1 < x3 by omega)
  have hl : 0 < Real.log (x3 : ℝ) := Real.log_pos hx1
  have hl2 : Real.log (x3 : ℝ) ≤ Real.log (2 * (x3 : ℝ)) := Real.log_le_log hx (by linarith)
  have hphi : (0 : ℝ) < (x1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have e1 : 2 * (x3 : ℝ) / ((2 : ℝ) * (x1.totient : ℝ)) = (x3 : ℝ) / (x1.totient : ℝ) := by
    field_simp
  have e2 : 2 * (x3 : ℝ) / ((1680 : ℝ) * Real.log (2 * (x3 : ℝ))) ≤ (x3 : ℝ) / ((840 : ℝ) * Real.log (x3 : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le hl hl2)) (mul_pos (by norm_num) hl)]
    nlinarith [mul_le_mul_of_nonneg_left hl2 hx.le]
  rw [e1] at h
  linarith

import Mathlib

theorem Conjectures.Goldbach.OaiDec12C08TwoRpowLeExp : (by
  classical
  exact
    ∀ {x : ℝ} (hx : 0 ≤ x), (2:ℝ)^x ≤ Real.exp x) := by
  intro x hx
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_left hx h

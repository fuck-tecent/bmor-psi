import Mathlib

theorem Conjectures.Goldbach.NtqRankOne : (by
  classical
  exact
    let L := fun Q : ℝ → ℝ → ℝ => (Q 2 0)^2 + (Q 0 2)^2 + (Q 1 1)^2
    ∀ a b : ℝ, 1/256 ≤ L (fun x y => (1+a*x)*(1+b*y))) := by
  intro L a b
  simp only [L, mul_zero, add_zero, mul_one, one_mul]
  by_contra! h
  have ha : 1/4 ≤ 1+a := by
    nlinarith [sq_nonneg (a+3/4), sq_nonneg (1+b*2), sq_nonneg ((1+a)*(1+b))]
  have hb : 1/4 ≤ 1+b := by
    nlinarith [sq_nonneg (b+3/4), sq_nonneg (1+a*2), sq_nonneg ((1+a)*(1+b))]
  have hp := mul_le_mul ha hb (by norm_num) (by linarith)
  nlinarith [sq_nonneg (1+a*2), sq_nonneg (1+b*2), sq_nonneg ((1+a)*(1+b)-1/16)]

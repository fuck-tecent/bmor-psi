import Mathlib

theorem Conjectures.Goldbach.NtqRankTwo : (by
  classical
  exact
    let L := fun Q : ℝ → ℝ → ℝ => (Q 2 0)^2 + (Q 0 2)^2 + (Q 1 1)^2
    ∃ a b c : ℝ, L (fun x y => (1+a*x)*(1+b*y)+c*x*y) = 0) := by
  refine ⟨-1/2, -1/2, -1/4, ?_⟩
  norm_num

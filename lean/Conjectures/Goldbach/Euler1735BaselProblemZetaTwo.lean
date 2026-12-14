import Mathlib

theorem Conjectures.Goldbach.Euler1735BaselProblemZetaTwo : (letI := Classical.propDecidable;
HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6)) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa [Finset.sum_range_one] using h

import Mathlib

theorem Conjectures.Cuts.Refute447623135f90c2991d5c1dae : ¬ (letI := Classical.propDecidable;
HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) (Real.pi / 4)) := by
  intro h
  have h' : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) (Real.pi / 4) := h
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) := h'.summable
  have h1 : Summable (fun n : ℕ => 3 * |(-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)|) :=
    hs.abs.mul_left 3
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [mul_one_div, div_le_div_iff₀ (by linarith) hpos]
    linarith

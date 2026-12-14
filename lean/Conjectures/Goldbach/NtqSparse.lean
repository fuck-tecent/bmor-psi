import Mathlib

theorem Conjectures.Goldbach.NtqSparse : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    let Q := fun t : ℝ => (2-t)*(3-t)/6
    ∀ t : ℕ, t ≤ 4 → W t (Q t) = if t = 0 then 1 else if t = 4 then -(1/3:ℝ) else 0) := by
  dsimp only
  intro t ht
  interval_cases t <;> norm_num


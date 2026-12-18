import Mathlib

theorem Conjectures.EhMomentFrontier.EhMixedResidual : (by
  classical
  exact ∀ (f : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) (m : ℝ) (g h a b c d : ℕ),
    let mixed := fun (f : ℕ → ℕ → ℝ) (a b c d : ℕ) =>
      f a c - f a d - f b c + f b d
    let gate := fun (g h a c : ℕ) => if (a+h) % g = c % g then (1:ℝ) else 0
    mixed f a b c d =
      mixed (fun i j => f i j - u i - v j - m * gate g h i j) a b c d +
        m * mixed (gate g h) a b c d) := by
  intro f u v m g h a b c d mixed gate
  unfold mixed
  ring

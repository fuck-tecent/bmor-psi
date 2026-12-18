import Mathlib

theorem Conjectures.EhMomentFrontier.EhGateZero : (by
  classical
  exact ∀ {g h a b c d : ℕ},
    (a ≡ b [MOD g] ∨ c ≡ d [MOD g]) →
    let mixed := fun (f : ℕ → ℕ → ℝ) (a b c d : ℕ) =>
      f a c - f a d - f b c + f b d
    let gate := fun (g h a c : ℕ) => if (a+h) % g = c % g then (1:ℝ) else 0
    mixed (gate g h) a b c d = 0) := by
  intro g h a b c d hcong
  dsimp only
  rcases hcong with hab | hcd
  · have heq : (a+h) % g = (b+h) % g := hab.add_right h
    rw [heq]
    ring
  · have heq : c % g = d % g := hcd
    rw [heq]
    ring

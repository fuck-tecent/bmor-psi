import Mathlib

theorem Conjectures.EhMomentFrontier.EhCoprimeGateZero : (by
  classical
  exact ∀ {q r : ℕ}, Nat.Coprime q r → ∀ h a b c d : ℕ,
    let mixed := fun (f : ℕ → ℕ → ℝ) (a b c d : ℕ) =>
      f a c - f a d - f b c + f b d
    let gate := fun (g h a c : ℕ) => if (a+h) % g = c % g then (1:ℝ) else 0
    mixed (gate (Nat.gcd q r) h) a b c d = 0) := by
  intro q r hqr h a b c d mixed gate
  simp [mixed, gate, hqr.gcd_eq_one, Nat.mod_one]

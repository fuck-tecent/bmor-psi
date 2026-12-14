import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Phantoms

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Ternary126

/-- The elementary bridge from `⟨1,2,3⟩` at `2n` to `⟨1,2,6⟩` at `n`. -/
theorem of_represents_123_double {n : ℕ}
    (h : ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (2 * n : ℕ)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 = (n : ℤ) := by
  obtain ⟨X, Y, Z, hXYZ⟩ := h
  norm_num at hXYZ
  rcases Int.even_or_odd X with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd Z with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨Y, a, b, ?_⟩
    rw [ha, hb] at hXYZ
    nlinarith
  · rw [ha, hb] at hXYZ
    have hpar : (2 * a) ^ 2 + 2 * Y ^ 2 + 3 * (2 * b + 1) ^ 2 =
        2 * (2 * a ^ 2 + Y ^ 2 + 6 * b ^ 2 + 6 * b + 1) + 1 := by
      ring
    have heq : 2 * (2 * a ^ 2 + Y ^ 2 + 6 * b ^ 2 + 6 * b + 1) + 1 =
        2 * (n : ℤ) := by nlinarith [hXYZ, hpar]
    omega
  · rw [ha, hb] at hXYZ
    have hpar : (2 * a + 1) ^ 2 + 2 * Y ^ 2 + 3 * (2 * b) ^ 2 =
        2 * (2 * a ^ 2 + 2 * a + Y ^ 2 + 6 * b ^ 2) + 1 := by
      ring
    have heq : 2 * (2 * a ^ 2 + 2 * a + Y ^ 2 + 6 * b ^ 2) + 1 =
        2 * (n : ℤ) := by nlinarith [hXYZ, hpar]
    omega
  · rcases Int.even_or_odd (a - b) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨Y, 2 * b + t + 1, t, ?_⟩
      rw [ha, hb] at hXYZ
      have htwo :
          2 * (Y ^ 2 + 2 * (2 * b + t + 1) ^ 2 + 6 * t ^ 2) =
            2 * (n : ℤ) := by
        linear_combination hXYZ - 4 * (a + b + 2 * t + 1) * ht
      nlinarith
    · refine ⟨Y, t - b, b + t + 1, ?_⟩
      rw [ha, hb] at hXYZ
      have htwo :
          2 * (Y ^ 2 + 2 * (t - b) ^ 2 + 6 * (b + t + 1) ^ 2) =
            2 * (n : ℤ) := by
        linear_combination hXYZ - 4 * (a + b + 2 * t + 2) * ht
      nlinarith

/-- Sufficiency for `x²+2y²+6z²`, inherited from the complete
`x²+2y²+3z²` theorem by doubling. -/
theorem represents_126 (n : ℕ) (hn : 0 < n)
    (havoid : ∀ a b : ℕ, 2 * n ≠ 4 ^ a * (16 * b + 10)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 = (n : ℤ) := by
  apply of_represents_123_double
  obtain ⟨x, y, z, hxyz⟩ := Ternary.represents_123 (2 * n) (by omega) havoid
  exact ⟨x, y, z, by exact_mod_cast hxyz⟩

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Ternary126

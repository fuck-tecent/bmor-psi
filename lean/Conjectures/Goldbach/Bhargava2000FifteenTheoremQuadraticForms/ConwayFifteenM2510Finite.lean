import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenM6

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

theorem zmod16_square25 : ∀ a : ZMod 16,
    a ^ 2 = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = 4 ∨ a ^ 2 = 9 := by decide

set_option maxHeartbeats 1000000 in
theorem zmod16_j1_shape25 : ∀ q u s a y r : ZMod 16,
    (q = 3 ∨ q = 11) →
      (u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15) →
      q * s = a ^ 2 + u * y ^ 2 → u = 5 * r ^ 2 + s →
      (s = 3 ∨ s = 7 ∨ s = 11 ∨ s = 15) ∨ s = 12 ∨
        ((u = 5 ∨ u = 13) ∧ (s = 0 ∨ s = 8)) := by
  intro q u s a y r hq hu heq hval
  have hs : s = u - 5 * r ^ 2 := by linear_combination -hval
  subst s
  have ha := zmod16_square25 a
  have hy := zmod16_square25 y
  have hr := zmod16_square25 r
  rcases hq with hq | hq <;> subst q
  all_goals
    rcases hu with hu | hu | hu | hu | hu | hu | hu | hu <;> subst u
  all_goals rcases hr with hr | hr | hr | hr
  all_goals simp only [hr] at heq ⊢
  all_goals first | decide +kernel | skip
  all_goals rcases ha with ha | ha | ha | ha <;> rw [ha] at heq
  all_goals rcases hy with hy | hy | hy | hy <;> rw [hy] at heq
  all_goals exfalso; revert heq; decide +kernel

set_option maxHeartbeats 1000000 in
theorem zmod16_j2_shape25 : ∀ q u s a y r : ZMod 16,
    (q = 3 ∨ q = 11) →
      (u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15) →
      q * s = a ^ 2 + u * y ^ 2 → 2 * u = 5 * r ^ 2 + s →
      s = 1 ∨ s = 9 ∨ s = 10 ∨ s = 14 := by
  intro q u s a y r hq hu heq hval
  have hs : s = 2 * u - 5 * r ^ 2 := by linear_combination -hval
  subst s
  have ha := zmod16_square25 a
  have hy := zmod16_square25 y
  have hr := zmod16_square25 r
  rcases hq with hq | hq <;> subst q
  all_goals
    rcases hu with hu | hu | hu | hu | hu | hu | hu | hu <;> subst u
  all_goals rcases hr with hr | hr | hr | hr
  all_goals simp only [hr] at heq ⊢
  all_goals first | decide +kernel | skip
  all_goals rcases ha with ha | ha | ha | ha <;> rw [ha] at heq
  all_goals rcases hy with hy | hy | hy | hy <;> rw [hy] at heq
  all_goals exfalso; revert heq; decide +kernel

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

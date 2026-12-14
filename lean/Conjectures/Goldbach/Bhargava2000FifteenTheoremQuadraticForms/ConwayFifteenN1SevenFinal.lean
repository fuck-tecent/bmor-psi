import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Seven
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1More

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

/-! Multiplicative closure of the determinant-49 norm form. -/

private lemma q07_mul {m n : ℤ}
    (hm : ∃ a b c d : ℤ, q07 a b c d = m)
    (hn : ∃ x y z w : ℤ, q07 x y z w = n) :
    ∃ X Y Z W : ℤ, q07 X Y Z W = m * n := by
  obtain ⟨a, b, c, d, habcd⟩ := hm
  obtain ⟨x, y, z, w, hxyzw⟩ := hn
  refine ⟨a*x + (-2*b-c)*y + (-b-4*c)*z - 7*d*w,
    b*x + (a+d)*y + 4*d*z + (-b-4*c)*w,
    c*x - 2*d*y + (a-d)*z + (2*b+c)*w,
    d*x + c*y - b*z + a*w, ?_⟩
  rw [← habcd, ← hxyzw]
  dsimp [q07]
  ring

theorem represents_F0_7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases hn1 : n = 1
      · exact ⟨1, 0, 0, 0, by simp [hn1]⟩
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hpd
        have hm0 : m ≠ 0 := by
          intro hm
          rw [hm] at hn
          simp at hn
        have hmlt : m < p * m := by
          have hp2 := hp.two_le
          have hm1 : 1 ≤ m := by omega
          nlinarith
        have hmrep : ∃ x y z w : ℤ, q07 x y z w = (m : ℤ) := by
          simpa [q07] using ih m hmlt (by omega)
        have hprep := represents_prime07 p hp
        obtain ⟨X, Y, Z, W, hXY⟩ := q07_mul hprep hmrep
        refine ⟨X, Y, Z, W, ?_⟩
        dsimp [q07] at hXY ⊢
        rw [hXY]

theorem universal_F0_7 : IsUniversal (childMatrix 0 0 7) :=
  isUniversal_of_poly (by simpa using represents_F0_7)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

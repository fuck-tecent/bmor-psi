import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Assembly
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21SiegelWalfisz
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Siegel2

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

theorem Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem : (by
  classical
  exact ∃ N₀ : ℕ, ∀ z : QuadraticAlgebra ℤ 5 1,
    0 < 2 * z.re + z.im → 0 < z.norm → (N₀ : ℤ) ≤ z.norm →
    ∃ p q r : QuadraticAlgebra ℤ 5 1,
      Prime p ∧ Prime q ∧ Prime r ∧
      0 < 2 * p.re + p.im ∧ 0 < p.norm ∧
      0 < 2 * q.re + q.im ∧ 0 < q.norm ∧
      0 < 2 * r.re + r.im ∧ 0 < r.norm ∧
      p + q + r = z) :=
  Q21Mitsui.mitsui_ternary_of_box_siegel_walfisz
    (Q21Mitsui.box_siegel_walfisz_of_siegel
      (fun _ hε hε1 => Q21Mitsui.qLFunction_quadratic_siegel hε hε1))

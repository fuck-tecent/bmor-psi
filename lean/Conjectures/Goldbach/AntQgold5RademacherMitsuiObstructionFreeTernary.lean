import Mathlib
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Assembly
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5SiegelWalfisz

theorem Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary : (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 1,
    0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z →
    ∃ p q r : QuadraticAlgebra ℤ 1 1,
      Prime p ∧ Prime q ∧ Prime r ∧
      0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      0 < 2 * r.re + r.im ∧ 0 < QuadraticAlgebra.norm r ∧
      p + q + r = z) :=
  QGold5Mitsui.mitsui_ternary_of_box_siegel_walfisz QGold5Mitsui.box_siegel_walfisz

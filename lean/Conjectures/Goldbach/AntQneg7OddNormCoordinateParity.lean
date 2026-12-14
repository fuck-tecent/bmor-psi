import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.AntQneg7OddNormCoordinateParity : by
  classical
  exact ∀ z : QuadraticAlgebra ℤ (-2) 1,
    QuadraticAlgebra.norm z % 2 ≠ 0 ↔ (z.re % 2 ≠ 0 ∧ z.im % 2 = 0) := by
  intro z
  have hr := (Int.mod_modEq z.re 2).symm
  have hi := (Int.mod_modEq z.im 2).symm
  have h := ((hr.mul hr).add (((Int.ModEq.refl 1).mul hr).mul hi)).sub
    (((Int.ModEq.refl (-2)).mul hi).mul hi)
  rw [QuadraticAlgebra.norm_def, h.eq]
  rcases (show z.re % 2 = 0 ∨ z.re % 2 = 1 by omega) with hx | hx <;>
    rcases (show z.im % 2 = 0 ∨ z.im % 2 = 1 by omega) with hy | hy <;> norm_num [hx,hy]

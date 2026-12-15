import Mathlib

/-- 无穷素位重数之和等于数域的次数（Mathlib 的 NumberField.InfinitePlace.sum_mult_eq）。 -/
theorem Conjectures.Goldbach.AlpieceInfinitePlaceMultiplicities : (by
  classical
  exact
    ∀ (F : Type) [Field F] [NumberField F], ∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) = Module.finrank ℚ F) := by
  intro F _ _
  exact_mod_cast NumberField.InfinitePlace.sum_mult_eq

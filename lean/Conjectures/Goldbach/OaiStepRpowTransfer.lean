import Mathlib

theorem Conjectures.Goldbach.OaiStepRpowTransfer : (by
  classical
  exact
    ∀ a t : ℝ, 0 < a → Transcendental ℚ (Complex.exp ((Real.log a : ℂ) * (t : ℂ))) → Transcendental ℚ (a^t)) := by
  intro a t ha h halg
  apply h
  have hc : IsAlgebraic ℚ ((a ^ t : ℝ) : ℂ) :=
    halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  rwa [Real.rpow_def_of_pos ha, Complex.ofReal_exp, Complex.ofReal_mul] at hc

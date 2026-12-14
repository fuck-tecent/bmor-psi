import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Assembly
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SiegelWalfisz

theorem Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem : (by
  classical
  exact ∃ N : ℕ,
    ∀ z : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
      N ≤ (Algebra.norm ℤ z).natAbs →
      ∃ p q r : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
        Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) := by
  exact Cyc5Mitsui.mitsui_ternary_of_box_siegel_walfisz Cyc5Mitsui.box_siegel_walfisz

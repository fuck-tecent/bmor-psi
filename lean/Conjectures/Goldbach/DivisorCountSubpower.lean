import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers

/- The classical divisor bound, taken from the verified helper
AlpogeAquilaCutoffGap.card_divisors_le_const_rpow (module
Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers). -/

theorem Conjectures.Goldbach.DivisorCountSubpower : (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow ε hε
  exact ⟨C, hC, fun n hn => h n hn⟩

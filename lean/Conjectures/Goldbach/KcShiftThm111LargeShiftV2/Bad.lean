import Mathlib
import Conjectures.Goldbach.KcShiftLem123ExceptionalShiftsRareV2
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs

namespace KcT111

theorem no_bad {ζ : ℝ} (hζ : 5 / 6 ≤ ζ) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (A₀ : ℝ) (H : ℕ),
      ¬ KcShiftReg.badShift x ζ A₀ H := by
  obtain ⟨x₀, hx₀, hth⟩ := Conjectures.Goldbach.KcShiftLem123V2Aux.threshold ζ hζ
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx A₀ H hbad
  obtain ⟨d, inst, χ, hprim, hd, ⟨s, hz, hnear, _⟩, _⟩ := hbad
  exact Conjectures.Goldbach.KcShiftLem123V2Aux.badImpossible (hth x hx) d χ hprim hd s hz
    hnear

end KcT111

import Mathlib
import New.Main

/-! Both analytic inputs follow from the strip theorem in the pinned GRH library.
The right edge and exterior of the strip use the nonvanishing theorem
in Mathlib. -/

namespace Compressed

theorem zerosOnLine :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2 :=
  fun Q _ χ s h₀ h₁ hz => New.zeros_on_line New.grh Q χ s h₀ h₁ hz

theorem Switch.zetaRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs _ hz
  rcases lt_or_ge s.re 1 with h|h
  · have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    exact hs.ne (zerosOnLine 1 (1 : DirichletCharacter ℂ 1) s (by linarith) h hL).symm
  · exact riemannZeta_ne_zero_of_one_le_re h hz

end Compressed

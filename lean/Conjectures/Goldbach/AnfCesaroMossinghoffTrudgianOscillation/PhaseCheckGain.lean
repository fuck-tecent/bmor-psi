import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PhaseCheck
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Gain
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainCheck

/-! Combine the two natural-number checks into a bound at the true ordinate. -/

namespace CesOsc
open Fixed

theorem phaseCheckAt_gain {k T H m l R L : ℕ} {v : ℝ}
    (h : phaseCheckAt k T H m l R = true)
    (hg : gainCheck (Nat.shiftRight m (k - 40)) R L = true)
    (hpi : |Real.pi / 2 - (H : ℝ) / S k| ≤ 1 / (S k : ℝ))
    (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    (L : ℝ) / 10 ^ 12 ≤ gain v ((T : ℝ) / 2 ^ 64) := by
  obtain ⟨hv₀, hx, hxv, hphase, _⟩ := phaseCheckAt_spec h hpi hv
  refine (gainCheck_le hg).trans (gain_lower_near (ℓ := (l : ℤ)) hv₀ hx hxv ?_)
  simpa only [Int.cast_natCast] using hphase

theorem phaseCheck_gain {k T m l R L : ℕ} {v : ℝ}
    (h : phaseCheck k T m l R = true)
    (hg : gainCheck (Nat.shiftRight m (k - 40)) R L = true)
    (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    (L : ℝ) / 10 ^ 12 ≤ gain v ((T : ℝ) / 2 ^ 64) :=
  phaseCheckAt_gain h hg (pihalf_bound_fixed k) hv

end CesOsc

import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PhaseCheckCore
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PiHalf

/-!
# Soundness of the phase certificate

The checked multiple of π is odd. Both the coarse ordinate and the signed
residual are dyadic rationals with denominator `2^40` for the gain estimate.
-/

namespace CesOsc
open Fixed

set_option maxRecDepth 4000 in
theorem phaseCheckAt_spec {k T H m l R : ℕ} {v : ℝ}
    (h : phaseCheckAt k T H m l R = true)
    (hpi : |Real.pi / 2 - (H : ℝ) / S k| ≤ 1 / (S k : ℝ))
    (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    10 ≤ v ∧ 10 ≤ (Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 ∧
    |(Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 - v| ≤ 1 / 2 ^ 38 ∧
    |v * ((T : ℝ) / 2 ^ 64) - (2 * (l : ℝ) + 1) * Real.pi -
      ((R : ℝ) / 2 ^ 40 - 4)| ≤ 1 / 2 ^ 30 ∧
    -4 ≤ (R : ℝ) / 2 ^ 40 - 4 ∧ (R : ℝ) / 2 ^ 40 - 4 ≤ 4 := by
  obtain ⟨hk, _, ht, hm, _, hR, hl, ha, hb⟩ := phaseCheckAt_iff.mp h
  obtain ⟨hv₀, hx₀, hx⟩ := PhaseCheckCore.coarse hk hm hv
  refine ⟨hv₀, hx₀, hx, ?_, ?_, ?_⟩
  · have h₁ := PhaseCheckCore.ordinate_error hk ht hv
    have h₂ := PhaseCheckCore.checked_error ha hb
    have h₃ := PhaseCheckCore.circle_error hl hpi
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (by norm_num)))
    apply congrArg abs
    ring
  · exact le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; positivity)
  · have hR' : (R : ℝ) / 2 ^ 40 ≤ 8 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)).mpr (by exact_mod_cast hR)
    linarith only [hR']

theorem phaseCheck_spec {k T m l R : ℕ} {v : ℝ}
    (h : phaseCheck k T m l R = true)
    (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    10 ≤ v ∧ 10 ≤ (Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 ∧
    |(Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 - v| ≤ 1 / 2 ^ 38 ∧
    |v * ((T : ℝ) / 2 ^ 64) - (2 * (l : ℝ) + 1) * Real.pi -
      ((R : ℝ) / 2 ^ 40 - 4)| ≤ 1 / 2 ^ 30 ∧
    -4 ≤ (R : ℝ) / 2 ^ 40 - 4 ∧ (R : ℝ) / 2 ^ 40 - 4 ≤ 4 := by
  exact phaseCheckAt_spec h (pihalf_bound_fixed k) hv

theorem phaseCheck_close {k T m l R : ℕ} {v : ℝ}
    (h : phaseCheck k T m l R = true)
    (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    |v - (Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40| ≤ 1 / 2 ^ 38 := by
  rw [abs_sub_comm]
  exact (phaseCheck_spec h hv).2.2.1

end CesOsc

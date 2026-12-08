import Mathlib
import Conjectures.Erdos.P731.Part44

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteTerminalFamily ===
section
/-!
# The concrete terminal family block-`L²` bounds (PRIORITY 1)

This module discharges the two terminal-family block-`L²` bounds that feed
`concreteStripPacketBound_of_families`, for the lower and upper moving strips,
uniform in `z ≥ 1` and eventually in `X`, with absolute constants.

The reduction to a single explicit summation inequality per edge is
`terminal_family_reduced` (in `StripConcretePacketMaster`); those summation
leaves (`lowerStrip_terminal_sum_bound` / `upperStrip_terminal_sum_bound`) are
now fully proved in `StripConcreteTerminalSum`.
-/

namespace Erdos731

open Filter Topology
open scoped BigOperators Real

/-- **Lower terminal family block-`L²` bound** (feeds `concreteStripPacketBound_of_families`).
Derived from `lowerStrip_terminal_sum_bound` via `terminal_family_reduced`, discharging the
elementary eventually-in-`X` side conditions (`1 ≤ d`, `0 < Pm ≤ Pp`, prime range, and the
window `K / Pm^d < 1/8`). -/
theorem lowerStrip_terminal_family_bound :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ lowerStripPrimes X z,
          ∑ m ∈ paperTerminalModes (lowerStripD X z) (lowerStripK X z),
          boxCoeff (1/100) (lowerStripD X z) (lowerStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (lowerStripD X z) (lowerStripK X z) m)‖)
        ≤ Ct * Real.sqrt (lowerStripM X z) := by
  obtain ⟨Ct, hCt0, hsum⟩ := lowerStrip_terminal_sum_bound
  refine ⟨Ct, hCt0, fun z hz => ?_⟩
  filter_upwards [hsum z hz, lowerStrip_parameter_ledger z,
    (lowerStripD_tendsto_atTop z).eventually_ge_atTop 2,
    (lowerStrip_endpoints_tendsto z).2.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 1] with X hsumX hledg hd2 hPm4 hX1
  have hX : 1 ≤ X := hX1
  have hd : 1 ≤ lowerStripD X z := by omega
  have hPm : 0 < lowerStripPm X z := Real.exp_pos _
  have hLnn : 0 ≤ Ldef X := by
    have hX' : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by nlinarith)
  have hPmp : lowerStripPm X z ≤ lowerStripPp X z := by
    unfold lowerStripPm lowerStripPp
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num)
  have hrange : ∀ p ∈ lowerStripPrimes X z,
      (p:ℝ) ∈ Set.Icc (lowerStripPm X z) (lowerStripPp X z) := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := lowerStripPrimes_ledger hp
    exact ⟨le_of_lt h1, h2⟩
  have h2K : 2 * (lowerStripK X z : ℝ) < lowerStripPm X z := by
    have := hledg.2.2.2.2.1; push_cast at this ⊢; linarith
  have hwin : (lowerStripK X z : ℝ) / lowerStripPm X z ^ lowerStripD X z < 1/8 := by
    have hPm1 : (1:ℝ) ≤ lowerStripPm X z := le_trans (by norm_num) hPm4
    have hp2 : lowerStripPm X z ^ 2 ≤ lowerStripPm X z ^ lowerStripD X z :=
      pow_le_pow_right₀ hPm1 hd2
    have hK8 : 8 * (lowerStripK X z : ℝ) < lowerStripPm X z ^ 2 := by nlinarith [h2K, hPm4]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hp2, hK8]
  exact terminal_family_reduced X hX (lowerStripPrimes X z) (lowerStripD X z)
    (lowerStripK X z) hd (lowerStripPm X z) (lowerStripPp X z) hPm hPmp hrange hwin
    Ct (lowerStripM X z) hsumX

/-- **Upper terminal family block-`L²` bound** (feeds `concreteStripPacketBound_of_families`). -/
theorem upperStrip_terminal_family_bound :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ upperStripPrimes X z,
          ∑ m ∈ paperTerminalModes (upperStripD X z) (upperStripK X z),
          boxCoeff (1/100) (upperStripD X z) (upperStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (upperStripD X z) (upperStripK X z) m)‖)
        ≤ Ct * Real.sqrt (upperStripM X z) := by
  obtain ⟨Ct, hCt0, hsum⟩ := upperStrip_terminal_sum_bound
  refine ⟨Ct, hCt0, fun z hz => ?_⟩
  filter_upwards [hsum z hz, upperStrip_parameter_ledger z,
    (upperStripD_tendsto_atTop z).eventually_ge_atTop 2,
    (upperStrip_endpoints_tendsto z).2.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 1] with X hsumX hledg hd2 hPm4 hX1
  have hX : 1 ≤ X := hX1
  have hd : 1 ≤ upperStripD X z := by omega
  have hPm : 0 < upperStripPm X z := Real.exp_pos _
  have hLnn : 0 ≤ Ldef X := by
    have hX' : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    exact Real.log_nonneg (by nlinarith)
  have hPmp : upperStripPm X z ≤ upperStripPp X z := by
    unfold upperStripPm upperStripPp
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hLnn (by positivity) (by norm_num)
  have hrange : ∀ p ∈ upperStripPrimes X z,
      (p:ℝ) ∈ Set.Icc (upperStripPm X z) (upperStripPp X z) := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := upperStripPrimes_ledger hp
    exact ⟨le_of_lt h1, h2⟩
  have h2K : 2 * (upperStripK X z : ℝ) < upperStripPm X z := by
    have := hledg.2.2.2.1; push_cast at this ⊢; linarith
  have hwin : (upperStripK X z : ℝ) / upperStripPm X z ^ upperStripD X z < 1/8 := by
    have hPm1 : (1:ℝ) ≤ upperStripPm X z := le_trans (by norm_num) hPm4
    have hp2 : upperStripPm X z ^ 2 ≤ upperStripPm X z ^ upperStripD X z :=
      pow_le_pow_right₀ hPm1 hd2
    have hK8 : 8 * (upperStripK X z : ℝ) < upperStripPm X z ^ 2 := by nlinarith [h2K, hPm4]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hp2, hK8]
  exact terminal_family_reduced X hX (upperStripPrimes X z) (upperStripD X z)
    (upperStripK X z) hd (upperStripPm X z) (upperStripPp X z) hPm hPmp hrange hwin
    Ct (upperStripM X z) hsumX

end Erdos731
end

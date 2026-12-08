import Conjectures.Goldbach.KcTargetLem132FewCharactersFail.Helper

open Filter Real
open scoped Topology

namespace KcFew132

theorem thresholds (C ε A K B : ℝ) (hC : 0 < C)
    (hε : 0 < ε) (hε1 : ε < 1) (hA : 0 < A) (hK : 1 ≤ K)
    (hB : 1 + (16 * A + 32) / ε ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      5 ≤ L ∧ 4 * C * 6 ^ 2 ≤ L ^ 2 ∧
      2 * (L + 1) ^ (2 * B) ≤ Real.exp L ∧
      L ^ (4 * (A + 2) + 8) ≤ (1 / 4 : ℝ) * L ^ B ∧
      L ^ (-(A + 2)) ≤ (1 / 2 : ℝ) * (L + 1) ^ (-A - 1) ∧
      L ^ (4 * (K + 1) + 8) ≤ (1 / 2 : ℝ) * Real.exp (L ^ ((4 : ℝ) / 5)) := by
  have hfrac : 16 * A + 32 ≤ (16 * A + 32) / ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  have hBpos : 0 < B := by linarith
  have hmargin : 4 * (A + 2) + 8 < B := by linarith
  have hconst : ∀ᶠ L : ℝ in atTop, 4 * C * 6 ^ 2 ≤ L ^ 2 := by
    simpa only [Real.rpow_two] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).eventually_ge_atTop (4 * C * 6 ^ 2)
  filter_upwards [eventually_ge_atTop (5 : ℝ), hconst, ev_shift_poly B hBpos,
    ev_power (4 * (A + 2) + 8) B (1 / 4) hmargin (by norm_num),
    eventually_mark_threshold A hA, ev_subexp (4 * (K + 1) + 8) (1 / 2) (by norm_num)]
    with L hL hc he hp ht hs
  exact ⟨hL, hc, he, hp, ht, hs⟩

end KcFew132

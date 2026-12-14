import Conjectures.Goldbach.Ogp00Additive.LiteratureInputs
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Community.MertensBridge with local module paths and explicit expressions.

namespace AllScalesEPSElliott

open Finset Filter Real
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

theorem proved_mertens_input : MertensInput := by
  refine ⟨meisselMertensConstant, 2 * mertensOneBound, by linarith [mertensOneBound_pos], ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h := abs_mertens_two_sub_le hx
  unfold primeMass primesTo
  rwa [sub_add_eq_sub_sub] at h

theorem proved_mertens_first_and_third :
    ∃ C₁ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∀ z : ℕ, 3 ≤ z →
      (∑ p ∈ Nat.primesLE z, log (p : ℝ) / (p : ℝ)) ≤ log (z : ℝ) + C₁ ∧
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) ≤ C₃ / log (z : ℝ) := by
  have hB := mertensOneBound_pos
  have hT : 0 < mertensThreeBound := by
    unfold mertensThreeBound
    have : 0 < 2 * mertensOneBound + 1 := by linarith
    positivity
  have hlog3 : 1 ≤ log (3 : ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [exp_one_lt_d9]
  refine ⟨mertensOneBound, hB, exp (-Real.eulerMascheroniConstant) + mertensThreeBound,
    by positivity, ?_⟩
  intro z hz
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz : 1 ≤ log (z : ℝ) := hlog3.trans (log_le_log (by norm_num) hz3)
  have h1 := abs_mertens_one_sub_log_le (x := (z : ℝ)) (by linarith)
  have h3 := abs_mertens_three_sub_le (x := (z : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at h1 h3
  constructor
  · linarith [(abs_le.mp h1).2]
  · have hsq : mertensThreeBound / (log (z : ℝ)) ^ 2 ≤ mertensThreeBound / log (z : ℝ) := by
      apply div_le_div_of_nonneg_left hT.le (by linarith)
      nlinarith
    have h3u := (abs_le.mp h3).2
    rw [add_div]
    linarith

end
end AllScalesEPSElliott

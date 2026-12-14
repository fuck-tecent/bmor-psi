import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Small
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Startup
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Intermediate
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Tail

namespace Robin1984
open Finset Real
private abbrev Target : Prop :=
letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ n : ℕ, 3 ≤ n →
    Finset.sum (Nat.divisors n) (fun d : ℕ => (d : ℝ)) ≤
      Real.exp γ * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
      ((6483 : ℝ) / 10000) * (n : ℝ) / Real.log (Real.log (n : ℝ))
theorem robinOfRemainingInterval (middle : ∀ n : ℕ, (37283397387 / 500000 : ℝ) < log (n:ℝ) →
    log (n:ℝ) < (10:ℝ)^8 →
    (∑ d ∈ n.divisors,(d:ℝ)) ≤ exp eulerMascheroniConstant*n*log (log (n:ℝ)) +
      ((6483:ℝ)/10000)*n/log (log (n:ℝ))) : Target := by
  refine ⟨eulerMascheroniConstant,robinGammaLimit,?_⟩
  intro n hn
  by_cases h₀ : n ≤ 5040
  · exact robinFiniteRange n hn h₀
  have hl : 0 < log (log (n:ℝ)) := by
    apply Real.log_pos
    have hx := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ) ≤ n by exact_mod_cast (show 4≤n by omega))
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hx
    norm_num only [Nat.cast_ofNat] at hx
    linarith only [hx,Real.log_two_gt_d9]
  have extra : (0:ℝ) ≤ ((6483:ℝ)/10000)*n/log (log (n:ℝ)) := by positivity
  by_cases h₁ : n < 720720
  · exact (robinStartupLarge n (by omega) h₁).le.trans (le_add_of_nonneg_right extra)
  by_cases h₂ : log (n:ℝ) ≤ (37283397387 / 500000 : ℝ)
  · exact (intermediateRobin (by omega) h₂).le.trans (le_add_of_nonneg_right extra)
  by_cases h₃ : (10:ℝ)^8 ≤ log (n:ℝ)
  · exact tail_frozen_bound (by omega) h₃
  · exact middle n (lt_of_not_ge h₂) (lt_of_not_ge h₃)
end Robin1984

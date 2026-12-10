import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment
import Mathlib.NumberTheory.LSeries.WeakPNT

open Filter Finset Real

namespace KcSqrtLogArcs

theorem prime_mass :
    ∀ᶠ Y : ℝ in atTop, Y / log Y ≤ 4*((primes Y).card : ℝ) ∧ (primes Y).Nonempty := by
  have hp := Chebyshev.tendsto_theta_div_atTop
  have hp2 := hp.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hp2.eventually_const_lt (show (7/8 : ℝ) < 1 by norm_num),
    hp.eventually_lt_const (show (1:ℝ) < 9/8 by norm_num), eventually_ge_atTop (2:ℝ)]
    with Y h2 h1 hY
  have hy0 : 0 < Y := by linarith
  have hy2 : 0 < 2*Y := by linarith
  have hl := Real.log_pos (show 1 < Y by linarith)
  change (7/8 : ℝ) < Chebyshev.theta (2*Y)/(2*Y) at h2
  have ht := (lt_div_iff₀ hy2).mp h2
  have hu := (div_lt_iff₀ hy0).mp h1
  have hdiff : Y/2 ≤ ∑ p ∈ primes Y, log (p:ℝ) := by
    have h := sum_Ioc_consecutive (fun n : ℕ => if n.Prime then log (n:ℝ) else 0)
      (Nat.zero_le ⌊Y⌋₊) (Nat.floor_mono (show Y ≤ 2*Y by linarith))
    simp only [Chebyshev.theta, sum_filter] at ht hu
    unfold primes
    rw [sum_filter]
    linarith
  have hle : ∑ p ∈ primes Y, log (p:ℝ) ≤ (primes Y).card*(2*log Y) := by
    calc
      _ ≤ ∑ _p ∈ primes Y, 2*log Y := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp, hpr⟩ := mem_filter.mp hp
        have hp' := (mem_Ioc.mp hp).2
        have hR := (Nat.cast_le (α:=ℝ)).mpr hp'
        have hlogp := log_le_log (by exact_mod_cast hpr.pos : (0:ℝ) < p) (hR.trans (Nat.floor_le hy2.le))
        rw [log_mul (by norm_num) hy0.ne'] at hlogp
        linarith [log_le_log (by norm_num : (0:ℝ)<2) hY]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcard : Y/log Y ≤ 4*((primes Y).card : ℝ) := (div_le_iff₀ hl).mpr (by linarith)
  refine ⟨hcard, card_pos.mp ?_⟩
  have hpos : 0 < ((primes Y).card : ℝ) := by linarith [div_pos hy0 hl]
  exact_mod_cast hpos

end KcSqrtLogArcs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Fermat519.Analytic
open Real

private theorem two_log_le {x : ℝ} (hx : 1 ≤ x) :
    2 * log x ≤ x - x⁻¹ := by
  let f (t : ℝ) := t - t⁻¹ - 2 * log t
  have hd (t : ℝ) (ht : t ∈ Set.Ici (1:ℝ)) :
      HasDerivAt f (1 - -1 / t^2 - 2*t⁻¹) t := by
    have hn : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    exact ((hasDerivAt_id' t).sub ((hasDerivAt_id' t).inv hn)).sub
      ((Real.hasDerivAt_log hn).const_mul 2)
  have hm : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv, show 1 - -1 / t^2 - 2*t⁻¹ =
        (1-t⁻¹)^2 by ring]
      exact sq_nonneg _
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [f, sub_nonneg] using h

theorem gamma_lower (n : ℕ) :
    eulerMascheroniSeq n + 1 / ((n:ℝ)+1) / 2 ≤ eulerMascheroniConstant := by
  let f (k : ℕ) := eulerMascheroniSeq k + 1 / ((k:ℝ)+1) / 2
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    have ha : 0 < (k:ℝ)+1 := by positivity
    have hb : 0 < (k:ℝ)+1+1 := by positivity
    have hs := two_log_le (x := ((k:ℝ)+1+1)/(k+1))
      (by rw [le_div_iff₀ ha]; linarith)
    rw [log_div hb.ne' ha.ne', show ((k:ℝ)+1+1)/(k+1) - (((k:ℝ)+1+1)/(k+1))⁻¹ =
      1 / ((k:ℝ)+1) + 1 / ((k:ℝ)+1+1) by field_simp; ring] at hs
    simp only [f, eulerMascheroniSeq, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add_one, one_div] at hs ⊢
    linarith
  apply hm.ge_of_tendsto _ n
  simpa only [zero_div, add_zero] using
    tendsto_eulerMascheroniSeq.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)

theorem gamma_gt_575 : (575:ℝ)/1000 < eulerMascheroniConstant := by
  have h := gamma_lower 7
  rw [eulerMascheroniSeq, show ((7:ℕ):ℝ)+1 = 2^3 by norm_num,
    Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

private theorem log_ratio_bound :
    log 19 - log (4*π) < (4135:ℝ)/10000 := by
  have hr : (19:ℝ)/(6*π) < 100802/100000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_d4]
  have he : log 19 - log (4*π) = log 3 - log 2 + log (19/(6*π)) := by
    rw [← log_div (by positivity) (by positivity), ← log_div (by positivity) (by positivity),
      ← log_mul (by positivity) (by positivity)]
    congr 1
    ring
  rw [he]
  linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9, hr,
    Real.log_le_sub_one_of_pos (show 0 < 19/(6*π) by positivity)]

private theorem pi_log_bound :
    (19*(π^2/4)+2*log 2)/(13*log 2) < (53566:ℝ)/10000 := by
  rw [div_lt_iff₀ (by positivity)]
  have hp : π^2 < (3.1416:ℝ)^2 := by gcongr; exact Real.pi_lt_d4
  linarith only [hp, Real.log_two_gt_d9]

theorem arch_numeric {D : ℝ} (hd : 0 < D) (hD : D ≤ 19^19 * 2^18) :
    log D - 19*eulerMascheroniConstant - 19*log (4*π) - 1 +
      (19*(π^2/4)+2*log 2)/(13*log 2) + 9/100 < 1387/100 := by
  have h := Real.log_le_log hd hD
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, gamma_gt_575, log_ratio_bound, pi_log_bound, Real.log_two_lt_d9]

end Fermat519.Analytic

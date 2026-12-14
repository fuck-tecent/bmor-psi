import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

theorem selected_mask_count_subpower {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℝ, ∀ hQ : 1 ≤ Real.log Q,
      (2 : ℝ) ^ (2 * mellinBandCount Q (Real.sqrt L) hQ) ≤ L ^ η := by
  let R := Real.exp (1 / η)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * R / η)] with L hL hlog
  intro Q hQ
  let J := mellinBandCount Q (Real.sqrt L) hQ
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := Real.exp_pos _
  have htwo : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  change (2 : ℝ) ^ (2 * J) ≤ L ^ η
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow hL0, Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (J : ℝ)) htwo).trans
  by_cases hsmall : (J : ℝ) ≤ R
  · have hh := (div_le_iff₀ hη).mp hlog
    nlinarith only [hsmall, hh]
  have hlarge := (le_of_not_ge hsmall : R ≤ (J : ℝ))
  have hJ0 : (0 : ℝ) < J := hR0.trans_le hlarge
  have hJ : 1 ≤ J := Nat.cast_pos.mp hJ0
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJlog : 1 / η ≤ Real.log (J : ℝ) := by
    have hh := Real.log_le_log hR0 hlarge
    simpa only [R, Real.log_exp] using hh
  have hj : J - 1 < J := by omega
  have hJj : J - 1 + 1 = J := by omega
  have hlast := mellinBandCount_good Q (Real.sqrt L) hQ hj
  rw [hJj] at hlast
  have hlo : 0 < mrtBandUpper Q J := Real.exp_pos _
  have hl := Real.log_le_log hlo hlast
  rw [Real.log_exp] at hl
  have hv : 0 < Real.log (mrtBandUpper Q J) := by
    rw [mrtBandUpper, Real.log_exp]
    have hQ0 : 0 < Real.log Q := by linarith
    positivity
  have hh := Real.log_le_log hv hl
  rw [Real.log_sqrt hL0.le, mrtBandUpper, Real.log_exp,
    Real.log_mul (pow_ne_zero _ hJ0.ne') (pow_ne_zero _ (show 0 < Real.log Q by linarith).ne'),
    Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  have hlogQ := Real.log_nonneg hQ
  have hlogJ := Real.log_nonneg hJ1
  have hcore : 4 * (J : ℝ) * Real.log (J : ℝ) ≤ Real.log L / 2 := by
    nlinarith only [hh, hlogJ, mul_nonneg (Nat.cast_nonneg J : (0 : ℝ) ≤ J) hlogQ]
  have hmul := (div_le_iff₀ hη).mp hJlog
  have hstep := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
  have hcost := mul_le_mul_of_nonneg_left hcore hη.le
  nlinarith only [hcost, hstep, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]

end MrtShortVariance

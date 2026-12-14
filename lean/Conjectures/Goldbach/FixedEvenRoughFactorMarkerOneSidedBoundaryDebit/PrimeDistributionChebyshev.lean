import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.AnalyticToolsSummationAbel
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.AnalyticToolsSummationEulerMaclaurin
import Mathlib
-- Ported from AnalyticNumberTheory.PrimeDistribution.Chebyshev in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Nat hiding log
open Finset MeasureTheory Set Filter Asymptotics
open scoped Topology Nat.Prime ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.PrimeDistribution

def primePi (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

@[simp]
theorem primePi_natCast (n : ℕ) : primePi (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  simp [primePi]

theorem primePi_nonneg (x : ℝ) : 0 ≤ primePi x :=
  Nat.cast_nonneg _

theorem primePi_mono : Monotone primePi := fun _ _ hxy =>
  Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hxy))

theorem primePi_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : primePi x = 0 := by
  unfold primePi
  have hfl : ⌊x⌋₊ ≤ 1 := by
    by_cases hx0 : x < 0
    · simp [Nat.floor_of_nonpos hx0.le]
    · have h2 : ⌊x⌋₊ < 2 := (Nat.floor_lt (not_lt.mp hx0)).mpr (by exact_mod_cast hx)
      omega
  rw [Nat.primeCounting_eq_zero_iff.mpr hfl, Nat.cast_zero]

theorem primePi_pos {x : ℝ} (hx : 2 ≤ x) : 0 < primePi x := by
  have h2 : (1 : ℝ) ≤ primePi 2 := by
    unfold primePi
    rw [Nat.floor_ofNat]
    exact_mod_cast (by decide : 1 ≤ Nat.primeCounting 2)
  exact lt_of_lt_of_le zero_lt_one (h2.trans (primePi_mono hx))

theorem primePi_eq_card_primesLE (x : ℝ) : primePi x = ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by
  simp [primePi, Nat.primesLE_card_eq_primeCounting]

theorem primePi_eq_sum (x : ℝ) : primePi x = ∑ _p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) := by
  simp [primePi_eq_card_primesLE]

theorem psi_eq_sum_Icc (x : ℝ) : Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
  rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

theorem theta_eq_sum_primesLE (x : ℝ) :
    Chebyshev.theta x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p :=
  Chebyshev.theta_eq_sum_primesLE x

theorem theta_eq_sum_Icc (x : ℝ) :
    Chebyshev.theta x = ∑ p ∈ Finset.Icc 1 ⌊x⌋₊ with p.Prime, Real.log p := by
  rw [Chebyshev.theta, Finset.sum_filter, Finset.sum_filter, ← Finset.Icc_add_one_left_eq_Ioc,
    zero_add]

theorem theta_le_psi (x : ℝ) : Chebyshev.theta x ≤ Chebyshev.psi x :=
  Chebyshev.theta_le_psi x

theorem theta_le_primePi_mul_log (x : ℝ) : Chebyshev.theta x ≤ primePi x * Real.log x := by
  simpa [primePi] using Chebyshev.theta_le_pi_mul_log' x

theorem psi_le_primePi_mul_log (x : ℝ) : Chebyshev.psi x ≤ primePi x * Real.log x := by
  simpa [primePi] using Chebyshev.psi_le_primeCounting_mul_log' x

private theorem intervalIntegrable_inv_log (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 x := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hx]
  have hlog : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_two ht.1).ne'
  exact hlog.inv₀ fun t ht => (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne'

private theorem intervalIntegrable_inv_log_sq (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
  Chebyshev.intervalIntegrable_one_div_log_sq one_lt_two (lt_of_lt_of_le one_lt_two hx)

private theorem intervalIntegrable_log_div_mul_log_sq (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => Real.log t / (t * Real.log t ^ 2)) volume 2 x := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hx]
  have hlog : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_two ht.1).ne'
  refine hlog.div (continuousOn_id.mul (hlog.pow 2)) fun t ht =>
    mul_ne_zero (lt_of_lt_of_le zero_lt_two ht.1).ne'
      (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne')

theorem primePi_eq_theta_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    primePi x = Chebyshev.theta x / Real.log x +
      ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
  simpa [primePi] using Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

theorem theta_eq_primePi_mul_log_sub_integral {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta x = primePi x * Real.log x - ∫ t in (2 : ℝ)..x, primePi t / t := by
  simpa [primePi] using Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx

private theorem integral_inv_log_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hint_sub :
      ∫ t in (2 : ℝ)..x, ((Real.log t)⁻¹ - 1 / Real.log t ^ 2) =
        x / Real.log x - 2 / Real.log 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => u / Real.log u) ((Real.log t)⁻¹ - 1 / Real.log t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_two ht.1).ne'
      have hlog : Real.log t ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne'
      have h := (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlog
      refine h.congr_deriv ?_
      field_simp [ht0, hlog]
    have hint : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹ - 1 / Real.log t ^ 2) volume 2 x :=
      (intervalIntegrable_inv_log x hx).sub (intervalIntegrable_inv_log_sq x hx)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_sub (intervalIntegrable_inv_log x hx)
    (intervalIntegrable_inv_log_sq x hx)] at hint_sub
  linarith

private theorem intervalIntegrable_theta_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x

theorem primePi_sub_li_eq_theta_sub_id_abel {x : ℝ} (hx : 2 ≤ x) :
    primePi x - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
  have hpi := primePi_eq_theta_div_log_add_integral hx
  have hli := integral_inv_log_eq hx
  have h1 : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    intervalIntegrable_theta_div_mul_log_sq hx
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    intervalIntegrable_inv_log_sq x hx
  have hcongr :
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2) =
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_two ht.1).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne'
    field_simp [ht0, hlog]
  rw [hpi, hli]
  have hsub := intervalIntegral.integral_sub h1 h2
  rw [hcongr] at hsub
  linarith [show Chebyshev.theta x / Real.log x - x / Real.log x =
    (Chebyshev.theta x - x) / Real.log x by ring]

theorem abs_psi_sub_theta_le_sqrt_mul_log {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
  Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx

theorem abs_psi_sub_theta_le_mul_sqrt (x : ℝ) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ (Real.log 4 + 4) * 3 * Real.sqrt x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
  rcases le_total x 1 with hx | hx
  · rw [Chebyshev.theta_eq_zero_of_le_one hx, Chebyshev.psi_eq_zero_of_le_one hx, sub_self]
    positivity
  · have hpow (n : ℕ) (hn : 2 ≤ n) :
        Chebyshev.psi (x ^ (n : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      have hr : 0 ≤ x ^ (n : ℝ)⁻¹ := Real.rpow_nonneg (zero_le_one.trans hx) _
      refine (Chebyshev.psi_le_const_mul_self hr).trans ?_
      rw [Real.sqrt_eq_rpow, one_div]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx
          (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn : (2 : ℝ) ≤ n)))
        (by positivity)
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 2 le_rfl
    have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 3 (by omega)
    have h5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 5 (by omega)
    linarith

theorem psi_sub_theta_isBigO_sqrt :
    (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =O[atTop] Real.sqrt :=
  Chebyshev.isBigO_psi_sub_theta_sqrt

theorem primePi_sub_theta_div_log_isBigO :
    (fun x : ℝ => primePi x - Chebyshev.theta x / Real.log x) =O[atTop]
      (fun x : ℝ => x / Real.log x ^ 2) := by
  simpa [primePi] using Chebyshev.primeCounting_sub_theta_div_log_isBigO

private theorem integral_one_div_log_sq_le_of_le {a b : ℝ} (hab : a ≤ b) (ha : 1 < a) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) / Real.log a ^ 2 := by
  have hint := Chebyshev.intervalIntegrable_one_div_log_sq ha (ha.trans_le hab)
  have hmono : ∫ t in a..b, 1 / Real.log t ^ 2 ≤ ∫ _t in a..b, 1 / Real.log a ^ 2 := by
    refine intervalIntegral.integral_mono_on hab hint (by simp) fun t ht => ?_
    have hlog_pos : 0 < Real.log a := Real.log_pos ha
    have hlog_le : Real.log a ≤ Real.log t := Real.log_le_log (zero_lt_one.trans ha) ht.1
    exact one_div_le_one_div_of_le (sq_pos_of_pos hlog_pos) (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
  refine hmono.trans_eq ?_
  simp [div_eq_mul_inv]

theorem abs_primePi_sub_theta_div_log_le {x : ℝ} (hx : 4 ≤ x) :
    |primePi x - Chebyshev.theta x / Real.log x| ≤
      Real.log 4 * (4 * x / Real.log x ^ 2 + Real.sqrt x / Real.log 2 ^ 2) := by
  have hx2 : 2 ≤ x := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrtx : Real.sqrt x ≤ x := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  rw [primePi_eq_theta_div_log_add_integral hx2, add_sub_cancel_left]
  have hnorm : |∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)| ≤
      ∫ t in (2 : ℝ)..x, ‖Chebyshev.theta t / (t * Real.log t ^ 2)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hx2
  have hmono : ∫ t in (2 : ℝ)..x, ‖Chebyshev.theta t / (t * Real.log t ^ 2)‖ ≤
      ∫ t in (2 : ℝ)..x, Real.log 4 * (1 / Real.log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hx2 (intervalIntegrable_theta_div_mul_log_sq hx2).norm
      ((intervalIntegrable_inv_log_sq x hx2).const_mul _) fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_two ht.1
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne'
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Chebyshev.theta_nonneg t) (by positivity))]
    calc Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ (Real.log 4 * t) / (t * Real.log t ^ 2) := by
          gcongr
          exact Chebyshev.theta_le_log4_mul_x ht0.le
      _ = Real.log 4 * (1 / Real.log t ^ 2) := by field_simp [ht0.ne', hlogt]
  have heval : ∫ t in (2 : ℝ)..x, Real.log 4 * (1 / Real.log t ^ 2) =
      Real.log 4 * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hsplit : ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 =
      (∫ t in (2 : ℝ)..Real.sqrt x, 1 / Real.log t ^ 2) +
        ∫ t in Real.sqrt x..x, 1 / Real.log t ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Chebyshev.intervalIntegrable_one_div_log_sq one_lt_two (by linarith))
      (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))).symm
  have hleft : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / Real.log t ^ 2 ≤ Real.sqrt x / Real.log 2 ^ 2 := by
    refine (integral_one_div_log_sq_le_of_le hsqrt2 one_lt_two).trans ?_
    gcongr
    linarith
  have hright : ∫ t in Real.sqrt x..x, 1 / Real.log t ^ 2 ≤ 4 * x / Real.log x ^ 2 := by
    refine (integral_one_div_log_sq_le_of_le hsqrtx (by linarith)).trans ?_
    rw [Real.log_sqrt (by linarith), div_pow, div_div_eq_mul_div]
    have hle : x - Real.sqrt x ≤ x := by linarith [Real.sqrt_nonneg x]
    have hlogx_pos : 0 < Real.log x ^ 2 := sq_pos_of_pos (Real.log_pos (by linarith))
    calc (x - Real.sqrt x) * (2 : ℝ) ^ 2 / Real.log x ^ 2
        ≤ x * (2 : ℝ) ^ 2 / Real.log x ^ 2 := by gcongr
      _ = 4 * x / Real.log x ^ 2 := by ring
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc |∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)|
      ≤ Real.log 4 * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := hnorm.trans (hmono.trans_eq heval)
    _ ≤ Real.log 4 * (4 * x / Real.log x ^ 2 + Real.sqrt x / Real.log 2 ^ 2) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith) hlog4_nn

theorem tendsto_theta_div_iff_tendsto_psi_div (c : ℝ) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 c) ↔
      Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 c) := by
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) :=
    Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero
  constructor
  · intro h
    simpa using (h.add hdiff).congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [field])
  · intro h
    simpa using (h.sub hdiff).congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [field])

theorem tendsto_primePi_mul_log_div_iff_tendsto_theta_div (c : ℝ) :
    Tendsto (fun x : ℝ => primePi x * Real.log x / x) atTop (𝓝 c) ↔
      Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 c) := by
  have hdiff : Tendsto (fun x : ℝ => (primePi x * Real.log x - Chebyshev.theta x) / x)
      atTop (𝓝 0) := by
    simpa [primePi] using Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  constructor
  · intro h
    simpa using (h.sub hdiff).congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [field])
  · intro h
    simpa using (h.add hdiff).congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [field])

theorem theta_le_log4_mul_x {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x hx

theorem psi_le_const_mul_self {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
  Chebyshev.psi_le_const_mul_self hx

theorem psi_ge_explicit {x : ℝ} (hx : 2 ≤ x) : (Real.log 2 / 3) * x ≤ Chebyshev.psi x := by
  have hfl2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Chebyshev.psi_eq_psi_coe_floor]
  by_cases h7 : 7 ≤ ⌊x⌋₊
  · have h3 : x ≤ 3 * (⌊x⌋₊ : ℝ) := by
      have : (7 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h7
      linarith
    calc (Real.log 2 / 3) * x
        ≤ (Real.log 2 / 3) * (3 * (⌊x⌋₊ : ℝ)) := by gcongr
      _ = (⌊x⌋₊ : ℝ) * Real.log 2 := by ring
      _ ≤ Chebyshev.psi (⌊x⌋₊ : ℝ) := Chebyshev.psi_ge_of_seven_le h7
  · have hlt7 : ⌊x⌋₊ < 7 := not_le.mp h7
    have hn_bound : (((⌊x⌋₊ + 1 : ℕ) : ℝ)) * Real.log 2 / 3 ≤ Chebyshev.psi (⌊x⌋₊ : ℝ) := by
      have hpow_le : (2 : ℕ) ^ (⌊x⌋₊ + 1) ≤ (Nat.lcmUpto ⌊x⌋₊) ^ 3 := by
        interval_cases h : ⌊x⌋₊ <;> decide
      have hlog_le : Real.log ((2 : ℝ) ^ (⌊x⌋₊ + 1)) ≤ Real.log ((Nat.lcmUpto ⌊x⌋₊ : ℝ) ^ 3) := by
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast hpow_le
      rw [Real.log_pow, Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at hlog_le
      push_cast at hlog_le ⊢
      linarith
    calc (Real.log 2 / 3) * x
        ≤ (Real.log 2 / 3) * ((⌊x⌋₊ : ℝ) + 1) := by gcongr
      _ = (((⌊x⌋₊ + 1 : ℕ) : ℝ)) * Real.log 2 / 3 := by push_cast; ring
      _ ≤ Chebyshev.psi (⌊x⌋₊ : ℝ) := hn_bound

theorem theta_ge_explicit {x : ℝ} (hx : 3600 ≤ x) : (Real.log 2 / 4) * x ≤ Chebyshev.theta x := by
  have hx7 : 7 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hpsi : (⌊x⌋₊ : ℝ) * Real.log 2 ≤ Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor]
    exact Chebyshev.psi_ge_of_seven_le hx7
  have hx_floor : (6 / 7 : ℝ) * x ≤ (⌊x⌋₊ : ℝ) := by
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    linarith
  have hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ (Real.log 4 + 4) * 3 * Real.sqrt x := by
    have h := abs_psi_sub_theta_le_mul_sqrt x
    rwa [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))] at h
  have hlog4_lt : Real.log 4 < 2 := by
    have h4_lt : (4 : ℝ) < Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h4_lt
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [show (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) by simp]
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
            rw [Real.sqrt_eq_rpow, Real.exp_one_rpow]
        _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (Real.exp_pos 1).le hsq
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hsqrt_le : 60 * Real.sqrt x ≤ x := by
    have hsq : (60 * Real.sqrt x) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg x]
  have hC_lt : (Real.log 4 + 4) * 3 * Real.sqrt x ≤ (3 / 10 : ℝ) * x := by
    have h1 : (Real.log 4 + 4) * 3 < 18 := by linarith
    have h2 : (Real.log 4 + 4) * 3 * Real.sqrt x ≤ 18 * Real.sqrt x := by
      gcongr
    linarith
  have hmain : (6 / 7 - 1 / 4 : ℝ) * Real.log 2 * x ≥ (3 / 10 : ℝ) * x := by
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpsi_low : (6 / 7 : ℝ) * Real.log 2 * x ≤ Chebyshev.psi x := by
    have hmul : (6 / 7 : ℝ) * x * Real.log 2 ≤ (⌊x⌋₊ : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hx_floor hlog2_pos.le
    linarith
  linarith

theorem primePi_le_explicit {x : ℝ} (hx : 1 < x) :
    primePi x ≤ (2 * Real.log 4 + 2) * (x / Real.log x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hsqrt1 : 1 < Real.sqrt x := Real.lt_sqrt_of_sq_lt (by simpa using hx)
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx0]
    ring
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := Real.log_pos hsqrt1
  have hlog_sqrt_le : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hsqrt1)).trans (by linarith)
  have hsqrt_le : Real.sqrt x ≤ 2 * x / Real.log x := by
    have h1 : Real.sqrt x * Real.log x ≤ 2 * x := by
      have hmul : Real.log x ≤ 2 * Real.sqrt x := by linarith
      calc Real.sqrt x * Real.log x
          ≤ Real.sqrt x * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg x)
        _ = 2 * (Real.sqrt x) ^ 2 := by ring
        _ = 2 * x := by rw [Real.sq_sqrt hx0.le]
    exact (le_div_iff₀ hlogx).mpr h1
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  change primePi x ≤ Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x at hpi
  rw [hlog_sqrt] at hpi
  have hdiv : Real.log 4 * x / (Real.log x / 2) = (2 * Real.log 4) * (x / Real.log x) := by
    field_simp [hlogx.ne']
  rw [hdiv] at hpi
  linarith [show 2 * x / Real.log x = 2 * (x / Real.log x) by ring]

theorem primePi_ge_explicit {x : ℝ} (hx : 2 ≤ x) :
    (Real.log 2 / 4) * (x / Real.log x) ≤ primePi x := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  by_cases hx4 : 4 ≤ x
  · have hfl4 : 4 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx4
    have hfl_pos : (1 : ℝ) < ⌊x⌋₊ := by
      have : (4 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl4
      linarith
    have hlog_fl_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos hfl_pos
    have hlog_fl_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have hx_le : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
      have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have : (4 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl4
      linarith
    have hpi4 : (⌊x⌋₊ : ℝ) * Real.log 2 / Real.log (⌊x⌋₊ : ℝ) ≤ primePi x := by
      simpa [primePi] using Chebyshev.pi_ge_of_four_le hfl4
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc (Real.log 2 / 4) * (x / Real.log x)
        ≤ (Real.log 2 / 4) * ((2 * (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ)) := by
          gcongr
      _ = ((⌊x⌋₊ : ℝ) * Real.log 2 / Real.log (⌊x⌋₊ : ℝ)) / 2 := by ring
      _ ≤ (⌊x⌋₊ : ℝ) * Real.log 2 / Real.log (⌊x⌋₊ : ℝ) := by
          have hnn : 0 ≤ (⌊x⌋₊ : ℝ) * Real.log 2 / Real.log (⌊x⌋₊ : ℝ) := by positivity
          linarith
      _ ≤ primePi x := hpi4
  · have hx_lt4 : x < 4 := not_le.mp hx4
    have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (Real.log 2 / 4) * (x / Real.log x) ≤ 1 := by
      calc (Real.log 2 / 4) * (x / Real.log x)
          ≤ (Real.log 2 / 4) * (4 / Real.log 2) := by
            gcongr
        _ = 1 := by field_simp [hlog2_pos.ne']
    have hpi1 : 1 ≤ primePi x := by
      have h2 : (1 : ℝ) ≤ primePi 2 := by
        unfold primePi
        rw [Nat.floor_ofNat]
        exact_mod_cast (by decide : 1 ≤ Nat.primeCounting 2)
      exact h2.trans (primePi_mono hx)
    exact h1.trans hpi1

theorem sum_vonMangoldt_mul_floor_div (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) = Real.log (N ! : ℝ) := by
  rw [← sum_log_eq_log_factorial N]
  have hlog : ∀ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d :=
    fun m _ => (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [Finset.sum_congr rfl hlog]
  have hdiv : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, Λ d = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then Λ d else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq, hm0, not_false_eq_true,
      and_true]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd).trans (Finset.mem_Icc.mp hm).2⟩, hd⟩
    · exact fun hd => hd.2
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_mem := Finset.mem_Icc.mp hd
  have hd_pos : 0 < d := hd_mem.1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : #{m ∈ Finset.Icc 1 N | d ∣ m} = N / d := by
    have hbij : Finset.image (fun k : ℕ => d * k) (Finset.Icc 1 (N / d)) =
        (Finset.Icc 1 N).filter (fun m => d ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        exact ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hd_pos hk1),
            (Nat.mul_le_mul_left d hkd).trans (Nat.mul_div_le N d)⟩,
          dvd_mul_right d k⟩
      · rintro ⟨⟨hm1, hmN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hmN)⟩, rfl⟩
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
    rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
    simp
  rw [hcard]

theorem abs_sum_vonMangoldt_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| ≤ Real.log 4 + 8 := by
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hfac := sum_vonMangoldt_mul_floor_div N
  rw [← sum_log_eq_log_factorial N] at hfac
  have hstirl := abs_sum_log_sub_le hN1
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have hle : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_pos
    linarith
  have hdiff_nn :
      0 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
        ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hdiv_le : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
      exact_mod_cast Nat.div_mul_le_self N n
    have hmul_eq : (N : ℝ) * (Λ n / n) = Λ n * ((N : ℝ) / n) := by ring
    rw [hmul_eq, ← mul_sub]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hdiv_le)
  have hdiff_le :
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
          ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) ≤
        Chebyshev.psi N := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hlt : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have : N < (N / n + 1) * n := by
        have hlt_nat := Nat.lt_div_mul_add hn_pos (a := N)
        linarith [show (N / n + 1) * n = N / n * n + n by ring]
      exact_mod_cast this
    have hmul_eq : (N : ℝ) * (Λ n / n) = Λ n * ((N : ℝ) / n) := by ring
    rw [hmul_eq, ← mul_sub]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  have hpsiN : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self hN_pos.le
  have hN_bound : |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N| ≤ Real.log 4 + 7 := by
    have hmain : |((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n) - ((N : ℝ) * Real.log N - N)| ≤
        (Real.log 4 + 6) * (N : ℝ) := by
      have h1 : |(∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)) - ((N : ℝ) * Real.log N - N)| ≤
          2 * (N : ℝ) := by
        rw [hfac]
        exact hstirl.trans hlogN_le
      have h2 : |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
          ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)| ≤ (Real.log 4 + 4) * (N : ℝ) := by
        rw [abs_of_nonneg hdiff_nn]
        exact hdiff_le.trans hpsiN
      calc |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n - ((N : ℝ) * Real.log N - N)|
          ≤ |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
              ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)| +
            |∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) - ((N : ℝ) * Real.log N - N)| :=
            abs_sub_le _ _ _
        _ ≤ (Real.log 4 + 4) * (N : ℝ) + 2 * (N : ℝ) := add_le_add h2 h1
        _ = (Real.log 4 + 6) * (N : ℝ) := by ring
    have hdivN : |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1| ≤ Real.log 4 + 6 := by
      have hmul_abs : |(N : ℝ) * (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1)| ≤
          (N : ℝ) * (Real.log 4 + 6) := by
        have heq : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1) =
            (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n - ((N : ℝ) * Real.log N - N) := by ring
        rw [heq]
        exact hmain.trans_eq (by ring)
      rw [abs_mul, abs_of_pos hN_pos] at hmul_abs
      exact (mul_le_mul_iff_right₀ hN_pos).mp hmul_abs
    calc |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N|
        ≤ |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1| + 1 := by
          have := abs_sub (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1) 1
          simpa using this
      _ ≤ (Real.log 4 + 6) + 1 := add_le_add hdivN le_rfl
      _ = Real.log 4 + 7 := by ring
  have hlog_diff : |Real.log x - Real.log N| ≤ 1 := by
    have hx_le : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h0 : 0 ≤ Real.log x - Real.log N := sub_nonneg.mpr (Real.log_le_log hN_pos hNx)
    have hle : Real.log x - Real.log N ≤ 1 := by
      rw [← Real.log_div (by linarith) hN_pos.ne']
      calc Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
        _ ≤ (N + 1) / N - 1 := by gcongr
        _ = (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']; ring
        _ ≤ 1 := inv_le_one_of_one_le₀ h1N
    rwa [abs_of_nonneg h0]
  calc |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log x|
      ≤ |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N| + |Real.log x - Real.log N| := by
        rw [abs_sub_comm (Real.log x)]
        exact abs_sub_le _ _ _
    _ ≤ (Real.log 4 + 7) + 1 := add_le_add hN_bound hlog_diff
    _ = Real.log 4 + 8 := by ring

theorem sum_vonMangoldt_div_sub_log_isBigO_one :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨Real.log 4 + 8, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_sum_vonMangoldt_div_sub_log_le hx

theorem sum_not_prime_vonMangoldt_div_le (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n ≤ 2 * ((Real.log 4 + 4) * 3) := by
  let C₀ : ℝ := (Real.log 4 + 4) * 3
  rcases lt_or_ge x 1 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    simp [hfl]
    positivity
  · let c : ℕ → ℝ := fun n => if n.Prime then 0 else Λ n
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> simp [c, hp, div_eq_mul_inv]
    have hc_partial : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = Chebyshev.psi t - Chebyshev.theta t := by
      intro t
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter,
        ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : k.Prime <;> simp [c, hp]
    have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt (fun u : ℝ => u⁻¹) (-t ^ (-2 : ℝ)) t := by
      intro t ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
      convert hasDerivAt_inv ht0 using 1
      rw [Real.rpow_neg (lt_of_lt_of_le zero_lt_one ht.1).le, Real.rpow_two]
    have hcont : ContinuousOn (fun t : ℝ => -t ^ (-2 : ℝ)) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.neg (continuousOn_of_forall_continuousAt fun t ht => ?_)
      exact Real.continuousAt_rpow_const t (-2) (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have hAbel := abel_summation_Icc_one_hasDerivAt c hx hderiv hcont
    rw [hsum_eq, hAbel, hc_partial x]
    have hcongr_int : ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * (-t ^ (-2 : ℝ)) =
        -∫ t in (1 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [hc_partial t]
      ring
    rw [hcongr_int, sub_neg_eq_add]
    have hR_bound : ∀ t : ℝ, Chebyshev.psi t - Chebyshev.theta t ≤ C₀ * Real.sqrt t := by
      intro t
      have h := abs_psi_sub_theta_le_mul_sqrt t
      rwa [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))] at h
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hterm1 : (Chebyshev.psi x - Chebyshev.theta x) * x⁻¹ ≤ C₀ * x ^ (-1 / 2 : ℝ) := by
      calc (Chebyshev.psi x - Chebyshev.theta x) * x⁻¹
          ≤ (C₀ * Real.sqrt x) * x⁻¹ := by
            exact mul_le_mul_of_nonneg_right (hR_bound x) (inv_nonneg.mpr hx0.le)
        _ = C₀ * (x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]
            ring
        _ = C₀ * x ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_add hx0]
            norm_num
    have hrpow_cont : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Icc (1 : ℝ) x) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have hbound : IntegrableOn (fun t : ℝ => C₀ * t ^ (-3 / 2 : ℝ)) (Set.Icc 1 x) :=
      hrpow_cont.integrableOn_Icc.const_mul C₀
    have h_psi_int : IntervalIntegrable
        (fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ)) volume 1 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      have hmono : Monotone fun t : ℝ => Chebyshev.psi t - Chebyshev.theta t := by
        intro a b hab
        dsimp only
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)))
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hmeas : Measurable fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) :=
        hmono.measurable.mul (measurable_id.pow_const (-2 : ℝ))
      refine Integrable.mono' hbound hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hR_nn : 0 ≤ Chebyshev.psi t - Chebyshev.theta t :=
        sub_nonneg.mpr (Chebyshev.theta_le_psi t)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR_nn (Real.rpow_nonneg ht0.le _))]
      calc (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ)
          ≤ (C₀ * Real.sqrt t) * t ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (hR_bound t) (Real.rpow_nonneg ht0.le _)
        _ = C₀ * (t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = C₀ * t ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    have hrhs_int : IntervalIntegrable (fun t : ℝ => C₀ * t ^ (-3 / 2 : ℝ)) volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hbound
    have hmono_int : ∫ t in (1 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) ≤
        ∫ t in (1 : ℝ)..x, C₀ * t ^ (-3 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hx h_psi_int hrhs_int fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hle : (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) ≤
          (C₀ * Real.sqrt t) * t ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hR_bound t) (Real.rpow_nonneg ht0.le _)
      refine hle.trans_eq ?_
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ht0]
      norm_num
    have heval_int : ∫ t in (1 : ℝ)..x, C₀ * t ^ (-3 / 2 : ℝ) =
        2 * C₀ * (1 - x ^ (-1 / 2 : ℝ)) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) x := by
        rw [Set.uIcc_of_le hx]
        exact fun h => lt_irrefl (0 : ℝ) (lt_of_lt_of_le zero_lt_one h.1)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
      have hexp : (-3 / 2 : ℝ) + 1 = (-1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.one_rpow]
      ring
    have hx_neg_half_nn : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hC₀_nn : 0 ≤ C₀ := by positivity
    linarith [hterm1, hmono_int, heval_int, mul_nonneg hC₀_nn hx_neg_half_nn]

def mertensOneBound : ℝ := (Real.log 4 + 8) + 2 * ((Real.log 4 + 4) * 3)

theorem mertensOneBound_pos : 0 < mertensOneBound := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold mertensOneBound
  linarith

theorem abs_mertens_one_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertensOneBound := by
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n := by
    have hprime : ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p =
        ∑ p ∈ Finset.Icc 1 ⌊x⌋₊ with p.Prime, Λ p / p := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hprime, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime]
    ring
  have h1 := abs_sum_vonMangoldt_div_sub_log_le hx
  have h2 := sum_not_prime_vonMangoldt_div_le x
  have h2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n :=
    Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have h2_abs : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p| ≤
      2 * ((Real.log 4 + 4) * 3) := by
    rw [hsplit, abs_of_nonneg h2_nn]
    exact h2
  calc |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x|
      ≤ |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n| +
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| := abs_sub_le _ _ _
    _ = |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p| +
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| := by rw [abs_sub_comm]
    _ ≤ 2 * ((Real.log 4 + 4) * 3) + (Real.log 4 + 8) := add_le_add h2_abs h1
    _ = mertensOneBound := by rw [mertensOneBound]; ring

theorem mertens_first_theorem :
    (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨mertensOneBound, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_mertens_one_sub_log_le hx

theorem mertens_first_theorem_tendsto :
    Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p) / Real.log x)
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x) / Real.log x) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul mertensOneBound)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_mertens_one_sub_log_le (by linarith))
      (inv_nonneg.mpr hlog_pos.le)
  have h1 : Tendsto (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x) / Real.log x + 1)
      atTop (𝓝 (0 + 1)) := h0.add tendsto_const_nhds
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp [hlog]
  ring

private def mertensOneSum (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p

def mertensOneRem (t : ℝ) : ℝ :=
  (∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p) - Real.log t

private lemma mertensOneSum_mono : Monotone mertensOneSum := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hab))
    fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

private lemma measurable_mertensOneRem : Measurable mertensOneRem :=
  mertensOneSum_mono.measurable.sub Real.measurable_log

theorem abs_mertensOneRem_le {t : ℝ} (ht : 1 ≤ t) : |mertensOneRem t| ≤ mertensOneBound :=
  abs_mertens_one_sub_log_le ht

private lemma integrableOn_inv_mul_log_sq_Ioi {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Ioi x) ∧
      ∫ t in Set.Ioi x, (t * Real.log t ^ 2)⁻¹ = (Real.log x)⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le one_lt_two (hx.trans ht)
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert ((Real.hasDerivAt_log ht0).inv hlog).neg using 1
    field_simp [ht0, hlog]
  have hpos : ∀ t ∈ Set.Ioi x, 0 ≤ (t * Real.log t ^ 2)⁻¹ := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_two (hx.trans ht.le)
    positivity
  have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa only [neg_zero] using hinv.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim

theorem integrableOn_mertensOneRem_div :
    IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi (2 : ℝ)) := by
  have hbase := (integrableOn_inv_mul_log_sq_Ioi (le_rfl : (2 : ℝ) ≤ 2)).1.const_mul mertensOneBound
  refine Integrable.mono' hbase ?_ ?_
  · exact (measurable_mertensOneRem.div
      (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := one_lt_two.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hden_pos : 0 < t * Real.log t ^ 2 := mul_pos ht0 (sq_pos_of_pos hlog_pos)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_mertensOneRem_le (by linarith))
      (inv_nonneg.mpr hden_pos.le)

def meisselMertensConstant : ℝ :=
  1 - Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensOneRem t / (t * Real.log t ^ 2)

theorem sum_inv_primes_eq_abel {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      Real.log (Real.log x) + meisselMertensConstant + mertensOneRem x / Real.log x -
        ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log p / p else 0
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert (Real.hasDerivAt_log ht0).inv hlogt using 1
    field_simp [ht0, hlogt]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hcont : ContinuousOn (deriv (fun u : ℝ => (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hEq : Set.EqOn (deriv (fun u : ℝ => (Real.log u)⁻¹))
        (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) :=
      fun t ht => (hderiv t ht).deriv
    refine ContinuousOn.congr ?_ hEq
    have hlog_cc : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
      Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_two ht.1).ne'
    refine (continuousOn_id.mul (hlog_cc.pow 2)).inv₀ (fun t ht => ?_) |>.neg
    exact mul_ne_zero (lt_of_lt_of_le zero_lt_two ht.1).ne'
      (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne')
  have hAbel := abel_summation_Ioc_one c zero_le_two hx hdiff hcont
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = mertensOneSum t := by
    intro t
    unfold mertensOneSum
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter]
  have hLHS : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      (2 : ℝ)⁻¹ + ∑ k ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, c k * (Real.log k)⁻¹ := by
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_natCast 2
    have hfl_x : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hx
    have hIcc : Finset.Icc 2 ⌊x⌋₊ = insert 2 (Finset.Ioc 2 ⌊x⌋₊) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hprime_sum : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
        ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k * (Real.log k)⁻¹ := by
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hp : k.Prime
      · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlogk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
        simp only [c, hp, ↓reduceIte]
        field_simp [hlogk]
      · simp [c, hp]
    rw [hfl2, hprime_sum, hIcc, Finset.sum_insert (by simp)]
    have h2val : c 2 * (Real.log ((2 : ℕ) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      simp only [c, Nat.prime_two, ↓reduceIte, Nat.cast_ofNat]
      field_simp [hlog2.ne']
    rw [h2val]
  have h2_term : mertensOneSum 2 * (Real.log 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [mertensOneSum, Nat.floor_ofNat]
    have hpl : Nat.primesLE 2 = {2} := by decide
    rw [hpl, Finset.sum_singleton]
    push_cast
    field_simp [hlog2.ne']
  have hAbel' : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      mertensOneSum x / Real.log x +
        ∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) := by
    rw [hLHS, hAbel, hc_sum, hc_sum, h2_term]
    have hint_congr :
        ∫ t in (2 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) *
            deriv (fun u : ℝ => (Real.log u)⁻¹) t =
          -∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [hc_sum, (hderiv t ht).deriv]
      ring
    rw [hint_congr]
    ring
  have hint_log : ∫ t in (2 : ℝ)..x, Real.log t / (t * Real.log t ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (Real.log t / (t * Real.log t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
      have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hc := (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
      refine hc.congr_deriv ?_
      field_simp [ht0, hlogt]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_log_div_mul_log_sq x hx)
  have hint_rem : IntervalIntegrable (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2))
      volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact integrableOn_mertensOneRem_div.mono_set Set.Ioc_subset_Ioi_self
  have hint_log_int := intervalIntegrable_log_div_mul_log_sq x hx
  have hsum_split : ∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..x, Real.log t / (t * Real.log t ^ 2)) +
        ∫ t in (2 : ℝ)..x, mertensOneRem t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_add hint_log_int hint_rem]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [mertensOneRem, mertensOneSum]
    ring
  have hIoi_split : ∫ t in Set.Ioi (2 : ℝ), mertensOneRem t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..x, mertensOneRem t / (t * Real.log t ^ 2)) +
        ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
    have h1 : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioc 2 x) :=
      integrableOn_mertensOneRem_div.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
      integrableOn_mertensOneRem_div.mono_set (Set.Ioi_subset_Ioi hx)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
      intervalIntegral.integral_of_le hx]
  have hx_split : mertensOneSum x / Real.log x = 1 + mertensOneRem x / Real.log x := by
    dsimp only [mertensOneRem, mertensOneSum]
    field_simp [hlogx.ne']
    ring
  rw [hAbel', hx_split, hsum_split, hint_log, meisselMertensConstant, hIoi_split]
  ring

theorem abs_mertens_two_sub_le {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - (Real.log (Real.log x) + meisselMertensConstant)| ≤
      (2 * mertensOneBound) / Real.log x := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hdiff : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ -
        (Real.log (Real.log x) + meisselMertensConstant) =
      mertensOneRem x / Real.log x - ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
    rw [sum_inv_primes_eq_abel hx]
    ring
  have h1 : |mertensOneRem x / Real.log x| ≤ mertensOneBound / Real.log x := by
    rw [abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (abs_mertensOneRem_le (by linarith)) hlogx.le
  have htail := integrableOn_inv_mul_log_sq_Ioi hx
  have h_int : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrableOn_mertensOneRem_div.mono_set (Set.Ioi_subset_Ioi hx)
  have h2 : |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)| ≤
      mertensOneBound / Real.log x := by
    have hnorm : ‖∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)‖ ≤
        ∫ t in Set.Ioi x, ‖mertensOneRem t / (t * Real.log t ^ 2)‖ :=
      norm_integral_le_integral_norm _
    have hmono : ∫ t in Set.Ioi x, ‖mertensOneRem t / (t * Real.log t ^ 2)‖ ≤
        ∫ t in Set.Ioi x, mertensOneBound * (t * Real.log t ^ 2)⁻¹ := by
      refine setIntegral_mono_on h_int.norm (htail.1.const_mul mertensOneBound) measurableSet_Ioi
        fun t ht => ?_
      have ht1 : 1 < t := hx1.trans ht
      have hden_pos : 0 < t * Real.log t ^ 2 :=
        mul_pos (zero_lt_one.trans ht1) (sq_pos_of_pos (Real.log_pos ht1))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (abs_mertensOneRem_le (by linarith))
        (inv_nonneg.mpr hden_pos.le)
    have heval : ∫ t in Set.Ioi x, mertensOneBound * (t * Real.log t ^ 2)⁻¹ =
        mertensOneBound / Real.log x := by
      rw [integral_const_mul, htail.2, div_eq_mul_inv]
    rw [← Real.norm_eq_abs]
    exact hnorm.trans (hmono.trans_eq heval)
  rw [hdiff]
  calc |mertensOneRem x / Real.log x - ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)|
      ≤ |mertensOneRem x / Real.log x| +
          |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)| := abs_sub _ _
    _ ≤ mertensOneBound / Real.log x + mertensOneBound / Real.log x := add_le_add h1 h2
    _ = (2 * mertensOneBound) / Real.log x := by ring


end AnalyticNumberTheory.PrimeDistribution
end
end

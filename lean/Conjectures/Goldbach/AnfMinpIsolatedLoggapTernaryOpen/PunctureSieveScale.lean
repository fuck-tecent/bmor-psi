import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ModFourScale

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open scoped BigOperators Topology

private theorem eventually_log_le_sqrt_div :
    ∀ᶠ t : ℝ in atTop, Real.log t ≤ Real.sqrt t / 100 := by
  have ht := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_lt_const
    (show (0 : ℝ) < 1 / 100 by norm_num)] with t ht₀ h
  change Real.log t / t ^ (1 / 2 : ℝ) < 1 / 100 at h
  rw [← Real.sqrt_eq_rpow] at h
  linarith only [(div_lt_iff₀ (Real.sqrt_pos.2 ht₀)).mp h]

private theorem log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith



theorem eventually_puncture_sieve_scale : ∀ᶠ x : ℝ in atTop,
    let ℓ := Real.log x
    let z := ⌊ℓ ^ (10 : ℕ)⌋₊
    let r := ⌊Real.sqrt ℓ⌋₊
    let m := 2 * r + 1
    1 / ℓ - Real.exp (2 * (Real.log ℓ / 3)) / (2 : ℝ) ^ (m + 1) ≥ 1 / (2 * ℓ) ∧
      ∀ L : ℕ, x / 5 ≤ (L : ℝ) →
        (((z : ℝ) ^ m + 1) * (2 : ℝ) ^ m) ≤ ((L : ℝ) + 1) / (4 * ℓ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10000 : ℝ)),
    Real.tendsto_log_atTop.eventually eventually_log_le_sqrt_div] with x hx hℓ hlogℓ
  let ℓ := Real.log x
  let s := Real.sqrt ℓ
  let z := ⌊ℓ ^ (10 : ℕ)⌋₊
  let r := ⌊s⌋₊
  let m := 2 * r + 1
  change 10000 ≤ ℓ at hℓ
  change Real.log ℓ ≤ s / 100 at hlogℓ
  change 1 / ℓ - Real.exp (2 * (Real.log ℓ / 3)) / (2 : ℝ) ^ (m + 1) ≥ 1 / (2 * ℓ) ∧ _
  have hx₀ : 0 < x := by linarith
  have hℓ₀ : 0 < ℓ := Real.log_pos hx
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = ℓ := Real.sq_sqrt hℓ₀.le
  have hs : 100 ≤ s := by nlinarith only [hℓ, hs₀, hsq]
  have hmlo : 2 * s ≤ ((m + 1 : ℕ) : ℝ) := by
    have hr := Nat.lt_floor_add_one s
    push_cast
    unfold m
    push_cast
    linarith only [hr]
  have hmhi : (m : ℝ) ≤ 3 * s := by
    have hr : (r : ℝ) ≤ s := Nat.floor_le hs₀
    unfold m
    push_cast
    linarith only [hr, hs]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  constructor
  · have he : Real.exp (2 * (Real.log ℓ / 3)) / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 * ℓ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [one_mul, ← Real.exp_log (show 0 < 2 * ℓ by positivity), ← Real.exp_add,
        ← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by norm_num) hℓ₀.ne']
      have hright : s ≤ Real.log 2 * ((m + 1 : ℕ) : ℝ) := by
        have h := mul_le_mul_of_nonneg_right log_two_lower (Nat.cast_nonneg (α := ℝ) (m + 1))
        linarith only [h, hmlo]
      linarith only [hlogℓ, hlog2, hs, hright]
    linarith only [he, show 1 / (2 * ℓ) + 1 / (2 * ℓ) = 1 / ℓ by ring]
  · intro L hL
    have hz : (z : ℝ) ≤ ℓ ^ (10 : ℕ) := Nat.floor_le (by positivity)
    have hℓ₁ : 1 ≤ ℓ := by linarith only [hℓ]
    have hone : 1 ≤ (ℓ ^ (10 : ℕ)) ^ m := one_le_pow₀ (one_le_pow₀ hℓ₁)
    have hround : ((z : ℝ) ^ m + 1) * (2 : ℝ) ^ m ≤ 2 * (2 * ℓ ^ (10 : ℕ)) ^ m := by
      have hbase := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) z) hz m
      have hsum : (z : ℝ) ^ m + 1 ≤ 2 * (ℓ ^ (10 : ℕ)) ^ m := by linarith only [hbase, hone]
      calc
        _ ≤ (2 * (ℓ ^ (10 : ℕ)) ^ m) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hround' : (2 * ℓ ^ (10 : ℕ)) ^ m * (40 * ℓ) ≤ x := by
      apply (Real.log_le_log_iff (by positivity) hx₀).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (pow_ne_zero _ hℓ₀.ne'), Real.log_pow,
        Real.log_mul (by norm_num) hℓ₀.ne']
      change _ ≤ ℓ
      have hlog40 : Real.log 40 ≤ 39 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 by norm_num)
        norm_num at h
        exact h
      have hlogbase : Real.log 2 + 10 * Real.log ℓ ≤ 1 + s / 10 := by
        linarith only [hlog2, hlogℓ]
      have hprod := (mul_le_mul_of_nonneg_left hlogbase (Nat.cast_nonneg (α := ℝ) m)).trans
        (mul_le_mul_of_nonneg_right hmhi (show 0 ≤ 1 + s / 10 by positivity))
      norm_num only [Nat.cast_ofNat]
      calc
        _ ≤ 39 + s / 100 + 3 * s * (1 + s / 10) := by linarith only [hlog40, hprod, hlogℓ]
        _ ≤ ℓ := by
          have hss : 100 * s ≤ s ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hs₀]
          nlinarith only [hss, hsq, hs]
    have hmul := mul_le_mul_of_nonneg_right hround (show 0 ≤ 4 * ℓ by positivity)
    apply (le_div_iff₀ (show 0 < 4 * ℓ by positivity)).2
    linarith only [hmul, hround', hL]



theorem eventually_puncture_sieve_window {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      let y := ⌈x * (Real.log x) ^ δ⌉₊
      let L := y / 4
      x / 5 ≤ (L : ℝ) ∧ (y : ℝ) / 4 ≤ (L : ℝ) + 1 ∧ (y : ℝ) ≤ x ^ 2 := by
  filter_upwards [eventually_ge_atTop (20 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hlog
  let y := ⌈x * (Real.log x) ^ δ⌉₊
  let L := y / 4
  change x / 5 ≤ (L : ℝ) ∧ (y : ℝ) / 4 ≤ (L : ℝ) + 1 ∧ (y : ℝ) ≤ x ^ 2
  have hx₀ : 0 ≤ x := by linarith
  have hpowlo := Real.one_le_rpow hlog hδ
  have hpowhi : (Real.log x) ^ δ ≤ Real.log x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog hδ'
  have hylo : x ≤ (y : ℝ) := (le_mul_of_one_le_right hx₀ hpowlo).trans (Nat.le_ceil _)
  have hyhi := Nat.ceil_lt_add_one (show 0 ≤ x * (Real.log x) ^ δ by
    exact mul_nonneg hx₀ (Real.rpow_nonneg (by linarith) _))
  have hL : (y : ℝ) ≤ 4 * (L : ℝ) + 3 := by
    exact_mod_cast (show y ≤ 4 * L + 3 by dsimp only [L]; omega)
  have hloghi := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
  exact ⟨by linarith only [hylo, hL, hx], by linarith only [hL],
    by nlinarith only [hyhi, mul_le_mul_of_nonneg_left (hpowhi.trans hloghi) hx₀, hx]⟩


theorem eventually_square_lt_puncture_target {K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, x ^ (2 : ℕ) < Real.exp (x / K) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 (inv_pos.mpr hK)).tendsto_div_nhds_zero
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with x hx
  change x ^ (2 : ℕ) / Real.exp (K⁻¹ * x) < 1 at hx
  simpa only [one_mul, mul_comm K⁻¹ x, ← div_eq_mul_inv] using
    (div_lt_iff₀ (Real.exp_pos (K⁻¹ * x))).mp hx



theorem eventually_puncture_reciprocal_sum : ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ primesUpTo ⌊(Real.log x) ^ (10 : ℕ)⌋₊, 2 / (p : ℝ)) ≤ Real.log (Real.log x) / 3 := by
  let z (x : ℝ) := ⌊(Real.log x) ^ (10 : ℕ)⌋₊
  let t (x : ℝ) := Real.log (Real.log x)
  have hz : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop (by decide : (10 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hz.eventually eventually_reciprocal_sum, hz.eventually_ge_atTop 2,
    ht.eventually_ge_atTop 150, ht.eventually eventually_log_le_sqrt_div] with x hsum hz2 ht150 htlog
  change (∑ p ∈ primesUpTo (z x), 2 / (p : ℝ)) ≤ t x / 3
  have hz1 : 1 < (z x : ℝ) := by exact_mod_cast (show 1 < z x by omega)
  have hlogz : Real.log (z x : ℝ) ≤ 10 * t x := by
    have h := Real.log_le_log (show 0 < (z x : ℝ) by linarith) (Nat.floor_le (by positivity))
    change Real.log (z x : ℝ) ≤ Real.log ((Real.log x) ^ (10 : ℕ)) at h
    simpa only [Real.log_pow, Nat.cast_ofNat, t] using h
  have hloglogz := Real.log_le_log (Real.log_pos hz1) hlogz
  rw [Real.log_mul (by norm_num) (by linarith : t x ≠ 0)] at hloglogz
  have hsqrt : Real.sqrt (t x) ≤ t x := by
    have hs₀ := Real.sqrt_nonneg (t x)
    have hsq := Real.sq_sqrt (show 0 ≤ t x by linarith)
    nlinarith only [ht150, hs₀, hsq, mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ t x by linarith))
      (show 0 ≤ t x by linarith)]
  have hlog10 : Real.log 10 ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    norm_num at h
    exact h
  change Real.log (t x) ≤ Real.sqrt (t x) / 100 at htlog
  have hbound := hsum (primesUpTo (z x)) (fun _ hp => mem_primesUpTo.mp hp)
  calc
    _ = 2 * (∑ p ∈ primesUpTo (z x), 1 / (p : ℝ)) := by rw [mul_sum]; simp only [mul_one_div]
    _ ≤ 2 * (2 * Real.log (Real.log (z x : ℝ))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ _ := by linarith only [hloglogz, hlog10, hsqrt, htlog, ht150]

end Goldbach.IsolatedLoggap

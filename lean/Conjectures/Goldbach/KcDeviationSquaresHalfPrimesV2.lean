import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.KcDeviationSquaresHalfPrimesV2.Shift

namespace KCSqHalf

open Real Finset Filter Topology MeasureTheory
open scoped BigOperators Classical Interval

private lemma goldbach_pair_of_dev_le {n : ℤ} (hn : 4 ≤ n) (heven : Even n)
    (hdev : |KCDevAdd.RPrime n.toNat - (n : ℝ) * KCDevAdd.SSing n.toNat| ≤ (n : ℝ)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n := by
  have hn2 : 2 ≤ n.toNat := by omega
  have hevenN : Even n.toNat := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k.toNat, by omega⟩
  have hS_gt1 : (1 : ℝ) < KCDevAdd.SSing n.toNat := KCDevAdd.SSing_gt_one n.toNat hn2 hevenN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show (0 : ℤ) < n by omega)
  have hlb : -(n : ℝ) ≤ KCDevAdd.RPrime n.toNat - (n : ℝ) * KCDevAdd.SSing n.toNat :=
    (abs_le.mp hdev).1
  have hR_pos : 0 < KCDevAdd.RPrime n.toNat := by nlinarith only [hS_gt1, hn_pos, hlb]
  have hne : ∑ p ∈ Finset.range (n.toNat + 1), KCDevAdd.wPrime p * KCDevAdd.wPrime (n.toNat - p) ≠ 0 :=
    hR_pos.ne'
  obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hw1 : KCDevAdd.wPrime p ≠ 0 := left_ne_zero_of_mul hp_ne
  have hw2 : KCDevAdd.wPrime (n.toNat - p) ≠ 0 := right_ne_zero_of_mul hp_ne
  have hp_prime : Nat.Prime p := by
    by_contra hnp
    exact hw1 (by simp [KCDevAdd.wPrime, hnp])
  have hq_prime : Nat.Prime (n.toNat - p) := by
    by_contra hnq
    exact hw2 (by simp [KCDevAdd.wPrime, hnq])
  have hp_le : p ≤ n.toNat := by
    have := Finset.mem_range.mp hp_mem
    omega
  refine ⟨p, n.toNat - p, hp_prime, hq_prime, ?_⟩
  omega

private lemma interval_primes_sqrt2_lower :
    ∃ Y0 : ℝ, 18 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      (1 / 20 : ℝ) * Y / Real.log Y ≤
        (((Finset.Icc (Nat.ceil Y) (Nat.floor (Real.sqrt 2 * Y))).filter Nat.Prime).card : ℝ) := by
  let c : ℝ := Real.sqrt 2
  have hc_ge : (14 / 10 : ℝ) ≤ c := by
    dsimp [c]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hc1 : 1 < c := by linarith only [hc_ge]
  have hc2 : c ≤ 2 := by
    dsimp [c]
    rw [Real.sqrt_le_iff]
    norm_num
  have hPi := Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re
  dsimp only at hPi
  have hlim : Tendsto (fun Y : ℝ => (Real.log (2 * Y)) ^ 2 / Real.sqrt Y) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.pow 2 |>.congr'
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx.le]
          norm_num)
    have h2 : Tendsto (fun Y : ℝ => (Real.log (2 * Y)) ^ 2 / (2 * Y) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h3 : Tendsto (fun Y : ℝ => Real.sqrt 2 * ((Real.log (2 * Y)) ^ 2 / (2 * Y) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using h2.const_mul (Real.sqrt 2)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [← Real.sqrt_eq_rpow (2 * Y), Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hY).ne']
  have hev_small : ∀ᶠ Y : ℝ in atTop,
      Real.sqrt 2 * (Real.log (2 * Y)) ^ 2 / Real.sqrt Y ≤ (c - 1) / 4 := by
    have hpos : 0 < (c - 1) / (4 * Real.sqrt 2) := by
      have : 0 < c - 1 := by linarith only [hc1]
      positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with Y hY
    have hmul := mul_lt_mul_of_pos_left hY (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have heq : Real.sqrt 2 * ((c - 1) / (4 * Real.sqrt 2)) = (c - 1) / 4 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [heq, ← mul_div_assoc] at hmul
    exact hmul.le
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hev_small
  let Y0 : ℝ := max (max Y1 3000) (4 / (c - 1) + 4)
  refine ⟨Y0, le_trans (by norm_num) ((le_max_right Y1 3000).trans (le_max_left _ _)), ?_⟩
  intro Y hY
  have hY3000 : 3000 ≤ Y := ((le_max_right Y1 3000).trans (le_max_left _ _)).trans hY
  have hY1' : Y1 ≤ Y := ((le_max_left Y1 3000).trans (le_max_left _ _)).trans hY
  have hYc : 4 / (c - 1) + 4 ≤ Y := (le_max_right _ _).trans hY
  let R0 : ℕ := Nat.ceil Y
  let R1 : ℕ := Nat.floor (c * Y)
  have hR0_lo : Y ≤ (R0 : ℝ) := Nat.le_ceil Y
  have hR0_hi : (R0 : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith only [hY3000])
  have hR1_hi : (R1 : ℝ) ≤ c * Y := Nat.floor_le (by nlinarith only [hc1, hY3000])
  have hR1_lo : c * Y - 1 < (R1 : ℝ) := Nat.sub_one_lt_floor (c * Y)
  have hR0_ge : 3000 ≤ R0 := by
    have : (3000 : ℝ) ≤ (R0 : ℝ) := by linarith only [hY3000, hR0_lo]
    exact_mod_cast this
  have hR1_gt_R0 : (R0 : ℝ) + (c - 1) / 2 * Y ≤ (R1 : ℝ) := by
    have h1 : 4 ≤ (c - 1) * Y := by
      have : 4 / (c - 1) ≤ Y := by linarith only [hYc]
      rw [mul_comm]
      exact (div_le_iff₀ (by linarith only [hc1])).mp this
    nlinarith only [hR0_hi, hR1_lo, h1]
  have hR0_le_R1 : R0 ≤ R1 := by
    have : (R0 : ℝ) ≤ (R1 : ℝ) := by nlinarith only [hR1_gt_R0, hc1, hY3000]
    exact_mod_cast this
  have hR0m1_ge2657 : (2657 : ℝ) ≤ ((R0 - 1 : ℕ) : ℝ) := by
    have : 2657 ≤ R0 - 1 := by omega
    exact_mod_cast this
  have hR1_ge2657 : (2657 : ℝ) ≤ (R1 : ℝ) := by
    have : (R0 - 1 : ℕ) ≤ R1 := by omega
    have h1 : ((R0 - 1 : ℕ) : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast this
    linarith only [hR0m1_ge2657, h1]
  have hhi := hPi (R1 : ℝ) hR1_ge2657
  have hlo := hPi ((R0 - 1 : ℕ) : ℝ) hR0m1_ge2657
  rw [Nat.floor_natCast] at hhi hlo
  have hpred : R0 - 1 + 1 = R0 := by omega
  rw [hpred] at hlo
  have hcard_eq :
      (((Finset.Icc R0 R1).filter Nat.Prime).card : ℝ) =
        (((Finset.range (R1 + 1)).filter Nat.Prime).card : ℝ) -
          (((Finset.range R0).filter Nat.Prime).card : ℝ) := by
    have hsub : (Finset.range R0).filter Nat.Prime ⊆ (Finset.range (R1 + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpr, hpP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpr; omega), hpP⟩
    have hsdiff :
        (Finset.Icc R0 R1).filter Nat.Prime =
          ((Finset.range (R1 + 1)).filter Nat.Prime) \ ((Finset.range R0).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hP⟩; exact ⟨⟨by omega, hP⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, hP⟩, h2⟩
        refine ⟨⟨?_, by omega⟩, hP⟩
        by_contra hlt; exact h2 ⟨by omega, hP⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hIntCont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc (2 : ℝ) (R1 : ℝ)) := by
    intro t ht
    have ht1 : 1 < t := by linarith only [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith only [ht1])) (Real.log_pos ht1).ne').continuousWithinAt
  have hInt1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (2 : ℝ) ((R0 - 1 : ℕ) : ℝ) :=
    (hIntCont.mono (Set.Icc_subset_Icc_right (by
      have : (R0 - 1 : ℕ) ≤ R1 := by omega
      exact_mod_cast this))).intervalIntegrable_of_Icc (by linarith only [hR0m1_ge2657])
  have hInt2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume ((R0 - 1 : ℕ) : ℝ) (R1 : ℝ) :=
    (hIntCont.mono (Set.Icc_subset_Icc_left (by linarith only [hR0m1_ge2657]))).intervalIntegrable_of_Icc (by
      have : (R0 - 1 : ℕ) ≤ R1 := by omega
      exact_mod_cast this)
  have hInt_diff : (∫ t in (2 : ℝ)..(R1 : ℝ), 1 / Real.log t) -
      (∫ t in (2 : ℝ)..((R0 - 1 : ℕ) : ℝ), 1 / Real.log t) =
      ∫ t in ((R0 - 1 : ℕ) : ℝ)..(R1 : ℝ), 1 / Real.log t := by
    linarith only [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith only [hY3000])
  have hR1_le2Y : (R1 : ℝ) ≤ 2 * Y := by nlinarith only [hR1_hi, hc2, hY3000]
  have hInt_lb : ((c - 1) / 2) * Y / Real.log (2 * Y) ≤
      ∫ t in ((R0 - 1 : ℕ) : ℝ)..(R1 : ℝ), 1 / Real.log t := by
    have hmono := intervalIntegral.integral_mono_on (a := ((R0 - 1 : ℕ) : ℝ)) (b := (R1 : ℝ))
      (f := fun _ => 1 / Real.log (2 * Y)) (g := fun t => 1 / Real.log t)
      (by exact_mod_cast (show R0 - 1 ≤ R1 by omega))
      intervalIntegrable_const hInt2 (fun t ht => by
        have ht_pos : 0 < t := by linarith only [ht.1, hR0m1_ge2657]
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht.1, hR0m1_ge2657])
        have hlog_le : Real.log t ≤ Real.log (2 * Y) := Real.log_le_log ht_pos (ht.2.trans hR1_le2Y)
        exact one_div_le_one_div_of_le hlogt_pos hlog_le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hwidth : ((c - 1) / 2) * Y ≤ (R1 : ℝ) - ((R0 - 1 : ℕ) : ℝ) := by
      have hcast : ((R0 - 1 : ℕ) : ℝ) = (R0 : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R0), Nat.cast_one]
      rw [hcast]; linarith only [hR1_gt_R0]
    have hmul := mul_le_mul_of_nonneg_right hwidth (show 0 ≤ 1 / Real.log (2 * Y) by positivity)
    have heq : ((c - 1) / 2) * Y * (1 / Real.log (2 * Y)) = ((c - 1) / 2) * Y / Real.log (2 * Y) := by ring
    linarith only [hmono, hmul, heq]
  have herr_hi : Real.sqrt (R1 : ℝ) * Real.log (R1 : ℝ) / (8 * Real.pi) ≤
      Real.sqrt (2 * Y) * Real.log (2 * Y) / 2 := by
    have h1 : Real.sqrt (R1 : ℝ) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hR1_le2Y
    have h2 : Real.log (R1 : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log (by linarith only [hR1_ge2657]) hR1_le2Y
    have h3 : Real.sqrt (R1 : ℝ) * Real.log (R1 : ℝ) ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) :=
      mul_le_mul h1 h2 (Real.log_nonneg (by linarith only [hR1_ge2657])) (Real.sqrt_nonneg _)
    have hpi : (2 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    calc
      Real.sqrt (R1 : ℝ) * Real.log (R1 : ℝ) / (8 * Real.pi)
          ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right h3 (by positivity)
      _ ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) / 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hlog2Y_pos.le) (by norm_num) hpi
  have herr_lo : Real.sqrt ((R0 - 1 : ℕ) : ℝ) * Real.log ((R0 - 1 : ℕ) : ℝ) / (8 * Real.pi) ≤
      Real.sqrt (2 * Y) * Real.log (2 * Y) / 2 := by
    have hle : ((R0 - 1 : ℕ) : ℝ) ≤ 2 * Y := by
      have : (R0 - 1 : ℕ) ≤ R1 := by omega
      have h1 : ((R0 - 1 : ℕ) : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast this
      linarith only [h1, hR1_le2Y]
    have h1 : Real.sqrt ((R0 - 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hle
    have h2 : Real.log ((R0 - 1 : ℕ) : ℝ) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by linarith only [hR0m1_ge2657]) hle
    have h3 : Real.sqrt ((R0 - 1 : ℕ) : ℝ) * Real.log ((R0 - 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) :=
      mul_le_mul h1 h2 (Real.log_nonneg (by linarith only [hR0m1_ge2657])) (Real.sqrt_nonneg _)
    have hpi : (2 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    calc
      Real.sqrt ((R0 - 1 : ℕ) : ℝ) * Real.log ((R0 - 1 : ℕ) : ℝ) / (8 * Real.pi)
          ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right h3 (by positivity)
      _ ≤ Real.sqrt (2 * Y) * Real.log (2 * Y) / 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hlog2Y_pos.le) (by norm_num) hpi
  have herr_small : Real.sqrt (2 * Y) * Real.log (2 * Y) ≤ ((c - 1) / 4) * Y / Real.log (2 * Y) := by
    have hsm := hY1 Y hY1'
    have hsqY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith only [hY3000])
    rw [le_div_iff₀ hlog2Y_pos]
    have h1 := mul_le_mul_of_nonneg_right hsm (show 0 ≤ Y by linarith only [hY3000])
    have h2 : Real.sqrt 2 * (Real.log (2 * Y)) ^ 2 / Real.sqrt Y * Y =
        Real.sqrt (2 * Y) * Real.log (2 * Y) * Real.log (2 * Y) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith only [hY3000])
      field_simp [hsqY_pos.ne']
      nlinarith only [hsq]
    linarith only [h1, h2]
  have hlo_ub := (abs_le.mp hlo).2
  have hhi_lb := (abs_le.mp hhi).1
  have hhalf : ((c - 1) / 2) * Y / Real.log (2 * Y) - ((c - 1) / 4) * Y / Real.log (2 * Y) =
      ((c - 1) / 4) * Y / Real.log (2 * Y) := by ring
  have hmain : ((c - 1) / 4) * Y / Real.log (2 * Y) ≤
      (((Finset.Icc R0 R1).filter Nat.Prime).card : ℝ) := by
    rw [hcard_eq]
    linarith only [hInt_diff, hInt_lb, herr_hi, herr_lo, herr_small, hlo_ub, hhi_lb, hhalf]
  have hlog_le : Real.log (2 * Y) ≤ 2 * Real.log Y := by
    have h1 : 2 * Y ≤ Y ^ 2 := by nlinarith only [hY3000]
    have h2 : Real.log (2 * Y) ≤ Real.log (Y ^ 2) := Real.log_le_log (by linarith only [hY3000]) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith only [hY3000])
  have hc_q : (1 / 10 : ℝ) ≤ (c - 1) / 4 := by linarith only [hc_ge]
  have hstep1 : (1 / 20 : ℝ) * Y / Real.log Y = (1 / 10 : ℝ) * Y / (2 * Real.log Y) := by ring
  have hstep2 : (1 / 10 : ℝ) * Y / (2 * Real.log Y) ≤ ((c - 1) / 4) * Y / Real.log (2 * Y) := by
    calc
      (1 / 10 : ℝ) * Y / (2 * Real.log Y)
          ≤ ((c - 1) / 4) * Y / (2 * Real.log Y) := by
            gcongr
      _ ≤ ((c - 1) / 4) * Y / Real.log (2 * Y) := by
            apply div_le_div_of_nonneg_left _ hlog2Y_pos hlog_le
            have : 0 ≤ (c - 1) / 4 := by linarith only [hc1]
            nlinarith only [this, hY3000]
  exact (hstep1.le.trans hstep2).trans hmain

theorem main_theorem : (by
  classical
  exact
    ∃ C8 : ℝ, 1 ≤ C8 ∧ ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → Even M → let ell := Real.log (3 * (M : ℝ)); let Y := C8 * ell ^ 5 * (1 + Real.log ell) ^ 2; let pr := (Finset.Icc (Nat.ceil Y) (Nat.floor (Real.sqrt 2 * Y))).filter (fun r : ℕ => Nat.Prime r); 2 * (pr.filter (fun r : ℕ => (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ 2))).card ≥ pr.card) := by
  classical
  dsimp only
  obtain ⟨C7, hC7, hShiftRaw⟩ := KCSqShift.main_theorem
  obtain ⟨Y0, hY0_18, hPrimes⟩ := interval_primes_sqrt2_lower
  have hShift0 : ∀ M : ℕ, 2 ≤ M → Even M → ∀ Y : ℝ, 18 ≤ Y → Y ≤ Real.sqrt ((M : ℝ) / 8) →
      let ell := Real.log (3 * (M : ℝ))
      let prs := (Finset.Icc 1 (Nat.floor (Real.sqrt 2 * Y))).filter
        (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt 2 * Y ∧ Nat.Prime r)
      ((prs.filter (fun r : ℕ =>
        (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |KCDevAdd.RPrime n1.toNat - (n1 : ℝ) * KCDevAdd.SSing n1.toNat| > (n1 : ℝ) * ell ^ (-(0 : ℝ))) ∨
        (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n2.toNat - (n2 : ℝ) * KCDevAdd.SSing n2.toNat| > (n2 : ℝ) * ell ^ (-(0 : ℝ))) ∨
        (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n3.toNat - (n3 : ℝ) * KCDevAdd.SSing n3.toNat| > (n3 : ℝ) * ell ^ (-(0 : ℝ))))).card : ℝ) ≤
        C7 * ell ^ (0 + 5 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
    intro M hM2 hMeven Y hY18 hY_le
    exact hShiftRaw 0 le_rfl M hM2 hMeven Y hY18 hY_le
  clear hShiftRaw
  let C8 : ℝ := (120 * C7) ^ 4
  have h120C7_ge1 : (1 : ℝ) ≤ 120 * C7 := by linarith only [hC7]
  have hC8_ge1 : 1 ≤ C8 := by dsimp [C8]; exact one_le_pow₀ h120C7_ge1
  have hC8_q : C8 ^ (1 / 4 : ℝ) = 120 * C7 := by
    dsimp [C8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hC7])]
    norm_num
  let ellf (M : ℕ) : ℝ := Real.log (3 * (M : ℝ))
  let Yf (M : ℕ) : ℝ := C8 * (ellf M) ^ 5 * (1 + Real.log (ellf M)) ^ 2
  have hell_top : Tendsto ellf atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  have hev_ell : ∀ᶠ M : ℕ in atTop, max (max C8 16) (max 18 Y0) ≤ ellf M :=
    hell_top.eventually (eventually_ge_atTop _)
  have hev_M_big : ∀ᶠ M : ℕ in atTop, 8 * (Yf M) ^ 2 ≤ (M : ℝ) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 14 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 14 by norm_num)).tendsto_div_nhds_zero
    have h14 : Tendsto (fun x : ℝ => (Real.log x) ^ 14 / x) atTop (𝓝 0) := by
      have hp := h0.pow 14
      rw [zero_pow (by norm_num : 14 ≠ 0)] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 14 : ℝ)) 14, ← Real.rpow_mul hx.le]
      norm_num
    have hcomp : Tendsto (fun M : ℕ => (ellf M) ^ 14 / (3 * (M : ℝ))) atTop (𝓝 0) :=
      h14.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have hpos : 0 < 1 / (24 * C8 ^ 2) := by positivity
    filter_upwards [hcomp.eventually (gt_mem_nhds hpos), hev_ell, eventually_ge_atTop 4] with M hM hellM hM4
    have hM4R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
    have hell16 : (16 : ℝ) ≤ ellf M :=
      le_trans (le_max_right C8 16) (le_trans (le_max_left _ _) hellM)
    have hlog_le_ell : 1 + Real.log (ellf M) ≤ ellf M := by
      have h := Real.log_le_sub_one_of_pos (by linarith only [hell16] : 0 < ellf M)
      linarith only [h]
    have h1log_nn : 0 ≤ 1 + Real.log (ellf M) := by
      have : 0 ≤ Real.log (ellf M) := Real.log_nonneg (by linarith only [hell16])
      linarith only [this]
    have hYf_le : Yf M ≤ C8 * (ellf M) ^ 7 := by
      dsimp [Yf]
      have hsq : (1 + Real.log (ellf M)) ^ 2 ≤ (ellf M) ^ 2 :=
        pow_le_pow_left₀ h1log_nn hlog_le_ell 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C8 * (ellf M) ^ 5)
      calc
        C8 * (ellf M) ^ 5 * (1 + Real.log (ellf M)) ^ 2
            ≤ C8 * (ellf M) ^ 5 * (ellf M) ^ 2 := hmul
        _ = C8 * (ellf M) ^ 7 := by ring
    have hYf_nn : 0 ≤ Yf M := by dsimp [Yf]; positivity
    have hYf_sq : (Yf M) ^ 2 ≤ C8 ^ 2 * (ellf M) ^ 14 := by
      have h1 := pow_le_pow_left₀ hYf_nn hYf_le 2
      refine h1.trans_eq ?_; ring
    have hmulM := (div_lt_iff₀ (by positivity : 0 < 3 * (M : ℝ))).mp hM
    have hC8_pos : 0 < C8 ^ 2 := by positivity
    have h2 : 8 * C8 ^ 2 * (ellf M) ^ 14 ≤ (M : ℝ) := by
      have h3 : (ellf M) ^ 14 ≤ (3 * (M : ℝ)) / (24 * C8 ^ 2) := by
        have : 1 / (24 * C8 ^ 2) * (3 * (M : ℝ)) = (3 * (M : ℝ)) / (24 * C8 ^ 2) := by ring
        linarith only [hmulM, this]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 * C8 ^ 2)
      have h5 : 8 * C8 ^ 2 * ((3 * (M : ℝ)) / (24 * C8 ^ 2)) = (M : ℝ) := by
        field_simp [hC8_pos.ne']; ring
      linarith only [h4, h5]
    nlinarith only [hYf_sq, h2]
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hev_ell.and (hev_M_big.and (eventually_ge_atTop 16)))
  refine ⟨C8, hC8_ge1, M0, ?_⟩
  intro M hM hMeven
  obtain ⟨hell_big, h8Ysq, hM16⟩ := hM0 M hM
  let ell : ℝ := Real.log (3 * (M : ℝ))
  let Y : ℝ := C8 * ell ^ 5 * (1 + Real.log ell) ^ 2
  let pr : Finset ℕ := (Finset.Icc (Nat.ceil Y) (Nat.floor (Real.sqrt 2 * Y))).filter (fun r : ℕ => Nat.Prime r)
  have hC8_le_ell : C8 ≤ ell := le_trans (le_max_left C8 16) (le_trans (le_max_left _ _) hell_big)
  have hell16 : (16 : ℝ) ≤ ell := le_trans (le_max_right C8 16) (le_trans (le_max_left _ _) hell_big)
  have hY0_le_ell : max 18 Y0 ≤ ell := le_trans (le_max_right _ _) hell_big
  have hlog_ell_pos : 0 < Real.log ell := Real.log_pos (by linarith only [hell16])
  have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log ell := by linarith only [hlog_ell_pos]
  have hell_le_Y : ell ≤ Y := by
    dsimp [Y]
    have hpow : ell ≤ ell ^ 5 := by
      have : ell ^ 1 ≤ ell ^ 5 := pow_le_pow_right₀ (by linarith only [hell16]) (by norm_num)
      simpa using this
    have hsq : (1 : ℝ) ≤ (1 + Real.log ell) ^ 2 := one_le_pow₀ h1log_ge1
    have h1 : ell ≤ C8 * ell ^ 5 := by nlinarith only [hC8_ge1, hpow, hell16]
    nlinarith only [h1, hsq, hell16]
  have hY18 : 18 ≤ Y := le_trans (le_max_left 18 Y0) (hY0_le_ell.trans hell_le_Y)
  have hY_ge_Y0 : Y0 ≤ Y := le_trans (le_max_right 18 Y0) (hY0_le_ell.trans hell_le_Y)
  have hYpos : 0 < Y := by linarith only [hY18]
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith only [hY18])
  have hY_le_sqrt : Y ≤ Real.sqrt ((M : ℝ) / 8) := by
    rw [Real.le_sqrt hYpos.le (by positivity)]
    change 8 * Y ^ 2 ≤ (M : ℝ) at h8Ysq
    linarith only [h8Ysq]
  have hpr_eq_prs :
      pr = (Finset.Icc 1 (Nat.floor (Real.sqrt 2 * Y))).filter
        (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt 2 * Y ∧ Nat.Prime r) := by
    ext r
    simp only [pr, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hP⟩
      have hrY : Y ≤ (r : ℝ) := Nat.ceil_le.mp hlo
      have hr1 : 1 ≤ r := by
        have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hY18, hrY]
        exact_mod_cast this
      have hrhi : (r : ℝ) ≤ Real.sqrt 2 * Y := (Nat.le_floor_iff (by positivity)).mp hhi
      exact ⟨⟨hr1, hhi⟩, hrY, hrhi, hP⟩
    · rintro ⟨⟨_, hhi⟩, hrY, _, hP⟩
      exact ⟨⟨Nat.ceil_le.mpr hrY, hhi⟩, hP⟩
  let bad : Finset ℕ :=
    pr.filter (fun r : ℕ =>
      (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |KCDevAdd.RPrime n1.toNat - (n1 : ℝ) * KCDevAdd.SSing n1.toNat| > (n1 : ℝ)) ∨
      (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n2.toNat - (n2 : ℝ) * KCDevAdd.SSing n2.toNat| > (n2 : ℝ)) ∨
      (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n3.toNat - (n3 : ℝ) * KCDevAdd.SSing n3.toNat| > (n3 : ℝ)))
  have hbad_le : (bad.card : ℝ) ≤ C7 * ell ^ (5 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y) := by
    have h0 := hShift0 M (by omega) hMeven Y hY18 hY_le_sqrt
    dsimp only at h0
    rw [← hpr_eq_prs] at h0
    have hadd0 : (0 : ℝ) + 5 / 4 = 5 / 4 := by norm_num
    have hfilt_eq :
        pr.filter (fun r : ℕ =>
          (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |KCDevAdd.RPrime n1.toNat - (n1 : ℝ) * KCDevAdd.SSing n1.toNat| > (n1 : ℝ) * ell ^ (-(0 : ℝ))) ∨
          (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n2.toNat - (n2 : ℝ) * KCDevAdd.SSing n2.toNat| > (n2 : ℝ) * ell ^ (-(0 : ℝ))) ∨
          (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n3.toNat - (n3 : ℝ) * KCDevAdd.SSing n3.toNat| > (n3 : ℝ) * ell ^ (-(0 : ℝ)))) =
        bad := by
      apply Finset.filter_congr
      intro r _
      have hpow0 : ell ^ (-(0 : ℝ)) = 1 := by simp
      simp only [hpow0, mul_one]
    rw [hfilt_eq, hadd0] at h0
    exact h0
  have hpr_lb : (1 / 20 : ℝ) * Y / Real.log Y ≤ (pr.card : ℝ) := hPrimes Y hY_ge_Y0
  have hlogY_le : Real.log Y ≤ 9 * (1 + Real.log ell) := by
    have hC8_pos : 0 < C8 := by linarith only [hC8_ge1]
    have hell_pos : 0 < ell := by linarith only [hell16]
    have h1log_pos : 0 < 1 + Real.log ell := by linarith only [h1log_ge1]
    have hY_log : Real.log Y = Real.log C8 + 5 * Real.log ell + 2 * Real.log (1 + Real.log ell) := by
      change Real.log (C8 * ell ^ 5 * (1 + Real.log ell) ^ 2) = _
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul hC8_pos.ne' (by positivity),
        Real.log_pow ell 5, Real.log_pow (1 + Real.log ell) 2]
      push_cast; ring
    have h1 : Real.log C8 ≤ Real.log ell := Real.log_le_log hC8_pos hC8_le_ell
    have h2 : Real.log (1 + Real.log ell) ≤ Real.log ell := by
      have := Real.log_le_sub_one_of_pos h1log_pos
      linarith only [this]
    linarith only [hY_log, h1, h2, hlog_ell_pos]
  have hsqrt_logY : Real.sqrt (Real.log Y) ≤ 3 * Real.sqrt (1 + Real.log ell) := by
    have h1 := Real.sqrt_le_sqrt hlogY_le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt (9 : ℝ) = 3 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at h1
    exact h1
  have hY_quarter : Y ^ (1 / 4 : ℝ) = 120 * C7 * ell ^ (5 / 4 : ℝ) * Real.sqrt (1 + Real.log ell) := by
    dsimp [Y]
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow (by linarith only [hC8_ge1]) (by positivity), hC8_q]
    have he1 : (ell ^ 5) ^ (1 / 4 : ℝ) = ell ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hell16])]; norm_num
    have he2 : ((1 + Real.log ell) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (1 + Real.log ell) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [h1log_ge1]), Real.sqrt_eq_rpow]
      norm_num
    rw [he1, he2]
  have htwo_bad_le_pr : 2 * bad.card ≤ pr.card := by
    have hcmp : 40 * C7 * ell ^ (5 / 4 : ℝ) * Real.sqrt (Real.log Y) ≤ Y ^ (1 / 4 : ℝ) := by
      rw [hY_quarter]
      have hfac_nn : 0 ≤ 40 * C7 * ell ^ (5 / 4 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt_logY hfac_nn
      linarith only [hmul]
    have hfac2_nn : 0 ≤ Y ^ (3 / 4 : ℝ) / (20 * Real.log Y) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_right hcmp hfac2_nn
    have hlhs : 40 * C7 * ell ^ (5 / 4 : ℝ) * Real.sqrt (Real.log Y) * (Y ^ (3 / 4 : ℝ) / (20 * Real.log Y)) =
        2 * (C7 * ell ^ (5 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) / Real.sqrt (Real.log Y)) := by
      have hsqL : Real.sqrt (Real.log Y) * Real.sqrt (Real.log Y) = Real.log Y :=
        Real.mul_self_sqrt hlogY_pos.le
      have hsqL_ne : Real.sqrt (Real.log Y) ≠ 0 := (Real.sqrt_pos.mpr hlogY_pos).ne'
      field_simp [hsqL_ne, hlogY_pos.ne']
      nlinarith only [hsqL]
    have hrhs : Y ^ (1 / 4 : ℝ) * (Y ^ (3 / 4 : ℝ) / (20 * Real.log Y)) = (1 / 20 : ℝ) * Y / Real.log Y := by
      have hYadd : Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) = Y := by
        rw [← Real.rpow_add hYpos]; norm_num
      calc
        Y ^ (1 / 4 : ℝ) * (Y ^ (3 / 4 : ℝ) / (20 * Real.log Y))
            = (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) / (20 * Real.log Y) := by ring
        _ = Y / (20 * Real.log Y) := by rw [hYadd]
        _ = (1 / 20 : ℝ) * Y / Real.log Y := by ring
    rw [hlhs, hrhs] at hmul2
    have hR : ((2 * bad.card : ℕ) : ℝ) ≤ (pr.card : ℝ) := by
      push_cast
      linarith only [hbad_le, hmul2, hpr_lb]
    exact_mod_cast hR
  let good : Finset ℕ :=
    pr.filter (fun r : ℕ =>
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ 2) ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ 2) ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ 2))
  have hsdiff_sub : pr \ bad ⊆ good := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hr_pr, hr_nbad⟩
    have hr_not_pred :
        ¬ ((let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ 2; |KCDevAdd.RPrime n1.toNat - (n1 : ℝ) * KCDevAdd.SSing n1.toNat| > (n1 : ℝ)) ∨
           (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n2.toNat - (n2 : ℝ) * KCDevAdd.SSing n2.toNat| > (n2 : ℝ)) ∨
           (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ 2; |KCDevAdd.RPrime n3.toNat - (n3 : ℝ) * KCDevAdd.SSing n3.toNat| > (n3 : ℝ))) := by
      intro hbad_p
      exact hr_nbad (Finset.mem_filter.mpr ⟨hr_pr, hbad_p⟩)
    push Not at hr_not_pred
    obtain ⟨hd1, hd2, hd3⟩ := hr_not_pred
    dsimp only at hd1 hd2 hd3
    have hd1' : |KCDevAdd.RPrime ((M : ℤ) * (r : ℤ) ^ 2).toNat -
        (((M : ℤ) * (r : ℤ) ^ 2 : ℤ) : ℝ) * KCDevAdd.SSing ((M : ℤ) * (r : ℤ) ^ 2).toNat| ≤
        (((M : ℤ) * (r : ℤ) ^ 2 : ℤ) : ℝ) := le_of_not_gt hd1
    have hd2' : |KCDevAdd.RPrime ((M : ℤ) - 2 * (r : ℤ) ^ 2).toNat -
        (((M : ℤ) - 2 * (r : ℤ) ^ 2 : ℤ) : ℝ) * KCDevAdd.SSing ((M : ℤ) - 2 * (r : ℤ) ^ 2).toNat| ≤
        (((M : ℤ) - 2 * (r : ℤ) ^ 2 : ℤ) : ℝ) := le_of_not_gt hd2
    have hd3' : |KCDevAdd.RPrime ((M : ℤ) + 2 * (r : ℤ) ^ 2).toNat -
        (((M : ℤ) + 2 * (r : ℤ) ^ 2 : ℤ) : ℝ) * KCDevAdd.SSing ((M : ℤ) + 2 * (r : ℤ) ^ 2).toNat| ≤
        (((M : ℤ) + 2 * (r : ℤ) ^ 2 : ℤ) : ℝ) := le_of_not_gt hd3
    rcases Finset.mem_filter.mp hr_pr with ⟨hrI, hrP⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hlo, hhi⟩
    have hrY_lo : Y ≤ (r : ℝ) := Nat.ceil_le.mp hlo
    have hrY_hi : (r : ℝ) ≤ Real.sqrt 2 * Y := (Nat.le_floor_iff (by positivity)).mp hhi
    have hr_sq_hi : (r : ℝ) ^ 2 ≤ 2 * Y ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) hrY_hi 2
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    have hr_ge1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hY18, hrY_lo]
      exact_mod_cast this
    have h4_le_n1 : (4 : ℤ) ≤ (M : ℤ) * (r : ℤ) ^ 2 := by
      have : 4 ≤ M * r ^ 2 := by nlinarith only [hM16, hr_ge1]
      exact_mod_cast this
    have h4_le_n2 : (4 : ℤ) ≤ (M : ℤ) - 2 * (r : ℤ) ^ 2 := by
      have hR : (4 : ℝ) ≤ (M : ℝ) - 2 * (r : ℝ) ^ 2 := by
        change 8 * Y ^ 2 ≤ (M : ℝ) at h8Ysq
        have hM16R : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
        linarith only [hr_sq_hi, h8Ysq, hM16R]
      exact_mod_cast hR
    have h4_le_n3 : (4 : ℤ) ≤ (M : ℤ) + 2 * (r : ℤ) ^ 2 := by
      have : 4 ≤ M + 2 * r ^ 2 := by omega
      exact_mod_cast this
    rcases hMeven with ⟨t, ht⟩
    have hMt : (M : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
    have hev1 : Even ((M : ℤ) * (r : ℤ) ^ 2) := ⟨(t : ℤ) * (r : ℤ) ^ 2, by rw [hMt]; ring⟩
    have hev2 : Even ((M : ℤ) - 2 * (r : ℤ) ^ 2) := ⟨(t : ℤ) - (r : ℤ) ^ 2, by rw [hMt]; ring⟩
    have hev3 : Even ((M : ℤ) + 2 * (r : ℤ) ^ 2) := ⟨(t : ℤ) + (r : ℤ) ^ 2, by rw [hMt]; ring⟩
    obtain ⟨p1, q1, hp1, hq1, hsum1⟩ := goldbach_pair_of_dev_le h4_le_n1 hev1 hd1'
    obtain ⟨p2, q2, hp2, hq2, hsum2⟩ := goldbach_pair_of_dev_le h4_le_n2 hev2 hd2'
    obtain ⟨p3, q3, hp3, hq3, hsum3⟩ := goldbach_pair_of_dev_le h4_le_n3 hev3 hd3'
    have hsum1N : p1 + q1 = M * r ^ 2 := by exact_mod_cast hsum1
    exact Finset.mem_filter.mpr ⟨hr_pr, ⟨p1, q1, hp1, hq1, hsum1N⟩, ⟨p2, q2, hp2, hq2, hsum2⟩, ⟨p3, q3, hp3, hq3, hsum3⟩⟩
  have hbad_sub : bad ⊆ pr := Finset.filter_subset _ _
  have hcard_sdiff : pr.card - bad.card ≤ good.card := by
    have h1 := Finset.card_le_card hsdiff_sub
    rwa [Finset.card_sdiff_of_subset hbad_sub] at h1
  change 2 * good.card ≥ pr.card
  omega

end KCSqHalf

theorem Conjectures.Goldbach.KcDeviationSquaresHalfPrimesV2 : (by
  classical
  exact
    ∃ C8 : ℝ, 1 ≤ C8 ∧ ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → Even M → let ell := Real.log (3 * (M : ℝ)); let Y := C8 * ell ^ 5 * (1 + Real.log ell) ^ 2; let pr := (Finset.Icc (Nat.ceil Y) (Nat.floor (Real.sqrt 2 * Y))).filter (fun r : ℕ => Nat.Prime r); 2 * (pr.filter (fun r : ℕ => (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = M * r ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) - 2 * (r : ℤ) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = (M : ℤ) + 2 * (r : ℤ) ^ 2))).card ≥ pr.card) := by
  exact KCSqHalf.main_theorem

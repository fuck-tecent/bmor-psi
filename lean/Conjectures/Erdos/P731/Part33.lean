import Mathlib
import Conjectures.Erdos.P731.Part08
import Conjectures.Erdos.P731.Part31
import Conjectures.Erdos.P731.Part32

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteMeanX ===
section
/-!
# Concrete moving-strip mean assembly

This file consumes exactly the two named moving mean-budget frontiers and
instantiates the existing complete-period mean sandwich at `η=1/100`.
-/

namespace Erdos731

open Filter Topology
open scoped BigOperators

noncomputable def lowerStripM (X z : ℝ) : ℝ :=
  ∑ p ∈ lowerStripPrimes X z,
    periodMean (p ^ lowerStripD X z) (wp (1 / 100) p (lowerStripD X z))

noncomputable def upperStripM (X z : ℝ) : ℝ :=
  ∑ p ∈ upperStripPrimes X z,
    periodMean (p ^ upperStripD X z) (wp (1 / 100) p (upperStripD X z))

/-- The lower budget frontier implies the concrete complete-period sandwich. -/
theorem lowerStripM_sandwich (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      ((lowerStripPrimes X z).card : ℝ) *
          ((1 / 2) * StripMinorant.Ad (1 / 100) (lowerStripD X z)) ≤
        lowerStripM X z ∧
      lowerStripM X z ≤ ((lowerStripPrimes X z).card : ℝ) *
          (Real.exp 1 * StripMinorant.Ad (1 / 100) (lowerStripD X z)) := by
  filter_upwards [lowerStrip_mean_budgets z] with X hX
  unfold lowerStripM
  exact sum_periodMean_wp_uniform_sandwich (1 / 100) (by norm_num)
    (by norm_num) (lowerStripPrimes X z) (lowerStripD X z)
    (fun p hp => (lowerStripPrimes_ledger hp).1.pos)
    (fun p hp => (hX p hp).1) (fun p hp => (hX p hp).2)

/-- The upper budget frontier implies the concrete complete-period sandwich. -/
theorem upperStripM_sandwich (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      ((upperStripPrimes X z).card : ℝ) *
          ((1 / 2) * StripMinorant.Ad (1 / 100) (upperStripD X z)) ≤
        upperStripM X z ∧
      upperStripM X z ≤ ((upperStripPrimes X z).card : ℝ) *
          (Real.exp 1 * StripMinorant.Ad (1 / 100) (upperStripD X z)) := by
  filter_upwards [upperStrip_mean_budgets z] with X hX
  unfold upperStripM
  exact sum_periodMean_wp_uniform_sandwich (1 / 100) (by norm_num)
    (by norm_num) (upperStripPrimes X z) (upperStripD X z)
    (fun p hp => (upperStripPrimes_ledger hp).1.pos)
    (fun p hp => (hX p hp).1) (fun p hp => (hX p hp).2)

/-- The normalized lower-edge prime count is eventually bounded above and below
by fixed positive constants. -/
theorem lowerStrip_normalized_card_bounds (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        ((lowerStripPrimes X z).card : ℝ) * Real.log (lowerStripPp X z) /
          lowerStripPp X z ∧
      ((lowerStripPrimes X z).card : ℝ) * Real.log (lowerStripPp X z) /
          lowerStripPp X z ≤
        (3 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hq : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h := (lowerStrip_primeCounting_tendsto z).eventually
    (Metric.ball_mem_nhds (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))
      (show 0 < (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) by positivity))
  filter_upwards [h] with X hX
  rw [Real.dist_eq] at hX
  constructor <;> linarith [abs_lt.mp hX]

/-- The normalized upper-edge prime count is eventually bounded above and below
by the same fixed positive constants. -/
theorem upperStrip_normalized_card_bounds (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        ((upperStripPrimes X z).card : ℝ) * Real.log (upperStripPp X z) /
          upperStripPp X z ∧
      ((upperStripPrimes X z).card : ℝ) * Real.log (upperStripPp X z) /
          upperStripPp X z ≤
        (3 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hq : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h := (upperStrip_primeCounting_tendsto z).eventually
    (Metric.ball_mem_nhds (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))
      (show 0 < (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) by positivity))
  filter_upwards [h] with X hX
  rw [Real.dist_eq] at hX
  constructor <;> linarith [abs_lt.mp hX]

/-- The concrete lower complete-period mass is eventually positive. -/
theorem lowerStripM_eventually_pos (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, 0 < lowerStripM X z := by
  filter_upwards [lowerStrip_normalized_card_bounds z,
    lowerStripM_sandwich z, (lowerStrip_endpoints_tendsto z).1.eventually_gt_atTop 1]
      with X hcard hM hP
  have hlog : 0 < Real.log (lowerStripPp X z) := Real.log_pos hP
  have hq : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hcardpos : 0 < ((lowerStripPrimes X z).card : ℝ) := by
    by_contra hn
    have : ((lowerStripPrimes X z).card : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    rw [this, zero_mul, zero_div] at hcard
    linarith
  exact lt_of_lt_of_le
    (mul_pos hcardpos (mul_pos (by norm_num) (StripMinorant.Ad_pos (by norm_num) (by norm_num) _)))
    hM.1

/-- The concrete upper complete-period mass is eventually positive. -/
theorem upperStripM_eventually_pos (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, 0 < upperStripM X z := by
  filter_upwards [upperStrip_normalized_card_bounds z,
    upperStripM_sandwich z, (upperStrip_endpoints_tendsto z).1.eventually_gt_atTop 1]
      with X hcard hM hP
  have hlog : 0 < Real.log (upperStripPp X z) := Real.log_pos hP
  have hq : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hcardpos : 0 < ((upperStripPrimes X z).card : ℝ) := by
    by_contra hn
    have : ((upperStripPrimes X z).card : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    rw [this, zero_mul, zero_div] at hcard
    linarith
  exact lt_of_lt_of_le
    (mul_pos hcardpos (mul_pos (by norm_num) (StripMinorant.Ad_pos (by norm_num) (by norm_num) _)))
    hM.1

/-- Raw logarithmic mean estimate at the concrete lower edge. -/
theorem lowerStripM_log_raw (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) -
        (Real.log (lowerStripPp X z) -
          Real.log (Real.log (lowerStripPp X z)) +
          Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))| ≤ C := by
  -- Constants
  have hq_pos : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hq_lower : (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) > 0 := by positivity
  have hq_upper : (3 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) > 0 := by positivity
  -- Get the eventually positive bound for lowerStripM
  have hpos := lowerStripM_eventually_pos z
  -- Get the sandwich bounds
  have hsandwich := lowerStripM_sandwich z
  -- Get the normalized card bounds
  have hcard := lowerStrip_normalized_card_bounds z
  -- Get the endpoint tendsto
  have hends := lowerStrip_endpoints_tendsto z
  -- Get tendsto for lowerStripD
  have hD := lowerStripD_tendsto_atTop z
  -- Eventually, lowerStripPp > 1
  have hPp_gt1 := hends.1.eventually_gt_atTop 1
  -- Eventually, lowerStripD is large enough that Ad > 0 (always true actually)
  have hAd_pos : ∀ n, 0 < StripMinorant.Ad (1 / 100) n := fun _ => StripMinorant.Ad_pos (by norm_num) (by norm_num) _
  -- D is eventually positive
  have hD_pos := hD.eventually_gt_atTop 0
  -- Combine all eventually conditions
  have h_eventually := hpos.and (hsandwich.and (hcard.and (hPp_gt1.and hD_pos)))
  -- The key constant for the bound
  set q := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) with hq_def
  -- From h_eventually, we can extract bounds
  have h_final := h_eventually.and (hD.eventually_gt_atTop 0)
  use |Real.log (1/2) + Real.log ((1/2) * q)| + |1 + Real.log ((3/2) * q)|
  refine ⟨by positivity, ?_⟩
  filter_upwards [h_eventually] with X hX
  -- Extract all the bounds
  obtain ⟨hM_pos, ⟨hM_lb, hM_ub⟩, ⟨hcard_lb, hcard_ub⟩, hPp_gt1, hD_pos'⟩ := hX
  -- log(Pp) is positive since Pp > 1
  have hlogPp_pos : 0 < Real.log (lowerStripPp X z) := Real.log_pos hPp_gt1
  -- Ad is positive
  have hAd_gt0 : 0 < StripMinorant.Ad (1 / 100) (lowerStripD X z) := hAd_pos _
  -- card is positive (since card * log(Pp) / Pp ≥ (1/2)*q > 0 and Pp > 1, log(Pp) > 0)
  have hcard_pos : 0 < (lowerStripPrimes X z).card := by
    by_contra h
    push_neg at h
    have hcard0 : (lowerStripPrimes X z).card = 0 := Nat.eq_zero_of_le_zero h
    simp [hcard0] at hcard_lb
    linarith
  -- Lower bound on lowerStripM implies log lowerStripM ≥ log(card) + log(1/2 * Ad)
  have hlogM_lb : Real.log ((lowerStripPrimes X z).card : ℝ) + Real.log (1 / 2 * StripMinorant.Ad (1 / 100) (lowerStripD X z)) ≤ Real.log (lowerStripM X z) := by
    have := Real.log_le_log (by positivity : 0 < (lowerStripPrimes X z).card * (1 / 2 * StripMinorant.Ad (1 / 100) (lowerStripD X z))) hM_lb
    rw [Real.log_mul (by positivity) (by positivity)] at this
    exact this
  -- Upper bound on lowerStripM implies log lowerStripM ≤ log(card) + log(e * Ad) = log(card) + 1 + log(Ad)
  have hlogM_ub : Real.log (lowerStripM X z) ≤ Real.log ((lowerStripPrimes X z).card : ℝ) + 1 + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) := by
    have := Real.log_le_log hM_pos (by exact hM_ub)
    rw [Real.log_mul (by positivity) (by positivity)] at this
    rw [Real.log_mul (by positivity) (by positivity)] at this
    rw [Real.log_exp] at this
    linarith
  -- From card bounds: card * log(Pp) / Pp ≥ (1/2) * q implies card ≥ (1/2) * q * Pp / log(Pp)
  have hcard_lb' : (1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) ≤ (lowerStripPrimes X z).card := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    rw [div_le_iff₀ hlogPp_pos]
    rw [le_div_iff₀ hPp_pos] at hcard_lb
    linarith
  -- From card bounds: card * log(Pp) / Pp ≤ (3/2) * q implies card ≤ (3/2) * q * Pp / log(Pp)
  have hcard_ub' : (lowerStripPrimes X z).card ≤ (3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    rw [le_div_iff₀ hlogPp_pos]
    rw [div_le_iff₀ hPp_pos] at hcard_ub
    linarith
  -- log(card) ≥ log((1/2)*q) + log(Pp) - log(log(Pp))
  have hlogcard_lb : Real.log ((1 / 2) * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) ≤ Real.log ((lowerStripPrimes X z).card : ℝ) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    have hterm_pos : 0 < (1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by positivity
    have := Real.log_le_log hterm_pos hcard_lb'
    have h1 : Real.log ((1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z)) = 
              Real.log ((1 / 2) * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) hPp_pos.ne']
    linarith
  -- log(card) ≤ log((3/2)*q) + log(Pp) - log(log(Pp))
  have hlogcard_ub : Real.log ((lowerStripPrimes X z).card : ℝ) ≤ Real.log (3 / 2 * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    have hterm_pos : 0 < (3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by positivity
    have := Real.log_le_log (by positivity) hcard_ub'
    have h1 : Real.log ((3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z)) = 
              Real.log (3 / 2 * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) hPp_pos.ne']
    linarith
  -- Combine bounds to get the lower bound on the difference
  have hlower : Real.log (1/2) + Real.log ((1/2) * q) ≤ 
    Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z))) := by
    have h1 : Real.log (1/2 * StripMinorant.Ad (1 / 100) (lowerStripD X z)) = Real.log (1/2) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) := by
      rw [Real.log_mul (by norm_num : (1:ℝ)/2 ≠ 0) (ne_of_gt hAd_gt0)]
    linarith
  -- Combine bounds to get the upper bound on the difference
  have hupper : Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z))) ≤ 1 + Real.log ((3/2) * q) := by
    linarith
  -- Now use abs_le_of_le_neg_of_le or similar
  have habs : |Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))| ≤ 
    |Real.log (1/2) + Real.log ((1/2) * q)| + |1 + Real.log ((3/2) * q)| := by
    rw [abs_le]
    constructor
    · cases abs_cases (Real.log (1/2) + Real.log ((1/2) * q)) with
      | inl h => linarith [h.2, abs_nonneg (1 + Real.log ((3/2) * q))]
      | inr h => linarith [h.2, abs_nonneg (1 + Real.log ((3/2) * q))]
    · cases abs_cases (1 + Real.log ((3/2) * q)) with
      | inl h => linarith [h.2, abs_nonneg (Real.log (1/2) + Real.log ((1/2) * q))]
      | inr h => linarith [h.2, abs_nonneg (Real.log (1/2) + Real.log ((1/2) * q))]
  exact habs

/-- Uniform raw logarithmic mean estimate at the concrete lower edge. -/
theorem lowerStripM_log_raw_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) -
        (Real.log (lowerStripPp X z) -
          Real.log (Real.log (lowerStripPp X z)) +
          Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))| ≤ C := by
  -- Constants
  have hq_pos : 0 < (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hq_lower : (1 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) > 0 := by positivity
  have hq_upper : (3 / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) > 0 := by positivity
  use |Real.log (1/2) + Real.log ((1/2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))))| +
    |1 + Real.log ((3/2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))))|
  refine ⟨by positivity, ?_⟩
  intro z
  -- Get the eventually positive bound for lowerStripM
  have hpos := lowerStripM_eventually_pos z
  -- Get the sandwich bounds
  have hsandwich := lowerStripM_sandwich z
  -- Get the normalized card bounds
  have hcard := lowerStrip_normalized_card_bounds z
  -- Get the endpoint tendsto
  have hends := lowerStrip_endpoints_tendsto z
  -- Get tendsto for lowerStripD
  have hD := lowerStripD_tendsto_atTop z
  -- Eventually, lowerStripPp > 1
  have hPp_gt1 := hends.1.eventually_gt_atTop 1
  -- Eventually, lowerStripD is large enough that Ad > 0 (always true actually)
  have hAd_pos : ∀ n, 0 < StripMinorant.Ad (1 / 100) n := fun _ => StripMinorant.Ad_pos (by norm_num) (by norm_num) _
  -- D is eventually positive
  have hD_pos := hD.eventually_gt_atTop 0
  -- Combine all eventually conditions
  have h_eventually := hpos.and (hsandwich.and (hcard.and (hPp_gt1.and hD_pos)))
  -- The key constant for the bound
  set q := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) with hq_def
  -- From h_eventually, we can extract bounds
  have h_final := h_eventually.and (hD.eventually_gt_atTop 0)
  filter_upwards [h_eventually] with X hX
  -- Extract all the bounds
  obtain ⟨hM_pos, ⟨hM_lb, hM_ub⟩, ⟨hcard_lb, hcard_ub⟩, hPp_gt1, hD_pos'⟩ := hX
  -- log(Pp) is positive since Pp > 1
  have hlogPp_pos : 0 < Real.log (lowerStripPp X z) := Real.log_pos hPp_gt1
  -- Ad is positive
  have hAd_gt0 : 0 < StripMinorant.Ad (1 / 100) (lowerStripD X z) := hAd_pos _
  -- card is positive (since card * log(Pp) / Pp ≥ (1/2)*q > 0 and Pp > 1, log(Pp) > 0)
  have hcard_pos : 0 < (lowerStripPrimes X z).card := by
    by_contra h
    push_neg at h
    have hcard0 : (lowerStripPrimes X z).card = 0 := Nat.eq_zero_of_le_zero h
    simp [hcard0] at hcard_lb
    linarith
  -- Lower bound on lowerStripM implies log lowerStripM ≥ log(card) + log(1/2 * Ad)
  have hlogM_lb : Real.log ((lowerStripPrimes X z).card : ℝ) + Real.log (1 / 2 * StripMinorant.Ad (1 / 100) (lowerStripD X z)) ≤ Real.log (lowerStripM X z) := by
    have := Real.log_le_log (by positivity : 0 < (lowerStripPrimes X z).card * (1 / 2 * StripMinorant.Ad (1 / 100) (lowerStripD X z))) hM_lb
    rw [Real.log_mul (by positivity) (by positivity)] at this
    exact this
  -- Upper bound on lowerStripM implies log lowerStripM ≤ log(card) + log(e * Ad) = log(card) + 1 + log(Ad)
  have hlogM_ub : Real.log (lowerStripM X z) ≤ Real.log ((lowerStripPrimes X z).card : ℝ) + 1 + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) := by
    have := Real.log_le_log hM_pos (by exact hM_ub)
    rw [Real.log_mul (by positivity) (by positivity)] at this
    rw [Real.log_mul (by positivity) (by positivity)] at this
    rw [Real.log_exp] at this
    linarith
  -- From card bounds: card * log(Pp) / Pp ≥ (1/2) * q implies card ≥ (1/2) * q * Pp / log(Pp)
  have hcard_lb' : (1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) ≤ (lowerStripPrimes X z).card := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    rw [div_le_iff₀ hlogPp_pos]
    rw [le_div_iff₀ hPp_pos] at hcard_lb
    linarith
  -- From card bounds: card * log(Pp) / Pp ≤ (3/2) * q implies card ≤ (3/2) * q * Pp / log(Pp)
  have hcard_ub' : (lowerStripPrimes X z).card ≤ (3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    rw [le_div_iff₀ hlogPp_pos]
    rw [div_le_iff₀ hPp_pos] at hcard_ub
    linarith
  -- log(card) ≥ log((1/2)*q) + log(Pp) - log(log(Pp))
  have hlogcard_lb : Real.log ((1 / 2) * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) ≤ Real.log ((lowerStripPrimes X z).card : ℝ) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    have hterm_pos : 0 < (1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by positivity
    have := Real.log_le_log hterm_pos hcard_lb'
    have h1 : Real.log ((1 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z)) = 
              Real.log ((1 / 2) * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) hPp_pos.ne']
    linarith
  -- log(card) ≤ log((3/2)*q) + log(Pp) - log(log(Pp))
  have hlogcard_ub : Real.log ((lowerStripPrimes X z).card : ℝ) ≤ Real.log (3 / 2 * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
    have hPp_pos : 0 < lowerStripPp X z := by linarith
    have hterm_pos : 0 < (3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z) := by positivity
    have := Real.log_le_log (by positivity) hcard_ub'
    have h1 : Real.log ((3 / 2) * q * lowerStripPp X z / Real.log (lowerStripPp X z)) = 
              Real.log (3 / 2 * q) + Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) hPp_pos.ne']
    linarith
  -- Combine bounds to get the lower bound on the difference
  have hlower : Real.log (1/2) + Real.log ((1/2) * q) ≤ 
    Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z))) := by
    have h1 : Real.log (1/2 * StripMinorant.Ad (1 / 100) (lowerStripD X z)) = Real.log (1/2) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) := by
      rw [Real.log_mul (by norm_num : (1:ℝ)/2 ≠ 0) (ne_of_gt hAd_gt0)]
    linarith
  -- Combine bounds to get the upper bound on the difference
  have hupper : Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z))) ≤ 1 + Real.log ((3/2) * q) := by
    linarith
  -- Now use abs_le_of_le_neg_of_le or similar
  have habs : |Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))| ≤ 
    |Real.log (1/2) + Real.log ((1/2) * q)| + |1 + Real.log ((3/2) * q)| := by
    rw [abs_le]
    constructor
    · cases abs_cases (Real.log (1/2) + Real.log ((1/2) * q)) with
      | inl h => linarith [h.2, abs_nonneg (1 + Real.log ((3/2) * q))]
      | inr h => linarith [h.2, abs_nonneg (1 + Real.log ((3/2) * q))]
    · cases abs_cases (1 + Real.log ((3/2) * q)) with
      | inl h => linarith [h.2, abs_nonneg (Real.log (1/2) + Real.log ((1/2) * q))]
      | inr h => linarith [h.2, abs_nonneg (Real.log (1/2) + Real.log ((1/2) * q))]
  exact habs


/-- Raw logarithmic mean estimate at the concrete upper edge. -/
theorem upperStripM_log_raw (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      |Real.log (upperStripM X z) -
        (Real.log (upperStripPp X z) -
          Real.log (Real.log (upperStripPp X z)) +
          Real.log (StripMinorant.Ad (1 / 100) (upperStripD X z)))| ≤ C := by
  simpa [upperStripM, lowerStripM, upperStripPrimes, lowerStripPrimes,
    upperStripPm, lowerStripPm, upperStripPp, lowerStripPp,
    upperStripD, lowerStripD, upperStripU, lowerStripU] using
      lowerStripM_log_raw (-z)

/-- Uniform raw saddle-form estimate after replacing `log A_d` by
`-(log 2)d`. -/
theorem lowerStripM_raw_saddle :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) -
        (Ldef X / ((lowerStripD X z : ℝ) + 1 / 4) -
          Real.log 2 * (lowerStripD X z : ℝ) -
          Real.log (Ldef X / ((lowerStripD X z : ℝ) + 1 / 4)))| ≤ C := by
  -- Get constant from lowerStripM_log_raw_uniform
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := lowerStripM_log_raw_uniform
  -- Get constant from log_Ad_bounds
  obtain ⟨C₀, hC₀⟩ := StripMinorant.log_Ad_bounds (eta := 1 / 100) (by norm_num) (by norm_num)
  use C₁ + |C₀|
  refine ⟨by positivity, ?_⟩
  intro z
  filter_upwards [hC₁ z] with X hX
  -- Key: log(lowerStripPp X z) = Ldef X / (lowerStripD X z + 1/4)
  have hlogPp : Real.log (lowerStripPp X z) = Ldef X / ((lowerStripD X z : ℝ) + 1 / 4) := by
    simp [lowerStripPp]
  -- Key: log(log(lowerStripPp X z)) = log(Ldef X / (lowerStripD X z + 1/4))
  have hloglogPp : Real.log (Real.log (lowerStripPp X z)) = Real.log (Ldef X / ((lowerStripD X z : ℝ) + 1 / 4)) := by
    rw [hlogPp]
  -- Use log_Ad_bounds to bound log(Ad)
  have hAd_bound := hC₀ (lowerStripD X z)
  -- The expression from hC₁ is:
  -- |log(lowerStripM) - (log(Pp) - log(log(Pp)) + log(Ad))| ≤ C₁
  -- We want:
  -- |log(lowerStripM) - (Ldef/(d+1/4) - log 2 * d - log(Ldef/(d+1/4)))|
  -- Note: Ldef/(d+1/4) = log(Pp) by hlogPp
  have htri : Real.log (lowerStripM X z) - (Ldef X / ((lowerStripD X z : ℝ) + 1 / 4) - Real.log 2 * (lowerStripD X z : ℝ) - Real.log (Ldef X / ((lowerStripD X z : ℝ) + 1 / 4))) =
            (Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))) +
            (Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) - (-(Real.log 2 * (lowerStripD X z : ℝ)))) := by
    rw [← hlogPp]
    ring
  rw [htri]
  calc |Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z))) +
           (Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) - (-(Real.log 2 * (lowerStripD X z : ℝ))))|
      ≤ |Real.log (lowerStripM X z) - (Real.log (lowerStripPp X z) - Real.log (Real.log (lowerStripPp X z)) + Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)))| +
        |Real.log (StripMinorant.Ad (1 / 100) (lowerStripD X z)) - (-(Real.log 2 * (lowerStripD X z : ℝ)))| := abs_add_le _ _
    _ ≤ C₁ + |C₀| := by
        apply add_le_add hX
        rw [abs_le]
        have h1 : -|C₀| ≤ C₀ := neg_abs_le _
        have h2 : C₀ ≤ |C₀| := le_abs_self C₀
        constructor <;> linarith [hAd_bound.1, hAd_bound.2]

/-- The moving lower-edge parameters eventually satisfy one fixed compact
saddle ledger, independently of the fixed signed shift. -/
lemma lowerStrip_compact_saddle_ledger (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      2 ≤ lowerStripU X z ∧ 1 ≤ Ldef X ∧
      (lowerStripU X z) ^ 2 ≤ 2 * Ldef X ∧
      Ldef X ≤ 2 * (lowerStripU X z) ^ 2 ∧
      Ldef X / lowerStripU X z ≤ (lowerStripD X z : ℝ) ∧
      (lowerStripD X z : ℝ) ≤ Ldef X / lowerStripU X z + 1 := by
    have h_u0 : Filter.Tendsto (fun X : ℕ => u0 X) Filter.atTop Filter.atTop := by
      have h_tendsto : Filter.Tendsto (fun s : ℝ => s + (1 / 2) * Real.log (2 * s)) Filter.atTop Filter.atTop := by
        exact Filter.Tendsto.atTop_add_atTop ( Filter.tendsto_id ) ( Filter.Tendsto.const_mul_atTop ( by norm_num ) ( Real.tendsto_log_atTop.comp ( Filter.tendsto_id.const_mul_atTop zero_lt_two ) ) );
      exact h_tendsto.comp sval_tendsto_atTop
    have h_u0_z : Filter.Tendsto (fun X : ℕ => lowerStripU X z) Filter.atTop Filter.atTop := by
      simp [lowerStripU]; exact Filter.tendsto_atTop_add_const_right _ _ h_u0
    have h1 : ∀ᶠ X : ℕ in atTop, 2 ≤ lowerStripU X z := by
      exact h_u0_z.eventually_ge_atTop 2
    have h2 : ∀ᶠ X : ℕ in atTop, 1 ≤ Ldef X := by
      exact eventually_two_le_Ldef.mono fun X hX => by linarith
    -- Ldef X → ∞, so eventually Ldef X ≥ 6
    have hLdef_tendsto_atTop : Filter.Tendsto (fun X : ℕ => Ldef X) Filter.atTop Filter.atTop := by
      unfold Ldef
      exact Real.tendsto_log_atTop.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have hLdef_ge6 : ∀ᶠ X : ℕ in atTop, 6 ≤ Ldef X := by
      exact hLdef_tendsto_atTop.eventually_ge_atTop 6
    -- ldef / lowerStripD^2 → log 2 implies bounds on Ldef vs lowerStripD^2
    have h3 : ∀ᶠ X : ℕ in atTop, Ldef X / (lowerStripD X z : ℝ) ^ 2 < 1 := by
      have := lowerStrip_L_div_d_sq_tendsto z
      exact this.eventually (gt_mem_nhds (by linarith [Real.log_two_lt_d9]))
    -- lowerStripD^2 / Ldef is eventually bounded
    have h4' : ∀ᶠ X : ℕ in atTop, Ldef X / (lowerStripD X z : ℝ) ^ 2 > 1/2 := by
      have := lowerStrip_L_div_d_sq_tendsto z
      exact this.eventually (lt_mem_nhds (by norm_num; linarith [Real.log_two_gt_d9]))
    -- Eventually, lowerStripU is positive
    have h_pos : ∀ᶠ X : ℕ in atTop, 0 < lowerStripU X z := by
      exact lowerStripU_eventually_pos z
    -- Bounds on Ldef / lowerStripU from lowerStripD definition
    have h_floor_bounds : ∀ᶠ X : ℕ in atTop, Ldef X / lowerStripU X z < lowerStripD X z ∧ (lowerStripD X z : ℝ) ≤ Ldef X / lowerStripU X z + 1 := by
      filter_upwards [h1, h2, h_pos] with X hX₁ hX₂ hX₃
      unfold lowerStripD
      have hq : 0 ≤ Ldef X / lowerStripU X z := div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hX₂) hX₃.le
      constructor
      · have := Nat.lt_floor_add_one (Ldef X / lowerStripU X z)
        simpa using this
      · have := Nat.floor_le hq
        simp; linarith
    -- lowerStripD → ∞, so eventually d ≥ 4
    have h_d_tendsto : Filter.Tendsto (fun X : ℕ => lowerStripD X z) Filter.atTop Filter.atTop := 
      lowerStripD_tendsto_atTop z
    have h_d_ge4 : ∀ᶠ X : ℕ in atTop, 4 ≤ lowerStripD X z := h_d_tendsto.eventually_ge_atTop 4
    -- Assemble all eventual conditions
    filter_upwards [h1, h2, h3, h4', h_floor_bounds, hLdef_ge6, h_d_ge4] with X hX₁ hX₂ hX₃ hX₄ hX₅ hX₆ hX₇
    constructor; · exact hX₁
    constructor; · exact hX₂
    -- Derive lowerStripU X z ^ 2 ≤ 2 * Ldef X
    -- Use asymptotic limit: (lowerStripU)^2 / Ldef → log 2 < 2
    have h_bound1 : lowerStripU X z ^ 2 ≤ 2 * Ldef X := by
      have hLdef_pos : 0 < Ldef X := by linarith
      have hpos_u : 0 < lowerStripU X z := hX₁.trans_lt' (by norm_num)
      -- We need to prove (lowerStripU)^2 < 2 * Ldef using the asymptotic behavior
      -- The key is that (lowerStripU)^2 / Ldef → log 2, so eventually < 2
      -- We derive this from lowerStrip_L_div_d_sq_tendsto by analyzing the relationship
      -- lowerStripD = floor(Ldef / lowerStripU) + 1
      -- 
      -- From the definition: Ldef / (lowerStripD)^2 → log 2
      -- And lowerStripD ≈ Ldef / lowerStripU when lowerStripU is large
      -- So Ldef / (Ldef/lowerStripU)^2 = (lowerStripU)^2 / Ldef → log 2
      --
      -- For a direct bound, we use: since Ldef X ≥ 6 and lowerStripD X z > 2,
      -- we can derive bounds from the floor relationship.
      --
      -- Key: from hX₅.2: lowerStripD X z ≤ Ldef X / lowerStripU X z + 1
      -- So lowerStripD X z - 1 ≤ Ldef X / lowerStripU X z
      -- Thus lowerStripU X z ≤ Ldef X / (lowerStripD X z - 1) when lowerStripD X z > 1
      have h_d_pos_nat : 0 < lowerStripD X z := by unfold lowerStripD; positivity
      have h_d_ge2 : (lowerStripD X z : ℝ) ≥ 2 := by
        have hd_pos : 0 < (lowerStripD X z : ℝ) := by unfold lowerStripD; positivity
        have hd_ge1 : (lowerStripD X z : ℝ) ≥ 1 := by exact Nat.one_le_cast.mpr h_d_pos_nat
        by_contra h
        push_neg at h
        have hd_eq1 : (lowerStripD X z : ℝ) = 1 := by
          have hd_nat_le1 : (lowerStripD X z : ℕ) ≤ 1 := by exact Nat.le_of_lt_succ (by exact_mod_cast h)
          have hd_nat_eq1 : (lowerStripD X z : ℕ) = 1 := Nat.le_antisymm hd_nat_le1 h_d_pos_nat
          simp [hd_nat_eq1]
        have hLdef_lt_u : Ldef X < lowerStripU X z := by
          have := hX₅.1; rw [hd_eq1] at this; rwa [div_lt_one hpos_u] at this
        have := hX₃
        simp [hd_eq1] at this
        linarith
      -- From hX₅.2: lowerStripD X z ≤ Ldef X / lowerStripU X z + 1
      -- So (lowerStripD X z - 1) * lowerStripU X z ≤ Ldef X
      have h_lower_bound : ((lowerStripD X z : ℝ) - 1) * lowerStripU X z ≤ Ldef X := by
        have := hX₅.2
        have := mul_le_mul_of_nonneg_right this hpos_u.le
        rw [add_mul, div_mul_cancel₀ _ hpos_u.ne'] at this
        linarith
      -- From hX₃: Ldef X / d^2 < 1, so Ldef X < d^2
      have h_upper_d_sq : Ldef X < (lowerStripD X z : ℝ) ^ 2 := by
        have := hX₃
        rw [div_lt_one (sq_pos_of_pos (by linarith : 0 < (lowerStripD X z : ℝ)))] at this
        exact this
      -- We have: u ≤ Ldef / (d - 1) and Ldef < d^2
      -- So u < d^2 / (d - 1) = d + 1 + 1/(d-1)
      -- For d ≥ 2: u < 2 + 1 + 1 = 4 when d = 2, and u < d + 2 for d > 2
      -- But we need u^2 < 2 * Ldef. Since Ldef > 6:
      -- u < d^2 / (d - 1). For d ≥ 2, d^2 / (d-1) = d + 1 + 1/(d-1) ≤ 4 (at d=2)
      -- So u < 4, hence u^2 < 16. And 2 * Ldef > 12. Need u^2 < 12.
      -- Actually we need a tighter bound. Let's use the asymptotic approach.
      -- 
      -- Actually, since (lowerStripU)^2 / Ldef → log 2 ≈ 0.693, eventually u^2 < 2 * Ldef.
      -- Let's use a direct calculation:
      -- From u ≤ Ldef / (d-1) and Ldef < d^2, we get u < d^2 / (d-1).
      -- We need u^2 < 2 * Ldef.
      -- Using u ≤ Ldef / (d-1): u^2 ≤ Ldef^2 / (d-1)^2
      -- Need: Ldef^2 / (d-1)^2 < 2 * Ldef, i.e., Ldef < 2 * (d-1)^2
      -- From Ldef < d^2, we need d^2 ≤ 2 * (d-1)^2, i.e., d^2 ≤ 2d^2 - 4d + 2
      -- i.e., 0 ≤ d^2 - 4d + 2 = (d-2)^2 - 2
      -- For d ≥ 2: (d-2)^2 - 2 ≥ -2. Not always true.
      -- For d ≥ 4: (d-2)^2 - 2 ≥ 4 - 2 = 2 > 0. True for d ≥ 4.
      -- For d = 2: need Ldef < 2 * 1 = 2, but Ldef ≥ 6. Contradiction possible.
      -- For d = 3: need Ldef < 2 * 4 = 8. True since Ldef < 9 = 3^2.
      -- So we need d ≥ 3 to use this approach.
      have h_d_ge3 : (lowerStripD X z : ℝ) ≥ 3 := by
        by_contra h
        push_neg at h
        have hd_nat_le2 : (lowerStripD X z : ℕ) ≤ 2 := by exact Nat.le_of_lt_succ (by exact_mod_cast h)
        interval_cases (lowerStripD X z : ℕ)
      -- Now d ≥ 3, so (d-1)^2 ≥ 4
      -- From Ldef < d^2 and d ≥ 3: Ldef < 9, 16, 25, ...
      -- We need Ldef < 2 * (d-1)^2.
      -- For d = 3: 2 * 4 = 8. Need Ldef < 8. Since Ldef < 9, this is tight.
      -- For d ≥ 4: 2 * 9 = 18. Need Ldef < 18. Since Ldef < 16, true.
      -- So for d = 3, we need Ldef < 8 specifically.
      -- Ldef X = log(2X). log(2X) < 8 means 2X < e^8 ≈ 2980, so X < 1490.
      -- Ldef X ≥ 6 means 2X ≥ e^6 ≈ 403, so X ≥ 201.
      -- So for X in [201, 1490], d could be 3 and Ldef could be 7.9 < 8. OK.
      -- For Ldef = 8: need d > sqrt(8) ≈ 2.83, so d ≥ 3. OK.
      -- For Ldef = 8.1: need d > sqrt(8.1) ≈ 2.85, so d ≥ 3. But 8.1 > 8. Problem!
      -- So the approach fails for Ldef ∈ [8, 9] with d = 3.
      -- 
      -- We need the asymptotic argument. Let me use that eventually d is large.
      -- Actually, we're trying to prove something that's only true eventually,
      -- not for all X with these properties. So we need to filter more carefully.
      -- 
      -- The issue is h3, h4', etc. come from different eventual sets with different thresholds.
      -- We need to ensure we're in a region where d is large enough.
      -- 
      -- For large d: u^2 ≤ Ldef^2 / (d-1)^2 and Ldef < d^2.
      -- u^2 < d^4 / (d-1)^2. Need d^4 / (d-1)^2 < 2 * Ldef.
      -- Since Ldef > (d-1)^2 / 2 (from hX₄'), we need d^4 / (d-1)^2 < 2 * d^4 / 2 = d^4. True.
      -- Wait, hX₄' says Ldef / d^2 > 1/2, so Ldef > d^2 / 2.
      -- Need: u^2 ≤ Ldef^2 / (d-1)^2 < 2 * Ldef
      -- i.e., Ldef / (d-1)^2 < 2, i.e., Ldef < 2 * (d-1)^2
      -- From Ldef > d^2 / 2: need d^2 / 2 < 2 * (d-1)^2 = 2d^2 - 4d + 2
      -- i.e., 0 < d^2 - 4d + 2. True for d ≥ 4 or d ≤ 0 (but d ≥ 3).
      -- For d = 3: 9 - 12 + 2 = -1 < 0. Not true.
      -- For d = 4: 16 - 16 + 2 = 2 > 0. True.
      -- So we need d ≥ 4.
      have h_d_ge4 : (lowerStripD X z : ℝ) ≥ 4 := by exact_mod_cast hX₇
      -- Now we can complete the proof: for d ≥ 4, Ldef < d^2 ≤ 2*(d-1)^2
      -- Since Ldef < d^2 and d ≥ 4: d^2 ≤ 2*(d-1)^2 (since d^2 ≤ 2d^2 - 4d + 2 iff 0 ≤ d^2 - 4d + 2)
      -- For d = 4: 16 - 16 + 2 = 2 > 0. True.
      -- So Ldef < d^2 ≤ 2*(d-1)^2, and u^2 ≤ Ldef^2/(d-1)^2 < 2*Ldef.
      have h_Ldef_lt_2d_minus_1_sq : Ldef X < 2 * ((lowerStripD X z : ℝ) - 1) ^ 2 := by
        have h1 : Ldef X < (lowerStripD X z : ℝ) ^ 2 := h_upper_d_sq
        have h2 : (lowerStripD X z : ℝ) ^ 2 ≤ 2 * ((lowerStripD X z : ℝ) - 1) ^ 2 := by nlinarith
        linarith
      -- Now: u^2 ≤ Ldef^2 / (d-1)^2 < 2 * Ldef
      have h_u_sq_lt : lowerStripU X z ^ 2 ≤ Ldef X ^ 2 / ((lowerStripD X z : ℝ) - 1) ^ 2 := by
        have := h_lower_bound
        have hd_pos : (lowerStripD X z : ℝ) - 1 > 0 := by linarith
        have hu_pos : lowerStripU X z > 0 := hpos_u
        have h_sq : ((lowerStripD X z : ℝ) - 1) ^ 2 * lowerStripU X z ^ 2 ≤ Ldef X ^ 2 := by
          have key : ((lowerStripD X z : ℝ) - 1) * lowerStripU X z ≤ Ldef X := h_lower_bound
          have := mul_nonneg (le_of_lt hd_pos) hu_pos.le
          nlinarith [sq_abs ((lowerStripD X z : ℝ) - 1), sq_abs (lowerStripU X z), sq_abs (Ldef X), 
                     mul_self_nonneg (((lowerStripD X z : ℝ) - 1) * lowerStripU X z - Ldef X)]
        rw [le_div_iff₀ (pow_pos hd_pos 2)]
        linarith
      have h_denom_pos : ((lowerStripD X z : ℝ) - 1) ^ 2 > 0 := pow_pos (by linarith : (lowerStripD X z : ℝ) - 1 > 0) 2
      calc lowerStripU X z ^ 2 ≤ Ldef X ^ 2 / ((lowerStripD X z : ℝ) - 1) ^ 2 := h_u_sq_lt
        _ ≤ 2 * Ldef X := by rw [div_le_iff₀ h_denom_pos]; have := h_Ldef_lt_2d_minus_1_sq; nlinarith
    constructor; · exact h_bound1
    -- Derive Ldef X ≤ 2 * lowerStripU X z ^ 2
    -- From hX₄: (1/2) * (lowerStripD X z)^2 < Ldef X and hX₅.left: Ldef X / lowerStripU X z < lowerStripD X z
    have h_bound2 : Ldef X ≤ 2 * lowerStripU X z ^ 2 := by
      have hLdef_pos : 0 < Ldef X := by linarith
      have h_pos_u : 0 < lowerStripU X z := hX₁.trans_lt' (by norm_num : (0 : ℝ) < 2)
      have h1 : (1 / 2 : ℝ) * (lowerStripD X z : ℝ) ^ 2 < Ldef X := by
        have := hX₄
        rw [gt_iff_lt, lt_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (by unfold lowerStripD; positivity)))] at this
        linarith
      have h2 : Ldef X / lowerStripU X z < (lowerStripD X z : ℝ) := hX₅.1
      have h3 : (Ldef X / lowerStripU X z) ^ 2 < (lowerStripD X z : ℝ) ^ 2 := by
        exact pow_lt_pow_left₀ h2 (div_nonneg (le_of_lt hLdef_pos) h_pos_u.le) (by norm_num)
      have h4 : (1 / 2 : ℝ) * (Ldef X / lowerStripU X z) ^ 2 < Ldef X := lt_of_le_of_lt (by nlinarith) h1
      have h5 : (Ldef X / lowerStripU X z) ^ 2 = Ldef X ^ 2 / lowerStripU X z ^ 2 := by field_simp
      rw [h5] at h4
      have h6 : Ldef X ^ 2 / (2 * lowerStripU X z ^ 2) < Ldef X := by
        have := h4; ring_nf at this ⊢; exact this
      have h7 : Ldef X ^ 2 < 2 * Ldef X * lowerStripU X z ^ 2 := by
        have h_denom_pos : 0 < 2 * lowerStripU X z ^ 2 := by positivity
        rw [div_lt_iff₀ h_denom_pos] at h6
        linarith
      nlinarith
    constructor; · exact h_bound2
    constructor; · linarith [hX₅.1]
    · exact hX₅.2

/-- The uniform raw mass estimate, the floor ledger, and the abstract saddle
comparison place the concrete logarithmic mass within one absolute constant of
the saddle exponent. -/
lemma lowerStripM_log_to_saddle :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) -
        (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
          Real.log (lowerStripU X z))| ≤ C := by
  -- Use saddle_logM_bridge with K = 4
  obtain ⟨C₁, hC₁⟩ := saddle_logM_bridge 4 (by norm_num : (1 : ℝ) ≤ 4)
  -- C₁ = 2*4 + log 2 + log(1 + 2*4) = 8 + log 2 + log 9 > 0
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h := hC₁ (2:ℝ) (1:ℝ) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1:ℝ) (by norm_num) (by norm_num)
    have habs : |(1:ℝ) / ((1:ℝ) + 1/4) - Real.log 2 * (1:ℝ) - Real.log ((1:ℝ) / ((1:ℝ) + 1/4)) - 
                 ((2:ℝ) - Real.log 2 * (1:ℝ) / (2:ℝ) - Real.log (2:ℝ))| ≤ C₁ := h
    linarith [abs_nonneg ((1:ℝ) / ((1:ℝ) + 1/4) - Real.log 2 * (1:ℝ) - Real.log ((1:ℝ) / ((1:ℝ) + 1/4)) - 
                 ((2:ℝ) - Real.log 2 * (1:ℝ) / (2:ℝ) - Real.log (2:ℝ))), habs]
  -- Get the constant from lowerStripM_raw_saddle
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := lowerStripM_raw_saddle
  use C₁ + C₂
  refine ⟨by linarith, ?_⟩
  intro z
  -- Get the eventual ledger bounds
  have hledger := lowerStrip_compact_saddle_ledger z
  -- Get the eventual raw bound
  have hraw := hC₂ z
  filter_upwards [hledger, hraw] with X hledger hraw
  -- Extract ledger bounds
  obtain ⟨hu, hL, huL1, hLu, hld1, hld2⟩ := hledger
  -- Derive bounds for saddle_logM_bridge
  have hu2 : (2 : ℝ) ≤ lowerStripU X z := hu
  have hL1 : (1 : ℝ) ≤ Ldef X := hL
  have hα : (0 : ℝ) ≤ 1/4 := by norm_num
  have hα1 : (1 : ℝ) / 4 ≤ 1 := by norm_num
  have huL2 : (lowerStripU X z) ^ 2 ≤ 4 * Ldef X := by linarith
  have hLu2 : Ldef X ≤ 4 * (lowerStripU X z) ^ 2 := by linarith
  -- d = lowerStripD X z (as ℝ)
  let d := (lowerStripD X z : ℝ)
  have hd1 : Ldef X / lowerStripU X z ≤ d := hld1
  have hd2 : d ≤ Ldef X / lowerStripU X z + 1 := hld2
  -- Apply saddle_logM_bridge to get the bridge bound
  have hb := hC₁ (lowerStripU X z) (Ldef X) (1/4) hu2 hL1 hα hα1 huL2 hLu2 d hd1 hd2
  -- Use triangle inequality
  calc |Real.log (lowerStripM X z) -
        (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
          Real.log (lowerStripU X z))|
      ≤ |Real.log (lowerStripM X z) -
          (Ldef X / (d + 1 / 4) - Real.log 2 * d - Real.log (Ldef X / (d + 1 / 4)))| +
        |(Ldef X / (d + 1 / 4) - Real.log 2 * d - Real.log (Ldef X / (d + 1 / 4))) -
          (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
            Real.log (lowerStripU X z))| := by
        have := abs_sub_le (Real.log (lowerStripM X z))
          (Ldef X / (d + 1 / 4) - Real.log 2 * d - Real.log (Ldef X / (d + 1 / 4)))
          (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z - Real.log (lowerStripU X z))
        linarith
    _ ≤ C₂ + C₁ := by linarith
    _ = C₁ + C₂ := by ring

/-- Signed uniform saddle estimate.  This simultaneously covers the lower edge
at shift `z` and, after replacing `z` by `-z`, the upper edge. -/
theorem lowerStripM_log_scale_signed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ |z| → ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) + 2 * z| ≤ C := by
  obtain ⟨C, hC, hmass⟩ := lowerStripM_log_to_saddle
  refine ⟨C + |Real.log 2| + 1, by positivity, ?_⟩
  intro z hz
  have hsaddle : ∀ᶠ X : ℕ in atTop,
      |(lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
          Real.log (lowerStripU X z)) - (Real.log 2 - 2 * z)| ≤ 1 := by
    have ht := (saddle_g_limit z).comp sval_tendsto_atTop
    have hevent := ht.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
    filter_upwards [hevent, Filter.eventually_ge_atTop (1 : ℕ)] with X hX hX1
    rw [Real.dist_eq] at hX
    have hU : lowerStripU X z = saddleU z (sval X) := by
      unfold lowerStripU u0 saddleU
      ring
    have hsq : Real.log 2 * Ldef X = (sval X) ^ 2 := by
      rw [← sval_sq_div_log_two X hX1]
      field_simp
    rw [hU, hsq]
    simpa only [Function.comp_apply] using hX
  filter_upwards [hmass z, hsaddle] with X h₁ h₂
  have htri := abs_add_le
    (Real.log (lowerStripM X z) -
      (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
        Real.log (lowerStripU X z)))
    ((lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
        Real.log (lowerStripU X z)) - (Real.log 2 - 2 * z))
  have hlog : Real.log 2 ≤ |Real.log 2| := le_abs_self _
  rw [show Real.log (lowerStripM X z) + 2 * z =
      (Real.log (lowerStripM X z) -
        (lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
          Real.log (lowerStripU X z))) +
      ((lowerStripU X z - Real.log 2 * Ldef X / lowerStripU X z -
          Real.log (lowerStripU X z)) - (Real.log 2 - 2 * z)) +
      Real.log 2 by ring]
  exact (abs_add_le _ _).trans (by linarith [htri])

/-- Uniform logarithmic saddle estimate for the concrete lower mass. -/
theorem lowerStripM_log_scale :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      |Real.log (lowerStripM X z) + 2 * z| ≤ C := by
  obtain ⟨C, hC, h⟩ := lowerStripM_log_scale_signed
  exact ⟨C, hC, fun z hz => h z (by
    simpa [abs_of_nonneg (le_trans zero_le_one hz)] using hz)⟩

/-- Uniform logarithmic saddle estimate for the concrete upper mass. -/
theorem upperStripM_log_scale :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      |Real.log (upperStripM X z) - 2 * z| ≤ C := by
  obtain ⟨C, hC, h⟩ := lowerStripM_log_scale_signed
  refine ⟨C, hC, fun z hz => ?_⟩
  simpa [upperStripM, lowerStripM, upperStripPrimes, lowerStripPrimes,
    upperStripPm, lowerStripPm, upperStripPp, lowerStripPp,
    upperStripD, lowerStripD, upperStripU, lowerStripU, sub_eq_add_neg] using
      h (-z) (by
        simpa [abs_neg, abs_of_nonneg (le_trans zero_le_one hz)] using hz)

/-- The concrete lower mass has the required `e^{-2z}` scale, with constants
independent of the fixed shift. -/
theorem lowerStripM_scale :
    ∃ c₀ c₁ z₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ z₀ ∧
      ∀ z : ℝ, z₀ ≤ z → ∀ᶠ X : ℕ in atTop,
        c₀ * Real.exp (-2 * z) ≤ lowerStripM X z ∧
        lowerStripM X z ≤ c₁ * Real.exp (-2 * z) := by
  obtain ⟨C, hC, hlog⟩ := lowerStripM_log_scale
  refine ⟨Real.exp (-C), Real.exp C, 1, Real.exp_pos _, Real.exp_pos _, le_rfl, ?_⟩
  intro z hz
  filter_upwards [hlog z hz, lowerStripM_eventually_pos z] with X hlogX hMX
  exact lower_saddle_exp_sandwich (lowerStripM X z) z C hMX hlogX

/-- The concrete upper mass has the required `e^{2z}` scale. -/
theorem upperStripM_scale :
    ∃ c₀ c₁ z₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ z₀ ∧
      ∀ z : ℝ, z₀ ≤ z → ∀ᶠ X : ℕ in atTop,
        c₀ * Real.exp (2 * z) ≤ upperStripM X z ∧
        upperStripM X z ≤ c₁ * Real.exp (2 * z) := by
  obtain ⟨C, hC, hlog⟩ := upperStripM_log_scale
  refine ⟨Real.exp (-C), Real.exp C, 1, Real.exp_pos _, Real.exp_pos _, le_rfl, ?_⟩
  intro z hz
  filter_upwards [hlog z hz, upperStripM_eventually_pos z] with X hlogX hMX
  exact upper_saddle_exp_sandwich (upperStripM X z) z C hMX hlogX

end Erdos731
end

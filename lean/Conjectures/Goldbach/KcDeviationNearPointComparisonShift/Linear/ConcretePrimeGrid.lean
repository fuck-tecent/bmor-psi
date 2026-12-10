import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.PrimeGrid

/- Concrete small-power cut and its finite-grid consequence.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Filter Erdos12Proof
open scoped Topology

noncomputable section

noncomputable def linearPrimeCut (N : ℝ) : ℝ := N ^ (1 / 16 : ℝ)

noncomputable def smallPrimeError (N B0 : ℝ) : ℝ :=
  (linearPrimeCut N + 1) * B0 * Real.log N

theorem linearPrimeCut_log {N : ℝ} (hN : 0 < N) :
    16 * Real.log (linearPrimeCut N) = Real.log N := by
  rw [linearPrimeCut, Real.log_rpow hN]
  ring

set_option maxHeartbeats 4000000 in
theorem linear_prime_scale_eventually (B0 : ℝ) (hB0 : 0 ≤ B0) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      roughSieveThreshold ≤ linearPrimeCut N ∧ linearPrimeCut N ≤ N ∧
        smallPrimeError N B0 ≤ Real.sqrt N := by
  have hg1 : Tendsto (fun N : ℝ => N ^ (1 / 16 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hg2 : Tendsto (fun N : ℝ => N ^ (3 / 8 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hg1.eventually_ge_atTop roughSieveThreshold)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hg2.eventually_ge_atTop (32 * B0))
  refine ⟨max 1 (max N1 N2), le_max_left _ _, ?_⟩
  intro N hN
  have hN1' : 1 ≤ N := (le_max_left _ _).trans hN
  have hNp : 0 < N := zero_lt_one.trans_le hN1'
  have hlarge : roughSieveThreshold ≤ linearPrimeCut N :=
    hN1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hlarge2 : 32 * B0 ≤ N ^ (3 / 8 : ℝ) :=
    hN2 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hcut1 : 1 ≤ linearPrimeCut N := Real.one_le_rpow hN1' (by norm_num)
  have hcut0 : 0 ≤ linearPrimeCut N := by positivity
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1'
  refine ⟨hlarge, Real.rpow_le_self_of_one_le hN1' (by norm_num), ?_⟩
  have hl := Real.log_le_rpow_div hNp.le (show (0 : ℝ) < 1 / 16 by norm_num)
  have hl' : Real.log N ≤ 16 * linearPrimeCut N := by
    convert hl using 1 <;> unfold linearPrimeCut <;> ring
  have hsquare : linearPrimeCut N ^ 2 = N ^ (1 / 8 : ℝ) := by
    unfold linearPrimeCut
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    norm_num
  calc
    smallPrimeError N B0 ≤ (2 * linearPrimeCut N) * B0 * (16 * linearPrimeCut N) := by
      unfold smallPrimeError
      gcongr
      linarith
    _ = 32 * B0 * N ^ (1 / 8 : ℝ) := by rw [← hsquare]; ring
    _ ≤ N ^ (3 / 8 : ℝ) * N ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right hlarge2 (Real.rpow_nonneg hNp.le _)
    _ = Real.sqrt N := by
      rw [← Real.rpow_add hNp, Real.sqrt_eq_rpow]
      norm_num

theorem finiteFourierSum_small_primes
    (T : Finset ℤ) (b : ℤ → ℂ) (N B0 : ℝ) (hN : 1 ≤ N) (hB0 : 0 ≤ B0)
    (hpositive : ∀ n ∈ T, 0 ≤ n)
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N) (α : ℝ) :
    ‖finiteFourierSum (T.filter (fun n => (n : ℝ) ≤ linearPrimeCut N)) b α‖ ≤
      smallPrimeError N B0 := by
  classical
  let E : Finset ℤ := T.filter (fun n : ℤ => (n : ℝ) ≤ linearPrimeCut N)
  have hcut : 0 ≤ linearPrimeCut N := Real.rpow_nonneg (zero_le_one.trans hN) _
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN
  have hc : (E.card : ℝ) ≤ linearPrimeCut N + 1 :=
    integer_interval_cardinality_bound E 0 (linearPrimeCut N) hcut (by
      intro n hn
      have hn' := mem_filter.mp hn
      exact ⟨by exact_mod_cast hpositive n hn'.1, by simpa only [zero_add] using hn'.2⟩)
  change ‖finiteFourierSum E b α‖ ≤ _
  unfold finiteFourierSum
  calc
    _ ≤ ∑ n ∈ E, ‖b n * unitExp (α * n)‖ := norm_sum_le _ _
    _ = ∑ n ∈ E, ‖b n‖ := by simp only [norm_mul, unitExp_norm, mul_one]
    _ ≤ ∑ _n ∈ E, B0 * Real.log N :=
      sum_le_sum fun n hn => hcoeff n (mem_filter.mp hn).1
    _ = (E.card : ℝ) * (B0 * Real.log N) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (linearPrimeCut N + 1) * (B0 * Real.log N) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hB0 hl)
    _ = _ := by unfold smallPrimeError; ring

theorem prime_grid_scale_level_bound
    (J : ℕ) (hJ : 0 < J) (S : Finset ℕ) (hSJ : S ⊆ range J)
    (T : Finset ℤ) (b : ℤ → ℂ) (N L B0 v : ℝ)
    (hN : 1 ≤ N) (hD : roughSieveThreshold ≤ linearPrimeCut N)
    (hJN : (J : ℝ) ≤ 32 * N) (hB0 : 0 ≤ B0) (hv : 0 < v) (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n) (hprime : ∀ n ∈ T, n.toNat.Prime)
    (habove : ∀ n ∈ T, linearPrimeCut N < (n : ℝ))
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N)
    (hlevel : ∀ j ∈ S, v ≤ ‖primeGridFourier T b J j‖) :
    v ^ 2 * S.card ≤ (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) * N ^ 2 *
      Real.log (2 * (S.card : ℝ)) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hDN : linearPrimeCut N ≤ N := Real.rpow_le_self_of_one_le hN (by norm_num)
  apply prime_grid_log_weight_level_bound J hJ S hSJ T b (linearPrimeCut N) N L
    (16 * B0) v hD hDN hJN (by positivity) hv hS hinterval hpositive hprime habove
      (fun n hn => ?_) hlevel
  calc
    ‖b n‖ ≤ B0 * Real.log N := hcoeff n hn
    _ = 16 * B0 * Real.log (linearPrimeCut N) := by
      rw [← linearPrimeCut_log hNp]
      ring

set_option maxHeartbeats 4000000 in
theorem prime_grid_level_bound_with_small_error
    (J : ℕ) (hJ : 0 < J) (S : Finset ℕ) (hSJ : S ⊆ range J)
    (T : Finset ℤ) (b : ℤ → ℂ) (N L B0 v : ℝ)
    (hN : 1 ≤ N) (hD : roughSieveThreshold ≤ linearPrimeCut N)
    (hJN : (J : ℝ) ≤ 32 * N) (hB0 : 0 ≤ B0)
    (hv : smallPrimeError N B0 < v) (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n) (hprime : ∀ n ∈ T, n.toNat.Prime)
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B0 * Real.log N)
    (hlevel : ∀ j ∈ S, v ≤ ‖primeGridFourier T b J j‖) :
    (v - smallPrimeError N B0) ^ 2 * S.card ≤
      (33 * linearPrimeRestrictionConstant * (16 * B0) ^ 2) * N ^ 2 *
        Real.log (2 * (S.card : ℝ)) := by
  classical
  let large : Finset ℤ := T.filter (fun n : ℤ => linearPrimeCut N < (n : ℝ))
  let small : Finset ℤ := T.filter (fun n : ℤ => ¬ linearPrimeCut N < (n : ℝ))
  have hsplit (α : ℝ) : finiteFourierSum T b α =
      finiteFourierSum large b α + finiteFourierSum small b α := by
    exact (sum_filter_add_sum_filter_not T (fun n => linearPrimeCut N < (n : ℝ))
      (fun n => b n * unitExp (α * n))).symm
  have hsmall (α : ℝ) : ‖finiteFourierSum small b α‖ ≤ smallPrimeError N B0 := by
    have hs : small = T.filter (fun n : ℤ => (n : ℝ) ≤ linearPrimeCut N) := by
      ext n
      simp only [small, mem_filter, not_lt]
    rw [hs]
    exact finiteFourierSum_small_primes T b N B0 hN hB0 hpositive hcoeff α
  apply prime_grid_scale_level_bound J hJ S hSJ large b N L B0
    (v - smallPrimeError N B0) hN hD hJN hB0 (by linarith) hS
      (fun n hn => hinterval n (mem_filter.mp hn).1)
      (fun n hn => hpositive n (mem_filter.mp hn).1)
      (fun n hn => hprime n (mem_filter.mp hn).1)
      (fun n hn => (mem_filter.mp hn).2)
      (fun n hn => hcoeff n (mem_filter.mp hn).1)
  intro j hj
  have hf := hlevel j hj
  have hs := norm_add_le (finiteFourierSum large b (-(j : ℝ) / J))
    (finiteFourierSum small b (-(j : ℝ) / J))
  rw [← hsplit] at hs
  change v ≤ ‖finiteFourierSum T b (-(j : ℝ) / J)‖ at hf
  change v - smallPrimeError N B0 ≤ ‖finiteFourierSum large b (-(j : ℝ) / J)‖
  linarith only [hf, hs, hsmall (-(j : ℝ) / J)]

end
end KcNpcShift

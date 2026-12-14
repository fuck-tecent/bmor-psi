import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

open Finset Filter

noncomputable section

def weight (power : ℝ) (modulus : ℕ) := (modulus.divisors.card : ℝ) ^ power

theorem weight_nonneg (power : ℝ) (modulus : ℕ) : 0 ≤ weight power modulus := by
  unfold weight
  positivity

theorem local_power_bound (degree : ℕ) : ∃ factor : ℕ, 1 ≤ factor ∧ ∀ exponent : ℕ,
    (exponent + 1) ^ degree ≤ factor * 2 ^ exponent := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt degree (by norm_num : (1 : ℝ) < 2)
  obtain ⟨cut, hcut⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨2 + cut ^ degree, by omega, fun exponent => ?_⟩
  by_cases hh : cut ≤ exponent + 1
  · have hreal : ((↑(exponent + 1) : ℝ) ^ degree) / 2 ^ (exponent + 1) < 1 := hcut _ hh
    have hnat : (exponent + 1) ^ degree ≤ 2 ^ (exponent + 1) := by
      exact_mod_cast ((div_lt_one (by positivity)).mp hreal).le
    rw [pow_succ'] at hnat
    exact hnat.trans (Nat.mul_le_mul_right _ (by omega))
  · have hle := Nat.pow_le_pow_left (le_of_not_ge hh) degree
    exact hle.trans ((show cut ^ degree ≤ 2 + cut ^ degree by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

theorem divisors_bound (power : ℝ) : ∃ factor : ℝ, 0 < factor ∧
    ∀ modulus : ℕ, 1 ≤ modulus → weight power modulus ≤ factor * modulus := by
  let degree := ⌈power⌉₊
  obtain ⟨cost, hcost, hlocal⟩ := local_power_bound degree
  have hc : 0 < cost := hcost
  refine ⟨(↑(cost ^ (2 ^ degree)) : ℝ), by positivity, fun modulus hm => ?_⟩
  have hm0 : modulus ≠ 0 := by omega
  have hcard : 1 ≤ modulus.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
  unfold weight
  apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard) (Nat.le_ceil power)).trans
  rw [Real.rpow_natCast]
  suffices hnat : modulus.divisors.card ^ degree ≤ cost ^ (2 ^ degree) * modulus by
    exact_mod_cast hnat
  let small := modulus.primeFactors.filter (fun prime => prime < 2 ^ degree)
  have hsize : small.card ≤ 2 ^ degree := by
    have hsub : small ⊆ range (2 ^ degree) := fun _ hm' => mem_range.mpr (mem_filter.mp hm').2
    simpa using card_le_card hsub
  calc
    _ = ∏ prime ∈ modulus.primeFactors, (modulus.factorization prime + 1) ^ degree := by
      rw [Nat.card_divisors hm0, prod_pow]
    _ ≤ ∏ prime ∈ modulus.primeFactors,
        (if prime < 2 ^ degree then cost else 1) * prime ^ modulus.factorization prime := by
      refine Finset.prod_le_prod fun prime hp => ?_
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      split
      · exact (hlocal _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
      · rename_i hlarge
        rw [one_mul]
        have hle : modulus.factorization prime + 1 ≤ 2 ^ modulus.factorization prime :=
          Nat.lt_two_pow_self
        apply (Nat.pow_le_pow_left hle degree).trans
        rw [← pow_mul, mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (le_of_not_gt hlarge) _
    _ = cost ^ small.card * modulus := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm0, ← prod_filter, prod_const]
    _ ≤ _ := Nat.mul_le_mul_right modulus (Nat.pow_le_pow_right hc hsize)

theorem scale_loss (saving : ℝ) : ∃ threshold : ℝ, ∀ scale : ℝ, threshold ≤ scale →
    Real.log scale ^ (saving + 1) ≤ scale ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (saving + 1) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨threshold, ht⟩ := eventually_atTop.1 h
  refine ⟨max threshold 1, fun scale hs => ?_⟩
  have hs1 := (le_max_right _ _).trans hs
  have hs0 : 0 ≤ scale := by linarith
  have hlog := Real.log_nonneg hs1
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hs0 _),
    abs_of_nonneg (Real.rpow_nonneg hlog _)] using ht scale ((le_max_left _ _).trans hs)

theorem aggregate_error (theta saving power : ℝ) (htheta : theta < 1 / 8) :
    ∃ factor threshold : ℝ, 0 < factor ∧ ∀ scale : ℝ, threshold ≤ scale →
    let moduli := Icc 1 ⌊scale ^ theta⌋₊
    ∀ error : ℕ → ℝ,
      (∀ modulus ∈ moduli, error modulus ≤
        12 / Real.log 2 * Real.sqrt scale * Real.log scale) →
      (∑ modulus ∈ moduli, weight power modulus * error modulus) ≤
        factor * scale / Real.log scale ^ saving := by
  obtain ⟨cost, hcost, hweight⟩ := divisors_bound power
  obtain ⟨threshold, hscale⟩ := scale_loss saving
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨cost * (12 / Real.log 2), max 3 threshold, by positivity, fun scale hs => ?_⟩
  intro moduli error herror
  have hs3 : 3 ≤ scale := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ scale := by linarith
  have hs0 : 0 < scale := by linarith
  have hlog := Real.log_pos (show 1 < scale by linarith)
  have hfloor := (Nat.floor_le (Real.rpow_nonneg hs0.le theta)).trans
    (Real.rpow_le_rpow_of_exponent_le hs1 htheta.le)
  have hcard : (moduli.card : ℝ) ≤ scale ^ (1 / 8 : ℝ) := by
    simpa [moduli, Nat.card_Icc] using hfloor
  calc
    _ ≤ ∑ _modulus ∈ moduli, cost * scale ^ (1 / 8 : ℝ) *
        (12 / Real.log 2 * Real.sqrt scale * Real.log scale) := by
      refine sum_le_sum fun modulus hm => ?_
      obtain ⟨hl, hu⟩ := mem_Icc.mp hm
      have hm' : (modulus : ℝ) ≤ scale ^ (1 / 8 : ℝ) := (Nat.cast_le.mpr hu).trans hfloor
      exact (mul_le_mul_of_nonneg_left (herror modulus hm) (weight_nonneg power modulus)).trans
        (mul_le_mul_of_nonneg_right ((hweight modulus hl).trans
          (mul_le_mul_of_nonneg_left hm' hcost.le)) (by positivity))
    _ ≤ scale ^ (1 / 8 : ℝ) * (cost * scale ^ (1 / 8 : ℝ) *
        (12 / Real.log 2 * Real.sqrt scale * Real.log scale)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [Real.sqrt_eq_rpow]
      calc
        _ = cost * (12 / Real.log 2) *
            (scale ^ (1 / 8 : ℝ) * scale ^ (1 / 8 : ℝ) * scale ^ (1 / 2 : ℝ) *
              Real.log scale ^ (saving + 1)) := by rw [Real.rpow_add_one hlog.ne']; ring
        _ ≤ cost * (12 / Real.log 2) *
            (scale ^ (1 / 8 : ℝ) * scale ^ (1 / 8 : ℝ) * scale ^ (1 / 2 : ℝ) *
              scale ^ (1 / 4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hscale scale ((le_max_right _ _).trans hs)) (by positivity)) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
          norm_num

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

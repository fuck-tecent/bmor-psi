import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleDiscriminant

open Filter Finset

namespace KcShiftTuple

/-- The number of bad primes is at most (log log Q)^2 for all tuples in
a fixed polylogarithmic box. -/
theorem discriminant_factor_scale (r : ℕ) {N : ℤ} (hN : N ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ Q : ℝ in atTop, ∀ a : Fin r → ℕ, Function.Injective a →
      (∀ i, 0 < a i ∧ (a i : ℝ) ≤ (Real.log Q)^b) →
      ((tupleDiscriminant N a).primeFactors.card : ℝ) ≤ (Real.log (Real.log Q))^2 := by
  let k := 1+r+r*r
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (N.natAbs : ℝ))),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop ((k : ℝ)*(b+1)/Real.log 2))]
    with Q hL hll
  intro a hi ha
  let L := Real.log Q
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left (2:ℝ) N.natAbs]
  have hL0 := zero_lt_one.trans_le hL1
  have hLN : (N.natAbs : ℝ) ≤ L := (le_max_right _ _).trans hL
  have hLb : L ≤ L^(b+1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1:ℝ) ≤ b+1 by linarith)
  let H := ⌊L^(b+1)⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using hL1.trans hLb)
  let d := tupleDiscriminant N a
  have hd := discriminant_pos hN (fun i => (ha i).1) hi
  have hdH := discriminant_le hH (Nat.le_floor (hLN.trans hLb)) (fun i => Nat.le_floor ((ha i).2.trans
    (Real.rpow_le_rpow_of_exponent_le hL1 (show b ≤ b+1 by linarith))))
  have hprod : 2^d.primeFactors.card ≤ d := calc
    _ = ∏ _p ∈ d.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have hbound : (2 : ℝ)^d.primeFactors.card ≤ (L^(b+1))^k := calc
    _ ≤ (H : ℝ)^k := by exact_mod_cast hprod.trans hdH
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow,Real.log_pow,Real.log_rpow hL0] at hlog
  change (k : ℝ)*(b+1)/Real.log 2 ≤ Real.log L at hll
  have hcard : (d.primeFactors.card : ℝ) ≤ ((k : ℝ)*(b+1)/Real.log 2) * Real.log L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith only [hlog]
  change (d.primeFactors.card : ℝ) ≤ (Real.log L)^2
  exact hcard.trans ((mul_le_mul_of_nonneg_right hll (Real.log_nonneg hL1)).trans_eq (sq _).symm)

end KcShiftTuple

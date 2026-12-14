import Conjectures.Goldbach.PythagoreanShiftCubicMass.Defs

open Finset Filter
namespace ShiftCube

/- A nonzero bad value forces k ≤ N already from its first difference.
   For a zero value the set of prime factors is empty. -/
private theorem prime_count_pow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    2 ^ (badValue N k).primeFactors.card ≤ N ^ 4 := by
  by_cases hz : badValue N k = 0
  · simpa only [hz, Nat.primeFactors_zero, card_empty, pow_zero] using
      (one_le_pow₀ hN : 1 ≤ N ^ 4)
  have hk : k ≤ N := by
    by_contra! h
    have h1 : 1 ≤ k := hN.trans h.le
    have h2 : k ≤ k^2 := le_self_pow₀ h1 (by decide)
    have hs : N - 18*k^2 = 0 := by omega
    exact hz (by simp [badValue, hs])
  calc
    _ = ∏ _p ∈ (badValue N k).primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ (badValue N k).primeFactors, p :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ badValue N k := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)
    _ ≤ N*N*N*N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.sub_le _ _))
        (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = N^4 := by ring

private theorem sum_bound {N k : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ Real.log (N:ℝ))
    {s : Finset ℕ} (hs : s ⊆ (badValue N k).primeFactors)
    (hp : ∀ p ∈ s, ⌊(Real.log (N:ℝ)) ^ (5/2:ℝ)⌋₊ < p) :
    (∑ p ∈ s, 10 / (p:ℝ)) ≤ 40 / Real.log 2 := by
  have hpow : (2:ℝ) ^ s.card ≤ (N:ℝ) ^ 4 := by
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (card_le_card hs)).trans
      (prime_count_pow hN k)
  have hcard : (s.card:ℝ) * Real.log 2 ≤ 4 * Real.log (N:ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow
  have hl0 := zero_lt_one.trans_le hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut : Real.log (N:ℝ) ≤ (Real.log (N:ℝ)) ^ (5/2:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ) ≤ 5/2)
  calc
    _ ≤ ∑ _p ∈ s, 10 / Real.log (N:ℝ) := by
      refine sum_le_sum fun p hps => div_le_div_of_nonneg_left (by norm_num) hl0 ?_
      exact hcut.trans ((Nat.floor_lt (hl0.le.trans hcut)).mp (hp p hps)).le
    _ = (s.card:ℝ) * (10 / Real.log (N:ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hl0 hl2]
      linarith only [hcard]

/-- The large primes have a uniformly bounded Euler product. -/
theorem large_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ shifts N,
    (∏ p ∈ (bad N k).filter (fun p => ⌊(Real.log (N:ℝ)) ^ (5 / 2 : ℝ)⌋₊ < p),
      (1 + 10 / (p:ℝ))) ^ 3 ≤ C := by
  refine ⟨Real.exp (40 / Real.log 2) ^ 3, by positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1)] with N hN hl
  intro k _hk
  let s := (bad N k).filter (fun p => ⌊(Real.log (N:ℝ)) ^ (5 / 2 : ℝ)⌋₊ < p)
  have hs : s ⊆ (badValue N k).primeFactors :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hb := sum_bound hN hl hs (fun _ hp => (mem_filter.mp hp).2)
  apply pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) _ 3
  exact (Real.prod_one_add_le_exp_sum s (f := fun p => 10 / (p:ℝ))
    (fun _ => by positivity)).trans (Real.exp_le_exp.mpr hb)

end ShiftCube

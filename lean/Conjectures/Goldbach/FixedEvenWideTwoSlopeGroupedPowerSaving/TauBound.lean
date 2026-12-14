import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

open Finset Filter

namespace Slope

theorem dy_pos {Y : ℝ} {n : ℕ} (h : n ∈ dy Y) : 0 < n :=
  (mem_Icc.mp (mem_filter.mp h).1).1

theorem dy_lower {Y : ℝ} {n : ℕ} (h : n ∈ dy Y) : Y < (n : ℝ) :=
  (mem_filter.mp h).2

theorem dy_upper {Y : ℝ} {n : ℕ} (h : n ∈ dy Y) : (n : ℝ) ≤ 2 * Y :=
  (Nat.le_floor_iff' (dy_pos h).ne').mp (mem_Icc.mp (mem_filter.mp h).1).2

theorem dy_card {Y : ℝ} (h : 0 ≤ Y) : ((dy Y).card : ℝ) ≤ 2 * Y := by
  refine le_trans (Nat.cast_le.mpr ?_) (Nat.floor_le (show 0 ≤ 2 * Y by positivity))
  unfold dy
  exact (card_filter_le _ _).trans (by simp)

/- The split at small primes follows the idea of
AlpogeAquilaCutoffGap.card_divisors_le_const_rpow in
Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers.
Working with a fixed integral power of the divisor count suffices here. -/
private theorem tau_power (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ k ≤ B * n := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1 : ℝ) < 2 by norm_num)).bddAbove_range
  let A := max 1 (2 * C)
  have hA : 1 ≤ A := le_max_left _ _
  have hterm (p e : ℕ) (hp : 2 ≤ p) :
      (((e + 1 : ℕ) : ℝ) ^ k) ≤ (if p < 2 ^ k then A else 1) * (p : ℝ) ^ e := by
    split
    · have hv : (((e + 1 : ℕ) : ℝ) ^ k) / 2 ^ (e + 1) ≤ C :=
        hC (Set.mem_range_self (e + 1))
      calc
        _ ≤ C * 2 ^ (e + 1) := (div_le_iff₀ (by positivity)).mp hv
        _ = (2 * C) * 2 ^ e := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) e)
          (by positivity) (zero_le_one.trans hA)
    · next h =>
      rw [one_mul]
      have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
      have hpow := Nat.pow_le_pow_left he k
      rw [pow_right_comm] at hpow
      exact_mod_cast (hpow.trans (Nat.pow_le_pow_left (le_of_not_gt h) e))
  refine ⟨A ^ (2 ^ k : ℕ), one_le_pow₀ hA, ?_⟩
  intro n hn
  have hfac : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ k then A else 1) * (p : ℝ) ^ n.factorization p :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hterm p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, hfac, ← Finset.prod_filter, prod_const]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      apply pow_le_pow_right₀ hA
      exact (card_le_card (t := range (2 ^ k)) (fun _ hp =>
        mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)

private theorem tau_eventually_aux (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X ^ k → (m.divisors.card : ℝ) ≤ X := by
  obtain ⟨B, hB, hb⟩ := tau_power (k + 1)
  filter_upwards [eventually_ge_atTop B] with X hX
  intro m hm hmx
  have hx := zero_le_one.trans (hB.trans hX)
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) hx
  exact (hb m hm).trans ((mul_le_mul hX hmx (Nat.cast_nonneg m) hx).trans_eq
    (pow_succ' X k).symm)

theorem tau_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X ^ 200000 → (m.divisors.card : ℝ) ≤ X :=
  tau_eventually_aux 200000

end Slope

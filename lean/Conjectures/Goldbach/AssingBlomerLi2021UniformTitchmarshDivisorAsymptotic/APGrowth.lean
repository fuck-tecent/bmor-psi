import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APDefs

/-! Bounds for small factors. The divisor estimate adapts
FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound and its small-prime split
from AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers. -/

open Finset Filter
namespace TDAP

theorem tendsto_L : Tendsto L atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0000000001)).comp
    tendsto_natCast_atTop_atTop

theorem one_le_L {x : ℕ} (hx : 1 ≤ x) : 1 ≤ L x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem l_pow (x k : ℕ) : L x ^ k = (x:ℝ) ^ ((0.0000000001:ℝ)*k) := by
  rw [L, Real.rpow_mul_natCast (by positivity)]

theorem log_small (k : ℕ) : ∀ᶠ x : ℕ in atTop, Real.log x ^ k ≤ L x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ)
    (by norm_num : (0:ℝ) < 0.0000000001)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1)] with x hx
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hx
  exact (le_abs_self _).trans hx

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

theorem l_pow_big (x n : ℕ) : L x ^ (10000000000 * n) = (x:ℝ)^n := by
  rw [l_pow, Nat.cast_mul, show 0.0000000001 * (((10000000000:ℕ):ℝ) * n) = (n:ℝ) by
    norm_num
    ring, Real.rpow_natCast]

theorem tau_at (k : ℕ) : ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, n ≤ x^k →
    (n.divisors.card : ℝ) ≤ L x := by
  filter_upwards [tendsto_L.eventually (tau_eventually_aux (10000000000 * k))] with x hx
  intro n hn
  rcases n.eq_zero_or_pos with h|h
  · simp [h, L, Real.rpow_nonneg]
  apply hx n h
  rw [l_pow_big]
  exact_mod_cast hn

theorem tau_small : ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, n ≤ x^10 →
    (n.divisors.card : ℝ) ≤ L x := tau_at 10

theorem phi_small : ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, n ≤ x^10 →
    (n:ℝ) ≤ L x * n.totient := by
  filter_upwards [tau_small] with x hx
  intro n hn
  have ht : n ≤ n.divisors.card * n.totient := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr h) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const, smul_eq_mul]
  exact le_trans (by exact_mod_cast ht : (n:ℝ) ≤ n.divisors.card * (n.totient : ℝ))
    (mul_le_mul_of_nonneg_right (hx n hn) (by positivity))

end TDAP

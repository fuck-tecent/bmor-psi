import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.LocalPrime
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic

/-!
A product bounding both the reciprocal of the full singular product
and the absolute half-moment of its terms. The only loss depending on
the target n comes from its distinct prime divisors.
-/
namespace HLi

open Finset Filter
open scoped Classical Topology
noncomputable section

def buffer (p n : ℕ) : ℝ := 1 + 2 * Real.sqrt p * |term p n|

theorem buffer_ge (p n : ℕ) : 1 ≤ buffer p n :=
  le_add_of_nonneg_right (by positivity)

theorem buffer_pair {p n : ℕ} (hp : p.Prime) (hn : Odd n) (h3 : n % 3 ≠ 2) :
    1 ≤ (1 + term p n) * buffer p n := by
  have hb := (term_prime_bounds hp hn h3).1
  have hs : 1 ≤ Real.sqrt (p:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have he : 1 + 2 * |term p n| ≤ buffer p n := by
    unfold buffer
    gcongr
    exact le_mul_of_one_le_right (by norm_num) hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith only [hb] : 0 ≤ 1 + term p n))
  nlinarith only [abs_nonneg (term p n), neg_le_abs (term p n),
    mul_nonneg (by linarith only [hb] : 0 ≤ 1 + 2 * term p n) (abs_nonneg (term p n))]

private def decay (p : ℕ) : ℝ := 200 * (p:ℝ) ^ (-(3/2) : ℝ)

private lemma decay_sum : Summable decay :=
  (Real.summable_nat_rpow.mpr (show (-(3/2) : ℝ) < -1 by norm_num)).mul_left 200

private theorem buffer_le {p n : ℕ} (hp : p.Prime) (hn : Odd n) (h3 : n % 3 ≠ 2) :
    buffer p n ≤ Real.exp (decay p) * (if p ∣ n then (64:ℝ) else 1) := by
  obtain ⟨_, h, h'⟩ := term_prime_bounds hp hn h3
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hpp : 0 < (p:ℝ) := by linarith only [hp1]
  unfold buffer
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    have he : 1 ≤ Real.exp (decay p) := Real.one_le_exp_iff.mpr (by unfold decay; positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (by norm_num) he)
    calc 1 + 2 * Real.sqrt (p:ℝ) * |term p n|
        ≤ 1 + 2 * (p:ℝ) * (20 / (p:ℝ)) := by
            gcongr
            · exact Real.sqrt_le_self_iff.mpr (Or.inr hp1)
      _ ≤ 64 := by field_simp; linarith
  · rw [ite_eq_right hd, mul_one]
    refine le_trans ?_ (Real.add_one_le_exp (decay p))
    rw [add_comm (1:ℝ)]
    refine add_le_add_left ?_ _
    calc
      _ ≤ 2 * Real.sqrt (p:ℝ) * (100 / (p:ℝ)^2) := by gcongr; exact h' hd
      _ = decay p := by
        have hh : (p:ℝ)^(-(3/2):ℝ) = Real.sqrt (p:ℝ) / (p:ℝ)^2 := by
          rw [show (-(3/2):ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub hpp,
            ← Real.sqrt_eq_rpow, Real.rpow_two]
        rw [decay, hh]
        ring

private theorem factors_le {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (if p ∣ n then (64:ℝ) else 1) ≤ (n.divisors.card : ℝ)^6 := by
  have hn0 : n ≠ 0 := by omega
  have hc : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hd : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn0
    rw [hd, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hsub : S.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hs, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hs, hd, hn0⟩
  rw [← prod_filter, prod_const, hc, ← prod_pow]
  calc
    _ ≤ (64 : ℝ)^n.primeFactors.card := pow_le_pow_right₀ (by norm_num) (card_le_card hsub)
    _ = ∏ _p ∈ n.primeFactors, (64:ℝ) := (prod_const _).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
      have hh : 0 < n.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 : (2 : ℝ) ≤ (n.factorization p : ℝ) + 1 := by
        exact_mod_cast (show 2 ≤ n.factorization p + 1 by omega)
      simpa only [show (2 : ℝ)^6 = 64 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 6

private theorem prod_buffer_bound {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) (h3 : n % 3 ≠ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, buffer p n) ≤ Real.exp (∑' p, decay p) * (n.divisors.card : ℝ)^6 := by
  refine (prod_le_prod₀ (fun p _ => zero_le_one.trans (buffer_ge p n))
    (fun p hp => buffer_le (hS p hp) ho h3)).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum]
  have he := decay_sum.sum_le_tsum S (fun p _ => by unfold decay; positivity)
  exact mul_le_mul (Real.exp_le_exp.mpr he) (factors_le hn S hS)
    (prod_nonneg (fun p _ => by split <;> norm_num)) (Real.exp_pos _).le

theorem prod_buffer_small :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ t^1024 → Odd n → n % 3 ≠ 2 →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∏ p ∈ S, buffer p n) ≤ (t:ℝ)/2 := by
  obtain ⟨C, hC, hdiv⟩ :=
    Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.card_divisors_le_rpow
      (1/12288 : ℝ) (by norm_num)
  let K := Real.exp (∑' p, decay p) * C^6
  have ha : Tendsto (fun t : ℕ => Real.sqrt (t:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (eventually_ge_atTop (2*K)), eventually_ge_atTop 1]
    with t hlarge ht n hn hnt ho h3 S hS
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hcast : (n:ℝ) ≤ (t:ℝ)^1024 := by exact_mod_cast hnt
  have hd : (n.divisors.card:ℝ) ≤ C * ((t:ℝ)^1024) ^ (1/12288 : ℝ) :=
    (hdiv n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by norm_num)) hC.le)
  have he : (((t:ℝ)^1024) ^ (1/12288 : ℝ)) ^ 6 = Real.sqrt (t:ℝ) := by
    rw [← Real.rpow_natCast (t:ℝ) 1024, ← Real.rpow_mul ht0.le,
      ← Real.rpow_natCast _ 6, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  refine (prod_buffer_bound hn ho h3 S hS).trans ?_
  calc
    _ ≤ Real.exp (∑' p, decay p) * (C * ((t:ℝ)^1024) ^ (1/12288 : ℝ)) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 6) (Real.exp_pos _).le
    _ = K * Real.sqrt (t:ℝ) := by rw [mul_pow, he, ← mul_assoc]
    _ ≤ (t:ℝ) / 2 := by
      nlinarith only [Real.sq_sqrt ht0.le, mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg (t:ℝ))]

end
end HLi

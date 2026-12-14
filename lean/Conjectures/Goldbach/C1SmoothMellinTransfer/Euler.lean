import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Rows

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def powAF (a : ℝ) (ha : a ≤ 1/2) : ArithmeticFunction ℝ where
  toFun n := (n:ℝ)^(a-1)
  map_zero' := by rw [Nat.cast_zero,Real.zero_rpow (by linarith)]

lemma powAF_mult (a : ℝ) (ha : a ≤ 1/2) : (powAF a ha).IsMultiplicative := by
  constructor
  · change (↑(1:ℕ):ℝ)^(a-1) = 1
    rw [Nat.cast_one,Real.one_rpow]
  · intro p q _
    change (↑(p*q):ℝ)^(a-1) = (p:ℝ)^(a-1)*(q:ℝ)^(a-1)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

lemma geom_bd {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 3/4) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ exp (4*r) := by
  refine LE.le.trans ?_ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-r)
  rw [geom_sum_mul_neg]
  nlinarith only [mul_le_mul_of_nonneg_left hr h0,pow_nonneg h0 n]

lemma prime_pow_small {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : a ≤ 1/2) :
    (p:ℝ)^(a-1) ≤ 3/4 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p)
    (show a-1 ≤ -(1/2) by linarith)).trans ?_
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← one_div,div_le_iff₀ (by positivity)]
  have h3 : (4/3:ℝ) ≤ √(p:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

lemma local_euler (p : ℕ) (hp : p.Prime) (k : ℕ) {a : ℝ} (ha : a ≤ 1/2) :
    ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)*powAF a ha) (p^k) ≤
      exp (4*((p:ℝ)^(a-1))) := by
  rw [coe_zeta_mul_apply,Nat.divisors_prime_pow hp,Finset.sum_map]
  refine LE.le.trans (le_of_eq ?_) (geom_bd (by positivity) (prime_pow_small hp ha) (k+1))
  apply Finset.sum_congr rfl
  intro i _
  change (↑(p^i):ℝ)^(a-1) = ((p:ℝ)^(a-1))^i
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by positivity)]

lemma euler_bound (hN : 0 < N) {a : ℝ} (ha : a ≤ 1/2) :
    ∑ d ∈ N.divisors, (d:ℝ)^(a-1) ≤ exp (4*∑ p ∈ N.primeFactors, (p:ℝ)^(a-1)) := by
  have hf := isMultiplicative_zeta.natCast.mul (powAF_mult a ha)
  change N.divisors.sum (powAF a ha) ≤ _
  rw [← coe_zeta_mul_apply,hf.multiplicative_factorization _ hN.ne',
    Finsupp.prod,Nat.support_factorization,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ (fun p hp => local_euler p (Nat.mem_primeFactors.mp hp).1 _ ha)
  intro p _
  rw [coe_zeta_mul_apply]
  exact Finset.sum_nonneg fun i _ => show 0 ≤ (i:ℝ)^(a-1) by positivity

end SmoothCOne

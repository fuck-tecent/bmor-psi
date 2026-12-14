import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

/- Adapted from AnalyticNumberTheory.ExponentialSums.LinearAndWeyl, lixiang90 and contributors, Apache 2.0. -/
noncomputable section

open Complex Finset Polynomial
open scoped BigOperators

namespace AnalyticNumberTheory.ExponentialSums

section AdditiveCharacterAndDistance

def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)

@[simp]
theorem e_zero : e 0 = 1 := by
  simp [e]

theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  simp only [e, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem e_neg (α : ℝ) : e (-α) = (e α)⁻¹ := by
  simp only [e, Complex.ofReal_neg]
  rw [← Complex.exp_neg]
  congr 1
  ring

@[simp]
theorem e_intCast (n : ℤ) : e (n : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have h : 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

@[simp]
theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  simpa only [Int.cast_natCast] using e_intCast (n : ℤ)

@[simp]
theorem e_add_one (α : ℝ) : e (α + 1) = e α := by
  rw [e_add, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, e_intCast, mul_one]

@[simp]
theorem e_add_int (α : ℝ) (n : ℤ) : e (α + n) = e α := by
  rw [e_add, e_intCast, mul_one]

@[simp]
theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

def distToInt (α : ℝ) : ℝ :=
  |α - round α|

theorem distToInt_le_abs_sub_int (α : ℝ) (n : ℤ) : distToInt α ≤ |α - n| :=
  round_le α n

@[simp]
theorem distToInt_add_int (α : ℝ) (n : ℤ) : distToInt (α + n) = distToInt α := by
  simp only [distToInt, round_add_intCast, Int.cast_add]
  ring_nf

@[simp]
theorem distToInt_add_one (α : ℝ) : distToInt (α + 1) = distToInt α := by
  simpa only [Int.cast_one] using distToInt_add_int α 1

@[simp]
theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  apply le_antisymm
  · calc distToInt (-α) ≤ |-α - (-round α : ℤ)| := distToInt_le_abs_sub_int (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = distToInt α := abs_neg _
  · calc distToInt α ≤ |α - (-round (-α) : ℤ)| := distToInt_le_abs_sub_int α (-round (-α))
      _ = |-(-α - round (-α))| := by push_cast; ring_nf
      _ = distToInt (-α) := abs_neg _

end AdditiveCharacterAndDistance

section LinearExponentialSums

def linearExpBound (Y θ : ℝ) : ℝ :=
  if distToInt θ = 0 then Y else min Y (1 / (2 * distToInt θ))

@[simp]
theorem linearExpBound_neg (Y θ : ℝ) : linearExpBound Y (-θ) = linearExpBound Y θ := by
  simp [linearExpBound, distToInt_neg]

end LinearExponentialSums

section DivisorBounds

theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let L : ℝ := 1 + 1 / (ε * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 1 ≤ L := by
    have : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  let K : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
  let C : ℝ := L ^ K
  refine ⟨C, pow_pos (lt_of_lt_of_le zero_lt_one hL) K, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [← h1]
    simp [Nat.cast_prod]
  have hrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [hn_prod]
    induction n.primeFactors using Finset.induction with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps, Real.mul_rpow (by positivity)
        (Finset.prod_nonneg fun _ _ => by positivity), ih]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / ((p : ℝ) ^ (n.factorization p)) ^ ε ≤
        if p ≤ K then L else 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    let a := n.factorization p
    have hpow_ge : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ ((p : ℝ) ^ a) ^ ε := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hp2 (by positivity)
    split_ifs with hpK
    · have h2exp : (a : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
        have hlin := Real.add_one_le_exp ((a : ℝ) * ε * Real.log 2)
        have hdef : (2 : ℝ) ^ ((a : ℝ) * ε) = Real.exp (((a : ℝ) * ε) * Real.log 2) := by
          rw [Real.rpow_def_of_pos two_pos]
          ring_nf
        rw [hdef]
        linarith
      have h1_le : 1 ≤ (2 : ℝ) ^ ((a : ℝ) * ε) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hnum : (a : ℝ) + 1 ≤ L * (2 : ℝ) ^ ((a : ℝ) * ε) := by
        have ha_le : (a : ℝ) ≤ (1 / (ε * Real.log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hlog2)]
          linarith
        dsimp only [L]
        nlinarith [h1_le, ha_le]
      rw [div_le_iff₀ (by positivity)]
      calc (a : ℝ) + 1 ≤ L * (2 : ℝ) ^ ((a : ℝ) * ε) := hnum
        _ ≤ L * ((p : ℝ) ^ a) ^ ε := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    · have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
        by_contra hle
        exact hpK (Nat.le_floor (not_lt.mp hle))
      have hp_rpow : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_gt.le hε.le
      have hp_pow : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ a) ^ ε := by
        rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul (by positivity),
          mul_comm (a : ℝ) ε, Real.rpow_mul (by positivity), Real.rpow_natCast]
        exact pow_le_pow_left₀ zero_le_two hp_rpow a
      have ha2 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
        exact_mod_cast (by
          clear * - a
          induction a with
          | zero => simp
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm
            · simp
            · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              have : m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
              simpa [pow_succ, mul_two] using this : a + 1 ≤ 2 ^ a)
      rw [div_le_one (by positivity)]
      exact ha2.trans hp_pow
  have hprod_div :
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε ≤
        ∏ p ∈ n.primeFactors, (if p ≤ K then L else 1) := by
    rw [hcard, hrpow, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => hfactor p hp)
  have hprod_bound :
      ∏ p ∈ n.primeFactors, (if p ≤ K then L else 1) ≤ C := by
    have hsplit :
        ∏ p ∈ n.primeFactors, (if p ≤ K then L else 1) =
          ∏ _p ∈ n.primeFactors.filter (· ≤ K), L := by
      rw [Finset.prod_filter]
    rw [hsplit, Finset.prod_const]
    have hcard_le : (n.primeFactors.filter (· ≤ K)).card ≤ K := by
      have hsub : n.primeFactors.filter (· ≤ K) ⊆ Finset.Icc 1 K := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1.pos, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    exact pow_le_pow_right₀ hL hcard_le
  rw [div_le_iff₀ (by positivity)] at hprod_div
  exact hprod_div.trans (mul_le_mul_of_nonneg_right hprod_bound (by positivity))

end DivisorBounds

section WeylDifferencing

def forwardDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + h) - f x

def iterForwardDiff : ∀ {k : ℕ}, (Fin k → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, _, f => f
  | _ + 1, h, f => forwardDiff (h 0) (iterForwardDiff (fun i => h i.succ) f)

def polyDiff (h : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P.comp (Polynomial.X + Polynomial.C h) - P

def iterPolyDiff : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ[X] → ℝ[X]
  | 0, _, P => P
  | _ + 1, h, P => polyDiff (h 0) (iterPolyDiff (fun i => h i.succ) P)

@[simp]
theorem eval_polyDiff (h : ℝ) (P : ℝ[X]) (x : ℝ) :
    (polyDiff h P).eval x = forwardDiff h (fun t => P.eval t) x := by
  simp [polyDiff, forwardDiff, Polynomial.eval_comp]

@[simp]
theorem eval_iterPolyDiff : ∀ {k : ℕ} (h : Fin k → ℝ) (P : ℝ[X]) (x : ℝ),
    (iterPolyDiff h P).eval x = iterForwardDiff h (fun t => P.eval t) x
  | 0, _, P, x => rfl
  | k + 1, h, P, x => by
    simp only [iterPolyDiff, iterForwardDiff, eval_polyDiff, forwardDiff]
    rw [eval_iterPolyDiff (fun i => h i.succ) P (x + h 0),
      eval_iterPolyDiff (fun i => h i.succ) P x]

end WeylDifferencing

section WeylInequality

end WeylInequality

end AnalyticNumberTheory.ExponentialSums

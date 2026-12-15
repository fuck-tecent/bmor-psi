import Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Counting

/-
SPDX-License-Identifier: Apache-2.0
Expand the A298826 Möbius matrix using the formal complete-period CRT count.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826Crt

private theorem sum_indicator_eq_card_solSet (e f n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n,
      (if e ∣ j then (1 : ℤ) else 0) *
        (if f ∣ j + 2 then (1 : ℤ) else 0)) =
    ((solSet e f 2 n).card : ℤ) := by
  have hterm : ∀ j : ℕ,
      (if e ∣ j then (1 : ℤ) else 0) *
        (if f ∣ j + 2 then (1 : ℤ) else 0) =
      if e ∣ j ∧ f ∣ j + 2 then (1 : ℤ) else 0 := by
    intro j
    by_cases h1 : e ∣ j <;> by_cases h2 : f ∣ j + 2 <;> simp [h1, h2]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  change (∑ j ∈ solSet e f 2 n, (1 : ℤ)) = ((solSet e f 2 n).card : ℤ)
  simp

private theorem weight_mul_card_solSet_eq {n e f : ℕ}
    (he : 0 < e) (hf : 0 < f) (hL : Nat.lcm e f ∣ n) :
    ((ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      ((ArithmeticFunction.moebius f : ℤ) * (f : ℤ)) *
      ((solSet e f 2 n).card : ℤ) =
    (n : ℤ) *
      (((ArithmeticFunction.moebius e : ℤ) *
        (ArithmeticFunction.moebius f : ℤ)) *
        (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0)) := by
  rw [card_solSet e f 2 n he hf hL]
  by_cases h : e.gcd f ∣ 2
  · simp only [if_pos h]
    have hprod : (e : ℤ) * (f : ℤ) =
        ((e.gcd f : ℕ) : ℤ) * (Nat.lcm e f : ℤ) := by
      exact_mod_cast (Nat.gcd_mul_lcm e f).symm
    have hn_nat : Nat.lcm e f * (n / Nat.lcm e f) = n :=
      (Nat.mul_comm (Nat.lcm e f) (n / Nat.lcm e f)).trans
        (Nat.div_mul_cancel hL)
    have hn : (Nat.lcm e f : ℤ) * ((n / Nat.lcm e f : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast hn_nat
    calc
      ((ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
          ((ArithmeticFunction.moebius f : ℤ) * (f : ℤ)) *
          ((n / Nat.lcm e f : ℕ) : ℤ)
        = (ArithmeticFunction.moebius e : ℤ) *
            (ArithmeticFunction.moebius f : ℤ) *
            ((e : ℤ) * (f : ℤ)) *
            ((n / Nat.lcm e f : ℕ) : ℤ) := by ring
      _ = (ArithmeticFunction.moebius e : ℤ) *
            (ArithmeticFunction.moebius f : ℤ) *
            (((e.gcd f : ℕ) : ℤ) * (Nat.lcm e f : ℤ)) *
            ((n / Nat.lcm e f : ℕ) : ℤ) := by rw [hprod]
      _ = (ArithmeticFunction.moebius e : ℤ) *
            (ArithmeticFunction.moebius f : ℤ) *
            ((e.gcd f : ℕ) : ℤ) *
            ((Nat.lcm e f : ℤ) * ((n / Nat.lcm e f : ℕ) : ℤ)) := by ring
      _ = (ArithmeticFunction.moebius e : ℤ) *
            (ArithmeticFunction.moebius f : ℤ) *
            ((e.gcd f : ℕ) : ℤ) * (n : ℤ) := by rw [hn]
      _ = (n : ℤ) *
            (((ArithmeticFunction.moebius e : ℤ) *
              (ArithmeticFunction.moebius f : ℤ)) *
              ((e.gcd f : ℕ) : ℤ)) := by ring
  · simp [h]

private theorem lcm_dvd_of_divisor_mem {n d e f : ℕ}
    (hd : d ∈ n.divisors) (he : e ∈ d.divisors)
    (hf : f ∈ (n / d).divisors) : Nat.lcm e f ∣ n := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hed : e ∣ d := (Nat.mem_divisors.mp he).1
  have hfd : f ∣ n / d := (Nat.mem_divisors.mp hf).1
  have hquot : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hdvd).symm⟩
  exact Nat.lcm_dvd (hed.trans hdvd) (hfd.trans hquot)

private theorem row_sum_expand (n d : ℕ) :
    (∑ j ∈ Finset.Icc 1 n,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
      ((ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
        ((ArithmeticFunction.moebius f : ℤ) * (f : ℤ)) *
        ((solSet e f 2 n).card : ℤ) := by
  simp_rw [Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hterm : ∀ j : ℕ,
      (if e ∣ j then (ArithmeticFunction.moebius e : ℤ) * (e : ℤ) else 0) *
        (if f ∣ j + 2 then
          (ArithmeticFunction.moebius f : ℤ) * (f : ℤ) else 0) =
      (((ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
        ((ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) *
        ((if e ∣ j then (1 : ℤ) else 0) *
          (if f ∣ j + 2 then (1 : ℤ) else 0)) := by
    intro j
    by_cases h1 : e ∣ j <;> by_cases h2 : f ∣ j + 2 <;> simp [h1, h2]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [sum_indicator_eq_card_solSet]

private theorem row_sum_eq (n d : ℕ) (hd : d ∈ n.divisors) :
    (∑ j ∈ Finset.Icc 1 n,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (n : ℤ) * ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
      ((ArithmeticFunction.moebius e : ℤ) *
        (ArithmeticFunction.moebius f : ℤ)) *
        (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0) := by
  rw [row_sum_expand]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  exact weight_mul_card_solSet_eq
    (Nat.pos_of_mem_divisors he)
    (Nat.pos_of_mem_divisors hf)
    (lcm_dvd_of_divisor_mem hd he hf)

theorem a298826_matrix_crt (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (n : ℤ) * ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
      ((ArithmeticFunction.moebius e : ℤ) *
        (ArithmeticFunction.moebius f : ℤ)) *
        (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun d hd => row_sum_eq n d hd).trans ?_
  rw [← Finset.mul_sum]

end Conjectures.EmberEdisonNumberTheory.OeisA298826Crt

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Arithmetic.MertensTheorem

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Selberg.SelbergUpperBound (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.SelbergUpperBound

open Real Finset
open MathlibNt.SieveTheory.MertensTheorem

open scoped Classical
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

noncomputable def divisorWeight (A : ℝ) : ArithmeticFunction ℝ where
  toFun d := (A : ℝ) ^ d.primeFactors.card / Nat.totient d
  map_zero' := by simp [Nat.totient_zero]

private lemma divisorWeight_multiplicative (A : ℝ) : (divisorWeight A).IsMultiplicative := by
  constructor
  · simp [divisorWeight]
  · intro m n hmn
    change A ^ (m * n).primeFactors.card / (Nat.totient (m * n) : ℝ) =
      (A ^ m.primeFactors.card / (Nat.totient m : ℝ)) *
        (A ^ n.primeFactors.card / (Nat.totient n : ℝ))
    rw [Nat.Coprime.primeFactors_mul hmn,
      Finset.card_union_of_disjoint hmn.disjoint_primeFactors,
      Nat.totient_mul hmn, Nat.cast_mul, pow_add, div_mul_div_comm]

noncomputable def chenDivisorWeight (A : ℝ) : ArithmeticFunction ℝ where
  toFun d := A ^ (d.primeFactors.card : ℕ) / Nat.totient d
  map_zero' := by simp [Nat.totient_zero]

private lemma chenDivisorWeight_isMultiplicative (A : ℝ) :
    (chenDivisorWeight A).IsMultiplicative :=
  divisorWeight_multiplicative A

theorem divisor_sum_bound_squarefree (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ n y : ℕ, 1 ≤ n →
      Squarefree n →
      (∀ p : ℕ, p.Prime → p ∣ n → p ≤ y) →
      3 ≤ y →
      (n.divisors).sum (fun d =>
        (A : ℝ) ^ (d.primeFactors.card : ℕ) / Nat.totient d) ≤
      C * (log y) ^ A := by
  obtain ⟨C0, hC00, hC0⟩ := MertensTheorem.prime_inv_pminus1_bound
  refine ⟨exp (A * C0), ?_⟩
  intro n y hn hsq hle hy
  have hlogy : 0 < log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))

  have hprod := (chenDivisorWeight_isMultiplicative A).prodPrimeFactors_one_add_of_squarefree hsq
  have hfp : ∀ p ∈ n.primeFactors, chenDivisorWeight A p = A / ((p : ℝ) - 1) := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    unfold chenDivisorWeight
    change A ^ p.primeFactors.card / ↑p.totient = A / (↑p - 1)
    have hω : p.primeFactors.card = 1 := by
      have hpf : p.primeFactors = {p} := by
        ext q
        constructor
        · intro hq
          have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqd : q ∣ p := Nat.dvd_of_mem_primeFactors hq
          rcases hp'.eq_one_or_self_of_dvd q hqd with hq1 | hqp
          · exact absurd hq1 hqP.ne_one
          · simp [hqp]
        · intro hq
          simp at hq
          subst hq
          simp [hp']
      rw [hpf]
      simp
    have hφ : Nat.totient p = p - 1 := Nat.totient_prime hp'
    rw [hω, hφ]
    have hcast : (↑(p - 1) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by exact hp'.one_lt.le : 1 ≤ p))
    rw [hcast]
    simp
  have hsum_eq : (n.divisors).sum (fun d =>
        A ^ (d.primeFactors.card : ℕ) / Nat.totient d) =
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p) := by
    change (n.divisors).sum (fun d => chenDivisorWeight A d) =
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p)
    rw [← hprod]

  have hprod_le : n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p) ≤
      exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) := by
    calc
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p)
          ≤ n.primeFactors.prod (fun p => exp (A * (1 / ((p : ℝ) - 1)))) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              have hnonneg : 0 ≤ chenDivisorWeight A p := by
                unfold chenDivisorWeight
                exact div_nonneg (pow_nonneg (le_of_lt hA) _) (Nat.cast_nonneg _)
              linarith
            · intro p hp
              have hfp' : chenDivisorWeight A p = A / ((p : ℝ) - 1) := hfp p hp
              rw [hfp']
              have harg : A * (1 / ((p : ℝ) - 1)) = A / ((p : ℝ) - 1) := by
                rw [mul_one_div]
              rw [harg, add_comm]
              exact Real.add_one_le_exp (A / ((p : ℝ) - 1))
      _ = exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) := by
            have hlin : A * (n.primeFactors.sum (fun p => 1 / ((p : ℝ) - 1))) =
                n.primeFactors.sum (fun p => A * (1 / ((p : ℝ) - 1))) := by
              rw [Finset.mul_sum]
            rw [hlin, Real.exp_sum]

  have hsum_le : (n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)) ≤
      log (log y) + C0 := by
    have hsub : n.primeFactors ⊆ ((range (y + 1)).filter Nat.Prime) := by
      intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨by simp [mem_range, hle p hp' hpd], hp'⟩
    have hle1 : (n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)) ≤
        ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _hnot => by
        have hp' : p.Prime := (mem_filter.mp hp).2
        have hpos : 0 < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
          linarith
        exact div_nonneg zero_le_one (le_of_lt hpos))
    exact le_trans hle1 (hC0 y hy)

  have hfinal : exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) ≤
      exp (A * C0) * (log y) ^ A := by
    have h1 : exp (A * (log (log y) + C0)) = exp (A * C0) * (log y) ^ A := by
      have hsplit : A * (log (log y) + C0) = A * log (log y) + A * C0 := by ring
      rw [hsplit, Real.exp_add]
      have hterm : exp (A * log (log y)) = (log y) ^ A := by
        calc exp (A * log (log y)) = exp (log (log y) * A) := by rw [mul_comm]
          _ = (exp (log (log y))) ^ A := by rw [Real.exp_mul]
          _ = (log y) ^ A := by
            rw [Real.exp_log (by linarith : 0 < log y)]
      rw [hterm]
      ring
    have hle : exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) ≤
        exp (A * (log (log y) + C0)) := by
      have hmul : A * (n.primeFactors.sum (fun p => 1 / ((p : ℝ) - 1))) ≤
          A * (log (log y) + C0) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hA)
      exact Real.exp_le_exp.mpr hmul
    rwa [h1] at hle

  have hmain : (n.divisors).sum (fun d =>
        A ^ (d.primeFactors.card : ℕ) / Nat.totient d) ≤
      exp (A * C0) * (log y) ^ A := by
    rw [hsum_eq]
    exact hprod_le.trans hfinal
  exact hmain

end MathlibNt.SieveTheory.SelbergUpperBound

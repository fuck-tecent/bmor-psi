import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.GoldbachDensity (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real

noncomputable def goldbachNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun r => 1 / ((r : ℝ) - 1))

theorem goldbachNu_apply_prime {p : ℕ} (hp : p.Prime) :
    goldbachNu p = 1 / ((p : ℝ) - 1) := by
  simp [goldbachNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp]

theorem goldbachNu_isMultiplicative : goldbachNu.IsMultiplicative := by
  exact ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem goldbachNu_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < goldbachNu p := by
  rw [goldbachNu_apply_prime hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < (p : ℝ) - 1 := by linarith
  exact one_div_pos.mpr hden

theorem goldbachNu_lt_one_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    goldbachNu p < 1 := by
  rw [goldbachNu_apply_prime hp]
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  have hden_pos : 0 < (p : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hden_pos, one_mul]
  linarith

theorem totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]

theorem goldbachNu_squarefree_eq_inv_totient {d : ℕ} (hd : Squarefree d) :
    goldbachNu d = (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hnu : goldbachNu d = ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    unfold goldbachNu
    rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  rw [hnu]
  have htot_nat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    totient_eq_prod_primeFactors_of_squarefree hd
  rw [htot_nat]
  simp_rw [Nat.cast_prod]
  simp_rw [one_div]
  rw [Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1 : ℕ) ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [Nat.cast_sub hp1]
  norm_num

end AnalyticNumberTheory.Sieve

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.Discrete.FinMulAntidiag
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.ForMathlib.IsMultiplicativeOn
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.ForMathlib.NumberTheory.ArithmeticFunction_Defs
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.ArithmeticFunction.Basic
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.ForMathlib.Data.Nat_Choose_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ArithmeticFunction.Tau (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Finset ArithmeticFunction Nat zeta

namespace ArithmeticFunction

lemma tau_apply_eq_card_finMulAntidiag {r n : ℕ} : ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n = #(r.finMulAntidiag n) := by
  induction r generalizing n with
  | zero => simp [apply_ite, ArithmeticFunction.one_apply]
  | succ r ih =>
    obtain rfl | hn := eq_or_ne n 0
    · simp
    obtain rfl | hr := eq_or_ne r 0
    · simp [apply_ite]
    rw [pow_succ, ArithmeticFunction.mul_apply, card_eq_sum_card_image (· <| .last r),
      image_finMulAntidiag_apply (by grind), sum_divisorsAntidiagonal' ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) · * ζ ·)]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_divisors] at ha
    simp_rw [finMulAntidiag_filter_apply_eq, if_pos ha.1, card_map, ih,
      zeta_apply_ne (ne_zero_of_dvd_ne_zero hn ha.1), mul_one]

theorem isMultiplicative_tau {r : ℕ} : ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)).IsMultiplicative := isMultiplicative_zeta.pow

theorem isSubmultiplicative_zeta : (ζ).IsSubmultiplicative := fun _ _ ↦ by grind [zeta_apply]

theorem isSubmultiplicative_tau (r : ℕ) : ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)).IsSubmultiplicative := isSubmultiplicative_zeta.pow

@[simp] theorem tau_prime_pow {r p a : ℕ} (hp : p.Prime) : (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) (p ^ a) = r.multichoose a := by
  rw [tau_apply_eq_card_finMulAntidiag, finMulAntidiag_prime_pow hp,
    antidiagonalTuple_eq_map_finsuppAntidiag, card_map, card_map,
    card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]

@[simp] theorem tau_prime {r p : ℕ} (hp : p.Prime) : ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) p = r := by
  rw [← pow_one p, tau_prime_pow hp, multichoose_one_right]

theorem tau₂_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : (ArithmeticFunction.zeta ^ (2 : ℕ) : ArithmeticFunction ℕ) (p ^ a) = a + 1 := by
  simp [tau_prime_pow hp]

lemma tau_sq_eq_tau_sq {n r : ℕ} (hn : Squarefree n) : (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) n ^ 2 = (ArithmeticFunction.zeta ^ (r ^ 2) : ArithmeticFunction ℕ) n := by
  rw [← isMultiplicative_tau.prod_primeFactors hn, ← isMultiplicative_tau.prod_primeFactors hn,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp ↦ by aesop

@[simp] lemma tau_eq_zero_iff {r n : ℕ} : (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) n = 0 ↔ n = 0 ∨ r = 0 ∧ n ≠ 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain rfl | hr := eq_or_ne r 0
  · simp [ArithmeticFunction.one_apply, hn]
  simp_rw [hn, hr, false_and, false_or, iff_false, ← ne_eq]
  rw [isMultiplicative_tau.multiplicative_factorization _ hn]
  aesop

theorem tau_pos {r n : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) : 0 < (ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ) n := by
  simp [Nat.pos_iff_ne_zero, hn, hr]

section LSeries

theorem LSeriesSummable_tau {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s := by
  induction r with
  | zero =>
    refine summable_of_ne_finset_zero (s := {1}) fun b hb ↦ ?_
    simp [LSeries.term_def, Finset.notMem_singleton.mp hb]
  | succ r ih =>
    refine (LSeriesSummable_congr s (g := LSeries.convolution (fun n : ℕ => ((((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) : ArithmeticFunction ℂ) n))
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) fun {n} _ ↦ ?_).mpr
      (LSeriesSummable.convolution ih (LSeriesSummable_zeta_iff.2 hs))
    rw [coe_mul, ← natCoe_mul, ← pow_succ, natCoe_apply]

lemma LSeries.delta_def : LSeries.delta = fun n ↦ if n = 1 then 1 else 0 := rfl

lemma LSeries.coe_def (f : ArithmeticFunction ℕ) : (fun n : ℕ => (f n : ℂ)) = natCoe.coe f := rfl

theorem LSeries_tau_eq_riemannZeta_pow {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s = (riemannZeta s) ^ r := by
  induction r with
  | zero => simp [ArithmeticFunction.one_apply, ← LSeries.delta_def, LSeries_delta]
  | succ r ih =>
    simp_rw [← natCoe_apply] at ih ⊢
    rw [pow_succ, natCoe_mul, ← coe_mul, LSeries_convolution' _ _, ih,
      ← LSeries.coe_def, LSeries_zeta_eq_riemannZeta hs, pow_succ]
    · exact LSeriesSummable_tau hs
    · exact LSeriesSummable_zeta_iff.2 hs

theorem LSeriesHasSum_tau_riemannZeta_pow {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s ((riemannZeta s) ^ r) := by
  rw [← LSeries_tau_eq_riemannZeta_pow hs]
  exact (LSeriesSummable_tau hs).hasSum

theorem LSeriesSummable_tau₂ {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.zeta ^ (2 : ℕ) : ArithmeticFunction ℕ) n) s :=
  LSeriesSummable_tau hs

theorem LSeries_tau₂_eq_riemannZeta_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.zeta ^ (2 : ℕ) : ArithmeticFunction ℕ) n) s = (riemannZeta s) ^ 2 :=
  LSeries_tau_eq_riemannZeta_pow hs

theorem LSeriesHasSum_tau₂_riemannZeta_sq {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ (ArithmeticFunction.zeta ^ (2 : ℕ) : ArithmeticFunction ℕ) n) s ((riemannZeta s) ^ 2) :=
  LSeriesHasSum_tau_riemannZeta_pow hs

end LSeries

section EulerProduct

theorem tau_eulerProduct_multipliable' {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Primes ↦ ((1 - (p : ℂ) ^ (-s)) : ℂ)⁻¹ ^ r) :=
  (riemannZeta_eulerProduct_hasProd hs).multipliable.pow r

theorem tau_eulerProduct' {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Primes, ((1 - (p : ℂ) ^ (-s)) : ℂ)⁻¹ ^ r = LSeries (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s := by
  rw [LSeries_tau_eq_riemannZeta_pow hs, ← riemannZeta_eulerProduct_tprod hs]
  exact (riemannZeta_eulerProduct_hasProd hs).multipliable.tprod_pow r

theorem tau_eulerProduct_hasProd' {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Primes ↦ ((1 - (p : ℂ) ^ (-s)) : ℂ)⁻¹ ^ r)
      (LSeries (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s) := by
  rw [← tau_eulerProduct' hs]
  exact (tau_eulerProduct_multipliable' hs).hasProd

theorem tau_eulerProduct_multipliable {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Primes ↦ ((1 - (p : ℂ) ^ (-s)) : ℂ) ^ (-r : ℤ)) := by
  simpa [zpow_neg, zpow_natCast, ← inv_pow] using tau_eulerProduct_multipliable' hs

theorem tau_eulerProduct {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Primes, ((1 - (p : ℂ) ^ (-s)) : ℂ) ^ (-r : ℤ) = LSeries (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s := by
  simpa [zpow_neg, zpow_natCast, ← inv_pow] using tau_eulerProduct' hs

theorem tau_eulerProduct_hasProd {r : ℕ} {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Primes ↦ ((1 - (p : ℂ) ^ (-s)) : ℂ) ^ (-r : ℤ))
      (LSeries (fun (n : ℕ) ↦ ((ArithmeticFunction.zeta ^ r : ArithmeticFunction ℕ)) n) s) := by
  rw [← tau_eulerProduct hs]
  exact (tau_eulerProduct_multipliable hs).hasProd

end EulerProduct

end ArithmeticFunction

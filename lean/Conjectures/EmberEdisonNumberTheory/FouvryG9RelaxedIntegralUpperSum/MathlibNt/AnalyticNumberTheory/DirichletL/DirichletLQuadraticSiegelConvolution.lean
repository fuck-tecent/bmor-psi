import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticPolyaVinogradovExplicit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticSiegelConvolution (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Complex Finset
open ArithmeticFunction hiding log
open scoped BigOperators ComplexOrder Real

namespace DirichletCharacter

variable {q : ℕ}

noncomputable def quadraticSiegelConvolution
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  (χ.zetaMul n).re

theorem quadraticSiegelConvolution_eq_divisorSum
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    quadraticSiegelConvolution χ n = ∑ d ∈ n.divisors, (χ d).re := by
  rw [quadraticSiegelConvolution, zetaMul, coe_zeta_mul_apply]
  calc
    (∑ d ∈ n.divisors, (toArithmeticFunction fun x => χ x) d).re =
        (∑ d ∈ n.divisors, χ d).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      simp [toArithmeticFunction, hd0]
    _ = ∑ d ∈ n.divisors, (χ d).re := Complex.re_sum _ _

theorem zetaMul_im_eq_zero_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    (χ.zetaMul n).im = 0 := by
  have h := zetaMul_nonneg hquad n
  rw [RCLike.le_iff_re_im] at h
  simpa using h.2.symm

theorem quadraticSiegelConvolution_nonneg
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ quadraticSiegelConvolution χ n := by
  have h := zetaMul_nonneg hquad n
  rw [RCLike.le_iff_re_im] at h
  exact h.1

noncomputable def quadraticSiegelConvolutionSummatory
    (χ : DirichletCharacter ℂ q) (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, quadraticSiegelConvolution χ n

theorem quadraticSiegelConvolutionSummatory_eq_divisorDoubleSum
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    quadraticSiegelConvolutionSummatory χ X =
      ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (χ d).re := by
  unfold quadraticSiegelConvolutionSummatory
  apply Finset.sum_congr rfl
  intro n hn
  exact quadraticSiegelConvolution_eq_divisorSum χ n

noncomputable def quadraticSiegelConvolutionDiscrepancy
    (χ : DirichletCharacter ℂ q) (X m : ℕ) : ℝ :=
  quadraticSiegelConvolutionSummatory χ X -
    (X : ℝ) * quadraticHarmonicTruncation χ m

end DirichletCharacter

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Arithmetic.EulerProducts (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Real

open scoped BigOperators
open Filter Topology

namespace Complex

theorem hasProd_ofReal {ι : Type*} {f : ι → ℝ} {a : ℝ} :
    HasProd (fun i ↦ (f i : ℂ)) (a : ℂ) ↔ HasProd f a := by
  have hemb : Topology.IsEmbedding ((↑) : ℝ → ℂ) := Complex.isometry_ofReal.isEmbedding
  unfold HasProd
  rw [hemb.tendsto_nhds_iff]
  constructor <;> exact fun h ↦ h.congr fun s ↦ by simp [Complex.ofReal_prod]

end Complex

namespace PrimeGaps

noncomputable def zetaTwo : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

private lemma cpow_neg_two (p : ℂ) : p ^ (-(2 : ℂ)) = 1 / p ^ 2 := by
  rw [Complex.cpow_neg, Complex.cpow_two]
  simp

private lemma riemannZeta_two_ofReal : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  rw [riemannZeta_two]
  push_cast
  ring

theorem eulerProduct_zetaTwo : HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ) ^ 2)⁻¹) zetaTwo := by
  have hz : zetaTwo = (π ^ 2 / 6 : ℝ) := hasSum_zeta_two.tsum_eq
  have hcomplex := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have hterm : (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) =
      (fun p : Nat.Primes ↦ (((1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    funext p
    rw [cpow_neg_two]
    push_cast
    ring
  rw [riemannZeta_two_ofReal, hterm] at hcomplex
  rw [hz]
  exact Complex.hasProd_ofReal.mp hcomplex

theorem summable_zetaTwo : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem multipliable_eulerProduct_zetaTwo :
    Multipliable (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ) ^ 2)⁻¹) :=
  eulerProduct_zetaTwo.multipliable

theorem tendsto_partialProduct_eulerProduct_zetaTwo :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ 2)⁻¹)
      atTop (𝓝 zetaTwo) := by
  have hemb : Topology.IsEmbedding ((↑) : ℝ → ℂ) := Complex.isometry_ofReal.isEmbedding
  have hz : zetaTwo = (π ^ 2 / 6 : ℝ) := hasSum_zeta_two.tsum_eq
  have hcomplex := riemannZeta_eulerProduct (s := 2) (by norm_num)
  rw [riemannZeta_two_ofReal] at hcomplex
  rw [hz, hemb.tendsto_nhds_iff]
  refine hcomplex.congr fun n ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [cpow_neg_two]
  push_cast
  ring

theorem one_add_div_one_sub_eq_one_div (x : ℝ) (hx : x ≠ 1) : 1 + x / (1 - x) = 1 / (1 - x) := by
  have h : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp
  ring

end PrimeGaps

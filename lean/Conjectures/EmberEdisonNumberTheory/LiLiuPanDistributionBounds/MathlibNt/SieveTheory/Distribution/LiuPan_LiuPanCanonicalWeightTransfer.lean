import Conjectures.EmberEdisonNumberTheory.LiLiuPanDistributionBounds.MathlibNt.SieveTheory.Distribution.LiuPan_LiuPanUnweightedToWeighted

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanCanonicalWeightTransfer (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Finset
open scoped BigOperators
namespace MathlibNt.SieveTheory.LiuWeight

theorem liuPanActualError_one (κ : ℝ) (N : ℕ) (B : ℝ) :
    liuPanActualError κ N B 1 =
      |liuMainPanCoprimeIntervalSum (liuLogarithmicIntegral κ) N
        (liuPanSourceIntervalLower N B) (liuPanSourceIntervalUpper N) 1 0
        (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| := by
  simp [liuPanActualError, liuMainPanCoprimeIntervalMaxL,
    AnalyticNumberTheory.Sieve.unitResidues]

theorem liuPanActualError_zero (κ : ℝ) (N : ℕ) (B : ℝ) :
    liuPanActualError κ N B 0 = 0 ∧
      (((ArithmeticFunction.moebius 0 : ℤ) : ℝ) ^ 2) = 0 := by
  simp [liuPanActualError, liuMainPanCoprimeIntervalMaxL]

theorem LiuPanUnweightedTheorem2Specialization.to_canonicalCoprimeTheorem
    (h : LiuPanUnweightedTheorem2Specialization) : LiuPanCanonicalCoprimeTheorem :=
  h.to_corollary230.to_canonicalCoprimeTheorem

end MathlibNt.SieveTheory.LiuWeight

import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Liu.LogarithmicIntegral_LiuTrueLiPan
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Liu.Weights_LiuWeightROuter
import Conjectures.EmberEdisonNumberTheory.LiLiuPanDistributionBounds.MathlibNt.SieveTheory.Distribution.LiuPan_LiuPanUnweightedUnconditional

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LiLiuPanDistributionBounds :
    (
    (∃ κ : ℝ, ∀ U : ℝ, 0 < U →
      ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (∑ q ∈ Finset.range (Nat.ceil ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B)),
          if h : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty then
            ((AnalyticNumberTheory.Sieve.unitResidues q).image
              (fun l => |MathlibNt.SieveTheory.LiuWeight.liuMainPanCoprimeIntervalSum (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral κ) N
        (Nat.floor (Real.log N ^ (2 * B)) + 1) (Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ))) q l
        (MathlibNt.SieveTheory.LiuWeight.liuWeight N (MathlibNt.SieveTheory.LiuWeight.liuSourceZ10 N) (MathlibNt.SieveTheory.LiuWeight.liuSourceY3 N))|)).max' (Finset.image_nonempty.mpr h)
          else 0) ≤ C * N / Real.log N ^ U) ∧
    (∀ ε A : ℝ, 0 < ε → 0 < A →
        ∃ C : ℝ, 0 < C ∧
        ∃ B : ℝ, 0 ≤ B ∧
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          MathlibNt.SieveTheory.LiuWeight.LiuPaperQCoprimeRBound (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral 2) N ε A C)
    ) := by
  constructor
  · have h := MathlibNt.SieveTheory.LiuWeight.liuPanUnweightedTheorem2Specialization_proved
    simpa only [MathlibNt.SieveTheory.LiuWeight.LiuPanUnweightedTheorem2Specialization,
      MathlibNt.SieveTheory.LiuWeight.liuPanUnweightedTheorem2Sum,
      MathlibNt.SieveTheory.LiuWeight.panSourceStrictModulusCutoff,
      MathlibNt.SieveTheory.LiuWeight.liuPanActualError,
      MathlibNt.SieveTheory.LiuWeight.liuMainPanCoprimeIntervalMaxL,
      MathlibNt.SieveTheory.LiuWeight.liuPanSourceIntervalLower,
      MathlibNt.SieveTheory.LiuWeight.liuPanSourceIntervalUpper] using h
  · exact MathlibNt.SieveTheory.LiuWeight.liuPanCanonicalCoprimeTheorem_proved

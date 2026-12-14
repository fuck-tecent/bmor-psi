import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryZeroModePayment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKLargeGCDExclusion
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanTail

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanFirstGCD (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Classical Finset Filter
open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem truncatedWNonzeroMode_eq_firstGCD_small_add_large
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    truncatedWNonzeroMode M H N Q β c a =
      wMaskedTruncated M H N Q β c a (fun t ↦ (t.2.1.gcd t.2.2 : ℝ) ≤ Y) +
        wMaskedTruncated M H N Q β c a (fun t ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) := by
  rw [truncatedWNonzeroMode_eq_originalTuples]
  unfold wMaskedTruncated wMaskedTuples
  have hmask :
      (fun t : WOriginalTuple ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) =
        (fun t : WOriginalTuple ↦ ¬((t.2.1.gcd t.2.2 : ℝ) ≤ Y)) := by
    funext t
    exact propext not_le.symm
  rw [hmask, sum_filter_add_sum_filter_not]

theorem smoothWNonzeroMode_eq_firstGCD_small_add_large_add_tail
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWNonzeroMode M N Q β c a =
      wMaskedTruncated M H N Q β c a (fun t ↦ (t.2.1.gcd t.2.2 : ℝ) ≤ Y) +
        wMaskedTruncated M H N Q β c a (fun t ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) +
          wMaskedTail M H N Q β c a (fun _ ↦ True) := by
  have h := smoothWNonzeroMode_sub_truncated_eq_full_tail M H N Q β c a
  rw [truncatedWNonzeroMode_eq_firstGCD_small_add_large M Y H N Q β c a] at h
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

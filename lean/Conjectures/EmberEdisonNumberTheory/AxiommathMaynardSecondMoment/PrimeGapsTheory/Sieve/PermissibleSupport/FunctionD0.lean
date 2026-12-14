import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.PermissibleSupport.FunctionD0 (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Real

namespace PrimeGaps

noncomputable def D₀ (N : ℝ) : ℝ := log (log (log N))

lemma D₀_le_self {N : ℝ} (hN : rexp 1 ≤ N) : D₀ N ≤ N := by
  unfold D₀
  have h : 1 ≤ log N := by grw [← log_exp 1, hN]
  grind [log_le_self, log_nonneg, exp_nonneg]

lemma D₀_le_self_iff {N M : ℝ} (hN : rexp 1 < N) : D₀ N ≤ M ↔ N ≤ rexp (rexp (rexp M)) := by
  unfold D₀
  have h : 1 < log N := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos 1) hN
  grind [log_le_iff_le_exp, log_pos, exp_pos]

lemma lt_D₀_of_le {M x : ℝ} (hx : rexp (rexp (rexp M)) + 1 ≤ x) : M < D₀ x := by
  have hxe : rexp 1 < x := (exp_le_exp.mpr (one_le_exp (exp_pos M).le)).trans_lt (by linarith)
  by_contra hle
  linarith [(D₀_le_self_iff hxe).mp (not_lt.mp hle)]

lemma D₀_strictMonoOn : StrictMonoOn D₀ (Set.Ioi (rexp 1)) := by
  change StrictMonoOn (log ∘ log ∘ log) (Set.Ioi (rexp 1))
  refine strictMonoOn_log.comp (strictMonoOn_log.comp (strictMonoOn_log.mono ?_) ?_) ?_
  · simpa using exp_nonneg _
  · grind [exp_lt_exp.2 zero_lt_one, exp_zero, log_pos, log_exp, Set.MapsTo]
  · grind [log_lt_log (exp_pos 1), exp_zero, log_pos, log_exp, Set.MapsTo]

end PrimeGaps

lemma Real.log_even : Function.Even log := log_neg_eq_log

namespace PrimeGaps

lemma D₀_even : Function.Even D₀ := by
  change Function.Even (log ∘ log ∘ log)
  exact (log_even.left_comp _).left_comp _

end PrimeGaps

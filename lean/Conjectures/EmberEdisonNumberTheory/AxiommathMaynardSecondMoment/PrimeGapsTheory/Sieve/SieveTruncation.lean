import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.SieveTruncation (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Real

namespace PrimeGaps

noncomputable abbrev sieveTruncation (N : ℕ) (δ θ : ℝ) : ℝ := N ^ (θ / 2 - δ)

theorem two_le_rpow_of_exp_log_two_div_le {x s : ℝ} (hs : 0 < s)
    (hx : rexp (Real.log 2 / s) ≤ x) : (2 : ℝ) ≤ x ^ s := by
  have hxpos : (0 : ℝ) < x := (Real.exp_pos _).trans_le hx
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hxpos s)).mp ?_
  rw [Real.log_rpow hxpos]
  exact (div_le_iff₀' hs).mp ((Real.le_log_iff_exp_le hxpos).mpr hx)

end PrimeGaps

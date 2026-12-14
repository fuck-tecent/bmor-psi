import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.ForMathlib.Topology.Algebra_InfiniteSum_ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Analysis.SpecificSums (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open Finset

theorem hasSum_one_div_add_one_mul_add_two :
    HasSum (fun n : ℕ ↦ (1 / ((n + 1) * (n + 2)) : ℝ)) 1 := by
  convert hasSum_nat_telescope (fun _ _ h ↦
    one_div_le_one_div_of_le (by positivity) (by grw [h]))
    tendsto_one_div_add_atTop_nhds_zero_nat with n
  · grind
  · simp

theorem hasSum_one_div_mul_sub_one : HasSum (fun n : ℕ ↦ (1 / (n * (n - 1)) : ℝ)) 1 := by
  rw [← hasSum_nat_add_iff' 2]
  convert hasSum_one_div_add_one_mul_add_two using 2
  · push_cast; ring
  · norm_num [sum_range_succ]

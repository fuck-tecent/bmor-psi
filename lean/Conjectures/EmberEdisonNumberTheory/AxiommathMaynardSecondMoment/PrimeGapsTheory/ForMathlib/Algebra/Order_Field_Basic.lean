import Mathlib.Algebra.Order.Field.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.Algebra.Order.Field.Basic (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

theorem one_le_one_sub_inv_inv {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx : 1 < x) : 1 ≤ (1 - x⁻¹)⁻¹ :=
  (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx))).mpr <|
    sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans hx.le))

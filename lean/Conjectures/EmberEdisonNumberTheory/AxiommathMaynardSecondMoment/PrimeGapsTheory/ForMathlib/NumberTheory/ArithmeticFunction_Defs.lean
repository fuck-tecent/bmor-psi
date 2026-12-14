import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.NumberTheory.ArithmeticFunction.Defs (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

section

lemma ArithmeticFunction.natCoe_pow (n : ℕ) (f : ArithmeticFunction ℕ) (R : Type*) [CommRing R] :
    (f : ArithmeticFunction R) ^ n = ((f ^ n : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← natCoe_mul, ← pow_succ]

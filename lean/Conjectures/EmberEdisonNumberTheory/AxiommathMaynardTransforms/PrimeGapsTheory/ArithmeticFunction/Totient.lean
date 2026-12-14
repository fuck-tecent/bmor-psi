import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ArithmeticFunction.Totient (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace ArithmeticFunction

def totient : ArithmeticFunction ℕ where
  toFun := Nat.totient
  map_zero' := by simp

open zeta

@[simp] theorem totient_apply {n : ℕ} : ArithmeticFunction.totient n = n.totient := rfl

theorem isMultiplicative_totient : (ArithmeticFunction.totient).IsMultiplicative := by
  simpa [IsMultiplicative] using @Nat.totient_mul

@[simp] theorem totient_mul_zeta : ArithmeticFunction.totient * ζ = .id := ext fun n ↦ by
  obtain rfl | hn := eq_or_ne n 0
  · rfl
  simp +contextual [show ∀ x ∈ n.divisorsAntidiagonal, x.2 ≠ 0 by aesop,
    Nat.sum_divisorsAntidiagonal (fun d _ ↦ d.totient), Nat.sum_totient]

@[simp] theorem zeta_mul_totient : ζ * ArithmeticFunction.totient = .id := by grind [totient_mul_zeta]

end ArithmeticFunction

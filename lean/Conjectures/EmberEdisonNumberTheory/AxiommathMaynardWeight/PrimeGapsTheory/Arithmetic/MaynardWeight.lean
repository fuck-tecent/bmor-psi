import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Arithmetic.MaynardWeight (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open scoped BigOperators

open scoped ArithmeticFunction.Moebius

namespace PrimeGaps

noncomputable def hfun : ArithmeticFunction ℝ where
  toFun a := (μ a : ℝ) ^ 2 / (Nat.totient a : ℝ)
  map_zero' := by simp

theorem hfun_apply (a : ℕ) :
    hfun a = (μ a : ℝ) ^ 2 / (Nat.totient a : ℝ) := rfl

theorem hfun_isMultiplicative : hfun.IsMultiplicative := by
  refine ⟨by simp [hfun_apply], fun {m n} hmn ↦ ?_⟩
  simp only [hfun_apply]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast
  ring

end PrimeGaps

namespace PrimeGaps.MaynardOffDiagonal

noncomputable def Sset (W : ℕ) (R : ℝ) : Finset ℕ :=
  {n ∈ (Finset.Icc 1 ⌊R⌋₊) | Squarefree n ∧ Nat.gcd n W = 1}

noncomputable def sumA (W : ℕ) (R : ℝ) : ℝ := ∑ n ∈ Sset W R, 1 / (Nat.totient n : ℝ)

noncomputable def sumB (W : ℕ) (R : ℝ) : ℝ := ∑ n ∈ Sset W R, 1 / (Nat.totient n : ℝ) ^ 2

noncomputable def sumT (W : ℕ) (R : ℝ) : ℝ :=
  ∑ n ∈ {n ∈ (Sset W R) | n ≠ 1}, 1 / (Nat.totient n : ℝ) ^ 2

noncomputable def momentSum (W N : ℕ) : ℝ :=
  ∑ d ∈ {d ∈ (Finset.Icc 1 N) | Squarefree d ∧ Nat.gcd d W = 1},
    (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (d : ℝ))

end PrimeGaps.MaynardOffDiagonal

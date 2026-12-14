import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardWeight.PrimeGapsTheory.Arithmetic.MaynardWeight

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardWeight :
    (((ArithmeticFunction.moebius 1 : ℝ) ^ 2 / (Nat.totient 1 : ℝ) = 1) ∧
    (∀ a b : ℕ, a.Coprime b →
      (ArithmeticFunction.moebius (a * b) : ℝ) ^ 2 / (Nat.totient (a * b) : ℝ) =
        ((ArithmeticFunction.moebius a : ℝ) ^ 2 / (Nat.totient a : ℝ)) *
        ((ArithmeticFunction.moebius b : ℝ) ^ 2 / (Nat.totient b : ℝ)))) := by
  constructor
  · simpa only [PrimeGaps.hfun_apply] using PrimeGaps.hfun_isMultiplicative.map_one
  · intro a b hab
    simpa only [PrimeGaps.hfun_apply] using
      PrimeGaps.hfun_isMultiplicative.map_mul_of_coprime hab

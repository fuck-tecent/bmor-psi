import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.Analysis.SpecialFunctions.Gamma.Beta (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace Real

noncomputable def betaIntegral (a b : ℝ) : ℝ := ∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1)


@[simp] theorem ofReal_betaIntegral {a b : ℝ} : ((Real.betaIntegral (a) ( b)) : ℂ) = (a : ℂ).betaIntegral b := by
  rw [betaIntegral, Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_lt one_pos] at hx
  simp [Complex.ofReal_cpow, show 0 ≤ x by grind, show 0 ≤ 1 - x by grind]

theorem betaIntegral_eq_Gamma_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.betaIntegral (a) ( b)) = a.Gamma * b.Gamma / (a + b).Gamma := Complex.ofReal_injective <| by
  simp [Complex.betaIntegral_eq_Gamma_mul_div, ha, hb, ← Complex.Gamma_ofReal]

end Real

namespace Nat

theorem betaIntegral_eq_factorial_mul_div (a b : ℕ) :
    ∫ t in 0..1, t ^ a * (1 - t) ^ b = a ! * b ! / (a + b + 1)! := by
  convert Real.betaIntegral_eq_Gamma_mul_div (a := a + 1) (b := b + 1) (by positivity)
    (by positivity) <;>
  simp [Real.betaIntegral, ← Real.Gamma_nat_eq_factorial]
  grind

end Nat

import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.ConstantBounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.InvTotient
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.JOddAsymptotic
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.JOddConvolution
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.OddHarmonic
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.SquarefreeCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds.ThreePowOmega

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/OddSquarefreeBounds/JOddAsymptotic.lean#L417
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds :
    let h_J := fun (b : ℕ) => if Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2 then ∏ p ∈ b.primeFactors, (if b.factorization p = 1 then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) else -(1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) else 0; let J_odd := fun (X : ℝ) => ∑ d ∈ (Finset.Icc 1 (Nat.floor X)).filter (fun d => Odd d ∧ Squarefree d), ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2)); ∀ (X : ℝ) (hX : 1 ≤ X), |J_odd X - (∑' b : ℕ, h_J b) * ((1 / 2 : ℝ) * Real.log X + ((Real.eulerMascheroniConstant + Real.log 2) / 2))| ≤ ((((Real.eulerMascheroniConstant + Real.log 2) / 2) + (78 / 100)) * (∑' b : ℕ, |h_J b| * (b : ℝ) ^ (1 / 4 : ℝ))) * X ^ (-(1 / 4 : ℝ)) := by
  exact @BuchstabSwitching.J_odd_asymptotic_enclosure

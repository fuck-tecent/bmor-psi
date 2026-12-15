import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Moment

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual
open Real NodeExtension
open scoped BigOperators

theorem sum_fin9_eq_blocks (f : Fin 9 → ℝ) :
    ∑ k, f k = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) := by
  simp [Fin.sum_univ_succ] <;> ring

theorem sigmaLower_eq_nineTerms (z : Fin 9 → ℝ) :
    Moment.sigmaLower z =
      (Moment.sigmaCoeff 0 * z 0 + Moment.sigmaCoeff 1 * z 1 + Moment.sigmaCoeff 2 * z 2) +
      (Moment.sigmaCoeff 3 * z 3 + Moment.sigmaCoeff 4 * z 4 + Moment.sigmaCoeff 5 * z 5) +
      (Moment.sigmaCoeff 6 * z 6 + Moment.sigmaCoeff 7 * z 7 + Moment.sigmaCoeff 8 * z 8) :=
  sum_fin9_eq_blocks (fun k => Moment.sigmaCoeff k * z k)

theorem sigmaTerms_add3_le {a0 a1 a2 b0 b1 b2 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    a0 + a1 + a2 ≤ b0 + b1 + b2 := by
  exact add_le_add (add_le_add h0 h1) h2

end WuHf4Actual

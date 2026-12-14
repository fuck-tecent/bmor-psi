import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioOldformSarnakHolderContraction.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/SmoothMovingHeckeShift.lean#L161-L212
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioOldformSarnakHolderContraction :
    (∀ {σ q D_old M0 d2 : ℝ},
  0 ≤ σ → σ ≤ 7 / 64 → 1 ≤ q → 1 ≤ D_old → D_old ≤ q →
  0 ≤ M0 → M0 ^ 2 ≤ q → 1 ≤ d2 →
  let q_star : ℝ := q / D_old
  ((1 / D_old + M0 ^ 2 / (d2 ^ 2 * q)) ^ (1 / 4 : ℝ) *
        (q_star ^ (1 - 4 * σ) / q) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ)) ∧
    ((2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * q ^ (-σ))) := by
  exact SieveParity.SmoothMovingHeckeShift.oldform_sarnak_holder_contraction

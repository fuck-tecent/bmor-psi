import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.MajorArcLog (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem majorArc_log_mono {q Q X Y : ℝ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hX : 2 ≤ X) (hXY : X ≤ Y) :
    Real.log (2 * q * X) ≤ Real.log (2 * Q * Y) := by
  apply Real.log_le_log (by positivity)
  apply mul_le_mul (by linarith only [hqQ]) hXY (by linarith only [hX]) (by linarith only [hq, hqQ])

end Goldbach

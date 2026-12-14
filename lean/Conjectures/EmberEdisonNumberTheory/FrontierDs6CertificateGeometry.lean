import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersVolume
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Finish

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry :
    (∀ (n : ℕ) (t : ℚ), ((n + 1 : ℕ) : ℝ) * (t : ℝ) < 1 →
      let close : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun y =>
        Fin.lastCases (1 - ∑ i, y i) y
      MeasureTheory.volume.real {y | Monotone (close y) ∧ ∀ i, (t : ℝ) ≤ close y i} =
        (1 - ((n + 1 : ℕ) : ℝ) * (t : ℝ)) ^ n / ((n + 1).factorial * n.factorial : ℕ)) := by
  intro n t ht
  exact Goldbach.DS6.Finite.sortedSlice_volume t ht

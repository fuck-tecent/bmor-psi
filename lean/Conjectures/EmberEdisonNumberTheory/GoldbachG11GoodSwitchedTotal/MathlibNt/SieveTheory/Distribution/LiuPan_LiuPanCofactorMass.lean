import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.DirectConductorWeight

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanCofactorMass (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve.PanCofactor
open Finset
open scoped BigOperators

theorem reciprocal_totient_mass_le_log_sq {D N : ℕ} (hDN : D ≤ N) :
    (∑ m ∈ Icc 1 D, (m.totient : ℝ)⁻¹) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
  have hH : conductorHarmonicFactor D ≤ 1 + Real.log (N : ℝ) :=
    (conductorHarmonicFactor_mono hDN).trans (conductorHarmonicFactor_le N)
  exact (sum_inv_totient_le_harmonic_sq D).trans
    ((sq_le_sq₀ (conductorHarmonicFactor_nonneg D)
      ((conductorHarmonicFactor_nonneg D).trans hH)).mpr hH)

end AnalyticNumberTheory.LargeSieve.PanCofactor

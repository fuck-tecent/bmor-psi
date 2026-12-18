import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Finish
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs6CertificateD7_Goldbach_DoubleSieve6Data225DegreeChargeD7

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6PortDegrees7To7 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem port225_priceD7 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD7 b)).Contains
      (∫ x : Fin 6 → ℝ in sortedSlice compact225.exponent 6,
        compactFunction b (.composite 7 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD7 (by decide) (by norm_num [compact225])
    compactPacketsD7_checked compactPacketsD7_signatures compactPacketsD7_rules
    compactPacketsD7_volume compactPacketsD7_root b (compactDegreePriceD7 b)
    (compactDegreePriceD7_left b) (compactDegreePriceD7_right b)

theorem port225_peakD7 (u : Fin 7 → ℝ) (h : compactGrid.openType (.composite 7 u)) :
    compactFunction .residual3 (.composite 7 u) ≤ 6 :=
  compactDegree_peak compactPacketsD7 (by decide) (by norm_num [compact225])
    compactPacketsD7_checked compactPacketsD7_signatures compactPacketsD7_rules
    compactPacketsD7_volume compactPacketsD7_root compactDegreePeaksD7 h

end
end Goldbach.DS6.Finite

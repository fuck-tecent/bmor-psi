import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Finish
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6Data225DegreeChargeD6

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6PortDegrees6To6 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem port225_priceD6 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD6 b)).Contains
      (∫ x : Fin 5 → ℝ in sortedSlice compact225.exponent 5,
        compactFunction b (.composite 6 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD6 (by decide) (by norm_num [compact225])
    compactPacketsD6_checked compactPacketsD6_signatures compactPacketsD6_rules
    compactPacketsD6_volume compactPacketsD6_root b (compactDegreePriceD6 b)
    (compactDegreePriceD6_left b) (compactDegreePriceD6_right b)

theorem port225_peakD6 (u : Fin 6 → ℝ) (h : compactGrid.openType (.composite 6 u)) :
    compactFunction .residual3 (.composite 6 u) ≤ 6 :=
  compactDegree_peak compactPacketsD6 (by decide) (by norm_num [compact225])
    compactPacketsD6_checked compactPacketsD6_signatures compactPacketsD6_rules
    compactPacketsD6_volume compactPacketsD6_root compactDegreePeaksD6 h

end
end Goldbach.DS6.Finite

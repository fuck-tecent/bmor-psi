import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Finish
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225DegreeChargeD2
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225DegreeChargeD3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225DegreeChargeD4
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225DegreeChargeD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersSignatures
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225ChargePrepared
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6MassRuleEnumeration
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ScoreList

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6PortDegrees2To5 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem port225_priceD2 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD2 b)).Contains
      (∫ x : Fin 1 → ℝ in sortedSlice compact225.exponent 1,
        compactFunction b (.composite 2 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD2 (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root b (compactDegreePriceD2 b)
    (compactDegreePriceD2_left b) (compactDegreePriceD2_right b)

theorem port225_peakD2 (u : Fin 2 → ℝ) (h : compactGrid.openType (.composite 2 u)) :
    compactFunction .residual3 (.composite 2 u) ≤ 6 :=
  compactDegree_peak compactPacketsD2 (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root compactDegreePeaksD2 h

theorem port225_priceD3 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD3 b)).Contains
      (∫ x : Fin 2 → ℝ in sortedSlice compact225.exponent 2,
        compactFunction b (.composite 3 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD3 (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root b (compactDegreePriceD3 b)
    (compactDegreePriceD3_left b) (compactDegreePriceD3_right b)

theorem port225_peakD3 (u : Fin 3 → ℝ) (h : compactGrid.openType (.composite 3 u)) :
    compactFunction .residual3 (.composite 3 u) ≤ 6 :=
  compactDegree_peak compactPacketsD3 (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root compactDegreePeaksD3 h

theorem port225_priceD4 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD4 b)).Contains
      (∫ x : Fin 3 → ℝ in sortedSlice compact225.exponent 3,
        compactFunction b (.composite 4 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD4 (by decide) (by norm_num [compact225])
    compactPacketsD4_checked compactPacketsD4_signatures compactPacketsD4_rules
    compactPacketsD4_volume compactPacketsD4_root b (compactDegreePriceD4 b)
    (compactDegreePriceD4_left b) (compactDegreePriceD4_right b)

theorem port225_peakD4 (u : Fin 4 → ℝ) (h : compactGrid.openType (.composite 4 u)) :
    compactFunction .residual3 (.composite 4 u) ≤ 6 :=
  compactDegree_peak compactPacketsD4 (by decide) (by norm_num [compact225])
    compactPacketsD4_checked compactPacketsD4_signatures compactPacketsD4_rules
    compactPacketsD4_volume compactPacketsD4_root compactDegreePeaksD4 h

theorem port225_priceD5 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD5 b)).Contains
      (∫ x : Fin 4 → ℝ in sortedSlice compact225.exponent 4,
        compactFunction b (.composite 5 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD5 (by decide) (by norm_num [compact225])
    compactPacketsD5_checked compactPacketsD5_signatures compactPacketsD5_rules
    compactPacketsD5_volume compactPacketsD5_root b (compactDegreePriceD5 b)
    (compactDegreePriceD5_left b) (compactDegreePriceD5_right b)

theorem port225_peakD5 (u : Fin 5 → ℝ) (h : compactGrid.openType (.composite 5 u)) :
    compactFunction .residual3 (.composite 5 u) ≤ 6 :=
  compactDegree_peak compactPacketsD5 (by decide) (by norm_num [compact225])
    compactPacketsD5_checked compactPacketsD5_signatures compactPacketsD5_rules
    compactPacketsD5_volume compactPacketsD5_root compactDegreePeaksD5 h

end
end Goldbach.DS6.Finite

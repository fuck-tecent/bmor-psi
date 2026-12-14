import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225DegreeD2
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225PriceValues
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock6

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Data225DegreeChargeD2 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactDegreePeaksD2 : compactPacketsD2.all compactPeakCheck = true := by
  exact compactChargeCheck_peaks priceD2Chunk001_checked

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactDegreePriceD2_left (b : CompactComponent) :
    (compactPacketPrices compactPacketsD2 b).1.value = (compactDegreePriceD2 b).1.value := by
  exact (compactChargeCheck_prices priceD2Chunk001_checked b).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactDegreePriceD2_right (b : CompactComponent) :
    (compactPacketPrices compactPacketsD2 b).2.value = (compactDegreePriceD2 b).2.value := by
  exact (compactChargeCheck_prices priceD2Chunk001_checked b).2

end Goldbach.DS6.Finite

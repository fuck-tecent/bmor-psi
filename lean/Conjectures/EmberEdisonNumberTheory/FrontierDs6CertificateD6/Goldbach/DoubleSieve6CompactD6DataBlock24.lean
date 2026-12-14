import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock16
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock2
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock17
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock18
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock3

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock24 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk099 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 61436136368337660000000⟩, ⟨0, 61436120914240200000000⟩)
  | .score2 => (⟨0, 42474354810608863978644⟩, ⟨0, 42474344126297356198680⟩)
  | .score3 => (⟨20478706971413400000000, 0⟩, ⟨20478712122779220000000, 0⟩)
  | .score4 => (⟨42474337300061699060880, 0⟩, ⟨42474347984371489718904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨42474344126297356198680, 0⟩, ⟨42474354810608863978644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6826235657137800, 0⟩, ⟨6826237374259740, 0⟩)
  | .rough => (⟨6826235657137800000000, 0⟩, ⟨6826237374259740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk099_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk081 compactSamplesD6Chunk081_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk082 compactSamplesD6Chunk082_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk082 compactSamplesD6Chunk082_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk083 compactSamplesD6Chunk083_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk099_ledger : (compactLinkedCheck geometryD6Chunk099 priceD6Chunk099_scores priceD6Chunk099 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk099) 146932807680000000000000 102219213600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk099_checked : compactChargeCheck geometryD6Chunk099 priceD6Chunk099 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk099_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk099_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk099) 146932807680000000000000 102219213600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk099_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk100 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6441659717100200000000⟩, ⟨0, 6441657852533400000000⟩)
  | .score2 => (⟨0, 4008142778993103670412⟩, ⟨0, 4008141618818508366804⟩)
  | .score3 => (⟨1288331570506680000000, 0⟩, ⟨1288331943420040000000, 0⟩)
  | .score4 => (⟨4008140974652723113464, 0⟩, ⟨4008142134827131960392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4008141618818508366804, 0⟩, ⟨4008142778993103670412, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨644165785253340, 0⟩, ⟨644165971710020, 0⟩)
  | .rough => (⟨644165785253340000000, 0⟩, ⟨644165971710020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk100_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk083 compactSamplesD6Chunk083_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk084 compactSamplesD6Chunk084_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk084 compactSamplesD6Chunk084_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk085 compactSamplesD6Chunk085_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk100_ledger : (compactLinkedCheck geometryD6Chunk100 priceD6Chunk100_scores priceD6Chunk100 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk100) 146932807680000000000000 9801842400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk100_checked : compactChargeCheck geometryD6Chunk100 priceD6Chunk100 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk100_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk100_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk100) 146932807680000000000000 9801842400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk100_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk101 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 60938965850903380000000⟩, ⟨0, 60938959504291360000000⟩)
  | .score2 => (⟨0, 37784332676432971242260⟩, ⟨0, 37784328754545798178984⟩)
  | .score3 => (⟨11930836377672320000000, 0⟩, ⟨11930837594701820000000, 0⟩)
  | .score4 => (⟨37784322682062808015344, 0⟩, ⟨37784326603949350775160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37784328754545798178984, 0⟩, ⟨37784332676432971242260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6072482990163640, 0⟩, ⟨6072483620467100, 0⟩)
  | .rough => (⟨6072482990163640000000, 0⟩, ⟨6072483620467100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk101_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk085 compactSamplesD6Chunk085_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk086 compactSamplesD6Chunk086_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk086 compactSamplesD6Chunk086_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk087 compactSamplesD6Chunk087_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk101_ledger : (compactLinkedCheck geometryD6Chunk101 priceD6Chunk101_scores priceD6Chunk101 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk101) 146932807680000000000000 91328277600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk101_checked : compactChargeCheck geometryD6Chunk101 priceD6Chunk101 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk101_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk101_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk101) 146932807680000000000000 91328277600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk101_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk102 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 69686565170432000000000⟩, ⟨0, 69686543643115080000000⟩)
  | .score2 => (⟨0, 39311353250306744814720⟩, ⟨0, 39311341112779064797960⟩)
  | .score3 => (⟨6128205411804120000000, 0⟩, ⟨6128207292582400000000, 0⟩)
  | .score4 => (⟨39311334794883310221360, 0⟩, ⟨39311346932409039563520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨39311341112779064797960, 0⟩, ⟨39311353250306744814720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6317895754576600, 0⟩, ⟨6317897705251200, 0⟩)
  | .rough => (⟨6317895754576600000000, 0⟩, ⟨6317897705251200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk102_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk087 compactSamplesD6Chunk087_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk088 compactSamplesD6Chunk088_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk088 compactSamplesD6Chunk088_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk089 compactSamplesD6Chunk089_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk102_ledger : (compactLinkedCheck geometryD6Chunk102 priceD6Chunk102_scores priceD6Chunk102 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk102) 146932807680000000000000 95321620800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk102_checked : compactChargeCheck geometryD6Chunk102 priceD6Chunk102 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk102_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk102_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk102) 146932807680000000000000 95321620800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk102_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk103 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 70025891604064560000000⟩, ⟨0, 70025883223337760000000⟩)
  | .score2 => (⟨0, 39253261578559508126078⟩, ⟨0, 39253257200354908127738⟩)
  | .score3 => (⟨2709404231444190000000, 0⟩, ⟨2709404261491230000000, 0⟩)
  | .score4 => (⟨41904834983322357030234, 0⟩, ⟨41904839390932073434290, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨39253257200354908127738, 0⟩, ⟨39253261578559508126078, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5835490268611480, 0⟩, ⟨5835490967005380, 0⟩)
  | .rough => (⟨6437580097821300000000, 0⟩, ⟨6437580802892320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk103_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk089 compactSamplesD6Chunk089_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk090 compactSamplesD6Chunk090_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk090 compactSamplesD6Chunk090_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk091 compactSamplesD6Chunk091_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk103_ledger : (compactLinkedCheck geometryD6Chunk103 priceD6Chunk103_scores priceD6Chunk103 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk103) 146932807680000000000000 96147639600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk103_checked : compactChargeCheck geometryD6Chunk103 priceD6Chunk103 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk103_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk103_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk103) 146932807680000000000000 96147639600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk103_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk104 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 14712625131036439544000⟩, ⟨0, 14712621420857858016750⟩)
  | .score3 => (⟨13081263791055930000000, 0⟩, ⟨13081266589219630000000, 0⟩)
  | .score4 => (⟨26064531335088898501670, 0⟩, ⟨26064537955977559430700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨14712621420857858016750, 0⟩, ⟨14712625131036439544000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3009400691027940000000, 0⟩, ⟨3009401449928320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk104_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk091 compactSamplesD6Chunk091_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk092 compactSamplesD6Chunk092_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk092 compactSamplesD6Chunk092_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk093 compactSamplesD6Chunk093_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk104_ledger : (compactLinkedCheck geometryD6Chunk104 priceD6Chunk104_scores priceD6Chunk104 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk104) 146932807680000000000000 38554285080) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk104_checked : compactChargeCheck geometryD6Chunk104 priceD6Chunk104 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk104_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk104_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk104) 146932807680000000000000 38554285080 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk104_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk105 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 8687256173969746014250⟩, ⟨0, 8687250447950803835750⟩)
  | .score3 => (⟨11550097626848690000000, 0⟩, ⟨11550105239853310000000, 0⟩)
  | .score4 => (⟨14630118270629448137278, 0⟩, ⟨14630127913765080735122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8687250447950803835750, 0⟩, ⟨8687256173969746014250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1776938096438260000000, 0⟩, ⟨1776939267669740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk105_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk093 compactSamplesD6Chunk093_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk105_ledger : (compactLinkedCheck geometryD6Chunk105 priceD6Chunk105_scores priceD6Chunk105 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk105) 146932807680000000000000 23075175420) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk105_checked : compactChargeCheck geometryD6Chunk105 priceD6Chunk105 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk105_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk105_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk105) 146932807680000000000000 23075175420 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk105_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk106 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 40277754831922149601500⟩, ⟨0, 40277752969685647535000⟩)
  | .score3 => (⟨41193168148874000000000, 0⟩, ⟨41193170053434600000000, 0⟩)
  | .score4 => (⟨66000584604421301455880, 0⟩, ⟨66000587655949471376052, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨40277752969685647535000, 0⟩, ⟨40277754831922149601500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8238633629774800000000, 0⟩, ⟨8238634010686920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk106_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk094 compactSamplesD6Chunk094_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk106_ledger : (compactLinkedCheck geometryD6Chunk106 priceD6Chunk106_scores priceD6Chunk106 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk106) 146932807680000000000000 105923387070) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk106_checked : compactChargeCheck geometryD6Chunk106 priceD6Chunk106 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk106_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk106_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk106) 146932807680000000000000 105923387070 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk106_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk107 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 26097762456956440964000⟩, ⟨0, 26097760036594959678000⟩)
  | .score3 => (⟨40038162049070810000000, 0⟩, ⟨40038165762145740000000, 0⟩)
  | .score4 => (⟨41125760544238362303156, 0⟩, ⟨41125764358104422851992, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨26097760036594959678000, 0⟩, ⟨26097762456956440964000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5338179705831840000000, 0⟩, ⟨5338180200905920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk107_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk094 compactSamplesD6Chunk094_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk095 compactSamplesD6Chunk095_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk107_ledger : (compactLinkedCheck geometryD6Chunk107 priceD6Chunk107_scores priceD6Chunk107 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk107) 146932807680000000000000 70663421070) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk107_checked : compactChargeCheck geometryD6Chunk107 priceD6Chunk107 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk107_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk107_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk107) 146932807680000000000000 70663421070 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk107_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_misc : geometryD6Chunk108Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_vertices01 : sliceAll geometryD6Chunk108Packet.geometry.vertices (geometryD6Chunk108Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_vertices02 : sliceAll geometryD6Chunk108Packet.geometry.vertices (geometryD6Chunk108Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_vertices03 : sliceAll geometryD6Chunk108Packet.geometry.vertices (geometryD6Chunk108Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_vertices_all : sliceLedger geometryD6Chunk108Packet.geometry.vertices (geometryD6Chunk108Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk108_vertices01, geometryD6Chunk108_vertices02, geometryD6Chunk108_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes01 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes02 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes03 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes04 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes05 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes06 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes07 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes08 : sliceAll geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_planes_all : sliceLedger geometryD6Chunk108Packet.geometry.planes (fun G => G.check geometryD6Chunk108Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk108_planes01, geometryD6Chunk108_planes02, geometryD6Chunk108_planes03, geometryD6Chunk108_planes04, geometryD6Chunk108_planes05, geometryD6Chunk108_planes06, geometryD6Chunk108_planes07, geometryD6Chunk108_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs01 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs02 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs03 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs04 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs05 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs06 : sliceAll (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 25 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_pairs_all : sliceLedger (List.range geometryD6Chunk108Packet.geometry.faces.length) geometryD6Chunk108Packet.pairTests 0 [5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk108_pairs01, geometryD6Chunk108_pairs02, geometryD6Chunk108_pairs03, geometryD6Chunk108_pairs04, geometryD6Chunk108_pairs05, geometryD6Chunk108_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows01 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows02 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows03 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows04 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows05 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows06 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows07 : sliceAll (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk108_rows_all : sliceLedger (List.finRange geometryD6Chunk108Packet.masses.length) (geometryD6Chunk108Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk108_rows01, geometryD6Chunk108_rows02, geometryD6Chunk108_rows03, geometryD6Chunk108_rows04, geometryD6Chunk108_rows05, geometryD6Chunk108_rows06, geometryD6Chunk108_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk109 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 6283794896309777105000⟩, ⟨0, 6283786647126609512500⟩)
  | .score3 => (⟨12422152871854050000000, 0⟩, ⟨12422168564762070000000, 0⟩)
  | .score4 => (⟨10313738357655029732240, 0⟩, ⟨10313751806203449830756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨6283786647126609512500, 0⟩, ⟨6283794896309777105000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1285320361151000000000, 0⟩, ⟨1285322048484400000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk109_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk096 compactSamplesD6Chunk096_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk096 compactSamplesD6Chunk096_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk097 compactSamplesD6Chunk097_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk109_ledger : (compactLinkedCheck geometryD6Chunk109 priceD6Chunk109_scores priceD6Chunk109 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk109) 146932807680000000000000 17330296410) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk109_checked : compactChargeCheck geometryD6Chunk109 priceD6Chunk109 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk109_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk109_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk109) 146932807680000000000000 17330296410 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk109_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk110 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 181651585322985602909676⟩, ⟨0, 181651548649627577151408⟩)
  | .score3 => (⟨166098700138118100000000, 0⟩, ⟨166098735075187920000000, 0⟩)
  | .score4 => (⟨558600381509822136207792, 0⟩, ⟨558600493541211230237334, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨181651548649627577151408, 0⟩, ⟨181651585322985602909676, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨60550544473463280000000, 0⟩, ⟨60550556697921660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk110_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk097 compactSamplesD6Chunk097_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk098 compactSamplesD6Chunk098_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk110_ledger : (compactLinkedCheck geometryD6Chunk110 priceD6Chunk110_scores priceD6Chunk110 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk110) 146932807680000000000000 737329318200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk110_checked : compactChargeCheck geometryD6Chunk110 priceD6Chunk110 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk110_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk110_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk110) 146932807680000000000000 737329318200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk110_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk111 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 204593698511863838481740⟩, ⟨0, 204593659757460903878216⟩)
  | .score3 => (⟨247201687832533320000000, 0⟩, ⟨247201736019745000000000, 0⟩)
  | .score4 => (⟨597298110044408944212244, 0⟩, ⟨597298222463906990751510, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨204593659757460903878216, 0⟩, ⟨204593698511863838481740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68197918411515560000000, 0⟩, ⟨68197931329655900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk111_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk098 compactSamplesD6Chunk098_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk099 compactSamplesD6Chunk099_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk111_ledger : (compactLinkedCheck geometryD6Chunk111 priceD6Chunk111_scores priceD6Chunk111 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk111) 146932807680000000000000 839041378920) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk111_checked : compactChargeCheck geometryD6Chunk111 priceD6Chunk111 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk111_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk111_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk111) 146932807680000000000000 839041378920 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk111_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk112 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 135523776423368068347596⟩, ⟨0, 135523737021455875915200⟩)
  | .score3 => (⟨181428446416355400000000, 0⟩, ⟨181428494390412360000000, 0⟩)
  | .score4 => (⟨386286182945981649330000, 0⟩, ⟨386286297783226116602134, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨135523737021455875915200, 0⟩, ⟨135523776423368068347596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨45174600088632000000000, 0⟩, ⟨45174613222608860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk112_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk099 compactSamplesD6Chunk099_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk100 compactSamplesD6Chunk100_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk100 compactSamplesD6Chunk100_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk112_ledger : (compactLinkedCheck geometryD6Chunk112 priceD6Chunk112_scores priceD6Chunk112 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk112) 146932807680000000000000 557458782120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk112_checked : compactChargeCheck geometryD6Chunk112 priceD6Chunk112 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk112_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk112_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk112) 146932807680000000000000 557458782120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk112_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk113 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 170143378524276360125484⟩, ⟨0, 170143356426792961330416⟩)
  | .score3 => (⟨254180656406447200000000, 0⟩, ⟨254180692912748660000000, 0⟩)
  | .score4 => (⟨810572360274440323561892, 0⟩, ⟨810572449994927262810866, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨170143356426792961330416, 0⟩, ⟨170143378524276360125484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87093872544790740000000, 0⟩, ⟨87093882630433640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk113_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk101 compactSamplesD6Chunk101_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk101 compactSamplesD6Chunk101_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk102 compactSamplesD6Chunk102_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk102 compactSamplesD6Chunk102_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk113_ledger : (compactLinkedCheck geometryD6Chunk113 priceD6Chunk113_scores priceD6Chunk113 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk113) 146932807680000000000000 1046625472260) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk113_checked : compactChargeCheck geometryD6Chunk113 priceD6Chunk113 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk113_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk113_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk113) 146932807680000000000000 1046625472260 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk113_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk114 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 61073436000886170000000⟩, ⟨0, 61073393865204150000000⟩)
  | .score2 => (⟨0, 207946280046751166488986⟩, ⟨0, 207946128115014594049286⟩)
  | .score3 => (⟨162862383640544400000000, 0⟩, ⟨162862496002363120000000, 0⟩)
  | .score4 => (⟨414953525281682663969246, 0⟩, ⟨414953866936286407003410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207946128115014594049286, 0⟩, ⟨207946280046751166488986, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨46050896734140280000000, 0⟩, ⟨46050933585000960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk114_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk103 compactSamplesD6Chunk103_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk103 compactSamplesD6Chunk103_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk114_ledger : (compactLinkedCheck geometryD6Chunk114 priceD6Chunk114_scores priceD6Chunk114 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk114) 146932807680000000000000 589339360800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk114_checked : compactChargeCheck geometryD6Chunk114 priceD6Chunk114 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk114_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk114_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk114) 146932807680000000000000 589339360800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk114_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk115 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 47084735865415680000000⟩, ⟨0, 47084726744859420000000⟩)
  | .score2 => (⟨0, 153461317742154933504000⟩, ⟨0, 153461288015905938463500⟩)
  | .score3 => (⟨73591630006786180000000, 0⟩, ⟨73591644195808240000000, 0⟩)
  | .score4 => (⟨270683139135255399128468, 0⟩, ⟨270683191602981741196832, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨153461288015905938463500, 0⟩, ⟨153461317742154933504000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31389817829906280000000, 0⟩, ⟨31389823910277120000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk115_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk104 compactSamplesD6Chunk104_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk104 compactSamplesD6Chunk104_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk115_ledger : (compactLinkedCheck geometryD6Chunk115 priceD6Chunk115_scores priceD6Chunk115 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk115) 146932807680000000000000 402174449820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk115_checked : compactChargeCheck geometryD6Chunk115 priceD6Chunk115 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk115_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk115_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk115) 146932807680000000000000 402174449820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk115_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk116 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 78064584630063480000000⟩, ⟨0, 78064538293836120000000⟩)
  | .score2 => (⟨0, 254432647993739647719000⟩, ⟨0, 254432496972004489411000⟩)
  | .score3 => (⟨260215127646120400000000, 0⟩, ⟨260215282100211600000000, 0⟩)
  | .score4 => (⟨428487418993434153353624, 0⟩, ⟨428487673327743960538296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨254432496972004489411000, 0⟩, ⟨254432647993739647719000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52043025529224080000000, 0⟩, ⟨52043056420042320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk116_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk105 compactSamplesD6Chunk105_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk116_ledger : (compactLinkedCheck geometryD6Chunk116 priceD6Chunk116_scores priceD6Chunk116 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk116) 146932807680000000000000 679593549960) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk116_checked : compactChargeCheck geometryD6Chunk116 priceD6Chunk116 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk116_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk116_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk116) 146932807680000000000000 679593549960 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk116_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_misc : geometryD6Chunk117Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_vertices01 : sliceAll geometryD6Chunk117Packet.geometry.vertices (geometryD6Chunk117Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_vertices02 : sliceAll geometryD6Chunk117Packet.geometry.vertices (geometryD6Chunk117Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_vertices03 : sliceAll geometryD6Chunk117Packet.geometry.vertices (geometryD6Chunk117Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_vertices_all : sliceLedger geometryD6Chunk117Packet.geometry.vertices (geometryD6Chunk117Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk117_vertices01, geometryD6Chunk117_vertices02, geometryD6Chunk117_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes01 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes02 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes03 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes04 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes05 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes06 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes07 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes08 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes09 : sliceAll geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_planes_all : sliceLedger geometryD6Chunk117Packet.geometry.planes (fun G => G.check geometryD6Chunk117Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk117_planes01, geometryD6Chunk117_planes02, geometryD6Chunk117_planes03, geometryD6Chunk117_planes04, geometryD6Chunk117_planes05, geometryD6Chunk117_planes06, geometryD6Chunk117_planes07, geometryD6Chunk117_planes08, geometryD6Chunk117_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs01 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs02 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs03 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs04 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs05 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs06 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs07 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs08 : sliceAll (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 35 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_pairs_all : sliceLedger (List.range geometryD6Chunk117Packet.geometry.faces.length) geometryD6Chunk117Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk117_pairs01, geometryD6Chunk117_pairs02, geometryD6Chunk117_pairs03, geometryD6Chunk117_pairs04, geometryD6Chunk117_pairs05, geometryD6Chunk117_pairs06, geometryD6Chunk117_pairs07, geometryD6Chunk117_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows01 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows02 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows03 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows04 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows05 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows06 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows07 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows08 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows09 : sliceAll (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk117_rows_all : sliceLedger (List.finRange geometryD6Chunk117Packet.masses.length) (geometryD6Chunk117Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk117_rows01, geometryD6Chunk117_rows02, geometryD6Chunk117_rows03, geometryD6Chunk117_rows04, geometryD6Chunk117_rows05, geometryD6Chunk117_rows06, geometryD6Chunk117_rows07, geometryD6Chunk117_rows08, geometryD6Chunk117_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk118 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21266030463855390000000⟩, ⟨0, 21266012837817210000000⟩)
  | .score2 => (⟨0, 69311487006241211985750⟩, ⟨0, 69311429558429390169250⟩)
  | .score3 => (⟨92152722297207910000000, 0⟩, ⟨92152798676706690000000, 0⟩)
  | .score4 => (⟨119877258677224936372350, 0⟩, ⟨119877358035819068368650, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨69311429558429390169250, 0⟩, ⟨69311487006241211985750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14177341891878140000000, 0⟩, ⟨14177353642570260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk118_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk106 compactSamplesD6Chunk106_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk118_ledger : (compactLinkedCheck geometryD6Chunk118 priceD6Chunk118_scores priceD6Chunk118 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk118) 146932807680000000000000 187133024520) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk118_checked : compactChargeCheck geometryD6Chunk118 priceD6Chunk118 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk118_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk118_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk118) 146932807680000000000000 187133024520 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk118_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk119 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 76693790139575610000000⟩, ⟨0, 76693772040061980000000⟩)
  | .score2 => (⟨0, 249964874627329636689250⟩, ⟨0, 249964815636339008831500⟩)
  | .score3 => (⟨306775088160247920000000, 0⟩, ⟨306775160558302440000000, 0⟩)
  | .score4 => (⟨393877140730165199442156, 0⟩, ⟨393877233684058163099442, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249964815636339008831500, 0⟩, ⟨249964874627329636689250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51129181360041320000000, 0⟩, ⟨51129193426383740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk119_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk106 compactSamplesD6Chunk106_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk119_ledger : (compactLinkedCheck geometryD6Chunk119 priceD6Chunk119_scores priceD6Chunk119 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk119) 146932807680000000000000 678050635140) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk119_checked : compactChargeCheck geometryD6Chunk119 priceD6Chunk119 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk119_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk119_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk119) 146932807680000000000000 678050635140 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk119_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_misc : geometryD6Chunk120Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_vertices01 : sliceAll geometryD6Chunk120Packet.geometry.vertices (geometryD6Chunk120Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_vertices02 : sliceAll geometryD6Chunk120Packet.geometry.vertices (geometryD6Chunk120Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_vertices03 : sliceAll geometryD6Chunk120Packet.geometry.vertices (geometryD6Chunk120Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_vertices_all : sliceLedger geometryD6Chunk120Packet.geometry.vertices (geometryD6Chunk120Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk120_vertices01, geometryD6Chunk120_vertices02, geometryD6Chunk120_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes01 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes02 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes03 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes04 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes05 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes06 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes07 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes08 : sliceAll geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_planes_all : sliceLedger geometryD6Chunk120Packet.geometry.planes (fun G => G.check geometryD6Chunk120Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk120_planes01, geometryD6Chunk120_planes02, geometryD6Chunk120_planes03, geometryD6Chunk120_planes04, geometryD6Chunk120_planes05, geometryD6Chunk120_planes06, geometryD6Chunk120_planes07, geometryD6Chunk120_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs01 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs02 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs03 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs04 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs05 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs06 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs07 : sliceAll (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_pairs_all : sliceLedger (List.range geometryD6Chunk120Packet.geometry.faces.length) geometryD6Chunk120Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk120_pairs01, geometryD6Chunk120_pairs02, geometryD6Chunk120_pairs03, geometryD6Chunk120_pairs04, geometryD6Chunk120_pairs05, geometryD6Chunk120_pairs06, geometryD6Chunk120_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows01 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows02 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows03 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows04 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows05 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows06 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows07 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows08 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows09 : sliceAll (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk120_rows_all : sliceLedger (List.finRange geometryD6Chunk120Packet.masses.length) (geometryD6Chunk120Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk120_rows01, geometryD6Chunk120_rows02, geometryD6Chunk120_rows03, geometryD6Chunk120_rows04, geometryD6Chunk120_rows05, geometryD6Chunk120_rows06, geometryD6Chunk120_rows07, geometryD6Chunk120_rows08, geometryD6Chunk120_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk121 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 57550183669082760000000⟩, ⟨0, 57550174254531570000000⟩)
  | .score2 => (⟨0, 187570915708321894553000⟩, ⟨0, 187570885023867473952250⟩)
  | .score3 => (⟨307275490492586280000000, 0⟩, ⟨307275540007643340000000, 0⟩)
  | .score4 => (⟨306979618811417119342154, 0⟩, ⟨306979668918413058803712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187570885023867473952250, 0⟩, ⟨187570915708321894553000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38366782836354380000000, 0⟩, ⟨38366789112721840000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk121_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk107 compactSamplesD6Chunk107_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk108 compactSamplesD6Chunk108_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk121_ledger : (compactLinkedCheck geometryD6Chunk121 priceD6Chunk121_scores priceD6Chunk121 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk121) 146932807680000000000000 515440041480) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk121_checked : compactChargeCheck geometryD6Chunk121 priceD6Chunk121 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk121_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk121_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk121) 146932807680000000000000 515440041480 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk121_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk122 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 286691726686415790000000⟩, ⟨0, 286691489623667730000000⟩)
  | .score2 => (⟨0, 573383185793886672678596⟩, ⟨0, 573382711668611811243452⟩)
  | .score3 => (⟨477819149372779550000000, 0⟩, ⟨477819544477359650000000, 0⟩)
  | .score4 => (⟨1635961198190611379727038, 0⟩, ⟨1635962550952975800396674, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨573382711668611811243452, 0⟩, ⟨573383185793886672678596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨191127659749111820000000, 0⟩, ⟨191127817790943860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk122_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk108 compactSamplesD6Chunk108_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk122_ledger : (compactLinkedCheck geometryD6Chunk122 priceD6Chunk122_scores priceD6Chunk122 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk122) 146932807680000000000000 2381944102920) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk122_checked : compactChargeCheck geometryD6Chunk122 priceD6Chunk122 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk122_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk122_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk122) 146932807680000000000000 2381944102920 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk122_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk123 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 123625523777616720000000⟩, ⟨0, 123625425423769410000000⟩)
  | .score2 => (⟨0, 247250932171411247557728⟩, ⟨0, 247250735463808424481884⟩)
  | .score3 => (⟨123625425423769410000000, 0⟩, ⟨123625523777616720000000, 0⟩)
  | .score4 => (⟨749110976872995034570726, 0⟩, ⟨749111572850290037233392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨247250735463808424481884, 0⟩, ⟨247250932171411247557728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨82416950282512940000000, 0⟩, ⟨82417015851744480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk123_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk109 compactSamplesD6Chunk109_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk123_ledger : (compactLinkedCheck geometryD6Chunk123 priceD6Chunk123_scores priceD6Chunk123 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk123) 146932807680000000000000 1020512550960) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk123_checked : compactChargeCheck geometryD6Chunk123 priceD6Chunk123 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk123_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk123_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk123) 146932807680000000000000 1020512550960 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk123_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk124 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 309329883830141400000000⟩, ⟨0, 309329631547441800000000⟩)
  | .score2 => (⟨0, 618659478952391225201360⟩, ⟨0, 618658974387227489054320⟩)
  | .score3 => (⟨792032985183057380000000, 0⟩, ⟨792033638766431960000000, 0⟩)
  | .score4 => (⟨1618671792962931213431520, 0⟩, ⟨1618673109081634661421320, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨618658974387227489054320, 0⟩, ⟨618659478952391225201360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨206219754364961200000000, 0⟩, ⟨206219922553427600000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk124_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk109 compactSamplesD6Chunk109_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk110 compactSamplesD6Chunk110_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk124_ledger : (compactLinkedCheck geometryD6Chunk124 priceD6Chunk124_scores priceD6Chunk124 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk124) 146932807680000000000000 2591401356720) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk124_checked : compactChargeCheck geometryD6Chunk124 priceD6Chunk124 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk124_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk124_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk124) 146932807680000000000000 2591401356720 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk124_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk125 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 268027942100278020000000⟩, ⟨0, 268027722617755980000000⟩)
  | .score2 => (⟨0, 308517804333421182023312⟩, ⟨0, 308517555841517618106940⟩)
  | .score3 => (⟨292075910899931500000000, 0⟩, ⟨292076132333653200000000, 0⟩)
  | .score4 => (⟨2008446486869442176100894, 0⟩, ⟨2008448002564946730858296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨308517555841517618106940, 0⟩, ⟨308517804333421182023312, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210813007880010140000000, 0⟩, ⟨210813168069703000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk125_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk110 compactSamplesD6Chunk110_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk111 compactSamplesD6Chunk111_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk111 compactSamplesD6Chunk111_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk125_ledger : (compactLinkedCheck geometryD6Chunk125 priceD6Chunk125_scores priceD6Chunk125 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk125) 146932807680000000000000 2540237819400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk125_checked : compactChargeCheck geometryD6Chunk125 priceD6Chunk125 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk125_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk125_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk125) 146932807680000000000000 2540237819400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk125_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk126 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 460432115774850900000000⟩, ⟨0, 460431728936290860000000⟩)
  | .score2 => (⟨0, 750333605136740459791250⟩, ⟨0, 750332974733340227272750⟩)
  | .score3 => (⟨537170350425672670000000, 0⟩, ⟨537170801737326050000000, 0⟩)
  | .score4 => (⟨1263628834977516769083686, 0⟩, ⟨1263629896634062630984090, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨750332974733340227272750, 0⟩, ⟨750333605136740459791250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153477242978763620000000, 0⟩, ⟨153477371924950300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk126_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk112 compactSamplesD6Chunk112_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk126_ledger : (compactLinkedCheck geometryD6Chunk126 priceD6Chunk126_scores priceD6Chunk126 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk126) 146932807680000000000000 2007486735120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk126_checked : compactChargeCheck geometryD6Chunk126 priceD6Chunk126 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk126_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk126_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk126) 146932807680000000000000 2007486735120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk126_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk127 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 175570186922815440000000⟩, ⟨0, 175570140784216140000000⟩)
  | .score2 => (⟨0, 286114297406538623141000⟩, ⟨0, 286114222217731494714750⟩)
  | .score3 => (⟨117046760522810760000000, 0⟩, ⟨117046791281876960000000, 0⟩)
  | .score4 => (⟨468837125651524757101578, 0⟩, ⟨468837248858626948729688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨286114222217731494714750, 0⟩, ⟨286114297406538623141000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58523380261405380000000, 0⟩, ⟨58523395640938480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk127_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk112 compactSamplesD6Chunk112_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk127_ledger : (compactLinkedCheck geometryD6Chunk127 priceD6Chunk127_scores priceD6Chunk127 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk127) 146932807680000000000000 758332391940) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk127_checked : compactChargeCheck geometryD6Chunk127 priceD6Chunk127 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk127_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk127_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk127) 146932807680000000000000 758332391940 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk127_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk128 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 262388690435682840000000⟩, ⟨0, 262388420111027760000000⟩)
  | .score2 => (⟨0, 427596262937459796813500⟩, ⟨0, 427595822408517409339000⟩)
  | .score3 => (⟨437314033518379600000000, 0⟩, ⟨437314484059471400000000, 0⟩)
  | .score4 => (⟨739546353880283684545800, 0⟩, ⟨739547115795054708989700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨427595822408517409339000, 0⟩, ⟨427596262937459796813500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87462806703675920000000, 0⟩, ⟨87462896811894280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk128_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk113 compactSamplesD6Chunk113_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk128_ledger : (compactLinkedCheck geometryD6Chunk128 priceD6Chunk128_scores priceD6Chunk128 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk128) 146932807680000000000000 1156311458640) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk128_checked : compactChargeCheck geometryD6Chunk128 priceD6Chunk128 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk128_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk128_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk128) 146932807680000000000000 1156311458640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk128_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk129 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 342413507435353680000000⟩, ⟨0, 342413292569555940000000⟩)
  | .score2 => (⟨0, 558007038777285888077000⟩, ⟨0, 558006688625714971872250⟩)
  | .score3 => (⟨513619938854333910000000, 0⟩, ⟨513620261153030520000000, 0⟩)
  | .score4 => (⟨879268062045818894820234, 0⟩, ⟨879268613790268302845448, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨558006688625714971872250, 0⟩, ⟨558007038777285888077000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨114137764189851980000000, 0⟩, ⟨114137835811784560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk129_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk113 compactSamplesD6Chunk113_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk129_ledger : (compactLinkedCheck geometryD6Chunk129 priceD6Chunk129_scores priceD6Chunk129 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk129) 146932807680000000000000 1516664783880) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk129_checked : compactChargeCheck geometryD6Chunk129 priceD6Chunk129 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk129_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk129_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk129) 146932807680000000000000 1516664783880 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk129_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk130 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 282368886104887680000000⟩, ⟨0, 282368851043266920000000⟩)
  | .score2 => (⟨0, 460156572555703022552000⟩, ⟨0, 460156515418263201450500⟩)
  | .score3 => (⟨282368851043266920000000, 0⟩, ⟨282368886104887680000000, 0⟩)
  | .score4 => (⟨704166367504675301067004, 0⟩, ⟨704166454940715211902016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨460156515418263201450500, 0⟩, ⟨460156572555703022552000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94122950347755640000000, 0⟩, ⟨94122962034962560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk130_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk114 compactSamplesD6Chunk114_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk130_ledger : (compactLinkedCheck geometryD6Chunk130 priceD6Chunk130_scores priceD6Chunk130 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk130) 146932807680000000000000 1237647491460) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk130_checked : compactChargeCheck geometryD6Chunk130 priceD6Chunk130 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk130_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk130_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk130) 146932807680000000000000 1237647491460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk130_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk131 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 224236814405313000000000⟩, ⟨0, 224236668897843600000000⟩)
  | .score2 => (⟨0, 365422852995318219762500⟩, ⟨0, 365422615872102117665000⟩)
  | .score3 => (⟨448473337795687200000000, 0⟩, ⟨448473628810626000000000, 0⟩)
  | .score4 => (⟨592417620034058091788600, 0⟩, ⟨592418004454630974975500, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨365422615872102117665000, 0⟩, ⟨365422852995318219762500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨74745556299281200000000, 0⟩, ⟨74745604801771000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk131_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk114 compactSamplesD6Chunk114_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk131_ledger : (compactLinkedCheck geometryD6Chunk131 priceD6Chunk131_scores priceD6Chunk131 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk131) 146932807680000000000000 1003743367560) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk131_checked : compactChargeCheck geometryD6Chunk131 priceD6Chunk131 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk131_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk131_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk131) 146932807680000000000000 1003743367560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk131_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk132 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1512298146421689000000000⟩, ⟨0, 1512296212027871040000000⟩)
  | .score2 => (⟨0, 1512297440682554003211800⟩, ⟨0, 1512295506289638760326848⟩)
  | .score3 => (⟨1180348132432866800000000, 0⟩, ⟨1180349681815068640000000, 0⟩)
  | .score4 => (⟨3956592445906000474057472, 0⟩, ⟨3956597485853070279409020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1512295506289638760326848, 0⟩, ⟨1512297440682554003211800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨504098737342623680000000, 0⟩, ⟨504099382140563000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk132_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk115 compactSamplesD6Chunk115_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk115 compactSamplesD6Chunk115_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk132_ledger : (compactLinkedCheck geometryD6Chunk132 priceD6Chunk132_scores priceD6Chunk132 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk132) 146932807680000000000000 6371109766800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk132_checked : compactChargeCheck geometryD6Chunk132 priceD6Chunk132 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk132_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk132_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk132) 146932807680000000000000 6371109766800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk132_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk133 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 334317537360880080000000⟩, ⟨0, 334317173138221760000000⟩)
  | .score2 => (⟨0, 397760552571838819285830⟩, ⟨0, 397760091521830587399176⟩)
  | .score3 => (⟨334317173138221760000000, 0⟩, ⟨334317537360880080000000, 0⟩)
  | .score4 => (⟨829800797238118880046060, 0⟩, ⟨829801747429458086065862, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨408609762197697033673000, 0⟩, ⟨408610207358597403027750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94428930711894140000000, 0⟩, ⟨94429037656641160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk133_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk116 compactSamplesD6Chunk116_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk116 compactSamplesD6Chunk116_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk133_ledger : (compactLinkedCheck geometryD6Chunk133 priceD6Chunk133_scores priceD6Chunk133 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk133) 146932807680000000000000 1231014349800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk133_checked : compactChargeCheck geometryD6Chunk133 priceD6Chunk133 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk133_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk133_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk133) 146932807680000000000000 1231014349800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk133_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk134 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1355093941676674500000000⟩, ⟨0, 1355093638666375860000000⟩)
  | .score2 => (⟨0, 1472200407286405112137500⟩, ⟨0, 1472200078090124802723500⟩)
  | .score3 => (⟨744933110698415640000000, 0⟩, ⟨744933239064422220000000, 0⟩)
  | .score4 => (⟨2296314365181731002625484, 0⟩, ⟨2296314872996537661742756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1472200078090124802723500, 0⟩, ⟨1472200407286405112137500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨301131919703639080000000, 0⟩, ⟨301131987039261000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk134_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk117 compactSamplesD6Chunk117_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk117 compactSamplesD6Chunk117_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk134_ledger : (compactLinkedCheck geometryD6Chunk134 priceD6Chunk134_scores priceD6Chunk134 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk134) 146932807680000000000000 3997768266000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk134_checked : compactChargeCheck geometryD6Chunk134 priceD6Chunk134 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk134_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk134_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk134) 146932807680000000000000 3997768266000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk134_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk135 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2019871736378130630000000⟩, ⟨0, 2019869611914765990000000⟩)
  | .score2 => (⟨0, 1404835004055401926732866⟩, ⟨0, 1404833533357094711428878⟩)
  | .score3 => (⟨513541918377254970000000, 0⟩, ⟨513542534251890090000000, 0⟩)
  | .score4 => (⟨3228454937863193242113278, 0⟩, ⟨3228458428738845650789474, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1417578240928420153311778, 0⟩, ⟨1417579698249944240444166, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨427697262944896940000000, 0⟩, ⟨427697725400799860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk135_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk118 compactSamplesD6Chunk118_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk118 compactSamplesD6Chunk118_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk119 compactSamplesD6Chunk119_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk135_ledger : (compactLinkedCheck geometryD6Chunk135 priceD6Chunk135_scores priceD6Chunk135 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk135) 146932807680000000000000 5500117134900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk135_checked : compactChargeCheck geometryD6Chunk135 priceD6Chunk135 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk135_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk135_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk135) 146932807680000000000000 5500117134900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk135_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk136 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7912390817491447680000000⟩, ⟨0, 7912383261897859680000000⟩)
  | .score2 => (⟨0, 3930198068220654591823848⟩, ⟨0, 3930194257038464801328128⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨10077284236366313282126648, 0⟩, ⟨10077293920781741879459200, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3956189784726168730499408, 0⟩, ⟨3956193562521199758662208, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1335441917325146760000000, 0⟩, ⟨1335443198053898320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk136_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk119 compactSamplesD6Chunk119_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk120 compactSamplesD6Chunk120_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk136_ledger : (compactLinkedCheck geometryD6Chunk136 priceD6Chunk136_scores priceD6Chunk136 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk136) 146932807680000000000000 16999627895100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk136_checked : compactChargeCheck geometryD6Chunk136 priceD6Chunk136 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk136_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk136_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk136) 146932807680000000000000 16999627895100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk136_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk137 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 249647758466897760000000⟩, ⟨0, 249647711354863340000000⟩)
  | .score2 => (⟨0, 314195879444285975148700⟩, ⟨0, 314195817760432943120864⟩)
  | .score3 => (⟨402310046699620509687062, 0⟩, ⟨402310128354845926839684, 0⟩)
  | .score4 => (⟨331685070685074961668086, 0⟩, ⟨331685135101298428081008, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨314195817760432943120864, 0⟩, ⟨314195879444285975148700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨2751551305765418, 0⟩, ⟨2751552005951488, 0⟩)
  | .rough => (⟨69290806103129380000000, 0⟩, ⟨69290819631603160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk137_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk120 compactSamplesD6Chunk120_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk121 compactSamplesD6Chunk121_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk121 compactSamplesD6Chunk121_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk137_ledger : (compactLinkedCheck geometryD6Chunk137 priceD6Chunk137_scores priceD6Chunk137 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk137) 146932807680000000000000 936143419500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk137_checked : compactChargeCheck geometryD6Chunk137 priceD6Chunk137 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk137_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk137_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk137) 146932807680000000000000 936143419500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk137_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk138 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 173974411860319520000000⟩, ⟨0, 173974370449521740000000⟩)
  | .score2 => (⟨0, 200105978344751251211160⟩, ⟨0, 200105930131031867329432⟩)
  | .score3 => (⟨253055183960338339150480, 0⟩, ⟨253055245789409407551430, 0⟩)
  | .score4 => (⟨202109757911876470174058, 0⟩, ⟨202109806192270250474038, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨200105930131031867329432, 0⟩, ⟨200105978344751251211160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4112952103262636, 0⟩, ⟨4112953130666378, 0⟩)
  | .rough => (⟨43020778296429620000000, 0⟩, ⟨43020788633396660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk138_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk122 compactSamplesD6Chunk122_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk122 compactSamplesD6Chunk122_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk123 compactSamplesD6Chunk123_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk138_ledger : (compactLinkedCheck geometryD6Chunk138 priceD6Chunk138_scores priceD6Chunk138 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk138) 146932807680000000000000 587753240850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk138_checked : compactChargeCheck geometryD6Chunk138 priceD6Chunk138 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk138_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk138_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk138) 146932807680000000000000 587753240850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk138_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk139 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1607975818061188200000000⟩, ⟨0, 1607974938460693700000000⟩)
  | .score2 => (⟨0, 1358124612766060001500408⟩, ⟨0, 1358123869982232328895984⟩)
  | .score3 => (⟨965621402360608594212838, 0⟩, ⟨965621930151868583751992, 0⟩)
  | .score4 => (⟨1627149375209728306883198, 0⟩, ⟨1627150265282590372278220, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1358123869982232328895984, 0⟩, ⟨1358124612766060001500408, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨321594987692138740000000, 0⟩, ⟨321595163612237640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk139_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk123 compactSamplesD6Chunk123_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk124 compactSamplesD6Chunk124_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk139_ledger : (compactLinkedCheck geometryD6Chunk139 priceD6Chunk139_scores priceD6Chunk139 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk139) 146932807680000000000000 4346176841550) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk139_checked : compactChargeCheck geometryD6Chunk139 priceD6Chunk139 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk139_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk139_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk139) 146932807680000000000000 4346176841550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk139_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk140 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1186539978103499000000000⟩, ⟨0, 1186539342499393200000000⟩)
  | .score2 => (⟨0, 1054840263632423354630016⟩, ⟨0, 1054839698647603071729344⟩)
  | .score3 => (⟨949646661276200206014400, 0⟩, ⟨949647169770201707802096, 0⟩)
  | .score4 => (⟨1154066464941348544849880, 0⟩, ⟨1154067083142228198356668, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1054839698647603071729344, 0⟩, ⟨1054840263632423354630016, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨237307868499878640000000, 0⟩, ⟨237307995620699800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk140_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk124 compactSamplesD6Chunk124_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk125 compactSamplesD6Chunk125_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk140_ledger : (compactLinkedCheck geometryD6Chunk140 priceD6Chunk140_scores priceD6Chunk140 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk140) 146932807680000000000000 3239981614350) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk140_checked : compactChargeCheck geometryD6Chunk140 priceD6Chunk140 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk140_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk140_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk140) 146932807680000000000000 3239981614350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk140_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk141 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 979810335038939500000000⟩, ⟨0, 979809420507037400000000⟩)
  | .score2 => (⟨0, 914489358625311921911080⟩, ⟨0, 914488505062471557935696⟩)
  | .score3 => (⟨979809400910848989859252, 0⟩, ⟨979810315442732799221210, 0⟩)
  | .score4 => (⟨914488485466283147794948, 0⟩, ⟨914489339029105221132290, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨914488505062471557935696, 0⟩, ⟨914489358625311921911080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨19596188410140748, 0⟩, ⟨19596206700778790, 0⟩)
  | .rough => (⟨195961884101407480000000, 0⟩, ⟨195962067007787900000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk141_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk125 compactSamplesD6Chunk125_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk141_ledger : (compactLinkedCheck geometryD6Chunk141 priceD6Chunk141_scores priceD6Chunk141 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk141) 146932807680000000000000 2713051814850) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk141_checked : compactChargeCheck geometryD6Chunk141 priceD6Chunk141 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk141_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk141_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk141) 146932807680000000000000 2713051814850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk141_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk142 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1019871121054466200000000⟩, ⟨0, 1019870736596179400000000⟩)
  | .score2 => (⟨0, 904490814985935390401928⟩, ⟨0, 904490459939063048979984⟩)
  | .score3 => (⟨825232867100065518076412, 0⟩, ⟨825233254209793948910676, 0⟩)
  | .score4 => (⟨1009350072469199258436420, 0⟩, ⟨1009350451104113621521316, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨904490459939063048979984, 0⟩, ⟨904490814985935390401928, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨3722169994993642, 0⟩, ⟨3722173927958154, 0⟩)
  | .rough => (⟨203974147319235880000000, 0⟩, ⟨203974224210893240000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk142_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk126 compactSamplesD6Chunk126_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk126 compactSamplesD6Chunk126_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk127 compactSamplesD6Chunk127_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk142_ledger : (compactLinkedCheck geometryD6Chunk142 priceD6Chunk142_scores priceD6Chunk142 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk142) 146932807680000000000000 2773674006300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk142_checked : compactChargeCheck geometryD6Chunk142 priceD6Chunk142 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk142_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk142_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk142) 146932807680000000000000 2773674006300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk142_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk143 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 438674678832945000000000⟩, ⟨0, 438674538252120700000000⟩)
  | .score2 => (⟨0, 404013199251567982603936⟩, ⟨0, 404013068654653112762252⟩)
  | .score3 => (⟨424458438776288063773074, 0⟩, ⟨424458577637679777603084, 0⟩)
  | .score4 => (⟨407219016895510494294846, 0⟩, ⟨407219147838251605143880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨404013068654653112762252, 0⟩, ⟨404013199251567982603936, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨8173192687707566, 0⟩, ⟨8173195434569436, 0⟩)
  | .rough => (⟨86734410854866060000000, 0⟩, ⟨86734438863106560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk143_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk127 compactSamplesD6Chunk127_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk128 compactSamplesD6Chunk128_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk128 compactSamplesD6Chunk128_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk143_ledger : (compactLinkedCheck geometryD6Chunk143 priceD6Chunk143_scores priceD6Chunk143 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk143) 146932807680000000000000 1192884607800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk143_checked : compactChargeCheck geometryD6Chunk143 priceD6Chunk143 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk143_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk143_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk143) 146932807680000000000000 1192884607800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk143_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk144 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2821806442225570200000000⟩, ⟨0, 2821804840563247920000000⟩)
  | .score2 => (⟨0, 2090778138129573495996516⟩, ⟨0, 2090776951640847168628088⟩)
  | .score3 => (⟨1412557842918683589830876, 0⟩, ⟨1412558643967548739678706, 0⟩)
  | .score4 => (⟨2287180941242512888152148, 0⟩, ⟨2287182239423261810309098, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2090776951640847168628088, 0⟩, ⟨2090778138129573495996516, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨470300806760541320000000, 0⟩, ⟨470301073704261700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk144_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk129 compactSamplesD6Chunk129_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk129 compactSamplesD6Chunk129_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk144_ledger : (compactLinkedCheck geometryD6Chunk144 priceD6Chunk144_scores priceD6Chunk144 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk144) 146932807680000000000000 6462585102600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk144_checked : compactChargeCheck geometryD6Chunk144 priceD6Chunk144 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk144_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk144_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk144) 146932807680000000000000 6462585102600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk144_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk145 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2328115839069716040000000⟩, ⟨0, 2328113704390202760000000⟩)
  | .score2 => (⟨0, 1810756194625907369624968⟩, ⟨0, 1810754534320141073505992⟩)
  | .score3 => (⟨1552075764124906766829954, 0⟩, ⟨1552077187244546708838066, 0⟩)
  | .score4 => (⟨1810754495518246000335946, 0⟩, ⟨1810756155823976718463034, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1810754534320141073505992, 0⟩, ⟨1810756194625907369624968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨38801895073170046, 0⟩, ⟨38801930651161934, 0⟩)
  | .rough => (⟨388018950731700460000000, 0⟩, ⟨388019306511619340000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk145_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk130 compactSamplesD6Chunk130_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk145_ledger : (compactLinkedCheck geometryD6Chunk145 priceD6Chunk145_scores priceD6Chunk145 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk145) 146932807680000000000000 5408725503600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk145_checked : compactChargeCheck geometryD6Chunk145 priceD6Chunk145 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk145_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk145_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk145) 146932807680000000000000 5408725503600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk145_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk146 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 456593036934242780000000⟩, ⟨0, 456592764379120280000000⟩)
  | .score2 => (⟨0, 370148646014904385388884⟩, ⟨0, 370148424004855454042692⟩)
  | .score3 => (⟨411101437881262409700262, 0⟩, ⟨411101687440602712887352, 0⟩)
  | .score4 => (⟨370958421460896150162154, 0⟩, ⟨370958643501727016998816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨370148424004855454042692, 0⟩, ⟨370148646014904385388884, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨7397253063225498, 0⟩, ⟨7397257597729422, 0⟩)
  | .rough => (⟨75795042144482180000000, 0⟩, ⟨75795087558791000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk146_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk130 compactSamplesD6Chunk130_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk131 compactSamplesD6Chunk131_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk146_ledger : (compactLinkedCheck geometryD6Chunk146 priceD6Chunk146_scores priceD6Chunk146 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk146) 146932807680000000000000 1080400959720) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk146_checked : compactChargeCheck geometryD6Chunk146 priceD6Chunk146 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk146_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk146_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk146) 146932807680000000000000 1080400959720 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk146_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk147 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 308049623504802620000000⟩, ⟨0, 308049390863848060000000⟩)
  | .score2 => (⟨0, 205366351126137774231832⟩, ⟨0, 205366196032216811384216⟩)
  | .score3 => (⟨117352145966709824153828, 0⟩, ⟨117352234591833155192356, 0⟩)
  | .score4 => (⟨215145536395286115666234, 0⟩, ⟨215145698874630145417818, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨205366196032216811384216, 0⟩, ⟨205366351126137774231832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44007055837692580000000, 0⟩, ⟨44007089072114660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk147_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk131 compactSamplesD6Chunk131_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk147_ledger : (compactLinkedCheck geometryD6Chunk147 priceD6Chunk147_scores priceD6Chunk147 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk147) 146932807680000000000000 628559891460) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk147_checked : compactChargeCheck geometryD6Chunk147 priceD6Chunk147 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk147_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk147_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk147) 146932807680000000000000 628559891460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk147_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_misc : geometryD6Chunk148Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_vertices01 : sliceAll geometryD6Chunk148Packet.geometry.vertices (geometryD6Chunk148Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_vertices02 : sliceAll geometryD6Chunk148Packet.geometry.vertices (geometryD6Chunk148Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_vertices03 : sliceAll geometryD6Chunk148Packet.geometry.vertices (geometryD6Chunk148Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_vertices04 : sliceAll geometryD6Chunk148Packet.geometry.vertices (geometryD6Chunk148Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_vertices_all : sliceLedger geometryD6Chunk148Packet.geometry.vertices (geometryD6Chunk148Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk148_vertices01, geometryD6Chunk148_vertices02, geometryD6Chunk148_vertices03, geometryD6Chunk148_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes01 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes02 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes03 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes04 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes05 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes06 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes07 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes08 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes09 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes10 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes11 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes12 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes13 : sliceAll geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_planes_all : sliceLedger geometryD6Chunk148Packet.geometry.planes (fun G => G.check geometryD6Chunk148Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk148_planes01, geometryD6Chunk148_planes02, geometryD6Chunk148_planes03, geometryD6Chunk148_planes04, geometryD6Chunk148_planes05, geometryD6Chunk148_planes06, geometryD6Chunk148_planes07, geometryD6Chunk148_planes08, geometryD6Chunk148_planes09, geometryD6Chunk148_planes10, geometryD6Chunk148_planes11, geometryD6Chunk148_planes12, geometryD6Chunk148_planes13] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs01 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs02 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs03 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs04 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs05 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs06 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs07 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs08 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs09 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs10 : sliceAll (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 45 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_pairs_all : sliceLedger (List.range geometryD6Chunk148Packet.geometry.faces.length) geometryD6Chunk148Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk148_pairs01, geometryD6Chunk148_pairs02, geometryD6Chunk148_pairs03, geometryD6Chunk148_pairs04, geometryD6Chunk148_pairs05, geometryD6Chunk148_pairs06, geometryD6Chunk148_pairs07, geometryD6Chunk148_pairs08, geometryD6Chunk148_pairs09, geometryD6Chunk148_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows01 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows02 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows03 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows04 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows05 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows06 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows07 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows08 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows09 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows10 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows11 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows12 : sliceAll (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 44 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk148_rows_all : sliceLedger (List.finRange geometryD6Chunk148Packet.masses.length) (geometryD6Chunk148Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk148_rows01, geometryD6Chunk148_rows02, geometryD6Chunk148_rows03, geometryD6Chunk148_rows04, geometryD6Chunk148_rows05, geometryD6Chunk148_rows06, geometryD6Chunk148_rows07, geometryD6Chunk148_rows08, geometryD6Chunk148_rows09, geometryD6Chunk148_rows10, geometryD6Chunk148_rows11, geometryD6Chunk148_rows12] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk149 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21699863539467120000000⟩, ⟨0, 21699852423207840000000⟩)
  | .score2 => (⟨0, 15155455634260029383184⟩, ⟨0, 15155447870525753793888⟩)
  | .score3 => (⟨12769321675976987702070, 0⟩, ⟨12769328229836408129082, 0⟩)
  | .score4 => (⟨15942502989347969058988, 0⟩, ⟨15942511147953486357436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨15155447870525753793888, 0⟩, ⟨15155455634260029383184, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3099978917601120000000, 0⟩, ⟨3099980505638160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk149_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk132 compactSamplesD6Chunk132_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk133 compactSamplesD6Chunk133_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk149_ledger : (compactLinkedCheck geometryD6Chunk149 priceD6Chunk149_scores priceD6Chunk149 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk149) 146932807680000000000000 45339605820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk149_checked : compactChargeCheck geometryD6Chunk149 priceD6Chunk149 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk149_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk149_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk149) 146932807680000000000000 45339605820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk149_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_misc : geometryD6Chunk150Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_vertices01 : sliceAll geometryD6Chunk150Packet.geometry.vertices (geometryD6Chunk150Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_vertices02 : sliceAll geometryD6Chunk150Packet.geometry.vertices (geometryD6Chunk150Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_vertices03 : sliceAll geometryD6Chunk150Packet.geometry.vertices (geometryD6Chunk150Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_vertices_all : sliceLedger geometryD6Chunk150Packet.geometry.vertices (geometryD6Chunk150Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk150_vertices01, geometryD6Chunk150_vertices02, geometryD6Chunk150_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes01 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes02 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes03 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes04 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes05 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes06 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes07 : sliceAll geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_planes_all : sliceLedger geometryD6Chunk150Packet.geometry.planes (fun G => G.check geometryD6Chunk150Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk150_planes01, geometryD6Chunk150_planes02, geometryD6Chunk150_planes03, geometryD6Chunk150_planes04, geometryD6Chunk150_planes05, geometryD6Chunk150_planes06, geometryD6Chunk150_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs01 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs02 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs03 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs04 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs05 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs06 : sliceAll (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 25 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_pairs_all : sliceLedger (List.range geometryD6Chunk150Packet.geometry.faces.length) geometryD6Chunk150Packet.pairTests 0 [5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk150_pairs01, geometryD6Chunk150_pairs02, geometryD6Chunk150_pairs03, geometryD6Chunk150_pairs04, geometryD6Chunk150_pairs05, geometryD6Chunk150_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows01 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows02 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows03 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows04 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows05 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows06 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows07 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows08 : sliceAll (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk150_rows_all : sliceLedger (List.finRange geometryD6Chunk150Packet.masses.length) (geometryD6Chunk150Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk150_rows01, geometryD6Chunk150_rows02, geometryD6Chunk150_rows03, geometryD6Chunk150_rows04, geometryD6Chunk150_rows05, geometryD6Chunk150_rows06, geometryD6Chunk150_rows07, geometryD6Chunk150_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk151 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36268129151611650000000⟩, ⟨0, 36268107631463400000000⟩)
  | .score2 => (⟨0, 23641439950784918050428⟩, ⟨0, 23641425922840701309488⟩)
  | .score3 => (⟨16119158786125477193496, 0⟩, ⟨16119168350635714881726, 0⟩)
  | .score4 => (⟨25790646417319422481304, 0⟩, ⟨25790661720531269204574, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23641425922840701309488, 0⟩, ⟨23641439950784918050428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4835747684195120000000, 0⟩, ⟨4835750553548220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk151_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk134 compactSamplesD6Chunk134_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk151_ledger : (compactLinkedCheck geometryD6Chunk151 priceD6Chunk151_scores priceD6Chunk151 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk151) 146932807680000000000000 71251488000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk151_checked : compactChargeCheck geometryD6Chunk151 priceD6Chunk151 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk151_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk151_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk151) 146932807680000000000000 71251488000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk151_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk152 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36558834838591350000000⟩, ⟨0, 36558809826752400000000⟩)
  | .score2 => (⟨0, 23830936933476037968532⟩, ⟨0, 23830920629467465503968⟩)
  | .score3 => (⟨17873195590333974873312, 0⟩, ⟨17873207818343905879188, 0⟩)
  | .score4 => (⟨24914144028561006105040, 0⟩, ⟨24914161073660695413710, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23830920629467465503968, 0⟩, ⟨23830936933476037968532, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4874507976900320000000, 0⟩, ⟨4874511311812180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk152_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk134 compactSamplesD6Chunk134_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk152_ledger : (compactLinkedCheck geometryD6Chunk152 priceD6Chunk152_scores priceD6Chunk152 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk152) 146932807680000000000000 71524555200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk152_checked : compactChargeCheck geometryD6Chunk152 priceD6Chunk152 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk152_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk152_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk152) 146932807680000000000000 71524555200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk152_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_misc : geometryD6Chunk153Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_vertices01 : sliceAll geometryD6Chunk153Packet.geometry.vertices (geometryD6Chunk153Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_vertices02 : sliceAll geometryD6Chunk153Packet.geometry.vertices (geometryD6Chunk153Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_vertices03 : sliceAll geometryD6Chunk153Packet.geometry.vertices (geometryD6Chunk153Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_vertices_all : sliceLedger geometryD6Chunk153Packet.geometry.vertices (geometryD6Chunk153Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk153_vertices01, geometryD6Chunk153_vertices02, geometryD6Chunk153_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes01 : sliceAll geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes02 : sliceAll geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes03 : sliceAll geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes04 : sliceAll geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes05 : sliceAll geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_planes_all : sliceLedger geometryD6Chunk153Packet.geometry.planes (fun G => G.check geometryD6Chunk153Packet.geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk153_planes01, geometryD6Chunk153_planes02, geometryD6Chunk153_planes03, geometryD6Chunk153_planes04, geometryD6Chunk153_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs01 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs02 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs03 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs04 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs05 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs06 : sliceAll (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_pairs_all : sliceLedger (List.range geometryD6Chunk153Packet.geometry.faces.length) geometryD6Chunk153Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk153_pairs01, geometryD6Chunk153_pairs02, geometryD6Chunk153_pairs03, geometryD6Chunk153_pairs04, geometryD6Chunk153_pairs05, geometryD6Chunk153_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows01 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows02 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows03 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows04 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows05 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows06 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows07 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows08 : sliceAll (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk153_rows_all : sliceLedger (List.finRange geometryD6Chunk153Packet.masses.length) (geometryD6Chunk153Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk153_rows01, geometryD6Chunk153_rows02, geometryD6Chunk153_rows03, geometryD6Chunk153_rows04, geometryD6Chunk153_rows05, geometryD6Chunk153_rows06, geometryD6Chunk153_rows07, geometryD6Chunk153_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk154 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 806705972012821800000000⟩, ⟨0, 806705795800676760000000⟩)
  | .score2 => (⟨0, 564636482356948759590780⟩, ⟨0, 564636358542616051941288⟩)
  | .score3 => (⟨165836847120771532578788, 0⟩, ⟨165836885442919019855602, 0⟩)
  | .score4 => (⟨742523621725412736202042, 0⟩, ⟨742523783531905829593582, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨564636358542616051941288, 0⟩, ⟨564636482356948759590780, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨134450965966779460000000, 0⟩, ⟨134450995335470300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk154_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk135 compactSamplesD6Chunk135_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk136 compactSamplesD6Chunk136_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk136 compactSamplesD6Chunk136_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk154_ledger : (compactLinkedCheck geometryD6Chunk154 priceD6Chunk154_scores priceD6Chunk154 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk154) 146932807680000000000000 1860701421600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk154_checked : compactChargeCheck geometryD6Chunk154 priceD6Chunk154 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk154_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk154_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk154) 146932807680000000000000 1860701421600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk154_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk155 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1251153151652269800000000⟩, ⟨0, 1251152850461961960000000⟩)
  | .score2 => (⟨0, 865045733969807113517060⟩, ⟨0, 865045528241111760333868⟩)
  | .score3 => (⟨139247653334375360000000, 0⟩, ⟨139247675542899400000000, 0⟩)
  | .score4 => (⟨1207664406289059814265754, 0⟩, ⟨1207664699232501869617410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨865045528241111760333868, 0⟩, ⟨865045733969807113517060, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨208525475076993660000000, 0⟩, ⟨208525525275378300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk155_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk137 compactSamplesD6Chunk137_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk137 compactSamplesD6Chunk137_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk155_ledger : (compactLinkedCheck geometryD6Chunk155 priceD6Chunk155_scores priceD6Chunk155 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk155) 146932807680000000000000 2863871043300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk155_checked : compactChargeCheck geometryD6Chunk155 priceD6Chunk155 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk155_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk155_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk155) 146932807680000000000000 2863871043300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk155_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk156 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1131047071961950200000000⟩, ⟨0, 1131046812658429200000000⟩)
  | .score2 => (⟨0, 807429877237731286371396⟩, ⟨0, 807429688890602209455120⟩)
  | .score3 => (⟨339817282415437789328334, 0⟩, ⟨339817371511264324925194, 0⟩)
  | .score4 => (⟨1002910314419279532681144, 0⟩, ⟨1002910543734250122077666, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨807429688890602209455120, 0⟩, ⟨807429877237731286371396, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨188507802109738200000000, 0⟩, ⟨188507845326991700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk156_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk138 compactSamplesD6Chunk138_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk138 compactSamplesD6Chunk138_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk139 compactSamplesD6Chunk139_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk139 compactSamplesD6Chunk139_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk156_ledger : (compactLinkedCheck geometryD6Chunk156 priceD6Chunk156_scores priceD6Chunk156 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk156) 146932807680000000000000 2609616157200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk156_checked : compactChargeCheck geometryD6Chunk156 priceD6Chunk156 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk156_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk156_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk156) 146932807680000000000000 2609616157200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk156_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk157 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1553904410961484440000000⟩, ⟨0, 1553904048234775200000000⟩)
  | .score2 => (⟨0, 1151039930327815464827820⟩, ⟨0, 1151039661641451499035600⟩)
  | .score3 => (⟨598717947878504145809360, 0⟩, ⟨598718085784924299390816, 0⟩)
  | .score4 => (⟨1378286198122826999524520, 0⟩, ⟨1378286521089775034636078, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1151039661641451499035600, 0⟩, ⟨1151039930327815464827820, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨258984008039129200000000, 0⟩, ⟨258984068493580740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk157_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk140 compactSamplesD6Chunk140_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk140 compactSamplesD6Chunk140_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk157_ledger : (compactLinkedCheck geometryD6Chunk157 priceD6Chunk157_scores priceD6Chunk157 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk157) 146932807680000000000000 3601821937050) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk157_checked : compactChargeCheck geometryD6Chunk157 priceD6Chunk157 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk157_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk157_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk157) 146932807680000000000000 3601821937050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk157_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk158 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3613247791353509280000000⟩, ⟨0, 3613245392795242920000000⟩)
  | .score2 => (⟨0, 2505856510295582203264524⟩, ⟨0, 2505854837516135636532500⟩)
  | .score3 => (⟨1038821933251104113412618, 0⟩, ⟨1038822664846037337441512, 0⟩)
  | .score4 => (⟨3079409834864151636915814, 0⟩, ⟨3079411870799628793669564, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2505854837516135636532500, 0⟩, ⟨2505856510295582203264524, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨602207565465873820000000, 0⟩, ⟨602207965225584880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk158_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk141 compactSamplesD6Chunk141_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk141 compactSamplesD6Chunk141_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk158_ledger : (compactLinkedCheck geometryD6Chunk158 priceD6Chunk158_scores priceD6Chunk158 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk158) 146932807680000000000000 8163845316000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk158_checked : compactChargeCheck geometryD6Chunk158 priceD6Chunk158 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk158_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk158_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk158) 146932807680000000000000 8163845316000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk158_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk159 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2596793248654812720000000⟩, ⟨0, 2596790536380373800000000⟩)
  | .score2 => (⟨0, 1923728255206026270863416⟩, ⟨0, 1923726245890301657129884⟩)
  | .score3 => (⟨1298930201720497279497294, 0⟩, ⟨1298931558530273408553404, 0⟩)
  | .score4 => (⟨2104759981414243378636902, 0⟩, ⟨2104762179781056043348372, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1923726245890301657129884, 0⟩, ⟨1923728255206026270863416, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨432798422730062300000000, 0⟩, ⟨432798874775802120000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk159_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk142 compactSamplesD6Chunk142_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk142 compactSamplesD6Chunk142_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk159_ledger : (compactLinkedCheck geometryD6Chunk159 priceD6Chunk159_scores priceD6Chunk159 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk159) 146932807680000000000000 5947192890810) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk159_checked : compactChargeCheck geometryD6Chunk159 priceD6Chunk159 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk159_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk159_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk159) 146932807680000000000000 5947192890810 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk159_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk160 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 453251849590552920000000⟩, ⟨0, 453251671598642880000000⟩)
  | .score2 => (⟨0, 352529105553311260087064⟩, ⟨0, 352528967115202515887296⟩)
  | .score3 => (⟨251806481703403424451984, 0⟩, ⟨251806580587796902274706, 0⟩)
  | .score4 => (⟨386103154099783968512560, 0⟩, ⟨386103305722474356610790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨352528967115202515887296, 0⟩, ⟨352529105553311260087064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨75541945266440480000000, 0⟩, ⟨75541974931758820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk160_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk143 compactSamplesD6Chunk143_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk160_ledger : (compactLinkedCheck geometryD6Chunk160 priceD6Chunk160_scores priceD6Chunk160 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk160) 146932807680000000000000 1077126093180) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk160_checked : compactChargeCheck geometryD6Chunk160 priceD6Chunk160 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk160_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk160_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk160) 146932807680000000000000 1077126093180 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk160_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_misc : geometryD6Chunk161Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_vertices01 : sliceAll geometryD6Chunk161Packet.geometry.vertices (geometryD6Chunk161Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_vertices02 : sliceAll geometryD6Chunk161Packet.geometry.vertices (geometryD6Chunk161Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_vertices03 : sliceAll geometryD6Chunk161Packet.geometry.vertices (geometryD6Chunk161Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_vertices_all : sliceLedger geometryD6Chunk161Packet.geometry.vertices (geometryD6Chunk161Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk161_vertices01, geometryD6Chunk161_vertices02, geometryD6Chunk161_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes01 : sliceAll geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes02 : sliceAll geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes03 : sliceAll geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes04 : sliceAll geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes05 : sliceAll geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_planes_all : sliceLedger geometryD6Chunk161Packet.geometry.planes (fun G => G.check geometryD6Chunk161Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk161_planes01, geometryD6Chunk161_planes02, geometryD6Chunk161_planes03, geometryD6Chunk161_planes04, geometryD6Chunk161_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs01 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs02 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs03 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs04 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs05 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs06 : sliceAll (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_pairs_all : sliceLedger (List.range geometryD6Chunk161Packet.geometry.faces.length) geometryD6Chunk161Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk161_pairs01, geometryD6Chunk161_pairs02, geometryD6Chunk161_pairs03, geometryD6Chunk161_pairs04, geometryD6Chunk161_pairs05, geometryD6Chunk161_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows01 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows02 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows03 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows04 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows05 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows06 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows07 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows08 : sliceAll (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk161_rows_all : sliceLedger (List.finRange geometryD6Chunk161Packet.masses.length) (geometryD6Chunk161Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk161_rows01, geometryD6Chunk161_rows02, geometryD6Chunk161_rows03, geometryD6Chunk161_rows04, geometryD6Chunk161_rows05, geometryD6Chunk161_rows06, geometryD6Chunk161_rows07, geometryD6Chunk161_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk162 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 231653199729181800000000⟩, ⟨0, 231653122561736880000000⟩)
  | .score2 => (⟨0, 180174654274137021755560⟩, ⟨0, 180174594255032058242096⟩)
  | .score3 => (⟨141565794547137842647368, 0⟩, ⟨141565841705019991897980, 0⟩)
  | .score4 => (⟨188754334816236483095604, 0⟩, ⟨188754397693393390235190, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨180174594255032058242096, 0⟩, ⟨180174654274137021755560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38608853760289480000000, 0⟩, ⟨38608866621530300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk162_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk144 compactSamplesD6Chunk144_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk162_ledger : (compactLinkedCheck geometryD6Chunk162 priceD6Chunk162_scores priceD6Chunk162 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk162) 146932807680000000000000 550100634300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk162_checked : compactChargeCheck geometryD6Chunk162 priceD6Chunk162 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk162_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk162_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk162) 146932807680000000000000 550100634300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk162_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk163 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2895698422110511920000000⟩, ⟨0, 2895695828567671080000000⟩)
  | .score2 => (⟨0, 2252209176026339421874864⟩, ⟨0, 2252207158826986079013736⟩)
  | .score3 => (⟨1930463837450183577205482, 0⟩, ⟨1930465566478700911491468, 0⟩)
  | .score4 => (⟨2252207110565388936219218, 0⟩, ⟨2252209127764699053366332, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2252207158826986079013736, 0⟩, ⟨2252209176026339421874864, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨48261597142794518, 0⟩, ⟨48261640368508532, 0⟩)
  | .rough => (⟨482615971427945180000000, 0⟩, ⟨482616403685085320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk163_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk144 compactSamplesD6Chunk144_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk163_ledger : (compactLinkedCheck geometryD6Chunk163 priceD6Chunk163_scores priceD6Chunk163 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk163) 146932807680000000000000 6774093300300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk163_checked : compactChargeCheck geometryD6Chunk163 priceD6Chunk163 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk163_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk163_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk163) 146932807680000000000000 6774093300300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk163_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk164 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9429686086145280000000⟩, ⟨0, 9429685622950080000000⟩)
  | .score2 => (⟨0, 7683445582085162326912⟩, ⟨0, 7683445204666966156832⟩)
  | .score3 => (⟨7597223324680804003584, 0⟩, ⟨7597223697822414762396, 0⟩)
  | .score4 => (⟨8381215051413545072496, 0⟩, ⟨8381215463134387870168, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7683445204666966156832, 0⟩, ⟨7683445582085162326912, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1571614270491680000000, 0⟩, ⟨1571614347690880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk164_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk145 compactSamplesD6Chunk145_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk145 compactSamplesD6Chunk145_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk164_ledger : (compactLinkedCheck geometryD6Chunk164 priceD6Chunk164_scores priceD6Chunk164 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk164) 146932807680000000000000 23123005110) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk164_checked : compactChargeCheck geometryD6Chunk164 priceD6Chunk164 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk164_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk164_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk164) 146932807680000000000000 23123005110 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk164_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk165 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19097014623243600000000⟩, ⟨0, 19097003824162320000000⟩)
  | .score2 => (⟨0, 15560525694865230528440⟩, ⟨0, 15560516895616496967128⟩)
  | .score3 => (⟨14847926381466210080484, 0⟩, ⟨14847934488805089277692, 0⟩)
  | .score4 => (⟨17332290003377001797852, 0⟩, ⟨17332299997171409253212, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨15560516895616496967128, 0⟩, ⟨15560525694865230528440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3182833970693720000000, 0⟩, ⟨3182835770540600000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk165_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk146 compactSamplesD6Chunk146_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk146 compactSamplesD6Chunk146_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk165_ledger : (compactLinkedCheck geometryD6Chunk165 priceD6Chunk165_scores priceD6Chunk165 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk165) 146932807680000000000000 46893213090) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk165_checked : compactChargeCheck geometryD6Chunk165 priceD6Chunk165 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk165_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk165_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk165) 146932807680000000000000 46893213090 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk165_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk166 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1215050456079262920000000⟩, ⟨0, 1215050212769219160000000⟩)
  | .score2 => (⟨0, 583656070358352493632428⟩, ⟨0, 583655949470984366594104⟩)
  | .score3 => (⟨117269175279648328405134, 0⟩, ⟨117269207279543490215028, 0⟩)
  | .score4 => (⟨1213537014866404905137378, 0⟩, ⟨1213537256547745623023666, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨583655949470984366594104, 0⟩, ⟨583656070358352493632428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨1963526033068526, 0⟩, ⟨1963526606801742, 0⟩)
  | .rough => (⟨202508368794869860000000, 0⟩, ⟨202508409346543820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk166_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk147 compactSamplesD6Chunk147_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk147 compactSamplesD6Chunk147_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk148 compactSamplesD6Chunk148_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk166_ledger : (compactLinkedCheck geometryD6Chunk166 priceD6Chunk166_scores priceD6Chunk166 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk166) 146932807680000000000000 2740834680600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk166_checked : compactChargeCheck geometryD6Chunk166 priceD6Chunk166 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk166_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk166_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk166) 146932807680000000000000 2740834680600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk166_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk167 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2271791404807433900000000⟩, ⟨0, 2271790836676969820000000⟩)
  | .score2 => (⟨0, 1058698131250832860202644⟩, ⟨0, 1058697822396324088074362⟩)
  | .score3 => (⟨378414960653060964845888, 0⟩, ⟨378415075584402851459558, 0⟩)
  | .score4 => (⟨2038603942078808155931808, 0⟩, ⟨2038604406198903699088762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1058697822396324088074362, 0⟩, ⟨1058698131250832860202644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨372505116357216280000000, 0⟩, ⟨372505204001601540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk167_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk148 compactSamplesD6Chunk148_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk149 compactSamplesD6Chunk149_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk149 compactSamplesD6Chunk149_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk167_ledger : (compactLinkedCheck geometryD6Chunk167 priceD6Chunk167_scores priceD6Chunk167 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk167) 146932807680000000000000 4983309825300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk167_checked : compactChargeCheck geometryD6Chunk167 priceD6Chunk167 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk167_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk167_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk167) 146932807680000000000000 4983309825300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk167_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk168 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2695203722260636720000000⟩, ⟨0, 2695200788172982880000000⟩)
  | .score2 => (⟨0, 1711239902425033006535280⟩, ⟨0, 1711238039512842364305120⟩)
  | .score3 => (⟨513371565865326319176272, 0⟩, ⟨513372124739151173996968, 0⟩)
  | .score4 => (⟨2043554410054019432321104, 0⟩, ⟨2043556634737163931665576, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1711238039512842364305120, 0⟩, ⟨1711239902425033006535280, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨385028684024711840000000, 0⟩, ⟨385029103180090960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk168_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk150 compactSamplesD6Chunk150_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk168_ledger : (compactLinkedCheck geometryD6Chunk168 priceD6Chunk168_scores priceD6Chunk168 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk168) 146932807680000000000000 5443481755800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk168_checked : compactChargeCheck geometryD6Chunk168 priceD6Chunk168 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk168_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk168_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk168) 146932807680000000000000 5443481755800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk168_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk169 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3259529535372899460000000⟩, ⟨0, 3259526474891265320000000⟩)
  | .score2 => (⟨0, 2069541889540190770671540⟩, ⟨0, 2069539946377879987516680⟩)
  | .score3 => (⟨465646639270180760000000, 0⟩, ⟨465647076481842780000000, 0⟩)
  | .score4 => (⟨2574914299664666540471828, 0⟩, ⟨2574916717340357875685634, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2069539946377879987516680, 0⟩, ⟨2069541889540190770671540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨465646639270180760000000, 0⟩, ⟨465647076481842780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk169_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk150 compactSamplesD6Chunk150_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk169_ledger : (compactLinkedCheck geometryD6Chunk169 priceD6Chunk169_scores priceD6Chunk169 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk169) 146932807680000000000000 6507306636300) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk169_checked : compactChargeCheck geometryD6Chunk169 priceD6Chunk169 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk169_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk169_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk169) 146932807680000000000000 6507306636300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk169_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk170 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9636843374088174580000000⟩, ⟨0, 9636840051385136240000000⟩)
  | .score2 => (⟨0, 6118628725151795556408420⟩, ⟨0, 6118626615499758437987760⟩)
  | .score3 => (⟨2294485634740841472522512, 0⟩, ⟨2294486425860580861065004, 0⟩)
  | .score4 => (⟨7000910848437950049276888, 0⟩, ⟨7000913262294320313378546, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨6118626615499758437987760, 0⟩, ⟨6118628725151795556408420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1376691435912162320000000, 0⟩, ⟨1376691910584024940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk170_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk151 compactSamplesD6Chunk151_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk170_ledger : (compactLinkedCheck geometryD6Chunk170 priceD6Chunk170_scores priceD6Chunk170 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk170) 146932807680000000000000 19320996490200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk170_checked : compactChargeCheck geometryD6Chunk170 priceD6Chunk170 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk170_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk170_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk170) 146932807680000000000000 19320996490200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk170_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk172 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 164036209561683760000000⟩, ⟨0, 164036190213693420000000⟩)
  | .score2 => (⟨0, 109357438671630979456736⟩, ⟨0, 109357425772974806654712⟩)
  | .score3 => (⟨62489975662014729393396, 0⟩, ⟨62489983032677531793488, 0⟩)
  | .score4 => (⟨114564921010872863875938, 0⟩, ⟨114564934523750614411464, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨109357425772974806654712, 0⟩, ⟨109357438671630979456736, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23433741459099060000000, 0⟩, ⟨23433744223097680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD6Chunk172_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk152 compactSamplesD6Chunk152_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk172_ledger : (compactLinkedCheck geometryD6Chunk172 priceD6Chunk172_scores priceD6Chunk172 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk172) 146932807680000000000000 339796774980) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk172_checked : compactChargeCheck geometryD6Chunk172 priceD6Chunk172 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk172_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD6Chunk172_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk172) 146932807680000000000000 339796774980 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk172_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_misc : geometryD6Chunk171Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_vertices01 : sliceAll geometryD6Chunk171Packet.geometry.vertices (geometryD6Chunk171Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_vertices02 : sliceAll geometryD6Chunk171Packet.geometry.vertices (geometryD6Chunk171Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_vertices03 : sliceAll geometryD6Chunk171Packet.geometry.vertices (geometryD6Chunk171Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_vertices_all : sliceLedger geometryD6Chunk171Packet.geometry.vertices (geometryD6Chunk171Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk171_vertices01, geometryD6Chunk171_vertices02, geometryD6Chunk171_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes01 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes02 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes03 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes04 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes05 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes06 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes07 : sliceAll geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_planes_all : sliceLedger geometryD6Chunk171Packet.geometry.planes (fun G => G.check geometryD6Chunk171Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk171_planes01, geometryD6Chunk171_planes02, geometryD6Chunk171_planes03, geometryD6Chunk171_planes04, geometryD6Chunk171_planes05, geometryD6Chunk171_planes06, geometryD6Chunk171_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs01 : sliceAll (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs02 : sliceAll (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs03 : sliceAll (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs04 : sliceAll (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs05 : sliceAll (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_pairs_all : sliceLedger (List.range geometryD6Chunk171Packet.geometry.faces.length) geometryD6Chunk171Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk171_pairs01, geometryD6Chunk171_pairs02, geometryD6Chunk171_pairs03, geometryD6Chunk171_pairs04, geometryD6Chunk171_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows01 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows02 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows03 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows04 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows05 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows06 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows07 : sliceAll (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk171_rows_all : sliceLedger (List.finRange geometryD6Chunk171Packet.masses.length) (geometryD6Chunk171Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk171_rows01, geometryD6Chunk171_rows02, geometryD6Chunk171_rows03, geometryD6Chunk171_rows04, geometryD6Chunk171_rows05, geometryD6Chunk171_rows06, geometryD6Chunk171_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_misc : geometryD6Chunk173Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_vertices01 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_vertices02 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_vertices03 : sliceAll geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_vertices_all : sliceLedger geometryD6Chunk173Packet.geometry.vertices (geometryD6Chunk173Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_vertices01, geometryD6Chunk173_vertices02, geometryD6Chunk173_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes01 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes02 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes03 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes04 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes05 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes06 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes07 : sliceAll geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_planes_all : sliceLedger geometryD6Chunk173Packet.geometry.planes (fun G => G.check geometryD6Chunk173Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_planes01, geometryD6Chunk173_planes02, geometryD6Chunk173_planes03, geometryD6Chunk173_planes04, geometryD6Chunk173_planes05, geometryD6Chunk173_planes06, geometryD6Chunk173_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs01 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs02 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs03 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs04 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs05 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs06 : sliceAll (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 25 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_pairs_all : sliceLedger (List.range geometryD6Chunk173Packet.geometry.faces.length) geometryD6Chunk173Packet.pairTests 0 [5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_pairs01, geometryD6Chunk173_pairs02, geometryD6Chunk173_pairs03, geometryD6Chunk173_pairs04, geometryD6Chunk173_pairs05, geometryD6Chunk173_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows01 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows02 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows03 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows04 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows05 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows06 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows07 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows08 : sliceAll (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk173_rows_all : sliceLedger (List.finRange geometryD6Chunk173Packet.masses.length) (geometryD6Chunk173Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk173_rows01, geometryD6Chunk173_rows02, geometryD6Chunk173_rows03, geometryD6Chunk173_rows04, geometryD6Chunk173_rows05, geometryD6Chunk173_rows06, geometryD6Chunk173_rows07, geometryD6Chunk173_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_misc : geometryD6Chunk174Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_vertices01 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_vertices02 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_vertices03 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_vertices_all : sliceLedger geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_vertices01, geometryD6Chunk174_vertices02, geometryD6Chunk174_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes01 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes02 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes03 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes04 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes05 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes06 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes07 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes08 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_planes_all : sliceLedger geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_planes01, geometryD6Chunk174_planes02, geometryD6Chunk174_planes03, geometryD6Chunk174_planes04, geometryD6Chunk174_planes05, geometryD6Chunk174_planes06, geometryD6Chunk174_planes07, geometryD6Chunk174_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs01 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs02 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs03 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs04 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs05 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs06 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs07 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_pairs_all : sliceLedger (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_pairs01, geometryD6Chunk174_pairs02, geometryD6Chunk174_pairs03, geometryD6Chunk174_pairs04, geometryD6Chunk174_pairs05, geometryD6Chunk174_pairs06, geometryD6Chunk174_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows01 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows02 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows03 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows04 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows05 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows06 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows07 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows08 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows09 : sliceAll (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk174_rows_all : sliceLedger (List.finRange geometryD6Chunk174Packet.masses.length) (geometryD6Chunk174Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_rows01, geometryD6Chunk174_rows02, geometryD6Chunk174_rows03, geometryD6Chunk174_rows04, geometryD6Chunk174_rows05, geometryD6Chunk174_rows06, geometryD6Chunk174_rows07, geometryD6Chunk174_rows08, geometryD6Chunk174_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_misc : geometryD6Chunk175Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_vertices01 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_vertices02 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_vertices03 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_vertices_all : sliceLedger geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_vertices01, geometryD6Chunk175_vertices02, geometryD6Chunk175_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes01 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes02 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes03 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes04 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes05 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes06 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes07 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes08 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes09 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes10 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes11 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes12 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes13 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes14 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 52 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_planes_all : sliceLedger geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_planes01, geometryD6Chunk175_planes02, geometryD6Chunk175_planes03, geometryD6Chunk175_planes04, geometryD6Chunk175_planes05, geometryD6Chunk175_planes06, geometryD6Chunk175_planes07, geometryD6Chunk175_planes08, geometryD6Chunk175_planes09, geometryD6Chunk175_planes10, geometryD6Chunk175_planes11, geometryD6Chunk175_planes12, geometryD6Chunk175_planes13, geometryD6Chunk175_planes14] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs01 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs02 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs03 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs04 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs05 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs06 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs07 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs08 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs09 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk175_pairs_all : sliceLedger (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_pairs01, geometryD6Chunk175_pairs02, geometryD6Chunk175_pairs03, geometryD6Chunk175_pairs04, geometryD6Chunk175_pairs05, geometryD6Chunk175_pairs06, geometryD6Chunk175_pairs07, geometryD6Chunk175_pairs08, geometryD6Chunk175_pairs09] <;> decide

end Goldbach.DS6.Finite

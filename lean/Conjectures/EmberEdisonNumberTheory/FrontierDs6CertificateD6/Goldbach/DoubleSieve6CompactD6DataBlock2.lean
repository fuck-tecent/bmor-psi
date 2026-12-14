import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock2 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk069 : List (CompactSampleData 6) := [
  ⟨⟨![7660, 7970, 8846, 8986, 11406, 12732], 16⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8588, 9060, 9936, 10104, 11822, 15290], 18⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component0_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component0_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component0 : compactSamplesD6Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component0_pos compactSamplesD6Chunk069_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component1_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component1_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component1 : compactSamplesD6Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component1_pos compactSamplesD6Chunk069_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component2_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component2_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component2 : compactSamplesD6Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component2_pos compactSamplesD6Chunk069_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component3_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component3_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_component3 : compactSamplesD6Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component3_pos compactSamplesD6Chunk069_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk069_checked : compactSamplesD6Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk069_component0 compactSamplesD6Chunk069_component1 compactSamplesD6Chunk069_component2 compactSamplesD6Chunk069_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk070 : List (CompactSampleData 6) := [
  ⟨⟨![5765, 6385, 6582, 6750, 8746, 8972], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5853, 6311, 6540, 6764, 8637, 9095], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component0_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component0_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component0 : compactSamplesD6Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component0_pos compactSamplesD6Chunk070_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component1_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component1_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component1 : compactSamplesD6Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component1_pos compactSamplesD6Chunk070_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component2_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component2_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component2 : compactSamplesD6Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component2_pos compactSamplesD6Chunk070_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component3_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component3_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_component3 : compactSamplesD6Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component3_pos compactSamplesD6Chunk070_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk070_checked : compactSamplesD6Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk070_component0 compactSamplesD6Chunk070_component1 compactSamplesD6Chunk070_component2 compactSamplesD6Chunk070_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk071 : List (CompactSampleData 6) := [
  ⟨⟨![4029, 4085, 4346, 4514, 5885, 5941], 8⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6398, 6754, 7148, 7316, 9133, 10051], 13⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component0_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component0_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component0 : compactSamplesD6Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component0_pos compactSamplesD6Chunk071_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component1_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component1_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component1 : compactSamplesD6Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component1_pos compactSamplesD6Chunk071_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component2_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component2_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component2 : compactSamplesD6Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component2_pos compactSamplesD6Chunk071_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component3_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component3_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_component3 : compactSamplesD6Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component3_pos compactSamplesD6Chunk071_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk071_checked : compactSamplesD6Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk071_component0 compactSamplesD6Chunk071_component1 compactSamplesD6Chunk071_component2 compactSamplesD6Chunk071_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk072 : List (CompactSampleData 6) := [
  ⟨⟨![7818, 8382, 8776, 9000, 10435, 13189], 16⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5950, 6422, 6624, 6736, 8644, 8824], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component0_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component0_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component0 : compactSamplesD6Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component0_pos compactSamplesD6Chunk072_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component1_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component1_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component1 : compactSamplesD6Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component1_pos compactSamplesD6Chunk072_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component2_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component2_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component2 : compactSamplesD6Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component2_pos compactSamplesD6Chunk072_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component3_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component3_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_component3 : compactSamplesD6Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component3_pos compactSamplesD6Chunk072_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk072_checked : compactSamplesD6Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk072_component0 compactSamplesD6Chunk072_component1 compactSamplesD6Chunk072_component2 compactSamplesD6Chunk072_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk073 : List (CompactSampleData 6) := [
  ⟨⟨![6075, 6385, 6582, 6750, 8549, 8859], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5216, 5272, 5464, 5632, 7180, 7236], 10⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component0_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component0_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component0 : compactSamplesD6Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component0_pos compactSamplesD6Chunk073_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component1_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component1_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component1 : compactSamplesD6Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component1_pos compactSamplesD6Chunk073_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component2_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component2_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component2 : compactSamplesD6Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component2_pos compactSamplesD6Chunk073_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component3_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component3_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_component3 : compactSamplesD6Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component3_pos compactSamplesD6Chunk073_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk073_checked : compactSamplesD6Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk073_component0 compactSamplesD6Chunk073_component1 compactSamplesD6Chunk073_component2 compactSamplesD6Chunk073_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk074 : List (CompactSampleData 6) := [
  ⟨⟨![7098, 7380, 7756, 7868, 9764, 10534], 14⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![10220, 10650, 11040, 11208, 12690, 16192], 20⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component0_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component0_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component0 : compactSamplesD6Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component0_pos compactSamplesD6Chunk074_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component1_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component1_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component1 : compactSamplesD6Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component1_pos compactSamplesD6Chunk074_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component2_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component2_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component2 : compactSamplesD6Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component2_pos compactSamplesD6Chunk074_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component3_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component3_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_component3 : compactSamplesD6Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component3_pos compactSamplesD6Chunk074_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk074_checked : compactSamplesD6Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk074_component0 compactSamplesD6Chunk074_component1 compactSamplesD6Chunk074_component2 compactSamplesD6Chunk074_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk075 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5436, 5492, 5632, 7222, 7522], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![3768, 4346, 4374, 4514, 5610, 6188], 8⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component0_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component0_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component0 : compactSamplesD6Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component0_pos compactSamplesD6Chunk075_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component1_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component1_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component1 : compactSamplesD6Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component1_pos compactSamplesD6Chunk075_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component2_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component2_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component2 : compactSamplesD6Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component2_pos compactSamplesD6Chunk075_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component3_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component3_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_component3 : compactSamplesD6Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component3_pos compactSamplesD6Chunk075_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk075_checked : compactSamplesD6Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk075_component0 compactSamplesD6Chunk075_component1 compactSamplesD6Chunk075_component2 compactSamplesD6Chunk075_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk076 : List (CompactSampleData 6) := [
  ⟨⟨![2812, 3256, 3312, 3382, 4134, 4704], 6⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![4696, 5436, 5492, 5632, 6610, 8134], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component0_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component0_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component0 : compactSamplesD6Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component0_pos compactSamplesD6Chunk076_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component1_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component1_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component1 : compactSamplesD6Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component1_pos compactSamplesD6Chunk076_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component2_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component2_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component2 : compactSamplesD6Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component2_pos compactSamplesD6Chunk076_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component3_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component3_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_component3 : compactSamplesD6Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component3_pos compactSamplesD6Chunk076_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk076_checked : compactSamplesD6Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk076_component0 compactSamplesD6Chunk076_component1 compactSamplesD6Chunk076_component2 compactSamplesD6Chunk076_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk077 : List (CompactSampleData 6) := [
  ⟨⟨![5906, 6540, 6624, 6750, 8563, 8817], 12⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6054, 6540, 6596, 6764, 8380, 8866], 12⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component0_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component0_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component0 : compactSamplesD6Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component0_pos compactSamplesD6Chunk077_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component1_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component1_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component1 : compactSamplesD6Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component1_pos compactSamplesD6Chunk077_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component2_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component2_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component2 : compactSamplesD6Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component2_pos compactSamplesD6Chunk077_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component3_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component3_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_component3 : compactSamplesD6Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component3_pos compactSamplesD6Chunk077_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk077_checked : compactSamplesD6Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk077_component0 compactSamplesD6Chunk077_component1 compactSamplesD6Chunk077_component2 compactSamplesD6Chunk077_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk078 : List (CompactSampleData 6) := [
  ⟨⟨![3214, 3256, 3284, 3382, 4218, 4246], 6⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5052, 5436, 5548, 5632, 6876, 7456], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component0_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component0_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component0 : compactSamplesD6Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component0_pos compactSamplesD6Chunk078_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component1_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component1_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component1 : compactSamplesD6Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component1_pos compactSamplesD6Chunk078_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component2_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component2_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component2 : compactSamplesD6Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component2_pos compactSamplesD6Chunk078_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component3_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component3_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_component3 : compactSamplesD6Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component3_pos compactSamplesD6Chunk078_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk078_checked : compactSamplesD6Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk078_component0 compactSamplesD6Chunk078_component1 compactSamplesD6Chunk078_component2 compactSamplesD6Chunk078_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk079 : List (CompactSampleData 6) := [
  ⟨⟨![8638, 9272, 9384, 9552, 10846, 13508], 17⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6416, 7190, 7274, 7316, 9119, 9485], 13⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component0_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component0_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component0 : compactSamplesD6Chunk079.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component0_pos compactSamplesD6Chunk079_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component1_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component1_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component1 : compactSamplesD6Chunk079.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component1_pos compactSamplesD6Chunk079_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component2_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component2_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component2 : compactSamplesD6Chunk079.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component2_pos compactSamplesD6Chunk079_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component3_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component3_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_component3 : compactSamplesD6Chunk079.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component3_pos compactSamplesD6Chunk079_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk079_checked : compactSamplesD6Chunk079.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk079_component0 compactSamplesD6Chunk079_component1 compactSamplesD6Chunk079_component2 compactSamplesD6Chunk079_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk080 : List (CompactSampleData 6) := [
  ⟨⟨![5024, 5520, 5576, 5632, 6876, 7372], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5024, 5492, 5604, 5632, 6820, 7428], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component0_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component0_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component0 : compactSamplesD6Chunk080.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component0_pos compactSamplesD6Chunk080_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component1_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component1_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component1 : compactSamplesD6Chunk080.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component1_pos compactSamplesD6Chunk080_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component2_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component2_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component2 : compactSamplesD6Chunk080.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component2_pos compactSamplesD6Chunk080_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component3_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component3_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_component3 : compactSamplesD6Chunk080.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component3_pos compactSamplesD6Chunk080_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk080_checked : compactSamplesD6Chunk080.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk080_component0 compactSamplesD6Chunk080_component1 compactSamplesD6Chunk080_component2 compactSamplesD6Chunk080_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk081 : List (CompactSampleData 6) := [
  ⟨⟨![8582, 9384, 9496, 9552, 10818, 13368], 17⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3256, 3284, 3312, 3382, 4148, 4218], 6⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component0_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component0_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component0 : compactSamplesD6Chunk081.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component0_pos compactSamplesD6Chunk081_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component1_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component1_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component1 : compactSamplesD6Chunk081.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component1_pos compactSamplesD6Chunk081_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component2_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component2_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component2 : compactSamplesD6Chunk081.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component2_pos compactSamplesD6Chunk081_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component3_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component3_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_component3 : compactSamplesD6Chunk081.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component3_pos compactSamplesD6Chunk081_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk081_checked : compactSamplesD6Chunk081.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk081_component0 compactSamplesD6Chunk081_component1 compactSamplesD6Chunk081_component2 compactSamplesD6Chunk081_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk082 : List (CompactSampleData 6) := [
  ⟨⟨![3808, 3822, 3850, 3948, 4865, 4907], 7⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3256, 3270, 3326, 3382, 4120, 4246], 6⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component0_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component0_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component0 : compactSamplesD6Chunk082.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component0_pos compactSamplesD6Chunk082_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component1_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component1_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component1 : compactSamplesD6Chunk082.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component1_pos compactSamplesD6Chunk082_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component2_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component2_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component2 : compactSamplesD6Chunk082.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component2_pos compactSamplesD6Chunk082_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component3_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component3_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_component3 : compactSamplesD6Chunk082.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component3_pos compactSamplesD6Chunk082_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk082_checked : compactSamplesD6Chunk082.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk082_component0 compactSamplesD6Chunk082_component1 compactSamplesD6Chunk082_component2 compactSamplesD6Chunk082_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk083 : List (CompactSampleData 6) := [
  ⟨⟨![5436, 5464, 5520, 5632, 6254, 7694], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4346, 4444, 4472, 4514, 5498, 5526], 8⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component0_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component0_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component0 : compactSamplesD6Chunk083.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component0_pos compactSamplesD6Chunk083_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component1_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component1_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component1 : compactSamplesD6Chunk083.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component1_pos compactSamplesD6Chunk083_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component2_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component2_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component2 : compactSamplesD6Chunk083.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component2_pos compactSamplesD6Chunk083_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component3_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component3_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_component3 : compactSamplesD6Chunk083.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component3_pos compactSamplesD6Chunk083_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk083_checked : compactSamplesD6Chunk083.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk083_component0 compactSamplesD6Chunk083_component1 compactSamplesD6Chunk083_component2 compactSamplesD6Chunk083_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk084 : List (CompactSampleData 6) := [
  ⟨⟨![4898, 4982, 5010, 5080, 6180, 6250], 9⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4374, 4416, 4444, 4514, 5519, 5533], 8⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component0_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component0_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component0 : compactSamplesD6Chunk084.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component0_pos compactSamplesD6Chunk084_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component1_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component1_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component1 : compactSamplesD6Chunk084.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component1_pos compactSamplesD6Chunk084_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component2_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component2_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component2 : compactSamplesD6Chunk084.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component2_pos compactSamplesD6Chunk084_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component3_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component3_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_component3 : compactSamplesD6Chunk084.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component3_pos compactSamplesD6Chunk084_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk084_checked : compactSamplesD6Chunk084.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk084_component0 compactSamplesD6Chunk084_component1 compactSamplesD6Chunk084_component2 compactSamplesD6Chunk084_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk085 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3298, 3354, 3382, 4092, 4218], 6⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5436, 5520, 5576, 5632, 6226, 7610], 10⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component0_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component0_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component0 : compactSamplesD6Chunk085.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component0_pos compactSamplesD6Chunk085_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component1_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component1_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component1 : compactSamplesD6Chunk085.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component1_pos compactSamplesD6Chunk085_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component2_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component2_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component2 : compactSamplesD6Chunk085.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component2_pos compactSamplesD6Chunk085_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component3_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component3_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_component3 : compactSamplesD6Chunk085.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component3_pos compactSamplesD6Chunk085_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk085_checked : compactSamplesD6Chunk085.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk085_component0 compactSamplesD6Chunk085_component1 compactSamplesD6Chunk085_component2 compactSamplesD6Chunk085_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk086 : List (CompactSampleData 6) := [
  ⟨⟨![4360, 4444, 4486, 4514, 5484, 5512], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4374, 4430, 4472, 4514, 5484, 5526], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component0_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component0_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component0 : compactSamplesD6Chunk086.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component0_pos compactSamplesD6Chunk086_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component1_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component1_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component1 : compactSamplesD6Chunk086.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component1_pos compactSamplesD6Chunk086_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component2_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component2_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component2 : compactSamplesD6Chunk086.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component2_pos compactSamplesD6Chunk086_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component3_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component3_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_component3 : compactSamplesD6Chunk086.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component3_pos compactSamplesD6Chunk086_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk086_checked : compactSamplesD6Chunk086.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk086_component0 compactSamplesD6Chunk086_component1 compactSamplesD6Chunk086_component2 compactSamplesD6Chunk086_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk087 : List (CompactSampleData 6) := [
  ⟨⟨![4388, 4416, 4458, 4514, 5505, 5519], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3822, 3850, 3934, 3948, 4760, 4886], 7⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component0_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component0_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component0 : compactSamplesD6Chunk087.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component0_pos compactSamplesD6Chunk087_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component1_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component1_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component1 : compactSamplesD6Chunk087.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component1_pos compactSamplesD6Chunk087_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component2_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component2_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component2 : compactSamplesD6Chunk087.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component2_pos compactSamplesD6Chunk087_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component3_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component3_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_component3 : compactSamplesD6Chunk087.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component3_pos compactSamplesD6Chunk087_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk087_checked : compactSamplesD6Chunk087.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk087_component0 compactSamplesD6Chunk087_component1 compactSamplesD6Chunk087_component2 compactSamplesD6Chunk087_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk088 : List (CompactSampleData 6) := [
  ⟨⟨![5464, 5520, 5604, 5632, 6212, 7568], 10⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4388, 4472, 4486, 4514, 5456, 5484], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component0_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component0_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component0 : compactSamplesD6Chunk088.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component0_pos compactSamplesD6Chunk088_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component1_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component1_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component1 : compactSamplesD6Chunk088.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component1_pos compactSamplesD6Chunk088_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component2_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component2_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component2 : compactSamplesD6Chunk088.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component2_pos compactSamplesD6Chunk088_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component3_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component3_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_component3 : compactSamplesD6Chunk088.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component3_pos compactSamplesD6Chunk088_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk088_checked : compactSamplesD6Chunk088.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk088_component0 compactSamplesD6Chunk088_component1 compactSamplesD6Chunk088_component2 compactSamplesD6Chunk088_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk089 : List (CompactSampleData 6) := [
  ⟨⟨![4402, 4458, 4472, 4514, 5456, 5498], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4416, 4444, 4458, 4514, 5477, 5491], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component0_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component0_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component0 : compactSamplesD6Chunk089.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component0_pos compactSamplesD6Chunk089_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component1_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component1_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component1 : compactSamplesD6Chunk089.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component1_pos compactSamplesD6Chunk089_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component2_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component2_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component2 : compactSamplesD6Chunk089.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component2_pos compactSamplesD6Chunk089_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component3_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component3_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_component3 : compactSamplesD6Chunk089.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component3_pos compactSamplesD6Chunk089_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk089_checked : compactSamplesD6Chunk089.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk089_component0 compactSamplesD6Chunk089_component1 compactSamplesD6Chunk089_component2 compactSamplesD6Chunk089_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk090 : List (CompactSampleData 6) := [
  ⟨⟨![3312, 3340, 3368, 3382, 4064, 4134], 6⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5520, 5576, 5604, 5632, 6212, 7456], 10⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component0_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component0_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component0 : compactSamplesD6Chunk090.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component0_pos compactSamplesD6Chunk090_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component1_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component1_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component1 : compactSamplesD6Chunk090.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component1_pos compactSamplesD6Chunk090_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component2_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component2_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component2 : compactSamplesD6Chunk090.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component2_pos compactSamplesD6Chunk090_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component3_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component3_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_component3 : compactSamplesD6Chunk090.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component3_pos compactSamplesD6Chunk090_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk090_checked : compactSamplesD6Chunk090.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk090_component0 compactSamplesD6Chunk090_component1 compactSamplesD6Chunk090_component2 compactSamplesD6Chunk090_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk091 : List (CompactSampleData 6) := [
  ⟨⟨![5614, 6249, 6295, 6318, 6838, 11886], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9417103232⟩⟩⟩,
  ⟨⟨![5637, 6226, 6272, 6295, 6838, 11932], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9421547676⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component0_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component0_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component0 : compactSamplesD6Chunk091.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component0_pos compactSamplesD6Chunk091_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component1_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component1_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component1 : compactSamplesD6Chunk091.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component1_pos compactSamplesD6Chunk091_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component2_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component2_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component2 : compactSamplesD6Chunk091.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component2_pos compactSamplesD6Chunk091_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component3_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component3_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_component3 : compactSamplesD6Chunk091.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component3_pos compactSamplesD6Chunk091_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk091_checked : compactSamplesD6Chunk091.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk091_component0 compactSamplesD6Chunk091_component1 compactSamplesD6Chunk091_component2 compactSamplesD6Chunk091_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk092 : List (CompactSampleData 6) := [
  ⟨⟨![4709, 5196, 5242, 5288, 5706, 9859], 10⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9490000000⟩, ⟨9602960318, 9427698472⟩⟩⟩,
  ⟨⟨![9214, 9664, 9728, 10080, 10818, 18896], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9432142916⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component0_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component0_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component0 : compactSamplesD6Chunk092.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component0_pos compactSamplesD6Chunk092_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component1_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component1_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component1 : compactSamplesD6Chunk092.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component1_pos compactSamplesD6Chunk092_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component2_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component2_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component2 : compactSamplesD6Chunk092.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component2_pos compactSamplesD6Chunk092_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component3_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component3_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_component3 : compactSamplesD6Chunk092.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component3_pos compactSamplesD6Chunk092_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk092_checked : compactSamplesD6Chunk092.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk092_component0 compactSamplesD6Chunk092_component1 compactSamplesD6Chunk092_component2 compactSamplesD6Chunk092_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk093 : List (CompactSampleData 6) := [
  ⟨⟨![4980, 4989, 5007, 5353, 5678, 9993], 10⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9421547676⟩⟩⟩,
  ⟨⟨![9228, 9682, 10071, 10103, 10818, 18498], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9470000000⟩, ⟨9602960318, 9438293712⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component0_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component0_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component0 : compactSamplesD6Chunk093.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component0_pos compactSamplesD6Chunk093_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component1_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component1_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component1 : compactSamplesD6Chunk093.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component1_pos compactSamplesD6Chunk093_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component2_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component2_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component2 : compactSamplesD6Chunk093.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component2_pos compactSamplesD6Chunk093_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component3_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component3_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_component3 : compactSamplesD6Chunk093.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component3_pos compactSamplesD6Chunk093_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk093_checked : compactSamplesD6Chunk093.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk093_component0 compactSamplesD6Chunk093_component1 compactSamplesD6Chunk093_component2 compactSamplesD6Chunk093_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk094 : List (CompactSampleData 6) := [
  ⟨⟨![15208, 15598, 16139, 16440, 17674, 30541], 31⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9442738156⟩⟩⟩,
  ⟨⟨![5484, 5502, 5882, 5891, 6244, 10597], 11⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9440000000⟩, ⟨9602960318, 9433849268⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component0_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component0_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component0 : compactSamplesD6Chunk094.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component0_pos compactSamplesD6Chunk094_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component1_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component1_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component1 : compactSamplesD6Chunk094.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component1_pos compactSamplesD6Chunk094_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component2_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component2_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component2 : compactSamplesD6Chunk094.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component2_pos compactSamplesD6Chunk094_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component3_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component3_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_component3 : compactSamplesD6Chunk094.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component3_pos compactSamplesD6Chunk094_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk094_checked : compactSamplesD6Chunk094.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk094_component0 compactSamplesD6Chunk094_component1 compactSamplesD6Chunk094_component2 compactSamplesD6Chunk094_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk095 : List (CompactSampleData 6) := [
  ⟨⟨![12415, 12887, 13184, 13239, 14260, 24015], 25⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9450000000⟩, ⟨9602960318, 9448888952⟩⟩⟩,
  ⟨⟨![17949, 18311, 18682, 18978, 20580, 35100], 36⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9453333396⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component0_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component0_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component0 : compactSamplesD6Chunk095.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component0_pos compactSamplesD6Chunk095_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component1_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component1_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component1 : compactSamplesD6Chunk095.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component1_pos compactSamplesD6Chunk095_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component2_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component2_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component2 : compactSamplesD6Chunk095.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component2_pos compactSamplesD6Chunk095_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component3_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component3_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_component3 : compactSamplesD6Chunk095.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component3_pos compactSamplesD6Chunk095_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk095_checked : compactSamplesD6Chunk095.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk095_component0 compactSamplesD6Chunk095_component1 compactSamplesD6Chunk095_component2 compactSamplesD6Chunk095_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk096 : List (CompactSampleData 6) := [
  ⟨⟨![9650, 9714, 10071, 10103, 10818, 18044], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9420000000⟩, ⟨9602960318, 9444444508⟩⟩⟩,
  ⟨⟨![6226, 6272, 6295, 6364, 6838, 11205], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9390000000⟩, ⟨9602960318, 9440000064⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component0_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component0_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component0 : compactSamplesD6Chunk096.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component0_pos compactSamplesD6Chunk096_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component1_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component1_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component1 : compactSamplesD6Chunk096.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component1_pos compactSamplesD6Chunk096_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component2_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component2_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component2 : compactSamplesD6Chunk096.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component2_pos compactSamplesD6Chunk096_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component3_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component3_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_component3 : compactSamplesD6Chunk096.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component3_pos compactSamplesD6Chunk096_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk096_checked : compactSamplesD6Chunk096.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk096_component0 compactSamplesD6Chunk096_component1 compactSamplesD6Chunk096_component2 compactSamplesD6Chunk096_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk097 : List (CompactSampleData 6) := [
  ⟨⟨![6764, 6810, 6833, 6879, 7404, 12110], 13⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9360000000⟩, ⟨9602960318, 9435555620⟩⟩⟩,
  ⟨⟨![6556, 7089, 7209, 7269, 8044, 14233], 14⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9421547676⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component0_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component0_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component0 : compactSamplesD6Chunk097.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component0_pos compactSamplesD6Chunk097_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component1_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component1_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component1 : compactSamplesD6Chunk097.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component1_pos compactSamplesD6Chunk097_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component2_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component2_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component2 : compactSamplesD6Chunk097.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component2_pos compactSamplesD6Chunk097_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component3_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component3_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_component3 : compactSamplesD6Chunk097.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component3_pos compactSamplesD6Chunk097_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk097_checked : compactSamplesD6Chunk097.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk097_component0 compactSamplesD6Chunk097_component1 compactSamplesD6Chunk097_component2 compactSamplesD6Chunk097_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk098 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4082, 4602, 8425], 8⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9410952436⟩⟩⟩,
  ⟨⟨![8681, 9010, 9148, 9477, 10326, 18158], 18⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9603333334, 9432142916⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component0_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component0_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component0 : compactSamplesD6Chunk098.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component0_pos compactSamplesD6Chunk098_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component1_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component1_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component1 : compactSamplesD6Chunk098.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component1_pos compactSamplesD6Chunk098_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component2_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component2_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component2 : compactSamplesD6Chunk098.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component2_pos compactSamplesD6Chunk098_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component3_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component3_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_component3 : compactSamplesD6Chunk098.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component3_pos compactSamplesD6Chunk098_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk098_checked : compactSamplesD6Chunk098.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk098_component0 compactSamplesD6Chunk098_component1 compactSamplesD6Chunk098_component2 compactSamplesD6Chunk098_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk099 : List (CompactSampleData 6) := [
  ⟨⟨![9304, 9350, 9442, 10010, 10846, 19448], 19⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9421547676⟩⟩⟩,
  ⟨⟨![4324, 4361, 4472, 4546, 5168, 9529], 9⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9400357196⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component0_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component0_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component0 : compactSamplesD6Chunk099.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component0_pos compactSamplesD6Chunk099_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component1_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component1_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component1 : compactSamplesD6Chunk099.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component1_pos compactSamplesD6Chunk099_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component2_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component2_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component2 : compactSamplesD6Chunk099.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component2_pos compactSamplesD6Chunk099_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component3_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component3_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_component3 : compactSamplesD6Chunk099.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component3_pos compactSamplesD6Chunk099_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk099_checked : compactSamplesD6Chunk099.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk099_component0 compactSamplesD6Chunk099_component1 compactSamplesD6Chunk099_component2 compactSamplesD6Chunk099_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk100 : List (CompactSampleData 6) := [
  ⟨⟨![9720, 9952, 10252, 10484, 11504, 20088], 20⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9603333334, 9442738156⟩⟩⟩,
  ⟨⟨![5326, 5363, 5400, 5474, 6300, 11737], 11⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9389761956⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component0_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component0_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component0 : compactSamplesD6Chunk100.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component0_pos compactSamplesD6Chunk100_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component1_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component1_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component1 : compactSamplesD6Chunk100.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component1_pos compactSamplesD6Chunk100_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component2_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component2_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component2 : compactSamplesD6Chunk100.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component2_pos compactSamplesD6Chunk100_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component3_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component3_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_component3 : compactSamplesD6Chunk100.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component3_pos compactSamplesD6Chunk100_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk100_checked : compactSamplesD6Chunk100.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk100_component0 compactSamplesD6Chunk100_component1 compactSamplesD6Chunk100_component2 compactSamplesD6Chunk100_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk101 : List (CompactSampleData 6) := [
  ⟨⟨![8838, 9042, 9144, 9348, 10402, 18026], 18⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4119, 4602, 8499], 8⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9406507990⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component0_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component0_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component0 : compactSamplesD6Chunk101.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component0_pos compactSamplesD6Chunk101_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component1_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component1_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component1 : compactSamplesD6Chunk101.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component1_pos compactSamplesD6Chunk101_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component2_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component2_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component2 : compactSamplesD6Chunk101.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component2_pos compactSamplesD6Chunk101_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component3_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component3_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_component3 : compactSamplesD6Chunk101.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component3_pos compactSamplesD6Chunk101_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk101_checked : compactSamplesD6Chunk101.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk101_component0 compactSamplesD6Chunk101_component1 compactSamplesD6Chunk101_component2 compactSamplesD6Chunk101_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk102 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4825, 4899, 5232, 5734, 10522], 10⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9417103230⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 4583, 5168, 9603], 9⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9395912750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component0_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component0_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component0 : compactSamplesD6Chunk102.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component0_pos compactSamplesD6Chunk102_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component1_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component1_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component1 : compactSamplesD6Chunk102.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component1_pos compactSamplesD6Chunk102_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component2_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component2_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component2 : compactSamplesD6Chunk102.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component2_pos compactSamplesD6Chunk102_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component3_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component3_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_component3 : compactSamplesD6Chunk102.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component3_pos compactSamplesD6Chunk102_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk102_checked : compactSamplesD6Chunk102.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk102_component0 compactSamplesD6Chunk102_component1 compactSamplesD6Chunk102_component2 compactSamplesD6Chunk102_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk103 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5326, 5363, 5511, 6300, 11811], 11⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9385317510⟩⟩⟩,
  ⟨⟨![5628, 6133, 6253, 6550, 6875, 11761], 12⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9427698472⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component0_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component0_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component0 : compactSamplesD6Chunk103.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component0_pos compactSamplesD6Chunk103_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component1_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component1_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component1 : compactSamplesD6Chunk103.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component1_pos compactSamplesD6Chunk103_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component2_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component2_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component2 : compactSamplesD6Chunk103.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component2_pos compactSamplesD6Chunk103_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component3_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component3_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_component3 : compactSamplesD6Chunk103.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component3_pos compactSamplesD6Chunk103_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk103_checked : compactSamplesD6Chunk103.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk103_component0 compactSamplesD6Chunk103_component1 compactSamplesD6Chunk103_component2 compactSamplesD6Chunk103_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk104 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 10513, 10651, 11430, 12061, 20798], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9550000000⟩, ⟨9602960318, 9432142916⟩⟩⟩,
  ⟨⟨![8840, 8886, 8978, 9918, 10280, 17898], 18⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9602960318, 9421547676⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component0_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component0_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component0 : compactSamplesD6Chunk104.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component0_pos compactSamplesD6Chunk104_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component1_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component1_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component1 : compactSamplesD6Chunk104.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component1_pos compactSamplesD6Chunk104_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component2_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component2_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component2 : compactSamplesD6Chunk104.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component2_pos compactSamplesD6Chunk104_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component3_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component3_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_component3 : compactSamplesD6Chunk104.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component3_pos compactSamplesD6Chunk104_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk104_checked : compactSamplesD6Chunk104.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk104_component0 compactSamplesD6Chunk104_component1 compactSamplesD6Chunk104_component2 compactSamplesD6Chunk104_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk105 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 10582, 11054, 11430, 12061, 20326], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9438293712⟩⟩⟩,
  ⟨⟨![16605, 16874, 17521, 18472, 19631, 33297], 34⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9602960318, 9442738156⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component0_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component0_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component0 : compactSamplesD6Chunk105.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component0_pos compactSamplesD6Chunk105_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component1_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component1_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component1 : compactSamplesD6Chunk105.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component1_pos compactSamplesD6Chunk105_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component2_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component2_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component2 : compactSamplesD6Chunk105.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component2_pos compactSamplesD6Chunk105_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component3_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component3_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_component3 : compactSamplesD6Chunk105.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component3_pos compactSamplesD6Chunk105_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk105_checked : compactSamplesD6Chunk105.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk105_component0 compactSamplesD6Chunk105_component1 compactSamplesD6Chunk105_component2 compactSamplesD6Chunk105_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk106 : List (CompactSampleData 6) := [
  ⟨⟨![7878, 7970, 8470, 8786, 9148, 15348], 16⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9470000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![11803, 12256, 12562, 12998, 13842, 22939], 24⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9448888952⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component0_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component0_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component0 : compactSamplesD6Chunk106.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component0_pos compactSamplesD6Chunk106_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component1_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component1_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component1 : compactSamplesD6Chunk106.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component1_pos compactSamplesD6Chunk106_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component2_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component2_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component2 : compactSamplesD6Chunk106.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component2_pos compactSamplesD6Chunk106_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component3_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component3_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_component3 : compactSamplesD6Chunk106.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component3_pos compactSamplesD6Chunk106_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk106_checked : compactSamplesD6Chunk106.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk106_component0 compactSamplesD6Chunk106_component1 compactSamplesD6Chunk106_component2 compactSamplesD6Chunk106_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk107 : List (CompactSampleData 6) := [
  ⟨⟨![18773, 19014, 19417, 20632, 22156, 36808], 38⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![10513, 10651, 11054, 11430, 12061, 19891], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9450000000⟩, ⟨9602960318, 9444444508⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component0_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component0_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component0 : compactSamplesD6Chunk107.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component0_pos compactSamplesD6Chunk107_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component1_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component1_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component1 : compactSamplesD6Chunk107.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component1_pos compactSamplesD6Chunk107_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component2_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component2_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component2 : compactSamplesD6Chunk107.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component2_pos compactSamplesD6Chunk107_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component3_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component3_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_component3 : compactSamplesD6Chunk107.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component3_pos compactSamplesD6Chunk107_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk107_checked : compactSamplesD6Chunk107.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk107_component0 compactSamplesD6Chunk107_component1 compactSamplesD6Chunk107_component2 compactSamplesD6Chunk107_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk108 : List (CompactSampleData 6) := [
  ⟨⟨![8165, 8285, 8345, 8758, 9139, 14908], 16⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9420000000⟩, ⟨9602960318, 9440000064⟩⟩⟩,
  ⟨⟨![10514, 10889, 11101, 11894, 12775, 22027], 22⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9550000000⟩, ⟨9603333334, 9432142916⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component0_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component0_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component0 : compactSamplesD6Chunk108.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component0_pos compactSamplesD6Chunk108_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component1_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component1_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component1 : compactSamplesD6Chunk108.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component1_pos compactSamplesD6Chunk108_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component2_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component2_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component2 : compactSamplesD6Chunk108.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component2_pos compactSamplesD6Chunk108_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component3_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component3_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_component3 : compactSamplesD6Chunk108.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component3_pos compactSamplesD6Chunk108_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk108_checked : compactSamplesD6Chunk108.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk108_component0 compactSamplesD6Chunk108_component1 compactSamplesD6Chunk108_component2 compactSamplesD6Chunk108_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk109 : List (CompactSampleData 6) := [
  ⟨⟨![11160, 11243, 11409, 12534, 13258, 23196], 23⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9421547676⟩⟩⟩,
  ⟨⟨![11553, 11794, 12191, 12952, 14027, 23883], 24⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9603333334, 9442738156⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component0_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component0_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component0 : compactSamplesD6Chunk109.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component0_pos compactSamplesD6Chunk109_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component1_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component1_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component1 : compactSamplesD6Chunk109.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component1_pos compactSamplesD6Chunk109_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component2_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component2_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component2 : compactSamplesD6Chunk109.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component2_pos compactSamplesD6Chunk109_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component3_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component3_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_component3 : compactSamplesD6Chunk109.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component3_pos compactSamplesD6Chunk109_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk109_checked : compactSamplesD6Chunk109.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk109_component0 compactSamplesD6Chunk109_component1 compactSamplesD6Chunk109_component2 compactSamplesD6Chunk109_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk110 : List (CompactSampleData 6) := [
  ⟨⟨![11165, 11378, 11503, 12440, 13639, 22675], 23⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![6644, 6718, 6866, 7654, 8072, 14446], 14⟩, ⟨⟨9580000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9417103230⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component0_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component0_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component0 : compactSamplesD6Chunk110.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component0_pos compactSamplesD6Chunk110_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component1_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component1_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component1 : compactSamplesD6Chunk110.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component1_pos compactSamplesD6Chunk110_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component2_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component2_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component2 : compactSamplesD6Chunk110.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component2_pos compactSamplesD6Chunk110_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component3_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component3_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_component3 : compactSamplesD6Chunk110.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component3_pos compactSamplesD6Chunk110_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk110_checked : compactSamplesD6Chunk110.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk110_component0 compactSamplesD6Chunk110_component1 compactSamplesD6Chunk110_component2 compactSamplesD6Chunk110_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk111 : List (CompactSampleData 6) := [
  ⟨⟨![3285, 3322, 3470, 3544, 4036, 7543], 7⟩, ⟨⟨9640000000, 9640000000⟩, ⟨10033333332, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9391468304⟩⟩⟩,
  ⟨⟨![4287, 4324, 4398, 4472, 5168, 9751], 9⟩, ⟨⟨9640000000, 9640000000⟩, ⟨10033333332, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9380873064⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component0_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component0_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component0 : compactSamplesD6Chunk111.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component0_pos compactSamplesD6Chunk111_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component1_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component1_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component1 : compactSamplesD6Chunk111.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component1_pos compactSamplesD6Chunk111_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component2_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component2_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component2 : compactSamplesD6Chunk111.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component2_pos compactSamplesD6Chunk111_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component3_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component3_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_component3 : compactSamplesD6Chunk111.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component3_pos compactSamplesD6Chunk111_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk111_checked : compactSamplesD6Chunk111.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk111_component0 compactSamplesD6Chunk111_component1 compactSamplesD6Chunk111_component2 compactSamplesD6Chunk111_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk112 : List (CompactSampleData 6) := [
  ⟨⟨![10514, 10995, 11703, 12010, 12775, 21203], 22⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9602960318, 9438293712⟩⟩⟩,
  ⟨⟨![11553, 11794, 12645, 13054, 14027, 23327], 24⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9602960318, 9442738156⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component0_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component0_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component0 : compactSamplesD6Chunk112.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component0_pos compactSamplesD6Chunk112_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component1_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component1_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component1 : compactSamplesD6Chunk112.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component1_pos compactSamplesD6Chunk112_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component2_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component2_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component2 : compactSamplesD6Chunk112.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component2_pos compactSamplesD6Chunk112_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component3_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component3_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_component3 : compactSamplesD6Chunk112.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component3_pos compactSamplesD6Chunk112_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk112_checked : compactSamplesD6Chunk112.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk112_component0 compactSamplesD6Chunk112_component1 compactSamplesD6Chunk112_component2 compactSamplesD6Chunk112_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk113 : List (CompactSampleData 6) := [
  ⟨⟨![9233, 9399, 10186, 10456, 10994, 18132], 19⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![11191, 11690, 12144, 12488, 13424, 21863], 23⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9448888952⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component0_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component0_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component0 : compactSamplesD6Chunk113.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component0_pos compactSamplesD6Chunk113_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component1_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component1_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component1 : compactSamplesD6Chunk113.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component1_pos compactSamplesD6Chunk113_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component2_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component2_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component2 : compactSamplesD6Chunk113.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component2_pos compactSamplesD6Chunk113_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component3_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component3_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_component3 : compactSamplesD6Chunk113.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component3_pos compactSamplesD6Chunk113_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk113_checked : compactSamplesD6Chunk113.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk113_component0 compactSamplesD6Chunk113_component1 compactSamplesD6Chunk113_component2 compactSamplesD6Chunk113_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk114 : List (CompactSampleData 6) := [
  ⟨⟨![13234, 13447, 13984, 14662, 15986, 25887], 27⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![10889, 11101, 11703, 12010, 12775, 20722], 22⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9444444508⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component0_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component0_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component0 : compactSamplesD6Chunk114.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component0_pos compactSamplesD6Chunk114_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component1_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component1_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component1 : compactSamplesD6Chunk114.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component1_pos compactSamplesD6Chunk114_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component2_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component2_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component2 : compactSamplesD6Chunk114.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component2_pos compactSamplesD6Chunk114_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component3_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component3_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_component3 : compactSamplesD6Chunk114.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component3_pos compactSamplesD6Chunk114_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk114_checked : compactSamplesD6Chunk114.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk114_component0 compactSamplesD6Chunk114_component1 compactSamplesD6Chunk114_component2 compactSamplesD6Chunk114_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk115 : List (CompactSampleData 6) := [
  ⟨⟨![8491, 8732, 9361, 9714, 10687, 17815], 18⟩, ⟨⟨9520000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9442738156⟩⟩⟩,
  ⟨⟨![8131, 8344, 8631, 9188, 10299, 16607], 17⟩, ⟨⟨9520000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9453333396⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component0_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component0_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component0 : compactSamplesD6Chunk115.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component0_pos compactSamplesD6Chunk115_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component1_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component1_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component1 : compactSamplesD6Chunk115.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component1_pos compactSamplesD6Chunk115_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component2_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component2_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component2 : compactSamplesD6Chunk115.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component2_pos compactSamplesD6Chunk115_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component3_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component3_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_component3 : compactSamplesD6Chunk115.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component3_pos compactSamplesD6Chunk115_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk115_checked : compactSamplesD6Chunk115.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk115_component0 compactSamplesD6Chunk115_component1 compactSamplesD6Chunk115_component2 compactSamplesD6Chunk115_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk116 : List (CompactSampleData 6) := [
  ⟨⟨![5665, 5859, 6624, 6736, 6986, 11330], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![4714, 4825, 4862, 4936, 5734, 10929], 10⟩, ⟨⟨9670000000, 9670000000⟩, ⟨10060000000, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9376428618⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component0_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component0_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component0 : compactSamplesD6Chunk116.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component0_pos compactSamplesD6Chunk116_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component1_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component1_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component1 : compactSamplesD6Chunk116.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component1_pos compactSamplesD6Chunk116_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component2_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component2_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component2 : compactSamplesD6Chunk116.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component2_pos compactSamplesD6Chunk116_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component3_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component3_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_component3 : compactSamplesD6Chunk116.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component3_pos compactSamplesD6Chunk116_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk116_checked : compactSamplesD6Chunk116.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk116_component0 compactSamplesD6Chunk116_component1 compactSamplesD6Chunk116_component2 compactSamplesD6Chunk116_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk117 : List (CompactSampleData 6) := [
  ⟨⟨![9985, 10929, 11105, 11356, 12496, 19729], 21⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9448888952⟩⟩⟩,
  ⟨⟨![8683, 9109, 9271, 9726, 10976, 17035], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9602960318, 9453333396⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component0_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component0_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component0 : compactSamplesD6Chunk117.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component0_pos compactSamplesD6Chunk117_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component1_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component1_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component1 : compactSamplesD6Chunk117.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component1_pos compactSamplesD6Chunk117_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component2_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component2_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component2 : compactSamplesD6Chunk117.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component2_pos compactSamplesD6Chunk117_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component3_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component3_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_component3 : compactSamplesD6Chunk117.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component3_pos compactSamplesD6Chunk117_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk117_checked : compactSamplesD6Chunk117.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk117_component0 compactSamplesD6Chunk117_component1 compactSamplesD6Chunk117_component2 compactSamplesD6Chunk117_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk118 : List (CompactSampleData 6) := [
  ⟨⟨![7542, 7968, 8130, 8622, 9909, 15429], 16⟩, ⟨⟨9490000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![5215, 5289, 5326, 5400, 6300, 12070], 11⟩, ⟨⟨9700000000, 9700000000⟩, ⟨10086666668, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9371984172⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component0_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component0_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component0 : compactSamplesD6Chunk118.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component0_pos compactSamplesD6Chunk118_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component1_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component1_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component1 : compactSamplesD6Chunk118.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component1_pos compactSamplesD6Chunk118_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component2_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component2_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component2 : compactSamplesD6Chunk118.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component2_pos compactSamplesD6Chunk118_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component3_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component3_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_component3 : compactSamplesD6Chunk118.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component3_pos compactSamplesD6Chunk118_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk118_checked : compactSamplesD6Chunk118.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk118_component0 compactSamplesD6Chunk118_component1 compactSamplesD6Chunk118_component2 compactSamplesD6Chunk118_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk119 : List (CompactSampleData 6) := [
  ⟨⟨![8801, 9014, 9176, 9798, 11189, 16822], 18⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![8588, 8801, 8963, 9724, 11652, 17072], 18⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9453333396⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component0_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component0_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component0 : compactSamplesD6Chunk119.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component0_pos compactSamplesD6Chunk119_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component1_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component1_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component1 : compactSamplesD6Chunk119.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component1_pos compactSamplesD6Chunk119_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component2_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component2_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component2 : compactSamplesD6Chunk119.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component2_pos compactSamplesD6Chunk119_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component3_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component3_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_component3 : compactSamplesD6Chunk119.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component3_pos compactSamplesD6Chunk119_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk119_checked : compactSamplesD6Chunk119.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk119_component0 compactSamplesD6Chunk119_component1 compactSamplesD6Chunk119_component2 compactSamplesD6Chunk119_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk120 : List (CompactSampleData 6) := [
  ⟨⟨![4213, 4287, 4324, 4398, 5168, 10010], 9⟩, ⟨⟨9660000000, 9660000000⟩, ⟨10066666662, 10035555522⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9380873060⟩⟩⟩,
  ⟨⟨![9181, 9301, 9361, 10308, 10391, 16258], 18⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7080000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component0_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component0_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component0 : compactSamplesD6Chunk120.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component0_pos compactSamplesD6Chunk120_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component1_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component1_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component1 : compactSamplesD6Chunk120.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component1_pos compactSamplesD6Chunk120_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component2_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component2_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component2 : compactSamplesD6Chunk120.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component2_pos compactSamplesD6Chunk120_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component3_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component3_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_component3 : compactSamplesD6Chunk120.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component3_pos compactSamplesD6Chunk120_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk120_checked : compactSamplesD6Chunk120.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk120_component0 compactSamplesD6Chunk120_component1 compactSamplesD6Chunk120_component2 compactSamplesD6Chunk120_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk121 : List (CompactSampleData 6) := [
  ⟨⟨![6249, 6295, 6318, 6838, 6884, 10616], 12⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7050000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2895, 2969, 3117, 3470, 3618, 5531], 6⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7120000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component0_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component0_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component0 : compactSamplesD6Chunk121.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component0_pos compactSamplesD6Chunk121_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component1_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component1_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component1 : compactSamplesD6Chunk121.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component1_pos compactSamplesD6Chunk121_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component2_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component2_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component2 : compactSamplesD6Chunk121.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component2_pos compactSamplesD6Chunk121_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component3_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component3_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_component3 : compactSamplesD6Chunk121.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component3_pos compactSamplesD6Chunk121_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk121_checked : compactSamplesD6Chunk121.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk121_component0 compactSamplesD6Chunk121_component1 compactSamplesD6Chunk121_component2 compactSamplesD6Chunk121_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk122 : List (CompactSampleData 6) := [
  ⟨⟨![7089, 7209, 7329, 8044, 8187, 12542], 14⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7100000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![5196, 5242, 5288, 5706, 5775, 8793], 10⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7070000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component0_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component0_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component0 : compactSamplesD6Chunk122.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component0_pos compactSamplesD6Chunk122_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component1_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component1_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component1 : compactSamplesD6Chunk122.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component1_pos compactSamplesD6Chunk122_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component2_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component2_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component2 : compactSamplesD6Chunk122.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component2_pos compactSamplesD6Chunk122_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component3_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component3_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_component3 : compactSamplesD6Chunk122.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component3_pos compactSamplesD6Chunk122_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk122_checked : compactSamplesD6Chunk122.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk122_component0 compactSamplesD6Chunk122_component1 compactSamplesD6Chunk122_component2 compactSamplesD6Chunk122_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk123 : List (CompactSampleData 6) := [
  ⟨⟨![3271, 3294, 3916, 4342, 4388, 5989], 7⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7094365110⟩⟩⟩,
  ⟨⟨![8008, 8225, 9390, 10025, 10265, 15287], 17⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7098809554⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component0_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component0_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component0 : compactSamplesD6Chunk123.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component0_pos compactSamplesD6Chunk123_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component1_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component1_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component1 : compactSamplesD6Chunk123.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component1_pos compactSamplesD6Chunk123_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component2_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component2_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component2 : compactSamplesD6Chunk123.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component2_pos compactSamplesD6Chunk123_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component3_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component3_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_component3 : compactSamplesD6Chunk123.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component3_pos compactSamplesD6Chunk123_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk123_checked : compactSamplesD6Chunk123.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk123_component0 compactSamplesD6Chunk123_component1 compactSamplesD6Chunk123_component2 compactSamplesD6Chunk123_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk124 : List (CompactSampleData 6) := [
  ⟨⟨![4245, 4268, 5048, 5553, 5645, 7641], 9⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![8105, 8276, 9362, 10081, 10395, 14981], 17⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component0_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component0_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component0 : compactSamplesD6Chunk124.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component0_pos compactSamplesD6Chunk124_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component1_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component1_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component1 : compactSamplesD6Chunk124.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component1_pos compactSamplesD6Chunk124_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component2_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component2_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component2 : compactSamplesD6Chunk124.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component2_pos compactSamplesD6Chunk124_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component3_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component3_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_component3 : compactSamplesD6Chunk124.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component3_pos compactSamplesD6Chunk124_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk124_checked : compactSamplesD6Chunk124.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk124_component0 compactSamplesD6Chunk124_component1 compactSamplesD6Chunk124_component2 compactSamplesD6Chunk124_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk125 : List (CompactSampleData 6) := [
  ⟨⟨![4268, 4291, 5048, 5576, 5622, 7595], 9⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7120000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![10791, 11008, 12006, 13017, 13160, 19218], 22⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7120000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component0_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component0_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component0 : compactSamplesD6Chunk125.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component0_pos compactSamplesD6Chunk125_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component1_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component1_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component1 : compactSamplesD6Chunk125.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component1_pos compactSamplesD6Chunk125_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component2_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component2_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component2 : compactSamplesD6Chunk125.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component2_pos compactSamplesD6Chunk125_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component3_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component3_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_component3 : compactSamplesD6Chunk125.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component3_pos compactSamplesD6Chunk125_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk125_checked : compactSamplesD6Chunk125.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk125_component0 compactSamplesD6Chunk125_component1 compactSamplesD6Chunk125_component2 compactSamplesD6Chunk125_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk126 : List (CompactSampleData 6) := [
  ⟨⟨![6133, 6253, 6550, 6875, 6935, 10454], 12⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7090000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2821, 3006, 3080, 3470, 3729, 5494], 6⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7098809554⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component0_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component0_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component0 : compactSamplesD6Chunk126.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component0_pos compactSamplesD6Chunk126_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component1_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component1_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component1 : compactSamplesD6Chunk126.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component1_pos compactSamplesD6Chunk126_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component2_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component2_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component2 : compactSamplesD6Chunk126.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component2_pos compactSamplesD6Chunk126_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component3_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component3_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_component3 : compactSamplesD6Chunk126.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component3_pos compactSamplesD6Chunk126_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk126_checked : compactSamplesD6Chunk126.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk126_component0 compactSamplesD6Chunk126_component1 compactSamplesD6Chunk126_component2 compactSamplesD6Chunk126_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk127 : List (CompactSampleData 6) := [
  ⟨⟨![2858, 3006, 3117, 3470, 3692, 5457], 6⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7102738126⟩⟩⟩,
  ⟨⟨![7029, 7269, 7329, 8044, 8307, 12422], 14⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7120000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component0_pos : compactSamplesD6Chunk127.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component0_neg : compactSamplesD6Chunk127.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component0 : compactSamplesD6Chunk127.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk127_component0_pos compactSamplesD6Chunk127_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component1_pos : compactSamplesD6Chunk127.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component1_neg : compactSamplesD6Chunk127.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component1 : compactSamplesD6Chunk127.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk127_component1_pos compactSamplesD6Chunk127_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component2_pos : compactSamplesD6Chunk127.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component2_neg : compactSamplesD6Chunk127.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component2 : compactSamplesD6Chunk127.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk127_component2_pos compactSamplesD6Chunk127_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component3_pos : compactSamplesD6Chunk127.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component3_neg : compactSamplesD6Chunk127.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_component3 : compactSamplesD6Chunk127.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk127_component3_pos compactSamplesD6Chunk127_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk127_checked : compactSamplesD6Chunk127.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk127_component0 compactSamplesD6Chunk127_component1 compactSamplesD6Chunk127_component2 compactSamplesD6Chunk127_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk128 : List (CompactSampleData 6) := [
  ⟨⟨![5173, 5265, 5288, 5706, 5821, 8747], 10⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7090000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![3758, 3827, 4482, 4913, 5051, 6769], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7098293682⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component0_pos : compactSamplesD6Chunk128.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component0_neg : compactSamplesD6Chunk128.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component0 : compactSamplesD6Chunk128.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk128_component0_pos compactSamplesD6Chunk128_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component1_pos : compactSamplesD6Chunk128.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component1_neg : compactSamplesD6Chunk128.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component1 : compactSamplesD6Chunk128.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk128_component1_pos compactSamplesD6Chunk128_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component2_pos : compactSamplesD6Chunk128.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component2_neg : compactSamplesD6Chunk128.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component2 : compactSamplesD6Chunk128.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk128_component2_pos compactSamplesD6Chunk128_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component3_pos : compactSamplesD6Chunk128.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component3_neg : compactSamplesD6Chunk128.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_component3 : compactSamplesD6Chunk128.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk128_component3_pos compactSamplesD6Chunk128_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk128_checked : compactSamplesD6Chunk128.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk128_component0 compactSamplesD6Chunk128_component1 compactSamplesD6Chunk128_component2 compactSamplesD6Chunk128_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk129 : List (CompactSampleData 6) := [
  ⟨⟨![7544, 7909, 8796, 9441, 9949, 13961], 16⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102738126⟩⟩⟩,
  ⟨⟨![3781, 3850, 4482, 4936, 5028, 6723], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component0_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component0_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component0 : compactSamplesD6Chunk129.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component0_pos compactSamplesD6Chunk129_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component1_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component1_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component1 : compactSamplesD6Chunk129.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component1_pos compactSamplesD6Chunk129_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component2_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component2_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component2 : compactSamplesD6Chunk129.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component2_pos compactSamplesD6Chunk129_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component3_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component3_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_component3 : compactSamplesD6Chunk129.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component3_pos compactSamplesD6Chunk129_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk129_checked : compactSamplesD6Chunk129.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk129_component0 compactSamplesD6Chunk129_component1 compactSamplesD6Chunk129_component2 compactSamplesD6Chunk129_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk130 : List (CompactSampleData 6) := [
  ⟨⟨![10207, 10664, 11440, 12377, 12760, 18152], 21⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![6073, 6313, 6550, 6875, 7055, 10334], 12⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7110000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component0_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component0_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component0 : compactSamplesD6Chunk130.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component0_pos compactSamplesD6Chunk130_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component1_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component1_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component1 : compactSamplesD6Chunk130.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component1_pos compactSamplesD6Chunk130_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component2_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component2_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component2 : compactSamplesD6Chunk130.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component2_pos compactSamplesD6Chunk130_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component3_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component3_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_component3 : compactSamplesD6Chunk130.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component3_pos compactSamplesD6Chunk130_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk130_checked : compactSamplesD6Chunk130.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk130_component0 compactSamplesD6Chunk130_component1 compactSamplesD6Chunk130_component2 compactSamplesD6Chunk130_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk131 : List (CompactSampleData 6) := [
  ⟨⟨![6566, 7570, 7734, 8815, 8865, 10850], 14⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9396, 10483, 11098, 12471, 12613, 15939], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component0_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component0_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component0 : compactSamplesD6Chunk131.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component0_pos compactSamplesD6Chunk131_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component1_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component1_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component1 : compactSamplesD6Chunk131.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component1_pos compactSamplesD6Chunk131_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component2_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component2_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component2 : compactSamplesD6Chunk131.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component2_pos compactSamplesD6Chunk131_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component3_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component3_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_component3 : compactSamplesD6Chunk131.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component3_pos compactSamplesD6Chunk131_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk131_checked : compactSamplesD6Chunk131.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk131_component0 compactSamplesD6Chunk131_component1 compactSamplesD6Chunk131_component2 compactSamplesD6Chunk131_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk132 : List (CompactSampleData 6) := [
  ⟨⟨![13371, 14756, 15254, 16819, 17211, 23389], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![6591, 7620, 7766, 8790, 8840, 10793], 14⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7130000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component0_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component0_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component0 : compactSamplesD6Chunk132.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component0_pos compactSamplesD6Chunk132_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component1_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component1_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component1 : compactSamplesD6Chunk132.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component1_pos compactSamplesD6Chunk132_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component2_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component2_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component2 : compactSamplesD6Chunk132.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component2_pos compactSamplesD6Chunk132_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component3_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component3_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_component3 : compactSamplesD6Chunk132.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component3_pos compactSamplesD6Chunk132_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk132_checked : compactSamplesD6Chunk132.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk132_component0 compactSamplesD6Chunk132_component1 compactSamplesD6Chunk132_component2 compactSamplesD6Chunk132_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk133 : List (CompactSampleData 6) := [
  ⟨⟨![7565, 8659, 8912, 9955, 10051, 12458], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![12217, 13466, 13750, 14878, 15150, 20539], 25⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7130000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component0_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component0_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component0 : compactSamplesD6Chunk133.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component0_pos compactSamplesD6Chunk133_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component1_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component1_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component1 : compactSamplesD6Chunk133.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component1_pos compactSamplesD6Chunk133_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component2_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component2_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component2 : compactSamplesD6Chunk133.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component2_pos compactSamplesD6Chunk133_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component3_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component3_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_component3 : compactSamplesD6Chunk133.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component3_pos compactSamplesD6Chunk133_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk133_checked : compactSamplesD6Chunk133.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk133_component0 compactSamplesD6Chunk133_component1 compactSamplesD6Chunk133_component2 compactSamplesD6Chunk133_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk134 : List (CompactSampleData 6) := [
  ⟨⟨![5616, 6624, 6736, 7488, 7584, 9152], 12⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7140000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![5639, 6582, 6750, 7396, 7538, 9295], 12⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component0_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component0_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component0 : compactSamplesD6Chunk134.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component0_pos compactSamplesD6Chunk134_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component1_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component1_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component1 : compactSamplesD6Chunk134.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component1_pos compactSamplesD6Chunk134_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component2_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component2_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component2 : compactSamplesD6Chunk134.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component2_pos compactSamplesD6Chunk134_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component3_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component3_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_component3 : compactSamplesD6Chunk134.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component3_pos compactSamplesD6Chunk134_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk134_checked : compactSamplesD6Chunk134.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk134_component0 compactSamplesD6Chunk134_component1 compactSamplesD6Chunk134_component2 compactSamplesD6Chunk134_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk135 : List (CompactSampleData 6) := [
  ⟨⟨![8636, 9936, 10104, 10606, 10952, 14566], 18⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![4686, 5219, 5265, 5706, 7539, 7585], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7094365110⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component0_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component0_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component0 : compactSamplesD6Chunk135.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component0_pos compactSamplesD6Chunk135_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component1_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component1_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component1 : compactSamplesD6Chunk135.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component1_pos compactSamplesD6Chunk135_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component2_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component2_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component2 : compactSamplesD6Chunk135.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component2_pos compactSamplesD6Chunk135_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component3_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component3_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_component3 : compactSamplesD6Chunk135.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component3_pos compactSamplesD6Chunk135_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk135_checked : compactSamplesD6Chunk135.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk135_component0 compactSamplesD6Chunk135_component1 compactSamplesD6Chunk135_component2 compactSamplesD6Chunk135_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk136 : List (CompactSampleData 6) := [
  ⟨⟨![7043, 7650, 7770, 8610, 11190, 11737], 15⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7089920666⟩⟩⟩,
  ⟨⟨![3823, 3897, 3971, 4602, 5938, 6569], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7085992094⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component0_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component0_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component0 : compactSamplesD6Chunk136.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component0_pos compactSamplesD6Chunk136_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component1_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component1_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component1 : compactSamplesD6Chunk136.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component1_pos compactSamplesD6Chunk136_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component2_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component2_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component2 : compactSamplesD6Chunk136.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component2_pos compactSamplesD6Chunk136_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component3_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component3_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_component3 : compactSamplesD6Chunk136.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component3_pos compactSamplesD6Chunk136_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk136_checked : compactSamplesD6Chunk136.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk136_component0 compactSamplesD6Chunk136_component1 compactSamplesD6Chunk136_component2 compactSamplesD6Chunk136_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk137 : List (CompactSampleData 6) := [
  ⟨⟨![8045, 8504, 8698, 9816, 12920, 13217], 17⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7085476222⟩⟩⟩,
  ⟨⟨![7219, 7293, 7441, 8638, 11440, 11969], 15⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7081547650⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component0_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component0_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component0 : compactSamplesD6Chunk137.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component0_pos compactSamplesD6Chunk137_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component1_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component1_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component1 : compactSamplesD6Chunk137.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component1_pos compactSamplesD6Chunk137_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component2_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component2_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component2 : compactSamplesD6Chunk137.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component2_pos compactSamplesD6Chunk137_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component3_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component3_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_component3 : compactSamplesD6Chunk137.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component3_pos compactSamplesD6Chunk137_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk137_checked : compactSamplesD6Chunk137.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk137_component0 compactSamplesD6Chunk137_component1 compactSamplesD6Chunk137_component2 compactSamplesD6Chunk137_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk138 : List (CompactSampleData 6) := [
  ⟨⟨![2821, 2932, 3080, 3470, 4324, 4973], 6⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7094365110⟩⟩⟩,
  ⟨⟨![3823, 3860, 4008, 4602, 5864, 6643], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7090436538⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component0_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component0_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component0 : compactSamplesD6Chunk138.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component0_pos compactSamplesD6Chunk138_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component1_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component1_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component1 : compactSamplesD6Chunk138.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component1_pos compactSamplesD6Chunk138_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component2_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component2_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component2 : compactSamplesD6Chunk138.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component2_pos compactSamplesD6Chunk138_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component3_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component3_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_component3 : compactSamplesD6Chunk138.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component3_pos compactSamplesD6Chunk138_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk138_checked : compactSamplesD6Chunk138.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk138_component0 compactSamplesD6Chunk138_component1 compactSamplesD6Chunk138_component2 compactSamplesD6Chunk138_component3

end Goldbach.DS6.Finite

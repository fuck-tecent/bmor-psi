import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock1 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk001 : List (CompactSampleData 6) := [
  ⟨⟨![9930, 10064, 10131, 10265, 10512, 17498], 19⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11700000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![10195, 10449, 10576, 11110, 11250, 18420], 20⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11760000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component0_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component0_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component0 : compactSamplesD6Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component0_pos compactSamplesD6Chunk001_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component1_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component1_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component1 : compactSamplesD6Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component1_pos compactSamplesD6Chunk001_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component2_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component2_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component2 : compactSamplesD6Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component2_pos compactSamplesD6Chunk001_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component3_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component3_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_component3 : compactSamplesD6Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component3_pos compactSamplesD6Chunk001_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk001_checked : compactSamplesD6Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk001_component0 compactSamplesD6Chunk001_component1 compactSamplesD6Chunk001_component2 compactSamplesD6Chunk001_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk002 : List (CompactSampleData 6) := [
  ⟨⟨![9318, 9498, 9588, 9936, 10104, 16356], 18⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11730000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![4895, 5237, 5464, 5520, 5632, 9252], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component0_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component0_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component0 : compactSamplesD6Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component0_pos compactSamplesD6Chunk002_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component1_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component1_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component1 : compactSamplesD6Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component1_pos compactSamplesD6Chunk002_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component2_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component2_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component2 : compactSamplesD6Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component2_pos compactSamplesD6Chunk002_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component3_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component3_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_component3 : compactSamplesD6Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component3_pos compactSamplesD6Chunk002_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk002_checked : compactSamplesD6Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk002_component0 compactSamplesD6Chunk002_component1 compactSamplesD6Chunk002_component2 compactSamplesD6Chunk002_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk003 : List (CompactSampleData 6) := [
  ⟨⟨![4937, 5251, 5436, 5548, 5632, 9196], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![6138, 6378, 6540, 6624, 6750, 10770], 12⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11760000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component0_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component0_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component0 : compactSamplesD6Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component0_pos compactSamplesD6Chunk003_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component1_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component1_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component1 : compactSamplesD6Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component1_pos compactSamplesD6Chunk003_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component2_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component2_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component2 : compactSamplesD6Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component2_pos compactSamplesD6Chunk003_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component3_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component3_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_component3 : compactSamplesD6Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component3_pos compactSamplesD6Chunk003_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk003_checked : compactSamplesD6Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk003_component0 compactSamplesD6Chunk003_component1 compactSamplesD6Chunk003_component2 compactSamplesD6Chunk003_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk004 : List (CompactSampleData 6) := [
  ⟨⟨![4818, 5174, 5548, 5604, 5632, 9224], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12546666624⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11808888958⟩⟩⟩,
  ⟨⟨![4853, 5223, 5520, 5576, 5632, 9196], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component0_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component0_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component0 : compactSamplesD6Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component0_pos compactSamplesD6Chunk004_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component1_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component1_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component1 : compactSamplesD6Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component1_pos compactSamplesD6Chunk004_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component2_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component2_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component2 : compactSamplesD6Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component2_pos compactSamplesD6Chunk004_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component3_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component3_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_component3 : compactSamplesD6Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component3_pos compactSamplesD6Chunk004_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk004_checked : compactSamplesD6Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk004_component0 compactSamplesD6Chunk004_component1 compactSamplesD6Chunk004_component2 compactSamplesD6Chunk004_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk005 : List (CompactSampleData 6) := [
  ⟨⟨![4895, 5237, 5492, 5604, 5632, 9140], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![6096, 6364, 6624, 6708, 6750, 10658], 12⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component0_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component0_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component0 : compactSamplesD6Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component0_pos compactSamplesD6Chunk005_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component1_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component1_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component1 : compactSamplesD6Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component1_pos compactSamplesD6Chunk005_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component2_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component2_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component2 : compactSamplesD6Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component2_pos compactSamplesD6Chunk005_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component3_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component3_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_component3 : compactSamplesD6Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component3_pos compactSamplesD6Chunk005_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk005_checked : compactSamplesD6Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk005_component0 compactSamplesD6Chunk005_component1 compactSamplesD6Chunk005_component2 compactSamplesD6Chunk005_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk006 : List (CompactSampleData 6) := [
  ⟨⟨![3740, 4360, 4374, 4402, 4514, 7410], 8⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12546666624⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11808888958⟩⟩⟩,
  ⟨⟨![2826, 3256, 3284, 3312, 3382, 5540], 6⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component0_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component0_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component0 : compactSamplesD6Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component0_pos compactSamplesD6Chunk006_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component1_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component1_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component1 : compactSamplesD6Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component1_pos compactSamplesD6Chunk006_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component2_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component2_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component2 : compactSamplesD6Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component2_pos compactSamplesD6Chunk006_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component3_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component3_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_component3 : compactSamplesD6Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component3_pos compactSamplesD6Chunk006_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk006_checked : compactSamplesD6Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk006_component0 compactSamplesD6Chunk006_component1 compactSamplesD6Chunk006_component2 compactSamplesD6Chunk006_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk007 : List (CompactSampleData 6) := [
  ⟨⟨![2854, 3256, 3270, 3326, 3382, 5512], 6⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![5094, 5436, 5464, 5520, 5632, 8854], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component0_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component0_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component0 : compactSamplesD6Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component0_pos compactSamplesD6Chunk007_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component1_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component1_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component1 : compactSamplesD6Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component1_pos compactSamplesD6Chunk007_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component2_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component2_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component2 : compactSamplesD6Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component2_pos compactSamplesD6Chunk007_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component3_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component3_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_component3 : compactSamplesD6Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component3_pos compactSamplesD6Chunk007_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk007_checked : compactSamplesD6Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk007_component0 compactSamplesD6Chunk007_component1 compactSamplesD6Chunk007_component2 compactSamplesD6Chunk007_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk008 : List (CompactSampleData 6) := [
  ⟨⟨![2798, 3256, 3312, 3340, 3382, 5512], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11822222292⟩⟩⟩,
  ⟨⟨![2826, 3256, 3298, 3354, 3382, 5484], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component0_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component0_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component0 : compactSamplesD6Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component0_pos compactSamplesD6Chunk008_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component1_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component1_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component1 : compactSamplesD6Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component1_pos compactSamplesD6Chunk008_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component2_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component2_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component2 : compactSamplesD6Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component2_pos compactSamplesD6Chunk008_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component3_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component3_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_component3 : compactSamplesD6Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component3_pos compactSamplesD6Chunk008_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk008_checked : compactSamplesD6Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk008_component0 compactSamplesD6Chunk008_component1 compactSamplesD6Chunk008_component2 compactSamplesD6Chunk008_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk009 : List (CompactSampleData 6) := [
  ⟨⟨![5066, 5436, 5520, 5576, 5632, 8770], 10⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![2812, 3270, 3298, 3368, 3382, 5470], 6⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component0_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component0_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component0 : compactSamplesD6Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component0_pos compactSamplesD6Chunk009_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component1_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component1_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component1 : compactSamplesD6Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component1_pos compactSamplesD6Chunk009_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component2_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component2_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component2 : compactSamplesD6Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component2_pos compactSamplesD6Chunk009_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component3_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component3_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_component3 : compactSamplesD6Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component3_pos compactSamplesD6Chunk009_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk009_checked : compactSamplesD6Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk009_component0 compactSamplesD6Chunk009_component1 compactSamplesD6Chunk009_component2 compactSamplesD6Chunk009_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk010 : List (CompactSampleData 6) := [
  ⟨⟨![5052, 5464, 5520, 5604, 5632, 8728], 10⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![5024, 5520, 5576, 5604, 5632, 8644], 10⟩, ⟨⟨11690000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component0_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component0_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component0 : compactSamplesD6Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component0_pos compactSamplesD6Chunk010_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component1_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component1_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component1 : compactSamplesD6Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component1_pos compactSamplesD6Chunk010_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component2_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component2_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component2 : compactSamplesD6Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component2_pos compactSamplesD6Chunk010_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component3_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component3_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_component3 : compactSamplesD6Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component3_pos compactSamplesD6Chunk010_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk010_checked : compactSamplesD6Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk010_component0 compactSamplesD6Chunk010_component1 compactSamplesD6Chunk010_component2 compactSamplesD6Chunk010_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk011 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3270, 3284, 3312, 3382, 5096], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3256, 3270, 3312, 3340, 3382, 5040], 6⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component0_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component0_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component0 : compactSamplesD6Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component0_pos compactSamplesD6Chunk011_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component1_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component1_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component1 : compactSamplesD6Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component1_pos compactSamplesD6Chunk011_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component2_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component2_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component2 : compactSamplesD6Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component2_pos compactSamplesD6Chunk011_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component3_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component3_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_component3 : compactSamplesD6Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component3_pos compactSamplesD6Chunk011_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk011_checked : compactSamplesD6Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk011_component0 compactSamplesD6Chunk011_component1 compactSamplesD6Chunk011_component2 compactSamplesD6Chunk011_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk012 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3284, 3312, 3354, 3382, 5012], 6⟩, ⟨⟨11690000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3256, 3312, 3340, 3354, 3382, 4956], 6⟩, ⟨⟨11660000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11910000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component0_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component0_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component0 : compactSamplesD6Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component0_pos compactSamplesD6Chunk012_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component1_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component1_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component1 : compactSamplesD6Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component1_pos compactSamplesD6Chunk012_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component2_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component2_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component2 : compactSamplesD6Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component2_pos compactSamplesD6Chunk012_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component3_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component3_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_component3 : compactSamplesD6Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component3_pos compactSamplesD6Chunk012_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk012_checked : compactSamplesD6Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk012_component0 compactSamplesD6Chunk012_component1 compactSamplesD6Chunk012_component2 compactSamplesD6Chunk012_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk013 : List (CompactSampleData 6) := [
  ⟨⟨![3270, 3284, 3312, 3368, 3382, 4984], 6⟩, ⟨⟨11660000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11910000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3270, 3312, 3340, 3368, 3382, 4928], 6⟩, ⟨⟨11630000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11940000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component0_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component0_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component0 : compactSamplesD6Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component0_pos compactSamplesD6Chunk013_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component1_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component1_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component1 : compactSamplesD6Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component1_pos compactSamplesD6Chunk013_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component2_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component2_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component2 : compactSamplesD6Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component2_pos compactSamplesD6Chunk013_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component3_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component3_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_component3 : compactSamplesD6Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component3_pos compactSamplesD6Chunk013_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk013_checked : compactSamplesD6Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk013_component0 compactSamplesD6Chunk013_component1 compactSamplesD6Chunk013_component2 compactSamplesD6Chunk013_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk014 : List (CompactSampleData 6) := [
  ⟨⟨![3284, 3312, 3354, 3368, 3382, 4900], 6⟩, ⟨⟨11600000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11970000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3312, 3340, 3354, 3368, 3382, 4844], 6⟩, ⟨⟨11570000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 12000000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component0_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component0_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component0 : compactSamplesD6Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component0_pos compactSamplesD6Chunk014_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component1_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component1_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component1 : compactSamplesD6Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component1_pos compactSamplesD6Chunk014_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component2_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component2_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component2 : compactSamplesD6Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component2_pos compactSamplesD6Chunk014_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component3_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component3_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_component3 : compactSamplesD6Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component3_pos compactSamplesD6Chunk014_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk014_checked : compactSamplesD6Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk014_component0 compactSamplesD6Chunk014_component1 compactSamplesD6Chunk014_component2 compactSamplesD6Chunk014_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk015 : List (CompactSampleData 6) := [
  ⟨⟨![8574, 9341, 9475, 9542, 9886, 17982], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11771111188⟩⟩⟩,
  ⟨⟨![8641, 9274, 9408, 9475, 9886, 18116], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11760000076⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component0_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component0_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component0 : compactSamplesD6Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component0_pos compactSamplesD6Chunk015_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component1_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component1_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component1 : compactSamplesD6Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component1_pos compactSamplesD6Chunk015_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component2_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component2_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component2 : compactSamplesD6Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component2_pos compactSamplesD6Chunk015_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component3_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component3_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_component3 : compactSamplesD6Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component3_pos compactSamplesD6Chunk015_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk015_checked : compactSamplesD6Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk015_component0 compactSamplesD6Chunk015_component1 compactSamplesD6Chunk015_component2 compactSamplesD6Chunk015_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk016 : List (CompactSampleData 6) := [
  ⟨⟨![6892, 7112, 7200, 7420, 7464, 14312], 14⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11748888964⟩⟩⟩,
  ⟨⟨![6785, 7228, 7362, 7496, 7738, 13791], 14⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11782222300⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component0_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component0_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component0 : compactSamplesD6Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component0_pos compactSamplesD6Chunk016_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component1_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component1_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component1 : compactSamplesD6Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component1_pos compactSamplesD6Chunk016_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component2_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component2_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component2 : compactSamplesD6Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component2_pos compactSamplesD6Chunk016_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component3_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component3_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_component3 : compactSamplesD6Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component3_pos compactSamplesD6Chunk016_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk016_checked : compactSamplesD6Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk016_component0 compactSamplesD6Chunk016_component1 compactSamplesD6Chunk016_component2 compactSamplesD6Chunk016_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk017 : List (CompactSampleData 6) := [
  ⟨⟨![8838, 9156, 9308, 9572, 10002, 17924], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11771111188⟩⟩⟩,
  ⟨⟨![9972, 10025, 10131, 10741, 10934, 20197], 20⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11760000076⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component0_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component0_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component0 : compactSamplesD6Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component0_pos compactSamplesD6Chunk017_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component1_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component1_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component1 : compactSamplesD6Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component1_pos compactSamplesD6Chunk017_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component2_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component2_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component2 : compactSamplesD6Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component2_pos compactSamplesD6Chunk017_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component3_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component3_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_component3 : compactSamplesD6Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component3_pos compactSamplesD6Chunk017_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk017_checked : compactSamplesD6Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk017_component0 compactSamplesD6Chunk017_component1 compactSamplesD6Chunk017_component2 compactSamplesD6Chunk017_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk018 : List (CompactSampleData 6) := [
  ⟨⟨![7908, 8084, 8260, 8436, 8480, 16432], 16⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11737777852⟩⟩⟩,
  ⟨⟨![8344, 8710, 9011, 9087, 9450, 16598], 17⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component0_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component0_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component0 : compactSamplesD6Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component0_pos compactSamplesD6Chunk018_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component1_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component1_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component1 : compactSamplesD6Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component1_pos compactSamplesD6Chunk018_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component2_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component2_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component2 : compactSamplesD6Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component2_pos compactSamplesD6Chunk018_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component3_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component3_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_component3 : compactSamplesD6Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component3_pos compactSamplesD6Chunk018_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk018_checked : compactSamplesD6Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk018_component0 compactSamplesD6Chunk018_component1 compactSamplesD6Chunk018_component2 compactSamplesD6Chunk018_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk019 : List (CompactSampleData 6) := [
  ⟨⟨![10392, 10606, 10971, 11140, 11714, 20777], 21⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![6500, 6606, 6942, 6995, 7172, 12585], 13⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component0_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component0_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component0 : compactSamplesD6Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component0_pos compactSamplesD6Chunk019_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component1_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component1_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component1 : compactSamplesD6Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component1_pos compactSamplesD6Chunk019_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component2_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component2_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component2 : compactSamplesD6Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component2_pos compactSamplesD6Chunk019_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component3_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component3_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_component3 : compactSamplesD6Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component3_pos compactSamplesD6Chunk019_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk019_checked : compactSamplesD6Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk019_component0 compactSamplesD6Chunk019_component1 compactSamplesD6Chunk019_component2 compactSamplesD6Chunk019_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk020 : List (CompactSampleData 6) := [
  ⟨⟨![7952, 8128, 8216, 8392, 8436, 16476], 16⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11726666740⟩⟩⟩,
  ⟨⟨![9499, 9883, 10004, 10103, 10596, 18315], 19⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component0_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component0_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component0 : compactSamplesD6Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component0_pos compactSamplesD6Chunk020_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component1_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component1_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component1 : compactSamplesD6Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component1_pos compactSamplesD6Chunk020_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component2_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component2_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component2 : compactSamplesD6Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component2_pos compactSamplesD6Chunk020_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component3_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component3_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_component3 : compactSamplesD6Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component3_pos compactSamplesD6Chunk020_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk020_checked : compactSamplesD6Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk020_component0 compactSamplesD6Chunk020_component1 compactSamplesD6Chunk020_component2 compactSamplesD6Chunk020_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk021 : List (CompactSampleData 6) := [
  ⟨⟨![10593, 10779, 10886, 11050, 11728, 20564], 21⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11793333412⟩⟩⟩,
  ⟨⟨![8634, 8786, 9011, 9087, 9450, 16232], 17⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11760000000⟩, ⟨12002222222, 11815555636⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component0_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component0_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component0 : compactSamplesD6Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component0_pos compactSamplesD6Chunk021_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component1_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component1_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component1 : compactSamplesD6Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component1_pos compactSamplesD6Chunk021_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component2_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component2_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component2 : compactSamplesD6Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component2_pos compactSamplesD6Chunk021_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component3_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component3_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_component3 : compactSamplesD6Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component3_pos compactSamplesD6Chunk021_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk021_checked : compactSamplesD6Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk021_component0 compactSamplesD6Chunk021_component1 compactSamplesD6Chunk021_component2 compactSamplesD6Chunk021_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk022 : List (CompactSampleData 6) := [
  ⟨⟨![9274, 9408, 9475, 9676, 9974, 16993], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11730000000⟩, ⟨12002222222, 11826666748⟩⟩⟩,
  ⟨⟨![11976, 12110, 12177, 12311, 12660, 21566], 23⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11700000000⟩, ⟨12002222222, 11837777860⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component0_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component0_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component0 : compactSamplesD6Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component0_pos compactSamplesD6Chunk022_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component1_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component1_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component1 : compactSamplesD6Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component1_pos compactSamplesD6Chunk022_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component2_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component2_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component2 : compactSamplesD6Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component2_pos compactSamplesD6Chunk022_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component3_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component3_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_component3 : compactSamplesD6Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component3_pos compactSamplesD6Chunk022_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk022_checked : compactSamplesD6Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk022_component0 compactSamplesD6Chunk022_component1 compactSamplesD6Chunk022_component2 compactSamplesD6Chunk022_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk023 : List (CompactSampleData 6) := [
  ⟨⟨![7528, 8105, 8313, 8417, 8884, 16353], 16⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11755555630⟩⟩⟩,
  ⟨⟨![8683, 8977, 9139, 9470, 9858, 18673], 18⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11744444518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component0_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component0_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component0 : compactSamplesD6Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component0_pos compactSamplesD6Chunk023_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component1_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component1_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component1 : compactSamplesD6Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component1_pos compactSamplesD6Chunk023_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component2_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component2_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component2 : compactSamplesD6Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component2_pos compactSamplesD6Chunk023_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component3_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component3_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_component3 : compactSamplesD6Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component3_pos compactSamplesD6Chunk023_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk023_checked : compactSamplesD6Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk023_component0 compactSamplesD6Chunk023_component1 compactSamplesD6Chunk023_component2 compactSamplesD6Chunk023_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk024 : List (CompactSampleData 6) := [
  ⟨⟨![5765, 5962, 6188, 6385, 6750, 12150], 12⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11766666742⟩⟩⟩,
  ⟨⟨![11756, 11846, 12026, 12814, 13342, 24616], 24⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11755555630⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component0_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component0_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component0 : compactSamplesD6Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component0_pos compactSamplesD6Chunk024_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component1_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component1_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component1 : compactSamplesD6Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component1_pos compactSamplesD6Chunk024_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component2_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component2_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component2 : compactSamplesD6Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component2_pos compactSamplesD6Chunk024_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component3_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component3_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_component3 : compactSamplesD6Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component3_pos compactSamplesD6Chunk024_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk024_checked : compactSamplesD6Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk024_component0 compactSamplesD6Chunk024_component1 compactSamplesD6Chunk024_component2 compactSamplesD6Chunk024_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk025 : List (CompactSampleData 6) := [
  ⟨⟨![10200, 10413, 10700, 10950, 11440, 21897], 21⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11733333406⟩⟩⟩,
  ⟨⟨![4860, 4916, 5216, 5272, 5632, 10104], 10⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11777777854⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component0_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component0_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component0 : compactSamplesD6Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component0_pos compactSamplesD6Chunk025_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component1_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component1_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component1 : compactSamplesD6Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component1_pos compactSamplesD6Chunk025_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component2_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component2_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component2 : compactSamplesD6Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component2_pos compactSamplesD6Chunk025_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component3_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component3_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_component3 : compactSamplesD6Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component3_pos compactSamplesD6Chunk025_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk025_checked : compactSamplesD6Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk025_component0 compactSamplesD6Chunk025_component1 compactSamplesD6Chunk025_component2 compactSamplesD6Chunk025_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk026 : List (CompactSampleData 6) := [
  ⟨⟨![11246, 11459, 11584, 11834, 12528, 24149], 23⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11722222294⟩⟩⟩,
  ⟨⟨![3006, 3034, 3048, 3076, 3382, 6054], 6⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11788888966⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component0_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component0_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component0 : compactSamplesD6Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component0_pos compactSamplesD6Chunk026_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component1_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component1_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component1 : compactSamplesD6Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component1_pos compactSamplesD6Chunk026_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component2_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component2_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component2 : compactSamplesD6Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component2_pos compactSamplesD6Chunk026_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component3_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component3_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_component3 : compactSamplesD6Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component3_pos compactSamplesD6Chunk026_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk026_checked : compactSamplesD6Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk026_component0 compactSamplesD6Chunk026_component1 compactSamplesD6Chunk026_component2 compactSamplesD6Chunk026_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk027 : List (CompactSampleData 6) := [
  ⟨⟨![8602, 8896, 9058, 9551, 9858, 18835], 18⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11740000072⟩⟩⟩,
  ⟨⟨![9692, 9773, 9935, 10752, 11078, 20770], 20⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11751111184⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component0_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component0_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component0 : compactSamplesD6Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component0_pos compactSamplesD6Chunk027_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component1_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component1_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component1 : compactSamplesD6Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component1_pos compactSamplesD6Chunk027_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component2_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component2_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component2 : compactSamplesD6Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component2_pos compactSamplesD6Chunk027_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component3_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component3_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_component3 : compactSamplesD6Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component3_pos compactSamplesD6Chunk027_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk027_checked : compactSamplesD6Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk027_component0 compactSamplesD6Chunk027_component1 compactSamplesD6Chunk027_component2 compactSamplesD6Chunk027_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk028 : List (CompactSampleData 6) := [
  ⟨⟨![10119, 10332, 10619, 11031, 11440, 22059], 21⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11728888960⟩⟩⟩,
  ⟨⟨![11165, 11378, 11503, 11915, 12528, 24311], 23⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11717777848⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component0_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component0_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component0 : compactSamplesD6Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component0_pos compactSamplesD6Chunk028_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component1_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component1_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component1 : compactSamplesD6Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component1_pos compactSamplesD6Chunk028_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component2_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component2_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component2 : compactSamplesD6Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component2_pos compactSamplesD6Chunk028_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component3_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component3_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_component3 : compactSamplesD6Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component3_pos compactSamplesD6Chunk028_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk028_checked : compactSamplesD6Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk028_component0 compactSamplesD6Chunk028_component1 compactSamplesD6Chunk028_component2 compactSamplesD6Chunk028_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk029 : List (CompactSampleData 6) := [
  ⟨⟨![5672, 6096, 6304, 6624, 6736, 11768], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![5765, 5962, 6188, 6582, 6750, 11953], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11771111188⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component0_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component0_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component0 : compactSamplesD6Chunk029.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component0_pos compactSamplesD6Chunk029_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component1_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component1_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component1 : compactSamplesD6Chunk029.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component1_pos compactSamplesD6Chunk029_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component2_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component2_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component2 : compactSamplesD6Chunk029.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component2_pos compactSamplesD6Chunk029_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component3_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component3_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_component3 : compactSamplesD6Chunk029.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component3_pos compactSamplesD6Chunk029_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk029_checked : compactSamplesD6Chunk029.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk029_component0 compactSamplesD6Chunk029_component1 compactSamplesD6Chunk029_component2 compactSamplesD6Chunk029_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk030 : List (CompactSampleData 6) := [
  ⟨⟨![7794, 7884, 8064, 8860, 8972, 16026], 16⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11760000076⟩⟩⟩,
  ⟨⟨![5765, 6075, 6385, 6582, 6750, 11643], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component0_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component0_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component0 : compactSamplesD6Chunk030.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component0_pos compactSamplesD6Chunk030_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component1_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component1_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component1 : compactSamplesD6Chunk030.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component1_pos compactSamplesD6Chunk030_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component2_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component2_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component2 : compactSamplesD6Chunk030.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component2_pos compactSamplesD6Chunk030_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component3_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component3_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_component3 : compactSamplesD6Chunk030.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component3_pos compactSamplesD6Chunk030_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk030_checked : compactSamplesD6Chunk030.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk030_component0 compactSamplesD6Chunk030_component1 compactSamplesD6Chunk030_component2 compactSamplesD6Chunk030_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk031 : List (CompactSampleData 6) := [
  ⟨⟨![5352, 5408, 5768, 6002, 6198, 10872], 11⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![5860, 6040, 6422, 6624, 6736, 11518], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component0_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component0_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component0 : compactSamplesD6Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component0_pos compactSamplesD6Chunk031_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component1_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component1_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component1 : compactSamplesD6Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component1_pos compactSamplesD6Chunk031_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component2_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component2_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component2 : compactSamplesD6Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component2_pos compactSamplesD6Chunk031_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component3_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component3_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_component3 : compactSamplesD6Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component3_pos compactSamplesD6Chunk031_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk031_checked : compactSamplesD6Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk031_component0 compactSamplesD6Chunk031_component1 compactSamplesD6Chunk031_component2 compactSamplesD6Chunk031_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk032 : List (CompactSampleData 6) := [
  ⟨⟨![4888, 5216, 5272, 5464, 5632, 9528], 10⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![3013, 3041, 3069, 3270, 3382, 5825], 6⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component0_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component0_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component0 : compactSamplesD6Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component0_pos compactSamplesD6Chunk032_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component1_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component1_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component1 : compactSamplesD6Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component1_pos compactSamplesD6Chunk032_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component2_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component2_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component2 : compactSamplesD6Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component2_pos compactSamplesD6Chunk032_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component3_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component3_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_component3 : compactSamplesD6Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component3_pos compactSamplesD6Chunk032_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk032_checked : compactSamplesD6Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk032_component0 compactSamplesD6Chunk032_component1 compactSamplesD6Chunk032_component2 compactSamplesD6Chunk032_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk033 : List (CompactSampleData 6) := [
  ⟨⟨![5962, 6188, 6385, 6582, 6750, 11333], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11815555636⟩⟩⟩,
  ⟨⟨![9144, 9352, 9456, 9936, 10104, 16808], 18⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11760000000⟩, ⟨12002222222, 11826666748⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component0_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component0_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component0 : compactSamplesD6Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component0_pos compactSamplesD6Chunk033_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component1_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component1_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component1 : compactSamplesD6Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component1_pos compactSamplesD6Chunk033_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component2_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component2_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component2 : compactSamplesD6Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component2_pos compactSamplesD6Chunk033_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component3_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component3_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_component3 : compactSamplesD6Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component3_pos compactSamplesD6Chunk033_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk033_checked : compactSamplesD6Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk033_component0 compactSamplesD6Chunk033_component1 compactSamplesD6Chunk033_component2 compactSamplesD6Chunk033_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk034 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 4902, 5202, 5464, 5632, 10104], 10⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11766666742⟩⟩⟩,
  ⟨⟨![8678, 8805, 9059, 9894, 10118, 18246], 18⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11755555630⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component0_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component0_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component0 : compactSamplesD6Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component0_pos compactSamplesD6Chunk034_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component1_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component1_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component1 : compactSamplesD6Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component1_pos compactSamplesD6Chunk034_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component2_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component2_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component2 : compactSamplesD6Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component2_pos compactSamplesD6Chunk034_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component3_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component3_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_component3 : compactSamplesD6Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component3_pos compactSamplesD6Chunk034_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk034_checked : compactSamplesD6Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk034_component0 compactSamplesD6Chunk034_component1 compactSamplesD6Chunk034_component2 compactSamplesD6Chunk034_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk035 : List (CompactSampleData 6) := [
  ⟨⟨![2826, 2854, 3214, 3270, 3382, 6054], 6⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11777777854⟩⟩⟩,
  ⟨⟨![8588, 8706, 8942, 9936, 10104, 18524], 18⟩, ⟨⟨11900000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11751111184⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component0_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component0_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component0 : compactSamplesD6Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component0_pos compactSamplesD6Chunk035_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component1_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component1_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component1 : compactSamplesD6Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component1_pos compactSamplesD6Chunk035_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component2_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component2_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component2 : compactSamplesD6Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component2_pos compactSamplesD6Chunk035_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component3_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component3_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_component3 : compactSamplesD6Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component3_pos compactSamplesD6Chunk035_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk035_checked : compactSamplesD6Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk035_component0 compactSamplesD6Chunk035_component1 compactSamplesD6Chunk035_component2 compactSamplesD6Chunk035_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk036 : List (CompactSampleData 6) := [
  ⟨⟨![8013, 8226, 8726, 8888, 9204, 18143], 17⟩, ⟨⟨11960000000, 11960000000⟩, ⟨12493333328, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11724444514⟩⟩⟩,
  ⟨⟨![9059, 9272, 9610, 9772, 10292, 20395], 19⟩, ⟨⟨11960000000, 11960000000⟩, ⟨12493333328, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11713333402⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component0_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component0_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component0 : compactSamplesD6Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component0_pos compactSamplesD6Chunk036_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component1_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component1_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component1 : compactSamplesD6Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component1_pos compactSamplesD6Chunk036_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component2_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component2_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component2 : compactSamplesD6Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component2_pos compactSamplesD6Chunk036_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component3_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component3_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_component3 : compactSamplesD6Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component3_pos compactSamplesD6Chunk036_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk036_checked : compactSamplesD6Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk036_component0 compactSamplesD6Chunk036_component1 compactSamplesD6Chunk036_component2 compactSamplesD6Chunk036_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk037 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5052, 5436, 5492, 5632, 9692], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11793333412⟩⟩⟩,
  ⟨⟨![2826, 2854, 3256, 3284, 3382, 5998], 6⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11782222300⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component0_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component0_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component0 : compactSamplesD6Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component0_pos compactSamplesD6Chunk037_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component1_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component1_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component1 : compactSamplesD6Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component1_pos compactSamplesD6Chunk037_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component2_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component2_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component2 : compactSamplesD6Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component2_pos compactSamplesD6Chunk037_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component3_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component3_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_component3 : compactSamplesD6Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component3_pos compactSamplesD6Chunk037_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk037_checked : compactSamplesD6Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk037_component0 compactSamplesD6Chunk037_component1 compactSamplesD6Chunk037_component2 compactSamplesD6Chunk037_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk038 : List (CompactSampleData 6) := [
  ⟨⟨![5779, 6033, 6540, 6624, 6750, 11474], 12⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![2840, 3214, 3256, 3284, 3382, 5624], 6⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component0_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component0_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component0 : compactSamplesD6Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component0_pos compactSamplesD6Chunk038_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component1_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component1_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component1 : compactSamplesD6Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component1_pos compactSamplesD6Chunk038_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component2_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component2_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component2 : compactSamplesD6Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component2_pos compactSamplesD6Chunk038_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component3_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component3_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_component3 : compactSamplesD6Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component3_pos compactSamplesD6Chunk038_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk038_checked : compactSamplesD6Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk038_component0 compactSamplesD6Chunk038_component1 compactSamplesD6Chunk038_component2 compactSamplesD6Chunk038_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk039 : List (CompactSampleData 6) := [
  ⟨⟨![4902, 5202, 5436, 5492, 5632, 9336], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11815555636⟩⟩⟩,
  ⟨⟨![2798, 2826, 3256, 3284, 3382, 6054], 6⟩, ⟨⟨11840000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11777777854⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component0_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component0_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component0 : compactSamplesD6Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component0_pos compactSamplesD6Chunk039_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component1_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component1_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component1 : compactSamplesD6Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component1_pos compactSamplesD6Chunk039_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component2_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component2_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component2 : compactSamplesD6Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component2_pos compactSamplesD6Chunk039_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component3_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component3_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_component3 : compactSamplesD6Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component3_pos compactSamplesD6Chunk039_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk039_checked : compactSamplesD6Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk039_component0 compactSamplesD6Chunk039_component1 compactSamplesD6Chunk039_component2 compactSamplesD6Chunk039_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk040 : List (CompactSampleData 6) := [
  ⟨⟨![5709, 5991, 6624, 6708, 6750, 11418], 12⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![8470, 8801, 9014, 9176, 9798, 19541], 18⟩, ⟨⟨11990000000, 11990000000⟩, ⟨12528888884, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11708888956⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component0_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component0_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component0 : compactSamplesD6Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component0_pos compactSamplesD6Chunk040_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component1_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component1_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component1 : compactSamplesD6Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component1_pos compactSamplesD6Chunk040_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component2_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component2_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component2 : compactSamplesD6Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component2_pos compactSamplesD6Chunk040_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component3_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component3_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_component3 : compactSamplesD6Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component3_pos compactSamplesD6Chunk040_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk040_checked : compactSamplesD6Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk040_component0 compactSamplesD6Chunk040_component1 compactSamplesD6Chunk040_component2 compactSamplesD6Chunk040_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk041 : List (CompactSampleData 6) := [
  ⟨⟨![3740, 4346, 4360, 4388, 4514, 7452], 8⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![10075, 10193, 10406, 10568, 11292, 23066], 21⟩, ⟨⟨12020000000, 12020000000⟩, ⟨12564444440, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11704444510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component0_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component0_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component0 : compactSamplesD6Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component0_pos compactSamplesD6Chunk041_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component1_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component1_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component1 : compactSamplesD6Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component1_pos compactSamplesD6Chunk041_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component2_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component2_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component2 : compactSamplesD6Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component2_pos compactSamplesD6Chunk041_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component3_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component3_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_component3 : compactSamplesD6Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component3_pos compactSamplesD6Chunk041_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk041_checked : compactSamplesD6Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk041_component0 compactSamplesD6Chunk041_component1 compactSamplesD6Chunk041_component2 compactSamplesD6Chunk041_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk042 : List (CompactSampleData 6) := [
  ⟨⟨![9029, 9147, 9360, 9522, 10116, 21226], 19⟩, ⟨⟨11970000000, 11970000000⟩, ⟨12542222210, 12506666626⟩, ⟨12000000000, 12000000000⟩, ⟨12004444444, 11715555620⟩⟩⟩,
  ⟨⟨![5734, 5780, 5803, 5849, 6272, 10162], 11⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9360000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component0_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component0_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component0 : compactSamplesD6Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component0_pos compactSamplesD6Chunk042_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component1_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component1_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component1 : compactSamplesD6Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component1_pos compactSamplesD6Chunk042_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component2_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component2_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component2 : compactSamplesD6Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component2_pos compactSamplesD6Chunk042_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component3_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component3_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_component3 : compactSamplesD6Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component3_pos compactSamplesD6Chunk042_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk042_checked : compactSamplesD6Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk042_component0 compactSamplesD6Chunk042_component1 compactSamplesD6Chunk042_component2 compactSamplesD6Chunk042_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk043 : List (CompactSampleData 6) := [
  ⟨⟨![11292, 11458, 11541, 12182, 12581, 20146], 22⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9420000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![9362, 9454, 9500, 9890, 10280, 16314], 18⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9390000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component0_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component0_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component0 : compactSamplesD6Chunk043.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component0_pos compactSamplesD6Chunk043_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component1_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component1_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component1 : compactSamplesD6Chunk043.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component1_pos compactSamplesD6Chunk043_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component2_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component2_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component2 : compactSamplesD6Chunk043.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component2_pos compactSamplesD6Chunk043_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component3_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component3_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_component3 : compactSamplesD6Chunk043.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component3_pos compactSamplesD6Chunk043_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk043_checked : compactSamplesD6Chunk043.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk043_component0 compactSamplesD6Chunk043_component1 compactSamplesD6Chunk043_component2 compactSamplesD6Chunk043_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk044 : List (CompactSampleData 6) := [
  ⟨⟨![7929, 8183, 8609, 8786, 9354, 14739], 16⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![9126, 9352, 9597, 9960, 10407, 16358], 18⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9450000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component0_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component0_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component0 : compactSamplesD6Chunk044.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component0_pos compactSamplesD6Chunk044_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component1_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component1_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component1 : compactSamplesD6Chunk044.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component1_pos compactSamplesD6Chunk044_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component2_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component2_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component2 : compactSamplesD6Chunk044.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component2_pos compactSamplesD6Chunk044_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component3_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component3_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_component3 : compactSamplesD6Chunk044.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component3_pos compactSamplesD6Chunk044_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk044_checked : compactSamplesD6Chunk044.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk044_component0 compactSamplesD6Chunk044_component1 compactSamplesD6Chunk044_component2 compactSamplesD6Chunk044_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk045 : List (CompactSampleData 6) := [
  ⟨⟨![8773, 8925, 9110, 9352, 9767, 15273], 17⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9420000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5702, 5970, 6666, 6750, 7060, 11052], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9453849258⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component0_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component0_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component0 : compactSamplesD6Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component0_pos compactSamplesD6Chunk045_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component1_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component1_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component1 : compactSamplesD6Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component1_pos compactSamplesD6Chunk045_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component2_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component2_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component2 : compactSamplesD6Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component2_pos compactSamplesD6Chunk045_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component3_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component3_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_component3 : compactSamplesD6Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component3_pos compactSamplesD6Chunk045_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk045_checked : compactSamplesD6Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk045_component0 compactSamplesD6Chunk045_component1 compactSamplesD6Chunk045_component2 compactSamplesD6Chunk045_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk046 : List (CompactSampleData 6) := [
  ⟨⟨![6783, 7065, 7728, 7840, 8250, 12734], 14⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![5948, 6202, 6582, 6750, 6919, 10799], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9470000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component0_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component0_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component0 : compactSamplesD6Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component0_pos compactSamplesD6Chunk046_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component1_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component1_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component1 : compactSamplesD6Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component1_pos compactSamplesD6Chunk046_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component2_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component2_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component2 : compactSamplesD6Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component2_pos compactSamplesD6Chunk046_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component3_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component3_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_component3 : compactSamplesD6Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component3_pos compactSamplesD6Chunk046_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk046_checked : compactSamplesD6Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk046_component0 compactSamplesD6Chunk046_component1 compactSamplesD6Chunk046_component2 compactSamplesD6Chunk046_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk047 : List (CompactSampleData 6) := [
  ⟨⟨![6096, 6276, 6624, 6736, 6882, 10586], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9440000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9057, 9964, 10140, 10354, 11429, 17456], 19⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component0_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component0_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component0 : compactSamplesD6Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component0_pos compactSamplesD6Chunk047_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component1_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component1_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component1 : compactSamplesD6Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component1_pos compactSamplesD6Chunk047_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component2_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component2_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component2 : compactSamplesD6Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component2_pos compactSamplesD6Chunk047_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component3_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component3_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_component3 : compactSamplesD6Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component3_pos compactSamplesD6Chunk047_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk047_checked : compactSamplesD6Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk047_component0 compactSamplesD6Chunk047_component1 compactSamplesD6Chunk047_component2 compactSamplesD6Chunk047_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk048 : List (CompactSampleData 6) := [
  ⟨⟨![7296, 7800, 8071, 8248, 8936, 13649], 15⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8971, 9493, 9611, 9974, 10601, 16150], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component0_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component0_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component0 : compactSamplesD6Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component0_pos compactSamplesD6Chunk048_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component1_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component1_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component1 : compactSamplesD6Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component1_pos compactSamplesD6Chunk048_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component2_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component2_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component2 : compactSamplesD6Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component2_pos compactSamplesD6Chunk048_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component3_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component3_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_component3 : compactSamplesD6Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component3_pos compactSamplesD6Chunk048_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk048_checked : compactSamplesD6Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk048_component0 compactSamplesD6Chunk048_component1 compactSamplesD6Chunk048_component2 compactSamplesD6Chunk048_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk049 : List (CompactSampleData 6) := [
  ⟨⟨![9193, 9581, 9676, 9918, 10453, 15979], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9450000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6628, 7234, 7728, 7840, 8472, 12498], 14⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component0_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component0_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component0 : compactSamplesD6Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component0_pos compactSamplesD6Chunk049_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component1_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component1_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component1 : compactSamplesD6Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component1_pos compactSamplesD6Chunk049_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component2_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component2_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component2 : compactSamplesD6Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component2_pos compactSamplesD6Chunk049_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component3_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component3_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_component3 : compactSamplesD6Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component3_pos compactSamplesD6Chunk049_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk049_checked : compactSamplesD6Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk049_component0 compactSamplesD6Chunk049_component1 compactSamplesD6Chunk049_component2 compactSamplesD6Chunk049_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk050 : List (CompactSampleData 6) := [
  ⟨⟨![6271, 6895, 7134, 7302, 7753, 11445], 13⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6994, 7484, 7728, 7840, 8208, 12146], 14⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9470000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component0_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component0_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component0 : compactSamplesD6Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component0_pos compactSamplesD6Chunk050_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component1_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component1_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component1 : compactSamplesD6Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component1_pos compactSamplesD6Chunk050_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component2_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component2_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component2 : compactSamplesD6Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component2_pos compactSamplesD6Chunk050_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component3_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component3_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_component3 : compactSamplesD6Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component3_pos compactSamplesD6Chunk050_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk050_checked : compactSamplesD6Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk050_component0 compactSamplesD6Chunk050_component1 compactSamplesD6Chunk050_component2 compactSamplesD6Chunk050_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk051 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5436, 5492, 5632, 6002, 8742], 10⟩, ⟨⟨9430000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5920, 6540, 6624, 6750, 7060, 10306], 12⟩, ⟨⟨9430000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9490000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component0_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component0_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component0 : compactSamplesD6Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component0_pos compactSamplesD6Chunk051_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component1_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component1_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component1 : compactSamplesD6Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component1_pos compactSamplesD6Chunk051_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component2_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component2_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component2 : compactSamplesD6Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component2_pos compactSamplesD6Chunk051_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component3_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component3_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_component3 : compactSamplesD6Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component3_pos compactSamplesD6Chunk051_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk051_checked : compactSamplesD6Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk051_component0 compactSamplesD6Chunk051_component1 compactSamplesD6Chunk051_component2 compactSamplesD6Chunk051_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk052 : List (CompactSampleData 6) := [
  ⟨⟨![5864, 6624, 6708, 6750, 7088, 10166], 12⟩, ⟨⟨9410000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9502, 10431, 10565, 10874, 15159, 15469], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component0_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component0_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component0 : compactSamplesD6Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component0_pos compactSamplesD6Chunk052_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component1_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component1_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component1 : compactSamplesD6Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component1_pos compactSamplesD6Chunk052_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component2_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component2_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component2 : compactSamplesD6Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component2_pos compactSamplesD6Chunk052_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component3_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component3_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_component3 : compactSamplesD6Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component3_pos compactSamplesD6Chunk052_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk052_checked : compactSamplesD6Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk052_component0 compactSamplesD6Chunk052_component1 compactSamplesD6Chunk052_component2 compactSamplesD6Chunk052_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk053 : List (CompactSampleData 6) := [
  ⟨⟨![5788, 6184, 6272, 6316, 9232, 9408], 12⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![9539, 10278, 10486, 11018, 15022, 15657], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component0_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component0_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component0 : compactSamplesD6Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component0_pos compactSamplesD6Chunk053_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component1_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component1_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component1 : compactSamplesD6Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component1_pos compactSamplesD6Chunk053_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component2_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component2_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component2 : compactSamplesD6Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component2_pos compactSamplesD6Chunk053_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component3_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component3_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_component3 : compactSamplesD6Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component3_pos compactSamplesD6Chunk053_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk053_checked : compactSamplesD6Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk053_component0 compactSamplesD6Chunk053_component1 compactSamplesD6Chunk053_component2 compactSamplesD6Chunk053_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk054 : List (CompactSampleData 6) := [
  ⟨⟨![7755, 8049, 8211, 8710, 12122, 12753], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![8221, 8548, 8830, 9464, 13008, 13129], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component0_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component0_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component0 : compactSamplesD6Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component0_pos compactSamplesD6Chunk054_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component1_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component1_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component1 : compactSamplesD6Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component1_pos compactSamplesD6Chunk054_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component2_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component2_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component2 : compactSamplesD6Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component2_pos compactSamplesD6Chunk054_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component3_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component3_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_component3 : compactSamplesD6Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component3_pos compactSamplesD6Chunk054_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk054_checked : compactSamplesD6Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk054_component0 compactSamplesD6Chunk054_component1 compactSamplesD6Chunk054_component2 compactSamplesD6Chunk054_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk055 : List (CompactSampleData 6) := [
  ⟨⟨![9295, 9413, 9649, 10538, 14576, 14929], 19⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![6709, 7084, 7408, 7622, 10332, 11245], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component0_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component0_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component0 : compactSamplesD6Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component0_pos compactSamplesD6Chunk055_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component1_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component1_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component1 : compactSamplesD6Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component1_pos compactSamplesD6Chunk055_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component2_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component2_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component2 : compactSamplesD6Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component2_pos compactSamplesD6Chunk055_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component3_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component3_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_component3 : compactSamplesD6Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component3_pos compactSamplesD6Chunk055_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk055_checked : compactSamplesD6Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk055_component0 compactSamplesD6Chunk055_component1 compactSamplesD6Chunk055_component2 compactSamplesD6Chunk055_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk056 : List (CompactSampleData 6) := [
  ⟨⟨![7755, 7968, 8292, 8710, 11960, 12915], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![6785, 7295, 7496, 7738, 10476, 10610], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component0_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component0_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component0 : compactSamplesD6Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component0_pos compactSamplesD6Chunk056_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component1_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component1_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component1 : compactSamplesD6Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component1_pos compactSamplesD6Chunk056_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component2_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component2_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component2 : compactSamplesD6Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component2_pos compactSamplesD6Chunk056_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component3_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component3_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_component3 : compactSamplesD6Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component3_pos compactSamplesD6Chunk056_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk056_checked : compactSamplesD6Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk056_component0 compactSamplesD6Chunk056_component1 compactSamplesD6Chunk056_component2 compactSamplesD6Chunk056_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk057 : List (CompactSampleData 6) := [
  ⟨⟨![7787, 8209, 8521, 8884, 11921, 12278], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8362, 8548, 8971, 9464, 12867, 12988], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component0_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component0_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component0 : compactSamplesD6Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component0_pos compactSamplesD6Chunk057_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component1_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component1_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component1 : compactSamplesD6Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component1_pos compactSamplesD6Chunk057_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component2_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component2_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component2 : compactSamplesD6Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component2_pos compactSamplesD6Chunk057_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component3_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component3_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_component3 : compactSamplesD6Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component3_pos compactSamplesD6Chunk057_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk057_checked : compactSamplesD6Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk057_component0 compactSamplesD6Chunk057_component1 compactSamplesD6Chunk057_component2 compactSamplesD6Chunk057_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk058 : List (CompactSampleData 6) := [
  ⟨⟨![6871, 7033, 7519, 7724, 10200, 11053], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![11562, 12312, 12636, 13008, 16245, 20637], 24⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component0_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component0_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component0 : compactSamplesD6Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component0_pos compactSamplesD6Chunk058_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component1_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component1_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component1 : compactSamplesD6Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component1_pos compactSamplesD6Chunk058_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component2_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component2_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component2 : compactSamplesD6Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component2_pos compactSamplesD6Chunk058_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component3_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component3_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_component3 : compactSamplesD6Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component3_pos compactSamplesD6Chunk058_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk058_checked : compactSamplesD6Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk058_component0 compactSamplesD6Chunk058_component1 compactSamplesD6Chunk058_component2 compactSamplesD6Chunk058_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk059 : List (CompactSampleData 6) := [
  ⟨⟨![13654, 14080, 14404, 15184, 19153, 24325], 28⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![9868, 10192, 10678, 10976, 13279, 17007], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component0_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component0_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component0 : compactSamplesD6Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component0_pos compactSamplesD6Chunk059_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component1_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component1_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component1 : compactSamplesD6Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component1_pos compactSamplesD6Chunk059_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component2_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component2_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component2 : compactSamplesD6Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component2_pos compactSamplesD6Chunk059_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component3_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component3_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_component3 : compactSamplesD6Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component3_pos compactSamplesD6Chunk059_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk059_checked : compactSamplesD6Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk059_component0 compactSamplesD6Chunk059_component1 compactSamplesD6Chunk059_component2 compactSamplesD6Chunk059_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk060 : List (CompactSampleData 6) := [
  ⟨⟨![8344, 9011, 9087, 9450, 12578, 12730], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![10965, 11544, 11680, 12294, 16069, 16648], 22⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component0_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component0_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component0 : compactSamplesD6Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component0_pos compactSamplesD6Chunk060_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component1_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component1_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component1 : compactSamplesD6Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component1_pos compactSamplesD6Chunk060_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component2_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component2_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component2 : compactSamplesD6Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component2_pos compactSamplesD6Chunk060_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component3_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component3_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_component3 : compactSamplesD6Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component3_pos compactSamplesD6Chunk060_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk060_checked : compactSamplesD6Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk060_component0 compactSamplesD6Chunk060_component1 compactSamplesD6Chunk060_component2 compactSamplesD6Chunk060_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk061 : List (CompactSampleData 6) := [
  ⟨⟨![12175, 12426, 12622, 13440, 17743, 17994], 24⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![8105, 8313, 8521, 8884, 11499, 12278], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component0_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component0_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component0 : compactSamplesD6Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component0_pos compactSamplesD6Chunk061_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component1_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component1_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component1 : compactSamplesD6Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component1_pos compactSamplesD6Chunk061_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component2_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component2_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component2 : compactSamplesD6Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component2_pos compactSamplesD6Chunk061_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component3_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component3_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_component3 : compactSamplesD6Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component3_pos compactSamplesD6Chunk061_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk061_checked : compactSamplesD6Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk061_component0 compactSamplesD6Chunk061_component1 compactSamplesD6Chunk061_component2 compactSamplesD6Chunk061_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk062 : List (CompactSampleData 6) := [
  ⟨⟨![13162, 13578, 13786, 14400, 17078, 21596], 26⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6553, 6942, 6995, 7172, 9516, 9622], 13⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component0_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component0_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component0 : compactSamplesD6Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component0_pos compactSamplesD6Chunk062_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component1_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component1_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component1 : compactSamplesD6Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component1_pos compactSamplesD6Chunk062_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component2_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component2_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component2 : compactSamplesD6Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component2_pos compactSamplesD6Chunk062_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component3_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component3_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_component3 : compactSamplesD6Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component3_pos compactSamplesD6Chunk062_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk062_checked : compactSamplesD6Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk062_component0 compactSamplesD6Chunk062_component1 compactSamplesD6Chunk062_component2 compactSamplesD6Chunk062_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk063 : List (CompactSampleData 6) := [
  ⟨⟨![8710, 9011, 9087, 9450, 12288, 12654], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9883, 10004, 10103, 10596, 13814, 14000], 19⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component0_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component0_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component0 : compactSamplesD6Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component0_pos compactSamplesD6Chunk063_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component1_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component1_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component1 : compactSamplesD6Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component1_pos compactSamplesD6Chunk063_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component2_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component2_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component2 : compactSamplesD6Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component2_pos compactSamplesD6Chunk063_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component3_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component3_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_component3 : compactSamplesD6Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component3_pos compactSamplesD6Chunk063_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk063_checked : compactSamplesD6Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk063_component0 compactSamplesD6Chunk063_component1 compactSamplesD6Chunk063_component2 compactSamplesD6Chunk063_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk064 : List (CompactSampleData 6) := [
  ⟨⟨![7228, 7362, 7496, 7738, 10033, 10543], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![14024, 14306, 14454, 14882, 17329, 22205], 27⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component0_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component0_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component0 : compactSamplesD6Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component0_pos compactSamplesD6Chunk064_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component1_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component1_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component1 : compactSamplesD6Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component1_pos compactSamplesD6Chunk064_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component2_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component2_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component2 : compactSamplesD6Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component2_pos compactSamplesD6Chunk064_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component3_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component3_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_component3 : compactSamplesD6Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component3_pos compactSamplesD6Chunk064_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk064_checked : compactSamplesD6Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk064_component0 compactSamplesD6Chunk064_component1 compactSamplesD6Chunk064_component2 compactSamplesD6Chunk064_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk065 : List (CompactSampleData 6) := [
  ⟨⟨![4684, 5080, 5168, 5212, 7840, 8016], 10⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![6614, 6908, 7070, 7606, 10767, 11435], 14⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component0_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component0_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component0 : compactSamplesD6Chunk065.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component0_pos compactSamplesD6Chunk065_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component1_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component1_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component1 : compactSamplesD6Chunk065.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component1_pos compactSamplesD6Chunk065_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component2_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component2_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component2 : compactSamplesD6Chunk065.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component2_pos compactSamplesD6Chunk065_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component3_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component3_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_component3 : compactSamplesD6Chunk065.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component3_pos compactSamplesD6Chunk065_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk065_checked : compactSamplesD6Chunk065.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk065_component0 compactSamplesD6Chunk065_component1 compactSamplesD6Chunk065_component2 compactSamplesD6Chunk065_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk066 : List (CompactSampleData 6) := [
  ⟨⟨![7616, 7734, 7970, 8868, 12511, 12901], 16⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![6614, 6827, 7151, 7606, 10605, 11597], 14⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component0_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component0_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component0 : compactSamplesD6Chunk066.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component0_pos compactSamplesD6Chunk066_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component1_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component1_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component1 : compactSamplesD6Chunk066.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component1_pos compactSamplesD6Chunk066_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component2_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component2_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component2 : compactSamplesD6Chunk066.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component2_pos compactSamplesD6Chunk066_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component3_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component3_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_component3 : compactSamplesD6Chunk066.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component3_pos compactSamplesD6Chunk066_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk066_checked : compactSamplesD6Chunk066.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk066_component0 compactSamplesD6Chunk066_component1 compactSamplesD6Chunk066_component2 compactSamplesD6Chunk066_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk067 : List (CompactSampleData 6) := [
  ⟨⟨![11372, 11798, 12122, 12976, 16981, 21151], 24⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![5672, 6200, 6624, 6736, 8880, 9088], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component0_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component0_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component0 : compactSamplesD6Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component0_pos compactSamplesD6Chunk067_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component1_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component1_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component1 : compactSamplesD6Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component1_pos compactSamplesD6Chunk067_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component2_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component2_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component2 : compactSamplesD6Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component2_pos compactSamplesD6Chunk067_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component3_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component3_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_component3 : compactSamplesD6Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component3_pos compactSamplesD6Chunk067_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk067_checked : compactSamplesD6Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk067_component0 compactSamplesD6Chunk067_component1 compactSamplesD6Chunk067_component2 compactSamplesD6Chunk067_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk068 : List (CompactSampleData 6) := [
  ⟨⟨![5709, 6075, 6582, 6750, 8859, 9225], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![4818, 4874, 5464, 5632, 7578, 7634], 10⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component0_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component0_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component0 : compactSamplesD6Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component0_pos compactSamplesD6Chunk068_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component1_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component1_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component1 : compactSamplesD6Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component1_pos compactSamplesD6Chunk068_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component2_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component2_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component2 : compactSamplesD6Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component2_pos compactSamplesD6Chunk068_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component3_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component3_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_component3 : compactSamplesD6Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component3_pos compactSamplesD6Chunk068_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk068_checked : compactSamplesD6Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk068_component0 compactSamplesD6Chunk068_component1 compactSamplesD6Chunk068_component2 compactSamplesD6Chunk068_component3

end Goldbach.DS6.Finite

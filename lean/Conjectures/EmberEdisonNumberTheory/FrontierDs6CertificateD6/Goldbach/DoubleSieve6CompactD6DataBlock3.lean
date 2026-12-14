import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock3 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk139 : List (CompactSampleData 6) := [
  ⟨⟨![4709, 5219, 5288, 5706, 7516, 7562], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![6639, 7149, 7329, 8044, 10397, 10842], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7093849238⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component0_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component0_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component0 : compactSamplesD6Chunk139.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component0_pos compactSamplesD6Chunk139_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component1_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component1_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component1 : compactSamplesD6Chunk139.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component1_pos compactSamplesD6Chunk139_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component2_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component2_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component2 : compactSamplesD6Chunk139.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component2_pos compactSamplesD6Chunk139_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component3_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component3_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_component3 : compactSamplesD6Chunk139.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component3_pos compactSamplesD6Chunk139_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk139_checked : compactSamplesD6Chunk139.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk139_component0 compactSamplesD6Chunk139_component1 compactSamplesD6Chunk139_component2 compactSamplesD6Chunk139_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk140 : List (CompactSampleData 6) := [
  ⟨⟨![8142, 8504, 8795, 9816, 12823, 13120], 17⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7200000000, 7160000000⟩, ⟨7200000000, 7089404794⟩⟩⟩,
  ⟨⟨![3359, 3433, 3655, 4036, 5020, 5697], 7⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7098293682⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component0_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component0_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component0 : compactSamplesD6Chunk140.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component0_pos compactSamplesD6Chunk140_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component1_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component1_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component1 : compactSamplesD6Chunk140.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component1_pos compactSamplesD6Chunk140_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component2_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component2_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component2 : compactSamplesD6Chunk140.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component2_pos compactSamplesD6Chunk140_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component3_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component3_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_component3 : compactSamplesD6Chunk140.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component3_pos compactSamplesD6Chunk140_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk140_checked : compactSamplesD6Chunk140.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk140_component0 compactSamplesD6Chunk140_component1 compactSamplesD6Chunk140_component2 compactSamplesD6Chunk140_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk141 : List (CompactSampleData 6) := [
  ⟨⟨![4714, 4936, 5084, 5808, 6717, 8741], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7098809554⟩⟩⟩,
  ⟨⟨![6718, 6792, 6940, 8072, 9537, 12341], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7094880982⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component0_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component0_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component0 : compactSamplesD6Chunk141.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component0_pos compactSamplesD6Chunk141_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component1_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component1_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component1 : compactSamplesD6Chunk141.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component1_pos compactSamplesD6Chunk141_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component2_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component2_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component2 : compactSamplesD6Chunk141.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component2_pos compactSamplesD6Chunk141_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component3_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component3_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_component3 : compactSamplesD6Chunk141.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component3_pos compactSamplesD6Chunk141_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk141_checked : compactSamplesD6Chunk141.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk141_component0 compactSamplesD6Chunk141_component1 compactSamplesD6Chunk141_component2 compactSamplesD6Chunk141_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk142 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4936, 5158, 5808, 6643, 8667], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102738126⟩⟩⟩,
  ⟨⟨![9228, 10071, 10103, 10818, 14058, 14122], 19⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component0_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component0_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component0 : compactSamplesD6Chunk142.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component0_pos compactSamplesD6Chunk142_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component1_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component1_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component1 : compactSamplesD6Chunk142.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component1_pos compactSamplesD6Chunk142_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component2_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component2_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component2 : compactSamplesD6Chunk142.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component2_pos compactSamplesD6Chunk142_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component3_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component3_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_component3 : compactSamplesD6Chunk142.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component3_pos compactSamplesD6Chunk142_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk142_checked : compactSamplesD6Chunk142.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk142_component0 compactSamplesD6Chunk142_component1 compactSamplesD6Chunk142_component2 compactSamplesD6Chunk142_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk143 : List (CompactSampleData 6) := [
  ⟨⟨![14345, 15188, 15280, 16598, 21073, 21916], 29⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7140000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![18051, 18654, 18806, 20680, 26403, 27006], 36⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7140000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component0_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component0_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component0 : compactSamplesD6Chunk143.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component0_pos compactSamplesD6Chunk143_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component1_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component1_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component1 : compactSamplesD6Chunk143.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component1_pos compactSamplesD6Chunk143_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component2_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component2_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component2 : compactSamplesD6Chunk143.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component2_pos compactSamplesD6Chunk143_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component3_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component3_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_component3 : compactSamplesD6Chunk143.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component3_pos compactSamplesD6Chunk143_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk143_checked : compactSamplesD6Chunk143.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk143_component0 compactSamplesD6Chunk143_component1 compactSamplesD6Chunk143_component2 compactSamplesD6Chunk143_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk144 : List (CompactSampleData 6) := [
  ⟨⟨![7089, 7209, 7329, 8044, 9887, 10842], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![12146, 12386, 12506, 13824, 15610, 19928], 24⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component0_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component0_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component0 : compactSamplesD6Chunk144.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component0_pos compactSamplesD6Chunk144_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component1_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component1_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component1 : compactSamplesD6Chunk144.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component1_pos compactSamplesD6Chunk144_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component2_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component2_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component2 : compactSamplesD6Chunk144.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component2_pos compactSamplesD6Chunk144_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component3_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component3_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_component3 : compactSamplesD6Chunk144.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component3_pos compactSamplesD6Chunk144_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk144_checked : compactSamplesD6Chunk144.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk144_component0 compactSamplesD6Chunk144_component1 compactSamplesD6Chunk144_component2 compactSamplesD6Chunk144_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk145 : List (CompactSampleData 6) := [
  ⟨⟨![5493, 5882, 5891, 6244, 8036, 8054], 11⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7110000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9682, 10071, 10103, 10818, 13636, 14090], 19⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7110000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component0_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component0_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component0 : compactSamplesD6Chunk145.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component0_pos compactSamplesD6Chunk145_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component1_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component1_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component1 : compactSamplesD6Chunk145.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component1_pos compactSamplesD6Chunk145_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component2_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component2_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component2 : compactSamplesD6Chunk145.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component2_pos compactSamplesD6Chunk145_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component3_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component3_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_component3 : compactSamplesD6Chunk145.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component3_pos compactSamplesD6Chunk145_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk145_checked : compactSamplesD6Chunk145.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk145_component0 compactSamplesD6Chunk145_component1 compactSamplesD6Chunk145_component2 compactSamplesD6Chunk145_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk146 : List (CompactSampleData 6) := [
  ⟨⟨![12887, 13184, 13239, 14260, 18034, 18396], 25⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7110000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![5196, 5242, 5288, 5706, 7029, 7539], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7110000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component0_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component0_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component0 : compactSamplesD6Chunk146.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component0_pos compactSamplesD6Chunk146_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component1_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component1_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component1 : compactSamplesD6Chunk146.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component1_pos compactSamplesD6Chunk146_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component2_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component2_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component2 : compactSamplesD6Chunk146.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component2_pos compactSamplesD6Chunk146_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component3_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component3_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_component3 : compactSamplesD6Chunk146.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component3_pos compactSamplesD6Chunk146_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk146_checked : compactSamplesD6Chunk146.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk146_component0 compactSamplesD6Chunk146_component1 compactSamplesD6Chunk146_component2 compactSamplesD6Chunk146_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk147 : List (CompactSampleData 6) := [
  ⟨⟨![9362, 9454, 9500, 10280, 11565, 14639], 18⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7110000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 5975, 6643], 8⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7206666666, 7200000000⟩, ⟨7204444444, 7085992094⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component0_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component0_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component0 : compactSamplesD6Chunk147.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component0_pos compactSamplesD6Chunk147_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component1_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component1_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component1 : compactSamplesD6Chunk147.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component1_pos compactSamplesD6Chunk147_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component2_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component2_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component2 : compactSamplesD6Chunk147.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component2_pos compactSamplesD6Chunk147_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component3_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component3_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_component3 : compactSamplesD6Chunk147.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component3_pos compactSamplesD6Chunk147_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk147_checked : compactSamplesD6Chunk147.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk147_component0 compactSamplesD6Chunk147_component1 compactSamplesD6Chunk147_component2 compactSamplesD6Chunk147_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk148 : List (CompactSampleData 6) := [
  ⟨⟨![6644, 6718, 6866, 8072, 10767, 11333], 14⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7200000000, 7200000000⟩, ⟨7204444444, 7081547650⟩⟩⟩,
  ⟨⟨![3786, 3823, 3971, 4602, 5901, 6717], 8⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7213333332, 7200000000⟩, ⟨7204444444, 7090436538⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component0_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component0_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component0 : compactSamplesD6Chunk148.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component0_pos compactSamplesD6Chunk148_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component1_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component1_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component1 : compactSamplesD6Chunk148.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component1_pos compactSamplesD6Chunk148_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component2_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component2_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component2 : compactSamplesD6Chunk148.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component2_pos compactSamplesD6Chunk148_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component3_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component3_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_component3 : compactSamplesD6Chunk148.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component3_pos compactSamplesD6Chunk148_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk148_checked : compactSamplesD6Chunk148.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk148_component0 compactSamplesD6Chunk148_component1 compactSamplesD6Chunk148_component2 compactSamplesD6Chunk148_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk149 : List (CompactSampleData 6) := [
  ⟨⟨![6644, 6718, 6866, 8072, 9685, 12415], 14⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7219999998, 7200000000⟩, ⟨7204444444, 7094880982⟩⟩⟩,
  ⟨⟨![5628, 6193, 6550, 6875, 8917, 9037], 12⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7098293682⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component0_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component0_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component0 : compactSamplesD6Chunk149.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component0_pos compactSamplesD6Chunk149_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component1_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component1_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component1 : compactSamplesD6Chunk149.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component1_pos compactSamplesD6Chunk149_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component2_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component2_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component2 : compactSamplesD6Chunk149.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component2_pos compactSamplesD6Chunk149_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component3_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component3_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_component3 : compactSamplesD6Chunk149.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component3_pos compactSamplesD6Chunk149_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk149_checked : compactSamplesD6Chunk149.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk149_component0 compactSamplesD6Chunk149_component1 compactSamplesD6Chunk149_component2 compactSamplesD6Chunk149_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk150 : List (CompactSampleData 6) := [
  ⟨⟨![7057, 7548, 8090, 8721, 11028, 11556], 15⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7093849238⟩⟩⟩,
  ⟨⟨![7558, 7827, 8554, 9435, 11960, 12266], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7089404794⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component0_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component0_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component0 : compactSamplesD6Chunk150.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component0_pos compactSamplesD6Chunk150_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component1_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component1_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component1 : compactSamplesD6Chunk150.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component1_pos compactSamplesD6Chunk150_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component2_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component2_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component2 : compactSamplesD6Chunk150.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component2_pos compactSamplesD6Chunk150_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component3_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component3_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_component3 : compactSamplesD6Chunk150.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component3_pos compactSamplesD6Chunk150_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk150_checked : compactSamplesD6Chunk150.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk150_component0 compactSamplesD6Chunk150_component1 compactSamplesD6Chunk150_component2 compactSamplesD6Chunk150_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk151 : List (CompactSampleData 6) := [
  ⟨⟨![9474, 9742, 11032, 11802, 13620, 16330], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![9474, 9816, 10902, 11728, 12988, 17092], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component0_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component0_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component0 : compactSamplesD6Chunk151.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component0_pos compactSamplesD6Chunk151_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component1_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component1_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component1 : compactSamplesD6Chunk151.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component1_pos compactSamplesD6Chunk151_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component2_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component2_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component2 : compactSamplesD6Chunk151.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component2_pos compactSamplesD6Chunk151_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component3_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component3_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_component3 : compactSamplesD6Chunk151.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component3_pos compactSamplesD6Chunk151_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk151_checked : compactSamplesD6Chunk151.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk151_component0 compactSamplesD6Chunk151_component1 compactSamplesD6Chunk151_component2 compactSamplesD6Chunk151_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk152 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 11054, 11430, 12061, 15385, 15523], 21⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![13696, 14529, 15104, 16254, 20192, 21025], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component0_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component0_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component0 : compactSamplesD6Chunk152.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component0_pos compactSamplesD6Chunk152_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component1_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component1_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component1 : compactSamplesD6Chunk152.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component1_pos compactSamplesD6Chunk152_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component2_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component2_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component2 : compactSamplesD6Chunk152.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component2_pos compactSamplesD6Chunk152_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component3_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component3_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_component3 : compactSamplesD6Chunk152.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component3_pos compactSamplesD6Chunk152_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk152_checked : compactSamplesD6Chunk152.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk152_component0 compactSamplesD6Chunk152_component1 compactSamplesD6Chunk152_component2 compactSamplesD6Chunk152_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk153 : List (CompactSampleData 6) := [
  ⟨⟨![15834, 16353, 17192, 18786, 23258, 23777], 32⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7160000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![11733, 12047, 13138, 14209, 16219, 19054], 24⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component0_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component0_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component0 : compactSamplesD6Chunk153.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component0_pos compactSamplesD6Chunk153_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component1_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component1_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component1 : compactSamplesD6Chunk153.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component1_pos compactSamplesD6Chunk153_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component2_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component2_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component2 : compactSamplesD6Chunk153.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component2_pos compactSamplesD6Chunk153_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component3_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component3_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_component3 : compactSamplesD6Chunk153.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component3_pos compactSamplesD6Chunk153_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk153_checked : compactSamplesD6Chunk153.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk153_component0 compactSamplesD6Chunk153_component1 compactSamplesD6Chunk153_component2 compactSamplesD6Chunk153_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk154 : List (CompactSampleData 6) := [
  ⟨⟨![13793, 14227, 15114, 16445, 17980, 23241], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![7924, 8470, 8786, 9148, 11590, 11682], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component0_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component0_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component0 : compactSamplesD6Chunk154.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component0_pos compactSamplesD6Chunk154_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component1_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component1_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component1 : compactSamplesD6Chunk154.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component1_pos compactSamplesD6Chunk154_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component2_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component2_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component2 : compactSamplesD6Chunk154.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component2_pos compactSamplesD6Chunk154_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component3_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component3_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_component3 : compactSamplesD6Chunk154.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component3_pos compactSamplesD6Chunk154_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk154_checked : compactSamplesD6Chunk154.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk154_component0 compactSamplesD6Chunk154_component1 compactSamplesD6Chunk154_component2 compactSamplesD6Chunk154_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk155 : List (CompactSampleData 6) := [
  ⟨⟨![10582, 11054, 11430, 12061, 15019, 15454], 21⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7130000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![12757, 13063, 13564, 14445, 17951, 18220], 25⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7130000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component0_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component0_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component0 : compactSamplesD6Chunk155.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component0_pos compactSamplesD6Chunk155_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component1_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component1_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component1 : compactSamplesD6Chunk155.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component1_pos compactSamplesD6Chunk155_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component2_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component2_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component2 : compactSamplesD6Chunk155.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component2_pos compactSamplesD6Chunk155_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component3_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component3_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_component3 : compactSamplesD6Chunk155.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component3_pos compactSamplesD6Chunk155_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk155_checked : compactSamplesD6Chunk155.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk155_component0 compactSamplesD6Chunk155_component1 compactSamplesD6Chunk155_component2 compactSamplesD6Chunk155_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk156 : List (CompactSampleData 6) := [
  ⟨⟨![7636, 7830, 8248, 8610, 10351, 11325], 15⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![10234, 10474, 10892, 11486, 12734, 16180], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7130000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component0_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component0_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component0 : compactSamplesD6Chunk156.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component0_pos compactSamplesD6Chunk156_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component1_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component1_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component1 : compactSamplesD6Chunk156.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component1_pos compactSamplesD6Chunk156_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component2_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component2_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component2 : compactSamplesD6Chunk156.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component2_pos compactSamplesD6Chunk156_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component3_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component3_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_component3 : compactSamplesD6Chunk156.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component3_pos compactSamplesD6Chunk156_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk156_checked : compactSamplesD6Chunk156.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk156_component0 compactSamplesD6Chunk156_component1 compactSamplesD6Chunk156_component2 compactSamplesD6Chunk156_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk157 : List (CompactSampleData 6) := [
  ⟨⟨![10514, 11703, 12010, 12775, 15993, 16205], 22⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![18685, 20642, 21224, 23396, 26907, 29546], 39⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component0_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component0_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component0 : compactSamplesD6Chunk157.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component0_pos compactSamplesD6Chunk157_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component1_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component1_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component1 : compactSamplesD6Chunk157.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component1_pos compactSamplesD6Chunk157_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component2_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component2_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component2 : compactSamplesD6Chunk157.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component2_pos compactSamplesD6Chunk157_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component3_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component3_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_component3 : compactSamplesD6Chunk157.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component3_pos compactSamplesD6Chunk157_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk157_checked : compactSamplesD6Chunk157.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk157_component0 compactSamplesD6Chunk157_component1 compactSamplesD6Chunk157_component2 compactSamplesD6Chunk157_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk158 : List (CompactSampleData 6) := [
  ⟨⟨![13241, 13866, 14516, 16104, 19505, 19968], 27⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![13386, 14570, 15338, 17042, 18369, 22095], 28⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component0_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component0_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component0 : compactSamplesD6Chunk158.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component0_pos compactSamplesD6Chunk158_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component1_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component1_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component1 : compactSamplesD6Chunk158.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component1_pos compactSamplesD6Chunk158_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component2_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component2_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component2 : compactSamplesD6Chunk158.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component2_pos compactSamplesD6Chunk158_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component3_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component3_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_component3 : compactSamplesD6Chunk158.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component3_pos compactSamplesD6Chunk158_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk158_checked : compactSamplesD6Chunk158.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk158_component0 compactSamplesD6Chunk158_component1 compactSamplesD6Chunk158_component2 compactSamplesD6Chunk158_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk159 : List (CompactSampleData 6) := [
  ⟨⟨![14512, 15712, 16168, 17948, 19246, 24414], 30⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![9316, 10186, 10456, 10994, 13641, 13807], 19⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7150000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component0_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component0_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component0 : compactSamplesD6Chunk159.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component0_pos compactSamplesD6Chunk159_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component1_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component1_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component1 : compactSamplesD6Chunk159.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component1_pos compactSamplesD6Chunk159_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component2_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component2_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component2 : compactSamplesD6Chunk159.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component2_pos compactSamplesD6Chunk159_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component3_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component3_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_component3 : compactSamplesD6Chunk159.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component3_pos compactSamplesD6Chunk159_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk159_checked : compactSamplesD6Chunk159.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk159_component0 compactSamplesD6Chunk159_component1 compactSamplesD6Chunk159_component2 compactSamplesD6Chunk159_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk160 : List (CompactSampleData 6) := [
  ⟨⟨![17660, 19337, 19762, 21442, 24567, 26832], 36⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7150000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![12191, 12645, 13054, 14027, 17121, 17362], 24⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7150000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component0_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component0_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component0 : compactSamplesD6Chunk160.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component0_pos compactSamplesD6Chunk160_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component1_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component1_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component1 : compactSamplesD6Chunk160.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component1_pos compactSamplesD6Chunk160_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component2_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component2_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component2 : compactSamplesD6Chunk160.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component2_pos compactSamplesD6Chunk160_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component3_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component3_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_component3 : compactSamplesD6Chunk160.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component3_pos compactSamplesD6Chunk160_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk160_checked : compactSamplesD6Chunk160.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk160_component0 compactSamplesD6Chunk160_component1 compactSamplesD6Chunk160_component2 compactSamplesD6Chunk160_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk161 : List (CompactSampleData 6) := [
  ⟨⟨![12779, 13933, 14372, 15561, 17078, 19877], 26⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7150000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![14972, 16073, 16422, 17682, 19022, 23829], 30⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7150000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component0_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component0_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component0 : compactSamplesD6Chunk161.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component0_pos compactSamplesD6Chunk161_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component1_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component1_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component1 : compactSamplesD6Chunk161.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component1_pos compactSamplesD6Chunk161_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component2_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component2_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component2 : compactSamplesD6Chunk161.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component2_pos compactSamplesD6Chunk161_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component3_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component3_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_component3 : compactSamplesD6Chunk161.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component3_pos compactSamplesD6Chunk161_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk161_checked : compactSamplesD6Chunk161.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk161_component0 compactSamplesD6Chunk161_component1 compactSamplesD6Chunk161_component2 compactSamplesD6Chunk161_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk162 : List (CompactSampleData 6) := [
  ⟨⟨![6792, 7756, 7868, 8220, 9729, 10035], 14⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9624, 11040, 11208, 12064, 13256, 14808], 20⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component0_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component0_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component0 : compactSamplesD6Chunk162.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component0_pos compactSamplesD6Chunk162_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component1_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component1_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component1 : compactSamplesD6Chunk162.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component1_pos compactSamplesD6Chunk162_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component2_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component2_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component2 : compactSamplesD6Chunk162.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component2_pos compactSamplesD6Chunk162_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component3_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component3_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_component3 : compactSamplesD6Chunk162.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component3_pos compactSamplesD6Chunk162_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk162_checked : compactSamplesD6Chunk162.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk162_component0 compactSamplesD6Chunk162_component1 compactSamplesD6Chunk162_component2 compactSamplesD6Chunk162_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk163 : List (CompactSampleData 6) := [
  ⟨⟨![7791, 8776, 9000, 9435, 10477, 12121], 16⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![8858, 9936, 10104, 10446, 11432, 14024], 18⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component0_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component0_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component0 : compactSamplesD6Chunk163.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component0_pos compactSamplesD6Chunk163_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component1_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component1_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component1 : compactSamplesD6Chunk163.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component1_pos compactSamplesD6Chunk163_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component2_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component2_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component2 : compactSamplesD6Chunk163.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component2_pos compactSamplesD6Chunk163_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component3_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component3_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_component3 : compactSamplesD6Chunk163.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component3_pos compactSamplesD6Chunk163_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk163_checked : compactSamplesD6Chunk163.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk163_component0 compactSamplesD6Chunk163_component1 compactSamplesD6Chunk163_component2 compactSamplesD6Chunk163_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk164 : List (CompactSampleData 6) := [
  ⟨⟨![13061, 14065, 14628, 17124, 17785, 20537], 27⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![18632, 19442, 20510, 24590, 26143, 27483], 38⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component0_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component0_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component0 : compactSamplesD6Chunk164.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component0_pos compactSamplesD6Chunk164_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component1_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component1_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component1 : compactSamplesD6Chunk164.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component1_pos compactSamplesD6Chunk164_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component2_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component2_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component2 : compactSamplesD6Chunk164.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component2_pos compactSamplesD6Chunk164_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component3_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component3_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_component3 : compactSamplesD6Chunk164.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component3_pos compactSamplesD6Chunk164_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk164_checked : compactSamplesD6Chunk164.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk164_component0 compactSamplesD6Chunk164_component1 compactSamplesD6Chunk164_component2 compactSamplesD6Chunk164_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk165 : List (CompactSampleData 6) := [
  ⟨⟨![13181, 13727, 14624, 16962, 17539, 21167], 27⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![11885, 12313, 12694, 14825, 15253, 19430], 24⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component0_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component0_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component0 : compactSamplesD6Chunk165.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component0_pos compactSamplesD6Chunk165_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component1_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component1_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component1 : compactSamplesD6Chunk165.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component1_pos compactSamplesD6Chunk165_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component2_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component2_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component2 : compactSamplesD6Chunk165.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component2_pos compactSamplesD6Chunk165_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component3_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component3_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_component3 : compactSamplesD6Chunk165.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component3_pos compactSamplesD6Chunk165_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk165_checked : compactSamplesD6Chunk165.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk165_component0 compactSamplesD6Chunk165_component1 compactSamplesD6Chunk165_component2 compactSamplesD6Chunk165_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk166 : List (CompactSampleData 6) := [
  ⟨⟨![15024, 16081, 16478, 18568, 19739, 22110], 30⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7170000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![21432, 22256, 23056, 26513, 28490, 29453], 42⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7170000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component0_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component0_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component0 : compactSamplesD6Chunk166.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component0_pos compactSamplesD6Chunk166_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component1_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component1_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component1 : compactSamplesD6Chunk166.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component1_pos compactSamplesD6Chunk166_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component2_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component2_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component2 : compactSamplesD6Chunk166.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component2_pos compactSamplesD6Chunk166_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component3_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component3_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_component3 : compactSamplesD6Chunk166.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component3_pos compactSamplesD6Chunk166_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk166_checked : compactSamplesD6Chunk166.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk166_component0 compactSamplesD6Chunk166_component1 compactSamplesD6Chunk166_component2 compactSamplesD6Chunk166_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk167 : List (CompactSampleData 6) := [
  ⟨⟨![14754, 15390, 15968, 17743, 18802, 21743], 29⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7170000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![15467, 15990, 16348, 17990, 18826, 23379], 30⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7170000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component0_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component0_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component0 : compactSamplesD6Chunk167.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component0_pos compactSamplesD6Chunk167_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component1_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component1_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component1 : compactSamplesD6Chunk167.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component1_pos compactSamplesD6Chunk167_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component2_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component2_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component2 : compactSamplesD6Chunk167.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component2_pos compactSamplesD6Chunk167_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component3_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component3_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_component3 : compactSamplesD6Chunk167.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component3_pos compactSamplesD6Chunk167_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk167_checked : compactSamplesD6Chunk167.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk167_component0 compactSamplesD6Chunk167_component1 compactSamplesD6Chunk167_component2 compactSamplesD6Chunk167_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk168 : List (CompactSampleData 6) := [
  ⟨⟨![6652, 7246, 7302, 7784, 8880, 8936], 13⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![12666, 13842, 14010, 15341, 16511, 17630], 25⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component0_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component0_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component0 : compactSamplesD6Chunk168.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component0_pos compactSamplesD6Chunk168_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component1_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component1_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component1 : compactSamplesD6Chunk168.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component1_pos compactSamplesD6Chunk168_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component2_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component2_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component2 : compactSamplesD6Chunk168.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component2_pos compactSamplesD6Chunk168_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component3_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component3_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_component3 : compactSamplesD6Chunk168.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component3_pos compactSamplesD6Chunk168_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk168_checked : compactSamplesD6Chunk168.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk168_component0 compactSamplesD6Chunk168_component1 compactSamplesD6Chunk168_component2 compactSamplesD6Chunk168_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk169 : List (CompactSampleData 6) := [
  ⟨⟨![14872, 15966, 16246, 18326, 19373, 19617], 29⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![6797, 7134, 7302, 7808, 8374, 9385], 13⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component0_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component0_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component0 : compactSamplesD6Chunk169.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component0_pos compactSamplesD6Chunk169_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component1_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component1_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component1 : compactSamplesD6Chunk169.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component1_pos compactSamplesD6Chunk169_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component2_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component2_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component2 : compactSamplesD6Chunk169.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component2_pos compactSamplesD6Chunk169_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component3_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component3_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_component3 : compactSamplesD6Chunk169.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component3_pos compactSamplesD6Chunk169_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk169_checked : compactSamplesD6Chunk169.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk169_component0 compactSamplesD6Chunk169_component1 compactSamplesD6Chunk169_component2 compactSamplesD6Chunk169_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk170 : List (CompactSampleData 6) := [
  ⟨⟨![7414, 7728, 7840, 8244, 8680, 10494], 14⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![4346, 4458, 4500, 4556, 5456, 5484], 8⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7190000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component0_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component0_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component0 : compactSamplesD6Chunk170.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component0_pos compactSamplesD6Chunk170_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component1_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component1_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component1 : compactSamplesD6Chunk170.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component1_pos compactSamplesD6Chunk170_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component2_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component2_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component2 : compactSamplesD6Chunk170.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component2_pos compactSamplesD6Chunk170_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component3_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component3_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_component3 : compactSamplesD6Chunk170.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component3_pos compactSamplesD6Chunk170_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk170_checked : compactSamplesD6Chunk170.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk170_component0 compactSamplesD6Chunk170_component1 compactSamplesD6Chunk170_component2 compactSamplesD6Chunk170_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk171 : List (CompactSampleData 6) := [
  ⟨⟨![7078, 7218, 7302, 7683, 8583, 8936], 13⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7190000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![11990, 12158, 12368, 13532, 14453, 14699], 22⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7190000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component0_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component0_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component0 : compactSamplesD6Chunk171.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component0_pos compactSamplesD6Chunk171_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component1_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component1_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component1 : compactSamplesD6Chunk171.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component1_pos compactSamplesD6Chunk171_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component2_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component2_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component2 : compactSamplesD6Chunk171.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component2_pos compactSamplesD6Chunk171_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component3_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component3_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_component3 : compactSamplesD6Chunk171.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component3_pos compactSamplesD6Chunk171_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk171_checked : compactSamplesD6Chunk171.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk171_component0 compactSamplesD6Chunk171_component1 compactSamplesD6Chunk171_component2 compactSamplesD6Chunk171_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk172 : List (CompactSampleData 6) := [
  ⟨⟨![6540, 6596, 6764, 7126, 7794, 8380], 12⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7190000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![6540, 6624, 6750, 7003, 7425, 8858], 12⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7190000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component0_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component0_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component0 : compactSamplesD6Chunk172.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component0_pos compactSamplesD6Chunk172_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component1_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component1_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component1 : compactSamplesD6Chunk172.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component1_pos compactSamplesD6Chunk172_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component2_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component2_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component2 : compactSamplesD6Chunk172.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component2_pos compactSamplesD6Chunk172_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component3_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component3_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_component3 : compactSamplesD6Chunk172.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component3_pos compactSamplesD6Chunk172_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk172_checked : compactSamplesD6Chunk172.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk172_component0 compactSamplesD6Chunk172_component1 compactSamplesD6Chunk172_component2 compactSamplesD6Chunk172_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk173 : List (CompactSampleData 6) := [
  ⟨⟨![4374, 4486, 4500, 4556, 5428, 5456], 8⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![7134, 7274, 7302, 7669, 8541, 8880], 13⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component0_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component0_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component0 : compactSamplesD6Chunk173.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component0_pos compactSamplesD6Chunk173_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component1_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component1_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component1 : compactSamplesD6Chunk173.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component1_pos compactSamplesD6Chunk173_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component2_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component2_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component2 : compactSamplesD6Chunk173.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component2_pos compactSamplesD6Chunk173_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component3_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component3_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_component3 : compactSamplesD6Chunk173.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component3_pos compactSamplesD6Chunk173_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk173_checked : compactSamplesD6Chunk173.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk173_component0 compactSamplesD6Chunk173_component1 compactSamplesD6Chunk173_component2 compactSamplesD6Chunk173_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk174 : List (CompactSampleData 6) := [
  ⟨⟨![10998, 11166, 11236, 12194, 13087, 13319], 20⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![5520, 5576, 5632, 5929, 6467, 6876], 10⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component0_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component0_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component0 : compactSamplesD6Chunk174.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component0_pos compactSamplesD6Chunk174_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component1_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component1_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component1 : compactSamplesD6Chunk174.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component1_pos compactSamplesD6Chunk174_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component2_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component2_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component2 : compactSamplesD6Chunk174.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component2_pos compactSamplesD6Chunk174_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component3_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component3_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_component3 : compactSamplesD6Chunk174.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component3_pos compactSamplesD6Chunk174_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk174_checked : compactSamplesD6Chunk174.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk174_component0 compactSamplesD6Chunk174_component1 compactSamplesD6Chunk174_component2 compactSamplesD6Chunk174_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk175 : List (CompactSampleData 6) := [
  ⟨⟨![6624, 6708, 6750, 7003, 7425, 8690], 12⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2821, 2969, 3043, 3470, 3507, 5790], 6⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component0_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component0_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component0 : compactSamplesD6Chunk175.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component0_pos compactSamplesD6Chunk175_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component1_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component1_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component1 : compactSamplesD6Chunk175.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component1_pos compactSamplesD6Chunk175_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component2_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component2_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component2 : compactSamplesD6Chunk175.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component2_pos compactSamplesD6Chunk175_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component3_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component3_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_component3 : compactSamplesD6Chunk175.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component3_pos compactSamplesD6Chunk175_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk175_checked : compactSamplesD6Chunk175.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk175_component0 compactSamplesD6Chunk175_component1 compactSamplesD6Chunk175_component2 compactSamplesD6Chunk175_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk176 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4602, 4713, 7794], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7078134956⟩⟩⟩,
  ⟨⟨![4825, 4862, 4936, 5734, 5808, 9835], 10⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7203698414, 7083095272⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component0_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component0_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component0 : compactSamplesD6Chunk176.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component0_pos compactSamplesD6Chunk176_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component1_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component1_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component1 : compactSamplesD6Chunk176.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component1_pos compactSamplesD6Chunk176_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component2_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component2_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component2 : compactSamplesD6Chunk176.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component2_pos compactSamplesD6Chunk176_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component3_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component3_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_component3 : compactSamplesD6Chunk176.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component3_pos compactSamplesD6Chunk176_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk176_checked : compactSamplesD6Chunk176.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk176_component0 compactSamplesD6Chunk176_component1 compactSamplesD6Chunk176_component2 compactSamplesD6Chunk176_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk177 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3934, 4082, 4602, 4713, 7646], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![5790, 5827, 6012, 6866, 7125, 11580], 12⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component0_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component0_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component0 : compactSamplesD6Chunk177.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component0_pos compactSamplesD6Chunk177_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component1_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component1_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component1 : compactSamplesD6Chunk177.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component1_pos compactSamplesD6Chunk177_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component2_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component2_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component2 : compactSamplesD6Chunk177.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component2_pos compactSamplesD6Chunk177_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component3_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component3_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_component3 : compactSamplesD6Chunk177.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component3_pos compactSamplesD6Chunk177_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk177_checked : compactSamplesD6Chunk177.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk177_component0 compactSamplesD6Chunk177_component1 compactSamplesD6Chunk177_component2 compactSamplesD6Chunk177_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk178 : List (CompactSampleData 6) := [
  ⟨⟨![3860, 3934, 4119, 4602, 4676, 7609], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![3860, 3971, 4045, 4602, 4750, 7572], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component0_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component0_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component0 : compactSamplesD6Chunk178.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component0_pos compactSamplesD6Chunk178_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component1_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component1_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component1 : compactSamplesD6Chunk178.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component1_pos compactSamplesD6Chunk178_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component2_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component2_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component2 : compactSamplesD6Chunk178.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component2_pos compactSamplesD6Chunk178_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component3_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component3_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_component3 : compactSamplesD6Chunk178.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component3_pos compactSamplesD6Chunk178_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk178_checked : compactSamplesD6Chunk178.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk178_component0 compactSamplesD6Chunk178_component1 compactSamplesD6Chunk178_component2 compactSamplesD6Chunk178_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk179 : List (CompactSampleData 6) := [
  ⟨⟨![7293, 7330, 7441, 8564, 9008, 14364], 15⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3897, 3971, 4082, 4602, 4713, 7535], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7100000000⟩, ⟨7203698414, 7058293692⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component0_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component0_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component0 : compactSamplesD6Chunk179.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component0_pos compactSamplesD6Chunk179_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component1_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component1_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component1 : compactSamplesD6Chunk179.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component1_pos compactSamplesD6Chunk179_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component2_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component2_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component2 : compactSamplesD6Chunk179.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component2_pos compactSamplesD6Chunk179_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component3_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component3_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_component3 : compactSamplesD6Chunk179.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component3_pos compactSamplesD6Chunk179_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk179_checked : compactSamplesD6Chunk179.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk179_component0 compactSamplesD6Chunk179_component1 compactSamplesD6Chunk179_component2 compactSamplesD6Chunk179_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk180 : List (CompactSampleData 6) := [
  ⟨⟨![3971, 4045, 4082, 4602, 4639, 7461], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7080000000⟩, ⟨7203698414, 7053333376⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 4787, 7831], 8⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7078134956⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component0_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component0_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component0 : compactSamplesD6Chunk180.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component0_pos compactSamplesD6Chunk180_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component1_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component1_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component1 : compactSamplesD6Chunk180.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component1_pos compactSamplesD6Chunk180_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component2_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component2_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component2 : compactSamplesD6Chunk180.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component2_pos compactSamplesD6Chunk180_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component3_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component3_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_component3 : compactSamplesD6Chunk180.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component3_pos compactSamplesD6Chunk180_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk180_checked : compactSamplesD6Chunk180.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk180_component0 compactSamplesD6Chunk180_component1 compactSamplesD6Chunk180_component2 compactSamplesD6Chunk180_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk181 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4825, 4899, 5734, 5882, 9872], 10⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204071430, 7083095272⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 5168, 5427, 8759], 9⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7204071430, 7073174640⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component0_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component0_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component0 : compactSamplesD6Chunk181.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component0_pos compactSamplesD6Chunk181_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component1_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component1_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component1 : compactSamplesD6Chunk181.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component1_pos compactSamplesD6Chunk181_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component2_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component2_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component2 : compactSamplesD6Chunk181.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component2_pos compactSamplesD6Chunk181_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component3_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component3_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_component3 : compactSamplesD6Chunk181.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component3_pos compactSamplesD6Chunk181_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk181_checked : compactSamplesD6Chunk181.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk181_component0 compactSamplesD6Chunk181_component1 compactSamplesD6Chunk181_component2 compactSamplesD6Chunk181_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk182 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5326, 5363, 6300, 6707, 10615], 11⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7204071430, 7068214324⟩⟩⟩,
  ⟨⟨![3786, 3823, 3897, 4602, 4676, 8016], 8⟩, ⟨⟨7260000000, 7320000000⟩, ⟨7555555556, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204444446, 7083095272⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component0_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component0_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component0 : compactSamplesD6Chunk182.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component0_pos compactSamplesD6Chunk182_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component1_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component1_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component1 : compactSamplesD6Chunk182.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component1_pos compactSamplesD6Chunk182_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component2_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component2_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component2 : compactSamplesD6Chunk182.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component2_pos compactSamplesD6Chunk182_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component3_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component3_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_component3 : compactSamplesD6Chunk182.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component3_pos compactSamplesD6Chunk182_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk182_checked : compactSamplesD6Chunk182.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk182_component0 compactSamplesD6Chunk182_component1 compactSamplesD6Chunk182_component2 compactSamplesD6Chunk182_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk183 : List (CompactSampleData 6) := [
  ⟨⟨![3786, 3897, 4119, 4602, 4787, 7609], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![4287, 4324, 4583, 5168, 5427, 8611], 9⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component0_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component0_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component0 : compactSamplesD6Chunk183.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component0_pos compactSamplesD6Chunk183_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component1_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component1_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component1 : compactSamplesD6Chunk183.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component1_pos compactSamplesD6Chunk183_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component2_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component2_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component2 : compactSamplesD6Chunk183.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component2_pos compactSamplesD6Chunk183_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component3_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component3_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_component3 : compactSamplesD6Chunk183.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component3_pos compactSamplesD6Chunk183_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk183_checked : compactSamplesD6Chunk183.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk183_component0 compactSamplesD6Chunk183_component1 compactSamplesD6Chunk183_component2 compactSamplesD6Chunk183_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk184 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 4156, 4602, 4750, 7572], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![3823, 3934, 4082, 4602, 4824, 7535], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component0_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component0_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component0 : compactSamplesD6Chunk184.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component0_pos compactSamplesD6Chunk184_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component1_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component1_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component1 : compactSamplesD6Chunk184.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component1_pos compactSamplesD6Chunk184_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component2_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component2_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component2 : compactSamplesD6Chunk184.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component2_pos compactSamplesD6Chunk184_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component3_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component3_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_component3 : compactSamplesD6Chunk184.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component3_pos compactSamplesD6Chunk184_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk184_checked : compactSamplesD6Chunk184.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk184_component0 compactSamplesD6Chunk184_component1 compactSamplesD6Chunk184_component2 compactSamplesD6Chunk184_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk185 : List (CompactSampleData 6) := [
  ⟨⟨![5790, 5827, 6012, 6866, 7310, 11395], 12⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3860, 3934, 4119, 4602, 4787, 7498], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7058293692⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component0_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component0_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component0 : compactSamplesD6Chunk185.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component0_pos compactSamplesD6Chunk185_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component1_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component1_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component1 : compactSamplesD6Chunk185.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component1_pos compactSamplesD6Chunk185_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component2_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component2_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component2 : compactSamplesD6Chunk185.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component2_pos compactSamplesD6Chunk185_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component3_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component3_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_component3 : compactSamplesD6Chunk185.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component3_pos compactSamplesD6Chunk185_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk185_checked : compactSamplesD6Chunk185.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk185_component0 compactSamplesD6Chunk185_component1 compactSamplesD6Chunk185_component2 compactSamplesD6Chunk185_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk186 : List (CompactSampleData 6) := [
  ⟨⟨![3285, 3322, 3507, 4036, 4295, 6755], 7⟩, ⟨⟨7220000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7073174640⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 5168, 5575, 8611], 9⟩, ⟨⟨7220000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component0_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component0_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component0 : compactSamplesD6Chunk186.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component0_pos compactSamplesD6Chunk186_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component1_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component1_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component1 : compactSamplesD6Chunk186.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component1_pos compactSamplesD6Chunk186_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component2_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component2_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component2 : compactSamplesD6Chunk186.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component2_pos compactSamplesD6Chunk186_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component3_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component3_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_component3 : compactSamplesD6Chunk186.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component3_pos compactSamplesD6Chunk186_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk186_checked : compactSamplesD6Chunk186.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk186_component0 compactSamplesD6Chunk186_component1 compactSamplesD6Chunk186_component2 compactSamplesD6Chunk186_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk187 : List (CompactSampleData 6) := [
  ⟨⟨![4700, 4820, 5446, 5757, 5877, 9400], 10⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![2821, 2969, 3043, 3470, 3692, 5605], 6⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component0_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component0_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component0 : compactSamplesD6Chunk187.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component0_pos compactSamplesD6Chunk187_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component1_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component1_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component1 : compactSamplesD6Chunk187.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component1_pos compactSamplesD6Chunk187_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component2_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component2_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component2 : compactSamplesD6Chunk187.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component2_pos compactSamplesD6Chunk187_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component3_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component3_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_component3 : compactSamplesD6Chunk187.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component3_pos compactSamplesD6Chunk187_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk187_checked : compactSamplesD6Chunk187.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk187_component0 compactSamplesD6Chunk187_component1 compactSamplesD6Chunk187_component2 compactSamplesD6Chunk187_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk188 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4602, 4972, 7535], 8⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 5009, 7609], 8⟩, ⟨⟨7200000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component0_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component0_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component0 : compactSamplesD6Chunk188.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component0_pos compactSamplesD6Chunk188_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component1_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component1_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component1 : compactSamplesD6Chunk188.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component1_pos compactSamplesD6Chunk188_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component2_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component2_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component2 : compactSamplesD6Chunk188.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component2_pos compactSamplesD6Chunk188_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component3_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component3_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_component3 : compactSamplesD6Chunk188.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component3_pos compactSamplesD6Chunk188_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk188_checked : compactSamplesD6Chunk188.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk188_component0 compactSamplesD6Chunk188_component1 compactSamplesD6Chunk188_component2 compactSamplesD6Chunk188_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk189 : List (CompactSampleData 6) := [
  ⟨⟨![4825, 4862, 4936, 5734, 6289, 9354], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![5252, 5289, 5363, 6300, 7040, 10356], 11⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component0_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component0_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component0 : compactSamplesD6Chunk189.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component0_pos compactSamplesD6Chunk189_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component1_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component1_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component1 : compactSamplesD6Chunk189.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component1_pos compactSamplesD6Chunk189_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component2_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component2_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component2 : compactSamplesD6Chunk189.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component2_pos compactSamplesD6Chunk189_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component3_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component3_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_component3 : compactSamplesD6Chunk189.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component3_pos compactSamplesD6Chunk189_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk189_checked : compactSamplesD6Chunk189.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk189_component0 compactSamplesD6Chunk189_component1 compactSamplesD6Chunk189_component2 compactSamplesD6Chunk189_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk190 : List (CompactSampleData 6) := [
  ⟨⟨![5147, 5210, 6416, 6722, 6828, 9277], 11⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5133333312⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4734880962⟩⟩⟩,
  ⟨⟨![8919, 9102, 10916, 11171, 11397, 16895], 19⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5133333312⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4745547628⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component0_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component0_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component0 : compactSamplesD6Chunk190.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component0_pos compactSamplesD6Chunk190_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component1_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component1_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component1 : compactSamplesD6Chunk190.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component1_pos compactSamplesD6Chunk190_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component2_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component2_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component2 : compactSamplesD6Chunk190.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component2_pos compactSamplesD6Chunk190_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component3_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component3_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_component3 : compactSamplesD6Chunk190.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component3_pos compactSamplesD6Chunk190_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk190_checked : compactSamplesD6Chunk190.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk190_component0 compactSamplesD6Chunk190_component1 compactSamplesD6Chunk190_component2 compactSamplesD6Chunk190_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk191 : List (CompactSampleData 6) := [
  ⟨⟨![6145, 6208, 7540, 7925, 8101, 10881], 13⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![7147, 7284, 8598, 8909, 9196, 12866], 15⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component0_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component0_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component0 : compactSamplesD6Chunk191.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component0_pos compactSamplesD6Chunk191_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component1_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component1_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component1 : compactSamplesD6Chunk191.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component1_pos compactSamplesD6Chunk191_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component2_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component2_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component2 : compactSamplesD6Chunk191.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component2_pos compactSamplesD6Chunk191_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component3_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component3_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_component3 : compactSamplesD6Chunk191.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component3_pos compactSamplesD6Chunk191_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk191_checked : compactSamplesD6Chunk191.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk191_component0 compactSamplesD6Chunk191_component1 compactSamplesD6Chunk191_component2 compactSamplesD6Chunk191_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk192 : List (CompactSampleData 6) := [
  ⟨⟨![6198, 6261, 7540, 7978, 8048, 10775], 13⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![7237, 7374, 8598, 8999, 9106, 12686], 15⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4735626996⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component0_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component0_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component0 : compactSamplesD6Chunk192.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component0_pos compactSamplesD6Chunk192_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component1_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component1_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component1 : compactSamplesD6Chunk192.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component1_pos compactSamplesD6Chunk192_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component2_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component2_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component2 : compactSamplesD6Chunk192.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component2_pos compactSamplesD6Chunk192_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component3_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component3_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_component3 : compactSamplesD6Chunk192.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component3_pos compactSamplesD6Chunk192_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk192_checked : compactSamplesD6Chunk192.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk192_component0 compactSamplesD6Chunk192_component1 compactSamplesD6Chunk192_component2 compactSamplesD6Chunk192_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk193 : List (CompactSampleData 6) := [
  ⟨⟨![2898, 2938, 3612, 3642, 3666, 4844], 6⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4740000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4939, 5053, 5802, 5869, 5930, 8407], 10⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4740000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component0_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component0_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component0 : compactSamplesD6Chunk193.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component0_pos compactSamplesD6Chunk193_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component1_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component1_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component1 : compactSamplesD6Chunk193.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component1_pos compactSamplesD6Chunk193_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component2_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component2_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component2 : compactSamplesD6Chunk193.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component2_pos compactSamplesD6Chunk193_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component3_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component3_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_component3 : compactSamplesD6Chunk193.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component3_pos compactSamplesD6Chunk193_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk193_checked : compactSamplesD6Chunk193.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk193_component0 compactSamplesD6Chunk193_component1 compactSamplesD6Chunk193_component2 compactSamplesD6Chunk193_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk194 : List (CompactSampleData 6) := [
  ⟨⟨![5638, 5807, 6954, 7265, 7547, 9989], 12⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![6603, 6920, 8012, 8249, 8716, 11900], 14⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component0_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component0_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component0 : compactSamplesD6Chunk194.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component0_pos compactSamplesD6Chunk194_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component1_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component1_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component1 : compactSamplesD6Chunk194.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component1_pos compactSamplesD6Chunk194_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component2_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component2_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component2 : compactSamplesD6Chunk194.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component2_pos compactSamplesD6Chunk194_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component3_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component3_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_component3 : compactSamplesD6Chunk194.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component3_pos compactSamplesD6Chunk194_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk194_checked : compactSamplesD6Chunk194.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk194_component0 compactSamplesD6Chunk194_component1 compactSamplesD6Chunk194_component2 compactSamplesD6Chunk194_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk195 : List (CompactSampleData 6) := [
  ⟨⟨![5691, 5860, 6954, 7318, 7494, 9883], 12⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![6693, 7010, 8012, 8339, 8626, 11720], 14⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4735626996⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component0_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component0_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component0 : compactSamplesD6Chunk195.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component0_pos compactSamplesD6Chunk195_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component1_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component1_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component1 : compactSamplesD6Chunk195.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component1_pos compactSamplesD6Chunk195_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component2_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component2_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component2 : compactSamplesD6Chunk195.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component2_pos compactSamplesD6Chunk195_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component3_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component3_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_component3 : compactSamplesD6Chunk195.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component3_pos compactSamplesD6Chunk195_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk195_checked : compactSamplesD6Chunk195.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk195_component0 compactSamplesD6Chunk195_component1 compactSamplesD6Chunk195_component2 compactSamplesD6Chunk195_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk196 : List (CompactSampleData 6) := [
  ⟨⟨![2878, 2978, 3592, 3622, 3706, 4824], 6⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4750000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4882, 5130, 5782, 5849, 6044, 8313], 10⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4750000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component0_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component0_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component0 : compactSamplesD6Chunk196.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component0_pos compactSamplesD6Chunk196_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component1_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component1_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component1 : compactSamplesD6Chunk196.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component1_pos compactSamplesD6Chunk196_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component2_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component2_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component2 : compactSamplesD6Chunk196.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component2_pos compactSamplesD6Chunk196_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component3_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component3_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_component3 : compactSamplesD6Chunk196.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component3_pos compactSamplesD6Chunk196_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk196_checked : compactSamplesD6Chunk196.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk196_component0 compactSamplesD6Chunk196_component1 compactSamplesD6Chunk196_component2 compactSamplesD6Chunk196_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk197 : List (CompactSampleData 6) := [
  ⟨⟨![2790, 3186, 3414, 3807, 3825, 4578], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![7506, 8173, 9210, 9893, 10063, 12755], 16⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component0_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component0_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component0 : compactSamplesD6Chunk197.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component0_pos compactSamplesD6Chunk197_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component1_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component1_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component1 : compactSamplesD6Chunk197.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component1_pos compactSamplesD6Chunk197_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component2_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component2_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component2 : compactSamplesD6Chunk197.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component2_pos compactSamplesD6Chunk197_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component3_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component3_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_component3 : compactSamplesD6Chunk197.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component3_pos compactSamplesD6Chunk197_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk197_checked : compactSamplesD6Chunk197.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk197_component0 compactSamplesD6Chunk197_component1 compactSamplesD6Chunk197_component2 compactSamplesD6Chunk197_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk198 : List (CompactSampleData 6) := [
  ⟨⟨![5681, 6174, 6854, 7181, 7407, 9903], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![2799, 3204, 3414, 3798, 3816, 4569], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component0_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component0_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component0 : compactSamplesD6Chunk198.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component0_pos compactSamplesD6Chunk198_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component1_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component1_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component1 : compactSamplesD6Chunk198.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component1_pos compactSamplesD6Chunk198_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component2_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component2_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component2 : compactSamplesD6Chunk198.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component2_pos compactSamplesD6Chunk198_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component3_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component3_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_component3 : compactSamplesD6Chunk198.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component3_pos compactSamplesD6Chunk198_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk198_checked : compactSamplesD6Chunk198.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk198_component0 compactSamplesD6Chunk198_component1 compactSamplesD6Chunk198_component2 compactSamplesD6Chunk198_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk199 : List (CompactSampleData 6) := [
  ⟨⟨![6627, 7285, 8112, 8633, 8757, 10986], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5795, 6270, 6888, 7136, 7316, 9795], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component0_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component0_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component0 : compactSamplesD6Chunk199.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component0_pos compactSamplesD6Chunk199_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component1_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component1_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component1 : compactSamplesD6Chunk199.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component1_pos compactSamplesD6Chunk199_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component2_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component2_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component2 : compactSamplesD6Chunk199.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component2_pos compactSamplesD6Chunk199_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component3_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component3_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_component3 : compactSamplesD6Chunk199.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component3_pos compactSamplesD6Chunk199_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk199_checked : compactSamplesD6Chunk199.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk199_component0 compactSamplesD6Chunk199_component1 compactSamplesD6Chunk199_component2 compactSamplesD6Chunk199_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk200 : List (CompactSampleData 6) := [
  ⟨⟨![2807, 3350, 3725, 3771, 3794, 4153], 6⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![2807, 3350, 3679, 3725, 3794, 4245], 6⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component0_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component0_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component0 : compactSamplesD6Chunk200.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component0_pos compactSamplesD6Chunk200_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component1_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component1_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component1 : compactSamplesD6Chunk200.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component1_pos compactSamplesD6Chunk200_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component2_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component2_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component2 : compactSamplesD6Chunk200.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component2_pos compactSamplesD6Chunk200_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component3_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component3_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_component3 : compactSamplesD6Chunk200.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component3_pos compactSamplesD6Chunk200_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk200_checked : compactSamplesD6Chunk200.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk200_component0 compactSamplesD6Chunk200_component1 compactSamplesD6Chunk200_component2 compactSamplesD6Chunk200_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk201 : List (CompactSampleData 6) := [
  ⟨⟨![6551, 7720, 8174, 8740, 8850, 10365], 14⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![9902, 11358, 12346, 12848, 13124, 16022], 21⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component0_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component0_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component0 : compactSamplesD6Chunk201.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component0_pos compactSamplesD6Chunk201_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component1_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component1_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component1 : compactSamplesD6Chunk201.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component1_pos compactSamplesD6Chunk201_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component2_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component2_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component2 : compactSamplesD6Chunk201.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component2_pos compactSamplesD6Chunk201_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component3_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component3_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_component3 : compactSamplesD6Chunk201.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component3_pos compactSamplesD6Chunk201_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk201_checked : compactSamplesD6Chunk201.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk201_component0 compactSamplesD6Chunk201_component1 compactSamplesD6Chunk201_component2 compactSamplesD6Chunk201_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk202 : List (CompactSampleData 6) := [
  ⟨⟨![8626, 9854, 10352, 10612, 10972, 14384], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![2821, 3006, 3470, 3507, 4361, 4435], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component0_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component0_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component0 : compactSamplesD6Chunk202.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component0_pos compactSamplesD6Chunk202_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component1_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component1_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component1 : compactSamplesD6Chunk202.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component1_pos compactSamplesD6Chunk202_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component2_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component2_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component2 : compactSamplesD6Chunk202.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component2_pos compactSamplesD6Chunk202_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component3_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component3_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_component3 : compactSamplesD6Chunk202.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component3_pos compactSamplesD6Chunk202_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk202_checked : compactSamplesD6Chunk202.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk202_component0 compactSamplesD6Chunk202_component1 compactSamplesD6Chunk202_component2 compactSamplesD6Chunk202_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk203 : List (CompactSampleData 6) := [
  ⟨⟨![2821, 2932, 3470, 3581, 4324, 4472], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![2821, 2858, 3470, 3655, 4361, 4435], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component0_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component0_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component0 : compactSamplesD6Chunk203.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component0_pos compactSamplesD6Chunk203_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component1_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component1_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component1 : compactSamplesD6Chunk203.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component1_pos compactSamplesD6Chunk203_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component2_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component2_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component2 : compactSamplesD6Chunk203.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component2_pos compactSamplesD6Chunk203_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component3_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component3_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_component3 : compactSamplesD6Chunk203.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component3_pos compactSamplesD6Chunk203_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk203_checked : compactSamplesD6Chunk203.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk203_component0 compactSamplesD6Chunk203_component1 compactSamplesD6Chunk203_component2 compactSamplesD6Chunk203_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk204 : List (CompactSampleData 6) := [
  ⟨⟨![8496, 8750, 10390, 10724, 11925, 14515], 18⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![6640, 6894, 7978, 8164, 8937, 11787], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component0_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component0_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component0 : compactSamplesD6Chunk204.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component0_pos compactSamplesD6Chunk204_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component1_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component1_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component1 : compactSamplesD6Chunk204.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component1_pos compactSamplesD6Chunk204_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component2_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component2_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component2 : compactSamplesD6Chunk204.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component2_pos compactSamplesD6Chunk204_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component3_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component3_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_component3 : compactSamplesD6Chunk204.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component3_pos compactSamplesD6Chunk204_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk204_checked : compactSamplesD6Chunk204.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk204_component0 compactSamplesD6Chunk204_component1 compactSamplesD6Chunk204_component2 compactSamplesD6Chunk204_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk205 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 4082, 4602, 4713, 5753, 5827], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![4324, 4509, 5168, 5390, 6412, 6597], 9⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component0_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component0_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component0 : compactSamplesD6Chunk205.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component0_pos compactSamplesD6Chunk205_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component1_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component1_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component1 : compactSamplesD6Chunk205.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component1_pos compactSamplesD6Chunk205_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component2_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component2_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component2 : compactSamplesD6Chunk205.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component2_pos compactSamplesD6Chunk205_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component3_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component3_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_component3 : compactSamplesD6Chunk205.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component3_pos compactSamplesD6Chunk205_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk205_checked : compactSamplesD6Chunk205.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk205_component0 compactSamplesD6Chunk205_component1 compactSamplesD6Chunk205_component2 compactSamplesD6Chunk205_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk206 : List (CompactSampleData 6) := [
  ⟨⟨![5326, 5437, 6300, 6670, 7878, 7989], 11⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8623, 8877, 10390, 10851, 11761, 14298], 18⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component0_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component0_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component0 : compactSamplesD6Chunk206.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component0_pos compactSamplesD6Chunk206_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component1_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component1_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component1 : compactSamplesD6Chunk206.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component1_pos compactSamplesD6Chunk206_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component2_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component2_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component2 : compactSamplesD6Chunk206.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component2_pos compactSamplesD6Chunk206_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component3_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component3_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_component3 : compactSamplesD6Chunk206.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component3_pos compactSamplesD6Chunk206_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk206_checked : compactSamplesD6Chunk206.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk206_component0 compactSamplesD6Chunk206_component1 compactSamplesD6Chunk206_component2 compactSamplesD6Chunk206_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk207 : List (CompactSampleData 6) := [
  ⟨⟨![6767, 7021, 7978, 8291, 8810, 11533], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![3897, 4119, 4602, 4676, 5716, 5790], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component0_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component0_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component0 : compactSamplesD6Chunk207.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component0_pos compactSamplesD6Chunk207_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component1_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component1_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component1 : compactSamplesD6Chunk207.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component1_pos compactSamplesD6Chunk207_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component2_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component2_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component2 : compactSamplesD6Chunk207.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component2_pos compactSamplesD6Chunk207_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component3_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component3_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_component3 : compactSamplesD6Chunk207.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component3_pos compactSamplesD6Chunk207_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk207_checked : compactSamplesD6Chunk207.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk207_component0 compactSamplesD6Chunk207_component1 compactSamplesD6Chunk207_component2 compactSamplesD6Chunk207_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD6Chunk208 : List (CompactSampleData 6) := [
  ⟨⟨![3934, 4082, 4602, 4713, 5679, 5790], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4472, 4546, 5168, 5353, 6412, 6449], 9⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component0_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component0_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component0 : compactSamplesD6Chunk208.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component0_pos compactSamplesD6Chunk208_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component1_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component1_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component1 : compactSamplesD6Chunk208.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component1_pos compactSamplesD6Chunk208_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component2_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component2_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component2 : compactSamplesD6Chunk208.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component2_pos compactSamplesD6Chunk208_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component3_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component3_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_component3 : compactSamplesD6Chunk208.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component3_pos compactSamplesD6Chunk208_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD6Chunk208_checked : compactSamplesD6Chunk208.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk208_component0 compactSamplesD6Chunk208_component1 compactSamplesD6Chunk208_component2 compactSamplesD6Chunk208_component3

end Goldbach.DS6.Finite

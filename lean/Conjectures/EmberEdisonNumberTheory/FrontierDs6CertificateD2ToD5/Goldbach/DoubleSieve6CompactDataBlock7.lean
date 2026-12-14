import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactDataBlock7 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk001 : List (CompactSampleData 4) := [
  ⟨⟨![3361, 3375, 3382, 11482], 6⟩, ⟨⟨1450000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1460000000, 1440000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![3020, 3312, 3368, 11900], 6⟩, ⟨⟨1450000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1420000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![4087, 4249, 4370, 16094], 8⟩, ⟨⟨1460000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1410000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![2180, 2208, 2250, 7762], 4⟩, ⟨⟨1440000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1430000000⟩, ⟨1440000000, 1424888898⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component0_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component0_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component0 : compactSamplesD4Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component0_pos compactSamplesD4Chunk001_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component1_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component1_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component1 : compactSamplesD4Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component1_pos compactSamplesD4Chunk001_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component2_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component2_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component2 : compactSamplesD4Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component2_pos compactSamplesD4Chunk001_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component3_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component3_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_component3 : compactSamplesD4Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component3_pos compactSamplesD4Chunk001_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk001_checked : compactSamplesD4Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk001_component0 compactSamplesD4Chunk001_component1 compactSamplesD4Chunk001_component2 compactSamplesD4Chunk001_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk002 : List (CompactSampleData 4) := [
  ⟨⟨![4437, 4479, 4500, 15384], 8⟩, ⟨⟨1430000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1440000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![3925, 4087, 4282, 16506], 8⟩, ⟨⟨1460000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1440000000⟩, ⟨1440000000, 1429333342⟩⟩⟩,
  ⟨⟨![2222, 2250, 3684, 6244], 4⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨960000000, 942222226⟩⟩⟩,
  ⟨⟨![4036, 4296, 6746, 13722], 8⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 960000004⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component0_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component0_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component0 : compactSamplesD4Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component0_pos compactSamplesD4Chunk002_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component1_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component1_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component1 : compactSamplesD4Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component1_pos compactSamplesD4Chunk002_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component2_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component2_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component2 : compactSamplesD4Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component2_pos compactSamplesD4Chunk002_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component3_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component3_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_component3 : compactSamplesD4Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component3_pos compactSamplesD4Chunk002_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk002_checked : compactSamplesD4Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk002_component0 compactSamplesD4Chunk002_component1 compactSamplesD4Chunk002_component2 compactSamplesD4Chunk002_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk003 : List (CompactSampleData 4) := [
  ⟨⟨![3312, 3368, 4816, 10104], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 960000004⟩⟩⟩,
  ⟨⟨![4036, 4296, 5604, 14864], 8⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨980000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![4423, 4493, 4918, 14966], 8⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨980000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![2932, 3238, 3544, 11886], 6⟩, ⟨⟨990000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 950000000⟩, ⟨960000000, 949333338⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component0_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component0_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component0 : compactSamplesD4Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component0_pos compactSamplesD4Chunk003_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component1_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component1_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component1 : compactSamplesD4Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component1_pos compactSamplesD4Chunk003_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component2_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component2_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component2 : compactSamplesD4Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component2_pos compactSamplesD4Chunk003_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component3_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component3_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_component3 : compactSamplesD4Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component3_pos compactSamplesD4Chunk003_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk003_checked : compactSamplesD4Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk003_component0 compactSamplesD4Chunk003_component1 compactSamplesD4Chunk003_component2 compactSamplesD4Chunk003_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk004 : List (CompactSampleData 4) := [
  ⟨⟨![1967, 2041, 2338, 8054], 4⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 940000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![4574, 4834, 5548, 17444], 9⟩, ⟨⟨980000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![3291, 3361, 3424, 11524], 6⟩, ⟨⟨980000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![1893, 1967, 2338, 8202], 4⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 954293654⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component0_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component0_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component0 : compactSamplesD4Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component0_pos compactSamplesD4Chunk004_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component1_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component1_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component1 : compactSamplesD4Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component1_pos compactSamplesD4Chunk004_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component2_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component2_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component2 : compactSamplesD4Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component2_pos compactSamplesD4Chunk004_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component3_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component3_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_component3 : compactSamplesD4Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component3_pos compactSamplesD4Chunk004_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk004_checked : compactSamplesD4Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk004_component0 compactSamplesD4Chunk004_component1 compactSamplesD4Chunk004_component2 compactSamplesD4Chunk004_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk005 : List (CompactSampleData 4) := [
  ⟨⟨![3159, 3317, 6476, 8648], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1057777780, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨966666666, 964444450⟩⟩⟩,
  ⟨⟨![3312, 3368, 6374, 8546], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1057777780, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨966666666, 964444450⟩⟩⟩,
  ⟨⟨![3020, 3280, 6258, 9042], 6⟩, ⟨⟨1010000000, 1010000000⟩, ⟨1044444444, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 951111116⟩⟩⟩,
  ⟨⟨![3108, 3266, 5980, 9246], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 946666674⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component0_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component0_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component0 : compactSamplesD4Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component0_pos compactSamplesD4Chunk005_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component1_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component1_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component1 : compactSamplesD4Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component1_pos compactSamplesD4Chunk005_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component2_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component2_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component2 : compactSamplesD4Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component2_pos compactSamplesD4Chunk005_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component3_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component3_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_component3 : compactSamplesD4Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component3_pos compactSamplesD4Chunk005_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk005_checked : compactSamplesD4Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk005_component0 compactSamplesD4Chunk005_component1 compactSamplesD4Chunk005_component2 compactSamplesD4Chunk005_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk006 : List (CompactSampleData 4) := [
  ⟨⟨![3085, 3215, 6388, 8912], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1048888888, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 955555558⟩⟩⟩,
  ⟨⟨![2194, 2250, 4050, 5906], 4⟩, ⟨⟨1010000000, 1010000000⟩, ⟨1044444444, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 951111116⟩⟩⟩,
  ⟨⟨![3312, 3368, 5804, 9116], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 946666674⟩⟩⟩,
  ⟨⟨![2208, 2236, 4078, 5878], 4⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1048888888, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 955555558⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component0_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component0_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component0 : compactSamplesD4Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component0_pos compactSamplesD4Chunk006_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component1_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component1_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component1 : compactSamplesD4Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component1_pos compactSamplesD4Chunk006_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component2_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component2_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component2 : compactSamplesD4Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component2_pos compactSamplesD4Chunk006_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component3_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component3_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_component3 : compactSamplesD4Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component3_pos compactSamplesD4Chunk006_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk006_checked : compactSamplesD4Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk006_component0 compactSamplesD4Chunk006_component1 compactSamplesD4Chunk006_component2 compactSamplesD4Chunk006_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk007 : List (CompactSampleData 4) := [
  ⟨⟨![2946, 3178, 5818, 9658], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 962222230⟩⟩⟩,
  ⟨⟨![3020, 3280, 7585, 7715], 6⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![4551, 4811, 10674, 12364], 9⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![2194, 2250, 4964, 4992], 4⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component0_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component0_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component0 : compactSamplesD4Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component0_pos compactSamplesD4Chunk007_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component1_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component1_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component1 : compactSamplesD4Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component1_pos compactSamplesD4Chunk007_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component2_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component2_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component2 : compactSamplesD4Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component2_pos compactSamplesD4Chunk007_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component3_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component3_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_component3 : compactSamplesD4Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component3_pos compactSamplesD4Chunk007_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk007_checked : compactSamplesD4Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk007_component0 compactSamplesD4Chunk007_component1 compactSamplesD4Chunk007_component2 compactSamplesD4Chunk007_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk008 : List (CompactSampleData 4) := [
  ⟨⟨![3312, 3368, 7028, 7892], 6⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![1907, 2009, 4518, 5966], 4⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1039999996, 1035555552⟩, ⟨960000000, 960000000⟩, ⟨964444444, 960000002⟩⟩⟩,
  ⟨⟨![3090, 5400, 5512, 7598], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨555555554, 551111110⟩, ⟨480000000, 480000000⟩, ⟨488888888, 480000000⟩⟩⟩,
  ⟨⟨![4120, 6545, 7131, 11004], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨560000000, 551111110⟩, ⟨480000000, 480000000⟩, ⟨488888888, 484444446⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component0_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component0_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component0 : compactSamplesD4Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component0_pos compactSamplesD4Chunk008_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component1_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component1_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component1 : compactSamplesD4Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component1_pos compactSamplesD4Chunk008_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component2_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component2_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component2 : compactSamplesD4Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component2_pos compactSamplesD4Chunk008_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component3_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component3_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_component3 : compactSamplesD4Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component3_pos compactSamplesD4Chunk008_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk008_checked : compactSamplesD4Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk008_component0 compactSamplesD4Chunk008_component1 compactSamplesD4Chunk008_component2 compactSamplesD4Chunk008_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk009 : List (CompactSampleData 4) := [
  ⟨⟨![2988, 4425, 5187, 9000], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨555555554, 546666666⟩, ⟨480000000, 480000000⟩, ⟨484444444, 480000000⟩⟩⟩,
  ⟨⟨![4296, 5279, 6913, 12312], 8⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 546666666⟩, ⟨480000000, 480000000⟩, ⟨480000000, 471111112⟩⟩⟩,
  ⟨⟨![2932, 3544, 4946, 10178], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 551111110⟩, ⟨480000000, 480000000⟩, ⟨480000000, 480000000⟩⟩⟩,
  ⟨⟨![5196, 6346, 7618, 16840], 10⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 551111110⟩, ⟨480000000, 480000000⟩, ⟨480000000, 480000000⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component0_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component0_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component0 : compactSamplesD4Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component0_pos compactSamplesD4Chunk009_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component1_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component1_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component1 : compactSamplesD4Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component1_pos compactSamplesD4Chunk009_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component2_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component2_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component2 : compactSamplesD4Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component2_pos compactSamplesD4Chunk009_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component3_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component3_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_component3 : compactSamplesD4Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component3_pos compactSamplesD4Chunk009_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk009_checked : compactSamplesD4Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk009_component0 compactSamplesD4Chunk009_component1 compactSamplesD4Chunk009_component2 compactSamplesD4Chunk009_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk010 : List (CompactSampleData 4) := [
  ⟨⟨![1916, 2410, 2470, 7604], 4⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![3920, 4704, 5256, 14920], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![5242, 5975, 6277, 18506], 10⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2918, 3468, 3602, 11612], 6⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component0_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component0_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component0 : compactSamplesD4Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component0_pos compactSamplesD4Chunk010_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component1_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component1_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component1 : compactSamplesD4Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component1_pos compactSamplesD4Chunk010_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component2_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component2_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component2 : compactSamplesD4Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component2_pos compactSamplesD4Chunk010_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component3_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component3_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_component3 : compactSamplesD4Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component3_pos compactSamplesD4Chunk010_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk010_checked : compactSamplesD4Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk010_component0 compactSamplesD4Chunk010_component1 compactSamplesD4Chunk010_component2 compactSamplesD4Chunk010_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk011 : List (CompactSampleData 4) := [
  ⟨⟨![2992, 3424, 3660, 11524], 6⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2152, 2278, 2292, 7678], 4⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2162, 3610, 4263, 4365], 4⟩, ⟨⟨590000000, 590000000⟩, ⟨560000000, 551111112⟩, ⟨480000000, 480000000⟩, ⟨484444444, 480000000⟩⟩⟩,
  ⟨⟨![1930, 2412, 4268, 5790], 4⟩, ⟨⟨550000000, 550000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666670⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component0_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component0_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component0 : compactSamplesD4Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component0_pos compactSamplesD4Chunk011_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component1_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component1_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component1 : compactSamplesD4Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component1_pos compactSamplesD4Chunk011_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component2_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component2_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component2 : compactSamplesD4Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component2_pos compactSamplesD4Chunk011_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component3_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component3_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_component3 : compactSamplesD4Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component3_pos compactSamplesD4Chunk011_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk011_checked : compactSamplesD4Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk011_component0 compactSamplesD4Chunk011_component1 compactSamplesD4Chunk011_component2 compactSamplesD4Chunk011_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk012 : List (CompactSampleData 4) := [
  ⟨⟨![2004, 2338, 4342, 5716], 4⟩, ⟨⟨580000000, 580000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666668⟩⟩⟩,
  ⟨⟨![4120, 6950, 7924, 9806], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨551111110, 546666666⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484444446⟩⟩⟩,
  ⟨⟨![5122, 7032, 9984, 13862], 10⟩, ⟨⟨550000000, 550000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666670⟩⟩⟩,
  ⟨⟨![3192, 4872, 6420, 7116], 6⟩, ⟨⟨580000000, 580000000⟩, ⟨551111110, 546666666⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484444444⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component0_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component0_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component0 : compactSamplesD4Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component0_pos compactSamplesD4Chunk012_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component1_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component1_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component1 : compactSamplesD4Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component1_pos compactSamplesD4Chunk012_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component2_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component2_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component2 : compactSamplesD4Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component2_pos compactSamplesD4Chunk012_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component3_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component3_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_component3 : compactSamplesD4Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component3_pos compactSamplesD4Chunk012_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk012_checked : compactSamplesD4Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk012_component0 compactSamplesD4Chunk012_component1 compactSamplesD4Chunk012_component2 compactSamplesD4Chunk012_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk013 : List (CompactSampleData 4) := [
  ⟨⟨![4268, 5094, 8554, 10884], 8⟩, ⟨⟨580000000, 580000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666668⟩⟩⟩,
  ⟨⟨![2932, 3544, 6096, 9028], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨548888888, 542222222⟩, ⟨480000000, 480000000⟩, ⟨483333334, 482222224⟩⟩⟩,
  ⟨⟨![2004, 2338, 3860, 6198], 4⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![3600, 4360, 6848, 10392], 7⟩, ⟨⟨550000000, 550000000⟩, ⟨548888888, 542222222⟩, ⟨480000000, 480000000⟩, ⟨483333334, 482222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component0_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component0_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component0 : compactSamplesD4Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component0_pos compactSamplesD4Chunk013_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component1_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component1_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component1 : compactSamplesD4Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component1_pos compactSamplesD4Chunk013_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component2_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component2_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component2 : compactSamplesD4Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component2_pos compactSamplesD4Chunk013_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component3_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component3_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_component3 : compactSamplesD4Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component3_pos compactSamplesD4Chunk013_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk013_checked : compactSamplesD4Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk013_component0 compactSamplesD4Chunk013_component1 compactSamplesD4Chunk013_component2 compactSamplesD4Chunk013_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk014 : List (CompactSampleData 4) := [
  ⟨⟨![3238, 3544, 5716, 9102], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![1930, 2338, 3786, 6346], 4⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![2932, 3544, 7409, 7715], 6⟩, ⟨⟨570000000, 570000000⟩, ⟨542222220, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888888⟩⟩⟩,
  ⟨⟨![2932, 3544, 6940, 8184], 6⟩, ⟨⟨570000000, 570000000⟩, ⟨546666666, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888890⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component0_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component0_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component0 : compactSamplesD4Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component0_pos compactSamplesD4Chunk014_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component1_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component1_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component1 : compactSamplesD4Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component1_pos compactSamplesD4Chunk014_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component2_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component2_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component2 : compactSamplesD4Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component2_pos compactSamplesD4Chunk014_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component3_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component3_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_component3 : compactSamplesD4Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component3_pos compactSamplesD4Chunk014_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk014_checked : compactSamplesD4Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk014_component0 compactSamplesD4Chunk014_component1 compactSamplesD4Chunk014_component2 compactSamplesD4Chunk014_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk015 : List (CompactSampleData 4) := [
  ⟨⟨![4630, 6124, 10540, 11106], 9⟩, ⟨⟨570000000, 570000000⟩, ⟨542222220, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888888⟩⟩⟩,
  ⟨⟨![4166, 4936, 9148, 10550], 8⟩, ⟨⟨570000000, 570000000⟩, ⟨546666666, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888890⟩⟩⟩,
  ⟨⟨![2872, 6096, 6272, 6360], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 486666672⟩⟩⟩,
  ⟨⟨![3178, 5855, 6105, 6462], 6⟩, ⟨⟨560000000, 560000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484817464⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component0_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component0_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component0 : compactSamplesD4Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component0_pos compactSamplesD4Chunk015_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component1_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component1_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component1 : compactSamplesD4Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component1_pos compactSamplesD4Chunk015_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component2_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component2_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component2 : compactSamplesD4Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component2_pos compactSamplesD4Chunk015_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component3_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component3_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_component3 : compactSamplesD4Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component3_pos compactSamplesD4Chunk015_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk015_checked : compactSamplesD4Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk015_component0 compactSamplesD4Chunk015_component1 compactSamplesD4Chunk015_component2 compactSamplesD4Chunk015_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk016 : List (CompactSampleData 4) := [
  ⟨⟨![3280, 5804, 6193, 6323], 6⟩, ⟨⟨590000000, 590000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 482968256⟩⟩⟩,
  ⟨⟨![3382, 6054, 6068, 6096], 6⟩, ⟨⟨620000000, 620000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 481119048⟩⟩⟩,
  ⟨⟨![3090, 5693, 5943, 6874], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨488888888, 487039686⟩⟩⟩,
  ⟨⟨![3460, 3600, 3656, 3684], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 62222224⟩, ⟨0, 0⟩, ⟨26666664, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component0_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component0_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component0 : compactSamplesD4Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component0_pos compactSamplesD4Chunk016_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component1_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component1_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component1 : compactSamplesD4Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component1_pos compactSamplesD4Chunk016_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component2_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component2_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component2 : compactSamplesD4Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component2_pos compactSamplesD4Chunk016_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component3_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component3_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_component3 : compactSamplesD4Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component3_pos compactSamplesD4Chunk016_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk016_checked : compactSamplesD4Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk016_component0 compactSamplesD4Chunk016_component1 compactSamplesD4Chunk016_component2 compactSamplesD4Chunk016_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk017 : List (CompactSampleData 4) := [
  ⟨⟨![5316, 5344, 5400, 5540], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 62222224⟩, ⟨0, 0⟩, ⟨26666664, 0⟩⟩⟩,
  ⟨⟨![4592, 5400, 5512, 6096], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨64444440, 57777780⟩, ⟨0, 0⟩, ⟨16666666, 4444444⟩⟩⟩,
  ⟨⟨![7424, 7832, 8088, 9056], 9⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 57777780⟩, ⟨0, 0⟩, ⟨15555554, 6666666⟩⟩⟩,
  ⟨⟨![3646, 5400, 5512, 7042], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨53333334, 53333334⟩, ⟨0, 0⟩, ⟨8888888, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component0_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component0_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component0 : compactSamplesD4Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component0_pos compactSamplesD4Chunk017_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component1_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component1_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component1 : compactSamplesD4Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component1_pos compactSamplesD4Chunk017_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component2_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component2_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component2 : compactSamplesD4Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component2_pos compactSamplesD4Chunk017_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component3_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component3_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_component3 : compactSamplesD4Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component3_pos compactSamplesD4Chunk017_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk017_checked : compactSamplesD4Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk017_component0 compactSamplesD4Chunk017_component1 compactSamplesD4Chunk017_component2 compactSamplesD4Chunk017_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk018 : List (CompactSampleData 4) := [
  ⟨⟨![4996, 6392, 7080, 10332], 8⟩, ⟨⟨100000000, 100000000⟩, ⟨53333334, 53333334⟩, ⟨0, 0⟩, ⟨8888888, 4444444⟩⟩⟩,
  ⟨⟨![5293, 5585, 6486, 11436], 8⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 53333334⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩,
  ⟨⟨![2644, 3572, 3684, 4500], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨53333332, 53333334⟩, ⟨0, 0⟩, ⟨13333332, 4444444⟩⟩⟩,
  ⟨⟨![4212, 4852, 5396, 7140], 6⟩, ⟨⟨120000000, 120000000⟩, ⟨53333332, 53333334⟩, ⟨0, 0⟩, ⟨13333332, 8888888⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component0_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component0_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component0 : compactSamplesD4Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component0_pos compactSamplesD4Chunk018_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component1_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component1_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component1 : compactSamplesD4Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component1_pos compactSamplesD4Chunk018_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component2_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component2_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component2 : compactSamplesD4Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component2_pos compactSamplesD4Chunk018_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component3_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component3_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_component3 : compactSamplesD4Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component3_pos compactSamplesD4Chunk018_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk018_checked : compactSamplesD4Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk018_component0 compactSamplesD4Chunk018_component1 compactSamplesD4Chunk018_component2 compactSamplesD4Chunk018_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk019 : List (CompactSampleData 4) := [
  ⟨⟨![2700, 3600, 3656, 4444], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨53333330, 53333334⟩, ⟨0, 0⟩, ⟨17777776, 8888888⟩⟩⟩,
  ⟨⟨![4460, 5072, 5272, 6796], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨53333330, 53333334⟩, ⟨0, 0⟩, ⟨17777776, 13333332⟩⟩⟩,
  ⟨⟨![7599, 8058, 9367, 18176], 12⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 48888890⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4896, 5114, 5550, 13240], 8⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 53333334⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component0_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component0_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component0 : compactSamplesD4Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component0_pos compactSamplesD4Chunk019_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component1_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component1_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component1 : compactSamplesD4Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component1_pos compactSamplesD4Chunk019_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component2_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component2_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component2 : compactSamplesD4Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component2_pos compactSamplesD4Chunk019_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component3_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component3_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_component3 : compactSamplesD4Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component3_pos compactSamplesD4Chunk019_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk019_checked : compactSamplesD4Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk019_component0 compactSamplesD4Chunk019_component1 compactSamplesD4Chunk019_component2 compactSamplesD4Chunk019_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk020 : List (CompactSampleData 4) := [
  ⟨⟨![2298, 2349, 2451, 7302], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨53333336, 53333334⟩, ⟨20000000, 0⟩, ⟨3333334, 0⟩⟩⟩,
  ⟨⟨![5154, 6890, 8151, 8605], 8⟩, ⟨⟨120000000, 120000000⟩, ⟨57777776, 53333336⟩, ⟨0, 0⟩, ⟨6666668, 4444444⟩⟩⟩,
  ⟨⟨![2960, 3136, 3976, 4328], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨57777776, 53333336⟩, ⟨0, 0⟩, ⟨6666668, 4444444⟩⟩⟩,
  ⟨⟨![4448, 5312, 5744, 6096], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨57777774, 53333336⟩, ⟨0, 0⟩, ⟨11111112, 7039682⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component0_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component0_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component0 : compactSamplesD4Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component0_pos compactSamplesD4Chunk020_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component1_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component1_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component1 : compactSamplesD4Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component1_pos compactSamplesD4Chunk020_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component2_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component2_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component2 : compactSamplesD4Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component2_pos compactSamplesD4Chunk020_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component3_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component3_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_component3 : compactSamplesD4Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component3_pos compactSamplesD4Chunk020_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk020_checked : compactSamplesD4Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk020_component0 compactSamplesD4Chunk020_component1 compactSamplesD4Chunk020_component2 compactSamplesD4Chunk020_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk021 : List (CompactSampleData 4) := [
  ⟨⟨![3136, 3312, 3800, 4152], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨57777774, 53333336⟩, ⟨0, 0⟩, ⟨11111112, 7039682⟩⟩⟩,
  ⟨⟨![3544, 5326, 5716, 7014], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨48888888, 48888890⟩, ⟨0, 0⟩, ⟨7404762, 2222222⟩⟩⟩,
  ⟨⟨![3544, 4388, 5716, 7952], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨46666666, 48888890⟩, ⟨0, 0⟩, ⟨8515874, 4444444⟩⟩⟩,
  ⟨⟨![2375, 2449, 3786, 5790], 4⟩, ⟨⟨80000000, 80000000⟩, ⟨44444444, 48888890⟩, ⟨0, 0⟩, ⟨8142858, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component0_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component0_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component0 : compactSamplesD4Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component0_pos compactSamplesD4Chunk021_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component1_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component1_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component1 : compactSamplesD4Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component1_pos compactSamplesD4Chunk021_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component2_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component2_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component2 : compactSamplesD4Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component2_pos compactSamplesD4Chunk021_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component3_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component3_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_component3 : compactSamplesD4Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component3_pos compactSamplesD4Chunk021_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk021_checked : compactSamplesD4Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk021_component0 compactSamplesD4Chunk021_component1 compactSamplesD4Chunk021_component2 compactSamplesD4Chunk021_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk022 : List (CompactSampleData 4) := [
  ⟨⟨![4936, 6616, 8100, 9148], 8⟩, ⟨⟨120000000, 120000000⟩, ⟨51111110, 48888890⟩, ⟨0, 0⟩, ⟨7777778, 6666666⟩⟩⟩,
  ⟨⟨![5720, 6490, 9028, 11162], 9⟩, ⟨⟨120000000, 120000000⟩, ⟨48888888, 48888890⟩, ⟨0, 0⟩, ⟨8888890, 8888888⟩⟩⟩,
  ⟨⟨![2301, 2375, 3786, 5938], 4⟩, ⟨⟨80000000, 80000000⟩, ⟨44444444, 44444446⟩, ⟨0, 0⟩, ⟨3698414, 0⟩⟩⟩,
  ⟨⟨![2394, 2784, 4546, 4676], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨44444444, 44444444⟩, ⟨0, 0⟩, ⟨8888888, 8888888⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component0_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component0_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component0 : compactSamplesD4Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component0_pos compactSamplesD4Chunk022_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component1_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component1_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component1 : compactSamplesD4Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component1_pos compactSamplesD4Chunk022_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component2_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component2_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component2 : compactSamplesD4Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component2_pos compactSamplesD4Chunk022_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component3_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component3_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_component3 : compactSamplesD4Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component3_pos compactSamplesD4Chunk022_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk022_checked : compactSamplesD4Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk022_component0 compactSamplesD4Chunk022_component1 compactSamplesD4Chunk022_component2 compactSamplesD4Chunk022_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk023 : List (CompactSampleData 4) := [
  ⟨⟨![2394, 2524, 4546, 4936], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨44444444, 44444444⟩, ⟨0, 0⟩, ⟨8888888, 8888888⟩⟩⟩,
  ⟨⟨![2338, 3823, 3897, 4342], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨42222220, 48888892⟩, ⟨0, 0⟩, ⟨9253970, 2595238⟩⟩⟩,
  ⟨⟨![3544, 5716, 6017, 6323], 6⟩, ⟨⟨120000000, 120000000⟩, ⟨44444442, 48888892⟩, ⟨0, 0⟩, ⟨9626986, 5190476⟩⟩⟩,
  ⟨⟨![4926, 7822, 7924, 8128], 8⟩, ⟨⟨140000000, 140000000⟩, ⟨46666664, 48888892⟩, ⟨0, 0⟩, ⟨10000002, 7785714⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component0_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component0_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component0 : compactSamplesD4Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component0_pos compactSamplesD4Chunk023_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component1_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component1_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component1 : compactSamplesD4Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component1_pos compactSamplesD4Chunk023_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component2_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component2_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component2 : compactSamplesD4Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component2_pos compactSamplesD4Chunk023_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component3_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component3_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_component3 : compactSamplesD4Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component3_pos compactSamplesD4Chunk023_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk023_checked : compactSamplesD4Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk023_component0 compactSamplesD4Chunk023_component1 compactSamplesD4Chunk023_component2 compactSamplesD4Chunk023_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD4Chunk024 : List (CompactSampleData 4) := [
  ⟨⟨![2338, 3749, 3823, 4490], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨39999998, 44444446⟩, ⟨0, 0⟩, ⟨10365080, 2595238⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component0_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component0_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component0 : compactSamplesD4Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component0_pos compactSamplesD4Chunk024_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component1_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component1_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component1 : compactSamplesD4Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component1_pos compactSamplesD4Chunk024_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component2_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component2_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component2 : compactSamplesD4Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component2_pos compactSamplesD4Chunk024_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component3_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component3_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_component3 : compactSamplesD4Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component3_pos compactSamplesD4Chunk024_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD4Chunk024_checked : compactSamplesD4Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk024_component0 compactSamplesD4Chunk024_component1 compactSamplesD4Chunk024_component2 compactSamplesD4Chunk024_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk001 : List (CompactSampleData 5) := [
  ⟨⟨![5725, 5845, 5905, 6119, 16006], 11⟩, ⟨⟨4620000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4360000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![4593, 4787, 4968, 5052, 13000], 9⟩, ⟨⟨4600000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4380000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![4064, 4360, 4416, 4500, 11460], 8⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4400000000⟩, ⟨4484444444, 4437333364⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component0_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component0_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component0 : compactSamplesD5Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component0_pos compactSamplesD5Chunk001_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component1_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component1_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component1 : compactSamplesD5Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component1_pos compactSamplesD5Chunk001_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component2_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component2_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component2 : compactSamplesD5Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component2_pos compactSamplesD5Chunk001_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component3_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component3_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_component3 : compactSamplesD5Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component3_pos compactSamplesD5Chunk001_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk001_checked : compactSamplesD5Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk001_component0 compactSamplesD5Chunk001_component1 compactSamplesD5Chunk001_component2 compactSamplesD5Chunk001_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk002 : List (CompactSampleData 5) := [
  ⟨⟨![5428, 6086, 6142, 6170, 15774], 11⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4420000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2718, 2732, 2760, 2816, 6974], 5⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4420000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2718, 2760, 2788, 2816, 6918], 5⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4440000000⟩, ⟨4484444444, 4437333364⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component0_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component0_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component0 : compactSamplesD5Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component0_pos compactSamplesD5Chunk002_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component1_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component1_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component1 : compactSamplesD5Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component1_pos compactSamplesD5Chunk002_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component2_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component2_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component2 : compactSamplesD5Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component2_pos compactSamplesD5Chunk002_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component3_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component3_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_component3 : compactSamplesD5Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component3_pos compactSamplesD5Chunk002_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk002_checked : compactSamplesD5Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk002_component0 compactSamplesD5Chunk002_component1 compactSamplesD5Chunk002_component2 compactSamplesD5Chunk002_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk003 : List (CompactSampleData 5) := [
  ⟨⟨![2732, 2760, 2802, 2816, 6890], 5⟩, ⟨⟨4520000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4460000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2760, 2788, 2802, 2816, 6834], 5⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4480000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![7175, 7383, 7487, 7673, 20682], 14⟩, ⟨⟨4620000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4360000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component0_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component0_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component0 : compactSamplesD5Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component0_pos compactSamplesD5Chunk003_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component1_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component1_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component1 : compactSamplesD5Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component1_pos compactSamplesD5Chunk003_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component2_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component2_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component2 : compactSamplesD5Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component2_pos compactSamplesD5Chunk003_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component3_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component3_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_component3 : compactSamplesD5Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component3_pos compactSamplesD5Chunk003_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk003_checked : compactSamplesD5Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk003_component0 compactSamplesD5Chunk003_component1 compactSamplesD5Chunk003_component2 compactSamplesD5Chunk003_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk004 : List (CompactSampleData 5) := [
  ⟨⟨![6581, 6789, 6893, 7200, 19337], 13⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4390000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![4934, 5096, 5339, 5488, 15143], 10⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4691111104, 4713333318⟩, ⟨4480000000, 4420000000⟩, ⟨4480000000, 4410666692⟩⟩⟩,
  ⟨⟨![3937, 4219, 4416, 4472, 11756], 8⟩, ⟨⟨4600000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4380000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component0_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component0_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component0 : compactSamplesD5Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component0_pos compactSamplesD5Chunk004_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component1_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component1_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component1 : compactSamplesD5Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component1_pos compactSamplesD5Chunk004_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component2_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component2_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component2 : compactSamplesD5Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component2_pos compactSamplesD5Chunk004_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component3_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component3_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_component3 : compactSamplesD5Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component3_pos compactSamplesD5Chunk004_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk004_checked : compactSamplesD5Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk004_component0 compactSamplesD5Chunk004_component1 compactSamplesD5Chunk004_component2 compactSamplesD5Chunk004_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk005 : List (CompactSampleData 5) := [
  ⟨⟨![3909, 4191, 4388, 4500, 11812], 8⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4410000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![4294, 4530, 4968, 5052, 13556], 9⟩, ⟨⟨4520000000, 4500000000⟩, ⟨4691111104, 4713333318⟩, ⟨4480000000, 4440000000⟩, ⟨4480000000, 4410666692⟩⟩⟩,
  ⟨⟨![5781, 6156, 6318, 6504, 18441], 12⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4682222216, 4713333318⟩, ⟨4480000000, 4450000000⟩, ⟨4480000000, 4406222248⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component0_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component0_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component0 : compactSamplesD5Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component0_pos compactSamplesD5Chunk005_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component1_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component1_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component1 : compactSamplesD5Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component1_pos compactSamplesD5Chunk005_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component2_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component2_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component2 : compactSamplesD5Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component2_pos compactSamplesD5Chunk005_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component3_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component3_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_component3 : compactSamplesD5Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component3_pos compactSamplesD5Chunk005_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk005_checked : compactSamplesD5Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk005_component0 compactSamplesD5Chunk005_component1 compactSamplesD5Chunk005_component2 compactSamplesD5Chunk005_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk006 : List (CompactSampleData 5) := [
  ⟨⟨![2362, 2732, 2760, 2802, 7344], 5⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4400000000⟩, ⟨4480000000, 4419555580⟩⟩⟩,
  ⟨⟨![2348, 2718, 2746, 2816, 7372], 5⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4430000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![3262, 3864, 3892, 3906, 10276], 7⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4420000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component0_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component0_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component0 : compactSamplesD5Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component0_pos compactSamplesD5Chunk006_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component1_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component1_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component1 : compactSamplesD5Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component1_pos compactSamplesD5Chunk006_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component2_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component2_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component2 : compactSamplesD5Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component2_pos compactSamplesD5Chunk006_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component3_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component3_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_component3 : compactSamplesD5Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component3_pos compactSamplesD5Chunk006_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk006_checked : compactSamplesD5Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk006_component0 compactSamplesD5Chunk006_component1 compactSamplesD5Chunk006_component2 compactSamplesD5Chunk006_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk007 : List (CompactSampleData 5) := [
  ⟨⟨![6827, 7040, 7202, 7592, 21739], 14⟩, ⟨⟨4460000000, 4500000000⟩, ⟨4673333328, 4713333318⟩, ⟨4480000000, 4480000000⟩, ⟨4480000000, 4401777804⟩⟩⟩,
  ⟨⟨![5686, 5899, 6061, 6488, 19066], 12⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4713333328, 4713333318⟩, ⟨4480000000, 4480000000⟩, ⟨4480000000, 4401777804⟩⟩⟩,
  ⟨⟨![4022, 4444, 4500, 7368, 8466], 8⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3340000000⟩, ⟨3362222222, 3327111128⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component0_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component0_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component0 : compactSamplesD5Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component0_pos compactSamplesD5Chunk007_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component1_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component1_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component1 : compactSamplesD5Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component1_pos compactSamplesD5Chunk007_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component2_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component2_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component2 : compactSamplesD5Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component2_pos compactSamplesD5Chunk007_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component3_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component3_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_component3 : compactSamplesD5Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component3_pos compactSamplesD5Chunk007_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk007_checked : compactSamplesD5Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk007_component0 compactSamplesD5Chunk007_component1 compactSamplesD5Chunk007_component2 compactSamplesD5Chunk007_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk008 : List (CompactSampleData 5) := [
  ⟨⟨![5177, 5339, 5488, 9118, 10878], 10⟩, ⟨⟨3390000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3330000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![4648, 4968, 5052, 8032, 9700], 9⟩, ⟨⟨3380000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3340000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![2732, 2760, 2816, 4626, 5066], 5⟩, ⟨⟨3390000000, 3330000000⟩, ⟨3577777776, 3551111102⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3313777796⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component0_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component0_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component0 : compactSamplesD5Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component0_pos compactSamplesD5Chunk008_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component1_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component1_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component1 : compactSamplesD5Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component1_pos compactSamplesD5Chunk008_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component2_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component2_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component2 : compactSamplesD5Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component2_pos compactSamplesD5Chunk008_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component3_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component3_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_component3 : compactSamplesD5Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component3_pos compactSamplesD5Chunk008_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk008_checked : compactSamplesD5Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk008_component0 compactSamplesD5Chunk008_component1 compactSamplesD5Chunk008_component2 compactSamplesD5Chunk008_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk009 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2774, 2816, 4598, 5094], 5⟩, ⟨⟨3380000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3327111128⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 7016, 8508], 8⟩, ⟨⟨3370000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![2774, 2802, 2816, 4612, 4996], 5⟩, ⟨⟨3390000000, 3300000000⟩, ⟨3582222220, 3546666658⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3300444464⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component0_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component0_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component0 : compactSamplesD5Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component0_pos compactSamplesD5Chunk009_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component1_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component1_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component1 : compactSamplesD5Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component1_pos compactSamplesD5Chunk009_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component2_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component2_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component2 : compactSamplesD5Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component2_pos compactSamplesD5Chunk009_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component3_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component3_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_component3 : compactSamplesD5Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component3_pos compactSamplesD5Chunk009_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk009_checked : compactSamplesD5Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk009_component0 compactSamplesD5Chunk009_component1 compactSamplesD5Chunk009_component2 compactSamplesD5Chunk009_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk010 : List (CompactSampleData 5) := [
  ⟨⟨![2760, 2788, 2816, 4598, 5038], 5⟩, ⟨⟨3380000000, 3330000000⟩, ⟨3577777776, 3551111102⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3313777796⟩⟩⟩,
  ⟨⟨![2746, 2802, 2816, 4570, 5066], 5⟩, ⟨⟨3370000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3327111128⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 6932, 8480], 8⟩, ⟨⟨3360000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3340444460⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component0_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component0_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component0 : compactSamplesD5Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component0_pos compactSamplesD5Chunk010_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component1_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component1_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component1 : compactSamplesD5Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component1_pos compactSamplesD5Chunk010_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component2_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component2_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component2 : compactSamplesD5Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component2_pos compactSamplesD5Chunk010_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component3_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component3_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_component3 : compactSamplesD5Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component3_pos compactSamplesD5Chunk010_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk010_checked : compactSamplesD5Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk010_component0 compactSamplesD5Chunk010_component1 compactSamplesD5Chunk010_component2 compactSamplesD5Chunk010_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk011 : List (CompactSampleData 5) := [
  ⟨⟨![4681, 4727, 4750, 5140, 13102], 9⟩, ⟨⟨3540000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3270000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4658, 4704, 4727, 5163, 13148], 9⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3300000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![5117, 5237, 5446, 5743, 14457], 10⟩, ⟨⟨3520000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3290000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component0_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component0_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component0 : compactSamplesD5Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component0_pos compactSamplesD5Chunk011_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component1_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component1_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component1 : compactSamplesD5Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component1_pos compactSamplesD5Chunk011_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component2_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component2_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component2 : compactSamplesD5Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component2_pos compactSamplesD5Chunk011_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component3_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component3_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_component3 : compactSamplesD5Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component3_pos compactSamplesD5Chunk011_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk011_checked : compactSamplesD5Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk011_component0 compactSamplesD5Chunk011_component1 compactSamplesD5Chunk011_component2 compactSamplesD5Chunk011_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk012 : List (CompactSampleData 5) := [
  ⟨⟨![5020, 5140, 5423, 5840, 14577], 10⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3320000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![6031, 6415, 6564, 7023, 17167], 12⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3310000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![5860, 6281, 6504, 7194, 17361], 12⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component0_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component0_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component0 : compactSamplesD5Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component0_pos compactSamplesD5Chunk012_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component1_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component1_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component1 : compactSamplesD5Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component1_pos compactSamplesD5Chunk012_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component2_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component2_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component2 : compactSamplesD5Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component2_pos compactSamplesD5Chunk012_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component3_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component3_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_component3 : compactSamplesD5Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component3_pos compactSamplesD5Chunk012_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk012_checked : compactSamplesD5Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk012_component0 compactSamplesD5Chunk012_component1 compactSamplesD5Chunk012_component2 compactSamplesD5Chunk012_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk013 : List (CompactSampleData 5) := [
  ⟨⟨![4398, 4968, 5052, 5316, 12666], 9⟩, ⟨⟨3490000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3320000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![8174, 8498, 8740, 13326, 18862], 16⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![7850, 8174, 8564, 13812, 19200], 16⟩, ⟨⟨3320000000, 3360000000⟩, ⟨3546666662, 3555555544⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3349333348⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component0_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component0_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component0 : compactSamplesD5Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component0_pos compactSamplesD5Chunk013_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component1_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component1_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component1 : compactSamplesD5Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component1_pos compactSamplesD5Chunk013_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component2_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component2_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component2 : compactSamplesD5Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component2_pos compactSamplesD5Chunk013_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component3_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component3_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_component3 : compactSamplesD5Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component3_pos compactSamplesD5Chunk013_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk013_checked : compactSamplesD5Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk013_component0 compactSamplesD5Chunk013_component1 compactSamplesD5Chunk013_component2 compactSamplesD5Chunk013_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk014 : List (CompactSampleData 5) := [
  ⟨⟨![5590, 5826, 6068, 8263, 13853], 11⟩, ⟨⟨3400000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![5354, 5590, 5980, 8661, 14015], 11⟩, ⟨⟨3360000000, 3380000000⟩, ⟨3553333330, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![5015, 5339, 5488, 7335, 12823], 10⟩, ⟨⟨3440000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3336888908⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component0_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component0_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component0 : compactSamplesD5Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component0_pos compactSamplesD5Chunk014_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component1_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component1_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component1 : compactSamplesD5Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component1_pos compactSamplesD5Chunk014_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component2_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component2_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component2 : compactSamplesD5Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component2_pos compactSamplesD5Chunk014_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component3_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component3_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_component3 : compactSamplesD5Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component3_pos compactSamplesD5Chunk014_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk014_checked : compactSamplesD5Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk014_component0 compactSamplesD5Chunk014_component1 compactSamplesD5Chunk014_component2 compactSamplesD5Chunk014_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk015 : List (CompactSampleData 5) := [
  ⟨⟨![4853, 5177, 5400, 7585, 12985], 10⟩, ⟨⟨3400000000, 3400000000⟩, ⟨3559999998, 3559999988⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![6040, 6624, 6736, 9744, 14056], 12⟩, ⟨⟨3350000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![4022, 4388, 4500, 5934, 9956], 8⟩, ⟨⟨3390000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3343111128⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component0_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component0_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component0 : compactSamplesD5Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component0_pos compactSamplesD5Chunk015_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component1_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component1_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component1 : compactSamplesD5Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component1_pos compactSamplesD5Chunk015_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component2_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component2_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component2 : compactSamplesD5Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component2_pos compactSamplesD5Chunk015_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component3_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component3_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_component3 : compactSamplesD5Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component3_pos compactSamplesD5Chunk015_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk015_checked : compactSamplesD5Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk015_component0 compactSamplesD5Chunk015_component1 compactSamplesD5Chunk015_component2 compactSamplesD5Chunk015_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk016 : List (CompactSampleData 5) := [
  ⟨⟨![4950, 5534, 5618, 7140, 12758], 10⟩, ⟨⟨3430000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![9250, 9588, 9830, 11672, 24460], 18⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![8829, 9204, 9594, 12269, 24904], 18⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component0_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component0_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component0 : compactSamplesD5Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component0_pos compactSamplesD5Chunk016_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component1_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component1_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component1 : compactSamplesD5Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component1_pos compactSamplesD5Chunk016_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component2_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component2_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component2 : compactSamplesD5Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component2_pos compactSamplesD5Chunk016_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component3_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component3_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_component3 : compactSamplesD5Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component3_pos compactSamplesD5Chunk016_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk016_checked : compactSamplesD5Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk016_component0 compactSamplesD5Chunk016_component1 compactSamplesD5Chunk016_component2 compactSamplesD5Chunk016_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk017 : List (CompactSampleData 5) := [
  ⟨⟨![6578, 7176, 7288, 8304, 17454], 13⟩, ⟨⟨3470000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 6158, 9366], 8⟩, ⟨⟨3340000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![3270, 3298, 3382, 4190, 7460], 6⟩, ⟨⟨3380000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3343111128⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component0_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component0_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component0 : compactSamplesD5Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component0_pos compactSamplesD5Chunk017_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component1_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component1_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component1 : compactSamplesD5Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component1_pos compactSamplesD5Chunk017_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component2_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component2_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component2 : compactSamplesD5Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component2_pos compactSamplesD5Chunk017_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component3_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component3_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_component3 : compactSamplesD5Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component3_pos compactSamplesD5Chunk017_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk017_checked : compactSamplesD5Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk017_component0 compactSamplesD5Chunk017_component1 compactSamplesD5Chunk017_component2 compactSamplesD5Chunk017_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk018 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2774, 2816, 3438, 6254], 5⟩, ⟨⟨3420000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 5006, 10518], 8⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 6046, 9366], 8⟩, ⟨⟨3330000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3349333348⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component0_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component0_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component0 : compactSamplesD5Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component0_pos compactSamplesD5Chunk018_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component1_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component1_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component1 : compactSamplesD5Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component1_pos compactSamplesD5Chunk018_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component2_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component2_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component2 : compactSamplesD5Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component2_pos compactSamplesD5Chunk018_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component3_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component3_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_component3 : compactSamplesD5Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component3_pos compactSamplesD5Chunk018_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk018_checked : compactSamplesD5Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk018_component0 compactSamplesD5Chunk018_component1 compactSamplesD5Chunk018_component2 compactSamplesD5Chunk018_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk019 : List (CompactSampleData 5) := [
  ⟨⟨![2760, 2788, 2816, 3438, 6198], 5⟩, ⟨⟨3370000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![2746, 2802, 2816, 3410, 6226], 5⟩, ⟨⟨3410000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 4978, 10434], 8⟩, ⟨⟨3450000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component0_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component0_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component0 : compactSamplesD5Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component0_pos compactSamplesD5Chunk019_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component1_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component1_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component1 : compactSamplesD5Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component1_pos compactSamplesD5Chunk019_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component2_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component2_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component2 : compactSamplesD5Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component2_pos compactSamplesD5Chunk019_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component3_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component3_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_component3 : compactSamplesD5Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component3_pos compactSamplesD5Chunk019_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk019_checked : compactSamplesD5Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk019_component0 compactSamplesD5Chunk019_component1 compactSamplesD5Chunk019_component2 compactSamplesD5Chunk019_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk020 : List (CompactSampleData 5) := [
  ⟨⟨![5020, 5140, 5200, 5757, 14883], 10⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3300000000⟩, ⟨3360000000, 3317333350⟩⟩⟩,
  ⟨⟨![2394, 2468, 2579, 2904, 7655], 5⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3544444440, 3557777766⟩, ⟨3360000000, 3320000000⟩, ⟨3360000000, 3313404778⟩⟩⟩,
  ⟨⟨![4380, 4574, 4829, 5265, 13352], 9⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3320000000⟩, ⟨3360000000, 3317333350⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component0_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component0_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component0 : compactSamplesD5Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component0_pos compactSamplesD5Chunk020_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component1_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component1_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component1 : compactSamplesD5Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component1_pos compactSamplesD5Chunk020_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component2_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component2_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component2 : compactSamplesD5Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component2_pos compactSamplesD5Chunk020_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component3_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component3_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_component3 : compactSamplesD5Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component3_pos compactSamplesD5Chunk020_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk020_checked : compactSamplesD5Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk020_component0 compactSamplesD5Chunk020_component1 compactSamplesD5Chunk020_component2 compactSamplesD5Chunk020_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk021 : List (CompactSampleData 5) := [
  ⟨⟨![3786, 3934, 4342, 4676, 12062], 8⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3544444440, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3313404778⟩⟩⟩,
  ⟨⟨![2357, 2468, 2542, 2904, 7729], 5⟩, ⟨⟨3420000000, 3420000000⟩, ⟨3535555552, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3309476206⟩⟩⟩,
  ⟨⟨![3791, 4124, 4254, 4773, 11858], 8⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3317333350⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component0_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component0_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component0 : compactSamplesD5Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component0_pos compactSamplesD5Chunk021_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component1_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component1_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component1 : compactSamplesD5Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component1_pos compactSamplesD5Chunk021_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component2_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component2_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component2 : compactSamplesD5Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component2_pos compactSamplesD5Chunk021_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component3_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component3_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_component3 : compactSamplesD5Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component3_pos compactSamplesD5Chunk021_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk021_checked : compactSamplesD5Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk021_component0 compactSamplesD5Chunk021_component1 compactSamplesD5Chunk021_component2 compactSamplesD5Chunk021_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk022 : List (CompactSampleData 5) := [
  ⟨⟨![3359, 3396, 3470, 4036, 10939], 7⟩, ⟨⟨3380000000, 3420000000⟩, ⟨3526666664, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3305547634⟩⟩⟩,
  ⟨⟨![2371, 2422, 2524, 3251, 7432], 5⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3317333350⟩⟩⟩,
  ⟨⟨![3322, 3359, 3433, 4036, 11050], 7⟩, ⟨⟨3420000000, 3420000000⟩, ⟨3557777776, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3305547634⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component0_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component0_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component0 : compactSamplesD5Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component0_pos compactSamplesD5Chunk022_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component1_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component1_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component1 : compactSamplesD5Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component1_pos compactSamplesD5Chunk022_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component2_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component2_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component2 : compactSamplesD5Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component2_pos compactSamplesD5Chunk022_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component3_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component3_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_component3 : compactSamplesD5Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component3_pos compactSamplesD5Chunk022_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk022_checked : compactSamplesD5Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk022_component0 compactSamplesD5Chunk022_component1 compactSamplesD5Chunk022_component2 compactSamplesD5Chunk022_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk023 : List (CompactSampleData 5) := [
  ⟨⟨![7295, 7429, 7608, 13879, 14189], 14⟩, ⟨⟨3420000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3307484152⟩⟩⟩,
  ⟨⟨![4572, 4660, 4704, 9144, 9320], 9⟩, ⟨⟨3380000000, 3300000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3309333358⟩⟩⟩,
  ⟨⟨![6641, 6849, 7186, 12777, 13347], 13⟩, ⟨⟨3410000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3318595262⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component0_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component0_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component0 : compactSamplesD5Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component0_pos compactSamplesD5Chunk023_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component1_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component1_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component1 : compactSamplesD5Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component1_pos compactSamplesD5Chunk023_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component2_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component2_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component2 : compactSamplesD5Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component2_pos compactSamplesD5Chunk023_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component3_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component3_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_component3 : compactSamplesD5Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component3_pos compactSamplesD5Chunk023_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk023_checked : compactSamplesD5Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk023_component0 compactSamplesD5Chunk023_component1 compactSamplesD5Chunk023_component2 compactSamplesD5Chunk023_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk024 : List (CompactSampleData 5) := [
  ⟨⟨![4934, 5096, 5400, 10067, 10503], 10⟩, ⟨⟨3370000000, 3330000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3320444468⟩⟩⟩,
  ⟨⟨![3909, 4191, 4500, 8072, 8128], 8⟩, ⟨⟨3400000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4294, 4530, 4964, 9227, 9385], 9⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3331555578⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component0_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component0_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component0 : compactSamplesD5Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component0_pos compactSamplesD5Chunk024_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component1_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component1_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component1 : compactSamplesD5Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component1_pos compactSamplesD5Chunk024_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component2_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component2_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component2 : compactSamplesD5Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component2_pos compactSamplesD5Chunk024_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component3_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component3_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_component3 : compactSamplesD5Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component3_pos compactSamplesD5Chunk024_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk024_checked : compactSamplesD5Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk024_component0 compactSamplesD5Chunk024_component1 compactSamplesD5Chunk024_component2 compactSamplesD5Chunk024_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk025 : List (CompactSampleData 5) := [
  ⟨⟨![5015, 5339, 5488, 9655, 10503], 10⟩, ⟨⟨3400000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4853, 5177, 5400, 9905, 10665], 10⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3331555578⟩⟩⟩,
  ⟨⟨![4676, 4968, 5052, 8748, 8956], 9⟩, ⟨⟨3410000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3307484152⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component0_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component0_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component0 : compactSamplesD5Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component0_pos compactSamplesD5Chunk025_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component1_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component1_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component1 : compactSamplesD5Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component1_pos compactSamplesD5Chunk025_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component2_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component2_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component2 : compactSamplesD5Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component2_pos compactSamplesD5Chunk025_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component3_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component3_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_component3 : compactSamplesD5Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component3_pos compactSamplesD5Chunk025_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk025_checked : compactSamplesD5Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk025_component0 compactSamplesD5Chunk025_component1 compactSamplesD5Chunk025_component2 compactSamplesD5Chunk025_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk026 : List (CompactSampleData 5) := [
  ⟨⟨![4050, 4388, 4500, 7762, 8100], 8⟩, ⟨⟨3400000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3318595262⟩⟩⟩,
  ⟨⟨![2348, 2732, 2816, 5038, 5066], 5⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4412, 4968, 5052, 8588, 9380], 9⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3329706372⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component0_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component0_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component0 : compactSamplesD5Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component0_pos compactSamplesD5Chunk026_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component1_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component1_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component1 : compactSamplesD5Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component1_pos compactSamplesD5Chunk026_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component2_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component2_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component2 : compactSamplesD5Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component2_pos compactSamplesD5Chunk026_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component3_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component3_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_component3 : compactSamplesD5Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component3_pos compactSamplesD5Chunk026_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk026_checked : compactSamplesD5Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk026_component0 compactSamplesD5Chunk026_component1 compactSamplesD5Chunk026_component2 compactSamplesD5Chunk026_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk027 : List (CompactSampleData 5) := [
  ⟨⟨![6156, 6318, 6504, 11349, 12873], 12⟩, ⟨⟨3390000000, 3390000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3340817482⟩⟩⟩,
  ⟨⟨![5994, 6156, 6416, 11599, 13035], 12⟩, ⟨⟨3350000000, 3390000000⟩, ⟨3546666668, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3342666688⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 7621, 7903], 8⟩, ⟨⟨3400000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3307484152⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component0_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component0_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component0 : compactSamplesD5Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component0_pos compactSamplesD5Chunk027_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component1_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component1_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component1 : compactSamplesD5Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component1_pos compactSamplesD5Chunk027_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component2_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component2_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component2 : compactSamplesD5Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component2_pos compactSamplesD5Chunk027_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component3_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component3_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_component3 : compactSamplesD5Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component3_pos compactSamplesD5Chunk027_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk027_checked : compactSamplesD5Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk027_component0 compactSamplesD5Chunk027_component1 compactSamplesD5Chunk027_component2 compactSamplesD5Chunk027_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk028 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2746, 2816, 4668, 5052], 5⟩, ⟨⟨3390000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3318595262⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 7565, 7847], 8⟩, ⟨⟨3390000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3307484152⟩⟩⟩,
  ⟨⟨![4853, 5015, 5312, 9530, 11290], 10⟩, ⟨⟨3320000000, 3360000000⟩, ⟨3533333330, 3537777768⟩, ⟨3360000000, 3360000000⟩, ⟨3366666666, 3349333354⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component0_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component0_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component0 : compactSamplesD5Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component0_pos compactSamplesD5Chunk028_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component1_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component1_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component1 : compactSamplesD5Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component1_pos compactSamplesD5Chunk028_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component2_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component2_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component2 : compactSamplesD5Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component2_pos compactSamplesD5Chunk028_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component3_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component3_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_component3 : compactSamplesD5Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component3_pos compactSamplesD5Chunk028_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk028_checked : compactSamplesD5Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk028_component0 compactSamplesD5Chunk028_component1 compactSamplesD5Chunk028_component2 compactSamplesD5Chunk028_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk029 : List (CompactSampleData 5) := [
  ⟨⟨![9464, 10188, 15363, 16383, 17002], 19⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2428888886, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2240000008⟩⟩⟩,
  ⟨⟨![6054, 6444, 8878, 10800, 11024], 12⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2431111108, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2229333342⟩⟩⟩,
  ⟨⟨![2788, 2816, 3200, 4584, 4612], 5⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2440000000, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2193777786⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component0_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component0_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component0 : compactSamplesD5Chunk029.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component0_pos compactSamplesD5Chunk029_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component1_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component1_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component1 : compactSamplesD5Chunk029.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component1_pos compactSamplesD5Chunk029_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component2_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component2_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component2 : compactSamplesD5Chunk029.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component2_pos compactSamplesD5Chunk029_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component3_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component3_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_component3 : compactSamplesD5Chunk029.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component3_pos compactSamplesD5Chunk029_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk029_checked : compactSamplesD5Chunk029.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk029_component0 compactSamplesD5Chunk029_component1 compactSamplesD5Chunk029_component2 compactSamplesD5Chunk029_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk030 : List (CompactSampleData 5) := [
  ⟨⟨![4444, 4500, 5850, 6638, 7368], 8⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2433333332, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2248888888, 2222222230⟩⟩⟩,
  ⟨⟨![3878, 3934, 4648, 6272, 6468], 7⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2435555554, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2248888888, 2211555564⟩⟩⟩,
  ⟨⟨![7190, 7302, 9936, 10928, 11444], 13⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2428888886, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2240000008⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component0_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component0_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component0 : compactSamplesD5Chunk030.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component0_pos compactSamplesD5Chunk030_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component1_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component1_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component1 : compactSamplesD5Chunk030.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component1_pos compactSamplesD5Chunk030_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component2_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component2_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component2 : compactSamplesD5Chunk030.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component2_pos compactSamplesD5Chunk030_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component3_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component3_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_component3 : compactSamplesD5Chunk030.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component3_pos compactSamplesD5Chunk030_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk030_checked : compactSamplesD5Chunk030.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk030_component0 compactSamplesD5Chunk030_component1 compactSamplesD5Chunk030_component2 compactSamplesD5Chunk030_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk031 : List (CompactSampleData 5) := [
  ⟨⟨![3836, 3920, 4732, 6300, 6412], 7⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2431111108, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2229333342⟩⟩⟩,
  ⟨⟨![4398, 4936, 5316, 8194, 9556], 9⟩, ⟨⟨2320000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2230000000⟩, ⟨2243333334, 2222666676⟩⟩⟩,
  ⟨⟨![2505, 2579, 2904, 4566, 5446], 5⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2220000000⟩, ⟨2243333334, 2227111118⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component0_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component0_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component0 : compactSamplesD5Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component0_pos compactSamplesD5Chunk031_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component1_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component1_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component1 : compactSamplesD5Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component1_pos compactSamplesD5Chunk031_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component2_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component2_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component2 : compactSamplesD5Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component2_pos compactSamplesD5Chunk031_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component3_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component3_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_component3 : compactSamplesD5Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component3_pos compactSamplesD5Chunk031_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk031_checked : compactSamplesD5Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk031_component0 compactSamplesD5Chunk031_component1 compactSamplesD5Chunk031_component2 compactSamplesD5Chunk031_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk032 : List (CompactSampleData 5) := [
  ⟨⟨![4008, 4342, 4676, 7090, 8684], 8⟩, ⟨⟨2310000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2230000000⟩, ⟨2243333334, 2227111118⟩⟩⟩,
  ⟨⟨![7828, 8232, 11225, 11795, 14920], 15⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2420000000, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2226666678⟩⟩⟩,
  ⟨⟨![9846, 10250, 12906, 16238, 19160], 19⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2424444444, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2218222234⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component0_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component0_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component0 : compactSamplesD5Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component0_pos compactSamplesD5Chunk032_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component1_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component1_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component1 : compactSamplesD5Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component1_pos compactSamplesD5Chunk032_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component2_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component2_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component2 : compactSamplesD5Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component2_pos compactSamplesD5Chunk032_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component3_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component3_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_component3 : compactSamplesD5Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component3_pos compactSamplesD5Chunk032_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk032_checked : compactSamplesD5Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk032_component0 compactSamplesD5Chunk032_component1 compactSamplesD5Chunk032_component2 compactSamplesD5Chunk032_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk033 : List (CompactSampleData 5) := [
  ⟨⟨![3468, 3556, 5312, 5488, 7376], 7⟩, ⟨⟨2360000000, 2280000000⟩, ⟨2428888888, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2209777790⟩⟩⟩,
  ⟨⟨![5472, 6024, 8545, 9027, 10532], 11⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2415555554, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2248888890, 2242222234⟩⟩⟩,
  ⟨⟨![6864, 7416, 10158, 12294, 13668], 14⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2419999998, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2247777778, 2233777790⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component0_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component0_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component0 : compactSamplesD5Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component0_pos compactSamplesD5Chunk033_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component1_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component1_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component1 : compactSamplesD5Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component1_pos compactSamplesD5Chunk033_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component2_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component2_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component2 : compactSamplesD5Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component2_pos compactSamplesD5Chunk033_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component3_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component3_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_component3 : compactSamplesD5Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component3_pos compactSamplesD5Chunk033_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk033_checked : compactSamplesD5Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk033_component0 compactSamplesD5Chunk033_component1 compactSamplesD5Chunk033_component2 compactSamplesD5Chunk033_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk034 : List (CompactSampleData 5) := [
  ⟨⟨![2364, 2452, 3920, 4096, 5168], 5⟩, ⟨⟨2340000000, 2300000000⟩, ⟨2424444442, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2246666666, 2225333346⟩⟩⟩,
  ⟨⟨![7181, 7752, 10413, 10705, 14349], 14⟩, ⟨⟨2270000000, 2270000000⟩, ⟨2415555556, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2231111120⟩⟩⟩,
  ⟨⟨![9575, 10350, 12985, 15695, 19795], 19⟩, ⟨⟨2310000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2222666676⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component0_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component0_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component0 : compactSamplesD5Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component0_pos compactSamplesD5Chunk034_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component1_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component1_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component1 : compactSamplesD5Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component1_pos compactSamplesD5Chunk034_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component2_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component2_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component2 : compactSamplesD5Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component2_pos compactSamplesD5Chunk034_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component3_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component3_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_component3 : compactSamplesD5Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component3_pos compactSamplesD5Chunk034_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk034_checked : compactSamplesD5Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk034_component0 compactSamplesD5Chunk034_component1 compactSamplesD5Chunk034_component2 compactSamplesD5Chunk034_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk035 : List (CompactSampleData 5) := [
  ⟨⟨![4853, 5312, 7460, 7710, 10665], 10⟩, ⟨⟨2350000000, 2310000000⟩, ⟨2424444444, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2214222232⟩⟩⟩,
  ⟨⟨![5339, 5488, 7254, 7416, 10503], 10⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2411111112, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2235555562⟩⟩⟩,
  ⟨⟨![9361, 9742, 11849, 14587, 19261], 18⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2227111118⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component0_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component0_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component0 : compactSamplesD5Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component0_pos compactSamplesD5Chunk035_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component1_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component1_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component1 : compactSamplesD5Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component1_pos compactSamplesD5Chunk035_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component2_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component2_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component2 : compactSamplesD5Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component2_pos compactSamplesD5Chunk035_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component3_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component3_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_component3 : compactSamplesD5Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component3_pos compactSamplesD5Chunk035_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk035_checked : compactSamplesD5Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk035_component0 compactSamplesD5Chunk035_component1 compactSamplesD5Chunk035_component2 compactSamplesD5Chunk035_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk036 : List (CompactSampleData 5) := [
  ⟨⟨![5015, 5312, 7298, 7548, 10827], 10⟩, ⟨⟨2340000000, 2340000000⟩, ⟨2420000000, 2406666660⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2218666674⟩⟩⟩,
  ⟨⟨![4444, 4500, 4796, 7368, 7692], 8⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2426666666, 2391111106⟩, ⟨2240000000, 2240000000⟩, ⟨2242960318, 2200444456⟩⟩⟩,
  ⟨⟨![6624, 6736, 8678, 9554, 11608], 12⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2420000000, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2226666678⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component0_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component0_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component0 : compactSamplesD5Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component0_pos compactSamplesD5Chunk036_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component1_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component1_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component1 : compactSamplesD5Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component1_pos compactSamplesD5Chunk036_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component2_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component2_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component2 : compactSamplesD5Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component2_pos compactSamplesD5Chunk036_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component3_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component3_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_component3 : compactSamplesD5Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component3_pos compactSamplesD5Chunk036_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk036_checked : compactSamplesD5Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk036_component0 compactSamplesD5Chunk036_component1 compactSamplesD5Chunk036_component2 compactSamplesD5Chunk036_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk037 : List (CompactSampleData 5) := [
  ⟨⟨![7176, 7288, 8304, 11422, 12610], 13⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2424444444, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2218222234⟩⟩⟩,
  ⟨⟨![4388, 4500, 5709, 6103, 8100], 8⟩, ⟨⟨2270000000, 2270000000⟩, ⟨2415555556, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2231111120⟩⟩⟩,
  ⟨⟨![4388, 4500, 5020, 6792, 8100], 8⟩, ⟨⟨2310000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2222666676⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component0_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component0_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component0 : compactSamplesD5Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component0_pos compactSamplesD5Chunk037_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component1_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component1_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component1 : compactSamplesD5Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component1_pos compactSamplesD5Chunk037_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component2_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component2_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component2 : compactSamplesD5Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component2_pos compactSamplesD5Chunk037_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component3_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component3_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_component3 : compactSamplesD5Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component3_pos compactSamplesD5Chunk037_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk037_checked : compactSamplesD5Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk037_component0 compactSamplesD5Chunk037_component1 compactSamplesD5Chunk037_component2 compactSamplesD5Chunk037_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk038 : List (CompactSampleData 5) := [
  ⟨⟨![5534, 5618, 7008, 7328, 10512], 10⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2411111112, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2235555562⟩⟩⟩,
  ⟨⟨![6624, 6736, 7516, 9604, 12720], 12⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2227111118⟩⟩⟩,
  ⟨⟨![2343, 2784, 3108, 3154, 6611], 5⟩, ⟨⟨2380000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2220000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component0_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component0_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component0 : compactSamplesD5Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component0_pos compactSamplesD5Chunk038_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component1_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component1_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component1 : compactSamplesD5Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component1_pos compactSamplesD5Chunk038_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component2_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component2_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component2 : compactSamplesD5Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component2_pos compactSamplesD5Chunk038_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component3_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component3_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_component3 : compactSamplesD5Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component3_pos compactSamplesD5Chunk038_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk038_checked : compactSamplesD5Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk038_component0 compactSamplesD5Chunk038_component1 compactSamplesD5Chunk038_component2 compactSamplesD5Chunk038_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk039 : List (CompactSampleData 5) := [
  ⟨⟨![2468, 2542, 2904, 2941, 7145], 5⟩, ⟨⟨2440000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2200000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2394, 2468, 2904, 3015, 7219], 5⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![2357, 2431, 2941, 3015, 7256], 5⟩, ⟨⟨2360000000, 2360000000⟩, ⟨2406666668, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2225031754⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component0_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component0_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component0 : compactSamplesD5Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component0_pos compactSamplesD5Chunk039_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component1_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component1_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component1 : compactSamplesD5Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component1_pos compactSamplesD5Chunk039_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component2_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component2_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component2 : compactSamplesD5Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component2_pos compactSamplesD5Chunk039_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component3_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component3_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_component3 : compactSamplesD5Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component3_pos compactSamplesD5Chunk039_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk039_checked : compactSamplesD5Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk039_component0 compactSamplesD5Chunk039_component1 compactSamplesD5Chunk039_component2 compactSamplesD5Chunk039_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk040 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2579, 2904, 3015, 7071], 5⟩, ⟨⟨2430000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2210000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 3089, 7145], 5⟩, ⟨⟨2390000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2230000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![5275, 5994, 6504, 6698, 15129], 11⟩, ⟨⟨2420000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component0_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component0_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component0 : compactSamplesD5Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component0_pos compactSamplesD5Chunk040_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component1_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component1_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component1 : compactSamplesD5Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component1_pos compactSamplesD5Chunk040_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component2_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component2_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component2 : compactSamplesD5Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component2_pos compactSamplesD5Chunk040_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component3_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component3_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_component3 : compactSamplesD5Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component3_pos compactSamplesD5Chunk040_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk040_checked : compactSamplesD5Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk040_component0 compactSamplesD5Chunk040_component1 compactSamplesD5Chunk040_component2 compactSamplesD5Chunk040_component3

end Goldbach.DS6.Finite

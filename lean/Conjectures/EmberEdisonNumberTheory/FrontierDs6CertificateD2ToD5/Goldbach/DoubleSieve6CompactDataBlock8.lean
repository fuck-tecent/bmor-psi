import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SamplePoint
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock7
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock4
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock5

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactDataBlock8 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk041 : List (CompactSampleData 5) := [
  ⟨⟨![3934, 4082, 4676, 6830, 9278], 8⟩, ⟨⟨2300000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2220000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 7052, 9352], 8⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2395555554, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2234293656⟩⟩⟩,
  ⟨⟨![3934, 4082, 4676, 6087, 10021], 8⟩, ⟨⟨2340000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2220000000⟩, ⟨2244444444, 2227555562⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component0_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component0_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component0 : compactSamplesD5Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component0_pos compactSamplesD5Chunk041_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component1_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component1_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component1 : compactSamplesD5Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component1_pos compactSamplesD5Chunk041_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component2_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component2_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component2 : compactSamplesD5Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component2_pos compactSamplesD5Chunk041_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component3_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component3_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_component3 : compactSamplesD5Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component3_pos compactSamplesD5Chunk041_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk041_checked : compactSamplesD5Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk041_component0 compactSamplesD5Chunk041_component1 compactSamplesD5Chunk041_component2 compactSamplesD5Chunk041_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk042 : List (CompactSampleData 5) := [
  ⟨⟨![3786, 3934, 4676, 6309, 10095], 8⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2397777776, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2228071434⟩⟩⟩,
  ⟨⟨![2431, 2579, 2904, 3591, 6495], 5⟩, ⟨⟨2380000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2220000000⟩, ⟨2244444444, 2225777786⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 3665, 6569], 5⟩, ⟨⟨2340000000, 2340000000⟩, ⟨2404444444, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2226293658⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component0_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component0_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component0 : compactSamplesD5Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component0_pos compactSamplesD5Chunk042_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component1_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component1_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component1 : compactSamplesD5Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component1_pos compactSamplesD5Chunk042_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component2_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component2_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component2 : compactSamplesD5Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component2_pos compactSamplesD5Chunk042_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component3_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component3_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_component3 : compactSamplesD5Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component3_pos compactSamplesD5Chunk042_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk042_checked : compactSamplesD5Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk042_component0 compactSamplesD5Chunk042_component1 compactSamplesD5Chunk042_component2 compactSamplesD5Chunk042_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk043 : List (CompactSampleData 5) := [
  ⟨⟨![5864, 6476, 7088, 9892, 13880], 12⟩, ⟨⟨2290000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2230000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![4862, 5344, 5956, 7488, 12350], 10⟩, ⟨⟨2330000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2230000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![6277, 7126, 7733, 8893, 16771], 13⟩, ⟨⟨2370000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2230000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component0_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component0_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component0 : compactSamplesD5Chunk043.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component0_pos compactSamplesD5Chunk043_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component1_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component1_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component1 : compactSamplesD5Chunk043.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component1_pos compactSamplesD5Chunk043_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component2_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component2_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component2 : compactSamplesD5Chunk043.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component2_pos compactSamplesD5Chunk043_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component3_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component3_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_component3 : compactSamplesD5Chunk043.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component3_pos compactSamplesD5Chunk043_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk043_checked : compactSamplesD5Chunk043.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk043_component0 compactSamplesD5Chunk043_component1 compactSamplesD5Chunk043_component2 compactSamplesD5Chunk043_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk044 : List (CompactSampleData 5) := [
  ⟨⟨![3934, 4082, 4676, 5270, 10838], 8⟩, ⟨⟨2420000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 5418, 10986], 8⟩, ⟨⟨2380000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![6351, 6996, 7659, 8373, 17421], 13⟩, ⟨⟨2410000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2230000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component0_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component0_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component0 : compactSamplesD5Chunk044.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component0_pos compactSamplesD5Chunk044_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component1_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component1_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component1 : compactSamplesD5Chunk044.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component1_pos compactSamplesD5Chunk044_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component2_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component2_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component2 : compactSamplesD5Chunk044.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component2_pos compactSamplesD5Chunk044_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component3_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component3_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_component3 : compactSamplesD5Chunk044.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component3_pos compactSamplesD5Chunk044_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk044_checked : compactSamplesD5Chunk044.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk044_component0 compactSamplesD5Chunk044_component1 compactSamplesD5Chunk044_component2 compactSamplesD5Chunk044_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk045 : List (CompactSampleData 5) := [
  ⟨⟨![7130, 7520, 8740, 11052, 15958], 14⟩, ⟨⟨2280000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![9538, 10132, 12282, 13670, 22778], 19⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![7065, 7618, 8649, 9239, 17829], 14⟩, ⟨⟨2360000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component0_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component0_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component0 : compactSamplesD5Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component0_pos compactSamplesD5Chunk045_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component1_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component1_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component1 : compactSamplesD5Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component1_pos compactSamplesD5Chunk045_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component2_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component2_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component2 : compactSamplesD5Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component2_pos compactSamplesD5Chunk045_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component3_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component3_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_component3 : compactSamplesD5Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component3_pos compactSamplesD5Chunk045_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk045_checked : compactSamplesD5Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk045_component0 compactSamplesD5Chunk045_component1 compactSamplesD5Chunk045_component2 compactSamplesD5Chunk045_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk046 : List (CompactSampleData 5) := [
  ⟨⟨![6689, 6908, 7842, 8246, 17115], 13⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2788, 2816, 3410, 3438, 5548], 5⟩, ⟨⟨2240000000, 2280000000⟩, ⟨2397777776, 2397777770⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2240000006⟩⟩⟩,
  ⟨⟨![5534, 5618, 6124, 7266, 11458], 10⟩, ⟨⟨2280000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2233777784⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component0_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component0_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component0 : compactSamplesD5Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component0_pos compactSamplesD5Chunk046_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component1_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component1_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component1 : compactSamplesD5Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component1_pos compactSamplesD5Chunk046_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component2_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component2_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component2 : compactSamplesD5Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component2_pos compactSamplesD5Chunk046_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component3_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component3_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_component3 : compactSamplesD5Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component3_pos compactSamplesD5Chunk046_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk046_checked : compactSamplesD5Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk046_component0 compactSamplesD5Chunk046_component1 compactSamplesD5Chunk046_component2 compactSamplesD5Chunk046_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk047 : List (CompactSampleData 5) := [
  ⟨⟨![5520, 5604, 6196, 6674, 12006], 10⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![4388, 4500, 4753, 5203, 9956], 8⟩, ⟨⟨2360000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2225777786⟩⟩⟩,
  ⟨⟨![4968, 5052, 5254, 5574, 11552], 9⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component0_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component0_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component0 : compactSamplesD5Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component0_pos compactSamplesD5Chunk047_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component1_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component1_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component1 : compactSamplesD5Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component1_pos compactSamplesD5Chunk047_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component2_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component2_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component2 : compactSamplesD5Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component2_pos compactSamplesD5Chunk047_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component3_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component3_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_component3 : compactSamplesD5Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component3_pos compactSamplesD5Chunk047_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk047_checked : compactSamplesD5Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk047_component0 compactSamplesD5Chunk047_component1 compactSamplesD5Chunk047_component2 compactSamplesD5Chunk047_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk048 : List (CompactSampleData 5) := [
  ⟨⟨![2357, 2431, 2867, 2941, 7404], 5⟩, ⟨⟨2360000000, 2360000000⟩, ⟨2397777776, 2402222214⟩, ⟨2253333332, 2240000000⟩, ⟨2240000000, 2216142862⟩⟩⟩,
  ⟨⟨![3651, 3697, 4008, 6899, 6945], 7⟩, ⟨⟨2360000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2245920636, 2205261920⟩⟩⟩,
  ⟨⟨![5581, 5701, 6346, 10745, 11227], 11⟩, ⟨⟨2340000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2220817476⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component0_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component0_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component0 : compactSamplesD5Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component0_pos compactSamplesD5Chunk048_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component1_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component1_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component1 : compactSamplesD5Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component1_pos compactSamplesD5Chunk048_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component2_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component2_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component2 : compactSamplesD5Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component2_pos compactSamplesD5Chunk048_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component3_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component3_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_component3 : compactSamplesD5Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component3_pos compactSamplesD5Chunk048_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk048_checked : compactSamplesD5Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk048_component0 compactSamplesD5Chunk048_component1 compactSamplesD5Chunk048_component2 compactSamplesD5Chunk048_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk049 : List (CompactSampleData 5) := [
  ⟨⟨![2394, 2468, 2904, 4899, 5335], 5⟩, ⟨⟨2300000000, 2260000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2223182554⟩⟩⟩,
  ⟨⟨![5433, 5627, 6420, 10944, 11176], 11⟩, ⟨⟨2320000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 8035, 8369], 8⟩, ⟨⟨2280000000, 2280000000⟩, ⟨2400000000, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246666668, 2238738110⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component0_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component0_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component0 : compactSamplesD5Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component0_pos compactSamplesD5Chunk049_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component1_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component1_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component1 : compactSamplesD5Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component1_pos compactSamplesD5Chunk049_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component2_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component2_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component2 : compactSamplesD5Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component2_pos compactSamplesD5Chunk049_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component3_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component3_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_component3 : compactSamplesD5Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component3_pos compactSamplesD5Chunk049_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk049_checked : compactSamplesD5Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk049_component0 compactSamplesD5Chunk049_component1 compactSamplesD5Chunk049_component2 compactSamplesD5Chunk049_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk050 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2579, 2904, 4751, 5335], 5⟩, ⟨⟨2330000000, 2290000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2216373030⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 4825, 5409], 5⟩, ⟨⟨2290000000, 2290000000⟩, ⟨2397777778, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2218738108⟩⟩⟩,
  ⟨⟨![5177, 5446, 5743, 9757, 9877], 10⟩, ⟨⟨2350000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component0_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component0_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component0 : compactSamplesD5Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component0_pos compactSamplesD5Chunk050_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component1_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component1_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component1 : compactSamplesD5Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component1_pos compactSamplesD5Chunk050_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component2_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component2_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component2 : compactSamplesD5Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component2_pos compactSamplesD5Chunk050_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component3_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component3_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_component3 : compactSamplesD5Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component3_pos compactSamplesD5Chunk050_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk050_checked : compactSamplesD5Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk050_component0 compactSamplesD5Chunk050_component1 compactSamplesD5Chunk050_component2 compactSamplesD5Chunk050_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk051 : List (CompactSampleData 5) := [
  ⟨⟨![6031, 6448, 7023, 11599, 12099], 12⟩, ⟨⟨2330000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246293652, 2220817476⟩⟩⟩,
  ⟨⟨![5809, 6374, 7171, 11784, 12062], 12⟩, ⟨⟨2310000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![3860, 4342, 4676, 7572, 8350], 8⟩, ⟨⟨2320000000, 2290000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246293652, 2216373030⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component0_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component0_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component0 : compactSamplesD5Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component0_pos compactSamplesD5Chunk051_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component1_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component1_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component1 : compactSamplesD5Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component1_pos compactSamplesD5Chunk051_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component2_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component2_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component2 : compactSamplesD5Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component2_pos compactSamplesD5Chunk051_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component3_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component3_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_component3 : compactSamplesD5Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component3_pos compactSamplesD5Chunk051_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk051_checked : compactSamplesD5Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk051_component0 compactSamplesD5Chunk051_component1 compactSamplesD5Chunk051_component2 compactSamplesD5Chunk051_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk052 : List (CompactSampleData 5) := [
  ⟨⟨![2468, 2542, 2904, 4677, 5409], 5⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2397777778, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2211928584⟩⟩⟩,
  ⟨⟨![2394, 2468, 2904, 4751, 5483], 5⟩, ⟨⟨2280000000, 2320000000⟩, ⟨2393333334, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2214293662⟩⟩⟩,
  ⟨⟨![6415, 6564, 7023, 11502, 11696], 12⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component0_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component0_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component0 : compactSamplesD5Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component0_pos compactSamplesD5Chunk052_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component1_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component1_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component1 : compactSamplesD5Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component1_pos compactSamplesD5Chunk052_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component2_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component2_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component2 : compactSamplesD5Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component2_pos compactSamplesD5Chunk052_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component3_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component3_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_component3 : compactSamplesD5Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component3_pos compactSamplesD5Chunk052_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk052_checked : compactSamplesD5Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk052_component0 compactSamplesD5Chunk052_component1 compactSamplesD5Chunk052_component2 compactSamplesD5Chunk052_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk053 : List (CompactSampleData 5) := [
  ⟨⟨![6253, 6476, 7171, 11377, 11923], 12⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2220817476⟩⟩⟩,
  ⟨⟨![5943, 6342, 7717, 11474, 11724], 12⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![4968, 5052, 5288, 8449, 8643], 9⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component0_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component0_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component0 : compactSamplesD5Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component0_pos compactSamplesD5Chunk053_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component1_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component1_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component1 : compactSamplesD5Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component1_pos compactSamplesD5Chunk053_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component2_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component2_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component2 : compactSamplesD5Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component2_pos compactSamplesD5Chunk053_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component3_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component3_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_component3 : compactSamplesD5Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component3_pos compactSamplesD5Chunk053_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk053_checked : compactSamplesD5Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk053_component0 compactSamplesD5Chunk053_component1 compactSamplesD5Chunk053_component2 compactSamplesD5Chunk053_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk054 : List (CompactSampleData 5) := [
  ⟨⟨![2357, 2431, 2904, 4714, 5594], 5⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2382222220, 2382222216⟩, ⟨2240000000, 2240000000⟩, ⟨2247404762, 2218738106⟩⟩⟩,
  ⟨⟨![6792, 8220, 10947, 11939, 12502], 14⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩,
  ⟨⟨![4398, 5316, 6318, 8100, 8268], 9⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component0_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component0_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component0 : compactSamplesD5Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component0_pos compactSamplesD5Chunk054_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component1_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component1_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component1 : compactSamplesD5Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component1_pos compactSamplesD5Chunk054_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component2_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component2_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component2 : compactSamplesD5Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component2_pos compactSamplesD5Chunk054_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component3_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component3_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_component3 : compactSamplesD5Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component3_pos compactSamplesD5Chunk054_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk054_checked : compactSamplesD5Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk054_component0 compactSamplesD5Chunk054_component1 compactSamplesD5Chunk054_component2 compactSamplesD5Chunk054_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk055 : List (CompactSampleData 5) := [
  ⟨⟨![3294, 4449, 4551, 4602, 4704], 6⟩, ⟨⟨1270000000, 1150000000⟩, ⟨1286666672, 1233333332⟩, ⟨1120000000, 1120000000⟩, ⟨1120000000, 1093333336⟩⟩⟩,
  ⟨⟨![5976, 7274, 7524, 9227, 9599], 11⟩, ⟨⟨1250000000, 1170000000⟩, ⟨1282222226, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1124444444, 1102222224⟩⟩⟩,
  ⟨⟨![5948, 6629, 6971, 9928, 10124], 11⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1284444448, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1096000002⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component0_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component0_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component0 : compactSamplesD5Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component0_pos compactSamplesD5Chunk055_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component1_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component1_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component1 : compactSamplesD5Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component1_pos compactSamplesD5Chunk055_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component2_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component2_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component2 : compactSamplesD5Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component2_pos compactSamplesD5Chunk055_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component3_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component3_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_component3 : compactSamplesD5Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component3_pos compactSamplesD5Chunk055_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk055_checked : compactSamplesD5Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk055_component0 compactSamplesD5Chunk055_component1 compactSamplesD5Chunk055_component2 compactSamplesD5Chunk055_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk056 : List (CompactSampleData 5) := [
  ⟨⟨![8546, 10057, 11472, 13142, 14383], 16⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1277777780, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1128888888, 1111111112⟩⟩⟩,
  ⟨⟨![5252, 6012, 6596, 8916, 9224], 10⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1280000002, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1128888888, 1104888890⟩⟩⟩,
  ⟨⟨![8332, 9788, 12172, 13396, 13912], 16⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component0_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component0_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component0 : compactSamplesD5Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component0_pos compactSamplesD5Chunk056_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component1_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component1_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component1 : compactSamplesD5Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component1_pos compactSamplesD5Chunk056_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component2_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component2_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component2 : compactSamplesD5Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component2_pos compactSamplesD5Chunk056_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component3_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component3_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_component3 : compactSamplesD5Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component3_pos compactSamplesD5Chunk056_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk056_checked : compactSamplesD5Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk056_component0 compactSamplesD5Chunk056_component1 compactSamplesD5Chunk056_component2 compactSamplesD5Chunk056_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk057 : List (CompactSampleData 5) := [
  ⟨⟨![4036, 4852, 5400, 7200, 7312], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩,
  ⟨⟨![5568, 7491, 7784, 8814, 9943], 11⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩,
  ⟨⟨![2376, 3256, 3312, 4444, 4612], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component0_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component0_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component0 : compactSamplesD5Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component0_pos compactSamplesD5Chunk057_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component1_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component1_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component1 : compactSamplesD5Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component1_pos compactSamplesD5Chunk057_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component2_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component2_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component2 : compactSamplesD5Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component2_pos compactSamplesD5Chunk057_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component3_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component3_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_component3 : compactSamplesD5Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component3_pos compactSamplesD5Chunk057_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk057_checked : compactSamplesD5Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk057_component0 compactSamplesD5Chunk057_component1 compactSamplesD5Chunk057_component2 compactSamplesD5Chunk057_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk058 : List (CompactSampleData 5) := [
  ⟨⟨![3860, 4676, 4824, 7090, 8350], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩,
  ⟨⟨![2468, 2904, 2978, 4204, 5446], 5⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![4008, 4676, 5957, 6439, 7720], 8⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1264444446, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1125182542, 1113333336⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component0_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component0_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component0 : compactSamplesD5Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component0_pos compactSamplesD5Chunk058_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component1_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component1_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component1 : compactSamplesD5Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component1_pos compactSamplesD5Chunk058_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component2_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component2_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component2 : compactSamplesD5Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component2_pos compactSamplesD5Chunk058_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component3_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component3_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_component3 : compactSamplesD5Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component3_pos compactSamplesD5Chunk058_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk058_checked : compactSamplesD5Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk058_component0 compactSamplesD5Chunk058_component1 compactSamplesD5Chunk058_component2 compactSamplesD5Chunk058_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk059 : List (CompactSampleData 5) := [
  ⟨⟨![4008, 4676, 5344, 7052, 7720], 8⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1268888890, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124071430, 1109333336⟩⟩⟩,
  ⟨⟨![3860, 4676, 6105, 6587, 7572], 8⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1260000000, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1129626986, 1113333336⟩⟩⟩,
  ⟨⟨![3860, 4676, 5566, 7126, 7572], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1264444444, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1128515874, 1109333336⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component0_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component0_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component0 : compactSamplesD5Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component0_pos compactSamplesD5Chunk059_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component1_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component1_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component1 : compactSamplesD5Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component1_pos compactSamplesD5Chunk059_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component2_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component2_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component2 : compactSamplesD5Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component2_pos compactSamplesD5Chunk059_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component3_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component3_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_component3 : compactSamplesD5Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component3_pos compactSamplesD5Chunk059_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk059_checked : compactSamplesD5Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk059_component0 compactSamplesD5Chunk059_component1 compactSamplesD5Chunk059_component2 compactSamplesD5Chunk059_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk060 : List (CompactSampleData 5) := [
  ⟨⟨![5437, 6448, 8105, 8485, 11125], 11⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1262222224, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1122222224⟩⟩⟩,
  ⟨⟨![6829, 8220, 9445, 11469, 14437], 14⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩,
  ⟨⟨![2357, 2904, 3628, 3702, 5409], 5⟩, ⟨⟨1290000000, 1250000000⟩, ⟨1271111112, 1246666664⟩, ⟨1133333332, 1120000000⟩, ⟨1123333334, 1114222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component0_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component0_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component0 : compactSamplesD5Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component0_pos compactSamplesD5Chunk060_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component1_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component1_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component1 : compactSamplesD5Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component1_pos compactSamplesD5Chunk060_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component2_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component2_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component2 : compactSamplesD5Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component2_pos compactSamplesD5Chunk060_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component3_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component3_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_component3 : compactSamplesD5Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component3_pos compactSamplesD5Chunk060_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk060_checked : compactSamplesD5Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk060_component0 compactSamplesD5Chunk060_component1 compactSamplesD5Chunk060_component2 compactSamplesD5Chunk060_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk061 : List (CompactSampleData 5) := [
  ⟨⟨![2579, 2904, 3554, 3628, 5335], 5⟩, ⟨⟨1200000000, 1240000000⟩, ⟨1257777780, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1117777778⟩⟩⟩,
  ⟨⟨![4509, 5242, 5929, 6969, 9751], 9⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![2431, 2904, 3554, 3628, 5483], 5⟩, ⟨⟨1280000000, 1280000000⟩, ⟨1266666668, 1251111108⟩, ⟨1133333332, 1120000000⟩, ⟨1123333334, 1109777778⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component0_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component0_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component0 : compactSamplesD5Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component0_pos compactSamplesD5Chunk061_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component1_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component1_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component1 : compactSamplesD5Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component1_pos compactSamplesD5Chunk061_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component2_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component2_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component2 : compactSamplesD5Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component2_pos compactSamplesD5Chunk061_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component3_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component3_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_component3 : compactSamplesD5Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component3_pos compactSamplesD5Chunk061_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk061_checked : compactSamplesD5Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk061_component0 compactSamplesD5Chunk061_component1 compactSamplesD5Chunk061_component2 compactSamplesD5Chunk061_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk062 : List (CompactSampleData 5) := [
  ⟨⟨![2784, 3108, 3154, 4291, 4663], 5⟩, ⟨⟨1250000000, 1170000000⟩, ⟨1266666668, 1233333332⟩, ⟨1120000000, 1120000000⟩, ⟨1124809526, 1104444448⟩⟩⟩,
  ⟨⟨![6588, 7093, 7333, 10833, 11353], 12⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1271111112, 1235555554⟩, ⟨1126666666, 1120000000⟩, ⟨1123698414, 1100444448⟩⟩⟩,
  ⟨⟨![8128, 8939, 10512, 12182, 14239], 15⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1264444446, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1125182542, 1113333336⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component0_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component0_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component0 : compactSamplesD5Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component0_pos compactSamplesD5Chunk062_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component1_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component1_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component1 : compactSamplesD5Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component1_pos compactSamplesD5Chunk062_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component2_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component2_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component2 : compactSamplesD5Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component2_pos compactSamplesD5Chunk062_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component3_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component3_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_component3 : compactSamplesD5Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component3_pos compactSamplesD5Chunk062_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk062_checked : compactSamplesD5Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk062_component0 compactSamplesD5Chunk062_component1 compactSamplesD5Chunk062_component2 compactSamplesD5Chunk062_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk063 : List (CompactSampleData 5) := [
  ⟨⟨![6996, 7659, 8373, 11389, 12383], 13⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1268888890, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124071430, 1109333336⟩⟩⟩,
  ⟨⟨![12508, 15308, 16534, 18079, 23971], 24⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1262222224, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1122222224⟩⟩⟩,
  ⟨⟨![7720, 9166, 9640, 12429, 15045], 15⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component0_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component0_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component0 : compactSamplesD5Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component0_pos compactSamplesD5Chunk063_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component1_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component1_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component1 : compactSamplesD5Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component1_pos compactSamplesD5Chunk063_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component2_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component2_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component2 : compactSamplesD5Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component2_pos compactSamplesD5Chunk063_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component3_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component3_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_component3 : compactSamplesD5Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component3_pos compactSamplesD5Chunk063_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk063_checked : compactSamplesD5Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk063_component0 compactSamplesD5Chunk063_component1 compactSamplesD5Chunk063_component2 compactSamplesD5Chunk063_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk064 : List (CompactSampleData 5) := [
  ⟨⟨![10726, 12498, 13468, 13988, 21320], 20⟩, ⟨⟨1200000000, 1240000000⟩, ⟨1257777780, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1117777778⟩⟩⟩,
  ⟨⟨![6940, 7710, 8230, 10022, 13898], 13⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![3775, 4684, 4888, 4994, 10459], 8⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component0_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component0_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component0 : compactSamplesD5Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component0_pos compactSamplesD5Chunk064_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component1_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component1_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component1 : compactSamplesD5Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component1_pos compactSamplesD5Chunk064_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component2_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component2_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component2 : compactSamplesD5Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component2_pos compactSamplesD5Chunk064_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component3_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component3_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_component3 : compactSamplesD5Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component3_pos compactSamplesD5Chunk064_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk064_checked : compactSamplesD5Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk064_component0 compactSamplesD5Chunk064_component1 compactSamplesD5Chunk064_component2 compactSamplesD5Chunk064_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk065 : List (CompactSampleData 5) := [
  ⟨⟨![4313, 5176, 5306, 5486, 12119], 9⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![3860, 4676, 4824, 6236, 9204], 8⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩,
  ⟨⟨![2394, 2904, 3052, 3628, 6022], 5⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component0_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component0_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component0 : compactSamplesD5Chunk065.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component0_pos compactSamplesD5Chunk065_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component1_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component1_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component1 : compactSamplesD5Chunk065.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component1_pos compactSamplesD5Chunk065_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component2_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component2_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component2 : compactSamplesD5Chunk065.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component2_pos compactSamplesD5Chunk065_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component3_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component3_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_component3 : compactSamplesD5Chunk065.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component3_pos compactSamplesD5Chunk065_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk065_checked : compactSamplesD5Chunk065.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk065_component0 compactSamplesD5Chunk065_component1 compactSamplesD5Chunk065_component2 compactSamplesD5Chunk065_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk066 : List (CompactSampleData 5) := [
  ⟨⟨![5779, 6988, 7215, 7971, 15247], 12⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![3923, 4576, 4655, 5039, 10607], 8⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![4398, 5316, 5780, 6728, 10178], 9⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component0_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component0_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component0 : compactSamplesD5Chunk066.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component0_pos compactSamplesD5Chunk066_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component1_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component1_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component1 : compactSamplesD5Chunk066.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component1_pos compactSamplesD5Chunk066_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component2_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component2_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component2 : compactSamplesD5Chunk066.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component2_pos compactSamplesD5Chunk066_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component3_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component3_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_component3 : compactSamplesD5Chunk066.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component3_pos compactSamplesD5Chunk066_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk066_checked : compactSamplesD5Chunk066.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk066_component0 compactSamplesD5Chunk066_component1 compactSamplesD5Chunk066_component2 compactSamplesD5Chunk066_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk067 : List (CompactSampleData 5) := [
  ⟨⟨![5326, 6448, 7274, 7720, 12832], 11⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩,
  ⟨⟨![5927, 7048, 7493, 7837, 14895], 12⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![2605, 2864, 2966, 3068, 6497], 5⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component0_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component0_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component0 : compactSamplesD5Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component0_pos compactSamplesD5Chunk067_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component1_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component1_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component1 : compactSamplesD5Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component1_pos compactSamplesD5Chunk067_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component2_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component2_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component2 : compactSamplesD5Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component2_pos compactSamplesD5Chunk067_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component3_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component3_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_component3 : compactSamplesD5Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component3_pos compactSamplesD5Chunk067_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk067_checked : compactSamplesD5Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk067_component0 compactSamplesD5Chunk067_component1 compactSamplesD5Chunk067_component2 compactSamplesD5Chunk067_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk068 : List (CompactSampleData 5) := [
  ⟨⟨![7850, 9436, 9942, 10077, 16695], 15⟩, ⟨⟨1190000000, 1230000000⟩, ⟨1246666668, 1242222218⟩, ⟨1120000000, 1120000000⟩, ⟨1124444444, 1120000000⟩⟩⟩,
  ⟨⟨![7330, 8452, 8842, 9869, 15907], 14⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩,
  ⟨⟨![5734, 6601, 7033, 7321, 12911], 11⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component0_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component0_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component0 : compactSamplesD5Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component0_pos compactSamplesD5Chunk068_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component1_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component1_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component1 : compactSamplesD5Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component1_pos compactSamplesD5Chunk068_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component2_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component2_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component2 : compactSamplesD5Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component2_pos compactSamplesD5Chunk068_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component3_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component3_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_component3 : compactSamplesD5Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component3_pos compactSamplesD5Chunk068_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk068_checked : compactSamplesD5Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk068_component0 compactSamplesD5Chunk068_component1 compactSamplesD5Chunk068_component2 compactSamplesD5Chunk068_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk069 : List (CompactSampleData 5) := [
  ⟨⟨![6776, 7801, 7996, 8386, 15841], 13⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![4382, 4596, 4698, 4902, 10222], 8⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![2505, 2904, 2941, 4788, 4862], 5⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component0_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component0_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component0 : compactSamplesD5Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component0_pos compactSamplesD5Chunk069_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component1_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component1_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component1 : compactSamplesD5Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component1_pos compactSamplesD5Chunk069_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component2_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component2_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component2 : compactSamplesD5Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component2_pos compactSamplesD5Chunk069_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component3_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component3_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_component3 : compactSamplesD5Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component3_pos compactSamplesD5Chunk069_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk069_checked : compactSamplesD5Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk069_component0 compactSamplesD5Chunk069_component1 compactSamplesD5Chunk069_component2 compactSamplesD5Chunk069_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk070 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2904, 3015, 4751, 4899], 5⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1251111110, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127769844, 1103039688⟩⟩⟩,
  ⟨⟨![2357, 2904, 3089, 4788, 4862], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩,
  ⟨⟨![2394, 2904, 2978, 4714, 5010], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component0_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component0_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component0 : compactSamplesD5Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component0_pos compactSamplesD5Chunk070_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component1_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component1_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component1 : compactSamplesD5Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component1_pos compactSamplesD5Chunk070_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component2_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component2_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component2 : compactSamplesD5Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component2_pos compactSamplesD5Chunk070_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component3_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component3_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_component3 : compactSamplesD5Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component3_pos compactSamplesD5Chunk070_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk070_checked : compactSamplesD5Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk070_component0 compactSamplesD5Chunk070_component1 compactSamplesD5Chunk070_component2 compactSamplesD5Chunk070_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk071 : List (CompactSampleData 5) := [
  ⟨⟨![2579, 2904, 3015, 4714, 4788], 5⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩,
  ⟨⟨![2505, 2904, 3089, 4677, 4825], 5⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1251111110, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127769844, 1103039688⟩⟩⟩,
  ⟨⟨![2895, 3470, 3877, 5642, 5716], 6⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component0_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component0_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component0 : compactSamplesD5Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component0_pos compactSamplesD5Chunk071_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component1_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component1_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component1 : compactSamplesD5Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component1_pos compactSamplesD5Chunk071_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component2_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component2_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component2 : compactSamplesD5Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component2_pos compactSamplesD5Chunk071_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component3_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component3_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_component3 : compactSamplesD5Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component3_pos compactSamplesD5Chunk071_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk071_checked : compactSamplesD5Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk071_component0 compactSamplesD5Chunk071_component1 compactSamplesD5Chunk071_component2 compactSamplesD5Chunk071_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk072 : List (CompactSampleData 5) := [
  ⟨⟨![4342, 4625, 4745, 7484, 7604], 8⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩,
  ⟨⟨![8238, 9073, 9335, 9706, 10448], 13⟩, ⟨⟨220000000, 100000000⟩, ⟨131111120, 77777780⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![11636, 12290, 12760, 15235, 16479], 19⟩, ⟨⟨200000000, 120000000⟩, ⟨126666674, 82222224⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component0_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component0_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component0 : compactSamplesD5Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component0_pos compactSamplesD5Chunk072_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component1_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component1_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component1 : compactSamplesD5Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component1_pos compactSamplesD5Chunk072_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component2_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component2_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component2 : compactSamplesD5Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component2_pos compactSamplesD5Chunk072_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component3_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component3_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_component3 : compactSamplesD5Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component3_pos compactSamplesD5Chunk072_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk072_checked : compactSamplesD5Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk072_component0 compactSamplesD5Chunk072_component1 compactSamplesD5Chunk072_component2 compactSamplesD5Chunk072_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk073 : List (CompactSampleData 5) := [
  ⟨⟨![7486, 7639, 7967, 11728, 11980], 13⟩, ⟨⟨240000000, 140000000⟩, ⟨128888896, 84444446⟩, ⟨0, 0⟩, ⟨7777778, 0⟩⟩⟩,
  ⟨⟨![9610, 10069, 11212, 12410, 14299], 16⟩, ⟨⟨180000000, 140000000⟩, ⟨122222228, 86666668⟩, ⟨0, 0⟩, ⟨8888888, 0⟩⟩⟩,
  ⟨⟨![2844, 2872, 3256, 4416, 4612], 5⟩, ⟨⟨220000000, 160000000⟩, ⟨124444450, 88888890⟩, ⟨0, 0⟩, ⟨12222222, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component0_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component0_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component0 : compactSamplesD5Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component0_pos compactSamplesD5Chunk073_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component1_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component1_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component1 : compactSamplesD5Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component1_pos compactSamplesD5Chunk073_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component2_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component2_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component2 : compactSamplesD5Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component2_pos compactSamplesD5Chunk073_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component3_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component3_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_component3 : compactSamplesD5Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component3_pos compactSamplesD5Chunk073_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk073_checked : compactSamplesD5Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk073_component0 compactSamplesD5Chunk073_component1 compactSamplesD5Chunk073_component2 compactSamplesD5Chunk073_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk074 : List (CompactSampleData 5) := [
  ⟨⟨![4020, 4136, 5488, 5720, 5836], 7⟩, ⟨⟨160000000, 160000000⟩, ⟨117777782, 91111112⟩, ⟨0, 0⟩, ⟨13333332, 0⟩⟩⟩,
  ⟨⟨![7496, 8059, 8208, 8506, 10931], 12⟩, ⟨⟨160000000, 160000000⟩, ⟨117777782, 91111112⟩, ⟨0, 0⟩, ⟨13333332, 0⟩⟩⟩,
  ⟨⟨![5900, 6012, 6068, 6180, 8240], 9⟩, ⟨⟨140000000, 180000000⟩, ⟨113333336, 95555556⟩, ⟨0, 0⟩, ⟨17777776, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component0_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component0_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component0 : compactSamplesD5Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component0_pos compactSamplesD5Chunk074_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component1_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component1_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component1 : compactSamplesD5Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component1_pos compactSamplesD5Chunk074_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component2_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component2_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component2 : compactSamplesD5Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component2_pos compactSamplesD5Chunk074_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component3_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component3_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_component3 : compactSamplesD5Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component3_pos compactSamplesD5Chunk074_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk074_checked : compactSamplesD5Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk074_component0 compactSamplesD5Chunk074_component1 compactSamplesD5Chunk074_component2 compactSamplesD5Chunk074_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk075 : List (CompactSampleData 5) := [
  ⟨⟨![4684, 4888, 4994, 6747, 7487], 8⟩, ⟨⟨200000000, 120000000⟩, ⟨111111114, 77777780⟩, ⟨0, 0⟩, ⟨5547622, 0⟩⟩⟩,
  ⟨⟨![8052, 8205, 8431, 12537, 13175], 14⟩, ⟨⟨240000000, 140000000⟩, ⟨115555558, 80000002⟩, ⟨0, 0⟩, ⟨7769844, 2222222⟩⟩⟩,
  ⟨⟨![6988, 7215, 8045, 9605, 11347], 12⟩, ⟨⟨180000000, 140000000⟩, ⟨108888892, 82222224⟩, ⟨0, 0⟩, ⟨5920638, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component0_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component0_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component0 : compactSamplesD5Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component0_pos compactSamplesD5Chunk075_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component1_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component1_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component1 : compactSamplesD5Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component1_pos compactSamplesD5Chunk075_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component2_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component2_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component2 : compactSamplesD5Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component2_pos compactSamplesD5Chunk075_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component3_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component3_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_component3 : compactSamplesD5Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component3_pos compactSamplesD5Chunk075_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk075_checked : compactSamplesD5Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk075_component0 compactSamplesD5Chunk075_component1 compactSamplesD5Chunk075_component2 compactSamplesD5Chunk075_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk076 : List (CompactSampleData 5) := [
  ⟨⟨![4576, 4655, 5039, 6895, 7635], 8⟩, ⟨⟨220000000, 160000000⟩, ⟨113333336, 84444446⟩, ⟨0, 0⟩, ⟨8142860, 2222222⟩⟩⟩,
  ⟨⟨![9460, 10292, 10710, 11783, 15355], 16⟩, ⟨⟨160000000, 160000000⟩, ⟨106666670, 86666668⟩, ⟨0, 0⟩, ⟨6293654, 0⟩⟩⟩,
  ⟨⟨![2864, 2966, 3068, 4177, 4925], 5⟩, ⟨⟨200000000, 180000000⟩, ⟨111111114, 88888890⟩, ⟨0, 0⟩, ⟨8515876, 2222222⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component0_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component0_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component0 : compactSamplesD5Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component0_pos compactSamplesD5Chunk076_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component1_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component1_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component1 : compactSamplesD5Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component1_pos compactSamplesD5Chunk076_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component2_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component2_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component2 : compactSamplesD5Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component2_pos compactSamplesD5Chunk076_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component3_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component3_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_component3 : compactSamplesD5Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component3_pos compactSamplesD5Chunk076_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk076_checked : compactSamplesD5Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk076_component0 compactSamplesD5Chunk076_component1 compactSamplesD5Chunk076_component2 compactSamplesD5Chunk076_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk077 : List (CompactSampleData 5) := [
  ⟨⟨![12484, 13264, 13807, 14665, 21380], 21⟩, ⟨⟨140000000, 180000000⟩, ⟨104444448, 91111112⟩, ⟨0, 0⟩, ⟨6666670, 0⟩⟩⟩,
  ⟨⟨![4596, 4698, 4902, 6214, 8390], 8⟩, ⟨⟨180000000, 200000000⟩, ⟨108888892, 93333334⟩, ⟨0, 0⟩, ⟨8888892, 2222222⟩⟩⟩,
  ⟨⟨![6352, 6686, 7006, 7209, 12347], 11⟩, ⟨⟨140000000, 180000000⟩, ⟨95555560, 86666666⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component0_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component0_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component0 : compactSamplesD5Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component0_pos compactSamplesD5Chunk077_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component1_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component1_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component1 : compactSamplesD5Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component1_pos compactSamplesD5Chunk077_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component2_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component2_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component2 : compactSamplesD5Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component2_pos compactSamplesD5Chunk077_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component3_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component3_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_component3 : compactSamplesD5Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component3_pos compactSamplesD5Chunk077_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk077_checked : compactSamplesD5Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk077_component0 compactSamplesD5Chunk077_component1 compactSamplesD5Chunk077_component2 compactSamplesD5Chunk077_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk078 : List (CompactSampleData 5) := [
  ⟨⟨![4596, 4698, 4902, 5439, 9165], 8⟩, ⟨⟨180000000, 200000000⟩, ⟨97777782, 88888888⟩, ⟨0, 0⟩, ⟨7777778, 4444444⟩⟩⟩,
  ⟨⟨![2864, 2915, 3068, 3170, 5983], 5⟩, ⟨⟨220000000, 220000000⟩, ⟨100000004, 91111110⟩, ⟨0, 0⟩, ⟨11111112, 8888888⟩⟩⟩,
  ⟨⟨![2864, 2949, 3000, 3102, 6085], 5⟩, ⟨⟨260000000, 240000000⟩, ⟨102222226, 93333332⟩, ⟨0, 0⟩, ⟨14444446, 13333332⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component0_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component0_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component0 : compactSamplesD5Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component0_pos compactSamplesD5Chunk078_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component1_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component1_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component1 : compactSamplesD5Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component1_pos compactSamplesD5Chunk078_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component2_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component2_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component2 : compactSamplesD5Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component2_pos compactSamplesD5Chunk078_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component3_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component3_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_component3 : compactSamplesD5Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component3_pos compactSamplesD5Chunk078_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk078_checked : compactSamplesD5Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk078_component0 compactSamplesD5Chunk078_component1 compactSamplesD5Chunk078_component2 compactSamplesD5Chunk078_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD5Chunk079 : List (CompactSampleData 5) := [
  ⟨⟨![2864, 2898, 2949, 3051, 6238], 5⟩, ⟨⟨300000000, 260000000⟩, ⟨104444448, 95555554⟩, ⟨0, 0⟩, ⟨17777780, 17777776⟩⟩⟩,
  ⟨⟨![4008, 4031, 4077, 6519, 6565], 7⟩, ⟨⟨240000000, 140000000⟩, ⟨97777776, 75555558⟩, ⟨0, 0⟩, ⟨12206354, 2595238⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component0_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component0_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component0 : compactSamplesD5Chunk079.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component0_pos compactSamplesD5Chunk079_component0_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component1_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component1_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component1 : compactSamplesD5Chunk079.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component1_pos compactSamplesD5Chunk079_component1_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component2_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component2_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component2 : compactSamplesD5Chunk079.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component2_pos compactSamplesD5Chunk079_component2_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component3_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component3_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_component3 : compactSamplesD5Chunk079.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component3_pos compactSamplesD5Chunk079_component3_neg

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD5Chunk079_checked : compactSamplesD5Chunk079.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk079_component0 compactSamplesD5Chunk079_component1 compactSamplesD5Chunk079_component2 compactSamplesD5Chunk079_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 749100210466919362530000000⟩, ⟨0, 749100132827707918400000000⟩)
  | .score2 => (⟨77637819913039354574010818, 0⟩, ⟨77637854407991334444731644, 0⟩)
  | .score3 => (⟨1686158449973857951210000000, 0⟩, ⟨1686160624727478829680000000, 0⟩)
  | .score4 => (⟨1501710529086231871727009482, 0⟩, ⟨1501711759070390619247061346, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨303463638921393380692, 0⟩, ⟨303463688831306546984, 0⟩)
  | .rough => (⟨4404418578869430863140000000, 0⟩, ⟨4404421176506479579560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk001_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk001_ledger : compactLinkedCheck geometryD4Chunk001 priceD4Chunk001_scores priceD4Chunk001 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk001_checked : compactChargeCheck geometryD4Chunk001 priceD4Chunk001 = true :=
  compactLinkedCheck_sound priceD4Chunk001_ledger

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨2425241923795753165204957500, 0⟩, ⟨2425243240816897802128038648, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨1748950971373378119195191864, 0⟩, ⟨1748951829937916986608493142, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨704660746891186693982, 0⟩, ⟨704660964748691250112, 0⟩)
  | .rough => (⟨7356840609202239537760000000, 0⟩, ⟨7356844239914687150640000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk002_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk002_ledger : compactLinkedCheck geometryD4Chunk002 priceD4Chunk002_scores priceD4Chunk002 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk002_checked : compactChargeCheck geometryD4Chunk002 priceD4Chunk002 = true :=
  compactLinkedCheck_sound priceD4Chunk002_ledger

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 125777813324710624080000000⟩, ⟨0, 125777790048154043540000000⟩)
  | .score2 => (⟨2246829990572674638371903402, 0⟩, ⟨2246830832895754388899208362, 0⟩)
  | .score3 => (⟨1535917876193794977238123782, 0⟩, ⟨1535918580087272472060150750, 0⟩)
  | .score4 => (⟨1017828866227600083882382414, 0⟩, ⟨1017829261714380423168026672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14341232291294769805800000000, 0⟩, ⟨14341243803782399741720000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk003_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk003_ledger : compactLinkedCheck geometryD4Chunk003 priceD4Chunk003_scores priceD4Chunk003 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk003_checked : compactChargeCheck geometryD4Chunk003 priceD4Chunk003 = true :=
  compactLinkedCheck_sound priceD4Chunk003_ledger

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨884248652593301813025797010, 0⟩, ⟨884248966971250623511121944, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨713643783894324972544245190, 0⟩, ⟨713644203304022322492528904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨160524932027854600614, 0⟩, ⟨160524981940510207558, 0⟩)
  | .rough => (⟨6698683957291121981620000000, 0⟩, ⟨6698730395265116385740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk004_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk004_ledger : compactLinkedCheck geometryD4Chunk004 priceD4Chunk004_scores priceD4Chunk004 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk004_checked : compactChargeCheck geometryD4Chunk004 priceD4Chunk004 = true :=
  compactLinkedCheck_sound priceD4Chunk004_ledger

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨1008165288863497019217241658, 0⟩, ⟨1008166346089450693304160362, 0⟩)
  | .score3 => (⟨56289997382563779880000000, 0⟩, ⟨56290014802921952160000000, 0⟩)
  | .score4 => (⟨2148377787744553283240023784, 0⟩, ⟨2148380531001126314640915936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨104737480354535607624742728, 0⟩, ⟨104737710824697579694535818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14897555168592391206900000000, 0⟩, ⟨14897576555712202869660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk005_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk005_ledger : compactLinkedCheck geometryD4Chunk005 priceD4Chunk005_scores priceD4Chunk005 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk005_checked : compactChargeCheck geometryD4Chunk005 priceD4Chunk005 = true :=
  compactLinkedCheck_sound priceD4Chunk005_ledger

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 89739148611293606099903520⟩, ⟨0, 89739120471383506923866070⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨105807550922053770000625016, 0⟩, ⟨105807579763841789177153106, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨89739120471383506923866070, 0⟩, ⟨89739148611293606099903520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨188067269344011593705360, 0⟩, ⟨188067347450185455221860, 0⟩)
  | .rough => (⟨5680865142494502596720000000, 0⟩, ⟨5680916313978159676820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD4Chunk006_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk024 compactSamplesD4Chunk024_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk006_ledger : compactLinkedCheck geometryD4Chunk006 priceD4Chunk006_scores priceD4Chunk006 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD4Chunk006_checked : compactChargeCheck geometryD4Chunk006 priceD4Chunk006 = true :=
  compactLinkedCheck_sound priceD4Chunk006_ledger

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .score2 => (⟨1288977693393841570180732, 0⟩, ⟨1288978174651335575048466, 0⟩)
  | .score3 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .score4 => (⟨6831567187003832612859280, 0⟩, ⟨6831569737663104215003640, 0⟩)
  | .residual1 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2900195532347733320000000, 0⟩, ⟨2900196615175497660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk001_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk001_ledger : (compactLinkedCheck geometryD5Chunk001 priceD5Chunk001_scores priceD5Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk001) 18139852800000000 53090883) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk001_checked : compactChargeCheck geometryD5Chunk001 priceD5Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk001_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk001) 18139852800000000 53090883 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk001_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨21905195456686237040000000, 0⟩, ⟨21905207701249185260000000, 0⟩)
  | .score2 => (⟨0, 7458022713143074988628270⟩, ⟨0, 7458016708381359504629256⟩)
  | .score3 => (⟨28223465000638058550000000, 0⟩, ⟨28223482561316446860000000, 0⟩)
  | .score4 => (⟨27856322091804556230644164, 0⟩, ⟨27856341853377366798317140, 0⟩)
  | .residual1 => (⟨21905195456686237040000000, 0⟩, ⟨21905207701249185260000000, 0⟩)
  | .residual2 => (⟨7458016708381359504629256, 0⟩, ⟨7458022713143074988628270, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8288011556833406720000000, 0⟩, ⟨8288017313809840100000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk002_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk002_ledger : (compactLinkedCheck geometryD5Chunk002 priceD5Chunk002_scores priceD5Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk002) 18139852800000000 140503689) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk002_checked : compactChargeCheck geometryD5Chunk002 priceD5Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk002_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk002) 18139852800000000 140503689 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk002_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4964196204176648320000000⟩, ⟨0, 4964192394209908730000000⟩)
  | .score2 => (⟨0, 11637168814018865392760026⟩, ⟨0, 11637154538038148821395488⟩)
  | .score3 => (⟨16274382092453828160000000, 0⟩, ⟨16274398994034455470000000, 0⟩)
  | .score4 => (⟨80030160529337637673823042, 0⟩, ⟨80030205151725207481608342, 0⟩)
  | .residual1 => (⟨1179184697211898000000000, 0⟩, ⟨1179185131169995310000000, 0⟩)
  | .residual2 => (⟨14436269496630040601934738, 0⟩, ⟨14436280908452735671770124, 0⟩)
  | .residual3 => (⟨333889240224226060000000, 0⟩, ⟨333889375354139810000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24725582277158628320000000, 0⟩, ⟨24725598390761377180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk003_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk003_ledger : (compactLinkedCheck geometryD5Chunk003 priceD5Chunk003_scores priceD5Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk003) 18139852800000000 421250232) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk003_checked : compactChargeCheck geometryD5Chunk003 priceD5Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk003_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk003) 18139852800000000 421250232 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk003_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1682862613143533480000000⟩, ⟨0, 1682860588391982730000000⟩)
  | .score2 => (⟨1744805775004957420546086, 0⟩, ⟨1744807206100416090308684, 0⟩)
  | .score3 => (⟨3315891356532940350000000, 0⟩, ⟨3315894674273768860000000, 0⟩)
  | .score4 => (⟨4227140518509706421218710, 0⟩, ⟨4227144051725792939193180, 0⟩)
  | .residual1 => (⟨623785646935789300000000, 0⟩, ⟨623786026162082990000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨322613966890279300000000, 0⟩, ⟨322614079152982000000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3724762727459796300000000, 0⟩, ⟨3724765927690659620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk004_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk004_ledger : (compactLinkedCheck geometryD5Chunk004 priceD5Chunk004_scores priceD5Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk004) 18139852800000000 86193556) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk004_checked : compactChargeCheck geometryD5Chunk004 priceD5Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk004_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk004) 18139852800000000 86193556 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk004_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨66504904022534709680000000, 0⟩, ⟨66504957566168687750000000, 0⟩)
  | .score2 => (⟨7167615132430403770024616, 0⟩, ⟨7167620827971185045260836, 0⟩)
  | .score3 => (⟨39468576599708251940000000, 0⟩, ⟨39468607876768771720000000, 0⟩)
  | .score4 => (⟨36848901241935941422621320, 0⟩, ⟨36848933167424305118800068, 0⟩)
  | .residual1 => (⟨66504904022534709680000000, 0⟩, ⟨66504957566168687750000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨27036327422826457740000000, 0⟩, ⟨27036349689399916030000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨21818442434089429400000000, 0⟩, ⟨21818461337351306060000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk005_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk005_ledger : (compactLinkedCheck geometryD5Chunk005 priceD5Chunk005_scores priceD5Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk005) 18139852800000000 397690154) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk005_checked : compactChargeCheck geometryD5Chunk005 priceD5Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk005_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk005) 18139852800000000 397690154 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk005_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 153361303874220904100000000⟩, ⟨0, 153361200681062575380000000⟩)
  | .score2 => (⟨0, 41645243521687271089708614⟩, ⟨0, 41645219903767498927447876⟩)
  | .score3 => (⟨51063719004490959510000000, 0⟩, ⟨51063736123510642950000000, 0⟩)
  | .score4 => (⟨99821098976317602491039180, 0⟩, ⟨99821153077852649008749900, 0⟩)
  | .residual1 => (⟨4228270153508838980000000, 0⟩, ⟨4228274316062996420000000, 0⟩)
  | .residual2 => (⟨41645221595077225352646444, 0⟩, ⟨41645245212995332493244206, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122454839095874090100000000, 0⟩, ⟨122454904939085703200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk006_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk006_ledger : (compactLinkedCheck geometryD5Chunk006 priceD5Chunk006_scores priceD5Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk006) 18139852800000000 2537701620) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk006_checked : compactChargeCheck geometryD5Chunk006 priceD5Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk006_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk006) 18139852800000000 2537701620 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk006_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨11949672003643310230000000, 0⟩, ⟨11949689094763016320000000, 0⟩)
  | .score2 => (⟨0, 184592126402361198838708⟩, ⟨0, 184588340667410878292944⟩)
  | .score3 => (⟨22846873150486614500000000, 0⟩, ⟨22846892356344847570000000, 0⟩)
  | .score4 => (⟨41637841089844633738524596, 0⟩, ⟨41637885444198460046940260, 0⟩)
  | .residual1 => (⟨17012073435368119130000000, 0⟩, ⟨17012085359903808150000000, 0⟩)
  | .residual2 => (⟨2249950633184981055934154, 0⟩, ⟨2249952929441214621789820, 0⟩)
  | .residual3 => (⟨4647034498486784720000000, 0⟩, ⟨4647037849784373270000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34954768390571345320000000, 0⟩, ⟨34954805385100495800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk007_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk007_ledger : (compactLinkedCheck geometryD5Chunk007 priceD5Chunk007_scores priceD5Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk007) 18139852800000000 725502600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk007_checked : compactChargeCheck geometryD5Chunk007 priceD5Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk007_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk007) 18139852800000000 725502600 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk007_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨170532247378075553300000000, 0⟩, ⟨170532358351935812040000000, 0⟩)
  | .score2 => (⟨31859411513565532464876180, 0⟩, ⟨31859433449224872559949040, 0⟩)
  | .score3 => (⟨40747792463010706350000000, 0⟩, ⟨40747810858435851120000000, 0⟩)
  | .score4 => (⟨196251899346466145148089700, 0⟩, ⟨196252045345119384618536664, 0⟩)
  | .residual1 => (⟨170532247378075553300000000, 0⟩, ⟨170532358351935812040000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨129784454915064846950000000, 0⟩, ⟨129784547493499960920000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨116201857427394611500000000, 0⟩, ⟨116201943874021343880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk008_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk008_ledger : (compactLinkedCheck geometryD5Chunk008 priceD5Chunk008_scores priceD5Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk008) 18139852800000000 2192560686) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk008_checked : compactChargeCheck geometryD5Chunk008 priceD5Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk008_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk008) 18139852800000000 2192560686 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk008_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨17440485464940552380000000, 0⟩, ⟨17440491573754592900000000, 0⟩)
  | .score2 => (⟨3152132979543474577240554, 0⟩, ⟨3152134147446843667573902, 0⟩)
  | .score3 => (⟨7697093523653888900000000, 0⟩, ⟨7697095394958805320000000, 0⟩)
  | .score4 => (⟨13887499198865677329871424, 0⟩, ⟨13887503557344886960292264, 0⟩)
  | .residual1 => (⟨18878764101754127820000000, 0⟩, ⟨18878768890547900930000000, 0⟩)
  | .residual2 => (⟨255869872560841450703896, 0⟩, ⟨255870103492893683187068, 0⟩)
  | .residual3 => (⟨11494106092812378690000000, 0⟩, ⟨11494109254187796810000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8882370465927256180000000, 0⟩, ⟨8882373625329861380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk009_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk009_ledger : (compactLinkedCheck geometryD5Chunk009 priceD5Chunk009_scores priceD5Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk009) 18139852800000000 183117312) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk009_checked : compactChargeCheck geometryD5Chunk009 priceD5Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk009_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk009) 18139852800000000 183117312 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk009_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨41551451933841980650000000, 0⟩, ⟨41551459875123337330000000, 0⟩)
  | .score2 => (⟨0, 12111078375147846121639504⟩, ⟨0, 12111076341222605700291316⟩)
  | .score3 => (⟨34705775841627471020000000, 0⟩, ⟨34705781075498576140000000, 0⟩)
  | .score4 => (⟨52321451627167953702655512, 0⟩, ⟨52321460801140715033887220, 0⟩)
  | .residual1 => (⟨41559252442647104400000000, 0⟩, ⟨41559260383286344380000000, 0⟩)
  | .residual2 => (⟨12352332116517207848279144, 0⟩, ⟨12352333773589423491063492, 0⟩)
  | .residual3 => (⟨8973168251899250980000000, 0⟩, ⟨8973171040532823160000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23133975471519371700000000, 0⟩, ⟨23133979765145304540000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk010_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk010_ledger : (compactLinkedCheck geometryD5Chunk010 priceD5Chunk010_scores priceD5Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk010) 18139852800000000 388415910) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk010_checked : compactChargeCheck geometryD5Chunk010 priceD5Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk010_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk010) 18139852800000000 388415910 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk010_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨55514302313533333200000000, 0⟩, ⟨55514338849169159980000000, 0⟩)
  | .score2 => (⟨3033474573907028448869042, 0⟩, ⟨3033482206093826425592640, 0⟩)
  | .score3 => (⟨16373727749831228190000000, 0⟩, ⟨16373737078507705700000000, 0⟩)
  | .score4 => (⟨56086488567658639452548852, 0⟩, ⟨56086522908640673612705014, 0⟩)
  | .residual1 => (⟨56955267020144198640000000, 0⟩, ⟨56955302517146769060000000, 0⟩)
  | .residual2 => (⟨4302787962820830520703414, 0⟩, ⟨4302790577444374006798692, 0⟩)
  | .residual3 => (⟨40581539270312970450000000, 0⟩, ⟨40581565438639063360000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24140773000770120480000000, 0⟩, ⟨24140787600249230660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk011_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk011_ledger : (compactLinkedCheck geometryD5Chunk011 priceD5Chunk011_scores priceD5Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk011) 18139852800000000 446236422) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk011_checked : compactChargeCheck geometryD5Chunk011 priceD5Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk011_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk011) 18139852800000000 446236422 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk011_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨30267467373778696330000000, 0⟩, ⟨30267482591073706830000000, 0⟩)
  | .score2 => (⟨17954380202756409960336398, 0⟩, ⟨17954389154987531401692596, 0⟩)
  | .score3 => (⟨8883843780285413780000000, 0⟩, ⟨8883847999322984620000000, 0⟩)
  | .score4 => (⟨59408003224784702385107856, 0⟩, ⟨59408032922674882198564250, 0⟩)
  | .residual1 => (⟨30267467373778696330000000, 0⟩, ⟨30267482591073706830000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨21383623593493282550000000, 0⟩, ⟨21383634591750722210000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32692048809669942420000000, 0⟩, ⟨32692065094801874080000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk012_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk012_ledger : (compactLinkedCheck geometryD5Chunk012 priceD5Chunk012_scores priceD5Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk012) 18139852800000000 697884672) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk012_checked : compactChargeCheck geometryD5Chunk012 priceD5Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk012_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk012) 18139852800000000 697884672 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk012_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 12154215772127531600000000⟩, ⟨0, 12154202460579774890000000⟩)
  | .score2 => (⟨6560589989331458957308166, 0⟩, ⟨6560594896369398446452418, 0⟩)
  | .score3 => (⟨9411625575712567500000000, 0⟩, ⟨9411635717766052960000000, 0⟩)
  | .score4 => (⟨22129937062575639652205066, 0⟩, ⟨22129952463366974630646282, 0⟩)
  | .residual1 => (⟨7333785995929842560000000, 0⟩, ⟨7333789521063043390000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3709235526630663170000000, 0⟩, ⟨3709237034040787560000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17314011535111394380000000, 0⟩, ⟨17314023881736134260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk013_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk013_ledger : (compactLinkedCheck geometryD5Chunk013 priceD5Chunk013_scores priceD5Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk013) 18139852800000000 376754820) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk013_checked : compactChargeCheck geometryD5Chunk013 priceD5Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk013_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk013) 18139852800000000 376754820 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk013_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 63667700614602634490000000⟩, ⟨0, 63667652710119614710000000⟩)
  | .score2 => (⟨80485079195258776903268794, 0⟩, ⟨80485140462198324197100452, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨72017120208555322970978064, 0⟩, ⟨72017168975604998489140344, 0⟩)
  | .residual1 => (⟨649333563930051390000000, 0⟩, ⟨649333840218006330000000, 0⟩)
  | .residual2 => (⟨7146321476745235894494388, 0⟩, ⟨7146326768759236334178386, 0⟩)
  | .residual3 => (⟨649333563930051390000000, 0⟩, ⟨649333840218006330000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨97906088896940145040000000, 0⟩, ⟨97906154702459465660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk014_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk014_ledger : (compactLinkedCheck geometryD5Chunk014 priceD5Chunk014_scores priceD5Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk014) 18139852800000000 2301011304) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk014_checked : compactChargeCheck geometryD5Chunk014 priceD5Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk014_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk014) 18139852800000000 2301011304 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk014_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .score2 => (⟨31045514724824708032537120, 0⟩, ⟨31045544215283929743923490, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨25405941563997636524539974, 0⟩, ⟨25405965545838523768316756, 0⟩)
  | .residual1 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22910219273892811120000000, 0⟩, ⟨22910240997859284220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk015_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk015_ledger : (compactLinkedCheck geometryD5Chunk015 priceD5Chunk015_scores priceD5Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk015) 18139852800000000 571597152) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk015_checked : compactChargeCheck geometryD5Chunk015 priceD5Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk015_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk015) 18139852800000000 571597152 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk015_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨59198408489170374780000000, 0⟩, ⟨59198433671296456230000000, 0⟩)
  | .score2 => (⟨54552418793899079671439500, 0⟩, ⟨54552437433880570402144348, 0⟩)
  | .score3 => (⟨20390501069700104760000000, 0⟩, ⟨20390507480178861850000000, 0⟩)
  | .score4 => (⟨51638888826166620728332354, 0⟩, ⟨51638906536881832700902544, 0⟩)
  | .residual1 => (⟨66620887446130801860000000, 0⟩, ⟨66620909392618618570000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨56669276668964885940000000, 0⟩, ⟨56669295602647701640000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56309236881659136660000000, 0⟩, ⟨56309256237475395040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk016_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk016_ledger : (compactLinkedCheck geometryD5Chunk016 priceD5Chunk016_scores priceD5Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk016) 18139852800000000 1330106208) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk016_checked : compactChargeCheck geometryD5Chunk016 priceD5Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk016_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk016) 18139852800000000 1330106208 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk016_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .score2 => (⟨174010362888881274935439052, 0⟩, ⟨174010559501652554443009130, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨129084863212096533746975172, 0⟩, ⟨129085008097162695162736116, 0⟩)
  | .residual1 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128641237712139259800000000, 0⟩, ⟨128641383332578825260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk017_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk017_ledger : (compactLinkedCheck geometryD5Chunk017 priceD5Chunk017_scores priceD5Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk017) 18139852800000000 3134229132) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk017_checked : compactChargeCheck geometryD5Chunk017 priceD5Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk017_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk017) 18139852800000000 3134229132 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk017_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .score2 => (⟨214750648140149103139787668, 0⟩, ⟨214750714385347433433794948, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨127153727287520643408135670, 0⟩, ⟨127153769805748940909493946, 0⟩)
  | .residual1 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨175700335735888461960000000, 0⟩, ⟨175700389578068937920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk018_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk018_ledger : (compactLinkedCheck geometryD5Chunk018 priceD5Chunk018_scores priceD5Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk018) 18139852800000000 4190012142) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk018_checked : compactChargeCheck geometryD5Chunk018 priceD5Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk018_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk018) 18139852800000000 4190012142 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk018_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨120014482851455851720000000, 0⟩, ⟨120014567998379774740000000, 0⟩)
  | .score2 => (⟨113110025913460182318695908, 0⟩, ⟨113110104974185972976532874, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨120367522983099008920869206, 0⟩, ⟨120367606078454309577259162, 0⟩)
  | .residual1 => (⟨124532113713615402920000000, 0⟩, ⟨124532197433276743980000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨124532113713615402920000000, 0⟩, ⟨124532197433276743980000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨112811634256803717720000000, 0⟩, ⟨112811713091951628580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk019_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk019_ledger : (compactLinkedCheck geometryD5Chunk019 priceD5Chunk019_scores priceD5Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk019) 18139852800000000 2673391464) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk019_checked : compactChargeCheck geometryD5Chunk019 priceD5Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk019_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk019) 18139852800000000 2673391464 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk019_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 83959643510248312800000000⟩, ⟨0, 83959607608991201440000000⟩)
  | .score2 => (⟨58338281521491513598098646, 0⟩, ⟨58338312955526862139541870, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨87765885186668818392494434, 0⟩, ⟨87765934598789977512379426, 0⟩)
  | .residual1 => (⟨2662549979995067300000000, 0⟩, ⟨2662550126572279100000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨2662549979995067300000000, 0⟩, ⟨2662550126572279100000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101056880028108517740000000, 0⟩, ⟨101056933089388664880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk020_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk020_ledger : (compactLinkedCheck geometryD5Chunk020 priceD5Chunk020_scores priceD5Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk020) 18139852800000000 2398619514) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk020_checked : compactChargeCheck geometryD5Chunk020 priceD5Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk020_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk020) 18139852800000000 2398619514 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk020_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .score2 => (⟨15768833181136757661446750, 0⟩, ⟨15768839628076247408209258, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨12559384676327041724169914, 0⟩, ⟨12559389809832694264123228, 0⟩)
  | .residual1 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨11724870351854856140000000, 0⟩, ⟨11724875096100766040000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk021_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk021_ledger : (compactLinkedCheck geometryD5Chunk021 priceD5Chunk021_scores priceD5Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk021) 18139852800000000 298627560) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk021_checked : compactChargeCheck geometryD5Chunk021 priceD5Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk021_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk021) 18139852800000000 298627560 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk021_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk022 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨16791683384088750970000000, 0⟩, ⟨16791702354730181720000000, 0⟩)
  | .score2 => (⟨9672215749422823564706984, 0⟩, ⟨9672218855799939112283528, 0⟩)
  | .score3 => (⟨21836671493509671762706874, 0⟩, ⟨21836686450000924334499682, 0⟩)
  | .score4 => (⟨21521395511447706593975460, 0⟩, ⟨21521409055278351790935302, 0⟩)
  | .residual1 => (⟨29881829578212506290000000, 0⟩, ⟨29881846042582807940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨9317288553874044235532858, 0⟩, ⟨9317292072715459897483282, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24319382868551877780000000, 0⟩, ⟨24319397122428654280000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk022_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk022_ledger : (compactLinkedCheck geometryD5Chunk022 priceD5Chunk022_scores priceD5Chunk022 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk022) 18139852800000000 515458728) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk022_checked : compactChargeCheck geometryD5Chunk022 priceD5Chunk022 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk022_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk022_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk022) 18139852800000000 515458728 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk022_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk023 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨22836159903917690480000000, 0⟩, ⟨22836193335529528960000000, 0⟩)
  | .score2 => (⟨1171125862649805286622408, 0⟩, ⟨1171129535395582366488506, 0⟩)
  | .score3 => (⟨66240700862041900328499076, 0⟩, ⟨66240722997879939932910386, 0⟩)
  | .score4 => (⟨66782567314615534234487684, 0⟩, ⟨66782591909551410066154738, 0⟩)
  | .residual1 => (⟨71813484433519728040000000, 0⟩, ⟨71813506175587570480000000, 0⟩)
  | .residual2 => (⟨7299266761301275662531894, 0⟩, ⟨7299268676407640656498358, 0⟩)
  | .residual3 => (⟨25411124744664837572099860, 0⟩, ⟨25411130017560132696851434, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88654143377451589040000000, 0⟩, ⟨88654174316917065200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk023_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk023_ledger : (compactLinkedCheck geometryD5Chunk023 priceD5Chunk023_scores priceD5Chunk023 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk023) 18139852800000000 1823941386) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk023_checked : compactChargeCheck geometryD5Chunk023 priceD5Chunk023 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk023_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk023_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk023) 18139852800000000 1823941386 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk023_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk024 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨95309263477255998560000000, 0⟩, ⟨95309387384822588740000000, 0⟩)
  | .score2 => (⟨16066151644144054612689288, 0⟩, ⟨16066168759427123102206062, 0⟩)
  | .score3 => (⟨116950942248323351276152310, 0⟩, ⟨116951014810113698180801844, 0⟩)
  | .score4 => (⟨126914547998646101144529002, 0⟩, ⟨126914605716861807127116852, 0⟩)
  | .residual1 => (⟨130229249830871793350000000, 0⟩, ⟨130229368702732091660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨48198288900457944993847690, 0⟩, ⟨48198340246234188269198156, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨168413875857423482260000000, 0⟩, ⟨168413939811269145660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk024_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk024_ledger : (compactLinkedCheck geometryD5Chunk024 priceD5Chunk024_scores priceD5Chunk024 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk024) 18139852800000000 3603034332) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk024_checked : compactChargeCheck geometryD5Chunk024 priceD5Chunk024 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk024_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk024_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk024) 18139852800000000 3603034332 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk024_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨17591578214034688340000000, 0⟩, ⟨17591668299721686540000000, 0⟩)
  | .score2 => (⟨20992740777943670757547522, 0⟩, ⟨20992753943721388454982442, 0⟩)
  | .score3 => (⟨56599804673941846018225272, 0⟩, ⟨56599839481988367594722992, 0⟩)
  | .score4 => (⟨108189395336759345827347840, 0⟩, ⟨108189436007011405081292996, 0⟩)
  | .residual1 => (⟨113601835405816888240000000, 0⟩, ⟨113601908719410140880000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨57002030731875042221774728, 0⟩, ⟨57002069237421773285277008, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨152207830275215075260000000, 0⟩, ⟨152207878157861355020000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk025_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk025_ledger : (compactLinkedCheck geometryD5Chunk025 priceD5Chunk025_scores priceD5Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk025) 18139852800000000 3310176852) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk025_checked : compactChargeCheck geometryD5Chunk025 priceD5Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk025_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk025) 18139852800000000 3310176852 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk025_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk026 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨73110448481355026010, 0⟩, ⟨73110539632496951628, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨205792289561447372398303470, 0⟩, ⟨205792546134927396900833316, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨243701494937850086700000000, 0⟩, ⟨243701798774989838760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk026_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk026_ledger : (compactLinkedCheck geometryD5Chunk026 priceD5Chunk026_scores priceD5Chunk026 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk026) 18139852800000000 5403638016) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk026_checked : compactChargeCheck geometryD5Chunk026 priceD5Chunk026 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk026_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk026_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk026) 18139852800000000 5403638016 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk026_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk027 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨80041928052878188100000000, 0⟩, ⟨80041993632199812220000000, 0⟩)
  | .score2 => (⟨17799656706719876940654762, 0⟩, ⟨17799671277533992664073276, 0⟩)
  | .score3 => (⟨26699449423458708092941590, 0⟩, ⟨26699471279652388593354978, 0⟩)
  | .score4 => (⟨51429728618142659125354940, 0⟩, ⟨51429767578721001533877014, 0⟩)
  | .residual1 => (⟨80098356280211752300000000, 0⟩, ⟨80098421848799350660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨53398906856753044207058410, 0⟩, ⟨53398950569146962066645022, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52493039256191728240000000, 0⟩, ⟨52493078495739671860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk027_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk027_ledger : (compactLinkedCheck geometryD5Chunk027 priceD5Chunk027_scores priceD5Chunk027 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk027) 18139852800000000 1096801596) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk027_checked : compactChargeCheck geometryD5Chunk027 priceD5Chunk027 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk027_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk027_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk027) 18139852800000000 1096801596 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk027_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk028 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 973086548271945880000000⟩, ⟨0, 973078729003204100000000⟩)
  | .score2 => (⟨998535449695800570989732, 0⟩, ⟨998537182147821700666632, 0⟩)
  | .score3 => (⟨3415665803552359781573938, 0⟩, ⟨3415668814538243130759322, 0⟩)
  | .score4 => (⟨12868101432421883263734374, 0⟩, ⟨12868107364264749726540892, 0⟩)
  | .residual1 => (⟨6532376609935244140000000, 0⟩, ⟨6532383084553935900000000, 0⟩)
  | .residual2 => (⟨436959026099914411884046, 0⟩, ⟨436959338518786488307118, 0⟩)
  | .residual3 => (⟨4427589654369249344333106, 0⟩, ⟨4427594055259939282683530, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16448426548931228260000000, 0⟩, ⟨16448432741741137580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk028_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨1, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk028_ledger : (compactLinkedCheck geometryD5Chunk028 priceD5Chunk028_scores priceD5Chunk028 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk028) 18139852800000000 367469304) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk028_checked : compactChargeCheck geometryD5Chunk028 priceD5Chunk028 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk028_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk028_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk028) 18139852800000000 367469304 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk028_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk029 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨41677826547689540090000000, 0⟩, ⟨41677834803788472740000000, 0⟩)
  | .score2 => (⟨19384963986235123902996538, 0⟩, ⟨19384969141816309756030012, 0⟩)
  | .score3 => (⟨11989616577854190730000000, 0⟩, ⟨11989617888854398340000000, 0⟩)
  | .score4 => (⟨23747429856831042367285186, 0⟩, ⟨23747438403071121359458988, 0⟩)
  | .residual1 => (⟨41677826547689540090000000, 0⟩, ⟨41677834803788472740000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨29688209969835349360000000, 0⟩, ⟨29688216914934074400000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24476592033135186580000000, 0⟩, ⟨24476599386794018820000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk029_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk029_ledger : (compactLinkedCheck geometryD5Chunk029 priceD5Chunk029_scores priceD5Chunk029 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk029) 18139852800000000 535632984) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk029_checked : compactChargeCheck geometryD5Chunk029 priceD5Chunk029 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk029_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk029_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk029) 18139852800000000 535632984 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk029_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk030 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨94309324769807181660000000, 0⟩, ⟨94309359289387919360000000, 0⟩)
  | .score2 => (⟨40405554739404582576262008, 0⟩, ⟨40405566708699928638813922, 0⟩)
  | .score3 => (⟨22297750805871150140000000, 0⟩, ⟨22297756814279324300000000, 0⟩)
  | .score4 => (⟨54861529659788985229414908, 0⟩, ⟨54861546384266969944080028, 0⟩)
  | .residual1 => (⟨97456570142524041740000000, 0⟩, ⟨97456602270297521000000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨76685084078400949720000000, 0⟩, ⟨76685110250053942060000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨46825342945084041900000000, 0⟩, ⟨46825356718930759300000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD5Chunk030_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨2, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk030_ledger : (compactLinkedCheck geometryD5Chunk030 priceD5Chunk030_scores priceD5Chunk030 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk030) 18139852800000000 1063189260) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk030_checked : compactChargeCheck geometryD5Chunk030 priceD5Chunk030 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk030_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD5Chunk030_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk030) 18139852800000000 1063189260 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk030_ledger).2

end Goldbach.DS6.Finite

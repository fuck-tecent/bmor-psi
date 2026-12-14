import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6Data225SampleSplit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock19 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk113 : List (CompactSampleData 7) := [
  ⟨⟨![4218, 4232, 4260, 4842, 4870, 4898, 5080], 9⟩, ⟨⟨34460000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34430000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component0_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component0_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component0 : compactSamplesD7Chunk113.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component1_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component1_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component1 : compactSamplesD7Chunk113.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component2_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component2_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component2 : compactSamplesD7Chunk113.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component3_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component3_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_component3 : compactSamplesD7Chunk113.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk113_checked : compactSamplesD7Chunk113.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk113_component0 compactSamplesD7Chunk113_component1 compactSamplesD7Chunk113_component2 compactSamplesD7Chunk113_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk114 : List (CompactSampleData 7) := [
  ⟨⟨![12647, 12929, 13070, 13352, 14904, 15100, 15198], 27⟩, ⟨⟨34410000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component0_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component0_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component0 : compactSamplesD7Chunk114.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component1_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component1_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component1 : compactSamplesD7Chunk114.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component2_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component2_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component2 : compactSamplesD7Chunk114.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component3_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component3_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_component3 : compactSamplesD7Chunk114.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk114_checked : compactSamplesD7Chunk114.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk114_component0 compactSamplesD7Chunk114_component1 compactSamplesD7Chunk114_component2 compactSamplesD7Chunk114_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk115 : List (CompactSampleData 7) := [
  ⟨⟨![5132, 5146, 5174, 5960, 5974, 6002, 6212], 11⟩, ⟨⟨34410000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component0_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component0_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component0 : compactSamplesD7Chunk115.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component1_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component1_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component1 : compactSamplesD7Chunk115.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component2_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component2_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component2 : compactSamplesD7Chunk115.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component3_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component3_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_component3 : compactSamplesD7Chunk115.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk115_checked : compactSamplesD7Chunk115.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk115_component0 compactSamplesD7Chunk115_component1 compactSamplesD7Chunk115_component2 compactSamplesD7Chunk115_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk116 : List (CompactSampleData 7) := [
  ⟨⟨![9441, 9487, 10369, 10415, 10438, 10484, 11366], 20⟩, ⟨⟨29480000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component0_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component0_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component0 : compactSamplesD7Chunk116.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component1_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component1_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component1 : compactSamplesD7Chunk116.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component2_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component2_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component2 : compactSamplesD7Chunk116.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component3_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component3_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_component3 : compactSamplesD7Chunk116.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk116_checked : compactSamplesD7Chunk116.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk116_component0 compactSamplesD7Chunk116_component1 compactSamplesD7Chunk116_component2 compactSamplesD7Chunk116_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk117 : List (CompactSampleData 7) := [
  ⟨⟨![9418, 9464, 10346, 10438, 10461, 10507, 11366], 20⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30604444432, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28893531910⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component0_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component0_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component0 : compactSamplesD7Chunk117.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component1_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component1_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component1 : compactSamplesD7Chunk117.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component2_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component2_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component2 : compactSamplesD7Chunk117.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component3_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component3_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_component3 : compactSamplesD7Chunk117.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk117_checked : compactSamplesD7Chunk117.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk117_component0 compactSamplesD7Chunk117_component1 compactSamplesD7Chunk117_component2 compactSamplesD7Chunk117_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk118 : List (CompactSampleData 7) := [
  ⟨⟨![8444, 8490, 9339, 9385, 9431, 9477, 10234], 18⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30635555544, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28889087466⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component0_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component0_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component0 : compactSamplesD7Chunk118.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component1_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component1_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component1 : compactSamplesD7Chunk118.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component2_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component2_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component2 : compactSamplesD7Chunk118.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component3_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component3_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_component3 : compactSamplesD7Chunk118.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk118_checked : compactSamplesD7Chunk118.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk118_component0 compactSamplesD7Chunk118_component1 compactSamplesD7Chunk118_component2 compactSamplesD7Chunk118_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk119 : List (CompactSampleData 7) := [
  ⟨⟨![8885, 8931, 9877, 9923, 9946, 10038, 10800], 19⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30666666656, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28884643022⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component0_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component0_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component0 : compactSamplesD7Chunk119.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component1_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component1_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component1 : compactSamplesD7Chunk119.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component2_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component2_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component2 : compactSamplesD7Chunk119.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component3_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component3_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_component3 : compactSamplesD7Chunk119.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk119_checked : compactSamplesD7Chunk119.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk119_component0 compactSamplesD7Chunk119_component1 compactSamplesD7Chunk119_component2 compactSamplesD7Chunk119_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk120 : List (CompactSampleData 7) := [
  ⟨⟨![7447, 7493, 8332, 8378, 8401, 8447, 9102], 16⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30697777768, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28880198578⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component0_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component0_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component0 : compactSamplesD7Chunk120.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component1_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component1_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component1 : compactSamplesD7Chunk120.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component2_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component2_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component2 : compactSamplesD7Chunk120.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component3_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component3_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_component3 : compactSamplesD7Chunk120.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk120_checked : compactSamplesD7Chunk120.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk120_component0 compactSamplesD7Chunk120_component1 compactSamplesD7Chunk120_component2 compactSamplesD7Chunk120_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk121 : List (CompactSampleData 7) := [
  ⟨⟨![8490, 8559, 9316, 9362, 9385, 9454, 10234], 18⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component0_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component0_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component0 : compactSamplesD7Chunk121.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component1_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component1_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component1 : compactSamplesD7Chunk121.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component2_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component2_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component2 : compactSamplesD7Chunk121.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component3_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component3_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_component3 : compactSamplesD7Chunk121.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk121_checked : compactSamplesD7Chunk121.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk121_component0 compactSamplesD7Chunk121_component1 compactSamplesD7Chunk121_component2 compactSamplesD7Chunk121_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk122 : List (CompactSampleData 7) := [
  ⟨⟨![8467, 8536, 9293, 9385, 9408, 9477, 10234], 18⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component0_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component0_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component0 : compactSamplesD7Chunk122.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component1_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component1_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component1 : compactSamplesD7Chunk122.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component2_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component2_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component2 : compactSamplesD7Chunk122.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component3_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component3_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_component3 : compactSamplesD7Chunk122.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk122_checked : compactSamplesD7Chunk122.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk122_component0 compactSamplesD7Chunk122_component1 compactSamplesD7Chunk122_component2 compactSamplesD7Chunk122_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk123 : List (CompactSampleData 7) := [
  ⟨⟨![7493, 7562, 8286, 8332, 8378, 8447, 9102], 16⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component0_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component0_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component0 : compactSamplesD7Chunk123.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component1_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component1_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component1 : compactSamplesD7Chunk123.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component2_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component2_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component2 : compactSamplesD7Chunk123.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component3_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component3_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_component3 : compactSamplesD7Chunk123.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk123_checked : compactSamplesD7Chunk123.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk123_component0 compactSamplesD7Chunk123_component1 compactSamplesD7Chunk123_component2 compactSamplesD7Chunk123_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk124 : List (CompactSampleData 7) := [
  ⟨⟨![7934, 8003, 8824, 8870, 8893, 9008, 9668], 17⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30706666656, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28879682706⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component0_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component0_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component0 : compactSamplesD7Chunk124.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component1_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component1_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component1 : compactSamplesD7Chunk124.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component2_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component2_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component2 : compactSamplesD7Chunk124.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component3_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component3_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_component3 : compactSamplesD7Chunk124.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk124_checked : compactSamplesD7Chunk124.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk124_component0 compactSamplesD7Chunk124_component1 compactSamplesD7Chunk124_component2 compactSamplesD7Chunk124_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk125 : List (CompactSampleData 7) := [
  ⟨⟨![7930, 8487, 8496, 8502, 9068, 9077, 9640], 17⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component0_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component0_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component0 : compactSamplesD7Chunk125.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component1_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component1_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component1 : compactSamplesD7Chunk125.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component2_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component2_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component2 : compactSamplesD7Chunk125.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component3_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component3_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_component3 : compactSamplesD7Chunk125.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk125_checked : compactSamplesD7Chunk125.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk125_component0 compactSamplesD7Chunk125_component1 compactSamplesD7Chunk125_component2 compactSamplesD7Chunk125_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk126 : List (CompactSampleData 7) := [
  ⟨⟨![7921, 8478, 8487, 8511, 9077, 9086, 9640], 17⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component0_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component0_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component0 : compactSamplesD7Chunk126.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component1_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component1_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component1 : compactSamplesD7Chunk126.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component2_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component2_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component2 : compactSamplesD7Chunk126.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component3_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component3_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_component3 : compactSamplesD7Chunk126.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk126_checked : compactSamplesD7Chunk126.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk126_component0 compactSamplesD7Chunk126_component1 compactSamplesD7Chunk126_component2 compactSamplesD7Chunk126_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk127 : List (CompactSampleData 7) := [
  ⟨⟨![7915, 8472, 8490, 8508, 9083, 9092, 9640], 17⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component0_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component0_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component0 : compactSamplesD7Chunk127.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component1_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component1_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component1 : compactSamplesD7Chunk127.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component2_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component2_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component2 : compactSamplesD7Chunk127.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component3_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component3_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_component3 : compactSamplesD7Chunk127.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk127_checked : compactSamplesD7Chunk127.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk127_component0 compactSamplesD7Chunk127_component1 compactSamplesD7Chunk127_component2 compactSamplesD7Chunk127_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk128 : List (CompactSampleData 7) := [
  ⟨⟨![11716, 12184, 12718, 12770, 13183, 13215, 14214], 25⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component0_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component0_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component0 : compactSamplesD7Chunk128.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component1_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component1_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component1 : compactSamplesD7Chunk128.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component2_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component2_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component2 : compactSamplesD7Chunk128.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component3_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component3_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_component3 : compactSamplesD7Chunk128.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk128_checked : compactSamplesD7Chunk128.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk128_component0 compactSamplesD7Chunk128_component1 compactSamplesD7Chunk128_component2 compactSamplesD7Chunk128_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk129 : List (CompactSampleData 7) := [
  ⟨⟨![11684, 12152, 12686, 12802, 13215, 13247, 14214], 25⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component0_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component0_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component0 : compactSamplesD7Chunk129.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component1_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component1_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component1 : compactSamplesD7Chunk129.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component2_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component2_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component2 : compactSamplesD7Chunk129.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component3_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component3_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_component3 : compactSamplesD7Chunk129.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk129_checked : compactSamplesD7Chunk129.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk129_component0 compactSamplesD7Chunk129_component1 compactSamplesD7Chunk129_component2 compactSamplesD7Chunk129_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk130 : List (CompactSampleData 7) := [
  ⟨⟨![10704, 11172, 11682, 11746, 12191, 12223, 13082], 23⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component0_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component0_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component0 : compactSamplesD7Chunk130.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component1_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component1_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component1 : compactSamplesD7Chunk130.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component2_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component2_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component2 : compactSamplesD7Chunk130.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component3_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component3_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_component3 : compactSamplesD7Chunk130.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk130_checked : compactSamplesD7Chunk130.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk130_component0 compactSamplesD7Chunk130_component1 compactSamplesD7Chunk130_component2 compactSamplesD7Chunk130_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk131 : List (CompactSampleData 7) := [
  ⟨⟨![7442, 7977, 7986, 8004, 8554, 8563, 9074], 16⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30706666656, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28879682706⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component0_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component0_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component0 : compactSamplesD7Chunk131.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component1_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component1_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component1 : compactSamplesD7Chunk131.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component2_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component2_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component2 : compactSamplesD7Chunk131.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component3_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component3_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_component3 : compactSamplesD7Chunk131.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk131_checked : compactSamplesD7Chunk131.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk131_component0 compactSamplesD7Chunk131_component1 compactSamplesD7Chunk131_component2 compactSamplesD7Chunk131_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk132 : List (CompactSampleData 7) := [
  ⟨⟨![15001, 15705, 16151, 16472, 16797, 16852, 18222], 32⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component0_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component0_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component0 : compactSamplesD7Chunk132.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component1_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component1_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component1 : compactSamplesD7Chunk132.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component2_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component2_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component2 : compactSamplesD7Chunk132.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component3_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component3_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_component3 : compactSamplesD7Chunk132.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk132_checked : compactSamplesD7Chunk132.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk132_component0 compactSamplesD7Chunk132_component1 compactSamplesD7Chunk132_component2 compactSamplesD7Chunk132_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk133 : List (CompactSampleData 7) := [
  ⟨⟨![14946, 15650, 16096, 16527, 16852, 16907, 18222], 32⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component0_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component0_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component0 : compactSamplesD7Chunk133.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component1_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component1_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component1 : compactSamplesD7Chunk133.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component2_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component2_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component2 : compactSamplesD7Chunk133.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component3_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component3_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_component3 : compactSamplesD7Chunk133.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk133_checked : compactSamplesD7Chunk133.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk133_component0 compactSamplesD7Chunk133_component1 compactSamplesD7Chunk133_component2 compactSamplesD7Chunk133_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk134 : List (CompactSampleData 7) := [
  ⟨⟨![13541, 14327, 14689, 14870, 15167, 15252, 16554], 29⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component0_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component0_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component0 : compactSamplesD7Chunk134.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component1_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component1_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component1 : compactSamplesD7Chunk134.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component2_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component2_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component2 : compactSamplesD7Chunk134.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component3_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component3_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_component3 : compactSamplesD7Chunk134.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk134_checked : compactSamplesD7Chunk134.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk134_component0 compactSamplesD7Chunk134_component1 compactSamplesD7Chunk134_component2 compactSamplesD7Chunk134_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk135 : List (CompactSampleData 7) := [
  ⟨⟨![7974, 7983, 7992, 7995, 8001, 8581, 9074], 16⟩, ⟨⟨29440000000, 29640000000⟩, ⟨30533333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28902936670⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component0_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component0_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component0 : compactSamplesD7Chunk135.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component1_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component1_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component1 : compactSamplesD7Chunk135.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component2_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component2_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component2 : compactSamplesD7Chunk135.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component3_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component3_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_component3 : compactSamplesD7Chunk135.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk135_checked : compactSamplesD7Chunk135.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk135_component0 compactSamplesD7Chunk135_component1 compactSamplesD7Chunk135_component2 compactSamplesD7Chunk135_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk136 : List (CompactSampleData 7) := [
  ⟨⟨![5970, 5979, 5988, 6009, 6015, 6429, 6810], 12⟩, ⟨⟨29480000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component0_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component0_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component0 : compactSamplesD7Chunk136.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component1_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component1_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component1 : compactSamplesD7Chunk136.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component2_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component2_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component2 : compactSamplesD7Chunk136.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component3_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component3_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_component3 : compactSamplesD7Chunk136.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk136_checked : compactSamplesD7Chunk136.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk136_component0 compactSamplesD7Chunk136_component1 compactSamplesD7Chunk136_component2 compactSamplesD7Chunk136_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk137 : List (CompactSampleData 7) := [
  ⟨⟨![5964, 5973, 5991, 6009, 6024, 6429, 6810], 12⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component0_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component0_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component0 : compactSamplesD7Chunk137.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component1_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component1_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component1 : compactSamplesD7Chunk137.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component2_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component2_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component2 : compactSamplesD7Chunk137.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component3_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component3_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_component3 : compactSamplesD7Chunk137.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk137_checked : compactSamplesD7Chunk137.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk137_component0 compactSamplesD7Chunk137_component1 compactSamplesD7Chunk137_component2 compactSamplesD7Chunk137_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk138 : List (CompactSampleData 7) := [
  ⟨⟨![15440, 15472, 16285, 16372, 16450, 17005, 18176], 32⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component0_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component0_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component0 : compactSamplesD7Chunk138.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component1_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component1_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component1 : compactSamplesD7Chunk138.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component2_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component2_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component2 : compactSamplesD7Chunk138.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component3_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component3_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_component3 : compactSamplesD7Chunk138.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk138_checked : compactSamplesD7Chunk138.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk138_component0 compactSamplesD7Chunk138_component1 compactSamplesD7Chunk138_component2 compactSamplesD7Chunk138_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk139 : List (CompactSampleData 7) := [
  ⟨⟨![9951, 9974, 10769, 10884, 10953, 11137, 11932], 21⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component0_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component0_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component0 : compactSamplesD7Chunk139.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component1_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component1_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component1 : compactSamplesD7Chunk139.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component2_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component2_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component2 : compactSamplesD7Chunk139.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component3_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component3_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_component3 : compactSamplesD7Chunk139.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk139_checked : compactSamplesD7Chunk139.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk139_component0 compactSamplesD7Chunk139_component1 compactSamplesD7Chunk139_component2 compactSamplesD7Chunk139_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk140 : List (CompactSampleData 7) := [
  ⟨⟨![8490, 8513, 9270, 9316, 9408, 9569, 10234], 18⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component0_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component0_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component0 : compactSamplesD7Chunk140.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component1_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component1_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component1 : compactSamplesD7Chunk140.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component2_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component2_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component2 : compactSamplesD7Chunk140.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component3_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component3_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_component3 : compactSamplesD7Chunk140.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk140_checked : compactSamplesD7Chunk140.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk140_component0 compactSamplesD7Chunk140_component1 compactSamplesD7Chunk140_component2 compactSamplesD7Chunk140_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk141 : List (CompactSampleData 7) := [
  ⟨⟨![7493, 7516, 8286, 8332, 8355, 8516, 9102], 16⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component0_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component0_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component0 : compactSamplesD7Chunk141.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component1_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component1_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component1 : compactSamplesD7Chunk141.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component2_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component2_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component2 : compactSamplesD7Chunk141.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component3_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component3_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_component3 : compactSamplesD7Chunk141.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk141_checked : compactSamplesD7Chunk141.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk141_component0 compactSamplesD7Chunk141_component1 compactSamplesD7Chunk141_component2 compactSamplesD7Chunk141_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk142 : List (CompactSampleData 7) := [
  ⟨⟨![13398, 13947, 13974, 14016, 14604, 14977, 15884], 28⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component0_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component0_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component0 : compactSamplesD7Chunk142.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component1_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component1_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component1 : compactSamplesD7Chunk142.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component2_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component2_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component2 : compactSamplesD7Chunk142.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component3_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component3_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_component3 : compactSamplesD7Chunk142.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk142_checked : compactSamplesD7Chunk142.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk142_component0 compactSamplesD7Chunk142_component1 compactSamplesD7Chunk142_component2 compactSamplesD7Chunk142_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk143 : List (CompactSampleData 7) := [
  ⟨⟨![8418, 8958, 8976, 9018, 9591, 9633, 10206], 18⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component0_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component0_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component0 : compactSamplesD7Chunk143.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component1_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component1_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component1 : compactSamplesD7Chunk143.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component2_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component2_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component2 : compactSamplesD7Chunk143.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component3_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component3_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_component3 : compactSamplesD7Chunk143.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk143_checked : compactSamplesD7Chunk143.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk143_component0 compactSamplesD7Chunk143_component1 compactSamplesD7Chunk143_component2 compactSamplesD7Chunk143_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk144 : List (CompactSampleData 7) := [
  ⟨⟨![7930, 8460, 8487, 8505, 9077, 9101, 9640], 17⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component0_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component0_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component0 : compactSamplesD7Chunk144.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component1_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component1_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component1 : compactSamplesD7Chunk144.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component2_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component2_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component2 : compactSamplesD7Chunk144.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component3_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component3_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_component3 : compactSamplesD7Chunk144.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk144_checked : compactSamplesD7Chunk144.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk144_component0 compactSamplesD7Chunk144_component1 compactSamplesD7Chunk144_component2 compactSamplesD7Chunk144_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk145 : List (CompactSampleData 7) := [
  ⟨⟨![16749, 17135, 17646, 17757, 18198, 18623, 19892], 35⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component0_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component0_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component0 : compactSamplesD7Chunk145.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component1_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component1_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component1 : compactSamplesD7Chunk145.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component2_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component2_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component2 : compactSamplesD7Chunk145.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component3_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component3_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_component3 : compactSamplesD7Chunk145.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk145_checked : compactSamplesD7Chunk145.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk145_component0 compactSamplesD7Chunk145_component1 compactSamplesD7Chunk145_component2 compactSamplesD7Chunk145_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk146 : List (CompactSampleData 7) := [
  ⟨⟨![12244, 12621, 13123, 13280, 13712, 13840, 14780], 26⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component0_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component0_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component0 : compactSamplesD7Chunk146.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component1_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component1_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component1 : compactSamplesD7Chunk146.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component2_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component2_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component2 : compactSamplesD7Chunk146.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component3_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component3_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_component3 : compactSamplesD7Chunk146.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk146_checked : compactSamplesD7Chunk146.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk146_component0 compactSamplesD7Chunk146_component1 compactSamplesD7Chunk146_component2 compactSamplesD7Chunk146_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk147 : List (CompactSampleData 7) := [
  ⟨⟨![10295, 10662, 11135, 11199, 11653, 11740, 12516], 22⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component0_pos : compactSamplesD7Chunk147.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component0_neg : compactSamplesD7Chunk147.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component0 : compactSamplesD7Chunk147.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk147_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk147_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component1_pos : compactSamplesD7Chunk147.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component1_neg : compactSamplesD7Chunk147.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component1 : compactSamplesD7Chunk147.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk147_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk147_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component2_pos : compactSamplesD7Chunk147.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component2_neg : compactSamplesD7Chunk147.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component2 : compactSamplesD7Chunk147.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk147_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk147_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component3_pos : compactSamplesD7Chunk147.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component3_neg : compactSamplesD7Chunk147.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_component3 : compactSamplesD7Chunk147.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk147_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk147_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk147_checked : compactSamplesD7Chunk147.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk147_component0 compactSamplesD7Chunk147_component1 compactSamplesD7Chunk147_component2 compactSamplesD7Chunk147_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk148 : List (CompactSampleData 7) := [
  ⟨⟨![6984, 7473, 7482, 7500, 8019, 8034, 8508], 15⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component0_pos : compactSamplesD7Chunk148.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component0_neg : compactSamplesD7Chunk148.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component0 : compactSamplesD7Chunk148.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk148_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk148_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component1_pos : compactSamplesD7Chunk148.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component1_neg : compactSamplesD7Chunk148.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component1 : compactSamplesD7Chunk148.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk148_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk148_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component2_pos : compactSamplesD7Chunk148.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component2_neg : compactSamplesD7Chunk148.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component2 : compactSamplesD7Chunk148.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk148_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk148_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component3_pos : compactSamplesD7Chunk148.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component3_neg : compactSamplesD7Chunk148.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_component3 : compactSamplesD7Chunk148.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk148_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk148_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk148_checked : compactSamplesD7Chunk148.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk148_component0 compactSamplesD7Chunk148_component1 compactSamplesD7Chunk148_component2 compactSamplesD7Chunk148_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk149 : List (CompactSampleData 7) := [
  ⟨⟨![17213, 17710, 18031, 18397, 18667, 19078, 20504], 36⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component0_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component0_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component0 : compactSamplesD7Chunk149.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component1_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component1_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component1 : compactSamplesD7Chunk149.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component2_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component2_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component2 : compactSamplesD7Chunk149.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component3_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component3_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_component3 : compactSamplesD7Chunk149.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk149_checked : compactSamplesD7Chunk149.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk149_component0 compactSamplesD7Chunk149_component1 compactSamplesD7Chunk149_component2 compactSamplesD7Chunk149_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk150 : List (CompactSampleData 7) := [
  ⟨⟨![13177, 13665, 13986, 14444, 14714, 14856, 15958], 28⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component0_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component0_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component0 : compactSamplesD7Chunk150.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component1_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component1_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component1 : compactSamplesD7Chunk150.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component2_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component2_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component2 : compactSamplesD7Chunk150.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component3_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component3_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_component3 : compactSamplesD7Chunk150.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk150_checked : compactSamplesD7Chunk150.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk150_component0 compactSamplesD7Chunk150_component1 compactSamplesD7Chunk150_component2 compactSamplesD7Chunk150_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk151 : List (CompactSampleData 7) := [
  ⟨⟨![12854, 13368, 13600, 13716, 13948, 14274, 15440], 27⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component0_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component0_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component0 : compactSamplesD7Chunk151.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component1_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component1_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component1 : compactSamplesD7Chunk151.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component2_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component2_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component2 : compactSamplesD7Chunk151.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component3_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component3_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_component3 : compactSamplesD7Chunk151.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk151_checked : compactSamplesD7Chunk151.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk151_component0 compactSamplesD7Chunk151_component1 compactSamplesD7Chunk151_component2 compactSamplesD7Chunk151_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk152 : List (CompactSampleData 7) := [
  ⟨⟨![25593, 26106, 26300, 26522, 27882, 28291, 30106], 53⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component0_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component0_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component0 : compactSamplesD7Chunk152.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component1_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component1_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component1 : compactSamplesD7Chunk152.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component2_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component2_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component2 : compactSamplesD7Chunk152.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component3_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component3_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_component3 : compactSamplesD7Chunk152.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk152_checked : compactSamplesD7Chunk152.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk152_component0 compactSamplesD7Chunk152_component1 compactSamplesD7Chunk152_component2 compactSamplesD7Chunk152_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk153 : List (CompactSampleData 7) := [
  ⟨⟨![19101, 19614, 19813, 20099, 21287, 21402, 22684], 40⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component0_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component0_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component0 : compactSamplesD7Chunk153.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component1_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component1_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component1 : compactSamplesD7Chunk153.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component2_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component2_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component2 : compactSamplesD7Chunk153.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component3_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component3_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_component3 : compactSamplesD7Chunk153.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk153_checked : compactSamplesD7Chunk153.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk153_component0 compactSamplesD7Chunk153_component1 compactSamplesD7Chunk153_component2 compactSamplesD7Chunk153_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk154 : List (CompactSampleData 7) := [
  ⟨⟨![13729, 14232, 14463, 14499, 15497, 15530, 16450], 29⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component0_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component0_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component0 : compactSamplesD7Chunk154.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component1_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component1_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component1 : compactSamplesD7Chunk154.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component2_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component2_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component2 : compactSamplesD7Chunk154.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component3_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component3_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_component3 : compactSamplesD7Chunk154.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk154_checked : compactSamplesD7Chunk154.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk154_component0 compactSamplesD7Chunk154_component1 compactSamplesD7Chunk154_component2 compactSamplesD7Chunk154_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk155 : List (CompactSampleData 7) := [
  ⟨⟨![25066, 25383, 26028, 26309, 27195, 27633, 29586], 52⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component0_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component0_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component0 : compactSamplesD7Chunk155.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component1_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component1_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component1 : compactSamplesD7Chunk155.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component2_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component2_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component2 : compactSamplesD7Chunk155.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component3_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component3_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_component3 : compactSamplesD7Chunk155.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk155_checked : compactSamplesD7Chunk155.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk155_component0 compactSamplesD7Chunk155_component1 compactSamplesD7Chunk155_component2 compactSamplesD7Chunk155_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk156 : List (CompactSampleData 7) := [
  ⟨⟨![20028, 20345, 20995, 21386, 22203, 22381, 23862], 42⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component0_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component0_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component0 : compactSamplesD7Chunk156.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component1_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component1_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component1 : compactSamplesD7Chunk156.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component2_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component2_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component2 : compactSamplesD7Chunk156.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component3_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component3_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_component3 : compactSamplesD7Chunk156.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk156_checked : compactSamplesD7Chunk156.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk156_component0 compactSamplesD7Chunk156_component1 compactSamplesD7Chunk156_component2 compactSamplesD7Chunk156_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk157 : List (CompactSampleData 7) := [
  ⟨⟨![14661, 14968, 15612, 15694, 16482, 16555, 17628], 31⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29500000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component0_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component0_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component0 : compactSamplesD7Chunk157.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component1_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component1_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component1 : compactSamplesD7Chunk157.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component2_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component2_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component2 : compactSamplesD7Chunk157.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component3_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component3_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_component3 : compactSamplesD7Chunk157.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk157_checked : compactSamplesD7Chunk157.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk157_component0 compactSamplesD7Chunk157_component1 compactSamplesD7Chunk157_component2 compactSamplesD7Chunk157_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk158 : List (CompactSampleData 7) := [
  ⟨⟨![7002, 7464, 7473, 7491, 8028, 8034, 8508], 15⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29490000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component0_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component0_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component0 : compactSamplesD7Chunk158.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component1_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component1_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component1 : compactSamplesD7Chunk158.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component2_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component2_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component2 : compactSamplesD7Chunk158.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component3_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component3_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_component3 : compactSamplesD7Chunk158.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk158_checked : compactSamplesD7Chunk158.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk158_component0 compactSamplesD7Chunk158_component1 compactSamplesD7Chunk158_component2 compactSamplesD7Chunk158_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk159 : List (CompactSampleData 7) := [
  ⟨⟨![20728, 21119, 21412, 21934, 22352, 22735, 24520], 43⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component0_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component0_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component0 : compactSamplesD7Chunk159.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component1_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component1_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component1 : compactSamplesD7Chunk159.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component2_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component2_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component2 : compactSamplesD7Chunk159.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component3_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component3_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_component3 : compactSamplesD7Chunk159.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk159_checked : compactSamplesD7Chunk159.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk159_component0 compactSamplesD7Chunk159_component1 compactSamplesD7Chunk159_component2 compactSamplesD7Chunk159_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk160 : List (CompactSampleData 7) := [
  ⟨⟨![15681, 16072, 16365, 17025, 17355, 17506, 18796], 33⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component0_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component0_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component0 : compactSamplesD7Chunk160.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component1_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component1_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component1 : compactSamplesD7Chunk160.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component2_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component2_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component2 : compactSamplesD7Chunk160.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component3_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component3_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_component3 : compactSamplesD7Chunk160.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk160_checked : compactSamplesD7Chunk160.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk160_component0 compactSamplesD7Chunk160_component1 compactSamplesD7Chunk160_component2 compactSamplesD7Chunk160_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk161 : List (CompactSampleData 7) := [
  ⟨⟨![12487, 12851, 13055, 13157, 13463, 13667, 14920], 26⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component0_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component0_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component0 : compactSamplesD7Chunk161.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component1_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component1_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component1 : compactSamplesD7Chunk161.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component2_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component2_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component2 : compactSamplesD7Chunk161.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component3_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component3_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_component3 : compactSamplesD7Chunk161.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk161_checked : compactSamplesD7Chunk161.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk161_component0 compactSamplesD7Chunk161_component1 compactSamplesD7Chunk161_component2 compactSamplesD7Chunk161_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk162 : List (CompactSampleData 7) := [
  ⟨⟨![29194, 29343, 29636, 30871, 31047, 31481, 34428], 60⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component0_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component0_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component0 : compactSamplesD7Chunk162.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component1_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component1_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component1 : compactSamplesD7Chunk162.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component2_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component2_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component2 : compactSamplesD7Chunk162.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component3_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component3_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_component3 : compactSamplesD7Chunk162.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk162_checked : compactSamplesD7Chunk162.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk162_component0 compactSamplesD7Chunk162_component1 compactSamplesD7Chunk162_component2 compactSamplesD7Chunk162_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk163 : List (CompactSampleData 7) := [
  ⟨⟨![20649, 20798, 21091, 22436, 22524, 22726, 24576], 43⟩, ⟨⟨29760000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29490000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component0_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component0_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component0 : compactSamplesD7Chunk163.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component1_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component1_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component1 : compactSamplesD7Chunk163.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component2_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component2_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component2 : compactSamplesD7Chunk163.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component3_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component3_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_component3 : compactSamplesD7Chunk163.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk163_checked : compactSamplesD7Chunk163.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk163_component0 compactSamplesD7Chunk163_component1 compactSamplesD7Chunk163_component2 compactSamplesD7Chunk163_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk164 : List (CompactSampleData 7) := [
  ⟨⟨![14621, 14781, 14985, 15291, 15393, 15597, 17332], 30⟩, ⟨⟨29760000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29500000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component0_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component0_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component0 : compactSamplesD7Chunk164.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component1_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component1_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component1 : compactSamplesD7Chunk164.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component2_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component2_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component2 : compactSamplesD7Chunk164.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component3_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component3_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_component3 : compactSamplesD7Chunk164.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk164_checked : compactSamplesD7Chunk164.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk164_component0 compactSamplesD7Chunk164_component1 compactSamplesD7Chunk164_component2 compactSamplesD7Chunk164_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk165 : List (CompactSampleData 7) := [
  ⟨⟨![13729, 13787, 14020, 14224, 14326, 14530, 16184], 28⟩, ⟨⟨29800000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29480000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component0_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component0_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component0 : compactSamplesD7Chunk165.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component1_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component1_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component1 : compactSamplesD7Chunk165.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component2_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component2_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component2 : compactSamplesD7Chunk165.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component3_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component3_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_component3 : compactSamplesD7Chunk165.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk165_checked : compactSamplesD7Chunk165.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk165_component0 compactSamplesD7Chunk165_component1 compactSamplesD7Chunk165_component2 compactSamplesD7Chunk165_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk166 : List (CompactSampleData 7) := [
  ⟨⟨![15863, 15921, 15950, 16154, 16256, 16460, 18596], 32⟩, ⟨⟨29840000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29460000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component0_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component0_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component0 : compactSamplesD7Chunk166.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component1_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component1_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component1 : compactSamplesD7Chunk166.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component2_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component2_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component2 : compactSamplesD7Chunk166.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component3_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component3_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_component3 : compactSamplesD7Chunk166.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk166_checked : compactSamplesD7Chunk166.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk166_component0 compactSamplesD7Chunk166_component1 compactSamplesD7Chunk166_component2 compactSamplesD7Chunk166_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk167 : List (CompactSampleData 7) := [
  ⟨⟨![15768, 15814, 15860, 15900, 15980, 17674, 18204], 32⟩, ⟨⟨29390000000, 29640000000⟩, ⟨30533333320, 30955555450⟩, ⟨29760000000, 29710000000⟩, ⟨29760000000, 28902936670⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component0_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component0_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component0 : compactSamplesD7Chunk167.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component1_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component1_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component1 : compactSamplesD7Chunk167.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component2_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component2_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component2 : compactSamplesD7Chunk167.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component3_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component3_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_component3 : compactSamplesD7Chunk167.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk167_checked : compactSamplesD7Chunk167.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk167_component0 compactSamplesD7Chunk167_component1 compactSamplesD7Chunk167_component2 compactSamplesD7Chunk167_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk168 : List (CompactSampleData 7) := [
  ⟨⟨![13727, 13773, 13819, 13988, 14068, 15448, 15977], 28⟩, ⟨⟨29430000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29690000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component0_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component0_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component0 : compactSamplesD7Chunk168.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component1_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component1_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component1 : compactSamplesD7Chunk168.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component2_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component2_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component2 : compactSamplesD7Chunk168.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component3_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component3_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_component3 : compactSamplesD7Chunk168.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk168_checked : compactSamplesD7Chunk168.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk168_component0 compactSamplesD7Chunk168_component1 compactSamplesD7Chunk168_component2 compactSamplesD7Chunk168_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk169 : List (CompactSampleData 7) := [
  ⟨⟨![7256, 7293, 7330, 7552, 7626, 8416, 8527], 15⟩, ⟨⟨29470000000, 29640000000⟩, ⟨30604444432, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28893531910⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component0_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component0_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component0 : compactSamplesD7Chunk169.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component1_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component1_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component1 : compactSamplesD7Chunk169.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component2_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component2_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component2 : compactSamplesD7Chunk169.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component3_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component3_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_component3 : compactSamplesD7Chunk169.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk169_checked : compactSamplesD7Chunk169.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk169_component0 compactSamplesD7Chunk169_component1 compactSamplesD7Chunk169_component2 compactSamplesD7Chunk169_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk170 : List (CompactSampleData 7) := [
  ⟨⟨![15614, 15660, 15826, 15955, 16155, 17675, 18315], 32⟩, ⟨⟨29470000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29670000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component0_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component0_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component0 : compactSamplesD7Chunk170.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component1_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component1_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component1 : compactSamplesD7Chunk170.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component2_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component2_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component2 : compactSamplesD7Chunk170.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component3_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component3_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_component3 : compactSamplesD7Chunk170.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk170_checked : compactSamplesD7Chunk170.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk170_component0 compactSamplesD7Chunk170_component1 compactSamplesD7Chunk170_component2 compactSamplesD7Chunk170_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk171 : List (CompactSampleData 7) := [
  ⟨⟨![9149, 9186, 9334, 9519, 9704, 10643, 10865], 19⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component0_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component0_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component0 : compactSamplesD7Chunk171.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component1_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component1_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component1 : compactSamplesD7Chunk171.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component2_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component2_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component2 : compactSamplesD7Chunk171.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component3_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component3_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_component3 : compactSamplesD7Chunk171.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk171_checked : compactSamplesD7Chunk171.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk171_component0 compactSamplesD7Chunk171_component1 compactSamplesD7Chunk171_component2 compactSamplesD7Chunk171_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk172 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7404, 7478, 7700, 8453, 8564], 15⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component0_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component0_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component0 : compactSamplesD7Chunk172.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component1_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component1_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component1 : compactSamplesD7Chunk172.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component2_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component2_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component2 : compactSamplesD7Chunk172.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component3_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component3_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_component3 : compactSamplesD7Chunk172.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk172_checked : compactSamplesD7Chunk172.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk172_component0 compactSamplesD7Chunk172_component1 compactSamplesD7Chunk172_component2 compactSamplesD7Chunk172_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk173 : List (CompactSampleData 7) := [
  ⟨⟨![18846, 18915, 19490, 19642, 19808, 21339, 22360], 39⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component0_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component0_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component0 : compactSamplesD7Chunk173.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component1_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component1_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component1 : compactSamplesD7Chunk173.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component2_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component2_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component2 : compactSamplesD7Chunk173.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component3_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component3_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_component3 : compactSamplesD7Chunk173.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk173_checked : compactSamplesD7Chunk173.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk173_component0 compactSamplesD7Chunk173_component1 compactSamplesD7Chunk173_component2 compactSamplesD7Chunk173_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk174 : List (CompactSampleData 7) := [
  ⟨⟨![13343, 13403, 13988, 14242, 14399, 15383, 16042], 28⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component0_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component0_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component0 : compactSamplesD7Chunk174.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component1_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component1_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component1 : compactSamplesD7Chunk174.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component2_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component2_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component2 : compactSamplesD7Chunk174.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component3_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component3_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_component3 : compactSamplesD7Chunk174.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk174_checked : compactSamplesD7Chunk174.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk174_component0 compactSamplesD7Chunk174_component1 compactSamplesD7Chunk174_component2 compactSamplesD7Chunk174_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk175 : List (CompactSampleData 7) := [
  ⟨⟨![11353, 11413, 12081, 12201, 12418, 13193, 13741], 24⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component0_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component0_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component0 : compactSamplesD7Chunk175.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component1_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component1_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component1 : compactSamplesD7Chunk175.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component2_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component2_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component2 : compactSamplesD7Chunk175.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component3_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component3_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_component3 : compactSamplesD7Chunk175.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk175_checked : compactSamplesD7Chunk175.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk175_component0 compactSamplesD7Chunk175_component1 compactSamplesD7Chunk175_component2 compactSamplesD7Chunk175_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk176 : List (CompactSampleData 7) := [
  ⟨⟨![9340, 9400, 10197, 10317, 10377, 10966, 11403], 20⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component0_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component0_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component0 : compactSamplesD7Chunk176.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component1_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component1_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component1 : compactSamplesD7Chunk176.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component2_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component2_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component2 : compactSamplesD7Chunk176.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component3_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component3_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_component3 : compactSamplesD7Chunk176.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk176_checked : compactSamplesD7Chunk176.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk176_component0 compactSamplesD7Chunk176_component1 compactSamplesD7Chunk176_component2 compactSamplesD7Chunk176_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk177 : List (CompactSampleData 7) := [
  ⟨⟨![19257, 19647, 19776, 19923, 20473, 21989, 22935], 40⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component0_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component0_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component0 : compactSamplesD7Chunk177.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component1_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component1_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component1 : compactSamplesD7Chunk177.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component2_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component2_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component2 : compactSamplesD7Chunk177.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component3_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component3_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_component3 : compactSamplesD7Chunk177.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk177_checked : compactSamplesD7Chunk177.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk177_component0 compactSamplesD7Chunk177_component1 compactSamplesD7Chunk177_component2 compactSamplesD7Chunk177_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk178 : List (CompactSampleData 7) := [
  ⟨⟨![14249, 14658, 14778, 14999, 15562, 16571, 17183], 30⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component0_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component0_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component0 : compactSamplesD7Chunk178.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component1_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component1_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component1 : compactSamplesD7Chunk178.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component2_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component2_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component2 : compactSamplesD7Chunk178.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component3_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component3_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_component3 : compactSamplesD7Chunk178.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk178_checked : compactSamplesD7Chunk178.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk178_component0 compactSamplesD7Chunk178_component1 compactSamplesD7Chunk178_component2 compactSamplesD7Chunk178_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk179 : List (CompactSampleData 7) := [
  ⟨⟨![12264, 12691, 12857, 12949, 13576, 14381, 14882], 26⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component0_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component0_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component0 : compactSamplesD7Chunk179.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component1_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component1_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component1 : compactSamplesD7Chunk179.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component2_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component2_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component2 : compactSamplesD7Chunk179.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component3_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component3_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_component3 : compactSamplesD7Chunk179.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk179_checked : compactSamplesD7Chunk179.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk179_component0 compactSamplesD7Chunk179_component1 compactSamplesD7Chunk179_component2 compactSamplesD7Chunk179_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk180 : List (CompactSampleData 7) := [
  ⟨⟨![21068, 21453, 21912, 22082, 22564, 24039, 25282], 44⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component0_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component0_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component0 : compactSamplesD7Chunk180.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component1_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component1_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component1 : compactSamplesD7Chunk180.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component2_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component2_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component2 : compactSamplesD7Chunk180.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component3_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component3_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_component3 : compactSamplesD7Chunk180.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk180_checked : compactSamplesD7Chunk180.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk180_component0 compactSamplesD7Chunk180_component1 compactSamplesD7Chunk180_component2 compactSamplesD7Chunk180_component3

end Goldbach.DS6.Finite

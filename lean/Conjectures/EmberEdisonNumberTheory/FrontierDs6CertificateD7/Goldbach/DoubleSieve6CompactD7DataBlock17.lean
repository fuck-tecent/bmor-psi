import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6Data225SampleSplit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock17 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk243 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6718, 6829, 6940, 7088, 7998, 8220], 14⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component0_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component0_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component0 : compactSamplesD7Chunk243.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component1_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component1_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component1 : compactSamplesD7Chunk243.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component2_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component2_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component2 : compactSamplesD7Chunk243.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component3_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component3_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_component3 : compactSamplesD7Chunk243.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk243_checked : compactSamplesD7Chunk243.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk243_component0 compactSamplesD7Chunk243_component1 compactSamplesD7Chunk243_component2 compactSamplesD7Chunk243_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk244 : List (CompactSampleData 7) := [
  ⟨⟨![6106, 6217, 6365, 6439, 6624, 7432, 7617], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component0_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component0_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component0 : compactSamplesD7Chunk244.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component1_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component1_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component1 : compactSamplesD7Chunk244.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component2_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component2_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component2 : compactSamplesD7Chunk244.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component3_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component3_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_component3 : compactSamplesD7Chunk244.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk244_checked : compactSamplesD7Chunk244.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk244_component0 compactSamplesD7Chunk244_component1 compactSamplesD7Chunk244_component2 compactSamplesD7Chunk244_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk245 : List (CompactSampleData 7) := [
  ⟨⟨![6106, 6291, 6328, 6402, 6735, 7432, 7506], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component0_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component0_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component0 : compactSamplesD7Chunk245.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component1_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component1_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component1 : compactSamplesD7Chunk245.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component2_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component2_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component2 : compactSamplesD7Chunk245.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component3_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component3_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_component3 : compactSamplesD7Chunk245.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk245_checked : compactSamplesD7Chunk245.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk245_component0 compactSamplesD7Chunk245_component1 compactSamplesD7Chunk245_component2 compactSamplesD7Chunk245_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk246 : List (CompactSampleData 7) := [
  ⟨⟨![6143, 6291, 6328, 6402, 6476, 7432, 7728], 13⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component0_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component0_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component0 : compactSamplesD7Chunk246.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component1_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component1_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component1 : compactSamplesD7Chunk246.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component2_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component2_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component2 : compactSamplesD7Chunk246.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component3_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component3_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_component3 : compactSamplesD7Chunk246.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk246_checked : compactSamplesD7Chunk246.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk246_component0 compactSamplesD7Chunk246_component1 compactSamplesD7Chunk246_component2 compactSamplesD7Chunk246_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk247 : List (CompactSampleData 7) := [
  ⟨⟨![5141, 5289, 5326, 5474, 5548, 6300, 6522], 11⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component0_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component0_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component0 : compactSamplesD7Chunk247.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component1_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component1_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component1 : compactSamplesD7Chunk247.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component2_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component2_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component2 : compactSamplesD7Chunk247.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component3_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component3_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_component3 : compactSamplesD7Chunk247.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk247_checked : compactSamplesD7Chunk247.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk247_component0 compactSamplesD7Chunk247_component1 compactSamplesD7Chunk247_component2 compactSamplesD7Chunk247_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk248 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6792, 6829, 6866, 6940, 7998, 8405], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component0_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component0_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component0 : compactSamplesD7Chunk248.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component1_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component1_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component1 : compactSamplesD7Chunk248.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component2_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component2_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component2 : compactSamplesD7Chunk248.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component3_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component3_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_component3 : compactSamplesD7Chunk248.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk248_checked : compactSamplesD7Chunk248.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk248_component0 compactSamplesD7Chunk248_component1 compactSamplesD7Chunk248_component2 compactSamplesD7Chunk248_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk249 : List (CompactSampleData 7) := [
  ⟨⟨![13900, 13974, 14085, 14196, 14677, 16488, 17080], 29⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component0_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component0_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component0 : compactSamplesD7Chunk249.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component1_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component1_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component1 : compactSamplesD7Chunk249.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component2_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component2_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component2 : compactSamplesD7Chunk249.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component3_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component3_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_component3 : compactSamplesD7Chunk249.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk249_checked : compactSamplesD7Chunk249.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk249_component0 compactSamplesD7Chunk249_component1 compactSamplesD7Chunk249_component2 compactSamplesD7Chunk249_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk250 : List (CompactSampleData 7) := [
  ⟨⟨![11933, 12007, 12118, 12303, 12747, 14224, 14668], 25⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component0_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component0_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component0 : compactSamplesD7Chunk250.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component1_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component1_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component1 : compactSamplesD7Chunk250.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component2_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component2_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component2 : compactSamplesD7Chunk250.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component3_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component3_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_component3 : compactSamplesD7Chunk250.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk250_checked : compactSamplesD7Chunk250.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk250_component0 compactSamplesD7Chunk250_component1 compactSamplesD7Chunk250_component2 compactSamplesD7Chunk250_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk251 : List (CompactSampleData 7) := [
  ⟨⟨![9038, 9112, 9260, 9334, 9741, 10828, 11087], 19⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component0_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component0_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component0 : compactSamplesD7Chunk251.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component1_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component1_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component1 : compactSamplesD7Chunk251.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component2_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component2_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component2 : compactSamplesD7Chunk251.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component3_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component3_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_component3 : compactSamplesD7Chunk251.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk251_checked : compactSamplesD7Chunk251.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk251_component0 compactSamplesD7Chunk251_component1 compactSamplesD7Chunk251_component2 compactSamplesD7Chunk251_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk252 : List (CompactSampleData 7) := [
  ⟨⟨![11933, 12007, 12155, 12266, 12599, 14224, 14816], 25⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component0_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component0_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component0 : compactSamplesD7Chunk252.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component1_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component1_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component1 : compactSamplesD7Chunk252.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component2_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component2_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component2 : compactSamplesD7Chunk252.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component3_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component3_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_component3 : compactSamplesD7Chunk252.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk252_checked : compactSamplesD7Chunk252.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk252_component0 compactSamplesD7Chunk252_component1 compactSamplesD7Chunk252_component2 compactSamplesD7Chunk252_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk253 : List (CompactSampleData 7) := [
  ⟨⟨![9966, 10040, 10188, 10373, 10669, 11960, 12404], 21⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component0_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component0_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component0 : compactSamplesD7Chunk253.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component1_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component1_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component1 : compactSamplesD7Chunk253.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component2_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component2_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component2 : compactSamplesD7Chunk253.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component3_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component3_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_component3 : compactSamplesD7Chunk253.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk253_checked : compactSamplesD7Chunk253.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk253_component0 compactSamplesD7Chunk253_component1 compactSamplesD7Chunk253_component2 compactSamplesD7Chunk253_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk254 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7145, 7330, 7404, 7663, 8564, 8823], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component0_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component0_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component0 : compactSamplesD7Chunk254.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component1_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component1_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component1 : compactSamplesD7Chunk254.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component2_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component2_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component2 : compactSamplesD7Chunk254.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component3_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component3_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_component3 : compactSamplesD7Chunk254.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk254_checked : compactSamplesD7Chunk254.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk254_component0 compactSamplesD7Chunk254_component1 compactSamplesD7Chunk254_component2 compactSamplesD7Chunk254_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk255 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6755, 6792, 6866, 7273, 7998, 8109], 14⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component0_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component0_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component0 : compactSamplesD7Chunk255.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component1_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component1_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component1 : compactSamplesD7Chunk255.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component2_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component2_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component2 : compactSamplesD7Chunk255.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component3_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component3_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_component3 : compactSamplesD7Chunk255.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk255_checked : compactSamplesD7Chunk255.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk255_component0 compactSamplesD7Chunk255_component1 compactSamplesD7Chunk255_component2 compactSamplesD7Chunk255_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk256 : List (CompactSampleData 7) := [
  ⟨⟨![9038, 9149, 9186, 9334, 9519, 10828, 11346], 19⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component0_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component0_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component0 : compactSamplesD7Chunk256.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component1_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component1_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component1 : compactSamplesD7Chunk256.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component2_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component2_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component2 : compactSamplesD7Chunk256.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component3_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component3_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_component3 : compactSamplesD7Chunk256.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk256_checked : compactSamplesD7Chunk256.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk256_component0 compactSamplesD7Chunk256_component1 compactSamplesD7Chunk256_component2 compactSamplesD7Chunk256_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk257 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7441, 7589, 8564, 8934], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component0_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component0_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component0 : compactSamplesD7Chunk257.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component1_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component1_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component1 : compactSamplesD7Chunk257.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component2_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component2_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component2 : compactSamplesD7Chunk257.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component3_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component3_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_component3 : compactSamplesD7Chunk257.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk257_checked : compactSamplesD7Chunk257.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk257_component0 compactSamplesD7Chunk257_component1 compactSamplesD7Chunk257_component2 compactSamplesD7Chunk257_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk258 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7256, 7293, 7330, 7441, 8564, 9045], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component0_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component0_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component0 : compactSamplesD7Chunk258.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component1_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component1_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component1 : compactSamplesD7Chunk258.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component2_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component2_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component2 : compactSamplesD7Chunk258.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component3_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component3_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_component3 : compactSamplesD7Chunk258.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk258_checked : compactSamplesD7Chunk258.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk258_component0 compactSamplesD7Chunk258_component1 compactSamplesD7Chunk258_component2 compactSamplesD7Chunk258_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk025 : List (CompactSampleData 7) := [
  ⟨⟨![12795, 13084, 13874, 14008, 14120, 14409, 14910], 27⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component0_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component0_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component0 : compactSamplesD7Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component1_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component1_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component1 : compactSamplesD7Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component2_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component2_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component2 : compactSamplesD7Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component3_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component3_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_component3 : compactSamplesD7Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk025_checked : compactSamplesD7Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk025_component0 compactSamplesD7Chunk025_component1 compactSamplesD7Chunk025_component2 compactSamplesD7Chunk025_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk026 : List (CompactSampleData 7) := [
  ⟨⟨![14142, 14431, 15472, 15606, 15673, 16096, 16580], 30⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component0_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component0_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component0 : compactSamplesD7Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component1_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component1_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component1 : compactSamplesD7Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component2_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component2_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component2 : compactSamplesD7Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component3_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component3_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_component3 : compactSamplesD7Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk026_checked : compactSamplesD7Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk026_component0 compactSamplesD7Chunk026_component1 compactSamplesD7Chunk026_component2 compactSamplesD7Chunk026_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk259 : List (CompactSampleData 7) := [
  ⟨⟨![6180, 6254, 6291, 6365, 6809, 7432, 7469], 13⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component0_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component0_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component0 : compactSamplesD7Chunk259.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component1_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component1_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component1 : compactSamplesD7Chunk259.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component2_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component2_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component2 : compactSamplesD7Chunk259.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component3_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component3_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_component3 : compactSamplesD7Chunk259.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk259_checked : compactSamplesD7Chunk259.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk259_component0 compactSamplesD7Chunk259_component1 compactSamplesD7Chunk259_component2 compactSamplesD7Chunk259_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk260 : List (CompactSampleData 7) := [
  ⟨⟨![11469, 11506, 11543, 11839, 11950, 13658, 14435], 24⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component0_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component0_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component0 : compactSamplesD7Chunk260.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component1_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component1_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component1 : compactSamplesD7Chunk260.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component2_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component2_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component2 : compactSamplesD7Chunk260.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component3_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component3_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_component3 : compactSamplesD7Chunk260.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk260_checked : compactSamplesD7Chunk260.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk260_component0 compactSamplesD7Chunk260_component1 compactSamplesD7Chunk260_component2 compactSamplesD7Chunk260_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk261 : List (CompactSampleData 7) := [
  ⟨⟨![7108, 7145, 7182, 7478, 7552, 8564, 8971], 15⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component0_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component0_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component0 : compactSamplesD7Chunk261.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component1_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component1_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component1 : compactSamplesD7Chunk261.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component2_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component2_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component2 : compactSamplesD7Chunk261.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component3_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component3_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_component3 : compactSamplesD7Chunk261.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk261_checked : compactSamplesD7Chunk261.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk261_component0 compactSamplesD7Chunk261_component1 compactSamplesD7Chunk261_component2 compactSamplesD7Chunk261_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk262 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8184, 8221, 8332, 8369, 9696, 10325], 17⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component0_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component0_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component0 : compactSamplesD7Chunk262.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component1_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component1_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component1 : compactSamplesD7Chunk262.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component2_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component2_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component2 : compactSamplesD7Chunk262.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component3_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component3_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_component3 : compactSamplesD7Chunk262.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk262_checked : compactSamplesD7Chunk262.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk262_component0 compactSamplesD7Chunk262_component1 compactSamplesD7Chunk262_component2 compactSamplesD7Chunk262_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk263 : List (CompactSampleData 7) := [
  ⟨⟨![8574, 8648, 8722, 8796, 8833, 10262, 10965], 18⟩, ⟨⟨24950000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24620000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component0_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component0_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component0 : compactSamplesD7Chunk263.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component1_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component1_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component1 : compactSamplesD7Chunk263.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component2_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component2_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component2 : compactSamplesD7Chunk263.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component3_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component3_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_component3 : compactSamplesD7Chunk263.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk263_checked : compactSamplesD7Chunk263.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk263_component0 compactSamplesD7Chunk263_component1 compactSamplesD7Chunk263_component2 compactSamplesD7Chunk263_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk264 : List (CompactSampleData 7) := [
  ⟨⟨![9075, 9149, 9186, 9260, 9297, 10828, 11605], 19⟩, ⟨⟨24990000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24600000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component0_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component0_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component0 : compactSamplesD7Chunk264.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component1_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component1_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component1 : compactSamplesD7Chunk264.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component2_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component2_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component2 : compactSamplesD7Chunk264.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component3_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component3_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_component3 : compactSamplesD7Chunk264.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk264_checked : compactSamplesD7Chunk264.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk264_component0 compactSamplesD7Chunk264_component1 compactSamplesD7Chunk264_component2 compactSamplesD7Chunk264_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk265 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8147, 8184, 8258, 8665, 9696, 10177], 17⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component0_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component0_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component0 : compactSamplesD7Chunk265.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component1_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component1_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component1 : compactSamplesD7Chunk265.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component2_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component2_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component2 : compactSamplesD7Chunk265.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component3_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component3_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_component3 : compactSamplesD7Chunk265.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk265_checked : compactSamplesD7Chunk265.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk265_component0 compactSamplesD7Chunk265_component1 compactSamplesD7Chunk265_component2 compactSamplesD7Chunk265_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk266 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7683, 7831, 8201, 9130, 9537], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component0_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component0_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component0 : compactSamplesD7Chunk266.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component1_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component1_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component1 : compactSamplesD7Chunk266.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component2_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component2_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component2 : compactSamplesD7Chunk266.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component3_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component3_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_component3 : compactSamplesD7Chunk266.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk266_checked : compactSamplesD7Chunk266.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk266_component0 compactSamplesD7Chunk266_component1 compactSamplesD7Chunk266_component2 compactSamplesD7Chunk266_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk267 : List (CompactSampleData 7) := [
  ⟨⟨![5642, 5716, 5790, 5864, 6197, 6866, 7125], 12⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component0_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component0_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component0 : compactSamplesD7Chunk267.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component1_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component1_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component1 : compactSamplesD7Chunk267.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component2_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component2_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component2 : compactSamplesD7Chunk267.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component3_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component3_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_component3 : compactSamplesD7Chunk267.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk267_checked : compactSamplesD7Chunk267.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk267_component0 compactSamplesD7Chunk267_component1 compactSamplesD7Chunk267_component2 compactSamplesD7Chunk267_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk268 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7720, 7794, 8127, 9130, 9611], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component0_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component0_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component0 : compactSamplesD7Chunk268.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component1_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component1_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component1 : compactSamplesD7Chunk268.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component2_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component2_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component2 : compactSamplesD7Chunk268.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component3_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component3_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_component3 : compactSamplesD7Chunk268.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk268_checked : compactSamplesD7Chunk268.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk268_component0 compactSamplesD7Chunk268_component1 compactSamplesD7Chunk268_component2 compactSamplesD7Chunk268_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk269 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7145, 7219, 7367, 7663, 8564, 8971], 15⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component0_pos : compactSamplesD7Chunk269.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component0_neg : compactSamplesD7Chunk269.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component0 : compactSamplesD7Chunk269.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk269_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk269_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component1_pos : compactSamplesD7Chunk269.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component1_neg : compactSamplesD7Chunk269.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component1 : compactSamplesD7Chunk269.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk269_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk269_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component2_pos : compactSamplesD7Chunk269.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component2_neg : compactSamplesD7Chunk269.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component2 : compactSamplesD7Chunk269.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk269_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk269_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component3_pos : compactSamplesD7Chunk269.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component3_neg : compactSamplesD7Chunk269.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_component3 : compactSamplesD7Chunk269.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk269_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk269_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk269_checked : compactSamplesD7Chunk269.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk269_component0 compactSamplesD7Chunk269_component1 compactSamplesD7Chunk269_component2 compactSamplesD7Chunk269_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk270 : List (CompactSampleData 7) := [
  ⟨⟨![5141, 5215, 5326, 5400, 5659, 6300, 6559], 11⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component0_pos : compactSamplesD7Chunk270.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component0_neg : compactSamplesD7Chunk270.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component0 : compactSamplesD7Chunk270.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk270_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk270_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component1_pos : compactSamplesD7Chunk270.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component1_neg : compactSamplesD7Chunk270.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component1 : compactSamplesD7Chunk270.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk270_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk270_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component2_pos : compactSamplesD7Chunk270.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component2_neg : compactSamplesD7Chunk270.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component2 : compactSamplesD7Chunk270.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk270_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk270_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component3_pos : compactSamplesD7Chunk270.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component3_neg : compactSamplesD7Chunk270.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_component3 : compactSamplesD7Chunk270.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk270_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk270_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk270_checked : compactSamplesD7Chunk270.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk270_component0 compactSamplesD7Chunk270_component1 compactSamplesD7Chunk270_component2 compactSamplesD7Chunk270_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk271 : List (CompactSampleData 7) := [
  ⟨⟨![5605, 5753, 5790, 5864, 6271, 6866, 7051], 12⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component0_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component0_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component0 : compactSamplesD7Chunk271.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component1_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component1_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component1 : compactSamplesD7Chunk271.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component2_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component2_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component2 : compactSamplesD7Chunk271.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component3_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component3_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_component3 : compactSamplesD7Chunk271.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk271_checked : compactSamplesD7Chunk271.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk271_component0 compactSamplesD7Chunk271_component1 compactSamplesD7Chunk271_component2 compactSamplesD7Chunk271_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk272 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7330, 7589, 8564, 9045], 15⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component0_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component0_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component0 : compactSamplesD7Chunk272.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component1_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component1_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component1 : compactSamplesD7Chunk272.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component2_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component2_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component2 : compactSamplesD7Chunk272.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component3_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component3_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_component3 : compactSamplesD7Chunk272.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk272_checked : compactSamplesD7Chunk272.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk272_component0 compactSamplesD7Chunk272_component1 compactSamplesD7Chunk272_component2 compactSamplesD7Chunk272_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk273 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6681, 6718, 6903, 7125, 7998, 8405], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component0_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component0_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component0 : compactSamplesD7Chunk273.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component1_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component1_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component1 : compactSamplesD7Chunk273.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component2_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component2_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component2 : compactSamplesD7Chunk273.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component3_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component3_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_component3 : compactSamplesD7Chunk273.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk273_checked : compactSamplesD7Chunk273.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk273_component0 compactSamplesD7Chunk273_component1 compactSamplesD7Chunk273_component2 compactSamplesD7Chunk273_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk274 : List (CompactSampleData 7) := [
  ⟨⟨![6069, 6254, 6291, 6328, 6513, 7432, 7913], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component0_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component0_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component0 : compactSamplesD7Chunk274.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component1_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component1_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component1 : compactSamplesD7Chunk274.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component2_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component2_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component2 : compactSamplesD7Chunk274.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component3_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component3_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_component3 : compactSamplesD7Chunk274.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk274_checked : compactSamplesD7Chunk274.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk274_component0 compactSamplesD7Chunk274_component1 compactSamplesD7Chunk274_component2 compactSamplesD7Chunk274_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk275 : List (CompactSampleData 7) := [
  ⟨⟨![5178, 5252, 5289, 5363, 5807, 6300, 6411], 11⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component0_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component0_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component0 : compactSamplesD7Chunk275.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component1_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component1_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component1 : compactSamplesD7Chunk275.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component2_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component2_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component2 : compactSamplesD7Chunk275.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component3_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component3_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_component3 : compactSamplesD7Chunk275.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk275_checked : compactSamplesD7Chunk275.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk275_component0 compactSamplesD7Chunk275_component1 compactSamplesD7Chunk275_component2 compactSamplesD7Chunk275_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk276 : List (CompactSampleData 7) := [
  ⟨⟨![9502, 9539, 9576, 9835, 10020, 11394, 12134], 20⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component0_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component0_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component0 : compactSamplesD7Chunk276.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component1_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component1_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component1 : compactSamplesD7Chunk276.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component2_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component2_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component2 : compactSamplesD7Chunk276.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component3_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component3_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_component3 : compactSamplesD7Chunk276.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk276_checked : compactSamplesD7Chunk276.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk276_component0 compactSamplesD7Chunk276_component1 compactSamplesD7Chunk276_component2 compactSamplesD7Chunk276_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk277 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6644, 6681, 6940, 7088, 7998, 8442], 14⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component0_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component0_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component0 : compactSamplesD7Chunk277.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component1_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component1_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component1 : compactSamplesD7Chunk277.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component2_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component2_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component2 : compactSamplesD7Chunk277.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component3_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component3_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_component3 : compactSamplesD7Chunk277.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk277_checked : compactSamplesD7Chunk277.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk277_component0 compactSamplesD7Chunk277_component1 compactSamplesD7Chunk277_component2 compactSamplesD7Chunk277_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk278 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7330, 7441, 8564, 9193], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component0_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component0_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component0 : compactSamplesD7Chunk278.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component1_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component1_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component1 : compactSamplesD7Chunk278.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component2_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component2_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component2 : compactSamplesD7Chunk278.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component3_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component3_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_component3 : compactSamplesD7Chunk278.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk278_checked : compactSamplesD7Chunk278.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk278_component0 compactSamplesD7Chunk278_component1 compactSamplesD7Chunk278_component2 compactSamplesD7Chunk278_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk027 : List (CompactSampleData 7) := [
  ⟨⟨![12436, 13037, 13068, 13162, 13750, 13803, 14344], 26⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component0_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component0_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component0 : compactSamplesD7Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component1_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component1_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component1 : compactSamplesD7Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component2_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component2_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component2 : compactSamplesD7Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component3_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component3_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_component3 : compactSamplesD7Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk027_checked : compactSamplesD7Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk027_component0 compactSamplesD7Chunk027_component1 compactSamplesD7Chunk027_component2 compactSamplesD7Chunk027_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk028 : List (CompactSampleData 7) := [
  ⟨⟨![12383, 12984, 13015, 13215, 13803, 13856, 14344], 26⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component0_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component0_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component0 : compactSamplesD7Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component1_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component1_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component1 : compactSamplesD7Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component2_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component2_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component2 : compactSamplesD7Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component3_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component3_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_component3 : compactSamplesD7Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk028_checked : compactSamplesD7Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk028_component0 compactSamplesD7Chunk028_component1 compactSamplesD7Chunk028_component2 compactSamplesD7Chunk028_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk279 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7720, 7794, 7905, 9130, 9833], 16⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component0_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component0_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component0 : compactSamplesD7Chunk279.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component1_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component1_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component1 : compactSamplesD7Chunk279.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component2_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component2_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component2 : compactSamplesD7Chunk279.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component3_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component3_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_component3 : compactSamplesD7Chunk279.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk279_checked : compactSamplesD7Chunk279.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk279_component0 compactSamplesD7Chunk279_component1 compactSamplesD7Chunk279_component2 compactSamplesD7Chunk279_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk280 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8147, 8184, 8258, 8369, 9696, 10473], 17⟩, ⟨⟨24950000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component0_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component0_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component0 : compactSamplesD7Chunk280.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component1_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component1_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component1 : compactSamplesD7Chunk280.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component2_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component2_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component2 : compactSamplesD7Chunk280.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component3_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component3_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_component3 : compactSamplesD7Chunk280.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk280_checked : compactSamplesD7Chunk280.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk280_component0 compactSamplesD7Chunk280_component1 compactSamplesD7Chunk280_component2 compactSamplesD7Chunk280_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk281 : List (CompactSampleData 7) := [
  ⟨⟨![8412, 8532, 8592, 8712, 9862, 10285, 10405], 18⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component0_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component0_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component0 : compactSamplesD7Chunk281.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component1_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component1_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component1 : compactSamplesD7Chunk281.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component2_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component2_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component2 : compactSamplesD7Chunk281.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component3_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component3_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_component3 : compactSamplesD7Chunk281.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk281_checked : compactSamplesD7Chunk281.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk281_component0 compactSamplesD7Chunk281_component1 compactSamplesD7Chunk281_component2 compactSamplesD7Chunk281_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk282 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6644, 6681, 6903, 6977, 7998, 8590], 14⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component0_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component0_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component0 : compactSamplesD7Chunk282.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component1_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component1_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component1 : compactSamplesD7Chunk282.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component2_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component2_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component2 : compactSamplesD7Chunk282.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component3_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component3_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_component3 : compactSamplesD7Chunk282.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk282_checked : compactSamplesD7Chunk282.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk282_component0 compactSamplesD7Chunk282_component1 compactSamplesD7Chunk282_component2 compactSamplesD7Chunk282_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk283 : List (CompactSampleData 7) := [
  ⟨⟨![4677, 4714, 4751, 4973, 5047, 5734, 6104], 10⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component0_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component0_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component0 : compactSamplesD7Chunk283.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component1_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component1_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component1 : compactSamplesD7Chunk283.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component2_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component2_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component2 : compactSamplesD7Chunk283.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component3_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component3_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_component3 : compactSamplesD7Chunk283.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk283_checked : compactSamplesD7Chunk283.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk283_component0 compactSamplesD7Chunk283_component1 compactSamplesD7Chunk283_component2 compactSamplesD7Chunk283_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk284 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6681, 6718, 6866, 6940, 7998, 8627], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component0_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component0_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component0 : compactSamplesD7Chunk284.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component1_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component1_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component1 : compactSamplesD7Chunk284.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component2_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component2_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component2 : compactSamplesD7Chunk284.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component3_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component3_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_component3 : compactSamplesD7Chunk284.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk284_checked : compactSamplesD7Chunk284.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk284_component0 compactSamplesD7Chunk284_component1 compactSamplesD7Chunk284_component2 compactSamplesD7Chunk284_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk285 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7145, 7219, 7330, 7404, 8564, 9267], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component0_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component0_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component0 : compactSamplesD7Chunk285.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component1_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component1_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component1 : compactSamplesD7Chunk285.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component2_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component2_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component2 : compactSamplesD7Chunk285.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component3_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component3_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_component3 : compactSamplesD7Chunk285.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk285_checked : compactSamplesD7Chunk285.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk285_component0 compactSamplesD7Chunk285_component1 compactSamplesD7Chunk285_component2 compactSamplesD7Chunk285_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk286 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7683, 7794, 7868, 9130, 9907], 16⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component0_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component0_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component0 : compactSamplesD7Chunk286.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component1_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component1_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component1 : compactSamplesD7Chunk286.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component2_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component2_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component2 : compactSamplesD7Chunk286.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component3_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component3_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_component3 : compactSamplesD7Chunk286.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk286_checked : compactSamplesD7Chunk286.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk286_component0 compactSamplesD7Chunk286_component1 compactSamplesD7Chunk286_component2 compactSamplesD7Chunk286_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk287 : List (CompactSampleData 7) := [
  ⟨⟨![6069, 6143, 6291, 6328, 6402, 7432, 8135], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component0_pos : compactSamplesD7Chunk287.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component0_neg : compactSamplesD7Chunk287.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component0 : compactSamplesD7Chunk287.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk287_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk287_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component1_pos : compactSamplesD7Chunk287.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component1_neg : compactSamplesD7Chunk287.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component1 : compactSamplesD7Chunk287.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk287_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk287_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component2_pos : compactSamplesD7Chunk287.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component2_neg : compactSamplesD7Chunk287.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component2 : compactSamplesD7Chunk287.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk287_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk287_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component3_pos : compactSamplesD7Chunk287.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component3_neg : compactSamplesD7Chunk287.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_component3 : compactSamplesD7Chunk287.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk287_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk287_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk287_checked : compactSamplesD7Chunk287.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk287_component0 compactSamplesD7Chunk287_component1 compactSamplesD7Chunk287_component2 compactSamplesD7Chunk287_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk288 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6644, 6755, 6792, 6866, 7998, 8775], 14⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component0_pos : compactSamplesD7Chunk288.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component0_neg : compactSamplesD7Chunk288.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component0 : compactSamplesD7Chunk288.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk288_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk288_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component1_pos : compactSamplesD7Chunk288.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component1_neg : compactSamplesD7Chunk288.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component1 : compactSamplesD7Chunk288.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk288_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk288_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component2_pos : compactSamplesD7Chunk288.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component2_neg : compactSamplesD7Chunk288.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component2 : compactSamplesD7Chunk288.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk288_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk288_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component3_pos : compactSamplesD7Chunk288.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component3_neg : compactSamplesD7Chunk288.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_component3 : compactSamplesD7Chunk288.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk288_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk288_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk288_checked : compactSamplesD7Chunk288.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk288_component0 compactSamplesD7Chunk288_component1 compactSamplesD7Chunk288_component2 compactSamplesD7Chunk288_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk289 : List (CompactSampleData 7) := [
  ⟨⟨![6069, 6180, 6254, 6291, 6365, 7432, 8209], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component0_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component0_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component0 : compactSamplesD7Chunk289.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component1_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component1_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component1 : compactSamplesD7Chunk289.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component2_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component2_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component2 : compactSamplesD7Chunk289.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component3_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component3_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_component3 : compactSamplesD7Chunk289.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk289_checked : compactSamplesD7Chunk289.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk289_component0 compactSamplesD7Chunk289_component1 compactSamplesD7Chunk289_component2 compactSamplesD7Chunk289_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk290 : List (CompactSampleData 7) := [
  ⟨⟨![5141, 5178, 5252, 5289, 5363, 6300, 7077], 11⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24800000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component0_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component0_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component0 : compactSamplesD7Chunk290.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component1_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component1_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component1 : compactSamplesD7Chunk290.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component2_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component2_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component2 : compactSamplesD7Chunk290.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component3_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component3_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_component3 : compactSamplesD7Chunk290.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk290_checked : compactSamplesD7Chunk290.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk290_component0 compactSamplesD7Chunk290_component1 compactSamplesD7Chunk290_component2 compactSamplesD7Chunk290_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk291 : List (CompactSampleData 7) := [
  ⟨⟨![5591, 5637, 5660, 5706, 6838, 6861, 6907], 12⟩, ⟨⟨20040000000, 20180000000⟩, ⟨20720000008, 20751111034⟩, ⟨19919999992, 19840000000⟩, ⟨19843333334, 19264396908⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component0_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component0_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component0 : compactSamplesD7Chunk291.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component1_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component1_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component1 : compactSamplesD7Chunk291.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component2_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component2_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component2 : compactSamplesD7Chunk291.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component3_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component3_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_component3 : compactSamplesD7Chunk291.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk291_checked : compactSamplesD7Chunk291.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk291_component0 compactSamplesD7Chunk291_component1 compactSamplesD7Chunk291_component2 compactSamplesD7Chunk291_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk029 : List (CompactSampleData 7) := [
  ⟨⟨![11361, 11962, 12046, 12152, 12793, 12846, 13240], 24⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component0_pos : compactSamplesD7Chunk029.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component0_neg : compactSamplesD7Chunk029.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component0 : compactSamplesD7Chunk029.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk029_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk029_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component1_pos : compactSamplesD7Chunk029.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component1_neg : compactSamplesD7Chunk029.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component1 : compactSamplesD7Chunk029.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk029_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk029_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component2_pos : compactSamplesD7Chunk029.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component2_neg : compactSamplesD7Chunk029.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component2 : compactSamplesD7Chunk029.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk029_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk029_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component3_pos : compactSamplesD7Chunk029.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component3_neg : compactSamplesD7Chunk029.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_component3 : compactSamplesD7Chunk029.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk029_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk029_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk029_checked : compactSamplesD7Chunk029.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk029_component0 compactSamplesD7Chunk029_component1 compactSamplesD7Chunk029_component2 compactSamplesD7Chunk029_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk030 : List (CompactSampleData 7) := [
  ⟨⟨![12334, 12846, 13226, 13366, 13625, 13701, 14502], 26⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component0_pos : compactSamplesD7Chunk030.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component0_neg : compactSamplesD7Chunk030.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component0 : compactSamplesD7Chunk030.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk030_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk030_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component1_pos : compactSamplesD7Chunk030.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component1_neg : compactSamplesD7Chunk030.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component1 : compactSamplesD7Chunk030.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk030_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk030_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component2_pos : compactSamplesD7Chunk030.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component2_neg : compactSamplesD7Chunk030.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component2 : compactSamplesD7Chunk030.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk030_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk030_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component3_pos : compactSamplesD7Chunk030.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component3_neg : compactSamplesD7Chunk030.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_component3 : compactSamplesD7Chunk030.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk030_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk030_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk030_checked : compactSamplesD7Chunk030.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk030_component0 compactSamplesD7Chunk030_component1 compactSamplesD7Chunk030_component2 compactSamplesD7Chunk030_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk031 : List (CompactSampleData 7) := [
  ⟨⟨![12258, 12770, 13150, 13442, 13701, 13777, 14502], 26⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component0_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component0_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component0 : compactSamplesD7Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component1_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component1_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component1 : compactSamplesD7Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component2_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component2_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component2 : compactSamplesD7Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component3_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component3_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_component3 : compactSamplesD7Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk031_checked : compactSamplesD7Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk031_component0 compactSamplesD7Chunk031_component1 compactSamplesD7Chunk031_component2 compactSamplesD7Chunk031_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk032 : List (CompactSampleData 7) := [
  ⟨⟨![10262, 10774, 11174, 11326, 11661, 11737, 12266], 22⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component0_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component0_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component0 : compactSamplesD7Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component1_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component1_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component1 : compactSamplesD7Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component2_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component2_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component2 : compactSamplesD7Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component3_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component3_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_component3 : compactSamplesD7Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk032_checked : compactSamplesD7Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk032_component0 compactSamplesD7Chunk032_component1 compactSamplesD7Chunk032_component2 compactSamplesD7Chunk032_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk033 : List (CompactSampleData 7) := [
  ⟨⟨![11794, 12461, 12514, 12620, 13390, 13443, 13778], 25⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component0_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component0_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component0 : compactSamplesD7Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component1_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component1_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component1 : compactSamplesD7Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component2_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component2_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component2 : compactSamplesD7Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component3_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component3_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_component3 : compactSamplesD7Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk033_checked : compactSamplesD7Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk033_component0 compactSamplesD7Chunk033_component1 compactSamplesD7Chunk033_component2 compactSamplesD7Chunk033_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk034 : List (CompactSampleData 7) := [
  ⟨⟨![13741, 14401, 14671, 14992, 15141, 15240, 16214], 29⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component0_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component0_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component0 : compactSamplesD7Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component1_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component1_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component1 : compactSamplesD7Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component2_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component2_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component2 : compactSamplesD7Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component3_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component3_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_component3 : compactSamplesD7Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk034_checked : compactSamplesD7Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk034_component0 compactSamplesD7Chunk034_component1 compactSamplesD7Chunk034_component2 compactSamplesD7Chunk034_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk035 : List (CompactSampleData 7) := [
  ⟨⟨![13642, 14302, 14572, 15091, 15240, 15339, 16214], 29⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component0_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component0_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component0 : compactSamplesD7Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component1_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component1_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component1 : compactSamplesD7Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component2_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component2_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component2 : compactSamplesD7Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component3_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component3_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_component3 : compactSamplesD7Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk035_checked : compactSamplesD7Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk035_component0 compactSamplesD7Chunk035_component1 compactSamplesD7Chunk035_component2 compactSamplesD7Chunk035_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk036 : List (CompactSampleData 7) := [
  ⟨⟨![10337, 11035, 11221, 11314, 11435, 11564, 12294], 22⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component0_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component0_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component0 : compactSamplesD7Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component1_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component1_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component1 : compactSamplesD7Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component2_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component2_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component2 : compactSamplesD7Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component3_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component3_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_component3 : compactSamplesD7Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk036_checked : compactSamplesD7Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk036_component0 compactSamplesD7Chunk036_component1 compactSamplesD7Chunk036_component2 compactSamplesD7Chunk036_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk037 : List (CompactSampleData 7) := [
  ⟨⟨![21316, 21369, 21576, 21711, 21981, 23243, 23604], 43⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component0_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component0_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component0 : compactSamplesD7Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component1_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component1_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component1 : compactSamplesD7Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component2_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component2_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component2 : compactSamplesD7Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component3_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component3_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_component3 : compactSamplesD7Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk037_checked : compactSamplesD7Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk037_component0 compactSamplesD7Chunk037_component1 compactSamplesD7Chunk037_component2 compactSamplesD7Chunk037_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk038 : List (CompactSampleData 7) := [
  ⟨⟨![21212, 21265, 21472, 21889, 22159, 23145, 23658], 43⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component0_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component0_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component0 : compactSamplesD7Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component1_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component1_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component1 : compactSamplesD7Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component2_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component2_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component2 : compactSamplesD7Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component3_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component3_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_component3 : compactSamplesD7Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk038_checked : compactSamplesD7Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk038_component0 compactSamplesD7Chunk038_component1 compactSamplesD7Chunk038_component2 compactSamplesD7Chunk038_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk039 : List (CompactSampleData 7) := [
  ⟨⟨![17694, 17738, 17936, 18420, 18684, 19432, 19696], 36⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component0_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component0_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component0 : compactSamplesD7Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component1_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component1_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component1 : compactSamplesD7Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component2_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component2_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component2 : compactSamplesD7Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component3_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component3_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_component3 : compactSamplesD7Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk039_checked : compactSamplesD7Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk039_component0 compactSamplesD7Chunk039_component1 compactSamplesD7Chunk039_component2 compactSamplesD7Chunk039_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk040 : List (CompactSampleData 7) := [
  ⟨⟨![22068, 22121, 22535, 22817, 23294, 24227, 24938], 45⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component0_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component0_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component0 : compactSamplesD7Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component1_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component1_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component1 : compactSamplesD7Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component2_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component2_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component2 : compactSamplesD7Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component3_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component3_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_component3 : compactSamplesD7Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk040_checked : compactSamplesD7Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk040_component0 compactSamplesD7Chunk040_component1 compactSamplesD7Chunk040_component2 compactSamplesD7Chunk040_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk041 : List (CompactSampleData 7) := [
  ⟨⟨![18556, 18600, 18996, 19348, 19810, 20514, 20976], 38⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component0_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component0_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component0 : compactSamplesD7Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component1_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component1_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component1 : compactSamplesD7Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component2_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component2_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component2 : compactSamplesD7Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component3_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component3_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_component3 : compactSamplesD7Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk041_checked : compactSamplesD7Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk041_component0 compactSamplesD7Chunk041_component1 compactSamplesD7Chunk041_component2 compactSamplesD7Chunk041_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk042 : List (CompactSampleData 7) := [
  ⟨⟨![14116, 14160, 14600, 14688, 15194, 15722, 15920], 29⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component0_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component0_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component0 : compactSamplesD7Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component1_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component1_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component1 : compactSamplesD7Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component2_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component2_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component2 : compactSamplesD7Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component3_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component3_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_component3 : compactSamplesD7Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk042_checked : compactSamplesD7Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk042_component0 compactSamplesD7Chunk042_component1 compactSamplesD7Chunk042_component2 compactSamplesD7Chunk042_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk043 : List (CompactSampleData 7) := [
  ⟨⟨![26176, 26252, 27285, 27636, 27912, 28907, 30232], 54⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component0_pos : compactSamplesD7Chunk043.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component0_neg : compactSamplesD7Chunk043.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component0 : compactSamplesD7Chunk043.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk043_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk043_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component1_pos : compactSamplesD7Chunk043.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component1_neg : compactSamplesD7Chunk043.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component1 : compactSamplesD7Chunk043.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk043_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk043_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component2_pos : compactSamplesD7Chunk043.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component2_neg : compactSamplesD7Chunk043.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component2 : compactSamplesD7Chunk043.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk043_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk043_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component3_pos : compactSamplesD7Chunk043.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component3_neg : compactSamplesD7Chunk043.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_component3 : compactSamplesD7Chunk043.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk043_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk043_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk043_checked : compactSamplesD7Chunk043.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk043_component0 compactSamplesD7Chunk043_component1 compactSamplesD7Chunk043_component2 compactSamplesD7Chunk043_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk044 : List (CompactSampleData 7) := [
  ⟨⟨![23139, 23206, 24221, 24688, 24955, 25755, 26836], 48⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component0_pos : compactSamplesD7Chunk044.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component0_neg : compactSamplesD7Chunk044.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component0 : compactSamplesD7Chunk044.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk044_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk044_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component1_pos : compactSamplesD7Chunk044.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component1_neg : compactSamplesD7Chunk044.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component1 : compactSamplesD7Chunk044.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk044_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk044_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component2_pos : compactSamplesD7Chunk044.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component2_neg : compactSamplesD7Chunk044.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component2 : compactSamplesD7Chunk044.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk044_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk044_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component3_pos : compactSamplesD7Chunk044.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component3_neg : compactSamplesD7Chunk044.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_component3 : compactSamplesD7Chunk044.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk044_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk044_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk044_checked : compactSamplesD7Chunk044.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk044_component0 compactSamplesD7Chunk044_component1 compactSamplesD7Chunk044_component2 compactSamplesD7Chunk044_component3

end Goldbach.DS6.Finite

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6Data225SampleSplit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock18 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk045 : List (CompactSampleData 7) := [
  ⟨⟨![17238, 17305, 18326, 18460, 18794, 19395, 20082], 36⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component0_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component0_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component0 : compactSamplesD7Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component1_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component1_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component1 : compactSamplesD7Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component2_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component2_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component2 : compactSamplesD7Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component3_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component3_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_component3 : compactSamplesD7Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk045_checked : compactSamplesD7Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk045_component0 compactSamplesD7Chunk045_component1 compactSamplesD7Chunk045_component2 compactSamplesD7Chunk045_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk046 : List (CompactSampleData 7) := [
  ⟨⟨![12795, 12862, 13874, 14008, 14075, 14588, 14998], 27⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component0_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component0_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component0 : compactSamplesD7Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component1_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component1_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component1 : compactSamplesD7Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component2_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component2_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component2 : compactSamplesD7Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component3_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component3_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_component3 : compactSamplesD7Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk046_checked : compactSamplesD7Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk046_component0 compactSamplesD7Chunk046_component1 compactSamplesD7Chunk046_component2 compactSamplesD7Chunk046_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk047 : List (CompactSampleData 7) := [
  ⟨⟨![23272, 23689, 23914, 24220, 25094, 25775, 26836], 48⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component0_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component0_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component0 : compactSamplesD7Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component1_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component1_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component1 : compactSamplesD7Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component2_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component2_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component2 : compactSamplesD7Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component3_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component3_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_component3 : compactSamplesD7Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk047_checked : compactSamplesD7Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk047_component0 compactSamplesD7Chunk047_component1 compactSamplesD7Chunk047_component2 compactSamplesD7Chunk047_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk048 : List (CompactSampleData 7) := [
  ⟨⟨![20744, 21152, 21368, 21762, 22621, 23147, 24006], 43⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component0_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component0_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component0 : compactSamplesD7Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component1_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component1_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component1 : compactSamplesD7Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component2_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component2_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component2 : compactSamplesD7Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component3_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component3_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_component3 : compactSamplesD7Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk048_checked : compactSamplesD7Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk048_component0 compactSamplesD7Chunk048_component1 compactSamplesD7Chunk048_component2 compactSamplesD7Chunk048_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk049 : List (CompactSampleData 7) := [
  ⟨⟨![15816, 16214, 16483, 16589, 17491, 17823, 18384], 33⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component0_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component0_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component0 : compactSamplesD7Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component1_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component1_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component1 : compactSamplesD7Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component2_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component2_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component2 : compactSamplesD7Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component3_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component3_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_component3 : compactSamplesD7Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk049_checked : compactSamplesD7Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk049_component0 compactSamplesD7Chunk049_component1 compactSamplesD7Chunk049_component2 compactSamplesD7Chunk049_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk050 : List (CompactSampleData 7) := [
  ⟨⟨![21255, 21509, 22042, 22417, 22880, 23525, 24772], 44⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component0_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component0_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component0 : compactSamplesD7Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component1_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component1_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component1 : compactSamplesD7Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component2_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component2_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component2 : compactSamplesD7Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component3_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component3_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_component3 : compactSamplesD7Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk050_checked : compactSamplesD7Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk050_component0 compactSamplesD7Chunk050_component1 compactSamplesD7Chunk050_component2 compactSamplesD7Chunk050_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk051 : List (CompactSampleData 7) := [
  ⟨⟨![19202, 19447, 19971, 20480, 20934, 21458, 22508], 40⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component0_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component0_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component0 : compactSamplesD7Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component1_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component1_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component1 : compactSamplesD7Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component2_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component2_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component2 : compactSamplesD7Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component3_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component3_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_component3 : compactSamplesD7Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk051_checked : compactSamplesD7Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk051_component0 compactSamplesD7Chunk051_component1 compactSamplesD7Chunk051_component2 compactSamplesD7Chunk051_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk052 : List (CompactSampleData 7) := [
  ⟨⟨![12813, 13048, 13587, 13739, 14259, 14566, 15188], 27⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component0_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component0_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component0 : compactSamplesD7Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component1_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component1_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component1 : compactSamplesD7Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component2_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component2_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component2 : compactSamplesD7Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component3_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component3_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_component3 : compactSamplesD7Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk052_checked : compactSamplesD7Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk052_component0 compactSamplesD7Chunk052_component1 compactSamplesD7Chunk052_component2 compactSamplesD7Chunk052_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk053 : List (CompactSampleData 7) := [
  ⟨⟨![11424, 11869, 11922, 12028, 12855, 13002, 13300], 24⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component0_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component0_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component0 : compactSamplesD7Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component1_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component1_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component1 : compactSamplesD7Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component2_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component2_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component2 : compactSamplesD7Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component3_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component3_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_component3 : compactSamplesD7Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk053_checked : compactSamplesD7Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk053_component0 compactSamplesD7Chunk053_component1 compactSamplesD7Chunk053_component2 compactSamplesD7Chunk053_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk054 : List (CompactSampleData 7) := [
  ⟨⟨![15489, 15766, 15911, 16453, 16547, 17002, 18032], 32⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component0_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component0_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component0 : compactSamplesD7Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component1_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component1_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component1 : compactSamplesD7Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component2_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component2_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component2 : compactSamplesD7Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component3_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component3_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_component3 : compactSamplesD7Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk054_checked : compactSamplesD7Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk054_component0 compactSamplesD7Chunk054_component1 compactSamplesD7Chunk054_component2 compactSamplesD7Chunk054_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk055 : List (CompactSampleData 7) := [
  ⟨⟨![13905, 14173, 14318, 15040, 15134, 15496, 16334], 29⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component0_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component0_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component0 : compactSamplesD7Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component1_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component1_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component1 : compactSamplesD7Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component2_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component2_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component2 : compactSamplesD7Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component3_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component3_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_component3 : compactSamplesD7Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk055_checked : compactSamplesD7Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk055_component0 compactSamplesD7Chunk055_component1 compactSamplesD7Chunk055_component2 compactSamplesD7Chunk055_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk056 : List (CompactSampleData 7) := [
  ⟨⟨![5762, 6012, 6068, 6096, 6152, 6346, 6764], 12⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component0_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component0_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component0 : compactSamplesD7Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component1_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component1_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component1 : compactSamplesD7Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component2_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component2_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component2 : compactSamplesD7Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component3_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component3_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_component3 : compactSamplesD7Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk056_checked : compactSamplesD7Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk056_component0 compactSamplesD7Chunk056_component1 compactSamplesD7Chunk056_component2 compactSamplesD7Chunk056_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk057 : List (CompactSampleData 7) := [
  ⟨⟨![34053, 34390, 34694, 35158, 36870, 37543, 39292], 70⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component0_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component0_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component0 : compactSamplesD7Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component1_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component1_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component1 : compactSamplesD7Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component2_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component2_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component2 : compactSamplesD7Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component3_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component3_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_component3 : compactSamplesD7Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk057_checked : compactSamplesD7Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk057_component0 compactSamplesD7Chunk057_component1 compactSamplesD7Chunk057_component2 compactSamplesD7Chunk057_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk058 : List (CompactSampleData 7) := [
  ⟨⟨![31493, 31830, 32139, 32755, 34383, 34938, 36462], 65⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component0_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component0_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component0 : compactSamplesD7Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component1_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component1_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component1 : compactSamplesD7Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component2_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component2_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component2 : compactSamplesD7Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component3_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component3_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_component3 : compactSamplesD7Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk058_checked : compactSamplesD7Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk058_component0 compactSamplesD7Chunk058_component1 compactSamplesD7Chunk058_component2 compactSamplesD7Chunk058_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk059 : List (CompactSampleData 7) := [
  ⟨⟨![22167, 22494, 22879, 23003, 24507, 24804, 25746], 46⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component0_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component0_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component0 : compactSamplesD7Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component1_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component1_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component1 : compactSamplesD7Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component2_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component2_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component2 : compactSamplesD7Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component3_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component3_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_component3 : compactSamplesD7Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk059_checked : compactSamplesD7Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk059_component0 compactSamplesD7Chunk059_component1 compactSamplesD7Chunk059_component2 compactSamplesD7Chunk059_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk060 : List (CompactSampleData 7) := [
  ⟨⟨![24734, 24875, 25454, 25977, 26599, 27213, 28748], 51⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component0_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component0_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component0 : compactSamplesD7Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component1_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component1_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component1 : compactSamplesD7Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component2_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component2_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component2 : compactSamplesD7Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component3_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component3_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_component3 : compactSamplesD7Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk060_checked : compactSamplesD7Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk060_component0 compactSamplesD7Chunk060_component1 compactSamplesD7Chunk060_component2 compactSamplesD7Chunk060_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk061 : List (CompactSampleData 7) := [
  ⟨⟨![23628, 23769, 24353, 25074, 25715, 26245, 27616], 49⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component0_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component0_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component0 : compactSamplesD7Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component1_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component1_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component1 : compactSamplesD7Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component2_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component2_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component2 : compactSamplesD7Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component3_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component3_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_component3 : compactSamplesD7Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk061_checked : compactSamplesD7Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk061_component0 compactSamplesD7Chunk061_component1 compactSamplesD7Chunk061_component2 compactSamplesD7Chunk061_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk062 : List (CompactSampleData 7) := [
  ⟨⟨![14307, 14438, 15060, 15230, 15908, 16157, 16900], 30⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component0_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component0_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component0 : compactSamplesD7Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component1_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component1_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component1 : compactSamplesD7Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component2_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component2_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component2 : compactSamplesD7Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component3_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component3_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_component3 : compactSamplesD7Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk062_checked : compactSamplesD7Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk062_component0 compactSamplesD7Chunk062_component1 compactSamplesD7Chunk062_component2 compactSamplesD7Chunk062_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk063 : List (CompactSampleData 7) := [
  ⟨⟨![14402, 14776, 14829, 14935, 16132, 16226, 16700], 30⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component0_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component0_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component0 : compactSamplesD7Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component1_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component1_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component1 : compactSamplesD7Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component2_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component2_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component2 : compactSamplesD7Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component3_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component3_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_component3 : compactSamplesD7Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk063_checked : compactSamplesD7Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk063_component0 compactSamplesD7Chunk063_component1 compactSamplesD7Chunk063_component2 compactSamplesD7Chunk063_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk064 : List (CompactSampleData 7) := [
  ⟨⟨![16574, 16701, 16818, 17494, 17626, 18009, 19178], 34⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component0_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component0_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component0 : compactSamplesD7Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component1_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component1_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component1 : compactSamplesD7Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component2_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component2_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component2 : compactSamplesD7Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component3_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component3_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_component3 : compactSamplesD7Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk064_checked : compactSamplesD7Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk064_component0 compactSamplesD7Chunk064_component1 compactSamplesD7Chunk064_component2 compactSamplesD7Chunk064_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk065 : List (CompactSampleData 7) := [
  ⟨⟨![15459, 15586, 15703, 16605, 16737, 17064, 18046], 32⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component0_pos : compactSamplesD7Chunk065.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component0_neg : compactSamplesD7Chunk065.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component0 : compactSamplesD7Chunk065.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk065_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk065_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component1_pos : compactSamplesD7Chunk065.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component1_neg : compactSamplesD7Chunk065.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component1 : compactSamplesD7Chunk065.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk065_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk065_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component2_pos : compactSamplesD7Chunk065.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component2_neg : compactSamplesD7Chunk065.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component2 : compactSamplesD7Chunk065.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk065_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk065_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component3_pos : compactSamplesD7Chunk065.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component3_neg : compactSamplesD7Chunk065.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_component3 : compactSamplesD7Chunk065.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk065_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk065_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk065_checked : compactSamplesD7Chunk065.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk065_component0 compactSamplesD7Chunk065_component1 compactSamplesD7Chunk065_component2 compactSamplesD7Chunk065_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk066 : List (CompactSampleData 7) := [
  ⟨⟨![3451, 3507, 3535, 3549, 3591, 3619, 3948], 7⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component0_pos : compactSamplesD7Chunk066.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component0_neg : compactSamplesD7Chunk066.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component0 : compactSamplesD7Chunk066.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk066_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk066_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component1_pos : compactSamplesD7Chunk066.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component1_neg : compactSamplesD7Chunk066.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component1 : compactSamplesD7Chunk066.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk066_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk066_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component2_pos : compactSamplesD7Chunk066.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component2_neg : compactSamplesD7Chunk066.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component2 : compactSamplesD7Chunk066.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk066_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk066_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component3_pos : compactSamplesD7Chunk066.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component3_neg : compactSamplesD7Chunk066.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_component3 : compactSamplesD7Chunk066.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk066_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk066_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk066_checked : compactSamplesD7Chunk066.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk066_component0 compactSamplesD7Chunk066_component1 compactSamplesD7Chunk066_component2 compactSamplesD7Chunk066_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk067 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10294, 10338, 10426, 11328, 11416, 11592], 21⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component0_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component0_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component0 : compactSamplesD7Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component1_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component1_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component1 : compactSamplesD7Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component2_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component2_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component2 : compactSamplesD7Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component3_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component3_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_component3 : compactSamplesD7Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk067_checked : compactSamplesD7Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk067_component0 compactSamplesD7Chunk067_component1 compactSamplesD7Chunk067_component2 compactSamplesD7Chunk067_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk068 : List (CompactSampleData 7) := [
  ⟨⟨![19584, 19645, 19762, 20623, 20689, 21123, 22574], 40⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component0_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component0_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component0 : compactSamplesD7Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component1_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component1_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component1 : compactSamplesD7Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component2_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component2_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component2 : compactSamplesD7Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component3_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component3_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_component3 : compactSamplesD7Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk068_checked : compactSamplesD7Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk068_component0 compactSamplesD7Chunk068_component1 compactSamplesD7Chunk068_component2 compactSamplesD7Chunk068_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk069 : List (CompactSampleData 7) := [
  ⟨⟨![18395, 18456, 18573, 19808, 19874, 20252, 21442], 38⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component0_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component0_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component0 : compactSamplesD7Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component1_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component1_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component1 : compactSamplesD7Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component2_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component2_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component2 : compactSamplesD7Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component3_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component3_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_component3 : compactSamplesD7Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk069_checked : compactSamplesD7Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk069_component0 compactSamplesD7Chunk069_component1 compactSamplesD7Chunk069_component2 compactSamplesD7Chunk069_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk070 : List (CompactSampleData 7) := [
  ⟨⟨![4481, 4509, 4537, 4579, 4593, 4621, 5080], 9⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component0_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component0_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component0 : compactSamplesD7Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component1_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component1_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component1 : compactSamplesD7Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component2_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component2_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component2 : compactSamplesD7Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component3_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component3_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_component3 : compactSamplesD7Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk070_checked : compactSamplesD7Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk070_component0 compactSamplesD7Chunk070_component1 compactSamplesD7Chunk070_component2 compactSamplesD7Chunk070_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk071 : List (CompactSampleData 7) := [
  ⟨⟨![4495, 4509, 4544, 4572, 4586, 4614, 5080], 9⟩, ⟨⟨34600000000, 34440000000⟩, ⟨35906666648, 36057777658⟩, ⟨34720000000, 34300000000⟩, ⟨34720000000, 33662222426⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component0_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component0_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component0 : compactSamplesD7Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component1_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component1_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component1 : compactSamplesD7Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component2_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component2_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component2 : compactSamplesD7Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component3_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component3_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_component3 : compactSamplesD7Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk071_checked : compactSamplesD7Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk071_component0 compactSamplesD7Chunk071_component1 compactSamplesD7Chunk071_component2 compactSamplesD7Chunk071_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk072 : List (CompactSampleData 7) := [
  ⟨⟨![5525, 5539, 5546, 5574, 5588, 5616, 6212], 11⟩, ⟨⟨34640000000, 34440000000⟩, ⟨35946666648, 36057777658⟩, ⟨34720000000, 34270000000⟩, ⟨34720000000, 33657777982⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component0_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component0_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component0 : compactSamplesD7Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component1_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component1_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component1 : compactSamplesD7Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component2_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component2_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component2 : compactSamplesD7Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component3_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component3_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_component3 : compactSamplesD7Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk072_checked : compactSamplesD7Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk072_component0 compactSamplesD7Chunk072_component1 compactSamplesD7Chunk072_component2 compactSamplesD7Chunk072_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk073 : List (CompactSampleData 7) := [
  ⟨⟨![18212, 18302, 18370, 18454, 18622, 20480, 20760], 37⟩, ⟨⟨34190000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34620000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component0_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component0_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component0 : compactSamplesD7Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component1_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component1_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component1 : compactSamplesD7Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component2_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component2_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component2 : compactSamplesD7Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component3_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component3_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_component3 : compactSamplesD7Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk073_checked : compactSamplesD7Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk073_component0 compactSamplesD7Chunk073_component1 compactSamplesD7Chunk073_component2 compactSamplesD7Chunk073_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk074 : List (CompactSampleData 7) := [
  ⟨⟨![16134, 16224, 16292, 16644, 16812, 18138, 18556], 33⟩, ⟨⟨34230000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34590000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component0_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component0_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component0 : compactSamplesD7Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component1_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component1_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component1 : compactSamplesD7Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component2_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component2_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component2 : compactSamplesD7Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component3_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component3_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_component3 : compactSamplesD7Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk074_checked : compactSamplesD7Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk074_component0 compactSamplesD7Chunk074_component1 compactSamplesD7Chunk074_component2 compactSamplesD7Chunk074_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk075 : List (CompactSampleData 7) := [
  ⟨⟨![14089, 14170, 14229, 14722, 14884, 16028, 16278], 29⟩, ⟨⟨34270000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34560000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component0_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component0_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component0 : compactSamplesD7Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component1_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component1_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component1 : compactSamplesD7Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component2_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component2_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component2 : compactSamplesD7Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component3_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component3_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_component3 : compactSamplesD7Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk075_checked : compactSamplesD7Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk075_component0 compactSamplesD7Chunk075_component1 compactSamplesD7Chunk075_component2 compactSamplesD7Chunk075_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk076 : List (CompactSampleData 7) := [
  ⟨⟨![18499, 18589, 18879, 19147, 19537, 20759, 21390], 38⟩, ⟨⟨34270000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34560000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component0_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component0_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component0 : compactSamplesD7Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component1_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component1_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component1 : compactSamplesD7Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component2_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component2_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component2 : compactSamplesD7Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component3_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component3_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_component3 : compactSamplesD7Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk076_checked : compactSamplesD7Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk076_component0 compactSamplesD7Chunk076_component1 compactSamplesD7Chunk076_component2 compactSamplesD7Chunk076_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk077 : List (CompactSampleData 7) := [
  ⟨⟨![16460, 16541, 16813, 17225, 17600, 18649, 19112], 34⟩, ⟨⟨34310000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34530000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component0_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component0_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component0 : compactSamplesD7Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component1_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component1_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component1 : compactSamplesD7Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component2_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component2_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component2 : compactSamplesD7Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component3_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component3_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_component3 : compactSamplesD7Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk077_checked : compactSamplesD7Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk077_component0 compactSamplesD7Chunk077_component1 compactSamplesD7Chunk077_component2 compactSamplesD7Chunk077_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk078 : List (CompactSampleData 7) := [
  ⟨⟨![12498, 12579, 12932, 13094, 13550, 14367, 14580], 26⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component0_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component0_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component0 : compactSamplesD7Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component1_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component1_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component1 : compactSamplesD7Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component2_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component2_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component2 : compactSamplesD7Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component3_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component3_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_component3 : compactSamplesD7Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk078_checked : compactSamplesD7Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk078_component0 compactSamplesD7Chunk078_component1 compactSamplesD7Chunk078_component2 compactSamplesD7Chunk078_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk079 : List (CompactSampleData 7) := [
  ⟨⟨![18395, 18508, 18994, 19285, 19553, 20633, 21432], 38⟩, ⟨⟨34310000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34530000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component0_pos : compactSamplesD7Chunk079.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component0_neg : compactSamplesD7Chunk079.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component0 : compactSamplesD7Chunk079.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk079_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk079_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component1_pos : compactSamplesD7Chunk079.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component1_neg : compactSamplesD7Chunk079.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component1 : compactSamplesD7Chunk079.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk079_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk079_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component2_pos : compactSamplesD7Chunk079.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component2_neg : compactSamplesD7Chunk079.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component2 : compactSamplesD7Chunk079.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk079_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk079_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component3_pos : compactSamplesD7Chunk079.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component3_neg : compactSamplesD7Chunk079.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_component3 : compactSamplesD7Chunk079.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk079_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk079_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk079_checked : compactSamplesD7Chunk079.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk079_component0 compactSamplesD7Chunk079_component1 compactSamplesD7Chunk079_component2 compactSamplesD7Chunk079_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk080 : List (CompactSampleData 7) := [
  ⟨⟨![17318, 17422, 17918, 18399, 18658, 19599, 20286], 36⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component0_pos : compactSamplesD7Chunk080.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component0_neg : compactSamplesD7Chunk080.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component0 : compactSamplesD7Chunk080.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk080_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk080_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component1_pos : compactSamplesD7Chunk080.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component1_neg : compactSamplesD7Chunk080.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component1 : compactSamplesD7Chunk080.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk080_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk080_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component2_pos : compactSamplesD7Chunk080.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component2_neg : compactSamplesD7Chunk080.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component2 : compactSamplesD7Chunk080.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk080_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk080_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component3_pos : compactSamplesD7Chunk080.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component3_neg : compactSamplesD7Chunk080.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_component3 : compactSamplesD7Chunk080.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk080_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk080_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk080_checked : compactSamplesD7Chunk080.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk080_component0 compactSamplesD7Chunk080_component1 compactSamplesD7Chunk080_component2 compactSamplesD7Chunk080_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk081 : List (CompactSampleData 7) := [
  ⟨⟨![13333, 13437, 14060, 14268, 14631, 15317, 15754], 28⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component0_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component0_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component0 : compactSamplesD7Chunk081.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component1_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component1_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component1 : compactSamplesD7Chunk081.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component2_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component2_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component2 : compactSamplesD7Chunk081.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component3_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component3_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_component3 : compactSamplesD7Chunk081.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk081_checked : compactSamplesD7Chunk081.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk081_component0 compactSamplesD7Chunk081_component1 compactSamplesD7Chunk081_component2 compactSamplesD7Chunk081_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk082 : List (CompactSampleData 7) := [
  ⟨⟨![10754, 10858, 11684, 11892, 11996, 12696, 12920], 23⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component0_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component0_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component0 : compactSamplesD7Chunk082.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component1_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component1_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component1 : compactSamplesD7Chunk082.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component2_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component2_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component2 : compactSamplesD7Chunk082.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component3_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component3_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_component3 : compactSamplesD7Chunk082.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk082_checked : compactSamplesD7Chunk082.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk082_component0 compactSamplesD7Chunk082_component1 compactSamplesD7Chunk082_component2 compactSamplesD7Chunk082_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk083 : List (CompactSampleData 7) := [
  ⟨⟨![17944, 18128, 18359, 18645, 19135, 20151, 20838], 37⟩, ⟨⟨34310000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34530000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component0_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component0_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component0 : compactSamplesD7Chunk083.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component1_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component1_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component1 : compactSamplesD7Chunk083.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component2_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component2_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component2 : compactSamplesD7Chunk083.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component3_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component3_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_component3 : compactSamplesD7Chunk083.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk083_checked : compactSamplesD7Chunk083.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk083_component0 compactSamplesD7Chunk083_component1 compactSamplesD7Chunk083_component2 compactSamplesD7Chunk083_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk084 : List (CompactSampleData 7) := [
  ⟨⟨![17362, 17565, 17787, 18235, 18738, 19655, 20258], 36⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component0_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component0_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component0 : compactSamplesD7Chunk084.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component1_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component1_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component1 : compactSamplesD7Chunk084.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component2_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component2_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component2 : compactSamplesD7Chunk084.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component3_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component3_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_component3 : compactSamplesD7Chunk084.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk084_checked : compactSamplesD7Chunk084.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk084_component0 compactSamplesD7Chunk084_component1 compactSamplesD7Chunk084_component2 compactSamplesD7Chunk084_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk085 : List (CompactSampleData 7) := [
  ⟨⟨![13382, 13603, 13915, 14095, 14706, 15373, 15726], 28⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component0_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component0_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component0 : compactSamplesD7Chunk085.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component1_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component1_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component1 : compactSamplesD7Chunk085.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component2_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component2_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component2 : compactSamplesD7Chunk085.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component3_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component3_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_component3 : compactSamplesD7Chunk085.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk085_checked : compactSamplesD7Chunk085.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk085_component0 compactSamplesD7Chunk085_component1 compactSamplesD7Chunk085_component2 compactSamplesD7Chunk085_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk086 : List (CompactSampleData 7) := [
  ⟨⟨![16419, 16598, 16946, 17255, 17589, 18411, 19182], 34⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component0_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component0_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component0 : compactSamplesD7Chunk086.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component1_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component1_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component1 : compactSamplesD7Chunk086.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component2_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component2_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component2 : compactSamplesD7Chunk086.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component3_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component3_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_component3 : compactSamplesD7Chunk086.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk086_checked : compactSamplesD7Chunk086.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk086_component0 compactSamplesD7Chunk086_component1 compactSamplesD7Chunk086_component2 compactSamplesD7Chunk086_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk087 : List (CompactSampleData 7) := [
  ⟨⟨![16799, 16997, 17364, 17881, 18234, 18991, 19734], 35⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component0_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component0_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component0 : compactSamplesD7Chunk087.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component1_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component1_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component1 : compactSamplesD7Chunk087.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component2_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component2_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component2 : compactSamplesD7Chunk087.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component3_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component3_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_component3 : compactSamplesD7Chunk087.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk087_checked : compactSamplesD7Chunk087.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk087_component0 compactSamplesD7Chunk087_component1 compactSamplesD7Chunk087_component2 compactSamplesD7Chunk087_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk088 : List (CompactSampleData 7) := [
  ⟨⟨![12796, 13012, 13515, 13741, 14225, 14709, 15202], 27⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component0_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component0_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component0 : compactSamplesD7Chunk088.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component1_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component1_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component1 : compactSamplesD7Chunk088.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component2_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component2_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component2 : compactSamplesD7Chunk088.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component3_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component3_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_component3 : compactSamplesD7Chunk088.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk088_checked : compactSamplesD7Chunk088.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk088_component0 compactSamplesD7Chunk088_component1 compactSamplesD7Chunk088_component2 compactSamplesD7Chunk088_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk089 : List (CompactSampleData 7) := [
  ⟨⟨![10840, 11238, 11328, 11508, 12242, 12752, 12892], 23⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component0_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component0_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component0 : compactSamplesD7Chunk089.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component1_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component1_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component1 : compactSamplesD7Chunk089.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component2_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component2_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component2 : compactSamplesD7Chunk089.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component3_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component3_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_component3 : compactSamplesD7Chunk089.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk089_checked : compactSamplesD7Chunk089.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk089_component0 compactSamplesD7Chunk089_component1 compactSamplesD7Chunk089_component2 compactSamplesD7Chunk089_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk090 : List (CompactSampleData 7) := [
  ⟨⟨![10137, 10339, 10372, 10746, 10784, 11360, 11862], 21⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component0_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component0_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component0 : compactSamplesD7Chunk090.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component1_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component1_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component1 : compactSamplesD7Chunk090.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component2_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component2_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component2 : compactSamplesD7Chunk090.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component3_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component3_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_component3 : compactSamplesD7Chunk090.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk090_checked : compactSamplesD7Chunk090.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk090_component0 compactSamplesD7Chunk090_component1 compactSamplesD7Chunk090_component2 compactSamplesD7Chunk090_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk091 : List (CompactSampleData 7) := [
  ⟨⟨![11473, 11708, 11769, 12411, 12477, 13016, 13546], 24⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component0_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component0_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component0 : compactSamplesD7Chunk091.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component1_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component1_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component1 : compactSamplesD7Chunk091.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component2_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component2_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component2 : compactSamplesD7Chunk091.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component3_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component3_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_component3 : compactSamplesD7Chunk091.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk091_checked : compactSamplesD7Chunk091.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk091_component0 compactSamplesD7Chunk091_component1 compactSamplesD7Chunk091_component2 compactSamplesD7Chunk091_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk092 : List (CompactSampleData 7) := [
  ⟨⟨![3276, 3507, 3535, 3549, 3577, 3808, 3948], 7⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component0_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component0_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component0 : compactSamplesD7Chunk092.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component1_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component1_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component1 : compactSamplesD7Chunk092.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component2_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component2_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component2 : compactSamplesD7Chunk092.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component3_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component3_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_component3 : compactSamplesD7Chunk092.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk092_checked : compactSamplesD7Chunk092.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk092_component0 compactSamplesD7Chunk092_component1 compactSamplesD7Chunk092_component2 compactSamplesD7Chunk092_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk093 : List (CompactSampleData 7) := [
  ⟨⟨![26795, 26862, 27135, 27505, 28860, 29813, 31030], 55⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component0_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component0_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component0 : compactSamplesD7Chunk093.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component1_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component1_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component1 : compactSamplesD7Chunk093.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component2_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component2_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component2 : compactSamplesD7Chunk093.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component3_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component3_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_component3 : compactSamplesD7Chunk093.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk093_checked : compactSamplesD7Chunk093.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk093_component0 compactSamplesD7Chunk093_component1 compactSamplesD7Chunk093_component2 compactSamplesD7Chunk093_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk094 : List (CompactSampleData 7) := [
  ⟨⟨![26682, 26777, 27055, 27651, 28964, 29855, 31016], 55⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component0_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component0_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component0 : compactSamplesD7Chunk094.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component1_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component1_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component1 : compactSamplesD7Chunk094.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component2_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component2_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component2 : compactSamplesD7Chunk094.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component3_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component3_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_component3 : compactSamplesD7Chunk094.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk094_checked : compactSamplesD7Chunk094.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk094_component0 compactSamplesD7Chunk094_component1 compactSamplesD7Chunk094_component2 compactSamplesD7Chunk094_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk095 : List (CompactSampleData 7) := [
  ⟨⟨![19770, 19883, 20274, 20472, 21768, 22345, 23088], 41⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component0_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component0_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component0 : compactSamplesD7Chunk095.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component1_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component1_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component1 : compactSamplesD7Chunk095.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component2_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component2_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component2 : compactSamplesD7Chunk095.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component3_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component3_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_component3 : compactSamplesD7Chunk095.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk095_checked : compactSamplesD7Chunk095.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk095_component0 compactSamplesD7Chunk095_component1 compactSamplesD7Chunk095_component2 compactSamplesD7Chunk095_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk096 : List (CompactSampleData 7) := [
  ⟨⟨![16502, 16531, 16888, 17271, 17643, 18369, 19196], 34⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component0_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component0_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component0 : compactSamplesD7Chunk096.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component1_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component1_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component1 : compactSamplesD7Chunk096.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component2_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component2_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component2 : compactSamplesD7Chunk096.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component3_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component3_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_component3 : compactSamplesD7Chunk096.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk096_checked : compactSamplesD7Chunk096.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk096_component0 compactSamplesD7Chunk096_component1 compactSamplesD7Chunk096_component2 compactSamplesD7Chunk096_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk097 : List (CompactSampleData 7) := [
  ⟨⟨![18330, 18387, 18777, 19432, 19865, 20563, 21446], 38⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component0_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component0_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component0 : compactSamplesD7Chunk097.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component1_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component1_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component1 : compactSamplesD7Chunk097.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component2_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component2_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component2 : compactSamplesD7Chunk097.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component3_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component3_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_component3 : compactSamplesD7Chunk097.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk097_checked : compactSamplesD7Chunk097.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk097_component0 compactSamplesD7Chunk097_component1 compactSamplesD7Chunk097_component2 compactSamplesD7Chunk097_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk098 : List (CompactSampleData 7) := [
  ⟨⟨![12861, 12936, 13485, 13729, 14306, 14667, 15216], 27⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component0_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component0_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component0 : compactSamplesD7Chunk098.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component1_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component1_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component1 : compactSamplesD7Chunk098.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component2_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component2_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component2 : compactSamplesD7Chunk098.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component3_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component3_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_component3 : compactSamplesD7Chunk098.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk098_checked : compactSamplesD7Chunk098.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk098_component0 compactSamplesD7Chunk098_component1 compactSamplesD7Chunk098_component2 compactSamplesD7Chunk098_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk099 : List (CompactSampleData 7) := [
  ⟨⟨![14820, 15110, 15200, 15380, 16632, 17034, 17424], 31⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component0_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component0_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component0 : compactSamplesD7Chunk099.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component1_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component1_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component1 : compactSamplesD7Chunk099.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component2_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component2_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component2 : compactSamplesD7Chunk099.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component3_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component3_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_component3 : compactSamplesD7Chunk099.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk099_checked : compactSamplesD7Chunk099.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk099_component0 compactSamplesD7Chunk099_component1 compactSamplesD7Chunk099_component2 compactSamplesD7Chunk099_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk100 : List (CompactSampleData 7) := [
  ⟨⟨![8791, 8806, 8811, 9245, 9265, 9704, 10178], 18⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component0_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component0_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component0 : compactSamplesD7Chunk100.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component1_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component1_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component1 : compactSamplesD7Chunk100.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component2_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component2_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component2 : compactSamplesD7Chunk100.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component3_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component3_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_component3 : compactSamplesD7Chunk100.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk100_checked : compactSamplesD7Chunk100.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk100_component0 compactSamplesD7Chunk100_component1 compactSamplesD7Chunk100_component2 compactSamplesD7Chunk100_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk101 : List (CompactSampleData 7) := [
  ⟨⟨![11097, 11154, 11187, 11935, 11997, 12436, 12994], 23⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component0_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component0_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component0 : compactSamplesD7Chunk101.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component1_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component1_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component1 : compactSamplesD7Chunk101.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component2_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component2_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component2 : compactSamplesD7Chunk101.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component3_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component3_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_component3 : compactSamplesD7Chunk101.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk101_checked : compactSamplesD7Chunk101.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk101_component0 compactSamplesD7Chunk101_component1 compactSamplesD7Chunk101_component2 compactSamplesD7Chunk101_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk102 : List (CompactSampleData 7) := [
  ⟨⟨![13927, 14089, 14170, 14332, 15576, 16028, 16278], 29⟩, ⟨⟨34510000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34380000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component0_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component0_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component0 : compactSamplesD7Chunk102.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component1_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component1_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component1 : compactSamplesD7Chunk102.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component2_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component2_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component2 : compactSamplesD7Chunk102.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component3_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component3_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_component3 : compactSamplesD7Chunk102.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk102_checked : compactSamplesD7Chunk102.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk102_component0 compactSamplesD7Chunk102_component1 compactSamplesD7Chunk102_component2 compactSamplesD7Chunk102_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk103 : List (CompactSampleData 7) := [
  ⟨⟨![9775, 9780, 9785, 10280, 10290, 10780, 11310], 20⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component0_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component0_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component0 : compactSamplesD7Chunk103.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component1_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component1_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component1 : compactSamplesD7Chunk103.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component2_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component2_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component2 : compactSamplesD7Chunk103.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component3_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component3_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_component3 : compactSamplesD7Chunk103.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk103_checked : compactSamplesD7Chunk103.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk103_component0 compactSamplesD7Chunk103_component1 compactSamplesD7Chunk103_component2 compactSamplesD7Chunk103_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk104 : List (CompactSampleData 7) := [
  ⟨⟨![13037, 13056, 13089, 14074, 14098, 14588, 15258], 27⟩, ⟨⟨34510000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34380000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component0_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component0_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component0 : compactSamplesD7Chunk104.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component1_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component1_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component1 : compactSamplesD7Chunk104.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component2_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component2_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component2 : compactSamplesD7Chunk104.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component3_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component3_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_component3 : compactSamplesD7Chunk104.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk104_checked : compactSamplesD7Chunk104.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk104_component0 compactSamplesD7Chunk104_component1 compactSamplesD7Chunk104_component2 compactSamplesD7Chunk104_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk105 : List (CompactSampleData 7) := [
  ⟨⟨![9770, 9780, 9785, 9795, 10775, 10785, 11310], 20⟩, ⟨⟨34300000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34550000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component0_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component0_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component0 : compactSamplesD7Chunk105.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component1_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component1_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component1 : compactSamplesD7Chunk105.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component2_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component2_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component2 : compactSamplesD7Chunk105.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component3_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component3_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_component3 : compactSamplesD7Chunk105.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk105_checked : compactSamplesD7Chunk105.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk105_component0 compactSamplesD7Chunk105_component1 compactSamplesD7Chunk105_component2 compactSamplesD7Chunk105_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk106 : List (CompactSampleData 7) := [
  ⟨⟨![11603, 11641, 11660, 11988, 12955, 12993, 13560], 24⟩, ⟨⟨34340000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34520000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component0_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component0_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component0 : compactSamplesD7Chunk106.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component1_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component1_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component1 : compactSamplesD7Chunk106.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component2_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component2_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component2 : compactSamplesD7Chunk106.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component3_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component3_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_component3 : compactSamplesD7Chunk106.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk106_checked : compactSamplesD7Chunk106.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk106_component0 compactSamplesD7Chunk106_component1 compactSamplesD7Chunk106_component2 compactSamplesD7Chunk106_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk107 : List (CompactSampleData 7) := [
  ⟨⟨![11993, 12059, 12228, 12500, 13521, 13587, 14112], 25⟩, ⟨⟨34380000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34490000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component0_pos : compactSamplesD7Chunk107.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component0_neg : compactSamplesD7Chunk107.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component0 : compactSamplesD7Chunk107.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk107_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk107_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component1_pos : compactSamplesD7Chunk107.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component1_neg : compactSamplesD7Chunk107.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component1 : compactSamplesD7Chunk107.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk107_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk107_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component2_pos : compactSamplesD7Chunk107.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component2_neg : compactSamplesD7Chunk107.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component2 : compactSamplesD7Chunk107.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk107_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk107_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component3_pos : compactSamplesD7Chunk107.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component3_neg : compactSamplesD7Chunk107.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_component3 : compactSamplesD7Chunk107.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk107_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk107_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk107_checked : compactSamplesD7Chunk107.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk107_component0 compactSamplesD7Chunk107_component1 compactSamplesD7Chunk107_component2 compactSamplesD7Chunk107_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk108 : List (CompactSampleData 7) := [
  ⟨⟨![3276, 3304, 3346, 3710, 3794, 3822, 3948], 7⟩, ⟨⟨34380000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34490000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component0_pos : compactSamplesD7Chunk108.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component0_neg : compactSamplesD7Chunk108.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component0 : compactSamplesD7Chunk108.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk108_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk108_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component1_pos : compactSamplesD7Chunk108.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component1_neg : compactSamplesD7Chunk108.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component1 : compactSamplesD7Chunk108.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk108_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk108_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component2_pos : compactSamplesD7Chunk108.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component2_neg : compactSamplesD7Chunk108.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component2 : compactSamplesD7Chunk108.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk108_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk108_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component3_pos : compactSamplesD7Chunk108.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component3_neg : compactSamplesD7Chunk108.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_component3 : compactSamplesD7Chunk108.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk108_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk108_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk108_checked : compactSamplesD7Chunk108.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk108_component0 compactSamplesD7Chunk108_component1 compactSamplesD7Chunk108_component2 compactSamplesD7Chunk108_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk109 : List (CompactSampleData 7) := [
  ⟨⟨![5596, 5652, 5895, 6213, 6512, 6568, 6764], 12⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component0_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component0_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component0 : compactSamplesD7Chunk109.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component1_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component1_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component1 : compactSamplesD7Chunk109.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component2_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component2_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component2 : compactSamplesD7Chunk109.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component3_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component3_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_component3 : compactSamplesD7Chunk109.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk109_checked : compactSamplesD7Chunk109.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk109_component0 compactSamplesD7Chunk109_component1 compactSamplesD7Chunk109_component2 compactSamplesD7Chunk109_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk110 : List (CompactSampleData 7) := [
  ⟨⟨![15190, 15526, 15653, 15907, 17371, 17521, 18032], 32⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component0_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component0_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component0 : compactSamplesD7Chunk110.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component1_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component1_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component1 : compactSamplesD7Chunk110.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component2_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component2_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component2 : compactSamplesD7Chunk110.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component3_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component3_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_component3 : compactSamplesD7Chunk110.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk110_checked : compactSamplesD7Chunk110.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk110_component0 compactSamplesD7Chunk110_component1 compactSamplesD7Chunk110_component2 compactSamplesD7Chunk110_component3

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk111 : List (CompactSampleData 7) := [
  ⟨⟨![3262, 3304, 3332, 3738, 3794, 3822, 3948], 7⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component0_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component0_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component0 : compactSamplesD7Chunk111.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component1_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component1_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component1 : compactSamplesD7Chunk111.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component2_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component2_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component2 : compactSamplesD7Chunk111.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component3_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component3_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_component3 : compactSamplesD7Chunk111.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk111_checked : compactSamplesD7Chunk111.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk111_component0 compactSamplesD7Chunk111_component1 compactSamplesD7Chunk111_component2 compactSamplesD7Chunk111_component3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def compactSamplesD7Chunk112 : List (CompactSampleData 7) := [
  ⟨⟨![15732, 15968, 16086, 16322, 17951, 18157, 18584], 33⟩, ⟨⟨34460000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34430000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component0_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 0 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component0_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 0 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component0 : compactSamplesD7Chunk112.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component0_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component1_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 1 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component1_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 1 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component1 : compactSamplesD7Chunk112.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component1_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component2_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 2 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component2_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 2 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component2 : compactSamplesD7Chunk112.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component2_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component3_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 3 true) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component3_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 3 false) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_component3 : compactSamplesD7Chunk112.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component3_neg)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem compactSamplesD7Chunk112_checked : compactSamplesD7Chunk112.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk112_component0 compactSamplesD7Chunk112_component1 compactSamplesD7Chunk112_component2 compactSamplesD7Chunk112_component3

end Goldbach.DS6.Finite
